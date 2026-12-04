module

public import SplitResidual
public import PriceAveraging

@[expose] public section


namespace TuzaSplit.ResidualPrices

open Finset TuzaSplit.SplitResidual
open scoped Sym2

variable {V : Type*} [DecidableEq V] [Fintype V]

def TriangleIndependent (E L : Finset (Sym2 V)) : Prop :=
  ∀ a b c, IsPureTriangle E (pure a b c) →
    ¬ (s(a,b) ∈ L ∧ s(a,c) ∈ L) ∧
    ¬ (s(a,b) ∈ L ∧ s(b,c) ∈ L) ∧
    ¬ (s(a,c) ∈ L ∧ s(b,c) ∈ L)

def NorinSun (V : Type*) [DecidableEq V] [Fintype V] : Prop :=
  ∀ E ⊆ (cliqueEdges : Finset (Sym2 V)), ∀ L ⊆ E, TriangleIndependent E L →
    ∃ cut, 4*((internal E cut).card + L.card) ≤ (Fintype.card V)^2

def retained (E : Finset (Sym2 V)) (w : Sym2 V → ℕ) (M j : ℕ) :=
  E.filter fun e => w e+j < 3*M

def marks (E : Finset (Sym2 V)) (w : Sym2 V → ℕ) (j : ℕ) :=
  E.filter fun e => 2*w e ≤ j

omit [Fintype V] in
theorem marks_independent (E : Finset (Sym2 V)) (w : Sym2 V → ℕ) (M j : ℕ)
    (prices : ∀ a b c, IsPureTriangle E (pure a b c) → 3*M ≤ w s(a,b)+w s(a,c)+w s(b,c)) :
    TriangleIndependent (retained E w M j) (marks E w j) := by
  intro a b c hT
  have h := prices a b c ⟨hT.1.trans (filter_subset _ _),hT.2⟩
  have hab := (mem_filter.mp (hT.1 (show s(a,b) ∈ pure a b c by simp [SplitResidual.pure]))).2
  have hac := (mem_filter.mp (hT.1 (show s(a,c) ∈ pure a b c by simp [SplitResidual.pure]))).2
  have hbc := (mem_filter.mp (hT.1 (show s(b,c) ∈ pure a b c by simp [SplitResidual.pure]))).2
  simp only [marks,mem_filter]
  omega

omit [Fintype V] in
theorem score_level (E : Finset (Sym2 V)) (w : Sym2 V → ℕ) (M j : ℕ) :
    (∑ e ∈ E, PriceAveraging.score M j (w e)) =
      ((marks E w j).card : ℤ) - ((E \ retained E w M j).card : ℤ) := by
  have H : E \ retained E w M j = E.filter (fun e => 3*M ≤ w e+j) := by
    ext e
    simp only [mem_filter, mem_sdiff, retained]
    by_cases he : e ∈ E <;> simp [he]
  rw [H]
  simp only [PriceAveraging.score, sum_sub_distrib, sum_boole, marks]

/-- Lift each threshold cut after restoring the deleted edges, then sum
the cut bounds with the exact midpoint formula. -/
theorem cut_price_bound (ns : NorinSun V) (E : Finset (Sym2 V)) (hE : E ⊆ cliqueEdges)
    (w : Sym2 V → ℕ) (M : ℕ) (hw : ∀ e ∈ E, w e ≤ 3*M)
    (hp : ∀ a b c, IsPureTriangle E (pure a b c) → 3*M ≤ w s(a,b)+w s(a,c)+w s(b,c)) :
    ∃ cut : V → Bool,
      (2*(M : ℤ))*(4*((internal E cut).card : ℤ) - (Fintype.card V : ℤ)^2) +
      4*(∑ e ∈ E, (2*((M : ℤ)-w e) + max 0 ((w e : ℤ)-M))) ≤ 0 := by
  classical
  obtain ⟨opt,_,hopt⟩ := exists_min_image (univ : Finset (V → Bool))
    (fun c => (internal E c).card) ⟨fun _ => false,mem_univ _⟩
  refine ⟨opt, PriceAveraging.price_bound E w M _ _ hw ?_⟩
  intro j hj
  let R := retained E w M j
  let L := marks E w j
  have hR : R ⊆ E := filter_subset _ _
  have hL : L ⊆ R := by
    intro e he
    obtain ⟨h1,h2⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨h1,Nat.lt_of_not_ge
      (PriceAveraging.mark_survives M j (w e) (mem_range.mp hj) h2)⟩
  obtain ⟨c,hc⟩ := ns R (hR.trans hE) L hL (marks_independent E w M j hp)
  have hs : internal E c ⊆ internal R c ∪ (E \ R) := by
    intro e he
    obtain ⟨h1,h2⟩ := mem_filter.mp he
    by_cases hr : e ∈ R
    · exact mem_union_left _ (mem_filter.mpr ⟨hr,h2⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨h1,hr⟩)
  have hh := (card_le_card hs).trans (card_union_le _ _)
  have ho := hopt c (mem_univ _)
  change (internal E opt).card ≤ (internal E c).card at ho
  rw [score_level]
  change 4*((internal E opt).card : ℤ) - (Fintype.card V : ℤ)^2 +
    4*((L.card : ℤ) - ((E \ R).card : ℤ)) ≤ 0
  have hc' : 4*(((internal R c).card : ℤ) + (L.card : ℤ)) ≤
      (Fintype.card V : ℤ)^2 := by exact_mod_cast hc
  have hh' : ((internal E c).card : ℤ) ≤
      ((internal R c).card : ℤ) + ((E \ R).card : ℤ) := by exact_mod_cast hh
  have ho' : ((internal E opt).card : ℤ) ≤ ((internal E c).card : ℤ) := by exact_mod_cast ho
  linarith

#print axioms cut_price_bound

end TuzaSplit.ResidualPrices
