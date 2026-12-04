module

public import ResidualPrices

@[expose] public section


namespace TuzaSplit.PriceCleanup

open Finset TuzaSplit.SplitResidual TuzaSplit.ResidualPrices
open scoped Sym2

variable {V : Type*} [DecidableEq V]

def expensive (E : Finset (Sym2 V)) (w : Sym2 V → ℕ) (M d : ℕ) :=
  E.filter fun e => M+d < w e

def cheap (E : Finset (Sym2 V)) (w : Sym2 V → ℕ) (M d : ℕ) :=
  E.filter fun e => w e+2*d < M

theorem cheap_survives (E : Finset (Sym2 V)) (w : Sym2 V → ℕ) (M d : ℕ) :
    cheap E w M d ⊆ E \ expensive E w M d := by
  intro e he
  obtain ⟨heE,hlo⟩ := mem_filter.mp he
  refine mem_sdiff.mpr ⟨heE,?_⟩
  intro h
  have hhi := (mem_filter.mp h).2
  omega

/-- After deleting expensive edges, every cheap edge is outside all triangles. -/
theorem cheap_edges_bare (E : Finset (Sym2 V)) (w : Sym2 V → ℕ) (M d : ℕ)
    (hp : ∀ a b c, IsPureTriangle E (pure a b c) →
      3*M ≤ w s(a,b)+w s(a,c)+w s(b,c)) :
    ∀ T, IsPureTriangle (E \ expensive E w M d) T → Disjoint T (cheap E w M d) := by
  intro T hT
  obtain ⟨hs,a,b,c,hab,hac,hbc,rfl⟩ := hT
  have h1 : s(a,b) ∈ E \ expensive E w M d := hs (by simp [SplitResidual.pure])
  have h2 : s(a,c) ∈ E \ expensive E w M d := hs (by simp [SplitResidual.pure])
  have h3 : s(b,c) ∈ E \ expensive E w M d := hs (by simp [SplitResidual.pure])
  have le_price {e : Sym2 V} (h : e ∈ E \ expensive E w M d) : w e ≤ M+d := by
    obtain ⟨he,hn⟩ := mem_sdiff.mp h
    by_contra! hh
    exact hn (mem_filter.mpr ⟨he,hh⟩)
  have h1' := le_price h1
  have h2' := le_price h2
  have h3' := le_price h3
  have hsum := hp a b c ⟨hs.trans sdiff_subset,a,b,c,hab,hac,hbc,rfl⟩
  apply disjoint_left.mpr
  intro e ht he
  have h := (mem_filter.mp he).2
  simp only [SplitResidual.pure,mem_insert,mem_singleton] at ht
  rcases ht with rfl | rfl | rfl <;> omega

theorem cheap_mass (E : Finset (Sym2 V)) (w : Sym2 V → ℕ) (M d : ℕ) :
    M*E.card ≤ M*(cheap E w M d).card + (∑ e ∈ E, w e) + 2*d*E.card := by
  let L := cheap E w M d
  have h : ∀ e ∈ E, M ≤ (if e ∈ L then M else 0) + w e + 2*d := by
    intro e he
    by_cases hl : e ∈ L
    · simp [hl]
      omega
    · have h' : M ≤ w e+2*d :=
        le_of_not_gt (fun hn => hl (mem_filter.mpr ⟨he,hn⟩))
      simpa [hl] using h'
  have hsum := sum_le_sum h
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,←sum_filter] at hsum
  rw [show E.filter (· ∈ L) = L by
    exact filter_mem_eq_inter.trans (inter_eq_right.mpr (filter_subset _ _))] at hsum
  simpa [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using hsum

/-- Weight the retained edges by two and the cheap edges by one further unit. -/
theorem residual_weight (E : Finset (Sym2 V)) (w : Sym2 V → ℕ) (M d : ℕ) :
    M*(3*E.card) ≤ M*(2*(E \ expensive E w M d).card+(cheap E w M d).card) +
      (∑ e ∈ E, w e) + 2*d*E.card + 2*M*(expensive E w M d).card := by
  have h := cheap_mass E w M d
  have hs : (E \ expensive E w M d).card + (expensive E w M d).card = E.card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  have hm := congrArg (2*M* ·) hs
  ring_nf at h hm ⊢
  omega

omit [DecidableEq V] in
theorem expensive_mass (E : Finset (Sym2 V)) (w : Sym2 V → ℕ) (M d : ℕ) :
    (d : ℤ)*(expensive E w M d).card ≤ ∑ e ∈ E, max 0 ((w e : ℤ)-M) := by
  let D := expensive E w M d
  calc
    _ = ∑ _ ∈ D, (d : ℤ) := by simp [D,mul_comm]
    _ ≤ ∑ e ∈ D, max 0 ((w e : ℤ)-M) := by
      apply sum_le_sum
      intro e he
      have h := (mem_filter.mp he).2
      change M+d < w e at h
      exact (show (d : ℤ) ≤ (w e : ℤ)-M by omega).trans (le_max_right _ _)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => le_max_left _ _)

variable [Fintype V]

/-- If no cut pays, the excess above the one-third price is bounded
by the gap in the total price and the deficit in edge density. -/
theorem excess_if_unpaid (ns : NorinSun V)
    (E : Finset (Sym2 V)) (hE : E ⊆ cliqueEdges)
    (w : Sym2 V → ℕ) (M r : ℕ)
    (hw : ∀ e ∈ E, w e ≤ 3*M)
    (hp : ∀ a b c, IsPureTriangle E (pure a b c) →
      3*M ≤ w s(a,b)+w s(a,c)+w s(b,c))
    (hcut : ∀ cut, 2*r < (internal E cut).card) :
    2*(∑ e ∈ E, max 0 ((w e : ℤ)-M)) ≤
      4*(∑ e ∈ E, (w e : ℤ)) - 4*(M : ℤ)*(E.card+2*r) +
        (M : ℤ)*(Fintype.card V : ℤ)^2 := by
  have hM : 0 ≤ (M : ℤ) := Nat.cast_nonneg _
  obtain ⟨cut,h⟩ := cut_price_bound ns E hE w M hw hp
  have h' : 2*(r : ℤ) ≤ ((internal E cut).card : ℤ) := by
    exact_mod_cast (hcut cut).le
  simp only [sum_add_distrib, ←mul_sum, sum_sub_distrib,sum_const,nsmul_eq_mul] at h
  nlinarith [mul_nonneg hM (sub_nonneg.mpr h')]

#print axioms cheap_edges_bare
#print axioms cheap_mass
#print axioms expensive_mass
#print axioms residual_weight
#print axioms excess_if_unpaid

end TuzaSplit.PriceCleanup
