module

public import AdaptiveHolePeel
public import CoreBand
public import ResidualPrices

@[expose] public section


namespace TuzaSplit.AdaptiveHolePeel

open Finset CoreCutBudget CoreExchange DenseBipartiteLeave SplitResidual PackingLeave
open scoped Sym2

variable {V : Type*} [DecidableEq V] [Fintype V]

private theorem card_initial (H : Finset (Sym2 V)) (c : V → Bool) :
    (crossHoles H (side c false) (side c true)).card + H.card =
      (side c false).card*(side c true).card + (internal H c).card := by
  let F := H \ internal H c
  have empty : internal F c = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨hh,eq⟩ := mem_filter.mp he
    exact (mem_sdiff.mp hh).2 (mem_filter.mpr ⟨(mem_sdiff.mp hh).1,eq⟩)
  have h := card_holes F c false empty
  have holes_eq : holes F c false = crossHoles H (side c false) (side c true) := by
    ext ⟨a,b⟩
    rw [mem_hole]
    have equiv (h : (a,b) ∈ rectangle c false) : s(a,b) ∈ F ↔ s(a,b) ∈ H := by
      have ea := (mem_rectangle.mp h).1
      have eb := (mem_rectangle.mp h).2
      have ne : c a ≠ c b := by rw [ea,eb]; decide
      exact ⟨fun ht => (mem_sdiff.mp ht).1,
        fun ht => mem_sdiff.mpr ⟨ht,fun hi => ne (mem_internal_pair.mp hi).2⟩⟩
    constructor
    · intro ht
      obtain ⟨hp,hh⟩ := mem_filter.mp ht
      exact ⟨mem_product.mp hp,fun h => hh ((equiv hp).mpr h)⟩
    · rintro ⟨hp,hh⟩
      have hpre : (a,b) ∈ rectangle c false := mem_product.mpr hp
      exact mem_filter.mpr ⟨hpre, fun h => hh ((equiv hpre).mp h)⟩
  rw [holes_eq] at h
  have hs := card_sdiff_add_card_eq_card (filter_subset _ _ : internal H c ⊆ H)
  change F.card + (internal H c).card = H.card at hs
  simp only [Bool.not_false] at h
  omega

private theorem indep_of_centres {H : Finset (Sym2 V)} (hH : H ⊆ cliqueEdges)
    (hf : ∀ T, ¬ IsPureTriangle H T) {L R : Finset V} (hc : CommonCentres H L R) :
    ∀ x ∈ L, ∀ y ∈ L, s(x,y) ∉ H := by
  intro x hx y hy hxy
  have ne {a b : V} (h : s(a,b) ∈ H) : a ≠ b :=
    Sym2.mk_isDiag_iff.not.mp (mem_filter.mp (hH h)).2
  obtain ⟨z,_,_,hxz,hyz⟩ := hc x hx y hy (ne hxy) ∅ (by simp)
  apply hf (pure x y z)
  refine ⟨?_,x,y,z,ne hxy,ne hxz,ne hyz,rfl⟩
  intro e he
  simp only [SplitResidual.pure,mem_insert,mem_singleton] at he
  rcases he with rfl | rfl | rfl <;> assumption

/-- A maximum cut of the triangle-free leave gives one core, one hole
count, and upper bounds for both the original residual and the leave. -/
theorem surface (ns : ResidualPrices.NorinSun V) {E : Finset (Sym2 V)} (hE : E ⊆ cliqueEdges)
    {Q : Finset (Finset (Sym2 V))} (hq : PurePacking E Q)
    (hm : ∀ P, PurePacking E P → P.card ≤ Q.card) :
    let n := Fintype.card V
    let H := leave E Q
    ∃ a u b : ℕ, a ≤ n ∧
      4*(b+H.card) ≤ n^2 ∧
      (u : ℝ) + (a:ℝ)*((n:ℝ)/4-1) - (a:ℝ)^2/8 ≤ (n:ℝ)^2/4-H.card+b ∧
      b ≤ a*u.sqrt + a^2 ∧
      ∃ cut : V → Bool, (internal E cut).card ≤ Q.card+a*u.sqrt+a^2 := by
  classical
  intro n H
  have hH : H ⊆ cliqueEdges := sdiff_subset.trans hE
  have hf : ∀ T, ¬ IsPureTriangle H T := fun _ => no_triangle_in_leave hq hm
  obtain ⟨cn,hsz⟩ := ns H hH H Subset.rfl (fun _ _ _ ht => (hf _ ht).elim)
  obtain ⟨c,_,hmin⟩ := exists_min_image (univ : Finset (V → Bool))
    (fun c => (internal H c).card) ⟨cn,mem_univ _⟩
  let L := side c false
  let R := side c true
  have hLR : Disjoint L R := disjoint_left.mpr fun x hx hy =>
    Bool.false_ne_true ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  have sumLR : L.card+R.card=n := card_side_sum c false
  obtain ⟨B,hB,C,hC,cB,cC,bd⟩ := peel H L R
  have sep := (hLR.mono_left hB).mono_right hC
  let X := (univ : Finset V) \ (B ∪ C)
  let u := (crossHoles H B C).card
  let b := (internal H c).card
  have sc := card_sdiff_add_card_eq_card (subset_univ (B ∪ C))
  rw [card_union_of_disjoint sep,card_univ] at sc
  change X.card + (B.card+C.card)=n at sc
  have hbi : ∀ x ∈ B, ∀ y ∈ B, s(x,y) ∉ H := indep_of_centres hH hf cB
  have hci : ∀ x ∈ C, ∀ y ∈ C, s(x,y) ∉ H := indep_of_centres hH hf cC
  obtain ⟨cut,paid⟩ := core_cut hE hq hm B C sep hbi hci cB cC
  have emp : PurePacking H ∅ := by simp [PurePacking,Set.PairwiseDisjoint,Set.Pairwise]
  have mx (P) (hp : PurePacking H P) : P.card ≤ (∅ : Finset (Finset (Sym2 V))).card := by
    have z : P=∅ := eq_empty_iff_forall_notMem.mpr fun t ht => hf t (hp.1 t ht)
    simp [z]
  have he : leave H ∅ = H := by simp [leave,used]
  obtain ⟨ch,bp⟩ := core_cut hH emp mx B C sep (by rwa [he]) (by rwa [he])
    (by rwa [he]) (by rwa [he])
  rw [he,card_empty,zero_add] at bp
  refine ⟨X.card,u,b,by omega,?_,?_,(hmin ch (mem_univ _)).trans bp,cut,paid⟩
  · have hmn := hmin cn (mem_univ _)
    change (internal H c).card ≤ (internal H cn).card at hmn
    dsimp only [b,n]
    omega
  · unfold potential at bd
    have bd' := (Int.cast_le (R:=ℝ)).mpr bd
    push_cast at bd'
    have h0 : ((crossHoles H L R).card:ℝ)+H.card = (L.card:ℝ)*R.card+b := by
      exact_mod_cast card_initial H c
    have dLR : (L.card:ℝ)+R.card=n := by exact_mod_cast sumLR
    have dBC : (B.card:ℝ)+C.card=(n:ℝ)-X.card := by
      have t : (X.card:ℝ)+(B.card+C.card:ℕ)=n := by exact_mod_cast sc
      push_cast at t
      linarith
    change ((crossHoles H B C).card : ℝ) + _ - _ ≤ _
    nlinarith only [bd',h0,dLR,dBC,sq_nonneg ((L.card:ℝ)-R.card),
      sq_nonneg ((B.card:ℝ)-C.card),congrArg (fun v : ℝ => v^2) dLR,
      congrArg (fun v : ℝ => v^2) dBC]

#print axioms surface

end TuzaSplit.AdaptiveHolePeel
