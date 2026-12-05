module

public import SplitResidual

public section

namespace TuzaSplit.ExplicitBound

open Finset TuzaSplit.SplitResidual
open scoped Sym2

variable {K : Type*} [DecidableEq K]

/-- A graph and a maximum packing witnessing failure of the residual implication. -/
@[expose] def ResidualFailure [Fintype K] (E : Finset (Sym2 K)) (Q : Finset (Finset (Sym2 K))) : Prop :=
  E ⊆ cliqueEdges ∧ PurePacking E Q ∧
  (∀ P, PurePacking E P → P.card ≤ Q.card) ∧
  (cliqueEdges : Finset (Sym2 K)).card + 2 * Q.card + 1 ≤ 2 * E.card ∧
  (∀ cut, 2 * Q.card < (internal E cut).card)

theorem purePacking_mono {E F : Finset (Sym2 K)} {Q : Finset (Finset (Sym2 K))}
    (hEF : E ⊆ F) (hQ : PurePacking E Q) : PurePacking F Q :=
  ⟨fun T hT => ⟨(hQ.1 T hT).1.trans hEF, (hQ.1 T hT).2⟩, hQ.2⟩

/-- A missing edge in an edge-maximal residual failure increases the packing
number by exactly one. A maximum packing after insertion uses that edge. -/
theorem max_failure_insert [Fintype K] {E : Finset (Sym2 K)} {Q : Finset (Finset (Sym2 K))}
    (hQ : ResidualFailure E Q)
    (hmax : ∀ (F : Finset (Sym2 K)) P, ResidualFailure F P → F.card ≤ E.card)
    {a : Sym2 K} (hacl : a ∈ (cliqueEdges : Finset (Sym2 K))) (ha : a ∉ E) :
    ∃ P, PurePacking (insert a E) P ∧ P.card = Q.card + 1 ∧
      (∀ Z, PurePacking (insert a E) Z → Z.card ≤ P.card) ∧ ∃ T ∈ P, a ∈ T := by
  obtain ⟨P, hP, hpmax⟩ := pure_maximum_exists (insert a E)
  obtain ⟨hcl, hpack, hqmax, he, hcut⟩ := hQ
  have hins : E ⊆ insert a E := subset_insert _ _
  have hcard : (insert a E).card = E.card + 1 := card_insert_of_notMem ha
  have hstrict : Q.card < P.card := by
    by_contra! hp
    apply (show ¬ (insert a E).card ≤ E.card by omega)
    apply hmax (insert a E) P
    refine ⟨insert_subset hacl hcl, hP, hpmax, by omega, fun cut => ?_⟩
    have hsub : internal E cut ⊆ internal (insert a E) cut :=
      filter_subset_filter _ hins
    exact (Nat.mul_le_mul_left 2 hp).trans_lt ((hcut cut).trans_le (card_le_card hsub))
  have hrepack : ∀ R ⊆ P, (∀ T ∈ R, a ∉ T) → PurePacking E R := by
    intro R hR hfree
    refine ⟨fun T hT => ?_, fun X hX Y hY hne => hP.2 (hR hX) (hR hY) hne⟩
    obtain ⟨hsub, htriangle⟩ := hP.1 T (hR hT)
    refine ⟨fun x hx => ?_, htriangle⟩
    rcases mem_insert.mp (hsub hx) with rfl | hxE
    · exact (hfree T hT hx).elim
    · exact hxE
  have hused : ∃ T ∈ P, a ∈ T := by
    by_contra! hfree
    exact (not_le_of_gt hstrict) (hqmax P (hrepack P Subset.rfl hfree))
  obtain ⟨T, hT, haT⟩ := hused
  have herase : PurePacking E (P.erase T) := by
    apply hrepack _ (erase_subset _ _)
    intro U hU haU
    have hne := (mem_erase.mp hU).1
    have hdis := hP.2 (mem_erase.mp hU).2 hT hne
    exact disjoint_left.mp hdis haU haT
  have hq := hqmax _ herase
  have hsize := card_erase_of_mem hT
  exact ⟨P, hP, by omega, hpmax, T, hT, haT⟩

/-- Every missing pair in an edge-maximal residual failure has a common neighbor. -/
theorem max_failure_common_neighbor [Fintype K]
    {E : Finset (Sym2 K)} {Q : Finset (Finset (Sym2 K))}
    (hQ : ResidualFailure E Q)
    (hmax : ∀ (F : Finset (Sym2 K)) P, ResidualFailure F P → F.card ≤ E.card)
    {u v : K} (huv : u ≠ v) (huvE : s(u,v) ∉ E) :
    ∃ w, s(u,w) ∈ E ∧ s(v,w) ∈ E := by
  have hcl : s(u,v) ∈ (cliqueEdges : Finset (Sym2 K)) := by
    simp [cliqueEdges, huv]
  obtain ⟨P, hP, _, _, T, hT, ha⟩ := max_failure_insert hQ hmax hcl huvE
  obtain ⟨hsub, x, y, z, hxy, hxz, hyz, rfl⟩ := hP.1 T hT
  have hcase :
      (u = x ∧ v = y) ∨ (u = y ∧ v = x) ∨
      (u = x ∧ v = z) ∨ (u = z ∧ v = x) ∨
      (u = y ∧ v = z) ∨ (u = z ∧ v = y) := by
    simpa only [SplitResidual.pure, mem_insert, mem_singleton, Sym2.eq_iff, or_assoc] using ha
  have hrest {a b : K} (hmem : s(a,b) ∈ SplitResidual.pure x y z) (hne : s(a,b) ≠ s(u,v)) :
      s(a,b) ∈ E := (mem_insert.mp (hsub hmem)).resolve_left hne
  have mem_xy : s(x,y) ∈ SplitResidual.pure x y z := by simp [SplitResidual.pure]
  have mem_xz : s(x,z) ∈ SplitResidual.pure x y z := by simp [SplitResidual.pure]
  have mem_yz : s(y,z) ∈ SplitResidual.pure x y z := by simp [SplitResidual.pure]
  have mem_yx : s(y,x) ∈ SplitResidual.pure x y z := Sym2.eq_swap ▸ mem_xy
  have mem_zx : s(z,x) ∈ SplitResidual.pure x y z := Sym2.eq_swap ▸ mem_xz
  have mem_zy : s(z,y) ∈ SplitResidual.pure x y z := Sym2.eq_swap ▸ mem_yz
  rcases hcase with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals
    first
    | refine ⟨z, hrest mem_xz ?_, hrest mem_yz ?_⟩
    | refine ⟨z, hrest mem_yz ?_, hrest mem_xz ?_⟩
    | refine ⟨y, hrest mem_xy ?_, hrest mem_zy ?_⟩
    | refine ⟨y, hrest mem_zy ?_, hrest mem_xy ?_⟩
    | refine ⟨x, hrest mem_yx ?_, hrest mem_zx ?_⟩
    | refine ⟨x, hrest mem_zx ?_, hrest mem_yx ?_⟩
  all_goals simp [hxy, hxy.symm, hxz, hxz.symm, hyz, hyz.symm]

/-- After inserting a missing edge, the cut condition must hold. Its density
hypothesis still holds because both edge count and packing size rise by one. -/
theorem max_failure_insert_cut [Fintype K]
    {E : Finset (Sym2 K)} {Q : Finset (Finset (Sym2 K))}
    (hQ : ResidualFailure E Q)
    (hmax : ∀ (F : Finset (Sym2 K)) P, ResidualFailure F P → F.card ≤ E.card)
    {a : Sym2 K} (hacl : a ∈ (cliqueEdges : Finset (Sym2 K))) (ha : a ∉ E) :
    ∃ cut, (internal (insert a E) cut).card ≤ 2 * Q.card + 2 := by
  obtain ⟨P, hP, hsize, hpmax, _⟩ := max_failure_insert hQ hmax hacl ha
  have hcard : (insert a E).card = E.card + 1 := card_insert_of_notMem ha
  obtain ⟨hE, _, _, hexcess, _⟩ := hQ
  by_contra! hcut
  have hnew : ResidualFailure (insert a E) P := by
    refine ⟨insert_subset hacl hE, hP, hpmax, by omega, fun cut => ?_⟩
    have h := hcut cut
    omega
  have h := hmax _ _ hnew
  omega

/-- An edge-maximal residual failure with a missing edge has minimum internal
cut size between `2 * Q.card + 1` and `2 * Q.card + 2`. -/
theorem max_failure_cut_gap [Fintype K]
    {E : Finset (Sym2 K)} {Q : Finset (Finset (Sym2 K))}
    (hQ : ResidualFailure E Q)
    (hmax : ∀ (F : Finset (Sym2 K)) P, ResidualFailure F P → F.card ≤ E.card)
    {a : Sym2 K} (hacl : a ∈ (cliqueEdges : Finset (Sym2 K))) (ha : a ∉ E) :
    ∃ cut, (internal E cut).card ≤ 2 * Q.card + 2 := by
  obtain ⟨cut, hcut⟩ := max_failure_insert_cut hQ hmax hacl ha
  have hsub : internal E cut ⊆ internal (insert a E) cut :=
    filter_subset_filter _ (subset_insert _ _)
  exact ⟨cut, (card_le_card hsub).trans hcut⟩

#print axioms max_failure_insert
#print axioms max_failure_common_neighbor
#print axioms max_failure_insert_cut
#print axioms max_failure_cut_gap

end TuzaSplit.ExplicitBound

