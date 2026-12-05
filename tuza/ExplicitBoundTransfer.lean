module

public import ExplicitBoundEGP
public import DenseBipartiteLeave

public section

namespace TuzaSplit.ExplicitBound
open TuzaSplit.SplitResidual
open Finset
open scoped Sym2

universe u

/-- Transfer the residual cut at clique order 1656 and above to a split cover. -/
theorem split_at_1656_of_residual
    (K : Type) (I : Type u) [DecidableEq K] [DecidableEq I] [Fintype K] [Fintype I]
    (residual : 1656 ≤ Fintype.card K → ResidualCut K)
    (hn : 1656 ≤ Fintype.card K) (N : I → Finset K) :
    ∃ P C, Packing N P ∧ Covers N C ∧ C.card ≤ 2 * P.card :=
  split_of_residual N (residual hn)

/-- The residual cut assertion at a fixed clique order. -/
@[expose] def residualAtOrder (n : ℕ) : Prop :=
  ∀ (K : Type) [DecidableEq K] [Fintype K], Fintype.card K = n → ResidualCut K

/-- Assemble the seed at 1664 and the eight downward steps. Each finite step
must prove the residual cut statement for every graph at its order. -/
theorem residual_at_1656_of_window
    (seed : ∀ n, 1664 ≤ n → residualAtOrder n)
    (step : ∀ n, 1656 ≤ n → n < 1664 → residualAtOrder (n + 1) → residualAtOrder n)
    (n : ℕ) (hn : 1656 ≤ n) : residualAtOrder n := by
  by_cases hseed : 1664 ≤ n
  · exact seed n hseed
  · suffices h : ∀ k ≤ 8, residualAtOrder (1664 - k) by
      have hk : 1664 - n ≤ 8 := by omega
      simpa only [show 1664 - (1664 - n) = n by omega] using h (1664 - n) hk
    intro k
    induction k with
    | zero =>
      intro _
      simpa only [Nat.sub_zero] using seed 1664 (by decide)
    | succ k ih =>
      intro hk
      apply step _ (by omega) (by omega)
      simpa only [show 1664 - (k + 1) + 1 = 1664 - k by omega] using ih (by omega)

theorem split_at_1656_of_window
    (seed : ∀ n, 1664 ≤ n → residualAtOrder n)
    (step : ∀ n, 1656 ≤ n → n < 1664 → residualAtOrder (n + 1) → residualAtOrder n)
    (K : Type) (I : Type u) [DecidableEq K] [DecidableEq I] [Fintype K] [Fintype I]
    (hn : 1656 ≤ Fintype.card K) (N : I → Finset K) :
    ∃ P C, Packing N P ∧ Covers N C ∧ C.card ≤ 2 * P.card :=
  split_at_1656_of_residual K I
    (fun h => residual_at_1656_of_window seed step (Fintype.card K) h K rfl) hn N

section CrossCover

variable {K I : Type*} [DecidableEq K] [DecidableEq I] [Fintype K] [Fintype I]

/-- A cover of the exterior triangles with crossing bases. -/
def CrossCover (N : I → Finset K) (cut : K → Bool) (C : Finset (Edge K I)) : Prop :=
  ∀ i e, e ∈ link N cliqueEdges i → e ∉ internal cliqueEdges cut →
    ∃ a ∈ hostTriangle i e, a ∈ C

omit [Fintype I] in
/-- A crossing cover and the internal clique edges cover the entire split graph. -/
theorem cover_of_cross_cover {N : I → Finset K} {cut : K → Bool} {C : Finset (Edge K I)}
    (hC : CrossCover N cut C) :
    ∃ D, Covers N D ∧ D.card ≤ (internal cliqueEdges cut).card + C.card := by
  let B := (internal (cliqueEdges : Finset (Sym2 K)) cut).map
    (baseEmbed : Sym2 K ↪ Edge K I)
  refine ⟨B ∪ C, ?_, (card_union_le B C).trans_eq (by simp [B])⟩
  intro T hT
  rcases hT with ⟨U,⟨hU,a,b,c,_,_,_,rfl⟩,rfl⟩ | ⟨i,e,he,rfl⟩
  · have select (u v : K) (huv : s(u,v) ∈ SplitResidual.pure a b c) (hs : cut u = cut v) :
        ∃ w ∈ (SplitResidual.pure a b c).map (baseEmbed : Sym2 K ↪ Edge K I), w ∈ B ∪ C := by
      refine ⟨Sum.inl s(u,v),mem_map.mpr ⟨_,huv,rfl⟩,mem_union_left _ ?_⟩
      exact mem_map.mpr ⟨_,mem_internal_pair.mpr ⟨hU huv,hs⟩,rfl⟩
    cases ha : cut a <;> cases hb : cut b <;> cases hc : cut c <;>
      first
      | exact select a b (by simp [SplitResidual.pure]) (ha.trans hb.symm)
      | exact select a c (by simp [SplitResidual.pure]) (ha.trans hc.symm)
      | exact select b c (by simp [SplitResidual.pure]) (hb.trans hc.symm)
  · by_cases h : e ∈ internal cliqueEdges cut
    · exact ⟨Sum.inl e,by simp [hostTriangle],mem_union_left _ (mem_map.mpr ⟨e,h,rfl⟩)⟩
    · obtain ⟨w,hw,hwC⟩ := hC i e he h
      exact ⟨w,hw,mem_union_right _ hwC⟩

omit [DecidableEq I] in
/-- Proper colors on the host--right-vertex incidence graph give
edge-disjoint exterior triangles on the same physical clique. -/
theorem hostPacking_of_list_coloring (N B : I → Finset K) (color : I → K → K)
    (cut : K → Bool)
    (hallowed : ∀ x b, b ∈ B x →
      color x b ∈ N x ∧ b ∈ N x ∧ cut (color x b) = false ∧ cut b = true)
    (hrow : ∀ x, Set.InjOn (color x) (↑(B x) : Set K))
    (hcol : ∀ x y b, b ∈ B x → b ∈ B y → color x b = color y b → x = y) :
    ∃ M, HostPacking N M ∧ total M = ∑ x, (B x).card := by
  classical
  let base (x : I) (b : K) : Sym2 K := s(color x b,b)
  let M (x : I) : Finset (Sym2 K) := (B x).image (base x)
  have different {x y : I} {u v : K} (hu : u ∈ B x) (hv : v ∈ B y) :
      color x u ≠ v := by
    intro h
    have hc := (hallowed x u hu).2.2.1
    rw [h,(hallowed y v hv).2.2.2] at hc
    contradiction
  have base_eq {x y : I} {u v : K} (hu : u ∈ B x) (hv : v ∈ B y)
      (he : base x u = base y v) : color x u = color y v ∧ u = v := by
    rcases Sym2.eq_iff.mp he with hs | hs
    · exact hs
    · exact (different hu hv hs.1).elim
  refine ⟨M, ⟨?_,?_,?_⟩,?_⟩
  · intro x e he
    obtain ⟨u,hu,rfl⟩ := mem_image.mp he
    obtain ⟨ha,hb,_,_⟩ := hallowed x u hu
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · rw [show base x u = s(color x u,u) by rfl, Sym2.mk_isDiag_iff]
      exact different hu hu
    · intro z hz
      simp only [base,Sym2.toFinset_mk_eq,mem_insert,mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact ha
      · exact hb
  · intro x e he f hf hne
    obtain ⟨u,hu,rfl⟩ := mem_image.mp he
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hf
    apply disjoint_left.mpr
    intro z hz hz'
    simp only [base, Sym2.toFinset_mk_eq, mem_insert, mem_singleton] at hz hz'
    rcases hz with rfl | rfl <;> rcases hz' with h | h
    · exact hne (congrArg (base x) (hrow x hu hv h))
    · exact different hu hv h
    · exact different hv hu h.symm
    · exact hne (congrArg (base x) h)
  · intro x _ y _ hne
    apply disjoint_left.mpr
    intro e he hf
    obtain ⟨u,hu,rfl⟩ := mem_image.mp he
    obtain ⟨v,hv,hvEq⟩ := mem_image.mp hf
    obtain ⟨hcolor,huv⟩ := base_eq hu hv hvEq.symm
    subst v
    exact hne (hcol x y u hu hv hcolor)
  · apply sum_congr rfl
    intro x _
    exact card_image_of_injOn (fun _ hu _ hv he => (base_eq hu hv he).2)

/-- Combine a crossing cover, any exterior packing, and the
edge-and-triangle decomposition inequality for its residual graph. -/
theorem split_of_cross_cover_and_edge_partition {N : I → Finset K} {cut : K → Bool}
    {C : Finset (Edge K I)} {M : I → Finset (Sym2 K)} {t : ℕ}
    (hC : CrossCover N cut C) (hM : HostPacking N M)
    {Q : Finset (Finset (Sym2 K))} (hQ : PurePacking (cliqueEdges \ bases M) Q)
    (hPartition : ((cliqueEdges : Finset (Sym2 K)) \ bases M).card ≤ t + 2*Q.card)
    (hBudget : (internal cliqueEdges cut).card + C.card + t ≤
      (cliqueEdges : Finset (Sym2 K)).card + total M) :
    ∃ P D, Packing N P ∧ Covers N D ∧ D.card ≤ 2*P.card := by
  obtain ⟨D,hD,hd⟩ := cover_of_cross_cover hC
  obtain ⟨P,hP,hp⟩ := pack_lift hM Q hQ.1 hQ.2
  have he : ((cliqueEdges : Finset (Sym2 K)) \ bases M).card + total M =
      (cliqueEdges : Finset (Sym2 K)).card := by
    rw [← card_bases hM, card_sdiff_add_card_eq_card (bases_subset hM)]
  exact ⟨P,D,hP,hD,by omega⟩

open TuzaSplit.DenseBipartiteLeave in
omit [DecidableEq I] [Fintype I] in
theorem card_internal_add_side_product (cut : K → Bool) :
    (internal cliqueEdges cut).card + (side cut false).card*(side cut true).card =
      (cliqueEdges : Finset (Sym2 K)).card := by
  classical
  let E := (cliqueEdges : Finset (Sym2 K)) \ internal cliqueEdges cut
  have hFree : internal E cut = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    induction e using Sym2.inductionOn with
    | _ u v =>
      obtain ⟨hE,hs⟩ := mem_internal_pair.mp he
      obtain ⟨hcore,houtside⟩ := mem_sdiff.mp hE
      exact houtside (mem_internal_pair.mpr ⟨hcore,hs⟩)
  have hHoles : holes E cut false = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    have hparts := mem_rectangle.mp (mem_filter.mp hp).1
    have hsep : cut p.1 ≠ cut p.2 := by
      simp [hparts.1,hparts.2]
    have hcore : pairEdge p ∈ (cliqueEdges : Finset (Sym2 K)) := by
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rw [pairEdge,Sym2.mk_isDiag_iff]
      exact fun h => hsep (congrArg cut h)
    have hpE : pairEdge p ∈ E := mem_sdiff.mpr ⟨hcore,
      fun h => hsep (mem_internal_pair.mp h).2⟩
    exact (mem_filter.mp hp).2 hpE
  have hproduct := card_holes E cut false hFree
  rw [hHoles,card_empty,zero_add] at hproduct
  have hcount : E.card + (internal cliqueEdges cut).card =
      (cliqueEdges : Finset (Sym2 K)).card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  simpa only [Bool.not_false,add_comm] using (hproduct ▸ hcount)

open TuzaSplit.DenseBipartiteLeave in
/-- The crossing-cover criterion with the Erdős–Goodman–Pósa bound
supplied by the residual graph itself. -/
theorem split_of_cross_cover {N : I → Finset K} {cut : K → Bool}
    {C : Finset (Edge K I)} {M : I → Finset (Sym2 K)}
    (hC : CrossCover N cut C) (hM : HostPacking N M)
    (hBudget : C.card + edgePartitionBudget (Fintype.card K) ≤
      (side cut false).card*(side cut true).card + total M) :
    ∃ P D, Packing N P ∧ Covers N D ∧ D.card ≤ 2*P.card := by
  obtain ⟨Q,hQ,hpart⟩ := erdos_goodman_posa
    ((cliqueEdges : Finset (Sym2 K)) \ bases M) sdiff_subset
  have hcount := card_internal_add_side_product cut
  exact split_of_cross_cover_and_edge_partition hC hM hQ hpart (by omega)

open TuzaSplit.DenseBipartiteLeave in
/-- A balanced cut whose crossing cover costs at most an exterior
packing gives a Tuza certificate for the original split graph. -/
theorem split_of_balanced_cross_cover {N : I → Finset K} {cut : K → Bool}
    {C : Finset (Edge K I)} {M : I → Finset (Sym2 K)}
    (hC : CrossCover N cut C) (hM : HostPacking N M) (hcost : C.card ≤ total M)
    (hleft : (side cut false).card ≤ (side cut true).card+1)
    (hright : (side cut true).card ≤ (side cut false).card+1) :
    ∃ P D, Packing N P ∧ Covers N D ∧ D.card ≤ 2*P.card := by
  have hsum : (side cut false).card+(side cut true).card = Fintype.card K := by
    simpa only [Bool.not_false] using card_side_sum cut false
  have hproduct : edgePartitionBudget (Fintype.card K) =
      (side cut false).card*(side cut true).card := by
    rw [edgePartitionBudget_mul]
    by_cases h : (side cut false).card ≤ (side cut true).card
    · rw [show Fintype.card K/2 = (side cut false).card by omega,
        show (Fintype.card K+1)/2 = (side cut true).card by omega]
    · rw [show Fintype.card K/2 = (side cut true).card by omega,
        show (Fintype.card K+1)/2 = (side cut false).card by omega, Nat.mul_comm]
  exact split_of_cross_cover hC hM (by omega)

end CrossCover

end TuzaSplit.ExplicitBound

#print axioms TuzaSplit.ExplicitBound.split_at_1656_of_residual
#print axioms TuzaSplit.ExplicitBound.residual_at_1656_of_window
#print axioms TuzaSplit.ExplicitBound.split_at_1656_of_window
#print axioms TuzaSplit.ExplicitBound.cover_of_cross_cover
#print axioms TuzaSplit.ExplicitBound.hostPacking_of_list_coloring
#print axioms TuzaSplit.ExplicitBound.split_of_cross_cover_and_edge_partition
#print axioms TuzaSplit.ExplicitBound.split_of_cross_cover
#print axioms TuzaSplit.ExplicitBound.split_of_balanced_cross_cover
