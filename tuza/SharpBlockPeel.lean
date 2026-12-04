module

public import WeightedCore

@[expose] public section


namespace TuzaSplit.WeightedCore

open Finset TuzaSplit.SplitResidual TuzaSplit.ResidualGraph
open scoped Sym2

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- A fourth vertex may be adjacent to all four block vertices. If one of
those edges is marked, the triangle-free mark forces a single neighbour. -/
theorem four_weight_step {E L : Finset (Sym2 V)} (hE : E ⊆ cliqueEdges) (hL : L ⊆ E)
    (bare : ∀ A, IsPureTriangle E A → Disjoint A L)
    (Y T : Finset V) (hT : T ∈ (graph E).cliqueFinset 4) :
    weight E L (Y ∪ T) ≤ weight E L Y + 8*Y.card+18 := by
  classical
  have cl := SimpleGraph.mem_cliqueFinset_iff.mp hT
  have sub (X : Finset V) (v : V) : linkInto L X v ⊆ linkInto E X v :=
    fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,hL (mem_filter.mp h).2⟩
  have hb (v : V) : 2*(linkInto E T v).card+(linkInto L T v).card ≤ 8 := by
    by_cases h : (linkInto L T v).Nonempty
    · obtain ⟨y,hy⟩ := h
      obtain ⟨hyt,hvy⟩ := mem_filter.mp hy
      have hm := bare_of_disjoint_triangles hE hL bare hvy
      have small : linkInto E T v ⊆ {y} := by
        intro z hz
        obtain ⟨hzt,hvz⟩ := mem_filter.mp hz
        apply mem_singleton.mpr
        by_contra hne
        exact hm.2 z ⟨⟨hvz,Sym2.mk_isDiag_iff.not.mp (mem_filter.mp (hE hvz)).2⟩,
          cl.1 hyt hzt (Ne.symm hne)⟩
      have h₁ := card_le_card small
      have h₂ := card_le_card (sub T v)
      rw [card_singleton] at h₁
      omega
    · have h₁ : (linkInto E T v).card ≤ T.card := card_le_card (filter_subset _ T)
      rw [not_nonempty_iff_eq_empty.mp h,card_empty]
      rw [cl.2] at h₁
      omega
  have inside : (induced E T).card ≤ 6 := calc
    _ = ((graph E).induce (↑T : Set V)).edgeFinset.card := by
      calc
        _ = (induced (graph E).edgeFinset T).card :=
          congrArg (fun A => (induced A T).card) (edgeFinset_eq hE).symm
        _ = _ := SimpleGraph.card_filter_edgeFinset_toFinset_subset T
    _ ≤ (Fintype.card (↥(↑T : Set V))).choose 2 := SimpleGraph.card_edgeFinset_le_card_choose_two
    _ = 6 := by rw [show Fintype.card (↥(↑T : Set V)) = T.card from Fintype.card_coe T,cl.2]; decide
  have insL : (induced L T).card ≤ (induced E T).card := card_le_card (filter_subset_filter _ hL)
  have sumB := sum_le_sum (s := Y) (g := fun _ => 8) (fun v _ => hb v)
  simp only [sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum,Nat.cast_id] at sumB
  have a := card_split E Y T
  have b := card_split L Y T
  unfold weight
  omega

/-- Exact excess over the quadratic Mantel budget, accumulated on one
disjoint family of K4s. The unscaled surcharge is at most 2n/3 per block. -/
theorem four_peel {E L : Finset (Sym2 V)} (hE : E ⊆ cliqueEdges) (hL : L ⊆ E)
    (bare : ∀ A, IsPureTriangle E A → Disjoint A L)
    (R : Finset V) (P : Finset (Finset V)) (hp : (↑P : Set (Finset V)).PairwiseDisjoint id)
    (hr : Disjoint R (P.biUnion id)) (ht : ∀ T ∈ P, T ∈ (graph E).cliqueFinset 4) :
    4*weight E L (R ∪ P.biUnion id)+3*R.card^2 ≤
      4*weight E L R + 3*(R ∪ P.biUnion id).card^2 + 8*Fintype.card V*P.card := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert T P hnot ih =>
    let Y := R ∪ P.biUnion id
    have sub : P ⊆ insert T P := subset_insert _ _
    have hpp : (↑P : Set (Finset V)).PairwiseDisjoint id :=
      fun _ ha _ hb he => hp (sub ha) (sub hb) he
    have hrr := hr.mono_right (biUnion_subset_biUnion_of_subset_left id sub)
    have prev := ih hpp hrr (fun _ h => ht _ (sub h))
    have hT := ht T (mem_insert_self _ _)
    have ds : Disjoint Y T := by
      apply disjoint_union_left.mpr
      refine ⟨hr.mono_right (fun x hx => mem_biUnion.mpr ⟨T,mem_insert_self _ _,hx⟩),?_⟩
      apply disjoint_left.mpr
      intro x hx hx'
      obtain ⟨U,hU,hxU⟩ := mem_biUnion.mp hx
      exact disjoint_left.mp (hp (sub hU) (mem_insert_self _ _) (fun he => hnot (he ▸ hU))) hxU hx'
    have cardYT : (Y ∪ T).card = Y.card+4 := by
      rw [card_union_of_disjoint ds,(SimpleGraph.mem_cliqueFinset_iff.mp hT).2]
    have ub := card_le_univ (Y ∪ T)
    rw [cardYT] at ub
    have add := four_weight_step hE hL bare Y T hT
    rw [biUnion_insert,card_insert_of_notMem hnot]
    rw [show R ∪ (id T ∪ P.biUnion id) = Y ∪ T by simp [Y,union_left_comm,union_comm],cardYT]
    change 4*weight E L Y+3*R.card^2 ≤ 4*weight E L R+3*Y.card^2+8*Fintype.card V*P.card at prev
    nlinarith only [prev,add,ub]

#print axioms four_weight_step
#print axioms four_peel

end TuzaSplit.WeightedCore
