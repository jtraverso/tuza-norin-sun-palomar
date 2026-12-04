module

public import ResidualPrices
public import BlockCutLift

@[expose] public section


namespace TuzaSplit.BlockCutAssembly

open Finset TuzaSplit.SplitResidual TuzaSplit.ResidualGraph TuzaSplit.WeightedCore
open TuzaSplit.ResidualPrices
open scoped Sym2

universe u

variable {V : Type u} [DecidableEq V] [Fintype V]

private def restricted (E : Finset (Sym2 V)) (X : Finset V) : Finset (Sym2 ↥X) :=
  cliqueEdges.filter fun e => e.map Subtype.val ∈ E

omit [Fintype V] in
private theorem mem_restricted {E : Finset (Sym2 V)} {X : Finset V} {x y : ↥X} :
    s(x,y) ∈ restricted E X ↔ s(x.val,y.val) ∈ E ∧ x ≠ y := by
  simp [restricted,cliqueEdges,Sym2.mk_isDiag_iff,and_comm]

private theorem map_internal {E : Finset (Sym2 V)} (hE : E ⊆ cliqueEdges)
    (X : Finset V) (c : ↥X → Bool) :
    ((internal (restricted E X) c).map (Function.Embedding.subtype (· ∈ X)).sym2Map) =
      internal (induced E X) (fun x => if h : x ∈ X then c ⟨x,h⟩ else false) := by
  classical
  ext e
  induction e using Sym2.inductionOn with
  | _ x y =>
    constructor
    · intro he
      obtain ⟨p,hp,hpeq⟩ := mem_map.mp he
      induction p using Sym2.inductionOn with
      | _ a b =>
        have heq : s(a.val,b.val) = s(x,y) := hpeq
        rw [←heq]
        obtain ⟨hab,hc⟩ := mem_internal_pair.mp hp
        have habE := (mem_restricted.mp hab).1
        exact mem_internal_pair.mpr ⟨mem_induced_pair.mpr ⟨habE,a.2,b.2⟩,by
          simpa only [dite_eq_left a.2,dite_eq_left b.2] using hc⟩
    · intro he
      obtain ⟨hxy,hc⟩ := mem_internal_pair.mp he
      obtain ⟨hxy,hx,hy⟩ := mem_induced_pair.mp hxy
      have hne := Sym2.mk_isDiag_iff.not.mp (mem_filter.mp (hE hxy)).2
      let a : ↥X := ⟨x,hx⟩
      let b : ↥X := ⟨y,hy⟩
      have hab : a ≠ b := fun h => hne (congrArg Subtype.val h)
      have hc' : c a = c b := by simpa only [dite_eq_left hx,dite_eq_left hy] using hc
      exact mem_map.mpr ⟨s(a,b),mem_internal_pair.mpr ⟨mem_restricted.mpr ⟨hxy,hab⟩,hc'⟩,rfl⟩

private theorem card_restricted {E : Finset (Sym2 V)} (hE : E ⊆ cliqueEdges)
    (X : Finset V) : (restricted E X).card = (induced E X).card := by
  have h := congrArg Finset.card (map_internal hE X (fun _ => false))
  simp [internal] at h
  exact h

theorem exterior_cut (X : Finset V) (ns : NorinSun ↥X)
    {E L : Finset (Sym2 V)} (hE : E ⊆ cliqueEdges) (hL : L ⊆ E)
    (hfree : ∀ A, IsPureTriangle E A → Disjoint A L) :
    ∃ c : V → Bool, 4*((internal (induced E X) c).card+(induced L X).card) ≤ X.card^2 := by
  let E' := restricted E X
  let L' := restricted L X
  have hE' : E' ⊆ cliqueEdges := filter_subset _ _
  have hL' : L' ⊆ E' := by
    intro e he
    obtain ⟨h1,h2⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨h1,hL h2⟩
  have hI : TriangleIndependent E' L' := by
    intro a b c ht
    obtain ⟨he,x,y,z,hxy,hxz,hyz,h⟩ := ht
    have he' : pure x y z ⊆ E' := by rwa [h] at he
    have hs (a b : ↥X) (h : s(a,b) ∈ pure x y z) : s(a.val,b.val) ∈ E :=
      (mem_restricted.mp (he' h)).1
    have ht' : IsPureTriangle E (pure x.val y.val z.val) := by
      refine ⟨?_,x.val,y.val,z.val,fun h => hxy (Subtype.ext h),
        fun h => hxz (Subtype.ext h),fun h => hyz (Subtype.ext h),rfl⟩
      intro e he
      simp only [SplitResidual.pure,mem_insert,mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · exact hs x y (by simp [SplitResidual.pure])
      · exact hs x z (by simp [SplitResidual.pure])
      · exact hs y z (by simp [SplitResidual.pure])
    have hdis : Disjoint (pure x y z) L' := by
      refine disjoint_left.mpr ?_
      intro e he he'
      induction e using Sym2.inductionOn with
      | _ u v =>
        have hm : s(u.val,v.val) ∈ pure x.val y.val z.val := by
          simp only [SplitResidual.pure,mem_insert,mem_singleton] at he ⊢
          exact he.imp (congrArg (Sym2.map Subtype.val))
            (Or.imp (congrArg (Sym2.map Subtype.val)) (congrArg (Sym2.map Subtype.val)))
        exact disjoint_left.mp (hfree _ ht') hm (mem_restricted.mp he').1
    have hw : Disjoint (pure a b c) L' := by rwa [h]
    have hab : s(a,b) ∉ L' := disjoint_left.mp hw (by simp [SplitResidual.pure])
    have hac : s(a,c) ∉ L' := disjoint_left.mp hw (by simp [SplitResidual.pure])
    exact ⟨fun h => hab h.1,fun h => hab h.1,fun h => hac h.1⟩
  obtain ⟨c,hc⟩ := ns E' hE' L' hL' hI
  let c' (x : V) : Bool := if h : x ∈ X then c ⟨x,h⟩ else false
  have he : (internal E' c).card = (internal (induced E X) c').card := by
    have he := congrArg Finset.card (map_internal hE X c)
    rwa [card_map] at he
  have hLcard : L'.card = (induced L X).card := card_restricted (hL.trans hE) X
  rw [he,hLcard,Fintype.card_coe X] at hc
  exact ⟨c',hc⟩

/-- The same marked matching yields its full saving at every block. -/
theorem paid_cut
    (ns : ∀ (U : Type u) [DecidableEq U] [Fintype U], NorinSun U)
    {E L : Finset (Sym2 V)} (hE : E ⊆ cliqueEdges) (hL : L ⊆ E)
    (hfree : ∀ A, IsPureTriangle E A → Disjoint A L)
    (B : Finset (Finset V)) (hB : B ⊆ (graph E).cliqueFinset 4)
    (hd : (↑B : Set (Finset V)).PairwiseDisjoint id)
    (M : Finset (Sym2 V)) (hM : M ⊆ L)
    (hm : (↑M : Set (Sym2 V)).PairwiseDisjoint Sym2.toFinset)
    (havoid : ∀ e ∈ M, Disjoint e.toFinset (B.biUnion id)) :
    ∃ c, 4*((internal E c).card+L.card)+4*B.card*(M.card+2) ≤ (Fintype.card V)^2 := by
  let U := B.biUnion id
  let X := (univ : Finset V) \ U
  let P := M.image Sym2.toFinset
  have hPc : P.card = M.card := by
    apply card_image_of_injOn
    intro e _ f _ h
    exact Sym2.ext (fun v => by
      rw [←Sym2.mem_toFinset,←Sym2.mem_toFinset,h])
  have hp : (↑P : Set (Finset V)).PairwiseDisjoint id := by
    intro R hR T hT hne
    obtain ⟨e,he,rfl⟩ := mem_image.mp hR
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hT
    exact hm he hf (fun h => hne (congrArg Sym2.toFinset h))
  have hpairs : ∀ R ∈ P, R.card = 2 ∧ R ⊆ X ∧ ∀ a ∈ R, ∀ b ∈ R, a ≠ b → s(a,b) ∈ L := by
    intro R hR
    obtain ⟨e,he,rfl⟩ := mem_image.mp hR
    have hL' := hM he
    have he' := (mem_filter.mp (hE (hL hL'))).2
    refine ⟨Sym2.card_toFinset_of_not_isDiag e he',?_,?_⟩
    · intro v hv
      exact mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp (havoid e he) hv⟩
    · intro a ha b hb hab
      induction e using Sym2.inductionOn with
      | _ x y =>
        simp only [Sym2.toFinset_mk_eq,mem_insert,mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact (hab rfl).elim
        · exact hL'
        · rwa [Sym2.eq_swap]
        · exact (hab rfl).elim
  obtain ⟨c,hc⟩ := exterior_cut X (ns ↥X) hE hL hfree
  have hU : U.card = B.card*4 := VertexReservations.card_vertices hd
    (fun _ ht => (SimpleGraph.mem_cliqueFinset_iff.mp (hB ht)).2)
  have hxU : Disjoint X U := disjoint_left.mpr (fun _ h => (mem_sdiff.mp h).2)
  have hku := card_sdiff_add_card_eq_card (subset_univ U)
  have hku : X.card+4*B.card = Fintype.card V := by
    change X.card+U.card = Fintype.card V at hku
    rw [hU,Nat.mul_comm] at hku
    exact hku
  have hu : X ∪ U = univ := sdiff_union_of_subset (subset_univ U)
  obtain ⟨c',_,hpay⟩ := BlockCutLift.extend_blocks hE hL hfree X P hp hpairs c hc
    B hd hxU (fun _ ht => SimpleGraph.mem_cliqueFinset_iff.mp (hB ht))
  change 4*((internal (induced E (X ∪ U)) c').card+(induced L (X ∪ U)).card)+
    4*B.card*(P.card+2) ≤ (X.card+4*B.card)^2 at hpay
  rw [hu,hku,hPc] at hpay
  exact ⟨c',by simpa [induced] using hpay⟩

#print axioms exterior_cut
#print axioms paid_cut

end TuzaSplit.BlockCutAssembly
