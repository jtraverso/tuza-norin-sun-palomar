module

public import CoreExchange
public import DenseBipartiteLeave
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Nat.Sqrt

@[expose] public section


namespace TuzaSplit.CoreCutBudget

open Finset TuzaSplit.SplitResidual TuzaSplit.PackingLeave
open TuzaSplit.CoreExchange TuzaSplit.ResidualGraph TuzaSplit.DenseBipartiteLeave
open scoped Sym2

variable {V : Type*} [DecidableEq V] [Fintype V]

omit [Fintype V] in
private theorem sum_inter_card (P : Finset (Finset (Sym2 V))) (AC : Finset (Sym2 V))
    (h : (↑P : Set (Finset (Sym2 V))).PairwiseDisjoint id) :
    (∑ T ∈ P, (T ∩ AC).card) = ((used P) ∩ AC).card := by
  have he : P.biUnion (fun T => T ∩ AC) = used P ∩ AC := by
    ext e
    simp only [used,mem_biUnion,mem_inter,id_eq]
    constructor
    · rintro ⟨T,hT,he,hac⟩
      exact ⟨⟨T,hT,he⟩,hac⟩
    · rintro ⟨⟨T,hT,he⟩,hac⟩
      exact ⟨T,hT,he,hac⟩
  rw [←he,card_biUnion]
  intro T ht U hu hne
  exact ((h ht hu hne).mono_left inter_subset_left).mono_right inter_subset_left

private theorem assemble_budget {E : Finset (Sym2 V)} {Q : Finset (Finset (Sym2 V))}
    (hQ : PurePacking E Q) (cut : V → Bool) (W A : Finset (Sym2 V))
    (hfree : internal (leave E Q) cut ⊆ W ∪ A)
    (htri : ∀ T ∈ Q, (internal T cut).card ≤ 1+(T ∩ W).card+2*(T ∩ A).card) :
    (internal E cut).card ≤ Q.card + W.card + 2*A.card := by
  let U := used Q
  let H := leave E Q
  have hc : internal E cut ⊆ internal H cut ∪ Q.biUnion (fun T => internal T cut) := by
    intro e he
    obtain ⟨heE,hecut⟩ := mem_filter.mp he
    by_cases h : e ∈ U
    · obtain ⟨T,hT,heT⟩ := mem_biUnion.mp h
      exact mem_union_right _ (mem_biUnion.mpr ⟨T,hT,mem_filter.mpr ⟨heT,hecut⟩⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨heE,h⟩,hecut⟩)
  have hs : (internal E cut).card ≤ (internal H cut).card + ∑ T ∈ Q, (internal T cut).card :=
    (card_le_card hc).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have hF : internal H cut ⊆ (H ∩ W) ∪ (H ∩ A) := by
    intro e he
    rcases mem_union.mp (hfree he) with hw | ha
    · exact mem_union_left _ (mem_inter.mpr ⟨(mem_filter.mp he).1,hw⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨(mem_filter.mp he).1,ha⟩)
  have hf := (card_le_card hF).trans (card_union_le _ _)
  have hsum := sum_le_sum htri
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at hsum
  rw [←mul_sum,sum_inter_card Q W hQ.2,sum_inter_card Q A hQ.2] at hsum
  change (∑ T ∈ Q, (internal T cut).card) ≤ Q.card+(U ∩ W).card+2*(U ∩ A).card at hsum
  have hsep : Disjoint H U :=
    disjoint_left.mpr (fun _ he hu => (mem_sdiff.mp he).2 hu)
  have sync (S : Finset (Sym2 V)) : (H ∩ S).card + (U ∩ S).card ≤ S.card := by
    have h' : Disjoint (H ∩ S) (U ∩ S) := (hsep.mono_left inter_subset_left).mono_right
      inter_subset_left
    rw [←card_union_of_disjoint h']
    exact card_le_card (union_subset inter_subset_right inter_subset_right)
  have hw := sync W
  have ha := sync A
  omega

omit [Fintype V] in
private theorem swap_left (a b c : V) : pure a b c = pure b a c := by
  ext e
  simp only [SplitResidual.pure,mem_insert,mem_singleton,Sym2.eq_swap (a := b) (b := a)]
  tauto

omit [Fintype V] in
private theorem swap_right (a b c : V) : pure a b c = pure a c b := by
  ext e
  simp only [SplitResidual.pure,mem_insert,mem_singleton,Sym2.eq_swap (a := c) (b := b)]
  tauto

private theorem internal_mono_triangle (cut : V → Bool) {x y z : V}
    (hxy : cut x = cut y) (hxz : cut x = cut z) :
    internal (pure x y z) cut = pure x y z := by
  apply Subset.antisymm (filter_subset _ _)
  intro e he
  simp only [SplitResidual.pure,mem_insert,mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · exact mem_internal_pair.mpr ⟨by simp [SplitResidual.pure],hxy⟩
  · exact mem_internal_pair.mpr ⟨by simp [SplitResidual.pure],hxz⟩
  · exact mem_internal_pair.mpr ⟨by simp [SplitResidual.pure],hxy.symm.trans hxz⟩

/-- The cut pays one edge per packed triangle. The two extra edges of
a monochromatic triangle are charged to the arm or exceptional budgets. -/
theorem cut_budget_of_payments {E : Finset (Sym2 V)} {Q : Finset (Finset (Sym2 V))}
    (hQ : PurePacking E Q) (cut : V → Bool) (A : Finset V) (W : Finset (Sym2 V))
    (hfree : internal (leave E Q) cut ⊆ W ∪ triangleEdges A)
    (hcore : ∀ x y z, pure x y z ∈ Q → cut x = cut y → cut x = cut z →
      x ∈ A ∨ y ∈ A ∨ z ∈ A)
    (harm : ∀ x ∈ A, ∀ y ∉ A, ∀ z ∉ A, pure x y z ∈ Q →
      cut x = cut y → cut x = cut z → s(x,y) ∈ W ∧ s(x,z) ∈ W) :
    (internal E cut).card ≤ Q.card + W.card + 2*(triangleEdges A).card := by
  classical
  apply assemble_budget hQ cut W (triangleEdges A) hfree
  intro T hT
  suffices helper : ∀ x y z, pure x y z ∈ Q → cut x = cut y → cut x = cut z → x ∈ A →
      (internal (pure x y z) cut).card ≤
        1+((pure x y z) ∩ W).card+2*((pure x y z) ∩ triangleEdges A).card by
    obtain ⟨_,x,y,z,_,_,_,rfl⟩ := hQ.1 T hT
    by_cases hm : cut x = cut y ∧ cut x = cut z
    · obtain hx | hy | hz := hcore x y z hT hm.1 hm.2
      · exact helper x y z hT hm.1 hm.2 hx
      · rw [swap_left]
        exact helper y x z (swap_left x y z ▸ hT) hm.1.symm (hm.1.symm.trans hm.2) hy
      · rw [swap_right x y z,swap_left x z y]
        have hT' : pure z x y ∈ Q := (swap_left x z y) ▸ ((swap_right x y z) ▸ hT)
        exact helper z x y hT' hm.2.symm (hm.2.symm.trans hm.1) hz
    · exact (mixed_triangle_charge cut x y z hm).trans (by omega)
  intro x y z hxyz hxy hxz hx
  rw [internal_mono_triangle cut hxy hxz, triangle_card (hQ.1 _ hxyz)]
  have nd {a b : V} (he : s(a,b) ∈ pure x y z) : a ≠ b := by
    obtain ⟨_,u,v,w,huv,huw,hvw,h⟩ := hQ.1 _ hxyz
    rw [h] at he
    simp only [SplitResidual.pure,mem_insert,mem_singleton] at he
    have hp : ¬s(a,b).IsDiag := by
      rcases he with h | h | h <;> rw [h,Sym2.mk_isDiag_iff] <;> assumption
    exact Sym2.mk_isDiag_iff.not.mp hp
  have inside {v : V} (hv : v ∈ A) (he : s(x,v) ∈ pure x y z) :
      1 ≤ ((pure x y z) ∩ triangleEdges A).card := by
    apply card_pos.mpr
    exact ⟨s(x,v),mem_inter.mpr ⟨he,mem_filter.mpr
      ⟨mk_mem_sym2_iff.mpr ⟨hx,hv⟩, Sym2.mk_isDiag_iff.not.mpr (nd he)⟩⟩⟩
  by_cases hy : y ∈ A
  · have h := inside hy (by simp [SplitResidual.pure])
    omega
  by_cases hz : z ∈ A
  · have h := inside hz (by simp [SplitResidual.pure])
    omega
  obtain ⟨hyW,hzW⟩ := harm x hx y hy z hz hxyz hxy hxz
  have he : s(x,y) ≠ s(x,z) := by
    intro h
    rcases (Sym2.mk_eq_mk_iff (p := (x,y)) (q := (x,z))).mp h with e | e
    · exact nd (show s(y,z) ∈ pure x y z by simp [SplitResidual.pure]) (congrArg Prod.snd e)
    · exact nd (show s(x,z) ∈ pure x y z by simp [SplitResidual.pure]) (congrArg Prod.fst e)
  have hs : ({s(x,y),s(x,z)} : Finset (Sym2 V)) ⊆ pure x y z ∩ W := by
    intro e he'
    simp only [mem_insert,mem_singleton] at he'
    rcases he' with rfl | rfl
    · exact mem_inter.mpr ⟨by simp [SplitResidual.pure],hyW⟩
    · exact mem_inter.mpr ⟨by simp [SplitResidual.pure],hzW⟩
  have h := card_le_card hs
  rw [card_pair he] at h
  omega

def crossHoles (H : Finset (Sym2 V)) (L R : Finset V) : Finset (V × V) :=
  (L ×ˢ R).filter fun p => pairEdge p ∉ H

omit [Fintype V] in
private theorem inside_budget (A : Finset V) : 2*(triangleEdges A).card ≤ A.card^2 := by
  have he : triangleEdges A = A.offDiag.image Sym2.mk.uncurry := by
    ext e
    constructor
    · intro h
      induction e using Sym2.inductionOn with
      | _ x y =>
        have hh : (x ∈ A ∧ y ∈ A) ∧ x ≠ y := by
          simpa only [triangleEdges,mem_filter,mk_mem_sym2_iff,Sym2.mk_isDiag_iff] using h
        exact mem_image.mpr ⟨(x,y), mem_offDiag.mpr ⟨hh.1.1,hh.1.2,hh.2⟩,rfl⟩
    · rintro h
      obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp h
      obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp hxy
      exact mem_filter.mpr ⟨mk_mem_sym2_iff.mpr ⟨hx,hy⟩,Sym2.mk_isDiag_iff.not.mpr hne⟩
  rw [he,Sym2.two_mul_card_image_offDiag,pow_two,←card_product]
  apply card_le_card
  intro p hp
  obtain ⟨hx,hy,_⟩ := mem_offDiag.mp hp
  exact mem_product.mpr ⟨hx,hy⟩

/-- Extension of the core bipartition to the original residual, with
all paid exceptional edges counted in the same cut. -/
theorem core_cut {E : Finset (Sym2 V)} (hE : E ⊆ cliqueEdges)
    {Q : Finset (Finset (Sym2 V))} (hQ : PurePacking E Q)
    (hm : ∀ Z, PurePacking E Z → Z.card ≤ Q.card)
    (L R : Finset V) (hLR : Disjoint L R)
    (indL : ∀ x ∈ L, ∀ y ∈ L, s(x,y) ∉ leave E Q)
    (indR : ∀ x ∈ R, ∀ y ∈ R, s(x,y) ∉ leave E Q)
    (hcL : CommonCentres (leave E Q) L R) (hcR : CommonCentres (leave E Q) R L) :
    ∃ cut : V → Bool, (internal E cut).card ≤ Q.card +
      (univ \ (L ∪ R)).card * (crossHoles (leave E Q) L R).card.sqrt +
      (univ \ (L ∪ R)).card^2 := by
  classical
  let H := leave E Q
  let X := (univ : Finset V) \ (L ∪ R)
  let arL (x : V) := L.filter (Arm E Q L x)
  let arR (x : V) := R.filter (Arm E Q R x)
  let chooseL (x : V) := (arL x).card ≤ (arR x).card
  let pick (x : V) := if chooseL x then arL x else arR x
  let cut (x : V) : Bool := if x ∈ L then false else if x ∈ R then true else !(decide (chooseL x))
  let W := X.biUnion (fun x => (pick x).image (fun v => s(x,v)))
  let holes := crossHoles H L R
  have xnotL {x : V} (hx : x ∈ X) : x ∉ L :=
    fun h => (mem_sdiff.mp hx).2 (mem_union_left _ h)
  have xnotR {x : V} (hx : x ∈ X) : x ∉ R :=
    fun h => (mem_sdiff.mp hx).2 (mem_union_right _ h)
  have cor {x : V} (hx : x ∉ X) : x ∈ L ∨ x ∈ R := by
    by_contra! hh
    exact hx (mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_union.mp h).elim hh.1 hh.2⟩)
  have cutL {x : V} (hx : x ∈ L) : cut x = false := by simp [cut,hx]
  have cutR {x : V} (hx : x ∈ R) : cut x = true := by
    have hn : x ∉ L := fun h => disjoint_left.mp hLR h hx
    simp [cut,hn,hx]
  have toL {x : V} (hx : x ∉ X) (h : cut x = false) : x ∈ L := by
    rcases cor hx with hx | hx
    · exact hx
    · rw [cutR hx] at h
      contradiction
  have toR {x : V} (hx : x ∉ X) (h : cut x = true) : x ∈ R := by
    rcases cor hx with hx | hx
    · rw [cutL hx] at h
      contradiction
    · exact hx
  have payL {x y : V} (hx : x ∈ X) (ha : Arm E Q L x y) (hs : cut x = cut y) :
      s(x,y) ∈ W := by
    have hchoose : chooseL x := by
      rw [cutL ha.1] at hs
      simpa [cut,xnotL hx,xnotR hx] using hs
    have hp : y ∈ pick x := by simp [pick,hchoose,arL,ha.1,ha]
    exact mem_biUnion.mpr ⟨x,hx,mem_image_of_mem _ hp⟩
  have payR {x y : V} (hx : x ∈ X) (ha : Arm E Q R x y) (hs : cut x = cut y) :
      s(x,y) ∈ W := by
    have hchoose : ¬chooseL x := by
      rw [cutR ha.1] at hs
      simpa [cut,xnotL hx,xnotR hx] using hs
    have hp : y ∈ pick x := by simp [pick,hchoose,arR,ha.1,ha]
    exact mem_biUnion.mpr ⟨x,hx,mem_image_of_mem _ hp⟩
  have hfree : internal H cut ⊆ W ∪ triangleEdges X := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨hh,hs⟩ := mem_internal_pair.mp he
      have hFree {a b : V} (ha : a ∈ X) (hb : b ∉ X)
          (h : s(a,b) ∈ H) (hcut : cut a = cut b) : s(a,b) ∈ W := by
        rcases cor hb with hb | hb
        · exact payL ha ⟨hb,Or.inl h⟩ hcut
        · exact payR ha ⟨hb,Or.inl h⟩ hcut
      by_cases hx : x ∈ X
      · by_cases hy : y ∈ X
        · exact mem_union_right _ (mem_filter.mpr
            ⟨mk_mem_sym2_iff.mpr ⟨hx,hy⟩,(mem_filter.mp (hE (sdiff_subset hh))).2⟩)
        · exact mem_union_left _ (hFree hx hy hh hs)
      · by_cases hy : y ∈ X
        · rw [Sym2.eq_swap]
          exact mem_union_left _ (hFree hy hx (by rwa [Sym2.eq_swap]) hs.symm)
        · cases htx : cut x
          · exact (indL x (toL hx htx) y (toL hy (hs.symm.trans htx)) hh).elim
          · exact (indR x (toR hx htx) y (toR hy (hs.symm.trans htx)) hh).elim
  have hcore : ∀ x y z, pure x y z ∈ Q → cut x = cut y → cut x = cut z →
      x ∈ X ∨ y ∈ X ∨ z ∈ X := by
    intro x y z hT hxy hxz
    by_contra! h
    have hne (u v : V) (he : s(u,v) ∈ pure x y z) : u ≠ v :=
      Sym2.mk_isDiag_iff.not.mp (mem_filter.mp (hE ((hQ.1 _ hT).1 he))).2
    have hxy' := hne x y (by simp [SplitResidual.pure])
    have hxz' := hne x z (by simp [SplitResidual.pure])
    have hyz' := hne y z (by simp [SplitResidual.pure])
    cases hx : cut x
    · exact no_triangle_on_side hQ hm hLR hcL (toL h.1 hx)
        (toL h.2.1 (hxy.symm.trans hx)) (toL h.2.2 (hxz.symm.trans hx)) hxy' hxz' hyz' hT
    · exact no_triangle_on_side hQ hm hLR.symm hcR (toR h.1 hx)
        (toR h.2.1 (hxy.symm.trans hx)) (toR h.2.2 (hxz.symm.trans hx)) hxy' hxz' hyz' hT
  have harm : ∀ x ∈ X, ∀ y ∉ X, ∀ z ∉ X, pure x y z ∈ Q →
      cut x = cut y → cut x = cut z → s(x,y) ∈ W ∧ s(x,z) ∈ W := by
    intro x hx y hy z hz hT hxy hxz
    have hyz : y ≠ z := Sym2.mk_isDiag_iff.not.mp (mem_filter.mp
      (hE ((hQ.1 _ hT).1 (by simp [SplitResidual.pure])))).2
    have hT' : pure x z y ∈ Q := swap_right x y z ▸ hT
    cases h : cut x
    · have hy' := toL hy (hxy.symm.trans h)
      have hz' := toL hz (hxz.symm.trans h)
      exact ⟨payL hx ⟨hy',Or.inr ⟨z,hz',hyz,hT⟩⟩ hxy,
        payL hx ⟨hz',Or.inr ⟨y,hy',hyz.symm,hT'⟩⟩ hxz⟩
    · have hy' := toR hy (hxy.symm.trans h)
      have hz' := toR hz (hxz.symm.trans h)
      exact ⟨payR hx ⟨hy',Or.inr ⟨z,hz',hyz,hT⟩⟩ hxy,
        payR hx ⟨hz',Or.inr ⟨y,hy',hyz.symm,hT'⟩⟩ hxz⟩
  have hs (x : V) (hx : x ∈ X) : (pick x).card ≤ holes.card.sqrt := by
    have hrect : arL x ×ˢ arR x ⊆ holes := by
      rintro ⟨a,b⟩ h
      obtain ⟨ha,hb⟩ := mem_product.mp h
      obtain ⟨haL,ha⟩ := mem_filter.mp ha
      obtain ⟨hbR,hb⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨mem_product.mpr ⟨haL,hbR⟩,
        no_cross_edge hE hQ hm hLR hcL hcR (xnotL hx) (xnotR hx) ha hb⟩
    have hp := card_le_card hrect
    rw [card_product] at hp
    apply Nat.le_sqrt.mpr
    have hmin : (pick x).card = min (arL x).card (arR x).card := by
      by_cases h : chooseL x
      · simp [pick,h,min_eq_left h]
      · have hr : (arR x).card ≤ (arL x).card := le_of_not_ge h
        simp [pick,h,min_eq_right hr]
    rw [hmin]
    exact (Nat.mul_le_mul (min_le_left _ _) (min_le_right _ _)).trans hp
  have hW : W.card ≤ X.card*holes.card.sqrt := by
    calc
      _ ≤ ∑ x ∈ X, ((pick x).image (fun v => s(x,v))).card := card_biUnion_le
      _ ≤ ∑ _ ∈ X, holes.card.sqrt := sum_le_sum (fun x hx => card_image_le.trans (hs x hx))
      _ = _ := by simp
  have htotal := cut_budget_of_payments hQ cut X W hfree hcore harm
  have hinside := inside_budget X
  refine ⟨cut,?_⟩
  change (internal E cut).card ≤ Q.card + X.card*holes.card.sqrt + X.card^2
  omega

#print axioms cut_budget_of_payments
#print axioms core_cut

end TuzaSplit.CoreCutBudget
