module

public import ExplicitBoundPaths
public import ExplicitBoundSampling
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Cast
public import PackingLeave
public import Mathlib.Data.ZMod.Basic

public section

namespace TuzaSplit.ExplicitBound

open Finset SimpleGraph SplitResidual ResidualGraph PackingLeave
open scoped Sym2

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The zero-sum triples of a cyclically labelled clique leave at most one
unused pair per vertex. This is the clique-packing bound used in (5). -/
theorem cyclic_clique_packing (E : Finset (Sym2 V)) (B : Finset V)
    (complete : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → s(a,b) ∈ E) :
    ∃ P, BlockPacking E B P ∧ B.card.choose 2 ≤ 3 * P.card + B.card := by
  classical
  by_cases hB : B.Nonempty
  · have : NeZero B.card := ⟨(card_pos.mpr hB).ne'⟩
    let f : ↥B ≃ ZMod B.card := Fintype.equivOfCardEq ((Fintype.card_coe B).trans (ZMod.card _).symm)
    let w (v : V) : ZMod B.card := if h : v ∈ B then f ⟨v,h⟩ else 0
    have hw {v : V} (h : v ∈ B) : w v = f ⟨v,h⟩ := dite_eq_left h
    have winj {a b : V} (ha : a ∈ B) (hb : b ∈ B) (h : w a = w b) : a = b :=
      congrArg Subtype.val (f.injective ((hw ha).symm.trans (h.trans (hw hb))))
    let P := (B.powersetCard 3).filter (fun T => ∑ v ∈ T, w v = 0)
    have unpack {T : Finset V} (h : T ∈ P) :
        (T ⊆ B ∧ T.card = 3) ∧ ∑ v ∈ T, w v = 0 := by
      simpa only [P, mem_filter, mem_powersetCard] using h
    have hcliques : P ⊆ (graph E).cliqueFinset 3 := by
      intro T hT
      obtain ⟨⟨hsub,hcard⟩,_⟩ := unpack hT
      exact mem_cliqueFinset_iff.mpr ⟨fun a ha b hb hne =>
        ⟨complete a (hsub ha) b (hsub hb) hne, hne⟩, hcard⟩
    have third {T : Finset V} (hT : T ∈ P) {a b : V} (ha : a ∈ T) (hb : b ∈ T)
        (hab : a ≠ b) : ∃ c ∈ B, T = {a,b,c} ∧ w c = -(w a + w b) := by
      obtain ⟨⟨hsub,hcard⟩,hsum⟩ := unpack hT
      have hs : ({a,b} : Finset V) ⊆ T := by
        intro v hv
        rcases mem_insert.mp hv with rfl | hv
        · exact ha
        · exact (mem_singleton.mp hv).symm ▸ hb
      have hone : (T \ {a,b}).card = 1 := by rw [card_sdiff_of_subset hs, hcard]; simp [hab]
      obtain ⟨c,hc⟩ := card_eq_one.mp hone
      have hcm : c ∈ T \ {a,b} := by rw [hc]; simp
      obtain ⟨hct,hne⟩ := mem_sdiff.mp hcm
      have hac : a ≠ c := fun h => hne (by simp [h])
      have hbc : b ≠ c := fun h => hne (by simp [h])
      have hsplit : T = {a,b,c} := by
        calc
          T = (T \ {a,b}) ∪ {a,b} := (sdiff_union_of_subset hs).symm
          _ = _ := by rw [hc]; ext v; simp; tauto
      rw [hsplit] at hsum
      have hzero : w a + w b + w c = 0 := by
        simpa [hac,hbc,hab, add_assoc] using hsum
      exact ⟨c,hsub hct,hsplit,eq_neg_of_add_eq_zero_right hzero⟩
    have hsep (T : Finset V) (hT : T ∈ P) (U : Finset V) (hU : U ∈ P) (hne : T ≠ U) :
        (T ∩ U).card ≤ 1 := by
      apply card_le_one.mpr
      intro a ha b hb
      by_contra! hab
      obtain ⟨c,hc,hTc,hwc⟩ := third hT (mem_inter.mp ha).1 (mem_inter.mp hb).1 hab
      obtain ⟨d,hd,hUd,hwd⟩ := third hU (mem_inter.mp ha).2 (mem_inter.mp hb).2 hab
      exact hne (hTc.trans ((winj hc hd (hwc.trans hwd.symm)) ▸ hUd.symm))
    have hp : BlockPacking E B P := ⟨fun T ht => ⟨hcliques ht,(unpack ht).1.1⟩,
      fun T hT U hU h => hsep T hT U hU h⟩
    obtain ⟨hpack, hpackCard⟩ := of_vertex_packing E P hcliques hsep
    let packed := used (P.image triangleEdges)
    let bad (a : ↥B) : Sym2 V := s(a.val, (f.symm (-(f a + f a))).val)
    have hcover : triangleEdges B ⊆ packed ∪ B.attach.image bad := by
      intro edge he
      induction edge using Sym2.inductionOn with
      | _ a b =>
        obtain ⟨⟨ha,hb⟩,hab⟩ := (by simpa only [triangleEdges, mem_filter,
          mk_mem_sym2_iff, Sym2.mk_isDiag_iff] using he : (a ∈ B ∧ b ∈ B) ∧ a ≠ b)
        let c := f.symm (-(w a + w b))
        have hc : w c.val = -(w a + w b) := (hw c.2).trans (f.apply_symm_apply _)
        have hz : w a + w b + w c.val = 0 := by rw [hc, add_neg_cancel]
        by_cases hac : a = c.val
        · have hbad : w b = -(w a + w a) := eq_neg_of_add_eq_zero_right (by
            rw [← hac] at hz
            simpa [add_right_comm] using hz)
          have hpair : s(a,b) = bad ⟨a,ha⟩ := by
            have hb' : b = (f.symm (-(f ⟨a,ha⟩ + f ⟨a,ha⟩))).val := by
              have hh : (⟨b,hb⟩ : ↥B) = f.symm (-(f ⟨a,ha⟩ + f ⟨a,ha⟩)) := by
                apply f.injective
                rw [f.apply_symm_apply, ← hw hb, ← hw ha]
                exact hbad
              exact congrArg Subtype.val hh
            change s(a,b) = s(a,(f.symm (-(f ⟨a,ha⟩ + f ⟨a,ha⟩))).val)
            rw [← hb']
          exact mem_union_right _ (mem_image.mpr ⟨⟨a,ha⟩,mem_attach _ _,hpair.symm⟩)
        by_cases hbc : b = c.val
        · have hbad : w a = -(w b + w b) := eq_neg_of_add_eq_zero_left (by
            rw [← hbc] at hz
            simpa [add_assoc] using hz)
          have ha' : a = (f.symm (-(f ⟨b,hb⟩ + f ⟨b,hb⟩))).val := by
            have hh : (⟨a,ha⟩ : ↥B) = f.symm (-(f ⟨b,hb⟩ + f ⟨b,hb⟩)) := by
              apply f.injective
              rw [f.apply_symm_apply, ← hw ha, ← hw hb]
              exact hbad
            exact congrArg Subtype.val hh
          have hpair : s(a,b) = bad ⟨b,hb⟩ := by
            change s(a,b) = s(b,(f.symm (-(f ⟨b,hb⟩ + f ⟨b,hb⟩))).val)
            rw [← ha', Sym2.eq_swap]
          exact mem_union_right _ (mem_image.mpr ⟨⟨b,hb⟩,mem_attach _ _,hpair.symm⟩)
        · have ht : ({a,b,c.val} : Finset V) ∈ P := by
            refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩
            · intro v hv
              simp only [mem_insert, mem_singleton] at hv
              rcases hv with rfl | rfl | rfl
              · exact ha
              · exact hb
              · exact c.2
            · simp [hab,hac,hbc]
            · simpa [hab,hac,hbc,add_assoc] using hz
          apply mem_union_left
          apply mem_biUnion.mpr
          refine ⟨triangleEdges {a,b,c.val},mem_image_of_mem _ ht,?_⟩
          simp [triangleEdges,hab]
    have hup := (card_le_card hcover).trans (card_union_le packed (B.attach.image bad))
    rw [unordered_pairs_card, card_used hpack, hpackCard] at hup
    have hbad := card_image_le (s := B.attach) (f := bad)
    rw [card_attach] at hbad
    exact ⟨P,hp,hup.trans (Nat.add_le_add_left hbad _)⟩
  · rw [not_nonempty_iff_eq_empty.mp hB]
    exact ⟨∅, ⟨by simp, by simp [Set.Pairwise]⟩, by simp⟩

#print axioms cyclic_clique_packing

/-- Combine the cyclic packings in the residual cliques. Both the edge
budget and the lower bound on the number of cliques use the same packing. -/
theorem cyclic_cluster_bounds {E : Finset (Sym2 V)} {Q : Finset (Finset (Sym2 V))}
    (C : Finset (Finset V)) (pairwise : (↑C : Set (Finset V)).PairwiseDisjoint id)
    (complete : ∀ B ∈ C, ∀ a ∈ B, ∀ b ∈ B, a ≠ b → s(a,b) ∈ E)
    (maximum : ∀ P, PurePacking E P → P.card ≤ Q.card) :
    let R := C.biUnion id
    (∑ B ∈ C, B.card.choose 2) ≤ 3 * Q.card + R.card ∧
      R.card * R.card ≤ C.card * (6 * Q.card + 3 * R.card) := by
  classical
  dsimp only
  choose P hP hsize using fun B (hB : B ∈ C) => cyclic_clique_packing E B (complete B hB)
  let packs (B : Finset V) := if h : B ∈ C then P B h else ∅
  have hp B (hB : B ∈ C) : BlockPacking E B (packs B) := by
    simpa [packs,hB] using hP B hB
  have hd : (↑C : Set (Finset V)).Pairwise (fun B A => (B ∩ A).card ≤ 1) := by
    intro B hB A hA hne
    have h := Finset.disjoint_iff_inter_eq_empty.mp (pairwise hB hA hne)
    change B ∩ A = ∅ at h
    simp [h]
  obtain ⟨U,hU,hUC⟩ := combine_block_packings C id packs hd hp
  have hR : (C.biUnion id).card = ∑ B ∈ C, B.card := card_biUnion pairwise
  have hsum : (∑ B ∈ C, B.card.choose 2) ≤ 3 * Q.card + (C.biUnion id).card := by
    calc
      _ ≤ ∑ B ∈ C, (3 * (packs B).card + B.card) := sum_le_sum (fun B hB => by
        simpa [packs,hB] using hsize B hB)
      _ = 3 * U.card + (C.biUnion id).card := by
        rw [sum_add_distrib, ← mul_sum, ← hUC, hR]
      _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left 3 (maximum U hU)) _
  refine ⟨hsum,?_⟩
  have hcardSq : (∑ B ∈ C, B.card^2) ≤ 6*Q.card + 3*(C.biUnion id).card := by
    have castEq (B : Finset V) : (B.card : ℝ)^2 = 2*(B.card.choose 2 : ℝ) + B.card := by
      rw [Nat.cast_choose_two]
      ring
    have hsReal : (∑ B ∈ C, (B.card.choose 2 : ℝ)) ≤
        3*(Q.card : ℝ) + ((C.biUnion id).card : ℝ) := by exact_mod_cast hsum
    have hRReal : ((C.biUnion id).card : ℝ) = ∑ B ∈ C, (B.card : ℝ) := by exact_mod_cast hR
    have hReal : (∑ B ∈ C, (B.card : ℝ)^2) ≤
        6*(Q.card : ℝ) + 3*((C.biUnion id).card : ℝ) := by
      simp_rw [castEq]
      rw [sum_add_distrib, ← mul_sum, ← hRReal]
      linarith only [hsReal]
    exact_mod_cast hReal
  have hCS : (∑ B ∈ C, B.card)^2 ≤ C.card * (∑ B ∈ C, B.card^2) := by
    simpa using sum_mul_sq_le_sq_mul_sq C (fun _ => (1 : ℕ)) (fun B => B.card)
  rw [hR] at hcardSq
  rw [hR, ← pow_two]
  exact hCS.trans (Nat.mul_le_mul_left _ hcardSq)

#print axioms cyclic_cluster_bounds

omit [Fintype V] in
private theorem independent_clique_representatives {G : SimpleGraph V}
    (C : Finset (Finset V)) (R : Finset V) (hR : C.biUnion id = R)
    (disjoint : (↑C : Set (Finset V)).PairwiseDisjoint id)
    (nonempty : ∀ S ∈ C, S.Nonempty)
    (within : ∀ a ∈ R, ∀ b ∈ R, G.Adj a b → ∃ S ∈ C, a ∈ S ∧ b ∈ S) :
    ∃ A : Finset V, A.card = C.card ∧ ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b := by
  classical
  let v (S : ↥C) : V := (nonempty S S.2).choose
  have hv (S : ↥C) : v S ∈ S.val := (nonempty S S.2).choose_spec
  have unique {S T : Finset V} (hS : S ∈ C) (hT : T ∈ C) {a : V}
      (ha : a ∈ S) (hb : a ∈ T) : S = T := by
    by_contra! h
    exact Finset.disjoint_left.mp (disjoint hS hT h) ha hb
  let A := C.attach.image v
  have hinj : Function.Injective v := by
    intro S T h
    exact Subtype.ext (unique S.2 T.2 (hv S) (h.symm ▸ hv T))
  refine ⟨A,by rw [card_image_of_injective _ hinj,card_attach],?_⟩
  intro a ha b hb hab
  obtain ⟨S, _, rfl⟩ := mem_image.mp ha
  obtain ⟨T, _, rfl⟩ := mem_image.mp hb
  have hvR (U : ↥C) : v U ∈ R := hR ▸ mem_biUnion.mpr ⟨U.val,U.2,hv U⟩
  obtain ⟨W,hW,hWS,hWT⟩ := within _ (hvR S) _ (hvR T) hab
  have heq := Subtype.ext ((unique S.2 hW (hv S) hWS).trans (unique T.2 hW (hv T) hWT).symm)
  exact hab.ne (congrArg v heq)

/-- The actual remainder after removing induced paths supplies the two clique
packing inequalities in the upper-density argument. -/
theorem remainder_cyclic_clique_system {E : Finset (Sym2 V)} {Q : Finset (Finset (Sym2 V))}
    (R : Finset V) (hfree : ∀ T ⊆ R, ¬ IsInducedPathTriple (graph E) T)
    (maximum : ∀ P, PurePacking E P → P.card ≤ Q.card) :
    ∃ C : Finset (Finset V), C.biUnion id = R ∧
      (↑C : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ S ∈ C, ∀ a ∈ S, ∀ b ∈ S, a ≠ b → s(a,b) ∈ E) ∧
      (R.card = 0 ∨ 1 ≤ C.card) ∧
      R.card * R.card ≤ C.card * (6 * Q.card + 3 * R.card) ∧
      (E ∩ triangleEdges R).card ≤ 3 * Q.card + R.card ∧
      (∃ A : Finset V, A.card = C.card ∧ ∀ a ∈ A, ∀ b ∈ A, ¬ (graph E).Adj a b) := by
  classical
  obtain ⟨C, hR, hdis, hcliques, hwithin⟩ := remainder_cliques_on_vertices (graph E) R hfree
  have hcomplete B (hB : B ∈ C) a (ha : a ∈ B) b (hb : b ∈ B) (h : a ≠ b) : s(a,b) ∈ E :=
    ((hcliques B hB).2 a ha b hb h).1
  have hb := cyclic_cluster_bounds C hdis hcomplete maximum
  dsimp only at hb
  rw [hR] at hb
  refine ⟨C,hR,hdis,hcomplete,?_,hb.2,?_,
    independent_clique_representatives C R hR hdis (fun S hS => (hcliques S hS).1) hwithin⟩
  · by_cases h : C.Nonempty
    · exact Or.inr (card_pos.mpr h)
    · left
      rw [not_nonempty_iff_eq_empty.mp h, biUnion_empty] at hR
      simp [← hR]
  have hsub : E ∩ triangleEdges R ⊆ C.biUnion triangleEdges := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨he, ht⟩ := mem_inter.mp he
      have ht' : (a ∈ R ∧ b ∈ R) ∧ a ≠ b := by
        simpa only [triangleEdges,mem_filter,mk_mem_sym2_iff,Sym2.mk_isDiag_iff] using ht
      obtain ⟨B,hB,ha,hbb⟩ := hwithin a ht'.1.1 b ht'.1.2 ⟨he,ht'.2⟩
      exact mem_biUnion.mpr ⟨B,hB,mem_filter.mpr ⟨mk_mem_sym2_iff.mpr ⟨ha,hbb⟩,
        Sym2.mk_isDiag_iff.not.mpr ht'.2⟩⟩
  calc
    _ ≤ (C.biUnion triangleEdges).card := card_le_card hsub
    _ ≤ ∑ B ∈ C, (triangleEdges B).card := card_biUnion_le
    _ = ∑ B ∈ C, B.card.choose 2 := sum_congr rfl fun B _ => unordered_pairs_card B
    _ ≤ _ := hb.1

/-- The edge and clique-count bounds without the clique family witnesses. -/
theorem remainder_cyclic_edge_bounds {E : Finset (Sym2 V)} {Q : Finset (Finset (Sym2 V))}
    (R : Finset V) (hfree : ∀ T ⊆ R, ¬ IsInducedPathTriple (graph E) T)
    (maximum : ∀ P, PurePacking E P → P.card ≤ Q.card) :
    ∃ C : Finset (Finset V), C.biUnion id = R ∧
      (R.card = 0 ∨ 1 ≤ C.card) ∧
      R.card * R.card ≤ C.card * (6 * Q.card + 3 * R.card) ∧
      (E ∩ triangleEdges R).card ≤ 3 * Q.card + R.card ∧
      (∃ A : Finset V, A.card = C.card ∧ ∀ a ∈ A, ∀ b ∈ A, ¬ (graph E).Adj a b) := by
  obtain ⟨C,hR,_,_,h⟩ := remainder_cyclic_clique_system R hfree maximum
  exact ⟨C,hR,h⟩

#print axioms remainder_cyclic_edge_bounds

end TuzaSplit.ExplicitBound
