module

public import ResidualGraph
public import ExplicitBoundFrontier

public section

namespace TuzaSplit.ExplicitBound

open Finset SimpleGraph ResidualGraph SplitResidual
open scoped Sym2

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- A vertex triple inducing a path with two edges. -/
@[expose] def IsInducedPathTriple (G : SimpleGraph V) (T : Finset V) : Prop :=
  ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ a ≠ c ∧ ¬ G.Adj a c ∧ T = {a, b, c}

omit [Fintype V] in
theorem induced_path_triple_card {G : SimpleGraph V} {T : Finset V}
    (hT : IsInducedPathTriple G T) : T.card = 3 := by
  obtain ⟨a, b, c, hab, hbc, hac, _, rfl⟩ := hT
  simp [hab.ne, hbc.ne, hac]

theorem path_remainder_card {G : SimpleGraph V} {P : Finset (Finset V)}
    (htypes : ∀ T ∈ P, IsInducedPathTriple G T)
    (hdisj : (↑P : Set (Finset V)).PairwiseDisjoint id) :
    ((univ : Finset V) \ P.biUnion id).card + 3 * P.card = Fintype.card V := by
  classical
  have hunion : (P.biUnion id).card = 3 * P.card := by
    rw [card_biUnion hdisj]
    simp only [id_eq]
    calc
      _ = ∑ _T ∈ P, (3 : ℕ) := sum_congr rfl (fun T hT => induced_path_triple_card (htypes T hT))
      _ = _ := by simp [Nat.mul_comm]
  rw [← hunion, card_sdiff_add_card_eq_card (subset_univ _), card_univ]

/-- Remove a maximum family of vertex-disjoint induced three-vertex paths.
The remaining vertices induce no such path. -/
theorem induced_path_remainder (G : SimpleGraph V) :
    ∃ P : Finset (Finset V),
      (∀ T ∈ P, IsInducedPathTriple G T) ∧ (↑P : Set (Finset V)).PairwiseDisjoint id ∧
      ((univ : Finset V) \ P.biUnion id).card + 3 * P.card = Fintype.card V ∧
      ∀ T ⊆ (univ : Finset V) \ P.biUnion id, ¬ IsInducedPathTriple G T := by
  classical
  let valid (P : Finset (Finset V)) :=
    (∀ T ∈ P, IsInducedPathTriple G T) ∧ (↑P : Set (Finset V)).PairwiseDisjoint id
  obtain ⟨P, hp, hmax⟩ := exists_max_image (univ.filter valid) card
    ⟨∅, by simp [valid, Set.PairwiseDisjoint, Set.Pairwise]⟩
  obtain ⟨htypes, hdisj⟩ := (mem_filter.mp hp).2
  refine ⟨P, htypes, hdisj, path_remainder_card htypes hdisj, ?_⟩
  · intro T hsub hT
    have hsep (U : Finset V) (hU : U ∈ P) : Disjoint T U := by
      apply Finset.disjoint_left.mpr
      intro x hx hxU
      exact (mem_sdiff.mp (hsub hx)).2 (mem_biUnion.mpr ⟨U, hU, hxU⟩)
    have hnew : T ∉ P := by
      intro h
      have hzero : T = ∅ := disjoint_self.mp (hsep T h)
      have hthree := induced_path_triple_card hT
      simp [hzero] at hthree
    have hv : valid (insert T P) := by
      refine ⟨?_, ?_⟩
      · intro U hU
        rcases mem_insert.mp hU with rfl | hU
        · exact hT
        · exact htypes U hU
      · intro U hU W hW hne
        change Disjoint U W
        rcases mem_insert.mp hU with hu | hu <;> rcases mem_insert.mp hW with hw | hw
        · exact (hne (hu.trans hw.symm)).elim
        · rw [hu]
          exact hsep W hw
        · rw [hw]
          exact (hsep U hu).symm
        · exact hdisj hu hw hne
    have h := hmax _ (mem_filter.mpr ⟨mem_univ _, hv⟩)
    rw [card_insert_of_notMem hnew] at h
    omega

/-- In an induced-path-free remainder, equality or adjacency is an
equivalence relation. Its classes are precisely the residual cliques. -/
def remainderCliqueSetoid (G : SimpleGraph V) (R : Finset V)
    (hfree : ∀ T ⊆ R, ¬ IsInducedPathTriple G T) : Setoid ↥R where
  r a b := a = b ∨ G.Adj a b
  iseqv := ⟨fun _ => Or.inl rfl,
    fun h => h.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm),
    fun {a b c} hab hbc => by
      rcases hab with rfl | hab
      · exact hbc
      rcases hbc with rfl | hbc
      · exact Or.inr hab
      by_cases hac : a = c
      · exact Or.inl hac
      by_cases hadj : G.Adj a c
      · exact Or.inr hadj
      · exact (hfree {a.val, b.val, c.val}
          (by simp [insert_subset_iff, a.2, b.2, c.2])
          ⟨a, b, c, hab, hbc, fun h => hac (Subtype.ext h), hadj, rfl⟩).elim⟩

omit [Fintype V] in
/-- The induced-path-free remainder is partitioned into nonempty cliques
with no edges between distinct classes. -/
theorem remainder_clique_partition (G : SimpleGraph V) (R : Finset V)
    (hfree : ∀ T ⊆ R, ¬ IsInducedPathTriple G T) :
    ∃ C : Finset (Finset ↥R), C.biUnion id = univ ∧
      (↑C : Set (Finset ↥R)).PairwiseDisjoint id ∧
      (∀ S ∈ C, S.Nonempty ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj (x : V) y) ∧
      (∀ S ∈ C, ∀ T ∈ C, S ≠ T → ∀ x ∈ S, ∀ y ∈ T, ¬ G.Adj (x : V) y) := by
  classical
  let s := remainderCliqueSetoid G R hfree
  let block (v : ↥R) := univ.filter (s.r v)
  have hmem {a x : ↥R} : x ∈ block a ↔ s.r a x := by simp [block]
  have hn (a : ↥R) : a ∈ block a := hmem.mpr (s.iseqv.refl a)
  have same {a b : ↥R} (h : s.r a b) : block a = block b := by
    ext x
    simp only [hmem]
    exact ⟨s.iseqv.trans (s.iseqv.symm h), s.iseqv.trans h⟩
  let C := (univ : Finset ↥R).image block
  refine ⟨C, eq_univ_of_forall ?_, ?_, ?_, ?_⟩
  · intro x
    exact mem_biUnion.mpr ⟨block x, mem_image_of_mem _ (mem_univ _), hn x⟩
  · intro S hS T hT hne
    obtain ⟨a, _, rfl⟩ := mem_image.mp hS
    obtain ⟨b, _, rfl⟩ := mem_image.mp hT
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact hne (same (s.iseqv.trans (hmem.mp hx) (s.iseqv.symm (hmem.mp hy))))
  · intro S hS
    obtain ⟨a, _, rfl⟩ := mem_image.mp hS
    refine ⟨⟨a, hn a⟩, fun x hx y hy hne => ?_⟩
    have h : x = y ∨ G.Adj (x : V) y :=
      s.iseqv.trans (s.iseqv.symm (hmem.mp hx)) (hmem.mp hy)
    exact h.resolve_left hne
  · intro S hS T hT hne x hx y hy hadj
    obtain ⟨a, _, rfl⟩ := mem_image.mp hS
    obtain ⟨b, _, rfl⟩ := mem_image.mp hT
    have hxy : s.r x y := Or.inr hadj
    exact hne (same (s.iseqv.trans (hmem.mp hx)
      (s.iseqv.trans hxy (s.iseqv.symm (hmem.mp hy)))))

omit [Fintype V] in
/-- Express the clique classes of the remainder in the original vertex type,
so that their packings use edges of the original residual graph. -/
theorem remainder_cliques_on_vertices (G : SimpleGraph V) (R : Finset V)
    (hfree : ∀ T ⊆ R, ¬ IsInducedPathTriple G T) :
    ∃ C : Finset (Finset V), C.biUnion id = R ∧
      (↑C : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ B ∈ C, B.Nonempty ∧ ∀ a ∈ B, ∀ b ∈ B, a ≠ b → G.Adj a b) ∧
      (∀ a ∈ R, ∀ b ∈ R, G.Adj a b → ∃ B ∈ C, a ∈ B ∧ b ∈ B) := by
  classical
  obtain ⟨cs, hcover, hdis, hc, hcross⟩ := remainder_clique_partition G R hfree
  let emb : ↥R ↪ V := Function.Embedding.subtype (· ∈ R)
  let C := cs.image (Finset.map emb)
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · ext v
    constructor
    · intro hv
      obtain ⟨B, hB, hV⟩ := mem_biUnion.mp hv
      obtain ⟨S, _, rfl⟩ := mem_image.mp hB
      obtain ⟨a, _, rfl⟩ := mem_map.mp hV
      exact a.2
    · intro hv
      let a : ↥R := ⟨v,hv⟩
      have ha : a ∈ cs.biUnion id := hcover ▸ mem_univ a
      obtain ⟨S, hS, haS⟩ := mem_biUnion.mp ha
      exact mem_biUnion.mpr ⟨S.map emb,mem_image_of_mem _ hS,mem_map_of_mem emb haS⟩
  · intro A hA B hB hne
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hA
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hB
    apply Finset.disjoint_left.mpr
    intro v hvS hvT
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hvS
    obtain ⟨b, hb, he⟩ := mem_map.mp hvT
    have hab := emb.injective he
    exact Finset.disjoint_left.mp (hdis hS hT (fun h => hne (congrArg (Finset.map emb) h)))
      ha (hab ▸ hb)
  · intro B hB
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hB
    obtain ⟨⟨a, ha⟩, hclique⟩ := hc S hS
    refine ⟨⟨_, mem_map_of_mem emb ha⟩, ?_⟩
    intro v hv w hw hne
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hv
    obtain ⟨c, hcc, rfl⟩ := mem_map.mp hw
    exact hclique b hb c hcc (fun h => hne (congrArg emb h))
  · intro a ha b hb hadj
    let v : ↥R := ⟨a,ha⟩
    let w : ↥R := ⟨b,hb⟩
    have hv : v ∈ cs.biUnion id := hcover ▸ mem_univ v
    have hw : w ∈ cs.biUnion id := hcover ▸ mem_univ w
    obtain ⟨S, hS, hvS⟩ := mem_biUnion.mp hv
    obtain ⟨T, hT, hwT⟩ := mem_biUnion.mp hw
    have h : S = T := Classical.not_not.mp (fun hs => hcross S hS T hT hs v hvS w hwT hadj)
    exact ⟨S.map emb,mem_image_of_mem _ hS,mem_map_of_mem emb hvS,
      mem_map_of_mem emb (h.symm ▸ hwT)⟩

omit [Fintype V] in
/-- Pair the vertices of a clique, leaving one vertex unused at odd order. -/
theorem vertex_pairs (S : Finset V) :
    ∃ P : Finset (Finset V), P.card = S.card / 2 ∧
      (↑P : Set (Finset V)).PairwiseDisjoint id ∧
      ∀ B ∈ P, B ⊆ S ∧ B.card = 2 := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : S.Nonempty
    · obtain ⟨a,ha⟩ := hs
      by_cases ht : (S.erase a).Nonempty
      · obtain ⟨b,hb⟩ := ht
        have hab : a ≠ b := (mem_erase.mp hb).1.symm
        let R := (S.erase a).erase b
        have hRc : R.card + 2 = S.card := by
          dsimp [R]
          rw [card_erase_of_mem hb, card_erase_of_mem ha]
          have h := card_pos.mpr (show (S.erase a).Nonempty from ⟨b,hb⟩)
          rw [card_erase_of_mem ha] at h
          omega
        have hsub : R ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
        have hstrict : R ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hsub,fun h => by rw [h] at hRc; omega⟩
        obtain ⟨P,hP,hdis,hsizes⟩ := ih R hstrict
        have hsep B (hB : B ∈ P) : Disjoint ({a,b} : Finset V) B := by
          apply Finset.disjoint_left.mpr
          intro v hv hV
          have hr := (hsizes B hB).1 hV
          simp only [mem_insert,mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact (mem_erase.mp (mem_erase.mp hr).2).1 rfl
          · exact (mem_erase.mp hr).1 rfl
        have hpair : ({a,b} : Finset V) ∉ P := by
          intro h
          exact Finset.disjoint_left.mp (hsep _ h) (mem_insert_self _ _) (mem_insert_self _ _)
        refine ⟨insert {a,b} P, ?_, ?_, ?_⟩
        · rw [card_insert_of_notMem hpair, hP]
          omega
        · intro B hB D hD hne
          change Disjoint B D
          rcases mem_insert.mp hB with hB | hB <;> rcases mem_insert.mp hD with hD | hD
          · exact (hne (hB.trans hD.symm)).elim
          · rw [hB]; exact hsep D hD
          · rw [hD]; exact (hsep B hB).symm
          · exact hdis hB hD hne
        · intro B hB
          rcases mem_insert.mp hB with rfl | hB
          · exact ⟨insert_subset ha (singleton_subset_iff.mpr (mem_erase.mp hb).2), by simp [hab]⟩
          · exact ⟨(hsizes B hB).1.trans hsub,(hsizes B hB).2⟩
      · have hcard := card_erase_of_mem ha
        rw [not_nonempty_iff_eq_empty.mp ht,card_empty] at hcard
        exact ⟨∅,by simp; omega,by simp [Set.PairwiseDisjoint,Set.Pairwise]⟩
    · rw [not_nonempty_iff_eq_empty.mp hs]
      exact ⟨∅,by simp,by simp [Set.PairwiseDisjoint,Set.Pairwise]⟩

omit [Fintype V] in
/-- Summing the pair counts over the clique classes yields the term
`u+c ≤ 2(α+m)` in the density frontier. -/
theorem clique_pair_budget (C : Finset (Finset V)) (α : ℕ) (hα : C.card ≤ α) :
    (∑ B ∈ C, B.card) + C.card ≤ 2 * (α + ∑ B ∈ C, B.card / 2) := by
  have h : (∑ B ∈ C, (B.card + 1)) ≤ ∑ B ∈ C, 2 * (1 + B.card / 2) :=
    sum_le_sum (fun B _ => by omega)
  simp only [sum_add_distrib, ← Finset.mul_sum, sum_const, nsmul_eq_mul, mul_one] at h
  exact h.trans (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hα _))

omit [Fintype V] in
theorem unordered_pairs_card (R : Finset V) :
    (triangleEdges R).card = R.card.choose 2 := by
  have hdiag : R.sym2.filter Sym2.IsDiag = R.image (fun x => s(x,x)) := by
    ext e
    induction e using Sym2.inductionOn with
    | _ x y =>
      simp only [mem_filter, mk_mem_sym2_iff, Sym2.mk_isDiag_iff, mem_image]
      constructor
      · rintro ⟨⟨hx, _⟩, rfl⟩
        exact ⟨x, hx, rfl⟩
      · rintro ⟨z, hz, he⟩
        rcases (Sym2.mk_eq_mk_iff (p := (z,z)) (q := (x,y))).mp he with h | h
        · cases h
          exact ⟨⟨hz, hz⟩, rfl⟩
        · cases h
          exact ⟨⟨hz, hz⟩, rfl⟩
  have hcard : (R.image (fun x => s(x,x))).card = R.card :=
    card_image_of_injective _ (by
      intro x y h
      rcases (Sym2.mk_eq_mk_iff (p := (x,x)) (q := (y,y))).mp h with h | h <;>
        exact congrArg Prod.fst h)
  have h := card_filter_add_card_filter_not (s := R.sym2) (p := Sym2.IsDiag)
  rw [hdiag, hcard, ← show triangleEdges R = R.sym2.filter (fun e => ¬e.IsDiag) from rfl,
    card_sym2, Nat.choose_succ_succ, Nat.choose_one_right] at h
  have h2 : R.card.choose (Nat.succ 1) = R.card.choose 2 := rfl
  rw [h2] at h
  omega

/-- Each removed path contributes a distinct missing pair, with both endpoints
outside the remainder. This is the missing-pair count used in (5). -/
theorem induced_paths_edge_budget {E : Finset (Sym2 V)} (hE : E ⊆ cliqueEdges)
    {P : Finset (Finset V)} (paths : ∀ T ∈ P, IsInducedPathTriple (graph E) T)
    (pairwise : (↑P : Set (Finset V)).PairwiseDisjoint id) :
    let R := (univ : Finset V) \ P.biUnion id
    E.card + R.card.choose 2 + P.card ≤ (Fintype.card V).choose 2 +
      (E ∩ triangleEdges R).card := by
  classical
  let R := (univ : Finset V) \ P.biUnion id
  have choices (T : ↥P) : ∃ a c, a ∈ T.val ∧ c ∈ T.val ∧ a ≠ c ∧ s(a,c) ∉ E := by
    obtain ⟨a, b, c, _, _, hne, hnot, hT⟩ := paths T T.2
    exact ⟨a, c, by simp [hT], by simp [hT], hne, fun he => hnot ⟨he, hne⟩⟩
  choose a c ha hc hne hnot using choices
  let missing := P.attach.image (fun T => s(a T,c T))
  have hinj : Function.Injective (fun T => s(a T,c T)) := by
    intro T U h
    change s(a T,c T) = s(a U,c U) at h
    apply Subtype.ext
    by_contra! hne
    have hh : a T ∈ s(a U,c U) := h ▸ (by simp : a T ∈ s(a T,c T))
    have hU : a T ∈ U.val := (Sym2.mem_iff.mp hh).elim (fun h => h.symm ▸ ha U)
      (fun h => h.symm ▸ hc U)
    exact Finset.disjoint_left.mp (pairwise T.2 U.2 hne) (ha T) hU
  have hmissing : missing.card = P.card := by
    rw [card_image_of_injective _ hinj, card_attach]
  have hM : missing ⊆ cliqueEdges := by
    intro z hz
    obtain ⟨T, _, rfl⟩ := mem_image.mp hz
    simp [cliqueEdges, hne T]
  have hR : triangleEdges R ⊆ cliqueEdges := by
    intro z hz
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2⟩
  have hsep : Disjoint missing (E ∪ triangleEdges R) := by
    apply Finset.disjoint_left.mpr
    intro z hz hunion
    obtain ⟨T, _, rfl⟩ := mem_image.mp hz
    rcases mem_union.mp hunion with he | hr
    · exact hnot T he
    · have hin := (mk_mem_sym2_iff.mp (mem_filter.mp hr).1).1
      exact (mem_sdiff.mp hin).2 (mem_biUnion.mpr ⟨T, T.2, ha T⟩)
  have h := card_le_card (union_subset hM (union_subset hE hR))
  rw [card_union_of_disjoint hsep, hmissing, card_cliqueEdges] at h
  have hcount := card_union_add_card_inter E (triangleEdges R)
  rw [unordered_pairs_card] at hcount
  change E.card + R.card.choose 2 + P.card ≤ (Fintype.card V).choose 2 +
    (E ∩ triangleEdges R).card
  omega

/-- Apply the exact frontier table to the final orders after accounting for the
missing pair of each induced path. The remaining inequalities come from the
cut with forced crossing edges and the packings in the residual cliques. -/
theorem density_frontier_of_induced_paths {E : Finset (Sym2 V)} {P : Finset (Finset V)}
    {r c α m : ℕ} (hE : E ⊆ cliqueEdges)
    (hl : 1656 ≤ Fintype.card V) (hu : Fintype.card V ≤ 1663)
    (paths : ∀ T ∈ P, IsInducedPathTriple (graph E) T)
    (pairwise : (↑P : Set (Finset V)).PairwiseDisjoint id)
    (hcut : 4 * r + 2 + 2 * P.card + m ≤ E.card)
    (hextension : E.card + α ≤ Fintype.card V * (Fintype.card V + 1) / 4 + r)
    (hαm : 1 ≤ α + m) (hcount : (Fintype.card V).choose 2 / 2 + 1 + r ≤ E.card) :
    let R := (univ : Finset V) \ P.biUnion id
    (R.card = 0 ∨ 1 ≤ c) → R.card + c ≤ 2 * (α + m) →
      R.card * R.card ≤ c * (6 * r + 3 * R.card) →
      (E ∩ triangleEdges R).card ≤ 3 * r + R.card →
      1377800 * r ≤ 114743 * Fintype.card V * Fintype.card V := by
  dsimp only
  let R := (univ : Finset V) \ P.biUnion id
  intro hclasses hcliques hcauchy hrest
  have hcard : R.card + 3 * P.card = Fintype.card V := path_remainder_card paths pairwise
  have hu' : Fintype.card V - 3 * P.card = R.card := by omega
  have h := induced_paths_edge_budget hE paths pairwise
  dsimp only at h
  change E.card + R.card.choose 2 + P.card ≤ (Fintype.card V).choose 2 +
    (E ∩ triangleEdges R).card at h
  change (E ∩ triangleEdges R).card ≤ 3 * r + R.card at hrest
  have hmissing : E.card ≤ 3 * r +
      (R.card + (Fintype.card V).choose 2 - R.card.choose 2 - P.card) := by omega
  simp only [Nat.choose_two_right] at hcount hmissing
  refine density_frontier_of_path_bounds hl hu (t := P.card) (c := c) (by omega)
    ?_ hcut hextension hαm ?_ ?_ hcount ?_
  · simpa only [hu'] using hclasses
  · simpa only [hu'] using hcliques
  · simpa only [hu'] using hcauchy
  · rw [hu']
    exact hmissing

#print axioms induced_path_remainder
#print axioms remainderCliqueSetoid
#print axioms remainder_clique_partition
#print axioms vertex_pairs
#print axioms clique_pair_budget
#print axioms induced_paths_edge_budget
#print axioms density_frontier_of_induced_paths

end TuzaSplit.ExplicitBound
