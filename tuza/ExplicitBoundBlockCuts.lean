module

public import ExplicitBoundPaths
public import HalfCut

public section

namespace TuzaSplit.ExplicitBound

open Finset SplitResidual ResidualGraph
open scoped Sym2

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Average block flips after properly two-colouring each of the disjoint
blocks. Vertices outside the blocks are treated as singleton blocks. -/
theorem half_cut_of_disjoint_family {E : Finset (Sym2 V)} (hE : E ⊆ cliqueEdges)
    (T : Finset (Finset V)) (disjoint : (↑T : Set (Finset V)).PairwiseDisjoint id)
    (bipartite : ∀ S ∈ T, ∃ c : V → Bool,
      ∀ a ∈ S, ∀ b ∈ S, s(a,b) ∈ E → c a ≠ c b) :
    ∃ c, 2*(internal E c).card + (∑ S ∈ T, (E ∩ triangleEdges S).card) ≤ E.card := by
  classical
  let W (S : Finset V) := E ∩ triangleEdges S
  let F := T.biUnion W
  have hF : F ⊆ E := by
    intro e he
    obtain ⟨_,_,h⟩ := mem_biUnion.mp he
    exact (mem_inter.mp h).1
  let chosen (v : V) := ∃ S ∈ T, v ∈ S
  let owner (v : V) : Sum (Finset V) V :=
    if h : chosen v then Sum.inl h.choose else Sum.inr v
  let localColour (S : Finset V) : V → Bool :=
    if h : S ∈ T then (bipartite S h).choose else fun _ => false
  let paint (v : V) : Bool := if h : chosen v then localColour h.choose v else false
  have hlocal {S : Finset V} (hS : S ∈ T) :
      ∀ a ∈ S, ∀ b ∈ S, s(a,b) ∈ E → localColour S a ≠ localColour S b := by
    simpa only [localColour, dite_eq_left hS] using (bipartite S hS).choose_spec
  have unique {v : V} {S A : Finset V} (hS : S ∈ T) (ha : A ∈ T)
      (hv : v ∈ S) (hva : v ∈ A) : S = A := by
    by_contra! h
    exact Finset.disjoint_left.mp (disjoint hS ha h) hv hva
  have owner_of_mem {v : V} {S : Finset V} (hS : S ∈ T) (hv : v ∈ S) :
      owner v = Sum.inl S ∧ paint v = localColour S v := by
    have h : chosen v := ⟨S,hS,hv⟩
    have heq := unique h.choose_spec.1 hS h.choose_spec.2 hv
    simp [owner, paint, h, heq]
  have ends {a b : V} {S : Finset V} (h : s(a,b) ∈ triangleEdges S) :
      (a ∈ S ∧ b ∈ S) ∧ a ≠ b := by
    simpa only [triangleEdges,mem_filter,mk_mem_sym2_iff,Sym2.mk_isDiag_iff] using h
  have meet {a b : V} {S : Finset V} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
      s(a,b) ∈ triangleEdges S :=
    mem_filter.mpr ⟨mk_mem_sym2_iff.mpr ⟨ha,hb⟩,Sym2.mk_isDiag_iff.not.mpr hab⟩
  have forced (a b : V) (he : s(a,b) ∈ F) : owner a = owner b ∧ paint a ≠ paint b := by
    obtain ⟨S,hS,heS⟩ := mem_biUnion.mp he
    obtain ⟨heE,heS⟩ := mem_inter.mp heS
    obtain ⟨⟨ha,hb⟩,_⟩ := ends heS
    obtain ⟨hoa,hpa⟩ := owner_of_mem hS ha
    obtain ⟨hob,hpb⟩ := owner_of_mem hS hb
    exact ⟨hoa.trans hob.symm,by rw [hpa,hpb]; exact hlocal hS a ha b hb heE⟩
  have cross (a b : V) (he : s(a,b) ∈ E) (hn : s(a,b) ∉ F) : owner a ≠ owner b := by
    have hab := Sym2.mk_isDiag_iff.not.mp ((mem_filter.mp (hE he)).2)
    by_cases ha : chosen a <;> by_cases hb : chosen b
    · intro h
      have heq : ha.choose = hb.choose := by simpa [owner,ha,hb] using h
      exact hn (mem_biUnion.mpr ⟨ha.choose,ha.choose_spec.1,mem_inter.mpr
        ⟨he,meet ha.choose_spec.2 (heq.symm ▸ hb.choose_spec.2) hab⟩⟩)
    · simp [owner,ha,hb]
    · simp [owner,ha,hb]
    · simpa [owner,ha,hb] using hab
  have hdis : (↑T : Set (Finset V)).PairwiseDisjoint W := by
    intro A hA S hS hne
    apply Finset.disjoint_left.mpr
    intro e he he'
    induction e using Sym2.inductionOn with
    | _ a b =>
      exact Finset.disjoint_left.mp (disjoint hA hS hne)
        (ends (mem_inter.mp he).2).1.1 (ends (mem_inter.mp he').2).1.1
  obtain ⟨c,hc⟩ := TuzaSplit.HalfCut.half_cut_with_blocks E F hF owner paint forced cross
  exact ⟨c,by rw [← card_biUnion hdis]; exact hc⟩

#print axioms half_cut_of_disjoint_family

omit [Fintype V] in
private theorem path_block_data {E : Finset (Sym2 V)} {S : Finset V}
    (simple : ∀ a, s(a,a) ∉ E) (path : IsInducedPathTriple (graph E) S) :
    (E ∩ triangleEdges S).card = 2 ∧
      ∃ c : V → Bool, ∀ a ∈ S, ∀ b ∈ S, s(a,b) ∈ E → c a ≠ c b := by
  classical
  obtain ⟨a,b,c,hab,hbc,hac,hnot,rfl⟩ := path
  have habE : s(a,b) ∈ E := hab.1
  have hbcE : s(b,c) ∈ E := hbc.1
  have hacE : s(a,c) ∉ E := fun h => hnot ⟨h,hac⟩
  have hedges : E ∩ triangleEdges {a,b,c} = {s(a,b),s(b,c)} := by
    rw [triangleEdges_triple hab.ne hac hbc.ne]
    ext e
    simp only [mem_inter,SplitResidual.pure,mem_insert,mem_singleton]
    constructor
    · rintro ⟨he, rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact (hacE he).elim
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨habE,Or.inl rfl⟩
      · exact ⟨hbcE,Or.inr (Or.inr rfl)⟩
  have hne : s(a,b) ≠ s(b,c) := by
    intro h
    rcases (Sym2.mk_eq_mk_iff (p := (a,b)) (q := (b,c))).mp h with h | h
    · exact hab.ne (congrArg Prod.fst h)
    · exact hac (congrArg Prod.fst h)
  refine ⟨by rw [hedges]; simp [hne], fun v => decide (v = b), ?_⟩
  intro x hx y hy he
  have hxy : x ≠ y := fun eq => simple x (eq ▸ he)
  have hmem : s(x,y) ∈ E ∩ triangleEdges {a,b,c} :=
    mem_inter.mpr ⟨he,mem_filter.mpr ⟨mk_mem_sym2_iff.mpr ⟨hx,hy⟩,
      Sym2.mk_isDiag_iff.not.mpr hxy⟩⟩
  rw [hedges] at hmem
  rcases mem_insert.mp hmem with hab' | hbc'
  · rcases (Sym2.mk_eq_mk_iff (p := (x,y)) (q := (a,b))).mp hab' with h | h <;>
      cases h <;> simp [hab.ne]
  · have hbc' := mem_singleton.mp hbc'
    rcases (Sym2.mk_eq_mk_iff (p := (x,y)) (q := (b,c))).mp hbc' with h | h <;>
      cases h <;> simp [hbc.ne.symm]

omit [Fintype V] in
private theorem pair_block_data {E : Finset (Sym2 V)} {S : Finset V}
    (simple : ∀ a, s(a,a) ∉ E) (hS : S.card = 2)
    (complete : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → s(a,b) ∈ E) :
    (E ∩ triangleEdges S).card = 1 ∧
      ∃ c : V → Bool, ∀ a ∈ S, ∀ b ∈ S, s(a,b) ∈ E → c a ≠ c b := by
  classical
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hS
  have he : s(a,b) ∈ E := complete a (by simp) b (by simp) hab
  have hp : s(a,b) ∈ triangleEdges ({a,b} : Finset V) := by simp [triangleEdges,hab]
  have ht : (triangleEdges ({a,b} : Finset V)).card = 1 := by rw [unordered_pairs_card,hS]; decide
  obtain ⟨e,heq⟩ := card_eq_one.mp ht
  rw [heq] at hp
  have hea := mem_singleton.mp hp
  subst e
  refine ⟨?_, fun v => decide (v = a), ?_⟩
  · rw [heq, inter_comm, singleton_inter_of_mem he,card_singleton]
  · intro x hx y hy hxy
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> subst x <;> subst y
    · exact (simple a hxy).elim
    · simp [hab.symm]
    · simp [hab.symm]
    · exact (simple b hxy).elim

/-- The induced paths and the matched pairs can be flipped independently
and their internal edges are all guaranteed to cross. -/
theorem cut_of_paths_and_pairs {E : Finset (Sym2 V)} (hE : E ⊆ cliqueEdges)
    (P M : Finset (Finset V))
    (hP : (↑P : Set (Finset V)).PairwiseDisjoint id)
    (hM : (↑M : Set (Finset V)).PairwiseDisjoint id)
    (hsep : ∀ S ∈ P, ∀ T ∈ M, Disjoint S T)
    (paths : ∀ S ∈ P, IsInducedPathTriple (graph E) S)
    (pairs : ∀ S ∈ M, S.card = 2 ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → s(a,b) ∈ E) :
    ∃ c, 2*(internal E c).card + 2*P.card + M.card ≤ E.card := by
  classical
  have simple (a : V) : s(a,a) ∉ E := fun ha => by simpa [cliqueEdges] using hE ha
  have hfamily : (↑(P ∪ M) : Set (Finset V)).PairwiseDisjoint id := by
    intro S hS T hT hne
    rcases mem_union.mp hS with hSP | hSM <;> rcases mem_union.mp hT with hTP | hTM
    · exact hP hSP hTP hne
    · exact hsep S hSP T hTM
    · exact (hsep T hTP S hSM).symm
    · exact hM hSM hTM hne
  have hd : Disjoint P M := by
    apply Finset.disjoint_left.mpr
    intro S hs ht
    have h := induced_path_triple_card (paths S hs)
    have hh := (pairs S ht).1
    omega
  have hb : ∀ S ∈ P ∪ M, ∃ c : V → Bool,
      ∀ a ∈ S, ∀ b ∈ S, s(a,b) ∈ E → c a ≠ c b := by
    intro S hS
    rcases mem_union.mp hS with h | h
    · exact (path_block_data simple (paths S h)).2
    · exact (pair_block_data simple (pairs S h).1 (pairs S h).2).2
  obtain ⟨cut,hcut⟩ := half_cut_of_disjoint_family hE (P ∪ M) hfamily hb
  rw [sum_union hd, sum_congr rfl (fun S h => (path_block_data simple (paths S h)).1),
    sum_congr rfl (fun S h => (pair_block_data simple (pairs S h).1 (pairs S h).2).1)] at hcut
  simp only [sum_const, nsmul_eq_mul, mul_one] at hcut
  change 2*(internal E cut).card + (P.card*2 + M.card) ≤ E.card at hcut
  exact ⟨cut,by omega⟩

#print axioms cut_of_paths_and_pairs

omit [Fintype V] in
/-- Collect the maximum number of disjoint vertex pairs in each residual
clique. They are disjoint across the clique partition as well. -/
theorem pairs_in_clique_family {E : Finset (Sym2 V)} (C : Finset (Finset V))
    (hdis : (↑C : Set (Finset V)).PairwiseDisjoint id)
    (complete : ∀ S ∈ C, ∀ a ∈ S, ∀ b ∈ S, a ≠ b → s(a,b) ∈ E) :
    ∃ M : Finset (Finset V), M.card = (∑ S ∈ C, S.card/2) ∧
      (↑M : Set (Finset V)).PairwiseDisjoint id ∧
      ∀ S ∈ M, S ⊆ C.biUnion id ∧ S.card = 2 ∧
        ∀ a ∈ S, ∀ b ∈ S, a ≠ b → s(a,b) ∈ E := by
  classical
  choose slots hsize hslots hmem using fun S : Finset V => vertex_pairs S
  have hbetween {S T : Finset V} (hS : S ∈ C) (hT : T ∈ C) (hne : S ≠ T)
      {A B : Finset V} (hA : A ∈ slots S) (hB : B ∈ slots T) : Disjoint A B :=
    Finset.disjoint_left.mpr (fun v hva hvb =>
      Finset.disjoint_left.mp (hdis hS hT hne) ((hmem S A hA).1 hva) ((hmem T B hB).1 hvb))
  have hd : (↑C : Set (Finset V)).PairwiseDisjoint slots := by
    intro S hS T hT hne
    apply Finset.disjoint_left.mpr
    intro A ha hb
    have he : A = ∅ := disjoint_self.mp (hbetween hS hT hne ha hb)
    have hc := (hmem S A ha).2
    simp [he] at hc
  refine ⟨C.biUnion slots,?_,?_,?_⟩
  · rw [card_biUnion hd]
    exact sum_congr rfl fun S _ => hsize S
  · intro A hA B hB hne
    obtain ⟨S,hS,ha⟩ := mem_biUnion.mp hA
    obtain ⟨T,hT,hb⟩ := mem_biUnion.mp hB
    by_cases h : S = T
    · subst T
      exact hslots S ha hb hne
    · exact hbetween hS hT h ha hb
  · intro A hA
    obtain ⟨S,hS,ha⟩ := mem_biUnion.mp hA
    obtain ⟨hsub,hcard⟩ := hmem S A ha
    exact ⟨fun _ hv => mem_biUnion.mpr ⟨S,hS,hsub hv⟩,hcard,
      fun a ha b hb h => complete S hS a (hsub ha) b (hsub hb) h⟩

#print axioms pairs_in_clique_family

end TuzaSplit.ExplicitBound
