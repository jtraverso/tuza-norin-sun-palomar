module

public import SplitResidual

public section

namespace TuzaSplit.ExplicitBound

open Finset
open scoped Sym2
open TuzaSplit.SplitResidual

variable {V : Type*} [DecidableEq V]

@[expose] def edgePartitionBudget (n : ℕ) : ℕ := (n/2)*((n+1)/2)

theorem edgePartitionBudget_mul (n : ℕ) :
    edgePartitionBudget n = (n/2)*((n+1)/2) := rfl

theorem edgePartitionBudget_eq (n : ℕ) : edgePartitionBudget n = n^2/4 := by
  obtain ⟨k,rfl | rfl⟩ : ∃ k : ℕ, n = 2*k ∨ n = 2*k+1 :=
    ⟨n/2,by omega⟩
  · unfold edgePartitionBudget
    rw [show (2*k)/2 = k by omega,show (2*k+1)/2 = k by omega,
      show (2*k)^2 = 4*(k*k) by ring]
    exact (Nat.mul_div_cancel_left _ (by decide)).symm
  · unfold edgePartitionBudget
    rw [show (2*k+1)/2 = k by omega,show (2*k+1+1)/2 = k+1 by omega,
      show (2*k+1)^2 = 4*(k*(k+1))+1 by ring]
    omega

private theorem edgePartitionBudget_succ (n : ℕ) :
    edgePartitionBudget (n+1) = edgePartitionBudget n+(n+1)/2 := by
  simp only [edgePartitionBudget]
  rw [show (n+1+1)/2 = n/2+1 by omega]
  ring

private def Supported (E : Finset (Sym2 V)) (S : Finset V) : Prop :=
  ∀ e ∈ E, ¬e.IsDiag ∧ e.toFinset ⊆ S

private def around (E : Finset (Sym2 V)) (S : Finset V) (v : V) : Finset V :=
  S.filter fun u => s(v,u) ∈ E

private def through (E : Finset (Sym2 V)) (v : V) : Finset (Sym2 V) :=
  E.filter fun e => v ∈ e.toFinset

private def neighborEdge (v : V) : V ↪ Sym2 V where
  toFun u := s(v,u)
  inj' := by
    intro a b h
    rcases Sym2.eq_iff.mp h with h | h
    · exact h.2
    · exact h.2.trans h.1

omit [DecidableEq V] in
@[simp] private theorem neighborEdge_apply (v u : V) : neighborEdge v u = s(v,u) := rfl

private theorem endpoints_nonempty (e : Sym2 V) : e.toFinset.Nonempty := by
  induction e using Sym2.inductionOn with
  | _ a b => exact ⟨a,by simp [Sym2.toFinset_mk_eq]⟩

private theorem map_around {E : Finset (Sym2 V)} {S : Finset V}
    (hE : Supported E S) (v : V) : (around E S v).map (neighborEdge v) = through E v := by
  ext e
  constructor
  · intro he
    obtain ⟨u,hu,rfl⟩ := mem_map.mp he
    exact mem_filter.mpr ⟨(mem_filter.mp hu).2,by simp [Sym2.toFinset_mk_eq]⟩
  · intro he
    induction e using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨he,hv⟩ := mem_filter.mp he
      have hEnds := (hE _ he).2
      simp only [Sym2.toFinset_mk_eq,mem_insert,mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact mem_map.mpr ⟨b,mem_filter.mpr ⟨hEnds (by simp [Sym2.toFinset_mk_eq]),he⟩,rfl⟩
      · refine mem_map.mpr ⟨a,mem_filter.mpr ⟨hEnds (by simp [Sym2.toFinset_mk_eq]),?_⟩,?_⟩
        · rwa [Sym2.eq_swap]
        · exact Sym2.eq_swap

private theorem supported_delete {E : Finset (Sym2 V)} {S : Finset V}
    (hE : Supported E S) (v : V) (R : Finset (Sym2 V)) :
    Supported (E \ (through E v ∪ R)) (S.erase v) := by
  intro e he
  obtain ⟨heE,hout⟩ := mem_sdiff.mp he
  refine ⟨(hE e heE).1,fun u hu => mem_erase.mpr ⟨?_,(hE e heE).2 hu⟩⟩
  rintro rfl
  exact hout (mem_union_left _ (mem_filter.mpr ⟨heE,hu⟩))

private def VertexDisjoint (M : Finset (Sym2 V)) : Prop :=
  (↑M : Set (Sym2 V)).PairwiseDisjoint Sym2.toFinset

private theorem maximum_vertex_disjoint (E : Finset (Sym2 V)) :
    ∃ M ⊆ E, VertexDisjoint M ∧
      ∀ R ⊆ E, VertexDisjoint R → R.card ≤ M.card := by
  classical
  obtain ⟨M,hM,hmax⟩ := exists_max_image (E.powerset.filter VertexDisjoint) card
    ⟨∅,mem_filter.mpr ⟨by simp,by simp [VertexDisjoint,Set.PairwiseDisjoint,Set.Pairwise]⟩⟩
  exact ⟨M,mem_powerset.mp (mem_filter.mp hM).1,(mem_filter.mp hM).2,
    fun R hRE hR => hmax R (mem_filter.mpr ⟨mem_powerset.mpr hRE,hR⟩)⟩

private theorem card_endpoints {E M : Finset (Sym2 V)} {S : Finset V}
    (hE : Supported E S) (hME : M ⊆ E) (hM : VertexDisjoint M) :
    (M.biUnion Sym2.toFinset).card = 2*M.card := by
  rw [card_biUnion]
  · calc
      _ = ∑ e ∈ M, (2:ℕ) := by
        apply sum_congr rfl
        intro e he
        have hn := (hE e (hME he)).1
        induction e using Sym2.inductionOn with
        | _ a b =>
          rw [Sym2.mk_isDiag_iff] at hn
          simp [Sym2.toFinset_mk_eq,hn]
      _ = _ := by simp [Nat.mul_comm]
  · exact hM

private theorem endpoints_meet {E M : Finset (Sym2 V)} (hME : M ⊆ E)
    (hM : VertexDisjoint M) (hmax : ∀ R ⊆ E, VertexDisjoint R → R.card ≤ M.card)
    {e : Sym2 V} (he : e ∈ E) : ¬Disjoint e.toFinset (M.biUnion Sym2.toFinset) := by
  intro hdis
  have hn : e ∉ M := by
    intro hem
    obtain ⟨u,hu⟩ := endpoints_nonempty e
    exact disjoint_left.mp hdis hu (mem_biUnion.mpr ⟨e,hem,hu⟩)
  have hi : VertexDisjoint (insert e M) := by
    intro a ha b hb hab
    simp only [coe_insert,Set.mem_insert_iff,mem_coe] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact (hab rfl).elim
    · exact hdis.mono_right (by
        intro u hu
        exact mem_biUnion.mpr ⟨b,hb,hu⟩)
    · exact (hdis.mono_right (by
        intro u hu
        exact mem_biUnion.mpr ⟨a,ha,hu⟩)).symm
    · exact hM ha hb hab
  have h := hmax (insert e M) (insert_subset_iff.mpr ⟨he,hME⟩) hi
  rw [card_insert_of_notMem hn] at h
  omega

private def within (E : Finset (Sym2 V)) (T : Finset V) : Finset (Sym2 V) :=
  E.filter fun e => e.toFinset ⊆ T

private theorem minimum_neighbor_matching {E : Finset (Sym2 V)} {S : Finset V}
    (hE : Supported E S) (v : V)
    (hmin : ∀ u ∈ S, (around E S v).card ≤ (around E S u).card) :
    ∃ M ⊆ within E (around E S v), VertexDisjoint M ∧
      (around E S v).card ≤ S.card/2 + M.card := by
  classical
  let T := around E S v
  obtain ⟨M,hMsub,hM,hmax⟩ := maximum_vertex_disjoint (within E T)
  let U := M.biUnion Sym2.toFinset
  have hME : M ⊆ E := hMsub.trans (filter_subset _ _)
  have hU : U.card = 2*M.card := card_endpoints hE hME hM
  have hTS : T ⊆ S := filter_subset _ _
  refine ⟨M,hMsub,hM,?_⟩
  change T.card ≤ S.card/2 + M.card
  by_cases h : T ⊆ U
  · have h₁ := card_le_card h
    have h₂ := card_le_card hTS
    omega
  · obtain ⟨u,hu,huU⟩ := not_subset.mp h
    have hal : around E S u ∩ T ⊆ U := by
      intro w hw
      obtain ⟨hwN,hwT⟩ := mem_inter.mp hw
      by_contra hwU
      have he : s(u,w) ∈ within E T := mem_filter.mpr ⟨(mem_filter.mp hwN).2,by
        rw [Sym2.toFinset_mk_eq]
        exact insert_subset_iff.mpr ⟨hu,singleton_subset_iff.mpr hwT⟩⟩
      apply endpoints_meet hMsub hM hmax he
      rw [disjoint_left]
      intro a ha haU
      simp only [Sym2.toFinset_mk_eq,mem_insert,mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact huU haU
      · exact hwU haU
    have h₁ := card_le_card hal
    have h₂ : (around E S u ∪ T).card ≤ S.card :=
      card_le_card (union_subset (filter_subset _ _) hTS)
    have h₃ := card_union_add_card_inter (around E S u) T
    have h₄ : T.card ≤ (around E S u).card := hmin u (hTS hu)
    omega

private def attached (v : V) (e : Sym2 V) : Finset (Sym2 V) :=
  insert e (e.toFinset.map (neighborEdge v))

private theorem attachment {E M : Finset (Sym2 V)} {S : Finset V} (hE : Supported E S)
    (v : V) (hME : M ⊆ E) (hM : VertexDisjoint M)
    (hv : ∀ e ∈ M, v ∉ e.toFinset)
    (hStar : ∀ e ∈ M, ∀ u ∈ e.toFinset, s(v,u) ∈ E)
    {Q : Finset (Finset (Sym2 V))} (hQ : PurePacking (E \ (through E v ∪ M)) Q) :
    ∃ P, PurePacking E P ∧ P.card = M.card+Q.card := by
  classical
  let A := M.image (attached v)
  have hbase {e : Sym2 V} (h : v ∉ e.toFinset) {f : Sym2 V} (he : e ∈ attached v f) : e = f := by
    rcases mem_insert.mp he with he | he
    · exact he
    · obtain ⟨u,hu,hEq⟩ := mem_map.mp he
      rw [← hEq] at h
      exact (h (by simp [Sym2.toFinset_mk_eq])).elim
  have hAcard : A.card = M.card :=
    card_image_of_injOn (fun e he f _ hh => hbase (hv e he) (hh ▸ mem_insert_self _ _))
  have hAsub {e : Sym2 V} (he : e ∈ M) : attached v e ⊆ E := by
    intro f hf
    rcases mem_insert.mp hf with rfl | h
    · exact hME he
    · obtain ⟨u,hu,rfl⟩ := mem_map.mp h
      exact hStar e he u hu
  have hApure {a : Finset (Sym2 V)} (ha : a ∈ A) : IsPureTriangle E a := by
    obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    have hn := (hE e (hME he)).1
    have hv' := hv e he
    refine ⟨hAsub he,?_⟩
    induction e using Sym2.inductionOn with
    | _ a b =>
      rw [Sym2.mk_isDiag_iff] at hn
      simp only [Sym2.toFinset_mk_eq,mem_insert,mem_singleton,not_or] at hv'
      refine ⟨v,a,b,hv'.1,hv'.2,hn,?_⟩
      ext k
      simp [attached,Sym2.toFinset_mk_eq,SplitResidual.pure,or_comm,or_assoc]
  have hAdis : (↑A : Set (Finset (Sym2 V))).PairwiseDisjoint id := by
    intro a ha b hb hab
    obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hb
    have hef : e ≠ f := fun h => hab (congrArg (attached v) h)
    apply disjoint_left.mpr
    intro k hk hk'
    by_cases hou : v ∈ k.toFinset
    · have fromStar {g : Sym2 V} (hg : g ∈ M) (hkg : k ∈ attached v g) :
          ∃ u ∈ g.toFinset, neighborEdge v u = k := by
        rcases mem_insert.mp hkg with hEq | h
        · exact (hv g hg (hEq ▸ hou)).elim
        · exact mem_map.mp h
      obtain ⟨u,hu,hu'⟩ := fromStar he hk
      obtain ⟨w,hw,hw'⟩ := fromStar hf hk'
      have h := (neighborEdge v).injective (hu'.trans hw'.symm)
      exact disjoint_left.mp (hM he hf hef) hu (h ▸ hw)
    · exact hef ((hbase hou hk).symm.trans (hbase hou hk'))
  have hsep {a b : Finset (Sym2 V)} (ha : a ∈ A) (hb : b ∈ Q) : Disjoint a b := by
    obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    apply disjoint_left.mpr
    intro k hk hk'
    have havoid := (mem_sdiff.mp ((hQ.1 b hb).1 hk')).2
    rcases mem_insert.mp hk with rfl | hk
    · exact havoid (mem_union_right _ he)
    · obtain ⟨u,hu,rfl⟩ := mem_map.mp hk
      exact havoid (mem_union_left _ (mem_filter.mpr
        ⟨hStar e he u hu,by simp [Sym2.toFinset_mk_eq]⟩))
  have hAQ : Disjoint A Q := by
    apply disjoint_left.mpr
    intro a ha hq
    obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    exact disjoint_left.mp (hsep ha hq) (mem_insert_self _ _) (mem_insert_self _ _)
  refine ⟨A ∪ Q, ⟨?_,?_⟩,?_⟩
  · intro a ha
    rcases mem_union.mp ha with ha | hq
    · exact hApure ha
    · have h := hQ.1 a hq
      exact ⟨h.1.trans sdiff_subset,h.2⟩
  · intro a ha b hb hab
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
    · exact hAdis ha hb hab
    · exact hsep ha hb
    · exact (hsep hb ha).symm
    · exact hQ.2 ha hb hab
  · rw [card_union_of_disjoint hAQ,hAcard]

private theorem edge_partition_on (E : Finset (Sym2 V)) (S : Finset V) (hE : Supported E S) :
    ∃ P, PurePacking E P ∧ E.card ≤ edgePartitionBudget S.card + 2*P.card := by
  classical
  induction S using Finset.strongInductionOn generalizing E with
  | _ S ih =>
    by_cases hs : S.Nonempty
    · obtain ⟨v,hv,hmin⟩ := exists_min_image S (fun u => (around E S u).card) hs
      let T := around E S v
      have hvT : v ∉ T := by
        intro h
        exact (hE _ (mem_filter.mp h).2).1 (Sym2.mk_isDiag_iff.mpr rfl)
      have hex : ∃ M ⊆ within E T, VertexDisjoint M ∧ T.card ≤ S.card/2+M.card := by
        by_cases hd : T.card ≤ S.card/2
        · exact ⟨∅,empty_subset _,by simp [VertexDisjoint,Set.PairwiseDisjoint,Set.Pairwise],
            by simpa using hd⟩
        · exact minimum_neighbor_matching hE v hmin
      obtain ⟨M,hMsub,hM,hD⟩ := hex
      have hME : M ⊆ E := hMsub.trans (filter_subset _ _)
      have hvM (e : Sym2 V) (he : e ∈ M) : v ∉ e.toFinset :=
        fun hvE => hvT ((mem_filter.mp (hMsub he)).2 hvE)
      have hStar (e : Sym2 V) (he : e ∈ M) (u : V) (hu : u ∈ e.toFinset) : s(v,u) ∈ E :=
        (mem_filter.mp ((mem_filter.mp (hMsub he)).2 hu)).2
      let E' := E \ (through E v ∪ M)
      obtain ⟨Q,hQ,hQcard⟩ := ih (S.erase v) (erase_ssubset hv) E' (supported_delete hE v M)
      obtain ⟨P,hP,hPcard⟩ := attachment hE v hME hM hvM hStar hQ
      have hdis : Disjoint (through E v) M :=
        disjoint_left.mpr fun e he hm => hvM e hm (mem_filter.mp he).2
      have hd : (through E v).card = T.card := by
        rw [← map_around hE v,card_map]
      have hcost : E'.card + (through E v ∪ M).card = E.card :=
        card_sdiff_add_card_eq_card (union_subset (filter_subset _ _) hME)
      rw [card_union_of_disjoint hdis,hd] at hcost
      change E'.card + (T.card + M.card) = E.card at hcost
      have hstep : edgePartitionBudget S.card =
          edgePartitionBudget (S.erase v).card + S.card/2 := by
        simpa only [card_erase_add_one hv] using edgePartitionBudget_succ (S.erase v).card
      exact ⟨P,hP,by omega⟩
    · have hempty : E = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨u,hu⟩ := endpoints_nonempty e
        exact hs ⟨u,(hE e he).2 hu⟩
      rw [hempty]
      exact ⟨∅,by simp [PurePacking,Set.PairwiseDisjoint,Set.Pairwise]⟩

/-- The edge-and-triangle decomposition inequality of Erdős, Goodman and Pósa. -/
theorem erdos_goodman_posa [Fintype V] (E : Finset (Sym2 V))
    (hE : E ⊆ (cliqueEdges : Finset (Sym2 V))) :
    ∃ P, PurePacking E P ∧ E.card ≤ edgePartitionBudget (Fintype.card V) + 2*P.card := by
  have hsupport : Supported E univ := fun e he => ⟨(mem_filter.mp (hE he)).2,subset_univ _⟩
  simpa only [card_univ] using edge_partition_on E univ hsupport

#print axioms erdos_goodman_posa

end TuzaSplit.ExplicitBound
