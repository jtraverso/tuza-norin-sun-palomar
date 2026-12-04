module

public import PackingLeave
public import BlockSavings
public import TriangleFreeBipartite

@[expose] public section


namespace TuzaSplit.WeightedCore

open Finset TuzaSplit.SplitResidual TuzaSplit.ResidualGraph
open scoped Sym2

variable {V : Type*} [DecidableEq V]

def induced (E : Finset (Sym2 V)) (X : Finset V) : Finset (Sym2 V) :=
  E.filter fun e => e.toFinset ⊆ X

def linkInto (E : Finset (Sym2 V)) (T : Finset V) (x : V) : Finset V :=
  T.filter fun y => s(x,y) ∈ E

def weight (E L : Finset (Sym2 V)) (X : Finset V) : ℕ :=
  2*(induced E X).card+(induced L X).card

theorem mem_induced_pair {E : Finset (Sym2 V)} {X : Finset V} {x y : V} :
    s(x,y) ∈ induced E X ↔ s(x,y) ∈ E ∧ x ∈ X ∧ y ∈ X := by
  simp [induced,Sym2.toFinset_mk_eq,insert_subset_iff]

theorem induced_sdiff (E : Finset (Sym2 V)) (X D : Finset V) :
    induced E (X \ D) = VertexReservations.outside (induced E X) Sym2.toFinset D := by
  ext a
  simp only [induced,VertexReservations.outside,mem_filter,subset_sdiff]
  tauto

/-- Count the three parts of the induced edge set across a vertex partition. -/
theorem card_split (E : Finset (Sym2 V)) (R T : Finset V) :
    (induced E (R ∪ T)).card ≤ (induced E R).card + (induced E T).card +
      ∑ x ∈ R, (linkInto E T x).card := by
  let star (x : V) := (linkInto E T x).image (fun y => s(x,y))
  have hin : induced E (R ∪ T) ⊆ induced E R ∪ induced E T ∪ R.biUnion star := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨he, hx,hy⟩ := mem_induced_pair.mp he
      rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
      · exact mem_union_left _ (mem_union_left _ (mem_induced_pair.mpr ⟨he,hx,hy⟩))
      · exact mem_union_right _ (mem_biUnion.mpr
          ⟨x,hx,mem_image_of_mem _ (mem_filter.mpr ⟨hy,he⟩)⟩)
      · have hs : s(y,x) ∈ E := by rwa [Sym2.eq_swap]
        rw [Sym2.eq_swap (a := x) (b := y)]
        exact mem_union_right _ (mem_biUnion.mpr
          ⟨y,hy,mem_image_of_mem _ (mem_filter.mpr ⟨hx,hs⟩)⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_induced_pair.mpr ⟨he,hx,hy⟩))
  have hstar : (R.biUnion star).card ≤ ∑ x ∈ R, (linkInto E T x).card :=
    card_biUnion_le.trans (sum_le_sum (fun _ _ => card_image_le))
  exact (card_le_card hin).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) hstar))

variable [Fintype V]

theorem weight_delete {E L : Finset (Sym2 V)} (hE : E ⊆ cliqueEdges) (hL : L ⊆ E)
    (X D : Finset V) :
    weight E L X ≤ weight E L (X \ D) + 3*D.card*Fintype.card V := by
  have count (A : Finset (Sym2 V)) (hA : A ⊆ cliqueEdges) :
      (induced A X).card ≤ (induced A (X \ D)).card + D.card*Fintype.card V := by
    rw [induced_sdiff]
    apply VertexReservations.card_outside
    intro v _
    apply VertexReservations.edge_incidence
    intro e he
    exact (mem_filter.mp (hA ((mem_filter.mp he).1))).2
  have he := count E hE
  have hl := count L (hL.trans hE)
  unfold weight
  have h : 3*D.card*Fintype.card V = 3*(D.card*Fintype.card V) := by ring
  rw [h]
  omega

/-- The prices mark actual edges, and no marked edge belongs to a triangle. -/
theorem bare_of_disjoint_triangles {E L : Finset (Sym2 V)} (hE : E ⊆ cliqueEdges)
    (hL : L ⊆ E) (hf : ∀ T, IsPureTriangle E T → Disjoint T L)
    {x y : V} (hxy : s(x,y) ∈ L) : BlockSavings.Bare (graph E) x y := by
  have he := hL hxy
  have hne := Sym2.mk_isDiag_iff.not.mp (mem_filter.mp (hE he)).2
  refine ⟨⟨he,hne⟩,?_⟩
  intro z hz
  have ht : IsPureTriangle E (pure x y z) := by
    refine ⟨?_,x,y,z,hne,hz.1.ne,hz.2.ne,rfl⟩
    intro a ha
    simp only [SplitResidual.pure,mem_insert,mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact he
    · exact hz.1.1
    · exact hz.2.1
  exact disjoint_left.mp (hf _ ht) (by simp [SplitResidual.pure]) hxy

private theorem triangleEdges_subset {E : Finset (Sym2 V)} (hE : E ⊆ cliqueEdges)
    (T : Finset V) : induced E T ⊆ triangleEdges T := by
  intro e he
  induction e using Sym2.inductionOn with
  | _ x y =>
    obtain ⟨hE',hx,hy⟩ := mem_induced_pair.mp he
    exact mem_filter.mpr ⟨mk_mem_sym2_iff.mpr ⟨hx,hy⟩,(mem_filter.mp (hE hE')).2⟩

/-- A triangle removed from a K4-free region costs weighted mass at most
six units inside the triangle and four units per exterior vertex. -/
theorem triangle_weight_drop {E L : Finset (Sym2 V)} (hE : E ⊆ cliqueEdges)
    (hL : L ⊆ E) (hf : ∀ A, IsPureTriangle E A → Disjoint A L)
    (R T : Finset V) (hT : T ∈ (graph E).cliqueFinset 3)
    (h4 : ∀ x ∈ R, ∃ y ∈ T, s(x,y) ∉ E) :
    weight E L (R ∪ T) ≤ weight E L R + 6 + 4*R.card := by
  have ht := triangle_of_clique E hT
  have hTE : (induced E T).card ≤ 3 :=
    (card_le_card (triangleEdges_subset hE T)).trans_eq (TuzaSplit.PackingLeave.triangle_card ht)
  have hTL : (induced L T).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    exact disjoint_left.mp (hf _ ht) (triangleEdges_subset (hL.trans hE) T he) ((mem_filter.mp he).1)
  have hbound (x : V) (hx : x ∈ R) :
      2*(linkInto E T x).card + (linkInto L T x).card ≤ 4 := by
    by_cases hm : (linkInto L T x).Nonempty
    · obtain ⟨y,hy⟩ := hm
      obtain ⟨hyT,hxy⟩ := mem_filter.mp hy
      have hb := bare_of_disjoint_triangles hE hL hf hxy
      have hclique := (SimpleGraph.mem_cliqueFinset_iff.mp hT).1
      have he := BlockSavings.marked_link (graph E) T
        (fun a ha b hb hne => hclique ha hb hne) hyT hb
      have he' : linkInto E T x = {y} := by
        ext a
        by_cases hxa : x = a
        · subst a
          simp only [linkInto,mem_filter,mem_singleton]
          have hne : x ≠ y := hb.1.ne
          have hnd : s(x,x) ∉ E := fun h => (mem_filter.mp (hE h)).2 (by simp)
          simp [hne,hnd]
        · have hiff : (graph E).Adj x a ↔ s(x,a) ∈ E := ⟨And.left,fun h => ⟨h,hxa⟩⟩
          simpa only [linkInto,mem_filter,hiff] using Iff.of_eq (congrArg (a ∈ ·) he)
      have hsub : linkInto L T x ⊆ linkInto E T x := fun _ h =>
        mem_filter.mpr ⟨(mem_filter.mp h).1,hL (mem_filter.mp h).2⟩
      have hc := card_le_card hsub
      rw [he',card_singleton] at hc ⊢
      omega
    · have hm' := not_nonempty_iff_eq_empty.mp hm
      obtain ⟨y,hy,hxy⟩ := h4 x hx
      have hsub : linkInto E T x ⊂ T := by
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨filter_subset _ _,?_⟩
        intro heq
        exact hxy ((mem_filter.mp (heq.symm ▸ hy : y ∈ linkInto E T x)).2)
      have hc := card_lt_card hsub
      rw [(SimpleGraph.mem_cliqueFinset_iff.mp hT).2] at hc
      rw [hm',card_empty]
      omega
  have hsum := sum_le_sum (s := R) (g := fun _ => 4) (fun x hx => hbound x hx)
  simp only [sum_const,nsmul_eq_mul,sum_add_distrib,←mul_sum] at hsum
  change 2*(∑ x ∈ R, (linkInto E T x).card)+(∑ x ∈ R, (linkInto L T x).card)
    ≤ R.card*4 at hsum
  have he := card_split E R T
  have hl := card_split L R T
  unfold weight
  omega

theorem triangle_free_weight {E L : Finset (Sym2 V)} (hE : E ⊆ cliqueEdges)
    (hL : L ⊆ E) (R : Finset V) (hf : (graph E).CliqueFreeOn (↑R : Set V) 3) :
    4*weight E L R ≤ 3*R.card^2 := by
  classical
  let J := (graph E).induce (↑R : Set V)
  have hJ : J.CliqueFree 3 := (SimpleGraph.cliqueFree_induce_iff _ _ _).mpr hf
  have hm := TuzaSplit.TriangleFreeBipartite.mantel J hJ
  have he : (induced E R).card = J.edgeFinset.card := by
    calc
      _ = (induced (graph E).edgeFinset R).card :=
        congrArg (fun A => (induced A R).card) (edgeFinset_eq hE).symm
      _ = _ := SimpleGraph.card_filter_edgeFinset_toFinset_subset R
  have hc : Fintype.card (↥(↑R : Set V)) = R.card := Fintype.card_coe R
  change 4*J.edgeFinset.card ≤ Fintype.card (↥(↑R : Set V))^2 at hm
  rw [hc,←he] at hm
  have hl := card_le_card (filter_subset_filter _ hL : induced L R ⊆ induced E R)
  change (induced L R).card ≤ (induced E R).card at hl
  unfold weight
  omega

/-- Peel a disjoint family of triangles from a K4-free region. The certified
savings add on the same induced subgraphs through every deletion. -/
theorem triangle_peel {E L : Finset (Sym2 V)} (hE : E ⊆ cliqueEdges)
    (hL : L ⊆ E) (hf : ∀ A, IsPureTriangle E A → Disjoint A L)
    (X R : Finset V) (hRX : R ⊆ X) (h4 : (graph E).CliqueFreeOn (↑X : Set V) 4)
    (hbase : 4*weight E L R ≤ 3*R.card^2)
    (P : Finset (Finset V)) (hP : (↑P : Set (Finset V)).PairwiseDisjoint id)
    (hpr : Disjoint R (P.biUnion id))
    (hpt : ∀ T ∈ P, T ∈ (graph E).cliqueFinset 3 ∧ T ⊆ X) :
    4*weight E L (R ∪ P.biUnion id)+2*R.card*P.card+3*P.card^2 ≤
      3*(R.card+3*P.card)^2 := by
  induction P using Finset.induction_on with
  | empty => simpa using hbase
  | @insert T P hn ih =>
      let Y := R ∪ P.biUnion id
      have hsub : P ⊆ insert T P := subset_insert _ _
      have hp : (↑P : Set (Finset V)).PairwiseDisjoint id :=
        fun _ ha _ hb hn => hP (hsub ha) (hsub hb) hn
      have hrp : Disjoint R (P.biUnion id) :=
        hpr.mono_right (biUnion_subset_biUnion_of_subset_left _ hsub)
      have hpt' : ∀ U ∈ P, U ∈ (graph E).cliqueFinset 3 ∧ U ⊆ X :=
        fun U hU => hpt U (hsub hU)
      have ht := hpt T (mem_insert_self _ _)
      have hind := ih hp hrp hpt'
      have hYT : Disjoint Y T := by
        rw [disjoint_union_left]
        constructor
        · exact hpr.mono_right (fun x hx => mem_biUnion.mpr ⟨T,mem_insert_self _ _,hx⟩)
        · refine disjoint_left.mpr ?_
          intro x hx hx'
          obtain ⟨U,hU,hxU⟩ := mem_biUnion.mp hx
          exact disjoint_left.mp (hP (hsub hU) (mem_insert_self _ _)
            (fun h => hn (h ▸ hU))) hxU hx'
      have hYX : Y ⊆ X := union_subset hRX (by
        intro v hv
        obtain ⟨U,hU,hvU⟩ := mem_biUnion.mp hv
        exact (hpt' U hU).2 hvU)
      have hY : Y.card = R.card+3*P.card := by
        rw [show Y = R ∪ P.biUnion id from rfl,card_union_of_disjoint hrp,
          VertexReservations.card_vertices hp
            (fun U hU => (SimpleGraph.mem_cliqueFinset_iff.mp (hpt' U hU).1).2)]
        exact congrArg (R.card + ·) (Nat.mul_comm _ _)
      have hmiss (x : V) (hx : x ∈ Y) : ∃ y ∈ T, s(x,y) ∉ E := by
        by_contra! hc
        have hxt : x ∉ T := disjoint_left.mp hYT hx
        have hT := SimpleGraph.mem_cliqueFinset_iff.mp ht.1
        have hsubX : insert x T ⊆ X := insert_subset (hYX hx) ht.2
        apply h4 (t := insert x T) hsubX
        refine ⟨?_,?_⟩
        · rw [coe_insert]
          exact hT.1.insert (fun y hy hxy => ⟨hc y hy,hxy⟩)
        · rw [card_insert_of_notMem hxt,hT.2]
      have hstep := triangle_weight_drop hE hL hf Y T ht.1 hmiss
      rw [biUnion_insert,card_insert_of_notMem hn]
      rw [show R ∪ (id T ∪ P.biUnion id) = Y ∪ T by
        simp [Y,union_left_comm,union_comm]]
      change 4*weight E L Y + 2*R.card*P.card+3*P.card^2 ≤ _ at hind
      rw [hY] at hstep
      nlinarith only [hind,hstep]

theorem maximal_triangles_weight {E L : Finset (Sym2 V)} (hE : E ⊆ cliqueEdges)
    (hL : L ⊆ E) (hf : ∀ A, IsPureTriangle E A → Disjoint A L)
    (X : Finset V) (h4 : (graph E).CliqueFreeOn (↑X : Set V) 4) :
    ∃ P : Finset (Finset V), (↑P : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ T ∈ P, T ∈ (graph E).cliqueFinset 3 ∧ T ⊆ X) ∧
      (∀ T ∈ (graph E).cliqueFinset 3, T ⊆ X → ¬Disjoint T (P.biUnion id)) ∧
      3*P.card ≤ X.card ∧
      4*weight E L X + 2*X.card*P.card ≤ 3*X.card^2 + 3*P.card^2 := by
  let T := ((graph E).cliqueFinset 3).filter (· ⊆ X)
  obtain ⟨P,hP,hd,hmax⟩ := VertexReservations.maximal_family T id (fun A hA => card_pos.mp (by
    change 0 < A.card
    rw [(SimpleGraph.mem_cliqueFinset_iff.mp (mem_filter.mp hA).1).2]
    decide))
  have hpt : ∀ A ∈ P, A ∈ (graph E).cliqueFinset 3 ∧ A ⊆ X := fun A hA => mem_filter.mp (hP hA)
  have ht : ∀ A ∈ (graph E).cliqueFinset 3, A ⊆ X → ¬Disjoint A (P.biUnion id) :=
    fun A ha hX => hmax A (mem_filter.mpr ⟨ha,hX⟩)
  let Y := P.biUnion id
  let R := X \ Y
  have hyX : Y ⊆ X := biUnion_subset.mpr (fun A hA => (hpt A hA).2)
  have hc : Y.card = P.card*3 := VertexReservations.card_vertices hd
    (fun A hA => (SimpleGraph.mem_cliqueFinset_iff.mp (hpt A hA).1).2)
  have hdR : Disjoint R Y := disjoint_left.mpr (fun _ h => (mem_sdiff.mp h).2)
  have hfree : (graph E).CliqueFreeOn (↑R : Set V) 3 := by
    intro A hA hclique
    have hsub : A ⊆ R := hA
    exact ht A (SimpleGraph.mem_cliqueFinset_iff.mpr hclique) (hsub.trans sdiff_subset)
      (hdR.mono_left hsub)
  have hbase := triangle_free_weight hE hL R hfree
  have h := triangle_peel hE hL hf X R sdiff_subset h4 hbase P hd hdR hpt
  have heq : R ∪ Y = X := sdiff_union_of_subset hyX
  have hcard := card_sdiff_add_card_eq_card hyX
  change R.card+Y.card = X.card at hcard
  change 4*weight E L (R ∪ Y)+2*R.card*P.card+3*P.card^2 ≤
    3*(R.card+3*P.card)^2 at h
  rw [heq,←Nat.mul_comm P.card 3,←hc,hcard] at h
  refine ⟨P,hd,hpt,ht,by omega,?_⟩
  have hm := congrArg (fun n : ℕ => 2*n*P.card) hcard
  rw [hc] at hm
  nlinarith only [h, hm]

#print axioms card_split
#print axioms weight_delete
#print axioms bare_of_disjoint_triangles
#print axioms triangle_weight_drop
#print axioms triangle_free_weight
#print axioms triangle_peel
#print axioms maximal_triangles_weight

end TuzaSplit.WeightedCore
