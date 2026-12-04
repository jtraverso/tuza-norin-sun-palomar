module

public import WeightedCore

@[expose] public section


namespace TuzaSplit.BlockCutLift

open Finset TuzaSplit.SplitResidual TuzaSplit.ResidualGraph TuzaSplit.WeightedCore
open scoped Sym2

variable {V : Type*} [DecidableEq V] [Fintype V]

omit [Fintype V] in
private theorem map_link (E : Finset (Sym2 V)) (T : Finset V) {f : Fin 4 ↪ V}
    (hf : univ.map f = T) (x : V) :
    (linkInto E T x).card = (univ.filter fun i => s(x,f i) ∈ E).card := by
  rw [←hf,linkInto,filter_map,card_map]
  rfl

private theorem restrict_internal (E : Finset (Sym2 V)) (X : Finset V) (c : V → Bool) :
    induced (internal E c) X = internal (induced E X) c := by
  ext e
  induction e using Sym2.inductionOn with
  | _ x y =>
    simp only [mem_induced_pair,mem_internal_pair]
    tauto

private theorem induced_pair_le_one {E : Finset (Sym2 V)} (hE : E ⊆ cliqueEdges)
    {X : Finset V} (hX : X.card = 2) : (induced E X).card ≤ 1 := by
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hX
  apply (card_le_card (t := {s(x,y)}) ?_).trans (by simp)
  intro e he
  induction e using Sym2.inductionOn with
  | _ a b =>
    obtain ⟨he,ha,hb⟩ := mem_induced_pair.mp he
    have hne := Sym2.mk_isDiag_iff.not.mp (mem_filter.mp (hE he)).2
    simp only [mem_insert,mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hne rfl).elim
    · exact mem_singleton_self _
    · exact mem_singleton.mpr Sym2.eq_swap
    · exact (hne rfl).elim

private theorem mark_link {E L : Finset (Sym2 V)} (hE : E ⊆ cliqueEdges)
    (hL : L ⊆ E) (hfree : ∀ A, IsPureTriangle E A → Disjoint A L)
    (T : Finset V) (ht : (graph E).IsClique (↑T : Set V))
    (x : V) (hx : (linkInto L T x).Nonempty) :
    (linkInto E T x).card = 1 ∧ (linkInto L T x).card = 1 := by
  obtain ⟨y,hy⟩ := hx
  obtain ⟨hyT,hxy⟩ := mem_filter.mp hy
  have hBare := bare_of_disjoint_triangles hE hL hfree hxy
  have he := BlockSavings.marked_link (graph E) T
    (fun _ ha _ hb hne => ht ha hb hne) hyT hBare
  have hlinks : linkInto E T x = T.filter ((graph E).Adj x) := by
    ext a
    simp only [linkInto,mem_filter]
    refine and_congr_right fun _ => ⟨fun ha => ⟨ha,?_⟩,And.left⟩
    exact Sym2.mk_isDiag_iff.not.mp (mem_filter.mp (hE ha)).2
  have hE1 : (linkInto E T x).card = 1 := by rw [hlinks,he,card_singleton]
  have hL1 := card_le_card (show linkInto L T x ⊆ linkInto E T x from
    fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,hL (mem_filter.mp h).2⟩)
  have hL1 : (linkInto L T x).card ≤ 1 := hL1.trans_eq hE1
  exact ⟨hE1,by have h := card_pos.mpr ⟨y,hy⟩; omega⟩

/-- The six-way local budget lifts to the physical edges of a single block. -/
theorem extend {E L : Finset (Sym2 V)} (hE : E ⊆ cliqueEdges) (hL : L ⊆ E)
    (hfree : ∀ A, IsPureTriangle E A → Disjoint A L)
    (X T : Finset V) (hXT : Disjoint X T)
    (ht : (graph E).IsNClique 4 T)
    (P : Finset (Finset V)) (hp : (↑P : Set (Finset V)).PairwiseDisjoint id)
    (hpairs : ∀ R ∈ P, R.card = 2 ∧ R ⊆ X ∧ ∀ a ∈ R, ∀ b ∈ R, a ≠ b → s(a,b) ∈ L)
    (c : V → Bool) :
    ∃ c' : V → Bool, (∀ x ∈ X, c' x = c x) ∧
      (internal (induced E (X ∪ T)) c').card+(induced L (X ∪ T)).card+P.card ≤
        (internal (induced E X) c).card+(induced L X).card + 2 + 2*X.card := by
  classical
  let g : Fin 4 ≃ ↥T := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe T]; exact ht.2)).symm
  let f : Fin 4 ↪ V := g.toEmbedding.trans (Function.Embedding.subtype _)
  have hf : univ.map f = T := by
    ext v
    refine ⟨?_,?_⟩
    · intro hv
      obtain ⟨i,_,rfl⟩ := mem_map.mp hv
      exact (g i).2
    · intro hv
      exact mem_map.mpr ⟨g.symm ⟨v,hv⟩,mem_univ _,congrArg Subtype.val (g.apply_symm_apply _)⟩
  let N (x : V) := univ.filter fun i => s(x,f i) ∈ E
  let mark (x : V) := decide (linkInto L T x).Nonempty
  have hpair : ∀ R ∈ P, R.card = 2 ∧ R ⊆ X := fun R hR => ⟨(hpairs R hR).1,(hpairs R hR).2.1⟩
  have hN : ∀ R ∈ P, ∀ a ∈ R, ∀ b ∈ R, a ≠ b → Disjoint (N a) (N b) := by
    intro R hR a ha b hb hab
    have hm := bare_of_disjoint_triangles hE hL hfree ((hpairs R hR).2.2 a ha b hb hab)
    refine disjoint_left.mpr fun i hi hj => hm.2 (f i) ⟨?_,?_⟩
    · have he := (mem_filter.mp hi).2
      exact ⟨he,Sym2.mk_isDiag_iff.not.mp (mem_filter.mp (hE he)).2⟩
    · have he := (mem_filter.mp hj).2
      exact ⟨he,Sym2.mk_isDiag_iff.not.mp (mem_filter.mp (hE he)).2⟩
  have hmark (x : V) (hx : mark x = true) : (N x).card = 1 := by
    rw [←map_link E T hf x]
    exact (mark_link hE hL hfree T ht.1 x (of_decide_eq_true hx)).1
  obtain ⟨S,hS,hlocal⟩ := BlockSavings.choose_extension X P N mark c hp hpair hN (fun x _ => hmark x)
  let A := S.map f
  let B := (univ \ S).map f
  have hA : A.card = 2 := (card_map _).trans hS
  have hB : B.card = 2 := by
    have h := card_sdiff_add_card_eq_card (subset_univ S)
    simp only [card_univ,Fintype.card_fin] at h
    rw [hS] at h
    change ((univ \ S).map f).card = 2
    rw [card_map]
    omega
  let c' (v : V) := if v ∈ T then decide (v ∈ A) else c v
  have agree (x : V) (hx : x ∈ X) : c' x = c x := by
    simp [c',disjoint_left.mp hXT hx]
  have col (i : Fin 4) : c' (f i) = decide (i ∈ S) := by
    have hi : f i ∈ T := hf ▸ mem_map_of_mem f (mem_univ _)
    simp [c',hi,A]
  have hin : (internal (induced E T) c').card ≤ 2 := by
    have hsub : internal (induced E T) c' ⊆ induced E A ∪ induced E B := by
      intro e he
      induction e using Sym2.inductionOn with
      | _ x y =>
        obtain ⟨he,hsame⟩ := mem_internal_pair.mp he
        obtain ⟨heE,hx,hy⟩ := mem_induced_pair.mp he
        rw [←hf] at hx hy
        obtain ⟨i,_,rfl⟩ := mem_map.mp hx
        obtain ⟨j,_,rfl⟩ := mem_map.mp hy
        rw [col,col] at hsame
        have heq := decide_eq_decide.mp hsame
        by_cases hi : i ∈ S
        · exact mem_union_left _ (mem_induced_pair.mpr
            ⟨heE,mem_map_of_mem f hi,mem_map_of_mem f (heq.mp hi)⟩)
        · have hj : j ∉ S := fun h => hi (heq.mpr h)
          exact mem_union_right _ (mem_induced_pair.mpr
            ⟨heE,mem_map_of_mem f (mem_sdiff.mpr ⟨mem_univ _,hi⟩),
              mem_map_of_mem f (mem_sdiff.mpr ⟨mem_univ _,hj⟩)⟩)
    have hx := (card_le_card hsub).trans (card_union_le _ _)
    have ha := induced_pair_le_one hE hA
    have hb := induced_pair_le_one hE hB
    omega
  have hmark_in : induced L T = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨he,hx,hy⟩ := mem_induced_pair.mp he
      have hxy := bare_of_disjoint_triangles hE hL hfree he
      have hnon : (T \ {x,y}).Nonempty := by
        have hh := le_card_sdiff ({x,y} : Finset V) T
        rw [ht.2,card_pair hxy.1.ne] at hh
        exact card_pos.mp (by omega)
      obtain ⟨z,hz⟩ := hnon
      obtain ⟨hzT,hz⟩ := mem_sdiff.mp hz
      exact hxy.2 z ⟨ht.1 hx hzT (fun h => hz (h ▸ mem_insert_self _ _)),
        ht.1 hy hzT (fun h => hz (h ▸ mem_insert_of_mem (mem_singleton_self _)))⟩
  have hcross (x : V) (hx : x ∈ X) :
      (linkInto (internal E c') T x).card = BlockSavings.inside (N x) S (c x) := by
    rw [map_link _ T hf]
    have he : (univ.filter fun i => s(x,f i) ∈ internal E c') =
        (if c x then N x ∩ S else N x \ S) := by
      ext i
      simp only [mem_filter,mem_univ,true_and,mem_internal_pair,agree x hx,col]
      cases c x <;> simp [N]
    rw [he]
    cases c x <;> rfl
  have hcrossL (x : V) : (linkInto L T x).card = (mark x).toNat := by
    by_cases hx : (linkInto L T x).Nonempty
    · rw [(mark_link hE hL hfree T ht.1 x hx).2]
      simp [mark,hx]
    · rw [not_nonempty_iff_eq_empty.mp hx,card_empty]
      simp [mark,hx]
  have hkeep : internal (induced E X) c' = internal (induced E X) c := by
    ext e
    induction e using Sym2.inductionOn with
    | _ x y =>
      simp only [mem_internal_pair,mem_induced_pair]
      constructor <;> rintro ⟨⟨he,hx,hy⟩,hh⟩
      · exact ⟨⟨he,hx,hy⟩,by simpa only [agree x hx,agree y hy] using hh⟩
      · exact ⟨⟨he,hx,hy⟩,by rwa [agree x hx,agree y hy]⟩
  have hc1 := card_split (internal E c') X T
  rw [restrict_internal,restrict_internal,restrict_internal,hkeep] at hc1
  have hc2 := card_split L X T
  rw [hmark_in,card_empty,add_zero] at hc2
  have h1' : (∑ x ∈ X, (linkInto (internal E c') T x).card) =
      ∑ x ∈ X, BlockSavings.inside (N x) S (c x) := sum_congr rfl hcross
  have h2' : (∑ x ∈ X, (linkInto L T x).card) = ∑ x ∈ X, (mark x).toNat :=
    sum_congr rfl (fun x _ => hcrossL x)
  rw [h1'] at hc1
  rw [h2'] at hc2
  exact ⟨c',agree,by omega⟩

/-- Lift one base cut over disjoint K4s, paying all of them with the same
outside marked matching. -/
theorem extend_blocks {E L : Finset (Sym2 V)} (hE : E ⊆ cliqueEdges) (hL : L ⊆ E)
    (hfree : ∀ A, IsPureTriangle E A → Disjoint A L)
    (X : Finset V) (P : Finset (Finset V))
    (hp : (↑P : Set (Finset V)).PairwiseDisjoint id)
    (hpairs : ∀ R ∈ P, R.card = 2 ∧ R ⊆ X ∧ ∀ a ∈ R, ∀ b ∈ R, a ≠ b → s(a,b) ∈ L)
    (c : V → Bool)
    (hbase : 4*((internal (induced E X) c).card+(induced L X).card) ≤ X.card^2)
    (B : Finset (Finset V)) (hB : (↑B : Set (Finset V)).PairwiseDisjoint id)
    (hd : Disjoint X (B.biUnion id))
    (hblocks : ∀ T ∈ B, (graph E).IsNClique 4 T) :
    ∃ c' : V → Bool, (∀ x ∈ X, c' x = c x) ∧
      4*((internal (induced E (X ∪ B.biUnion id)) c').card+
        (induced L (X ∪ B.biUnion id)).card)+4*B.card*(P.card+2) ≤ (X.card+4*B.card)^2 := by
  induction B using Finset.induction_on with
  | empty => exact ⟨c,fun _ _ => rfl,by simpa using hbase⟩
  | @insert T B hn ih =>
      let Y := X ∪ B.biUnion id
      have hsub : B ⊆ insert T B := subset_insert _ _
      have hBb : (↑B : Set (Finset V)).PairwiseDisjoint id :=
        fun _ ha _ hb hn => hB (hsub ha) (hsub hb) hn
      have hdB : Disjoint X (B.biUnion id) :=
        hd.mono_right (biUnion_subset_biUnion_of_subset_left _ hsub)
      have hok : ∀ U ∈ B, (graph E).IsNClique 4 U := fun U hU => hblocks U (hsub hU)
      have hYT : Disjoint Y T := by
        rw [disjoint_union_left]
        constructor
        · exact hd.mono_right (fun _ h => mem_biUnion.mpr ⟨T,mem_insert_self _ _,h⟩)
        · apply disjoint_left.mpr
          intro v hv hvT
          obtain ⟨U,hU,hvU⟩ := mem_biUnion.mp hv
          exact disjoint_left.mp (hB (hsub hU) (mem_insert_self _ _)
            (fun h => hn (h ▸ hU))) hvU hvT
      have hY : Y.card = X.card+4*B.card := by
        rw [show Y = X ∪ B.biUnion id from rfl,card_union_of_disjoint hdB,
          VertexReservations.card_vertices hBb (fun U hU => (hok U hU).2)]
        exact congrArg (X.card+·) (Nat.mul_comm _ _)
      have hPY : ∀ R ∈ P, R.card = 2 ∧ R ⊆ Y ∧ ∀ a ∈ R, ∀ b ∈ R, a ≠ b → s(a,b) ∈ L := by
        intro R hR
        obtain ⟨h2,hX,hlink⟩ := hpairs R hR
        exact ⟨h2,hX.trans subset_union_left,hlink⟩
      obtain ⟨c₀,hc₀,hi⟩ := ih hBb hdB hok
      obtain ⟨c₁,hc₁,hs⟩ := extend hE hL hfree Y T hYT
        (hblocks T (mem_insert_self _ _)) P hp hPY c₀
      refine ⟨c₁,fun x hx => (hc₁ x (mem_union_left _ hx)).trans (hc₀ x hx),?_⟩
      rw [biUnion_insert,card_insert_of_notMem hn]
      rw [show X ∪ (id T ∪ B.biUnion id) = Y ∪ T by simp [Y,union_left_comm,union_comm]]
      change 4*((internal (induced E Y) c₀).card+(induced L Y).card)+4*B.card*(P.card+2) ≤
        (X.card+4*B.card)^2 at hi
      rw [hY] at hs
      nlinarith only [hi,hs]

#print axioms extend
#print axioms extend_blocks

end TuzaSplit.BlockCutLift
