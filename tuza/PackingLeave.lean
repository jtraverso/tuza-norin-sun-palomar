module

public import SplitResidual

@[expose] public section


namespace TuzaSplit.PackingLeave

open Finset TuzaSplit.SplitResidual
open scoped Sym2

variable {V : Type*} [DecidableEq V]

theorem triangle_card {E T : Finset (Sym2 V)} (hT : IsPureTriangle E T) :
    T.card = 3 := by
  obtain ⟨_,a,b,c,hab,hac,hbc,rfl⟩ := hT
  have h1 : s(a,b) ≠ s(a,c) := by
    intro h
    rcases (Sym2.mk_eq_mk_iff (p := (a,b)) (q := (a,c))).mp h with h | h
    · exact hbc (congrArg Prod.snd h)
    · exact hac (congrArg Prod.fst h)
  have h2 : s(a,b) ≠ s(b,c) := by
    intro h
    rcases (Sym2.mk_eq_mk_iff (p := (a,b)) (q := (b,c))).mp h with h | h
    · exact hab (congrArg Prod.fst h)
    · exact hac (congrArg Prod.fst h)
  have h3 : s(a,c) ≠ s(b,c) := by
    intro h
    rcases (Sym2.mk_eq_mk_iff (p := (a,c)) (q := (b,c))).mp h with h | h
    · exact hab (congrArg Prod.fst h)
    · exact hac (congrArg Prod.fst h)
  simp [SplitResidual.pure,card_insert_of_notMem,h1,h2,h3]

def used (Q : Finset (Finset (Sym2 V))) : Finset (Sym2 V) := Q.biUnion id

def leave (E : Finset (Sym2 V)) (Q : Finset (Finset (Sym2 V))) : Finset (Sym2 V) := E \ used Q

theorem card_used {E : Finset (Sym2 V)} {Q : Finset (Finset (Sym2 V))}
    (hQ : PurePacking E Q) : (used Q).card = 3*Q.card := by
  classical
  rw [used,card_biUnion hQ.2]
  simpa [mul_comm] using (sum_congr rfl
    (fun T hT => triangle_card (hQ.1 T hT)) :
      (∑ T ∈ Q, #(id T)) = ∑ _T ∈ Q, (3 : ℕ))

theorem used_subset {E : Finset (Sym2 V)} {Q : Finset (Finset (Sym2 V))}
    (hQ : PurePacking E Q) : used Q ⊆ E := by
  intro e he
  obtain ⟨T,hT,he'⟩ := mem_biUnion.mp he
  exact (hQ.1 T hT).1 he'

theorem card_leave {E : Finset (Sym2 V)} {Q : Finset (Finset (Sym2 V))}
    (hQ : PurePacking E Q) : (leave E Q).card + 3*Q.card = E.card := by
  rw [← card_used hQ, leave,card_sdiff_add_card_eq_card (used_subset hQ)]

theorem no_triangle_in_leave {E : Finset (Sym2 V)} {Q : Finset (Finset (Sym2 V))}
    (hQ : PurePacking E Q) (hm : ∀ Z, PurePacking E Z → Z.card ≤ Q.card)
    {T : Finset (Sym2 V)} : ¬ IsPureTriangle (leave E Q) T := by
  intro hT
  have hsep (U : Finset (Sym2 V)) (hU : U ∈ Q) : Disjoint T U :=
    disjoint_left.mpr fun e he he' => (mem_sdiff.mp (hT.1 he)).2
      (mem_biUnion.mpr ⟨U,hU,he'⟩)
  have hnot : T ∉ Q := by
    intro h
    have hempty := disjoint_self.mp (hsep T h)
    have hcard := triangle_card hT
    simp [hempty] at hcard
  have hins : PurePacking E (insert T Q) := by
    refine ⟨?_, ?_⟩
    · intro U hU
      rcases mem_insert.mp hU with rfl | h
      · exact ⟨hT.1.trans sdiff_subset,hT.2⟩
      · exact hQ.1 _ h
    · intro U hU W hW hne
      change Disjoint U W
      rcases mem_insert.mp hU with rfl | hu <;> rcases mem_insert.mp hW with rfl | hw
      · exact (hne rfl).elim
      · exact hsep W hw
      · exact (hsep U hu).symm
      · exact hQ.2 hu hw hne
  have h := hm _ hins
  rw [card_insert_of_notMem hnot] at h
  omega

/-- Packings in the available edges combine physically with all retained
triangles. This is the cardinality form of the exchange used in the core. -/
theorem replacement_bound {E : Finset (Sym2 V)} {Q A R : Finset (Finset (Sym2 V))}
    (hQ : PurePacking E Q) (hm : ∀ Z, PurePacking E Z → Z.card ≤ Q.card)
    (hA : A ⊆ Q) (hR : PurePacking (E \ used (Q \ A)) R) :
    R.card ≤ A.card := by
  classical
  have hold : Q \ A ⊆ Q := sdiff_subset
  have hsep (T : Finset (Sym2 V)) (hT : T ∈ R) (U : Finset (Sym2 V))
      (hU : U ∈ Q \ A) : Disjoint T U := by
    apply disjoint_left.mpr
    intro e he hu
    exact (mem_sdiff.mp ((hR.1 T hT).1 he)).2 (mem_biUnion.mpr ⟨U,hU,hu⟩)
  have hdr : Disjoint R (Q \ A) := by
    apply disjoint_left.mpr
    intro T hT hT'
    have h0 := disjoint_self.mp (hsep T hT T hT')
    have h3 := triangle_card (hR.1 T hT)
    simp [h0] at h3
  have hnew : PurePacking E (R ∪ (Q \ A)) := by
    refine ⟨?_, ?_⟩
    · intro T hT
      rcases mem_union.mp hT with hr | ho
      · exact ⟨(hR.1 _ hr).1.trans sdiff_subset,(hR.1 _ hr).2⟩
      · exact hQ.1 _ (hold ho)
    · intro T hT U hU hne
      change Disjoint T U
      rcases mem_union.mp hT with ht | ht <;> rcases mem_union.mp hU with hu | hu
      · exact hR.2 ht hu hne
      · exact hsep _ ht _ hu
      · exact (hsep _ hu _ ht).symm
      · exact hQ.2 (hold ht) (hold hu) hne
  have hnewSize := hm _ hnew
  rw [card_union_of_disjoint hdr] at hnewSize
  have hc := card_sdiff_add_card_eq_card hA
  omega

variable [Fintype V]

/-- A cut of the leave pays when each packed triangle contributes at most
one internal edge. -/
theorem cut_of_leave {E : Finset (Sym2 V)} {Q : Finset (Finset (Sym2 V))}
    (cut : V → Bool) (hfree : internal (leave E Q) cut = ∅)
    (hQ : ∀ T ∈ Q, (internal T cut).card ≤ 1) :
    (internal E cut).card ≤ Q.card := by
  classical
  have hsub : internal E cut ⊆ Q.biUnion (fun T => internal T cut) := by
    intro e he
    obtain ⟨hE,hside⟩ := mem_filter.mp he
    have h : e ∈ used Q := by
      by_contra hn
      have hw : e ∈ internal (leave E Q) cut := mem_filter.mpr
        ⟨mem_sdiff.mpr ⟨hE, hn⟩,hside⟩
      rw [hfree] at hw
      exact notMem_empty _ hw
    obtain ⟨T,hT,heT⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨T,hT,mem_filter.mpr ⟨heT,hside⟩⟩
  calc
    _ ≤ (Q.biUnion fun T => internal T cut).card := card_le_card hsub
    _ ≤ ∑ T ∈ Q, (internal T cut).card := card_biUnion_le
    _ ≤ ∑ _T ∈ Q, 1 := sum_le_sum hQ
    _ = _ := by simp

theorem mixed_triangle_charge (cut : V → Bool) (a b c : V)
    (mixed : ¬ (cut a = cut b ∧ cut a = cut c)) :
    (internal (pure a b c) cut).card ≤ 1 := by
  have h1 : ∀ e ∈ internal (pure a b c) cut,
      e = s(a,b) ∧ cut a = cut b ∨ e = s(a,c) ∧ cut a = cut c ∨
        e = s(b,c) ∧ cut b = cut c := by
    intro e he
    have h := (mem_filter.mp he).1
    simp only [SplitResidual.pure, mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | rfl
    · exact Or.inl ⟨rfl,(mem_internal_pair.mp he).2⟩
    · exact Or.inr (Or.inl ⟨rfl,(mem_internal_pair.mp he).2⟩)
    · exact Or.inr (Or.inr ⟨rfl,(mem_internal_pair.mp he).2⟩)
  apply card_le_one.mpr
  intro e he f hf
  rcases h1 e he with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
    rcases h1 f hf with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨rfl, h'⟩ <;>
    first
    | rfl
    | exact (mixed ⟨h,h'⟩).elim
    | exact (mixed ⟨h',h⟩).elim
    | exact (mixed ⟨h,h.trans h'⟩).elim
    | exact (mixed ⟨h',h'.trans h⟩).elim
    | exact (mixed ⟨h.trans h'.symm,h⟩).elim
    | exact (mixed ⟨h'.trans h.symm,h'⟩).elim

omit [Fintype V] in
theorem no_two_reclosures {E : Finset (Sym2 V)} {Q : Finset (Finset (Sym2 V))}
    (hQ : PurePacking E Q) (hm : ∀ Z, PurePacking E Z → Z.card ≤ Q.card)
    {a b c x y : V} (hT : pure a b c ∈ Q)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hax : a ≠ x) (hbx : b ≠ x) (hcx : c ≠ x)
    (hay : a ≠ y) (hby : b ≠ y) (hcy : c ≠ y) (hyx : y ≠ x)
    (hxa : s(a,x) ∈ leave E Q) (hxb : s(b,x) ∈ leave E Q)
    (hya : s(a,y) ∈ leave E Q) (hyc : s(c,y) ∈ leave E Q) :
    False := by
  classical
  let A : Finset (Finset (Sym2 V)) := {pure a b c}
  let U := pure a b x
  let W := pure a c y
  let R := ({U,W} : Finset (Finset (Sym2 V)))
  have hA : A ⊆ Q := singleton_subset_iff.mpr hT
  let E' := E \ used (Q \ A)
  have hrestore : pure a b c ⊆ E' := by
    intro e he
    refine mem_sdiff.mpr ⟨(hQ.1 _ hT).1 he,?_⟩
    intro hh
    obtain ⟨T,hTT,heT⟩ := mem_biUnion.mp hh
    obtain ⟨hTQ,hnT⟩ := mem_sdiff.mp hTT
    have hne : pure a b c ≠ T := fun h => hnT (h ▸ mem_singleton_self _)
    exact disjoint_left.mp (hQ.2 hT hTQ hne) he heT
  have hkeep : leave E Q ⊆ E' := by
    intro e he
    obtain ⟨heE,heQ⟩ := mem_sdiff.mp he
    apply mem_sdiff.mpr ⟨heE,?_⟩
    intro hh
    obtain ⟨T,hTT,heT⟩ := mem_biUnion.mp hh
    exact heQ (mem_biUnion.mpr ⟨T,sdiff_subset hTT,heT⟩)
  have hU : IsPureTriangle E' U := by
    refine ⟨?_,a,b,x,hab,hax,hbx,rfl⟩
    intro e he
    simp only [U,SplitResidual.pure,mem_insert,mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact hrestore (by simp [SplitResidual.pure])
    · exact hkeep hxa
    · exact hkeep hxb
  have hW : IsPureTriangle E' W := by
    refine ⟨?_,a,c,y,hac,hay,hcy,rfl⟩
    intro e he
    simp only [W,SplitResidual.pure,mem_insert,mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact hrestore (by simp [SplitResidual.pure])
    · exact hkeep hya
    · exact hkeep hyc
  have eqPair (p q r s' : V) (h : s(p,q) = s(r,s')) :
      (p = r ∧ q = s') ∨ (p = s' ∧ q = r) :=
    (Sym2.mk_eq_mk_iff (p := (p,q)) (q := (r,s'))).mp h |>.imp
      (fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩)
      (fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩)
  have hd : Disjoint U W := by
    apply disjoint_left.mpr
    intro e hu hw
    simp only [U,W,SplitResidual.pure,mem_insert,mem_singleton] at hu hw
    rcases hu with rfl | rfl | rfl <;> rcases hw with he | he | he <;>
      rcases eqPair _ _ _ _ he with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> aesop
  have hne : U ≠ W := by
    intro h
    have h0 := disjoint_self.mp (h ▸ hd : Disjoint W W)
    have h3 := triangle_card hW
    simp [h0] at h3
  have hp : PurePacking E' R := by
    refine ⟨?_, ?_⟩
    · intro B hB
      rcases mem_insert.mp hB with rfl | hB
      · exact hU
      · obtain rfl := mem_singleton.mp hB
        exact hW
    · intro B hB C hC hn
      have hB' : B = U ∨ B = W := by simpa [R] using hB
      have hC' : C = U ∨ C = W := by simpa [R] using hC
      rcases hB' with rfl | rfl <;> rcases hC' with rfl | rfl
      · exact (hn rfl).elim
      · exact hd
      · exact hd.symm
      · exact (hn rfl).elim
  have h := replacement_bound hQ hm hA hp
  simp [R,A,hne] at h

theorem cut_paid_by_common_centers {E : Finset (Sym2 V)} {Q : Finset (Finset (Sym2 V))}
    (hQ : PurePacking E Q) (hm : ∀ Z, PurePacking E Z → Z.card ≤ Q.card)
    (cut : V → Bool) (hfree : internal (leave E Q) cut = ∅)
    (centers : ∀ a b : V, a ≠ b → cut a = cut b → ∀ avoid : V,
      ∃ x : V, x ≠ avoid ∧ cut x ≠ cut a ∧ s(a,x) ∈ leave E Q ∧ s(b,x) ∈ leave E Q) :
    (internal E cut).card ≤ Q.card := by
  classical
  apply cut_of_leave cut hfree
  intro T hT
  obtain ⟨_,a,b,c,hab,hac,hbc,rfl⟩ := hQ.1 T hT
  apply mixed_triangle_charge
  rintro ⟨hsb,hsc⟩
  obtain ⟨x,_,hxs,hxa,hxb⟩ := centers a b hab hsb c
  obtain ⟨y,hyx,hys,hya,hyc⟩ := centers a c hac hsc x
  have hax : a ≠ x := fun h => hxs (congrArg cut h.symm)
  have hbx : b ≠ x := fun h => hxs ((congrArg cut h.symm).trans hsb.symm)
  have hcx : c ≠ x := fun h => hxs ((congrArg cut h.symm).trans hsc.symm)
  have hay : a ≠ y := fun h => hys (congrArg cut h.symm)
  have hby : b ≠ y := fun h => hys ((congrArg cut h.symm).trans hsb.symm)
  have hcy : c ≠ y := fun h => hys ((congrArg cut h.symm).trans hsc.symm)
  exact no_two_reclosures hQ hm hT hab hac hbc hax hbx hcx hay hby hcy hyx hxa hxb hya hyc

#print axioms card_leave
#print axioms no_triangle_in_leave
#print axioms replacement_bound
#print axioms cut_of_leave
#print axioms mixed_triangle_charge
#print axioms cut_paid_by_common_centers

end TuzaSplit.PackingLeave
