module

public import PackingLeave

@[expose] public section


namespace TuzaSplit.DenseBipartiteLeave

open Finset TuzaSplit.SplitResidual TuzaSplit.PackingLeave
open scoped Sym2

variable {V : Type*} [DecidableEq V] [Fintype V]

def side (cut : V → Bool) (b : Bool) : Finset V :=
  univ.filter fun v => cut v = b

def rectangle (cut : V → Bool) (b : Bool) : Finset (V × V) :=
  side cut b ×ˢ side cut (!b)

def pairEdge (p : V × V) : Sym2 V := s(p.1,p.2)

omit [DecidableEq V] in
theorem mem_rectangle {cut : V → Bool} {b : Bool} {p : V × V} :
    p ∈ rectangle cut b ↔ cut p.1 = b ∧ cut p.2 = !b := by
  simp [rectangle,side]

omit [DecidableEq V] in
private theorem pairEdge_injective (cut : V → Bool) (b : Bool) :
    Set.InjOn pairEdge (↑(rectangle cut b) : Set (V × V)) := by
  intro p hp q hq he
  have hp' := mem_rectangle.mp hp
  have hq' := mem_rectangle.mp hq
  rcases (Sym2.mk_eq_mk_iff (p := p) (q := q)).mp he with he' | he'
  · exact he'
  · have H : cut p.1 = cut q.2 := congrArg (cut ∘ Prod.fst) he'
    rw [hp'.1,hq'.2] at H
    cases b <;> cases H

def holes (H : Finset (Sym2 V)) (cut : V → Bool) (b : Bool) : Finset (V × V) :=
  (rectangle cut b).filter fun p => pairEdge p ∉ H

theorem card_side_sum (cut : V → Bool) (b : Bool) :
    (side cut b).card + (side cut (!b)).card = Fintype.card V := by
  classical
  have hd : Disjoint (side cut b) (side cut (!b)) := by
    apply disjoint_left.mpr
    intro v h1 h2
    have e1 := (mem_filter.mp h1).2
    have e2 := (mem_filter.mp h2).2
    have h := e1.symm.trans e2
    cases b <;> cases h
  have hu : side cut b ∪ side cut (!b) = univ := by
    ext v
    cases b <;> cases e : cut v <;> simp [side,e]
  rw [←card_union_of_disjoint hd,hu,card_univ]

theorem card_holes (H : Finset (Sym2 V)) (cut : V → Bool) (b : Bool)
    (hfree : internal H cut = ∅) :
    (holes H cut b).card + H.card = (side cut b).card * (side cut (!b)).card := by
  classical
  let present := (rectangle cut b).filter (fun p => pairEdge p ∈ H)
  have hh : present.image pairEdge = H := by
    ext e
    constructor
    · intro he
      obtain ⟨p,hp,rfl⟩ := mem_image.mp he
      exact (mem_filter.mp hp).2
    · intro he
      induction e using Sym2.inductionOn with
      | _ x y =>
        have hsep : cut x ≠ cut y := by
          intro hs
          have h := mem_internal_pair.mpr ⟨he,hs⟩
          rw [hfree] at h
          exact notMem_empty _ h
        have direct (hx : cut x = b) (hy : cut y = !b) : s(x,y) ∈ present.image pairEdge :=
          mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_rectangle.mpr ⟨hx,hy⟩,he⟩,rfl⟩
        have reverse (hx : cut x = !b) (hy : cut y = b) : s(x,y) ∈ present.image pairEdge := by
          rw [Sym2.eq_swap]
          exact mem_image.mpr ⟨(y,x),mem_filter.mpr ⟨mem_rectangle.mpr ⟨hy,hx⟩,
            by change s(y,x) ∈ H; rwa [Sym2.eq_swap]⟩,rfl⟩
        cases hb : b <;> cases hx : cut x <;> cases hy : cut y
        all_goals first
          | exact (hsep (hx.trans hy.symm)).elim
          | exact direct (by simpa [hb] using hx) (by simpa [hb] using hy)
          | exact reverse (by simpa [hb] using hx) (by simpa [hb] using hy)
  have hcard : present.card = H.card := by
    rw [← hh,card_image_of_injOn]
    exact (pairEdge_injective cut b).mono (fun _ he => (mem_filter.mp he).1)
  have hpart : (holes H cut b).card + present.card = (rectangle cut b).card := by
    simpa only [holes,present,add_comm] using
      (card_filter_add_card_filter_not (s := rectangle cut b)
        (p := fun p => pairEdge p ∈ H))
  rw [← hcard]
  exact hpart.trans (card_product _ _)

/-- An empty rectangle may be paid from its smaller side. Its full
product counts distinct holes of the same cut. -/
theorem empty_rectangle_charge (H : Finset (Sym2 V)) (cut : V → Bool) (b : Bool)
    (A B : Finset V) (hA : A ⊆ side cut b) (hB : B ⊆ side cut (!b))
    (hEmpty : ∀ x ∈ A, ∀ y ∈ B, s(x,y) ∉ H) :
    A.card*B.card ≤ (holes H cut b).card ∧
      (min A.card B.card)^2 ≤ (holes H cut b).card := by
  have hsub : A ×ˢ B ⊆ holes H cut b := by
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := mem_product.mp h
    exact mem_filter.mpr ⟨mem_rectangle.mpr
      ⟨(mem_filter.mp (hA hx)).2,(mem_filter.mp (hB hy)).2⟩,hEmpty x hx y hy⟩
  have h := card_le_card hsub
  rw [card_product] at h
  refine ⟨h,?_⟩
  rw [pow_two]
  exact (Nat.mul_le_mul (min_le_left _ _) (min_le_right _ _)).trans h

private theorem deficit_room (x y h d n : ℝ)
    (hn : 96 ≤ n) (hxy : x+y=n) (hhd : h+d=x*y)
    (hd : 0 ≤ d) (hdense : 8*h+3*n ≥ 2*n^2) :
    d+2 ≤ y := by
  have hp : n^2/4-x*y = (n/2-y)^2 := by linarith [congrArg (fun t => t*y) hxy]
  have hD : d+(n/2-y)^2 ≤ 3*n/8 := by linarith
  have hn2 : 3*n/8 ≤ (n/16)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ n by linarith) (sub_nonneg.mpr hn)]
  have hy : 7*n/16 ≤ y := by
    by_contra h
    have h1 : 0 < (n/2-y-n/16)*(n/2-y+n/16) :=
      mul_pos (by linarith) (by linarith)
    nlinarith
  nlinarith [sq_nonneg (n/2-y)]

/-- A bipartite leave of deficit at most (3n/8) has two distinct
common centres for every same-side pair. A missing centre charges one
missing cross edge, with different centres charging different edges. -/
theorem centers_of_dense (H : Finset (Sym2 V)) (cut : V → Bool)
    (hfree : internal H cut = ∅) (hn : 96 ≤ Fintype.card V)
    (hdense : 2*(Fintype.card V)^2 ≤ 8*H.card + 3*Fintype.card V)
    (a b : V) (hsame : cut a = cut b) (avoid : V) :
    ∃ v : V, v ≠ avoid ∧ cut v ≠ cut a ∧ s(a,v) ∈ H ∧ s(b,v) ∈ H := by
  classical
  let c := cut a
  let R := side cut (!c)
  let bad := R.filter fun v => ¬ (s(a,v) ∈ H ∧ s(b,v) ∈ H)
  let good := R.filter fun v => s(a,v) ∈ H ∧ s(b,v) ∈ H
  let charge (v : V) : V × V := (if s(a,v) ∉ H then a else b,v)
  have hc : bad.image charge ⊆ holes H cut c := by
    intro p hp
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
    obtain ⟨hr,hbad⟩ := mem_filter.mp hv
    have hvr : cut v = !c := (mem_filter.mp hr).2
    change (if s(a,v) ∉ H then a else b,v) ∈ holes H cut c
    by_cases ha : s(a,v) ∉ H
    · rw [ite_eq_left ha]
      exact mem_filter.mpr ⟨mem_rectangle.mpr ⟨rfl,hvr⟩,ha⟩
    · rw [ite_eq_right ha]
      exact mem_filter.mpr ⟨mem_rectangle.mpr ⟨hsame.symm,hvr⟩,
        fun hb => hbad ⟨not_not.mp ha,hb⟩⟩
  have hb : bad.card ≤ (holes H cut c).card := by
    rw [←card_image_of_injective bad (fun _ _ h => congrArg Prod.snd h : Function.Injective charge)]
    exact card_le_card hc
  have hpart : good.card + bad.card = R.card :=
    card_filter_add_card_filter_not (s := R) _
  have hs := card_side_sum cut c
  have hh := card_holes H cut c hfree
  have hroom : (holes H cut c).card + 2 ≤ R.card := by
    have hr := deficit_room ((side cut c).card : ℝ) (R.card : ℝ)
      (H.card : ℝ) ((holes H cut c).card : ℝ) (Fintype.card V : ℝ)
      (by exact_mod_cast hn) (by exact_mod_cast hs) (by exact_mod_cast (add_comm _ _).trans hh)
      (Nat.cast_nonneg _) (by exact_mod_cast hdense)
    exact_mod_cast hr
  have hgood : 2 ≤ good.card := by omega
  have hne : (good.erase avoid).Nonempty := by
    apply card_pos.mp
    by_cases ha : avoid ∈ good
    · rw [card_erase_of_mem ha]
      omega
    · rw [erase_eq_of_notMem ha]
      omega
  obtain ⟨v,hv⟩ := hne
  obtain ⟨hne,hg⟩ := mem_erase.mp hv
  obtain ⟨hs',ha,hb'⟩ := mem_filter.mp hg
  have hv' : cut v = !c := (mem_filter.mp hs').2
  refine ⟨v,hne,?_,ha,hb'⟩
  change cut v ≠ c
  rw [hv']
  cases c <;> decide

theorem bipartite_leave_paid {E : Finset (Sym2 V)} {Q : Finset (Finset (Sym2 V))}
    (hQ : PurePacking E Q) (hm : ∀ Z, PurePacking E Z → Z.card ≤ Q.card)
    (hn : 96 ≤ Fintype.card V)
    (hdense : 2*(Fintype.card V)^2 ≤ 8*(leave E Q).card + 3*Fintype.card V)
    (cut : V → Bool) (hfree : internal (leave E Q) cut = ∅) :
    (internal E cut).card ≤ Q.card :=
  cut_paid_by_common_centers hQ hm cut hfree fun a b _ hs avoid =>
    centers_of_dense (leave E Q) cut hfree hn hdense a b hs avoid

#print axioms bipartite_leave_paid

end TuzaSplit.DenseBipartiteLeave
