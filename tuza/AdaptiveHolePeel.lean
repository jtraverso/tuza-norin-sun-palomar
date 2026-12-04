module

public import CoreCutBudget

@[expose] public section


namespace TuzaSplit.AdaptiveHolePeel

open Finset CoreCutBudget CoreExchange DenseBipartiteLeave
open scoped Sym2

variable {V : Type*} [DecidableEq V]

def missing (H : Finset (Sym2 V)) (R : Finset V) (x : V) :=
  R.filter (fun y => s(x,y) ∉ H)

theorem mem_hole (H : Finset (Sym2 V)) (L R : Finset V) (x y : V) :
    (x,y) ∈ crossHoles H L R ↔ (x ∈ L ∧ y ∈ R) ∧ s(x,y) ∉ H := by
  exact mem_filter.trans (and_congr_left fun _ => mem_product)

def potential (H : Finset (Sym2 V)) (L R : Finset V) : ℤ :=
  2*((crossHoles H L R).card : ℤ) - (L.card : ℤ)*R.card + 2*((L.card : ℤ)+R.card)

private theorem pot_swap (H : Finset (Sym2 V)) (L R : Finset V) :
    potential H L R = potential H R L := by
  have eqs : (crossHoles H L R).card = (crossHoles H R L).card := by
    apply Finset.card_equiv (Equiv.prodComm V V)
    rintro ⟨x,y⟩
    change (x,y) ∈ crossHoles H L R ↔ (y,x) ∈ crossHoles H R L
    rw [mem_hole,mem_hole]
    rw [Sym2.eq_swap (a:=y) (b:=x)]
    tauto
  unfold potential
  rw [eqs]
  ring

private theorem pot_erase {H : Finset (Sym2 V)} {L R : Finset V} {x : V}
    (hx : x ∈ L) (low : R.card ≤ 2*(missing H R x).card+2) :
    potential H (L.erase x) R ≤ potential H L R := by
  let m : V ↪ V × V := ⟨fun y => (x,y),fun _ _ h => congrArg Prod.snd h⟩
  have part : crossHoles H L R = (missing H R x).map m ∪ crossHoles H (L.erase x) R := by
    ext ⟨a,b⟩
    rw [mem_hole,mem_union,mem_hole]
    constructor
    · rintro ⟨⟨ha,hb⟩,hh⟩
      by_cases h : a=x
      · subst a
        exact Or.inl (mem_map.mpr ⟨b,mem_filter.mpr ⟨hb,hh⟩,rfl⟩)
      · exact Or.inr ⟨⟨mem_erase.mpr ⟨h,ha⟩,hb⟩,hh⟩
    · rintro (hm | ⟨⟨ha,hb⟩,hh⟩)
      · obtain ⟨v,hv,ev⟩ := mem_map.mp hm
        have ea : x=a := congrArg Prod.fst ev
        have eb : v=b := congrArg Prod.snd ev
        subst a b
        exact ⟨⟨hx,(mem_filter.mp hv).1⟩,(mem_filter.mp hv).2⟩
      · exact ⟨⟨(mem_erase.mp ha).2,hb⟩,hh⟩
  have dis : Disjoint ((missing H R x).map m) (crossHoles H (L.erase x) R) := by
    apply disjoint_left.mpr
    intro w h1 h2
    obtain ⟨a,_,rfl⟩ := mem_map.mp h1
    exact (mem_erase.mp (mem_product.mp (mem_filter.mp h2).1).1).1 rfl
  have ct := congrArg Finset.card part
  rw [card_union_of_disjoint dis,card_map] at ct
  have le : (R.card : ℤ) ≤ 2*(missing H R x).card+2 := by exact_mod_cast low
  have c : ((crossHoles H L R).card : ℤ) = (missing H R x).card +
      (crossHoles H (L.erase x) R).card := by exact_mod_cast ct
  have a : ((L.erase x).card : ℤ)+1=L.card := by exact_mod_cast card_erase_add_one hx
  unfold potential
  rw [show ((L.erase x).card : ℤ)=(L.card : ℤ)-1 by omega]
  linarith only [le,c]

private theorem good_centres {H : Finset (Sym2 V)} {L R : Finset V}
    (hd : ∀ x ∈ L, 2*(missing H R x).card+2 < R.card) : CommonCentres H L R := by
  intro x hx y hy _ S hS
  by_contra! h
  have sub : R ⊆ (missing H R x ∪ missing H R y) ∪ S := by
    intro z hz
    by_cases hzS : z ∈ S
    · exact mem_union_right _ hzS
    by_cases hx' : s(x,z) ∈ H
    · have hzy : s(y,z) ∉ H := h z hz hzS hx'
      exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hz,hzy⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hz,hx'⟩))
  have hbound := (card_le_card sub).trans (card_union_le _ _)
  have hb := card_union_le (missing H R x) (missing H R y)
  have h1 := hd x hx
  have h2 := hd y hy
  omega

/-- Delete low cross-degree vertices. Every deletion charges distinct holes.
The same potential works for deletions on either side. -/
theorem peel (H : Finset (Sym2 V)) (L R : Finset V) :
    ∃ B ⊆ L, ∃ C ⊆ R, CommonCentres H B C ∧ CommonCentres H C B ∧
      potential H B C ≤ potential H L R := by
  classical
  suffices go : ∀ m : ℕ, ∀ L R : Finset V, L.card+R.card=m →
      ∃ B ⊆ L, ∃ C ⊆ R, CommonCentres H B C ∧ CommonCentres H C B ∧
        potential H B C ≤ potential H L R from go _ L R rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro L R hm
    by_cases left : ∀ x ∈ L, 2*(missing H R x).card+2 < R.card
    · by_cases right : ∀ x ∈ R, 2*(missing H L x).card+2 < L.card
      · exact ⟨L,Subset.rfl,R,Subset.rfl,good_centres left,good_centres right,le_rfl⟩
      · push Not at right
        obtain ⟨x,hx,low⟩ := right
        have c := card_erase_add_one hx
        obtain ⟨B,hB,C,hC,lc,rc,bd⟩ := ih _ (by omega : L.card+(R.erase x).card<m) L (R.erase x) rfl
        exact ⟨B,hB,C,hC.trans (erase_subset _ _),lc,rc,bd.trans
          (by rw [pot_swap H L (R.erase x),pot_swap H L R]; exact pot_erase hx low)⟩
    · push Not at left
      obtain ⟨x,hx,low⟩ := left
      have c := card_erase_add_one hx
      obtain ⟨B,hB,C,hC,lc,rc,bd⟩ := ih _ (by omega : (L.erase x).card+R.card<m) (L.erase x) R rfl
      exact ⟨B,hB.trans (erase_subset _ _),C,hC,lc,rc,bd.trans (pot_erase hx low)⟩

#print axioms peel

end TuzaSplit.AdaptiveHolePeel
