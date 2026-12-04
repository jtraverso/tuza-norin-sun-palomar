module

public import SplitResidual

@[expose] public section


namespace TuzaSplit.HalfCut

open Finset TuzaSplit.SplitResidual
open scoped Sym2

variable {V : Type*} [DecidableEq V] [Fintype V]

private def toggle (a : V) : (V → Bool) ≃ (V → Bool) := by
  let f (c : V → Bool) := Function.update c a (!c a)
  have h : Function.Involutive f := by
    intro c
    funext x
    by_cases h : x = a
    · subst x
      simp [f]
    · simp [f,Function.update_of_ne h]
  exact ⟨f,f,h,h⟩

private theorem equal_colours (a b : V) (hne : a ≠ b) :
    2*((univ : Finset (V → Bool)).filter (fun c => c a = c b)).card =
      Fintype.card (V → Bool) := by
  classical
  let C := (univ : Finset (V → Bool))
  let A := C.filter (fun c => c a = c b)
  let B := C.filter (fun c => ¬c a = c b)
  let f := toggle a
  have hf (c : V → Bool) : f c a = f c b ↔ ¬c a = c b := by
    change Function.update c a (!c a) a = Function.update c a (!c a) b ↔ ¬c a = c b
    rw [Function.update_self,Function.update_of_ne hne.symm]
    cases c a <;> cases c b <;> decide
  have hmap : A.map f.toEmbedding = B := by
    ext c
    constructor
    · intro hc
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hc
      have h := (mem_filter.mp hx).2
      exact mem_filter.mpr ⟨mem_univ _,fun he => (hf x).mp he h⟩
    · intro hc
      have hh := (mem_filter.mp hc).2
      have hff : f (f c) = c := f.left_inv c
      exact mem_map.mpr ⟨f c,mem_filter.mpr ⟨mem_univ _,(hf c).mpr hh⟩,hff⟩
  have he := congrArg Finset.card hmap
  rw [card_map] at he
  have h : A.card+B.card = Fintype.card (V → Bool) := by
    change A.card+B.card = C.card
    exact card_filter_add_card_filter_not (s := C) (fun c : V → Bool => c a = c b)
  change 2*A.card = _
  omega

/-- Averaging all bipartitions pays at most half the edge set. -/
theorem half_cut (E : Finset (Sym2 V)) (hE : E ⊆ cliqueEdges) :
    ∃ c : V → Bool, 2*(internal E c).card ≤ E.card := by
  classical
  let C := (univ : Finset (V → Bool))
  let mono (e : Sym2 V) (c : V → Bool) := ∀ v ∈ e.toFinset, ∀ w ∈ e.toFinset, c v = c w
  have he (e : Sym2 V) (he : e ∈ E) :
      2*(C.filter (mono e)).card = C.card := by
    induction e using Sym2.inductionOn with
    | _ a b =>
      have hne := Sym2.mk_isDiag_iff.not.mp (mem_filter.mp (hE he)).2
      have hfilter : C.filter (mono s(a,b)) = C.filter (fun c => c a = c b) := by
        ext c
        simp only [mem_filter,mono,Sym2.toFinset_mk_eq,mem_insert,mem_singleton]
        refine and_congr_right fun _ => ⟨fun h => h a (Or.inl rfl) b (Or.inr rfl),?_⟩
        rintro h v (rfl | rfl) w (rfl | rfl)
        all_goals first | rfl | exact h | exact h.symm
      rw [hfilter]
      exact equal_colours a b hne
  have hsum : 2*(∑ c ∈ C, (internal E c).card) = C.card*E.card := by
    calc
      _ = 2*(∑ c ∈ C, ∑ e ∈ E, if mono e c then (1 : ℕ) else 0) := by
        simp [internal,mono,sum_boole]
      _ = 2*(∑ e ∈ E, ∑ c ∈ C, if mono e c then (1 : ℕ) else 0) := by rw [sum_comm]
      _ = 2*(∑ e ∈ E, (C.filter (mono e)).card) := by
        apply congrArg (2*·)
        exact sum_congr rfl (fun e _ => sum_boole (R := ℕ) (mono e) C)
      _ = ∑ e ∈ E, 2*(C.filter (mono e)).card := mul_sum _ _ _
      _ = _ := by rw [sum_congr rfl he]; simp [Nat.mul_comm]
  obtain ⟨c,_,hc⟩ := exists_min_image C (fun c => (internal E c).card)
    ⟨fun _ => false,mem_univ _⟩
  have h := sum_le_sum (fun c' h => hc c' h)
  simp only [sum_const,nsmul_eq_mul] at h
  change C.card*(internal E c).card ≤ _ at h
  have h' := Nat.mul_le_mul_left 2 h
  rw [hsum] at h'
  have hm : C.card*(2*(internal E c).card) ≤ C.card*E.card := by
    simpa only [Nat.mul_left_comm] using h'
  exact ⟨c,Nat.le_of_mul_le_mul_left hm (card_pos.mpr ⟨fun _ => false,mem_univ _⟩)⟩

#print axioms half_cut

end TuzaSplit.HalfCut
