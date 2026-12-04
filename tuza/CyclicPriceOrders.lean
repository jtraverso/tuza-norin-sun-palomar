module

public import CyclicPriceProjection
public import Mathlib.Data.Fintype.Perm

@[expose] public section


namespace TuzaSplit.CyclicPriceProjection

open Finset
open scoped Sym2

private theorem perm_eq_of_two (p r : Equiv.Perm (Fin 3)) {i j : Fin 3}
    (hij : i ≠ j) (hi : p i = r i) (hj : p j = r j) : p = r := by
  apply Equiv.ext
  intro k
  by_cases hki : k = i
  · simpa [hki] using hi
  by_cases hkj : k = j
  · simpa [hkj] using hj
  have hthree : ∀ x y a b : Fin 3,
      a ≠ b → x ≠ a → x ≠ b → y ≠ a → y ≠ b → x = y := by decide
  exact hthree (p k) (r k) (p i) (p j) (fun h => hij (p.injective h))
    (fun h => hki (p.injective h)) (fun h => hkj (p.injective h))
    (fun h => hki (r.injective (h.trans hi))) (fun h => hkj (r.injective (h.trans hj)))

variable {L : ℕ} {V : Type*} [DecidableEq V]

def orderedShift (a : Fin 3 ↪ V) (price : Sym2 V → ℕ)
    (u : Equiv.Perm (Fin 3) × ZMod L) : Finset (Sym2 (Fin 3 × V × ZMod L)) :=
  let x := a (u.1 0)
  let y := a (u.1 1)
  let z := a (u.1 2)
  shifted x y z (price s(x,y)) (price s(y,z)) u.2

/-- An auxiliary edge fixes two placements and one translate, hence all of both. -/
theorem orderedShift_disjoint (a : Fin 3 ↪ V) (price : Sym2 V → ℕ) :
    Pairwise (fun u v : Equiv.Perm (Fin 3) × ZMod L =>
      Disjoint (orderedShift a price u) (orderedShift a price v)) := by
  rintro ⟨p,t⟩ ⟨r,u⟩ hne
  refine disjoint_left.mpr ?_
  intro e he hf
  simp only [orderedShift,shifted,SplitResidual.pure,mem_insert,mem_singleton] at he hf
  rcases he with rfl | rfl | rfl <;> rcases hf with h | h | h
  all_goals
    rw [Sym2.eq_iff] at h
    simp only [Prod.mk.injEq, eq_self, true_and, false_and, false_or, or_false,
      show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide] at h
  all_goals
    obtain ⟨⟨hy,ht⟩,⟨hz,_⟩⟩ := h
  all_goals
    have hp := perm_eq_of_two p r (by decide) (a.injective hy) (a.injective hz)
    subst r
    have ht' : t = u := by simpa using ht
    exact hne (by rw [ht'])

theorem ordered_deletions_pay [NeZero L] (a : Fin 3 ↪ V) (price : Sym2 V → ℕ)
    (T : Finset (Sym2 V)) (hT : ∀ i j : Fin 3, i ≠ j → s(a i,a j) ∈ T)
    (D : Finset (Sym2 (Fin 3 × V × ZMod L)))
    (hhit : ∀ u : Equiv.Perm (Fin 3) × ZMod L, ∃ e ∈ orderedShift a price u, e ∈ D) :
    6*L ≤ ∑ e ∈ T, multiplicity D forgetPart e := by
  have hp (u : Equiv.Perm (Fin 3) × ZMod L) (e) (he : e ∈ orderedShift a price u) :
      forgetPart e ∈ T := by
    simp only [orderedShift,shifted,SplitResidual.pure,mem_insert,mem_singleton] at he
    rcases he with rfl | rfl | rfl <;>
      exact hT _ _ (fun h => (by decide : _ ≠ _) (u.1.injective h))
  have h := hits_multiplicity D forgetPart T (orderedShift a price)
    (orderedShift_disjoint a price) hp hhit
  simpa only [Fintype.card_prod,Fintype.card_perm,Fintype.card_fin,ZMod.card,
    show Nat.factorial 3 = 6 by decide] using h

#print axioms orderedShift_disjoint
#print axioms ordered_deletions_pay

end TuzaSplit.CyclicPriceProjection
