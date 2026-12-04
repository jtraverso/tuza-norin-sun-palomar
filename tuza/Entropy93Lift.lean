module

public import CyclicPriceOrders

@[expose] public section


namespace TuzaSplit.Entropy93

open Finset
open scoped Sym2

noncomputable def liftLoad {A B I : Type*} [DecidableEq A] [Fintype I]
    (F : Finset (Finset B)) (w : Finset B → ℝ) (copy : Finset B → I → Finset A)
    (e : A) : ℝ :=
  ∑ T ∈ F, (univ.filter (fun i => e ∈ copy T i)).card * w T

/-- Several physical triangles may share an edge. The load bound uses
disjointness only among different translations and orders of one triangle. -/
theorem lift_load_unit {A B I : Type*} [DecidableEq A] [DecidableEq B] [Fintype I]
    (F : Finset (Finset B)) (w : Finset B → ℝ) (copy : Finset B → I → Finset A)
    (project : A → B) (hw : ∀ T ∈ F, 0 ≤ w T)
    (hload : ∀ e : B, (∑ T ∈ F with e ∈ T, w T) ≤ 1)
    (hd : ∀ T ∈ F, Pairwise fun i j => Disjoint (copy T i) (copy T j))
    (hp : ∀ T ∈ F, ∀ i e, e ∈ copy T i → project e ∈ T)
    (e : A) : 0 ≤ liftLoad F w copy e ∧ liftLoad F w copy e ≤ 1 := by
  classical
  constructor
  · exact sum_nonneg fun T hT => mul_nonneg (Nat.cast_nonneg _) (hw T hT)
  · unfold liftLoad
    refine (show _ ≤ ∑ T ∈ F, if project e ∈ T then w T else 0 from ?_).trans ?_
    · apply sum_le_sum
      intro T hT
      by_cases h : project e ∈ T
      · rw [ite_eq_left h]
        have hcard : (univ.filter (fun i => e ∈ copy T i)).card ≤ 1 := by
          apply card_le_one.mpr
          intro i hi j hj
          by_contra hh
          exact disjoint_left.mp (hd T hT hh) (mem_filter.mp hi).2 (mem_filter.mp hj).2
        have hr : ((univ.filter (fun i => e ∈ copy T i)).card : ℝ) ≤ 1 := by
          exact_mod_cast hcard
        calc
          _ ≤ 1 * w T := mul_le_mul_of_nonneg_right hr (hw T hT)
          _ = _ := one_mul _
      · rw [ite_eq_right h]
        have he : (univ.filter (fun i => e ∈ copy T i) : Finset I) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro i hi
          exact h (hp T hT i e (mem_filter.mp hi).2)
        simp [he]
    · rw [← sum_filter]
      exact hload (project e)

open TuzaSplit.CyclicPriceProjection

/-- Physical compatibility of fractional loads in the cyclic price lift. -/
theorem ordered_lift_load_unit {V : Type*} [DecidableEq V] {L : ℕ} [NeZero L]
    (F : Finset (Finset (Sym2 V))) (w : Finset (Sym2 V) → ℝ)
    (points : Finset (Sym2 V) → (Fin 3 ↪ V)) (price : Finset (Sym2 V) → Sym2 V → ℕ)
    (hw : ∀ T ∈ F, 0 ≤ w T)
    (hload : ∀ e : Sym2 V, (∑ T ∈ F with e ∈ T, w T) ≤ 1)
    (hp : ∀ T ∈ F, ∀ i j : Fin 3, i ≠ j → s(points T i,points T j) ∈ T)
    (e : Sym2 (Fin 3 × V × ZMod L)) :
    let copy := fun T => orderedShift (points T) (price T)
    0 ≤ liftLoad F w copy e ∧ liftLoad F w copy e ≤ 1 := by
  refine lift_load_unit F w (fun T => orderedShift (points T) (price T))
    forgetPart hw hload (fun T _ => orderedShift_disjoint (points T) (price T)) ?_ e
  intro T hT u e' he
  simp only [orderedShift,shifted,SplitResidual.pure,mem_insert,mem_singleton] at he
  rcases he with rfl | rfl | rfl <;>
    exact hp T hT _ _ (fun h => (by decide : _ ≠ _) (u.1.injective h))

#print axioms ordered_lift_load_unit

end TuzaSplit.Entropy93
