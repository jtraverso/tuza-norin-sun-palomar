module

public import Entropy59GlobalPotential

@[expose] public section


namespace TuzaSplit.WeakCutPartition

open Finset

variable {T Ω I J : Type*} [Fintype T] [Fintype Ω] [Fintype I] [Fintype J]
  [DecidableEq Ω] [DecidableEq I]

/-- A reference triangle contributes its weight on its three physical edges. -/
noncomputable def referenceLoad (edges : T → Fin 3 → Ω) (w : T → ℝ) (e : Ω) : ℝ :=
  ∑ t, ∑ i, if edges t i = e then w t else 0

omit [Fintype I] in
theorem class_receipts (edges : T → Fin 3 → Ω) (w : T → ℝ) (c : Ω → I) (i : I) :
    cellMass (referenceLoad edges w) c i =
      ∑ t, ∑ j, if c (edges t j) = i then w t else 0 := by
  classical
  unfold cellMass referenceLoad
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp [fiber]

/-- All local triangle gains are charged once to a single pair-weighted
partition. The theorem derives the capacity of each cell from its actual
triangle incidences and the change in one global potential. -/
theorem gain_on_survivors (edges : T → Fin 3 → Ω) (w : T → ℝ) (hw : ∀ t, 0 ≤ w t)
    (tag : Ω → J) (f : J → I) (S : Finset T) (g : ℝ)
    (localGain : ∀ t ∈ S, let W := referenceLoad edges w
      g ≤ ∑ j, increment W tag f (f (tag (edges t j))) /
        cellMass W (f ∘ tag) (f (tag (edges t j)))) :
    g*(∑ t ∈ S, w t) ≤
      potential (referenceLoad edges w) tag - potential (referenceLoad edges w) (f ∘ tag) := by
  classical
  let W := referenceLoad edges w
  let c := f ∘ tag
  let h (i : I) := increment W tag f i / cellMass W c i
  have w0 (e : Ω) : 0 ≤ W e := sum_nonneg fun t _ =>
    sum_nonneg fun _ _ => ite_nonneg (hw t) le_rfl
  have h0 (i : I) : 0 ≤ h i := div_nonneg (increment_nonneg W w0 tag f i)
    (sum_nonneg fun e _ => w0 e)
  have receipts : (∑ i, cellMass W c i * h i) =
      ∑ t : T, w t * ∑ j, h (c (edges t j)) := by
    simp_rw [show ∀ i, cellMass W c i = ∑ t, ∑ j, if c (edges t j) = i then w t else 0
      from fun i => class_receipts edges w c i]
    simp only [sum_mul,ite_mul,zero_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro t _
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    simp
  calc
    _ = ∑ t ∈ S, w t*g := by rw [←sum_mul,mul_comm]
    _ ≤ ∑ t ∈ S, w t * ∑ j, h (c (edges t j)) := sum_le_sum fun t ht =>
      mul_le_mul_of_nonneg_left (localGain t ht) (hw t)
    _ ≤ ∑ t : T, w t * ∑ j, h (c (edges t j)) := sum_le_sum_of_subset_of_nonneg
      (subset_univ S) (fun t _ _ => mul_nonneg (hw t) (sum_nonneg fun j _ => h0 _))
    _ ≤ _ := by rw [←receipts]; exact potential_budget W tag f w0

#print axioms gain_on_survivors

end TuzaSplit.WeakCutPartition
