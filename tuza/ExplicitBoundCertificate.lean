module

public import Mathlib.Tactic

public section

open scoped BigOperators

namespace TuzaSplit.ExplicitBound

private theorem affine_average {V : Type*} [Fintype V]
    (a b c : ℝ) (w x y : V → ℝ) (hw : ∑ v, w v = 1) :
    (∑ v, w v * (a + b * x v + c * y v)) =
      a + b * (∑ v, w v * x v) + c * (∑ v, w v * y v) := by
  calc
    _ = (∑ v, (a * w v + b * (w v * x v) + c * (w v * y v))) := by
      apply Finset.sum_congr rfl
      intro v _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hw, mul_one]

/-- An affine certificate with a positive margin on all types and polygon vertices
contradicts a nonpositive expectation over the sampled types. -/
theorem affine_certificate_contradiction {H V : Type*} [Fintype H] [Fintype V]
    (a b c μ : H → ℝ) (w x y : V → ℝ) (ε : ℝ)
    (hε : 0 < ε) (hμ : ∀ h, 0 ≤ μ h) (hμsum : ∑ h, μ h = 1)
    (hw : ∀ v, 0 ≤ w v) (hwsum : ∑ v, w v = 1)
    (hvertices : ∀ h v, ε ≤ a h + b h * x v + c h * y v)
    (hexpectation : (∑ h, μ h *
      (a h + b h * (∑ v, w v * x v) + c h * (∑ v, w v * y v))) ≤ 0) :
    False := by
  have htype (h : H) : ε ≤ a h + b h * (∑ v, w v * x v) +
      c h * (∑ v, w v * y v) := by
    calc
      ε = ∑ v, w v * ε := by rw [← Finset.sum_mul, hwsum, one_mul]
      _ ≤ ∑ v, w v * (a h + b h * x v + c h * y v) :=
        Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hvertices h v) (hw v)
      _ = _ := affine_average (a h) (b h) (c h) w x y hwsum
  have hpositive : ε ≤ ∑ h, μ h *
      (a h + b h * (∑ v, w v * x v) + c h * (∑ v, w v * y v)) := by
    calc
      ε = ∑ h, μ h * ε := by rw [← Finset.sum_mul, hμsum, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (htype h) (hμ h)
  exact (not_le_of_gt hε) (hpositive.trans hexpectation)

/-- Two independent extensions of fixed roots give a nonpositive
expectation for the negative product of the corresponding flag values. -/
theorem negative_conditional_square {R X : Type*} [Fintype R] [Fintype X]
    (root : R → ℝ) (weight : X → ℝ) (flag : R → X → ℝ)
    (hroot : ∀ r, 0 ≤ root r) :
    (∑ r, root r * (∑ x, ∑ y,
      -(weight x * flag r x) * (weight y * flag r y))) ≤ 0 := by
  have hprod (r : R) : (∑ x, ∑ y,
      -(weight x * flag r x) * (weight y * flag r y)) =
      - (∑ x, weight x * flag r x) ^ 2 := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_neg_distrib]
    ring
  refine Finset.sum_nonpos fun r _ => ?_
  rw [hprod]
  exact mul_nonpos_of_nonneg_of_nonpos (hroot r) (neg_nonpos.mpr (sq_nonneg _))

/-- Nonnegative certificate multipliers preserve the sign of each row's
expectation. The normalization can be applied after this inequality. -/
theorem weighted_rows_nonpos {H J : Type*} [Fintype H] [Fintype J]
    (μ : H → ℝ) (weight : J → ℝ) (row : J → H → ℝ)
    (hw : ∀ j, 0 ≤ weight j) (hrows : ∀ j, (∑ h, μ h * row j h) ≤ 0) :
    (∑ h, μ h * (∑ j, weight j * row j h)) ≤ 0 := by
  calc
    _ = ∑ j, weight j * (∑ h, μ h * row j h) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro h _
      ring
    _ ≤ 0 := Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hw j) (hrows j)

end TuzaSplit.ExplicitBound

#print axioms TuzaSplit.ExplicitBound.affine_certificate_contradiction
#print axioms TuzaSplit.ExplicitBound.negative_conditional_square
#print axioms TuzaSplit.ExplicitBound.weighted_rows_nonpos

