module

public import Mathlib.Tactic
public import ExplicitBoundIntegerTable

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

theorem affine_table_margin {d : ℕ} {rows : List (ℤ × ℤ × ℤ)}
    {corners : List (ℤ × ℤ)} (checked : affineTableCheck d rows corners = true)
    {a b c x y : ℤ} (hr : (a,b,c) ∈ rows) (hv : (x,y) ∈ corners) :
    (0 : ℝ) < d ∧ 1/(d : ℝ) ≤ (a : ℝ) + b*(x/(d : ℝ)) + c*(y/(d : ℝ)) := by
  simp only [affineTableCheck, Bool.and_eq_true, decide_eq_true_eq] at checked
  have hd : (0 : ℝ) < d := by exact_mod_cast checked.1
  have h : 1 ≤ a * (d : ℤ) + b*x + c*y :=
    of_decide_eq_true ((List.all_eq_true.mp ((List.all_eq_true.mp checked.2) _ hr)) _ hv)
  have hn : (1 : ℝ) ≤ (a : ℝ)*d + (b : ℝ)*x + (c : ℝ)*y := by exact_mod_cast h
  refine ⟨hd, ?_⟩
  have heq : (a : ℝ) + b*(x/(d : ℝ)) + c*(y/(d : ℝ)) =
      ((a : ℝ)*d + (b : ℝ)*x + (c : ℝ)*y) / (d : ℝ) := by
    field_simp
  rw [heq]
  exact div_le_div_of_nonneg_right hn hd.le

/-- Downward rounding of all three coefficients gives a lower bound on the
affine row on nonnegative coordinates. -/
theorem scaled_affine_lower (s a b c a₀ b₀ c₀ x y : ℝ)
    (hs : 0 < s) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : a₀ ≤ s*a) (hb : b₀ ≤ s*b) (hc : c₀ ≤ s*c) :
    (a₀+b₀*x+c₀*y)/s ≤ a+b*x+c*y := by
  apply (div_le_iff₀ hs).2
  calc
    _ ≤ s*a+(s*b)*x+(s*c)*y :=
      add_le_add (add_le_add ha (mul_le_mul_of_nonneg_right hb hx))
        (mul_le_mul_of_nonneg_right hc hy)
    _ = _ := by ring

/-- Connect a checked integer table to the finite expectation argument. -/
theorem integer_table_contradiction {H V : Type*} [Fintype H] [Fintype V]
    (d : ℕ) (a b c : H → ℤ) (x y : V → ℤ) (μ : H → ℝ) (w : V → ℝ)
    (rows : List (ℤ × ℤ × ℤ)) (corners : List (ℤ × ℤ))
    (checked : affineTableCheck d rows corners = true)
    (hr : ∀ h, (a h,b h,c h) ∈ rows) (hv : ∀ v, (x v,y v) ∈ corners)
    (hμ : ∀ h, 0 ≤ μ h) (hμsum : ∑ h, μ h = 1)
    (hw : ∀ v, 0 ≤ w v) (hwsum : ∑ v, w v = 1)
    (hexpectation : (∑ h, μ h * ((a h : ℝ) +
      (b h : ℝ) * (∑ v, w v * ((x v : ℝ)/(d : ℝ))) +
      (c h : ℝ) * (∑ v, w v * ((y v : ℝ)/(d : ℝ))))) ≤ 0) : False := by
  have hd : 0 < d := by
    have h := checked
    simp only [affineTableCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1
  apply affine_certificate_contradiction (fun h => (a h : ℝ)) (fun h => (b h : ℝ))
    (fun h => (c h : ℝ)) μ w (fun v => (x v : ℝ)/d) (fun v => (y v : ℝ)/d)
    (1/(d : ℝ)) (by positivity) hμ hμsum hw hwsum ?_ hexpectation
  intro h v
  exact (affine_table_margin checked (hr h) (hv v)).2

end TuzaSplit.ExplicitBound

#print axioms TuzaSplit.ExplicitBound.affine_certificate_contradiction
#print axioms TuzaSplit.ExplicitBound.negative_conditional_square
#print axioms TuzaSplit.ExplicitBound.weighted_rows_nonpos
#print axioms TuzaSplit.ExplicitBound.integer_table_contradiction
#print axioms TuzaSplit.ExplicitBound.scaled_affine_lower
