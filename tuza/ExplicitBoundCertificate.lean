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

/-- An affine lower bound on the corners is valid at each barycenter. -/
theorem affine_lower_at_barycenter {V : Type*} [Fintype V]
    (a b c ε : ℝ) (w x y : V → ℝ)
    (hw : ∀ v, 0 ≤ w v) (hwsum : ∑ v, w v = 1)
    (hvertices : ∀ v, ε ≤ a+b*x v+c*y v) :
    ε ≤ a + b*(∑ v, w v*x v) + c*(∑ v, w v*y v) := by
  calc
    ε = ∑ v, w v * ε := by rw [← Finset.sum_mul, hwsum, one_mul]
    _ ≤ ∑ v, w v * (a+b*x v+c*y v) :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hvertices v) (hw v)
    _ = _ := affine_average a b c w x y hwsum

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
      c h * (∑ v, w v * y v) :=
    affine_lower_at_barycenter (a h) (b h) (c h) ε w x y hw hwsum (hvertices h)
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

/-- The product of two independent observations evaluates the quadratic
term of the mean. The two observations may have the same value. -/
theorem quadratic_expectation {X : Type*} [Fintype X]
    (w s : X → ℝ) (a : ℝ) (hw : ∑ x, w x = 1) :
    (∑ x, ∑ y, w x * w y * ((s x+s y)/2+a*s x*s y)) =
      (∑ x, w x*s x) + a*(∑ x, w x*s x)^2 := by
  let m := ∑ x, w x*s x
  calc
    _ = ∑ x, ((w x*s x)/2 + (w x/2+a*w x*s x)*m) := by
      apply Finset.sum_congr rfl
      intro x _
      calc
        _ = ∑ y, (((w x*s x)/2)*w y + (w x/2+a*w x*s x)*(w y*s y)) := by
          apply Finset.sum_congr rfl
          intro y _
          ring
        _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw, mul_one]
    _ = ∑ x, ((w x*s x)*(1/2+a*m) + w x*(m/2)) := by
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hw, one_mul]
      change m * (1/2+a*m) + m/2 = m + a*m^2
      ring

/-- Normalize a bound on the sum over physical edges by sampling
ordered vertex labels, using the rational upper bound for the angle constant. -/
theorem normalized_cut_inequality (n N e b r F π : ℝ)
    (hn : 0 < n) (hN : n ≤ N) (hπ : 0 ≤ π) (hupper : π ≤ 22/7)
    (hcounter : 2*r+1 ≤ b) (hrandom : b ≤ e/2)
    (hplane : π*(b-e/2) ≤ n^2*F/2) :
    8*(r/n^2) - 2*e/n^2 + 4/N^2 - (7/11)*F ≤ 0 := by
  have hs : 2*r+1-e/2 ≤ 0 := by linarith
  have hleft : (22/7 : ℝ)*(2*r+1-e/2) ≤ π*(2*r+1-e/2) :=
    mul_le_mul_of_nonpos_right hupper hs
  have hmiddle : π*(2*r+1-e/2) ≤ π*(b-e/2) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right hcounter _) hπ
  have he : (22/7 : ℝ)*(2*r+1-e/2) ≤ n^2*F/2 :=
    hleft.trans (hmiddle.trans hplane)
  have hratio : (22/7 : ℝ)*(2*r+1-e/2)/n^2 ≤ F/2 := by
    apply (div_le_iff₀ (pow_pos hn 2)).2
    linarith only [he, show F/2*n^2 = n^2*F/2 by ring]
  have hmono : (4 : ℝ)/N^2 ≤ 4/n^2 :=
    div_le_div_of_nonneg_left (by norm_num) (pow_pos hn 2) (by gcongr)
  have hrewrite : (22/7 : ℝ)*(2*r+1-e/2)/n^2 =
      (11/14)*(8*(r/n^2)-2*e/n^2+4/n^2) := by
    field_simp
    ring
  rw [hrewrite] at hratio
  linarith only [hratio, hmono]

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

/-- The packing bound 504r ≥ Sμ₉ and the collision identity together justify
the nonpositive expectation of the rounded integral row (8). -/
theorem integral_sampling_row_nonpos {D : Type*} [Fintype D]
    (mass corrected row : D → ℝ) (n r S P mean : ℝ)
    (hn : 0 < n) (hP : 0 < P) (hmass : ∀ d, 0 ≤ mass d)
    (htotal : ∑ d, mass d = 1) (hdesign : S * mean ≤ 504 * r)
    (hcollision : ∑ d, mass d * corrected d = P * mean)
    (hround : ∀ d, row d ≤ (S / (7 * n ^ 2) / P) * corrected d) :
    (∑ d, mass d * (row d - 72 * (r / n ^ 2))) ≤ 0 := by
  have hscale : 0 < 7 * n ^ 2 := by positivity
  have hbound : (S * mean) / (7 * n ^ 2) ≤ 72 * (r / n ^ 2) := by
    apply (div_le_iff₀ hscale).2
    convert hdesign using 1
    field_simp
    ring
  have hrow : (∑ d, mass d * row d) ≤ (S * mean) / (7 * n ^ 2) := by
    calc
      _ ≤ ∑ d, mass d * ((S / (7 * n ^ 2) / P) * corrected d) :=
        Finset.sum_le_sum (fun d _ => mul_le_mul_of_nonneg_left (hround d) (hmass d))
      _ = (S / (7 * n ^ 2) / P) * (∑ d, mass d * corrected d) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d _
        ring
      _ = _ := by rw [hcollision]; field_simp
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, htotal, one_mul]
  exact sub_nonpos.mpr (hrow.trans hbound)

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
#print axioms TuzaSplit.ExplicitBound.affine_lower_at_barycenter
#print axioms TuzaSplit.ExplicitBound.negative_conditional_square
#print axioms TuzaSplit.ExplicitBound.quadratic_expectation
#print axioms TuzaSplit.ExplicitBound.normalized_cut_inequality
#print axioms TuzaSplit.ExplicitBound.weighted_rows_nonpos
#print axioms TuzaSplit.ExplicitBound.integral_sampling_row_nonpos
#print axioms TuzaSplit.ExplicitBound.integer_table_contradiction
#print axioms TuzaSplit.ExplicitBound.scaled_affine_lower
