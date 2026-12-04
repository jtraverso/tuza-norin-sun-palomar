module

public import Entropy93Constants
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section


namespace TuzaSplit.Entropy93

open Finset

/-- The one-round lower bound also works with Bernoulli marks of
probability `1 - exp (-a)`, avoiding a Poisson state space. -/
theorem bernoulli_selection_budget (a b : ℝ) :
    a*Real.exp (-b) ≤ (1-Real.exp (-a))*Real.exp (a-b) := by
  have h := Real.add_one_le_exp a
  have h' : a ≤ Real.exp a-1 := by linarith only [h]
  have hx : Real.exp (-a)*Real.exp (a-b) = Real.exp (-b) := by
    rw [← Real.exp_add, show -a+(a-b) = -b by ring]
  have hy : Real.exp a*Real.exp (-b) = Real.exp (a-b) := by
    rw [← Real.exp_add, sub_eq_add_neg]
  calc
    _ ≤ (Real.exp a-1)*Real.exp (-b) :=
      mul_le_mul_of_nonneg_right h' (Real.exp_nonneg _)
    _ = _ := by rw [sub_mul, hy, sub_mul, hx, one_mul, one_mul]

private theorem geometric_telescope (p : ℝ) (t : ℕ) :
    (1-p)*(∑ i ∈ range t, p^i) = 1-p^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, mul_add, ih, pow_succ]
    ring

/-- Integrates the loss in expected mass over the rounding schedule. -/
theorem rounding_schedule_budget (W : ℕ → ℝ) (p δ : ℝ) (t : ℕ)
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hδ : 0 ≤ δ)
    (hstep : ∀ i, p*W i-δ ≤ W (i+1)) :
    W 0*(1-p^t)-(t : ℝ)*δ ≤ (1-p)*(∑ i ∈ range t, W i) := by
  have hp : 0 < 1-p := sub_pos.mpr hp1
  have hdiv : δ/(1-p)*(1-p) = δ := div_mul_cancel₀ _ hp.ne'
  have hl (i : ℕ) : p^i * W 0 - δ/(1-p) ≤ W i := by
    induction i with
    | zero =>
      simp only [pow_zero, one_mul]
      exact sub_le_self _ (div_nonneg hδ hp.le)
    | succ i ih =>
      calc
        _ = p*(p^i*W 0-δ/(1-p))-δ := by
          rw [pow_succ]
          nlinarith only [hdiv]
        _ ≤ p*W i-δ := sub_le_sub_right (mul_le_mul_of_nonneg_left ih hp0) _
        _ ≤ _ := hstep i
  have hsum := mul_le_mul_of_nonneg_left
    (sum_le_sum (s := range t) (fun i _ => hl i)) hp.le
  rw [sum_sub_distrib, ← sum_mul, sum_const, card_range, nsmul_eq_mul,
    mul_sub, ← mul_assoc, geometric_telescope] at hsum
  nlinarith only [hdiv, hsum]

#print axioms bernoulli_selection_budget
#print axioms rounding_schedule_budget

end TuzaSplit.Entropy93
