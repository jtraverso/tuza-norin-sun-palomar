module


public import Entropy59Selection

@[expose] public section


namespace TuzaSplit.Entropy93

set_option exponentiation.threshold 1200

noncomputable def stepDelta (p : ℝ) := (p/10^12)^3/2^126

theorem step_bounds (p : ℝ) (hp : 1/(2:ℝ)^41 ≤ p) :
    1/(2:ℝ)^369 ≤ stepDelta p ∧ 3 ≤ ((2:ℕ)^740:ℝ)*(stepDelta p)^2 := by
  have pos : 0 ≤ 1/(2:ℝ)^41 := by positivity
  have h := pow_le_pow_left₀ (div_nonneg pos (by positivity : (0:ℝ) ≤ 10^12))
    (div_le_div_of_nonneg_right hp (by positivity : (0:ℝ) ≤ 10^12)) 3
  have lo : 1/(2:ℝ)^369 ≤ stepDelta p := by
    unfold stepDelta
    apply le_trans _ (div_le_div_of_nonneg_right h (by positivity : (0:ℝ) ≤ 2^126))
    norm_num
  refine ⟨lo,?_⟩
  have h2 := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 1/2^369) lo 2
  exact (by norm_num : (3:ℝ) ≤ ((2:ℕ)^740:ℝ)*(1/2^369)^2).trans
    (mul_le_mul_of_nonneg_left h2 (by positivity))

theorem step_count (N k m : ℕ) (hm : N ≤ k*m)
    (fits : (2:ℕ)^600 * 2^369 * k^3 ≤ N) :
    (2:ℝ)^600*(N:ℝ)^2 ≤ (1/(2:ℝ)^369)*(m:ℝ)^3 := by
  have h' : ((2:ℝ)^600 * 2^369 * (k:ℝ)^3) ≤ N := by exact_mod_cast fits
  have le : (N:ℝ) ≤ (k:ℝ)*m := by exact_mod_cast hm
  have cube := pow_le_pow_left₀ (Nat.cast_nonneg N : (0:ℝ) ≤ N) le 3
  by_cases hk : k = 0
  · subst k
    simp at hm
    simp [hm]
  have kpos : 0 < (k:ℝ)^3 := by positivity
  apply le_of_mul_le_mul_right (a := (k:ℝ)^3) _ kpos
  have h := mul_le_mul_of_nonneg_right h' (sq_nonneg (N:ℝ))
  rw [mul_pow] at cube
  nlinarith only [h,cube]

theorem small_part (a N : ℕ) (p : ℝ) (hp : 1/(2:ℝ)^41 ≤ p)
    (ha : (10^6*2^41)*a ≤ N) : (a:ℝ) ≤ p/10^6*N := by
  have h' : ((10:ℝ)^6*2^41)*a ≤ N := by exact_mod_cast ha
  have h := mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg N : (0:ℝ) ≤ N)
  linarith only [h',h]

end TuzaSplit.Entropy93
