module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section


namespace TuzaSplit.Entropy93

def scale : ℕ := 5900000000

theorem upper_band_budget :
    let ρ : ℝ := 1/113
    let c : ℝ := 119474/10^6
    let t : ℝ := 504991/10^6
    let a : ℝ := 12194/10^7
    let s : ℝ := 1209/20000
    let v := 1001 * 113^2 / (1000 * (scale : ℝ))
    let D := 2*v/a
    let gain := t*(2*(1-4*c*ρ)-3*t*ρ)/12-2*c/3
    3*t/2 < 1-2*c-D ∧ ρ*v+a+2*D/3 < gain ∧
      s < 1/16+ρ/4-ρ*(3*a+4*c)-7*v*ρ^2 ∧
      3*ρ*v+3*a+D < c*s := by
  norm_num [scale]

theorem middle_band_slack :
    (2 : ℝ)+165/(4*10^6)+(50001*165)/(scale : ℝ) < 1001/500 ∧
    (991 : ℝ)/1000+165/(scale : ℝ)+165/50000+165/10^12 < 1 := by
  norm_num [scale]

/-- The order needed by the cut, given a certified fractional gap. -/
theorem cut_budget_at_1500000000000 (v D : ℝ)
    (hv : v ≤ 113^2*(1/(1500000000000 : ℝ)+1/(scale : ℝ)))
    (hD : D ≤ 2*v/(12194/10^7)) :
    let ρ : ℝ := 1/113
    let c : ℝ := 119474/10^6
    let t : ℝ := 504991/10^6
    let a : ℝ := 12194/10^7
    let s : ℝ := 1209/20000
    let gain := t*(2*(1-4*c*ρ)-3*t*ρ)/12-2*c/3
    3*t/2 < 1-2*c-D ∧ ρ*v+a+2*D/3 < gain ∧
      s < 1/16+ρ/4-ρ*(3*a+4*c)-7*v*ρ^2 ∧
      3*ρ*v+3*a+D < c*s := by
  dsimp
  norm_num [scale] at hv hD ⊢
  exact ⟨by linarith only [hv,hD], by linarith only [hv,hD],
    by linarith only [hv], by linarith only [hv,hD]⟩

theorem normalized_gap_at_1500000000000 (n f : ℝ)
    (hn : 1500000000000 ≤ n) (hf : f ≤ n^2/(scale : ℝ)) :
    (n+f)/((1/113 : ℝ)^2*n^2) ≤ 113^2*(1/(1500000000000 : ℝ)+1/(scale : ℝ)) := by
  have hn0 : 0 < n := by linarith
  have h₁ := one_div_le_one_div_of_le (by norm_num : 0 < (1500000000000 : ℝ)) hn
  have h₂ : f/n^2 ≤ 1/(scale : ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < n^2)).2
    simpa only [one_div, div_eq_mul_inv, mul_comm, mul_one, one_mul] using hf
  calc
    _ = 113^2*(1/n+f/n^2) := by field_simp [hn0.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity)

private theorem rational_exp_power (n : ℕ) :
    (135914/50000 : ℝ)^n ≤ Real.exp n := by
  have h : (135914/50000 : ℝ) ≤ Real.exp 1 :=
    (lt_trans (by norm_num) Real.exp_one_gt_d9).le
  have hw := pow_le_pow_left₀ (by norm_num) h n
  simpa only [← Real.exp_nat_mul, mul_one] using hw

theorem layer_log : Real.log (26*(scale : ℝ)/6) < 24 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num [scale] : 0 < 26*(scale : ℝ)/6)).mpr
  exact (show 26*(scale : ℝ)/6 < (135914/50000 : ℝ)^24 by norm_num [scale]).trans_le
    (by simpa only [Nat.cast_ofNat] using rational_exp_power 24)

theorem initial_log : Real.log (13*(scale : ℝ)) < 2507/100 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num [scale] : 0 < 13*(scale : ℝ))).mpr
  have h : 13*(scale : ℝ) < (135914/50000 : ℝ)^25*(107/100) := by norm_num [scale]
  have hsmall : (107/100 : ℝ) ≤ Real.exp (7/100) := by
    have := Real.add_one_le_exp (7/100 : ℝ)
    linarith
  have hbig : (135914/50000 : ℝ)^25 ≤ Real.exp 25 := by
    simpa only [Nat.cast_ofNat] using rational_exp_power 25
  have he : Real.exp 25*Real.exp (7/100) = Real.exp (2507/100) := by rw [← Real.exp_add]; norm_num
  rw [← he]
  exact h.trans_le (mul_le_mul hbig hsmall (by norm_num) (Real.exp_nonneg _))

theorem support_entropy_discount : (55/1000 : ℝ) < -Real.log (65/96) - 1/3 := by
  have hx := Real.exp_bound' (x := (389/1000 : ℝ)) (by norm_num) (by norm_num)
    (n := 6) (by decide)
  have hexp : Real.exp (389/1000 : ℝ) < 96/65 := hx.trans_lt (by
    norm_num [Finset.sum_range_succ])
  have hlog := (Real.lt_log_iff_exp_lt (by norm_num : 0 < (96/65 : ℝ))).mpr hexp
  have hinv : (96/65 : ℝ) = (65/96 : ℝ)⁻¹ := by norm_num
  rw [hinv, Real.log_inv] at hlog
  linarith

theorem log_four_thirds : (28768/100000 : ℝ) < Real.log (4/3) := by
  apply (Real.lt_log_iff_exp_lt (by norm_num : 0 < (4/3 : ℝ))).mpr
  have hx := Real.exp_bound' (x := (28768/100000 : ℝ)) (by norm_num) (by norm_num)
    (n := 8) (by decide)
  exact hx.trans_lt (by norm_num [Finset.sum_range_succ])

theorem log_million : Real.log (10^6 : ℝ) < 14 := by
  apply (Real.log_lt_iff_lt_exp (by positivity : 0 < (10^6 : ℝ))).mpr
  exact (show (10^6 : ℝ) < (135914/50000 : ℝ)^14 by norm_num).trans_le
    (by simpa only [Nat.cast_ofNat] using rational_exp_power 14)

theorem refinements_87 :
    (87 : ℝ)*(8629/10000)*(1-3/10^6)>3*(2507/100-55/1000) := by norm_num

theorem refinements_62 :
    (62 : ℝ)*(1216/1000)*(1-3/10^6)>3*(2507/100-55/1000) := by norm_num

theorem refinements_55 :
    (55 : ℝ)*(1382/1000)*(1-3/10^6)>3*(2507/100-55/1000) := by norm_num

theorem support_entropy_gain :
    (8629/10000 : ℝ)<3*Real.log (4/3)-53/10^6-5/(10^6)^2 := by
  linarith only [log_four_thirds]

set_option exponentiation.threshold 640 in
theorem arithmetic_size :
    let R := 1000*scale
    let B : ℕ := 46
    let T := 20*R*B
    2^(B-1) < 8*R ∧ 8*R ≤ 2^B ∧
    (13*scale)*(26*scale)^3*2^(3*B+3)*(16*T*R)^2 < 2^600 ∧
    234*scale < 2^41 ∧ 78*scale < 2^39 := by
  decide

#print axioms upper_band_budget
#print axioms cut_budget_at_1500000000000
#print axioms normalized_gap_at_1500000000000
#print axioms layer_log
#print axioms initial_log
#print axioms support_entropy_discount
#print axioms support_entropy_gain
#print axioms arithmetic_size

end TuzaSplit.Entropy93
