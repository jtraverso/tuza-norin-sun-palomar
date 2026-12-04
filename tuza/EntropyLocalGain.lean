module

public import Entropy93Constants
public import Mathlib.Analysis.SpecialFunctions.Log.Monotone
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section


namespace TuzaSplit.Entropy93

open Finset Set

/-- Gibbs' entropy bound on a finite distribution. It permits zero masses. -/
theorem gibbs_finite {A : Type*} (F : Finset A) (p cost : A → ℝ)
    (hp : ∀ i ∈ F, 0 ≤ p i) (hpSum : ∑ i ∈ F, p i = 1) :
    -(∑ i ∈ F, p i*Real.log (p i)) ≤
      (∑ i ∈ F, p i*cost i) + Real.log (∑ i ∈ F, Real.exp (-cost i)) := by
  classical
  let Z := ∑ i ∈ F, Real.exp (-cost i)
  have hF : F.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, sum_empty] at hpSum
    norm_num at hpSum
  have hZ : 0 < Z := sum_pos (fun i _ => Real.exp_pos _) hF
  let q (i : A) := Real.exp (-cost i)/Z
  have hq (i : A) : 0 < q i := div_pos (Real.exp_pos _) hZ
  have hqSum : ∑ i ∈ F, q i = 1 := by
    simp only [q, ← sum_div]
    exact div_self hZ.ne'
  have hh (i : A) (hi : i ∈ F) :
      p i*Real.log (q i) + p i-q i ≤ p i*Real.log (p i) := by
    by_cases hz : p i = 0
    · simp [hz, (hq i).le]
    · have hp0 : 0 < p i := lt_of_le_of_ne (hp i hi) (Ne.symm hz)
      have h := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos (hq i) hp0)) hp0.le
      have he : p i * (q i/p i) = q i := by field_simp [hp0.ne']
      rw [Real.log_div (hq i).ne' hp0.ne', mul_sub (p i) (q i / p i) 1,
        mul_one, he] at h
      linarith only [h]
  have hsum := sum_le_sum hh
  simp only [sum_sub_distrib, sum_add_distrib, hpSum, hqSum, add_sub_cancel_right] at hsum
  have hrewrite : (∑ i ∈ F, p i*Real.log (q i)) =
      -(∑ i ∈ F, p i*cost i)-Real.log Z := by
    calc
      _ = ∑ i ∈ F, (-(p i*cost i)-p i*Real.log Z) := by
        apply sum_congr rfl
        intro i _
        dsimp only [q]
        rw [Real.log_div (Real.exp_ne_zero _) hZ.ne', Real.log_exp]
        ring
      _ = _ := by rw [sum_sub_distrib, sum_neg_distrib, ← sum_mul, hpSum, one_mul]
  rw [hrewrite] at hsum
  linarith only [hsum]

/-- Defect in the two-cell Jensen bound for normalized sparse rectangles. -/
theorem pair_jensen_penalty (c s : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 3/4)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1/10^6) :
    c*s*Real.log s + (1-c*s)*Real.log ((1-c*s)/(1-c)) ≥
      -Real.log (1-c) - 17/10^6 := by
  have he : (1/10^6 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, ← one_div]
    apply (le_div_iff₀ (Real.exp_pos _)).mpr
    have h := Real.exp_one_lt_three
    linarith
  have hl :=
    Real.mul_log_strictAntiOn.antitoneOn ⟨hs0,hs1.trans he⟩
      ⟨by norm_num,he⟩ hs1
  have hlog₁ : -14 / 10^6 ≤ s*Real.log s := by
    have hm := log_million
    rw [show (1/10^6 : ℝ) = (10^6 : ℝ)⁻¹ by norm_num, Real.log_inv] at hl
    calc
      _ = (10^6 : ℝ)⁻¹ * (-14) := by norm_num
      _ ≤ (10^6 : ℝ)⁻¹ * (-Real.log (10^6)) :=
        mul_le_mul_of_nonneg_left (neg_le_neg hm.le) (by norm_num)
      _ ≤ _ := hl
  have hfirst : -14/10^6 ≤ c*s*Real.log s := by
    have hm := mul_le_mul_of_nonneg_left hlog₁ hc0
    nlinarith only [hm,hc1]
  have hcs₀ : 0 ≤ c*s := mul_nonneg hc0 hs0
  have hcs₁ : c*s ≤ 1/10^6 := by
    calc
      _ ≤ 1*s := mul_le_mul_of_nonneg_right (by linarith) hs0
      _ ≤ _ := by simpa using hs1
  have hcut : 0 < 1-c := by linarith
  have hrest : 0 < 1-c*s := by linarith
  have hrem : -(c*s) ≤ (1-c*s)*Real.log (1-c*s) := by
    have h := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hrest) hrest.le
    rw [mul_sub, mul_one, mul_inv_cancel₀ hrest.ne'] at h
    linarith only [h]
  have hl4 : Real.log 4 < 2 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num : 0 < (4 : ℝ))).mpr
    have hh := Real.exp_one_gt_two
    rw [show (2 : ℝ) = 1+1 by norm_num,Real.exp_add]
    nlinarith only [hh, sq_nonneg (Real.exp 1 - 2)]
  have hlrest : -2 ≤ Real.log (1-c) := by
    have hh := Real.log_le_log (by norm_num : 0 < (1/4 : ℝ))
      (show (1/4 : ℝ) ≤ 1-c by linarith)
    rw [show (1/4 : ℝ) = (4 : ℝ)⁻¹ by norm_num,Real.log_inv] at hh
    linarith only [hh,hl4]
  have hlast := mul_le_mul_of_nonneg_left hlrest hcs₀
  rw [Real.log_div hrest.ne' hcut.ne']
  nlinarith only [hfirst,hrem,hlast,hcs₁]

private theorem log_product_margin :
    (13851/10000 : ℝ) < Real.log (10000/2501) := by
  apply (Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 10000/2501)).mpr
  have hSmall := Real.exp_bound' (x := (3851/10000 : ℝ)) (by norm_num) (by norm_num)
    (n := 8) (by decide)
  have hs : Real.exp (3851/10000 : ℝ) ≤ 146977/100000 := hSmall.trans (by
    norm_num [Finset.sum_range_succ])
  rw [show (13851/10000 : ℝ) = 1+3851/10000 by norm_num, Real.exp_add]
  have hh : Real.exp 1 ≤ (27182818286/10^10 : ℝ) := by
    have h := Real.exp_one_lt_d9.le
    norm_num at h ⊢
    exact h
  calc
    _ ≤ (27182818286/10^10 : ℝ)*(146977/100000) :=
      mul_le_mul hh hs (Real.exp_nonneg _) (by norm_num)
    _ < _ := by norm_num

/-- The local entropy margin used after the tripartite density-product bound. -/
theorem three_product_entropy_gain (w g : Fin 3 → ℝ)
    (hg0 : ∀ i, 0 ≤ g i)
    (hg : ∀ i, -Real.log (1-min (w i) (3/4)) - 17/10^6 ≤ g i)
    (hprod : (∏ i, (1-w i)) ≤ 2501/10000) :
    1385/1000 < ∑ i, g i := by
  classical
  by_cases h : ∃ i, (3/4 : ℝ) ≤ w i
  · obtain ⟨i,hi⟩ := h
    have h1 := hg i
    rw [min_eq_right hi, show (1-3/4 : ℝ) = (4 : ℝ)⁻¹ by norm_num,Real.log_inv] at h1
    have h2 := Real.log_le_log (by norm_num : (0 : ℝ) < 10000/2501)
      (by norm_num : (10000/2501 : ℝ) ≤ 4)
    exact (show (1385/1000 : ℝ) < g i by linarith only [h1,h2,log_product_margin]).trans_le
      (single_le_sum (fun i _ => hg0 i) (mem_univ i))
  · push Not at h
    have hpos (i : Fin 3) : 0 < 1-w i := by linarith [h i]
    have h1 : ∑ i, (-Real.log (1-w i) - 17/10^6) ≤ ∑ i, g i := by
      exact sum_le_sum (fun i _ => by simpa only [min_eq_left (h i).le] using hg i)
    rw [sum_sub_distrib, sum_neg_distrib, ← Real.log_prod (fun i _ => (hpos i).ne')] at h1
    have hl := Real.log_le_log (prod_pos (fun i _ => hpos i)) hprod
    have he : (2501/10000 : ℝ) = (10000/2501 : ℝ)⁻¹ := by norm_num
    rw [he, Real.log_inv] at hl
    norm_num [Finset.card_univ, Fintype.card_fin] at h1
    linarith only [h1,hl,log_product_margin]

#print axioms pair_jensen_penalty
#print axioms gibbs_finite
#print axioms three_product_entropy_gain

end TuzaSplit.Entropy93
