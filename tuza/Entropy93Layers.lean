module

public import Entropy93Constants
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section


namespace TuzaSplit.Entropy93

open Finset MeasureTheory Set
open scoped Interval

noncomputable def layerMass {T : Type*} (F : Finset T) (w d : T → ℝ) (s : ℝ) : ℝ :=
  ∑ t ∈ F, (Set.Iic (d t)).indicator (fun _ => w t) s

private theorem layer_integrable {T : Type*} (F : Finset T) (w d : T → ℝ) (a b : ℝ) :
    IntervalIntegrable (layerMass F w d) volume a b := by
  have he : layerMass F w d = ∑ t ∈ F, (Set.Iic (d t)).indicator (fun _ => w t) := by
    funext x
    simp only [layerMass, Finset.sum_apply]
  rw [he]
  exact IntervalIntegrable.sum F (fun t _ =>
    ⟨intervalIntegrable_const.1.indicator measurableSet_Iic,
      intervalIntegrable_const.2.indicator measurableSet_Iic⟩)

/-- A finite layer cake identity, with no measurable choice of an optimizer. -/
theorem layer_integral {T : Type*} (F : Finset T) (w d : T → ℝ)
    (hd : ∀ t ∈ F, d t ∈ Icc (0 : ℝ) 1) :
    (∫ s in (0 : ℝ)..1, layerMass F w d s) = ∑ t ∈ F, w t*d t := by
  unfold layerMass
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro t ht
    change (∫ x in (0 : ℝ)..1, {x : ℝ | x ≤ d t}.indicator (fun _ => w t) x) = _
    rw [intervalIntegral.integral_indicator (hd t ht), intervalIntegral.integral_const]
    simp [mul_comm]
  · intro t ht
    exact ⟨intervalIntegrable_const.1.indicator measurableSet_Iic,
      intervalIntegrable_const.2.indicator measurableSet_Iic⟩

/-- If the normalized repair exceeds the budget, one deficit level contains
the required normalized packing mass. The same packing is used at every level. -/
theorem exists_heavy_layer {T : Type*} (F : Finset T) (w d : T → ℝ)
    (hw : ∀ t ∈ F, 0 ≤ w t) (hd : ∀ t ∈ F, d t ∈ Icc (0 : ℝ) 1)
    (hcap : (∑ t ∈ F, w t) ≤ 1/6)
    (hcost : 38/(39*(scale : ℝ)) ≤ ∑ t ∈ F, w t*d t) :
    ∃ s ∈ Ioc (0 : ℝ) 1, ((⌈3/s⌉₊ : ℕ) : ℝ)/(78*(scale : ℝ)) < layerMass F w d s := by
  classical
  by_contra! h
  let c : ℝ := 1/(26*(scale : ℝ))
  let a : ℝ := 6*c
  have ha : 0 < a := by norm_num [a,c,scale]
  have ha1 : a ≤ 1 := by norm_num [a,c,scale]
  have hc : 0 < c := by norm_num [c,scale]
  have hlow (s : ℝ) : layerMass F w d s ≤ 1/6 := by
    apply le_trans _ hcap
    apply Finset.sum_le_sum
    intro t ht
    by_cases hs : s ∈ Iic (d t)
    · simp [Set.indicator_of_mem hs]
    · simpa [Set.indicator_of_notMem hs] using hw t ht
  have hu (s : ℝ) (hs : s ∈ Icc a 1) :
      layerMass F w d s ≤ c*s⁻¹+1/(78*(scale : ℝ)) := by
    have hs0 := ha.trans_le hs.1
    have hceil := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (3 : ℝ)/s)).le
    calc
      _ ≤ ((⌈3/s⌉₊ : ℕ) : ℝ)/(78*(scale : ℝ)) := h s ⟨hs0,hs.2⟩
      _ ≤ (3/s+1)/(78*(scale : ℝ)) := div_le_div_of_nonneg_right hceil (by norm_num [scale])
      _ = _ := by unfold c; ring
  have hi {x y : ℝ} : IntervalIntegrable (layerMass F w d) volume x y :=
    layer_integrable F w d x y
  have hInv : IntervalIntegrable (fun x : ℝ => x⁻¹) volume a 1 := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_id.inv₀
    intro x hx
    rw [uIcc_of_le ha1] at hx
    exact (ha.trans_le hx.1).ne'
  have h1 : (∫ x in (0 : ℝ)..a, layerMass F w d x) ≤ a/6 := by
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, div_eq_mul_inv, one_mul] using
      intervalIntegral.integral_mono_on ha.le hi intervalIntegrable_const (fun x _ => hlow x)
  have h2 := intervalIntegral.integral_mono_on ha1 hi
    ((hInv.const_mul c).add (intervalIntegrable_const (c := 1/(78*(scale : ℝ))))) hu
  rw [intervalIntegral.integral_add (hInv.const_mul c) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, integral_inv_of_pos ha zero_lt_one,
    intervalIntegral.integral_const, smul_eq_mul] at h2
  have hlog : Real.log (1/a) < 24 := by
    have he : 1/a = 26*(scale : ℝ)/6 := by norm_num [a,c,scale]
    rw [he]
    exact layer_log
  have hincont := intervalIntegral.integral_add_adjacent_intervals
    (a := 0) (b := a) (c := 1) (f := layerMass F w d) hi hi
  rw [layer_integral F w d hd] at hincont
  have hm := mul_lt_mul_of_pos_left hlog hc
  have hj : (1-a)*(1/(78*(scale : ℝ))) ≤ 1/(78*(scale : ℝ)) :=
    mul_le_of_le_one_left (by norm_num [scale]) (by linarith)
  have hb : a/6 + 24*c + 1/(78*(scale : ℝ)) = 38/(39*(scale : ℝ)) := by
    norm_num [a,c,scale]
  linarith only [hcost, h1, h2, hincont, hm, hj, hb]

#print axioms layer_integral
#print axioms exists_heavy_layer

end TuzaSplit.Entropy93
