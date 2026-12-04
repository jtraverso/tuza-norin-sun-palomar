module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section


namespace TuzaSplit.FiniteTwoPoint

open Finset

variable {ι : Type*}

private theorem nonpos_on_support (s : Finset ι) (p d : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hm : ∑ i ∈ s, p i = 1)
    (hd : ∑ i ∈ s, p i * d i = 0) :
    ∃ i ∈ s, 0 < p i ∧ d i ≤ 0 := by
  classical
  by_contra! no
  obtain ⟨i, hi, hpos⟩ : ∃ i ∈ s, 0 < p i := by
    by_contra! h
    have hzero := sum_eq_zero (fun j hj => le_antisymm (h j hj) (hp j hj))
    linarith
  have hall j (hj : j ∈ s) : 0 ≤ p j * d j := by
    obtain hjp | hjp := (hp j hj).eq_or_lt
    · rw [← hjp, zero_mul]
    · exact mul_nonneg hjp.le (no j hj hjp).le
  have := (mul_pos hpos (no i hi hpos)).trans_le (single_le_sum hall hi)
  linarith

private theorem mean_center (s : Finset ι) (p x : ι → ℝ) {X : ℝ}
    (hs : ∑ i ∈ s, p i = 1) (hx : ∑ i ∈ s, p i * x i = X) :
    ∑ i ∈ s, p i * (x i - X) = 0 := by
  simp_rw [mul_sub]
  rw [sum_sub_distrib, ← sum_mul, hs, hx, one_mul, sub_self]

/-- Two original positive-mass points suffice when fixing a first moment
and maximizing a second moment. Coincident indices cover a singleton. -/
theorem two_point (s : Finset ι) (p x y : ι → ℝ) {X Y : ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hm : ∑ i ∈ s, p i = 1)
    (hx : ∑ i ∈ s, p i * x i = X) (hy : ∑ i ∈ s, p i * y i = Y) :
    ∃ i ∈ s, ∃ j ∈ s, 0 < p i ∧ 0 < p j ∧ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      t * x i + (1-t) * x j = X ∧ Y ≤ t * y i + (1-t) * y j := by
  classical
  have cx := mean_center s p x hm hx
  have cy := mean_center s p y hm hy
  have one (i) (hi : i ∈ s) (pi : 0 < p i) (xi : x i = X) (yi : Y ≤ y i) :
      ∃ i ∈ s, ∃ j ∈ s, 0 < p i ∧ 0 < p j ∧ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
        t * x i + (1-t) * x j = X ∧ Y ≤ t * y i + (1-t) * y j :=
    ⟨i, hi, i, hi, pi, pi, 1, by norm_num, le_rfl,
      by simpa using xi, by simpa using yi⟩
  let right := s.filter (fun i => 0 < p i ∧ X < x i)
  by_cases hr : right.Nonempty
  · let slope i := (y i - Y) / (x i - X)
    obtain ⟨j, hj, hjmax⟩ := exists_max_image right slope hr
    obtain ⟨hjs, pj, xj⟩ := mem_filter.mp hj
    let m := slope j
    have jm : m * (x j - X) = y j - Y := div_mul_cancel₀ _ (sub_ne_zero.mpr xj.ne')
    by_contra no
    have below i (hi : i ∈ s) (pi : 0 < p i) (xi : x i ≤ X) :
        y i - Y < m * (x i - X) := by
      obtain hlt | heq := lt_or_eq_of_le xi
      · by_contra! h
        let t := (x j - X) / (x j - x i)
        have den : 0 < x j - x i := sub_pos.mpr (hlt.trans xj)
        have t0 : 0 < t := div_pos (sub_pos.mpr xj) den
        have t1 : t ≤ 1 := (div_le_one den).mpr (by linarith)
        have tid : t * (x j - x i) = x j - X := div_mul_cancel₀ _ den.ne'
        have avgx : t * x i + (1-t) * x j = X := by linarith only [tid]
        have avgy : Y ≤ t * y i + (1-t) * y j := by
          have hle := mul_le_mul_of_nonneg_left h t0.le
          have hcancel := congrArg (m * ·) avgx
          have hj0 := congrArg ((1-t) * ·) jm
          nlinarith only [hle,hcancel,hj0]
        exact no ⟨i, hi, j, hjs, pi, pj, t, t0.le, t1, avgx, avgy⟩
      · have h : ¬Y ≤ y i := fun yi => no (one i hi pi heq yi)
        simpa [heq] using sub_neg.mpr (lt_of_not_ge h)
    have major i (hi : i ∈ s) :
        p i * (y i - Y) ≤ m * (p i * (x i - X)) := by
      obtain pi | pi := (hp i hi).eq_or_lt
      · simp [← pi]
      have h : y i - Y ≤ m * (x i - X) := by
        by_cases xi : x i ≤ X
        · exact (below i hi pi xi).le
        · have xi' := lt_of_not_ge xi
          exact (div_le_iff₀ (sub_pos.mpr xi')).mp
            (hjmax i (mem_filter.mpr ⟨hi,pi,xi'⟩))
      simpa [mul_left_comm] using mul_le_mul_of_nonneg_left h pi.le
    obtain ⟨i, hi, pi, xi⟩ := nonpos_on_support s p (fun i => x i - X) hp hm cx
    have strict : p i * (y i - Y) < m * (p i * (x i - X)) := by
      simpa [mul_left_comm] using mul_lt_mul_of_pos_left (below i hi pi (by linarith)) pi
    have H := sum_lt_sum major ⟨i,hi,strict⟩
    rw [cy, ← mul_sum, cx, mul_zero] at H
    exact (lt_irrefl _ H)
  · have never i (hi : i ∈ s) (pi : 0 < p i) : x i ≤ X := by
      by_contra! h
      exact hr ⟨i,mem_filter.mpr ⟨hi,pi,h⟩⟩
    have nonneg i (hi : i ∈ s) : 0 ≤ p i * (X - x i) := by
      obtain pi | pi := (hp i hi).eq_or_lt
      · simp [← pi]
      · exact mul_nonneg pi.le (sub_nonneg.mpr (never i hi pi))
    have zero : ∑ i ∈ s, p i * (X - x i) = 0 := by
      simp_rw [mul_sub]
      rw [sum_sub_distrib, ← sum_mul, hm, hx, one_mul, sub_self]
    have opposite : ∑ i ∈ s, p i * (Y - y i) = 0 := by
      simp_rw [mul_sub]
      rw [sum_sub_distrib, ← sum_mul, hm, hy, one_mul, sub_self]
    obtain ⟨i,hi,pi,yi⟩ := nonpos_on_support s p (fun i => Y-y i) hp hm opposite
    have h := single_le_sum nonneg hi
    rw [zero] at h
    exact one i hi pi (by nlinarith [never i hi pi]) (by linarith)

#print axioms two_point

end TuzaSplit.FiniteTwoPoint
