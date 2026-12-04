module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.Order.Floor.Semiring
public import Entropy93Constants

@[expose] public section


namespace TuzaSplit.Entropy93

open Finset

/-- Round upwards at the scale of the selected deficit. Membership in the
integer threshold gives a real deficit even for triangles created by the lift. -/
theorem ceil_price_threshold (M : ℕ) (hM : 0 < M) (s x y z : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hs : 3 ≤ M*s) :
    let q := ⌈(M : ℝ)*x⌉₊ + ⌈(M : ℝ)*y⌉₊ + ⌈(M : ℝ)*z⌉₊
    (x+y+z ≤ 1-s → q ≤ M-1) ∧
      (q ≤ M-1 → 1/(M : ℝ) ≤ 1-(x+y+z)) := by
  dsimp
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  constructor
  · intro hsum
    have hx' := Nat.ceil_lt_add_one (mul_nonneg hm.le hx)
    have hy' := Nat.ceil_lt_add_one (mul_nonneg hm.le hy)
    have hz' := Nat.ceil_lt_add_one (mul_nonneg hm.le hz)
    have hh := mul_le_mul_of_nonneg_left hsum hm.le
    have hlt : (((⌈(M : ℝ)*x⌉₊ : ℕ) : ℝ) + ⌈(M : ℝ)*y⌉₊ + ⌈(M : ℝ)*z⌉₊) < M := by
      linarith only [hx',hy',hz',hh,hs]
    have hn : (⌈(M : ℝ)*x⌉₊ + ⌈(M : ℝ)*y⌉₊ + ⌈(M : ℝ)*z⌉₊ : ℕ) < M := by
      exact_mod_cast hlt
    omega
  · intro hsum
    have hh := (Nat.cast_le (α := ℝ)).mpr hsum
    push_cast [Nat.cast_sub (show 1 ≤ M by omega)] at hh
    apply (div_le_iff₀ hm).mpr
    linarith only [hh, Nat.le_ceil ((M : ℝ)*x), Nat.le_ceil ((M : ℝ)*y),
      Nat.le_ceil ((M : ℝ)*z)]

theorem selected_level_scale (s h : ℝ) (hs : 0 < s) (hs1 : s ≤ 1)
    (hcap : h ≤ 1/6) (hlarge : ((⌈3/s⌉₊ : ℕ) : ℝ)/(78*(scale : ℝ)) < h) :
    let M := ⌈3/s⌉₊
    3 ≤ M ∧ M < 13*scale ∧ 1/(234*(scale : ℝ)) < h/(3*M) := by
  dsimp
  have ha : (3 : ℝ) ≤ 3/s := (le_div_iff₀ hs).mpr (by linarith)
  have hM : (3 : ℝ) ≤ (⌈3/s⌉₊ : ℕ) := ha.trans (Nat.le_ceil _)
  have hpos : (0 : ℝ) < (⌈3/s⌉₊ : ℕ) := by linarith
  have hx := (div_lt_iff₀ (by norm_num [scale] : (0 : ℝ) < 78*scale)).1 (hlarge.trans_le hcap)
  refine ⟨by exact_mod_cast hM, ?_, ?_⟩
  · have h := show ((⌈3/s⌉₊ : ℕ) : ℝ) < 13*scale by linarith only [hx]
    exact_mod_cast h
  · apply (lt_div_iff₀ (by linarith : (0 : ℝ) < 3*(⌈3/s⌉₊ : ℕ))).2
    have he : (1/(234*(scale : ℝ)))*(3*(⌈3/s⌉₊ : ℕ)) =
        ((⌈3/s⌉₊ : ℕ) : ℝ)/(78*(scale : ℝ)) := by norm_num [scale]; ring
    rwa [he]

#print axioms ceil_price_threshold
#print axioms selected_level_scale

end TuzaSplit.Entropy93
