module

public section

namespace TuzaSplit.ExplicitBound

def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

def frontierUpper (n t : Nat) : Nat :=
  let u := n - 3 * t
  let q := n * (n - 1) / 2
  let ext := n * (n + 1) / 4
  let r0 := (ext - (2 + 2 * t + max 1 (ceilDiv (u + if u = 0 then 0 else 1) 2))) / 3
  let c := if u = 0 then 0 else ceilDiv (u * u) (6 * r0 + 3 * u)
  let r1 := (ext - (2 + 2 * t + max 1 (ceilDiv (u + c) 2))) / 3
  if q / 2 + 1 - 2 * r1 ≤ u + q - u * (u - 1) / 2 - t then r1 else 0

private theorem ceilDiv_le_of_le_mul {a b c : Nat} (hb : 0 < b) (h : a ≤ c * b) :
    ceilDiv a b ≤ c := by
  unfold ceilDiv
  have hnext : a + b - 1 < (c + 1) * b := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hb).2 hnext)

/-- Soundness of the two successive upper bounds and of the rejection by (5).
The inputs are the structural conclusions of Section 3 with the number `c`
of residual cliques still present. -/
theorem frontierUpper_sound (n t r c : Nat)
    (hclasses : n - 3 * t = 0 ∨ 1 ≤ c)
    (hcut : 3 * r + (2 + 2 * t + max 1 (ceilDiv (n - 3 * t + c) 2)) ≤ n * (n + 1) / 4)
    (hcauchy : (n - 3 * t) * (n - 3 * t) ≤ c * (6 * r + 3 * (n - 3 * t)))
    (hmissing : n * (n - 1) / 2 / 2 + 1 - 2 * r ≤
      (n - 3 * t) + n * (n - 1) / 2 - (n - 3 * t) * (n - 3 * t - 1) / 2 - t) :
    r ≤ frontierUpper n t := by
  let u := n - 3 * t
  let q := n * (n - 1) / 2
  let ext := n * (n + 1) / 4
  let cost (k : Nat) := 2 + 2 * t + max 1 (ceilDiv (u + k) 2)
  let r0 := (ext - cost (if u = 0 then 0 else 1)) / 3
  let c0 := if u = 0 then 0 else ceilDiv (u * u) (6 * r0 + 3 * u)
  let r1 := (ext - cost c0) / 3
  have hmono {a b : Nat} (hab : a ≤ b) : cost a ≤ cost b := by
    unfold cost ceilDiv
    omega
  have hc0 : (if u = 0 then 0 else 1) ≤ c := by
    by_cases h : u = 0
    · simp [h]
    · simp [h]
      exact hclasses.resolve_left h
  have hr0 : r ≤ r0 := by
    have h := hmono hc0
    dsimp only [r0]
    change 3 * r + cost c ≤ ext at hcut
    omega
  have hc1 : c0 ≤ c := by
    by_cases h : u = 0
    · simp [c0, h]
    · simp only [c0, h, ite_false]
      apply ceilDiv_le_of_le_mul (by omega)
      exact Nat.le_trans hcauchy (Nat.mul_le_mul_left c (by omega))
  have hr1 : r ≤ r1 := by
    have h := hmono hc1
    dsimp only [r1]
    change 3 * r + cost c ≤ ext at hcut
    omega
  have htest : q / 2 + 1 - 2 * r1 ≤ u + q - u * (u - 1) / 2 - t := by
    change q / 2 + 1 - 2 * r ≤ u + q - u * (u - 1) / 2 - t at hmissing
    exact Nat.le_trans (Nat.sub_le_sub_left (by omega : 2 * r ≤ 2 * r1) _) hmissing
  change r ≤ if q / 2 + 1 - 2 * r1 ≤ u + q - u * (u - 1) / 2 - t then r1 else 0
  rwa [ite_eq_left htest]

def frontierRow (n : Nat) : Bool :=
  (List.range (n / 3 + 1)).all fun t =>
    decide (1377800 * frontierUpper n t ≤ 114743 * n * n)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem frontier_window_exact :
    (List.range 8).all (fun i => frontierRow (1656 + i)) = true := by
  decide

theorem frontier_upper_for_order {n t : Nat}
    (hl : 1656 ≤ n) (hu : n ≤ 1663) (ht : t ≤ n / 3) :
    1377800 * frontierUpper n t ≤ 114743 * n * n := by
  have hi : n - 1656 ∈ List.range 8 := List.mem_range.mpr (by omega)
  have hn := (List.all_eq_true.mp frontier_window_exact) (n - 1656) hi
  rw [show 1656 + (n - 1656) = n by omega] at hn
  have ht' : t ∈ List.range (n / 3 + 1) := List.mem_range.mpr (by omega)
  have h := (List.all_eq_true.mp hn) t ht'
  exact of_decide_eq_true h

/-- The explicit frontier applies once the path-and-clique decomposition
provides its cut, packing and missing-pair bounds. -/
theorem density_frontier_of_path_bounds {n t r c e α m : Nat}
    (hl : 1656 ≤ n) (hu : n ≤ 1663) (ht : 3 * t ≤ n)
    (hclasses : n - 3 * t = 0 ∨ 1 ≤ c)
    (hcut : 4 * r + 2 + 2 * t + m ≤ e)
    (hextension : e + α ≤ n * (n + 1) / 4 + r)
    (hαm : 1 ≤ α + m) (hcliques : n - 3 * t + c ≤ 2 * (α + m))
    (hcauchy : (n - 3 * t) * (n - 3 * t) ≤ c * (6 * r + 3 * (n - 3 * t)))
    (hcount : n * (n - 1) / 2 / 2 + 1 + r ≤ e)
    (hmissing : e ≤ 3 * r + ((n - 3 * t) + n * (n - 1) / 2 -
      (n - 3 * t) * (n - 3 * t - 1) / 2 - t)) :
    1377800 * r ≤ 114743 * n * n := by
  have hceil : ceilDiv (n - 3 * t + c) 2 ≤ α + m :=
    ceilDiv_le_of_le_mul (by decide) (by omega)
  have hr := frontierUpper_sound n t r c hclasses (by omega) hcauchy (by omega)
  exact Nat.le_trans (Nat.mul_le_mul_left _ hr)
    (frontier_upper_for_order hl hu (by omega))

#print axioms frontier_window_exact
#print axioms frontier_upper_for_order
#print axioms frontierUpper_sound
#print axioms density_frontier_of_path_bounds

end TuzaSplit.ExplicitBound
