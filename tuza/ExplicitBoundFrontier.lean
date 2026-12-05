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

#print axioms frontier_window_exact
#print axioms frontier_upper_for_order

end TuzaSplit.ExplicitBound
