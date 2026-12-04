module

public import Entropy59Charging

@[expose] public section


namespace TuzaSplit.Entropy93

set_option exponentiation.threshold 1024

/-- A one-step existence statement on a type of admissible partitions
suffices. The path and the 54 size budgets are constructed together. -/
theorem exclude_by_one_step {S : Type*} (size : S → ℕ) (φ : S → ℝ)
    (n : ℕ) (hn : twr 59 ≤ n) (p : ℝ) (hp : 0 < p)
    (start : S) (hk : size start ≤ 2^102) (hφ : -3*p*(249/10) < φ start)
    (hz : ∀ x, φ x ≤ 0)
    (next : ∀ x, (2:ℕ)^600*2^369*(size x)^3 ≤ n →
      ∃ y, size y ≤ 2^(2^742*(size x)^2) ∧
        (1385/1000)*(1-3/10^6)*p ≤ φ y-φ x) : False := by
  classical
  let fits (x : S) := (2:ℕ)^600*2^369*(size x)^3 ≤ n
  let move (x : S) := if h : fits x then (next x h).choose else x
  let path : ℕ → S := Nat.rec start (fun _ x => move x)
  have step (x : S) : size (move x) ≤ 2^(2^742*(size x)^2) := by
    by_cases h : fits x
    · simpa [move,h] using (next x h).choose_spec.1
    · simp only [move,h,dite_false]
      apply Nat.lt_two_pow_self.le.trans
      apply Nat.pow_le_pow_right (by decide : 0 < 2)
      calc
        size x ≤ (size x)^2 := by
          rcases Nat.eq_zero_or_pos (size x) with z | pos
          · simp [z]
          · simpa only [sq] using Nat.le_mul_of_pos_right (size x) pos
        _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)
  apply exclude_54_refinements n hn (fun i => size (path i)) hk (fun i => step (path i))
    p hp (fun i => φ (path i)) hφ (hz _)
  intro i _ hi
  change _ ≤ φ (move (path i)) - φ (path i)
  simpa [move,show fits (path i) from hi] using (next (path i) hi).choose_spec.2

#print axioms exclude_by_one_step

end TuzaSplit.Entropy93
