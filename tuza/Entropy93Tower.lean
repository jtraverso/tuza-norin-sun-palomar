module

public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section


namespace TuzaSplit.Entropy93

private noncomputable def freeze (x : ℕ) : ℕ :=
  Classical.choose (show ∃ y, y = x from ⟨x,rfl⟩)

private theorem freeze_eq (x : ℕ) : freeze x = x :=
  Classical.choose_spec (show ∃ y, y = x from ⟨x,rfl⟩)

noncomputable def twr : ℕ → ℕ
  | 0 => 1
  | n+1 => freeze (2 ^ twr n)

theorem twr_step (n : ℕ) : twr (n+1) = 2 ^ twr n := freeze_eq _
private theorem tower_four : twr 4 = 65536 := by simp [twr, freeze_eq]
private theorem tower_two : twr 2 = 4 := by simp [twr, freeze_eq]

attribute [irreducible] twr

theorem twr_mono : Monotone twr := by
  apply monotone_nat_of_le_succ
  intro n
  rw [twr_step]
  exact Nat.lt_two_pow_self.le

private theorem square_le_two_pow {k : ℕ} (hk : 4 ≤ k) : k^2 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ 2]
    have h : (k+1)^2 ≤ 2*(k^2) := by
      nlinarith [Nat.mul_le_mul_left k hk]
    exact h.trans (by simpa only [Nat.mul_comm (2 : ℕ) (k^2)] using Nat.mul_le_mul_right 2 ih)

/-- A fourth-power invariant controls the partition size without evaluating a tower. -/
theorem partition_budget (k : ℕ → ℕ) (seed G : ℕ)
    (h0 : (k 0)^4 ≤ twr seed) (hg : (4*G)^2 ≤ twr seed)
    (hstep : ∀ i, k (i+1) ≤ 2 ^ (G * (k i)^2)) :
    ∀ i, (k i)^4 ≤ twr (i+seed) := by
  intro i
  induction i with
  | zero => simpa only [zero_add] using h0
  | succ i ih =>
    have hc : (4*G)^2 ≤ twr (i+seed) := hg.trans (twr_mono (by omega))
    have hexp : 4 * (G * (k i)^2) ≤ twr (i+seed) := by
      have hpow : (4 * (G * (k i)^2))^2 ≤ (twr (i+seed))^2 := by
        rw [show (4 * (G * (k i)^2))^2 = (4*G)^2*(k i)^4 by ring, pow_two (twr (i+seed))]
        exact Nat.mul_le_mul hc ih
      exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _) hpow
    have hind : i.succ+seed = (i+seed)+1 := by omega
    calc
      _ ≤ (2 ^ (G * (k i)^2))^4 := Nat.pow_le_pow_left (hstep i) _
      _ = 2 ^ (4 * (G * (k i)^2)) := by rw [← pow_mul, Nat.mul_comm _ 4]
      _ ≤ 2 ^ twr (i+seed) := Nat.pow_le_pow_right (by decide) hexp
      _ = twr (i.succ+seed) := by rw [hind, twr_step]

/-- The same original-order threshold includes the triangle-count prefactor. -/
theorem count_budget_of_seed (k : ℕ → ℕ) (seed G C rounds : ℕ)
    (hseed : 2 ≤ seed) (h0 : (k 0)^4 ≤ twr seed) (hg : (4*G)^2 ≤ twr seed)
    (hC : C ≤ twr seed) (hstep : ∀ i, k (i+1) ≤ 2 ^ (G * (k i)^2))
    (i : ℕ) (hi : i < rounds) :
    C*(k i)^3 ≤ twr (rounds+seed) := by
  have hki : (k i)^3 ≤ twr (i+seed) := by
    by_cases hz : k i = 0
    · simp [hz]
    exact (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hz) (by decide : 3 ≤ 4)).trans
      (partition_budget k seed G h0 hg hstep i)
  have hsmall : 4 ≤ twr (i+seed) := by
    rw [← tower_two]
    exact twr_mono (by omega)
  calc
    _ ≤ (twr (i+seed))^2 := by
      rw [pow_two]
      exact Nat.mul_le_mul (hC.trans (twr_mono (by omega))) hki
    _ ≤ 2 ^ twr (i+seed) := square_le_two_pow hsmall
    _ = twr ((i+seed)+1) := (twr_step _).symm
    _ ≤ _ := twr_mono (by omega)

private noncomputable def seedExponent : ℕ := freeze (2 ^ 240)
private theorem seedExponent_def : seedExponent = 2 ^ 240 := freeze_eq _
noncomputable def complexity : ℕ := freeze (2 ^ seedExponent)
private theorem complexity_def : complexity = 2 ^ seedExponent := freeze_eq _

attribute [irreducible] complexity

set_option exponentiation.threshold 65536 in
private theorem power_five {q : ℕ} (hq : q ≤ 65536) : 2^q ≤ twr 5 := by
  have he : twr 5 = 2 ^ 65536 := by
    change twr (4+1) = 2 ^ 65536
    rw [twr_step, tower_four]
  exact he.symm ▸ Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hq

private theorem power_seed {q : ℕ} (hq : q ≤ 954+2^241) : 2^q ≤ twr 6 := by
  have hexp : 954+2^241 ≤ twr 5 := by
    calc
      _ ≤ (2 : ℕ)^242 := by decide
      _ ≤ twr 5 := power_five (by decide)
  calc
    _ ≤ 2^twr 5 := Nat.pow_le_pow_right (by decide) (hq.trans hexp)
    _ = twr 6 := (twr_step 5).symm

set_option exponentiation.threshold 960 in
theorem count_budget (k : ℕ → ℕ) (h0 : k 0 ≤ 2^132)
    (hstep : ∀ i, k (i+1) ≤ 2 ^ (8 * complexity * (k i)^2))
    (i : ℕ) (hi : i < 87) :
    (2 : ℕ)^600 * (2^354 * complexity^2) * (k i)^3 ≤ twr 93 := by
  have hA : complexity^2 = 2 ^ (seedExponent*2) := by
    rw [complexity_def, ← pow_mul]
  have hExp : seedExponent*2 = (2 : ℕ)^241 := by rw [seedExponent_def]; decide
  have hbase : (k 0)^4 ≤ twr 6 := by
    have h := Nat.pow_le_pow_left h0 4
    rw [← pow_mul] at h
    exact h.trans (power_seed (by decide : 132*4 ≤ 954+2^241))
  have hG : (4*(8*complexity))^2 ≤ twr 6 := by
    rw [show (4*(8*complexity))^2 = 2^10 * complexity^2 by ring, hA, ← pow_add]
    exact power_seed (by rw [hExp]; decide)
  have hC : (2:ℕ)^600 * (2^354 * complexity^2) ≤ twr 6 := by
    rw [hA, ← pow_add, ← pow_add]
    exact power_seed (by rw [hExp]; decide)
  exact count_budget_of_seed k 6 (8*complexity) _ 87 (by decide) hbase hG hC hstep i hi

set_option exponentiation.threshold 1500 in
theorem count_budget_59 (k : ℕ → ℕ) (h0 : k 0 ≤ 2^102)
    (hstep : ∀ i, k (i+1) ≤ 2 ^ (2^742 * (k i)^2))
    (i : ℕ) (hi : i < 54) :
    (2 : ℕ)^600 * 2^369 * (k i)^3 ≤ twr 59 := by
  have hbase : (k 0)^4 ≤ twr 5 := by
    have h := Nat.pow_le_pow_left h0 4
    rw [← pow_mul] at h
    exact h.trans (power_five (by decide))
  have hG : (4 * 2^742)^2 ≤ twr 5 := by
    have he : (4 * 2^742 : ℕ)^2 = 2^1488 := by decide
    rw [he]
    exact power_five (by decide)
  have hC : (2:ℕ)^600*2^369 ≤ twr 5 := by
    rw [← pow_add]
    exact power_five (by decide)
  exact count_budget_of_seed k 5 (2^742) _ 54 (by decide) hbase hG hC hstep i hi

#print axioms count_budget
#print axioms count_budget_59

end TuzaSplit.Entropy93
