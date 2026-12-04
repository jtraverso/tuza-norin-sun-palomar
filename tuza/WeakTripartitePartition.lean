module

public import WeakCutPartition

@[expose] public section


namespace TuzaSplit.WeakCutPartition

open Finset

variable {A : Type*} [Fintype A]

abbrev Sites (A : Type*) := Fin 3 × A × A

def first (e : Sites A) : Fin 3 × A := (e.1, e.2.1)
def second (e : Sites A) : Fin 3 × A := (e.1+1, e.2.2)

private theorem block_rectangle (j : Fin 3) (S T : Finset A) :
    rectangle first second (({j} : Finset (Fin 3)) ×ˢ S)
      (({j+1} : Finset (Fin 3)) ×ˢ T) = ({j} : Finset (Fin 3)) ×ˢ (S ×ˢ T) := by
  classical
  apply Finset.ext
  rintro ⟨i,x,y⟩
  simp only [rectangle, mem_filter, mem_univ, true_and, mem_product,
    first, second, mem_singleton]
  constructor
  · rintro ⟨⟨rfl,hx⟩,_,hy⟩
    exact ⟨rfl,hx,hy⟩
  · rintro ⟨rfl,hx,hy⟩
    exact ⟨⟨rfl,hx⟩,rfl,hy⟩

noncomputable def blockValue {t : ℕ} (W : Sites A → ℝ) (l : Fin 3 × A → Label t)
    (e : Sites A) : ℝ :=
  mean W (key Prod.fst first second l) (key Prod.fst first second l e)

/-- Common weak approximation to all three pair matrices on three equal-sized
parts. Pair number j is oriented from j to j+1 modulo 3. -/
theorem three_pair_partition [Nonempty A] (W : Sites A → ℝ) (κ : ℝ) (hκ : 0 < κ)
    (h0 : ∀ e, 0 ≤ W e) (h1 : ∀ e, W e ≤ 1) (rounds : ℕ)
    (hr : 3 ≤ (rounds : ℝ)*κ^2) :
    ∃ t ≤ rounds, ∃ l : Fin 3 × A → Label t,
      (∀ e, 0 ≤ blockValue W l e ∧ blockValue W l e ≤ 1) ∧
      ∀ (j : Fin 3) (S T : Finset A),
        |∑ x ∈ S, ∑ y ∈ T, (W (j,x,y)-blockValue W l (j,x,y))| ≤
          κ * (Fintype.card A : ℝ)^2 := by
  classical
  let m : ℝ := (Fintype.card A : ℝ)^2
  have hm : 0 < m := by dsimp [m]; positivity
  have hb : (Fintype.card (Sites A) : ℝ) ≤ rounds * (κ^2*m) := by
    simp only [Sites, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
    dsimp [m]
    nlinarith only [mul_le_mul_of_nonneg_right hr hm.le]
  obtain ⟨t,ht,l,hl⟩ := exists_weak_partition Prod.fst W first second κ m hκ hm h0 h1 rounds hb
  refine ⟨t,ht,l,fun e => mean_mem_unit W _ _ h0 h1, ?_⟩
  intro j S T
  have cap : ((({j} : Finset (Fin 3)) ×ˢ (S ×ˢ T)).card : ℝ) ≤ m := by
    simp only [card_product,card_singleton,one_mul]
    dsimp [m]
    rw [sq, ← Nat.cast_mul]
    exact_mod_cast Nat.mul_le_mul (card_le_univ S) (card_le_univ T)
  have h := hl (({j} : Finset (Fin 3)) ×ˢ S) (({j+1} : Finset (Fin 3)) ×ˢ T)
      (by rwa [block_rectangle])
  rw [block_rectangle] at h
  simpa only [sum_product, sum_singleton, blockValue] using h

#print axioms three_pair_partition

set_option exponentiation.threshold 1500 in
/-- The two bits per round still fit the stated global recurrence after taking
the common refinement over at most k² triples and re-equilibrating. -/
theorem common_refinement_size {k t : ℕ} (hk : 1 ≤ k) (ht : t ≤ 2^740) :
    k * (4^t)^(k^2) * 2^63 ≤ 2^(2^742*k^2) := by
  have hsmall : k+63 ≤ 64*k^2 := by nlinarith [Nat.mul_le_mul_left k hk]
  have hcoeff : 64+2*t ≤ 2^742 := by
    have hn : 64+2*(2^740 : ℕ) ≤ 2^742 := by decide
    omega
  calc
    _ ≤ 2^k * (4^t)^(k^2) * 2^63 := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)
    _ = 2^(k + (2*t)*k^2 + 63) := by
      rw [show (4 : ℕ) = 2^2 by decide,← pow_mul,← pow_mul,← pow_add,← pow_add]
      rw [Nat.mul_assoc]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by
      nlinarith only [hsmall, Nat.mul_le_mul_right (k^2) hcoeff])

#print axioms common_refinement_size

end TuzaSplit.WeakCutPartition
