module

public import WeakTriangleCounting
public import Mathlib.Tactic.Positivity

@[expose] public section


namespace TuzaSplit.Entropy59Pruning

open Finset

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

def edgeDensity (p : A → ℝ) (q : B → ℝ) (E : A → B → Bool) :=
  ∑ x, ∑ y, if E x y then p x*q y else 0

def triDensity (p : A → ℝ) (q : B → ℝ) (r : C → ℝ)
    (U : A → B → Bool) (V : B → C → Bool) (W : A → C → Bool) :=
  ∑ x, ∑ y, ∑ z, if U x y && V y z && W x z then p x*q y*r z else 0

noncomputable def keep (p : A → ℝ) (q : B → ℝ) (E : A → B → Bool) (δ : ℝ)
    (x : A) (y : B) : Bool := (E x y && decide (δ ≤ p x)) && decide (δ ≤ q y)

theorem edge_unit (p : A → ℝ) (q : B → ℝ) (E : A → B → Bool)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y) (p1 : ∑ x, p x = 1) (q1 : ∑ y, q y = 1) :
    0 ≤ edgeDensity p q E ∧ edgeDensity p q E ≤ 1 := by
  unfold edgeDensity
  constructor
  · exact sum_nonneg fun x _ => sum_nonneg fun y _ => by
      split <;> first | exact mul_nonneg (hp x) (hq y) | exact le_rfl
  · calc
      _ ≤ ∑ x, ∑ y, p x*q y := sum_le_sum fun x _ => sum_le_sum fun y _ => by
        split
        · exact le_rfl
        · exact mul_nonneg (hp x) (hq y)
      _ = _ := by simp [← mul_sum,q1,p1]

/-- Loss per pair of classes when all edges incident with a light vertex are removed.
Zero-weight vertices remain in their original part; no renormalisation is needed. -/
theorem prune_edge (p : A → ℝ) (q : B → ℝ) (E : A → B → Bool) (δ : ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y) (hd : 0 ≤ δ)
    (p1 : ∑ x, p x = 1) (q1 : ∑ y, q y = 1) :
    edgeDensity p q E - edgeDensity p q (keep p q E δ) ≤
      ((Fintype.card A : ℝ)+Fintype.card B)*δ := by
  unfold edgeDensity
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ x : A, ∑ y : B, (δ*q y+p x*δ) := by
      apply sum_le_sum
      intro x _
      rw [← sum_sub_distrib]
      apply sum_le_sum
      intro y _
      have hδq := mul_nonneg hd (hq y)
      have hpδ := mul_nonneg (hp x) hd
      by_cases h : E x y = true
      · by_cases hx : δ ≤ p x
        · by_cases hy : δ ≤ q y
          · simp [keep,h,hx,hy,add_nonneg hδq hpδ]
          · simp [keep,h,hx,hy]
            linarith only [hδq,mul_le_mul_of_nonneg_left (le_of_not_ge hy) (hp x)]
        · simp [keep,h,hx]
          linarith only [hpδ,mul_le_mul_of_nonneg_right (le_of_not_ge hx) (hq y)]
      · simp [keep,h,add_nonneg hδq hpδ]
    _ = _ := by
      simp only [sum_add_distrib, ← mul_sum,q1,mul_one,sum_const,nsmul_eq_mul,← sum_mul,p1,card_univ]
      ring

/-- Every retained triangle has weight at least δ³. -/
theorem prune_triangle_free (p : A → ℝ) (q : B → ℝ) (r : C → ℝ)
    (U : A → B → Bool) (V : B → C → Bool) (W : A → C → Bool) (δ : ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y) (hr : ∀ z, 0 ≤ r z) (hd : 0 ≤ δ)
    (hm : triDensity p q r U V W < δ^3) :
    ∀ x y z, ¬(keep p q U δ x y = true ∧ keep q r V δ y z = true ∧ keep p r W δ x z = true) := by
  classical
  rintro x y z ⟨h1,h2,h3⟩
  simp only [keep,Bool.and_eq_true,decide_eq_true_eq] at h1 h2 h3
  let m (i : A) (j : B) (k : C) := if U i j && V j k && W i k then p i*q j*r k else 0
  have nn (i j k) : 0 ≤ m i j k := by
    dsimp [m]
    split <;> first | exact mul_nonneg (mul_nonneg (hp _) (hq _)) (hr _) | exact le_rfl
  have upper : m x y z ≤ triDensity p q r U V W := calc
    _ ≤ ∑ k, m x y k := single_le_sum (fun k _ => nn x y k) (mem_univ z)
    _ ≤ ∑ j, ∑ k, m x j k := single_le_sum (fun j _ => sum_nonneg (fun k _ => nn x j k)) (mem_univ y)
    _ ≤ _ := single_le_sum (fun i _ => sum_nonneg (fun j _ => sum_nonneg (fun k _ => nn i j k))) (mem_univ x)
  have low : δ^3 ≤ p x*q y*r z := by
    rw [pow_succ,sq]
    exact mul_le_mul (mul_le_mul h1.1.2 h1.2 hd (hp _)) h2.2 hd (mul_nonneg (hp _) (hq _))
  simp only [m,h1.1.1,h2.1.1,h3.1.1,Bool.and_self,ite_true] at upper
  exact (not_lt_of_ge (low.trans upper)) hm

/-- Three pair losses telescope without altering the weight vector. -/
theorem product_loss {a b c A' B' C' d : ℝ}
    (b0 : 0 ≤ b) (b1 : b ≤ 1)
    (c0 : 0 ≤ c) (c1 : c ≤ 1)
    (hA : 0 ≤ A') (hA1 : A' ≤ 1) (hB : 0 ≤ B') (hB1 : B' ≤ 1)
    (hd : 0 ≤ d) (ha : a-A' ≤ d) (hb : b-B' ≤ d) (hc : c-C' ≤ d) :
    a*b*c ≤ A'*B'*C'+3*d := by
  have one {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
       {e : ℝ} (he : e ≤ d) : e*(x*y) ≤ d := calc
    _ ≤ d*(x*y) := mul_le_mul_of_nonneg_right he (mul_nonneg hx hy)
    _ ≤ d*1 := mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_right hx' hy]) hd
    _ = _ := mul_one _
  linarith only [one b0 b1 c0 c1 ha,one hA hA1 c0 c1 hb,one hA hA1 hB hB1 hc]

#print axioms prune_triangle_free
#print axioms prune_edge
#print axioms product_loss

end TuzaSplit.Entropy59Pruning
