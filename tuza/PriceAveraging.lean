module

public import Mathlib.Tactic

@[expose] public section


namespace TuzaSplit.PriceAveraging

/- The edge price is w/(3*M). Sample the 2*M midpoints in [0,1/3].
The two strict cutoffs become the following inclusive integer tests. -/
def score (M j w : ℕ) : ℤ :=
  (if 2*w ≤ j then 1 else 0) - (if 3*M ≤ w+j then 1 else 0)

private theorem tail_count (a b : ℕ) :
    (∑ j ∈ Finset.range b, (if a ≤ j then 1 else 0 : ℤ)) = (↑(b-a) : ℤ) := by
  have h : (Finset.range b).filter (fun j => a ≤ j) = Finset.Ico a b := by
    ext j
    simp [and_comm]
  simp [Finset.sum_boole, h]

theorem edge_total (M w : ℕ) (hw : w ≤ 3*M) :
    (∑ j ∈ Finset.range (2*M), score M j w) =
      2*((M : ℤ)-w) + max 0 ((w : ℤ)-M) := by
  have he (j : ℕ) : 3*M ≤ w+j ↔ 3*M-w ≤ j := by omega
  simp only [score, he, Finset.sum_sub_distrib, tail_count]
  omega

/-- Two marked edges of a triangle force deletion of its third edge. -/
theorem two_marks (M j x y z : ℕ) (hprice : 3*M ≤ x+y+z)
    (hx : 2*x ≤ j) (hy : 2*y ≤ j) : 3*M ≤ z+j := by omega

/-- A marked edge survives the deletion at the same midpoint. -/
theorem mark_survives (M j w : ℕ) (hj : j < 2*M) (hw : 2*w ≤ j) :
    ¬ 3*M ≤ w+j := by omega

/-- Exact summation of the cut inequalities obtained from Norin–Sun
at the different thresholds. No common optimizing cut is assumed. -/
theorem price_bound {α : Type*} (E : Finset α) (w : α → ℕ) (M : ℕ) (b n : ℤ)
    (hw : ∀ e ∈ E, w e ≤ 3*M)
    (hcut : ∀ j ∈ Finset.range (2*M),
      4*b - n^2 + 4 * (∑ e ∈ E, score M j (w e)) ≤ 0) :
    (2*(M : ℤ))*(4*b - n^2) +
      4*(∑ e ∈ E, (2*((M : ℤ)-w e) + max 0 ((w e : ℤ)-M))) ≤ 0 := by
  have H := Finset.sum_nonpos hcut
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm] at H
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul,
    Nat.cast_ofNat, Finset.sum_congr rfl (fun e he => edge_total M (w e) (hw e he))] using H

#print axioms price_bound
#print axioms two_marks
#print axioms mark_survives

end TuzaSplit.PriceAveraging
