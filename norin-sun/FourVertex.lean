module

public import MarkedCount
public import Mathlib.Data.Fintype.Perm

public section
namespace MarkedCut

open Finset

abbrev Shade := Fin 3
abbrev Matrix := Fin 4 → Fin 4 → Shade

@[expose] def mark (z : Shade) : ℤ := if z = 2 then 1 else 0
@[expose] def ordinary (z : Shade) : ℤ := if z = 1 then 1 else 0
@[expose] def absent (z : Shade) : ℤ := if z = 0 then 1 else 0

private def allowed (a b c : Shade) : Prop :=
  (a = 2 → b = 2 → c = 0) ∧ (a = 2 → c = 2 → b = 0) ∧ (b = 2 → c = 2 → a = 0)

private instance (a b c : Shade) : Decidable (allowed a b c) := by
  unfold allowed
  infer_instance

private def matrix (a b c d e f : Shade) : Matrix := fun i j =>
  let lo := min i j
  let hi := max i j
  if lo = hi then 0
  else if lo = 0 then (if hi = 1 then a else if hi = 2 then b else c)
  else if lo = 1 then (if hi = 2 then d else e)
  else f

/-- The two sides of (10) after clearing its factor of one half and moving
all terms to the left. The 4-cycle count is included in `walk`. -/
@[expose] def discrepancy (m : Matrix) : ℤ :=
  let s := fun i j => mark (m i j)
  let c := fun i j => ordinary (m i j)
  let n := fun i j => absent (m i j)
  let nearW := s 0 2 + s 1 2
  let outsideX := 1 - s 0 3 - s 1 3
  let walk := s 0 1 * s 1 2 * s 2 3
  let path := walk * (1 - s 3 0)
  let star := s 0 1 * s 0 2 * s 0 3
  let fork := (1 - s 0 1) * s 0 2 * s 0 3 * n 1 2 * n 1 3
  let r := s 0 1 * s 0 2 * n 2 3 * c 1 3
  s 0 1 * (2 * c 2 3 * nearW * outsideX + (1 - nearW) * outsideX) -
    s 0 1 + 2 * (2 * path + walk + star + 2 * fork + 2 * r)

private def orbit (weight : Matrix → ℤ) (m : Matrix) : ℤ :=
  ∑ p : Equiv.Perm (Fin 4), weight (fun i j => m (p i) (p j))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
private theorem orbit_certificate :
    ∀ a b c d e f : Shade, allowed a b d → allowed a c e →
      allowed b c f → allowed d e f → orbit discrepancy (matrix a b c d e f) = 0 := by
  decide

private theorem orbit_eq_zero (weight : Matrix → ℤ)
    (cert : ∀ a b c d e f : Shade, allowed a b d → allowed a c e →
      allowed b c f → allowed d e f → orbit weight (matrix a b c d e f) = 0)
    (m : Matrix) (hs : ∀ i j, m i j = m j i)
    (hd : ∀ i, m i i = 0) (h : ∀ i j k, m i j = 2 → m i k = 2 → m j k = 0) :
    orbit weight m = 0 := by
  have hm : m = matrix (m 0 1) (m 0 2) (m 0 3) (m 1 2) (m 1 3) (m 2 3) := by
    funext i j
    fin_cases i <;> fin_cases j <;>
      first | exact hd _ | rfl | exact hs _ _
  rw [hm]
  apply cert <;> refine ⟨h _ _ _, ?_, ?_⟩
  all_goals first
    | exact fun ha hb => (h _ _ _ (by rw [hs]; exact ha) hb)
    | exact fun ha hb => (h _ _ _ (by rw [hs]; exact ha) (by rw [hs]; exact hb))

@[expose] def shade {V : Type*} (G S : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel S.Adj] (x y : V) : Shade :=
  if S.Adj x y then 2 else if G.Adj x y then 1 else 0

private theorem sum_eq_zero_of_orbit {V : Type*} [Fintype V]
    (weight : Matrix → ℤ)
    (cert : ∀ a b c d e f : Shade, allowed a b d → allowed a c e →
      allowed b c f → allowed d e f → orbit weight (matrix a b c d e f) = 0)
    (G S : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel S.Adj] (h : IndependentMarks G S) :
    (∑ x : Fin 4 → V, weight (fun i j => shade G S (x i) (x j))) = 0 := by
  classical
  let M (x : Fin 4 → V) : Matrix := fun i j => shade G S (x i) (x j)
  have local_zero (x : Fin 4 → V) : orbit weight (M x) = 0 := by
    apply orbit_eq_zero weight cert
    · intro i j
      simp only [M, shade]
      simp only [S.adj_comm (x i) (x j), G.adj_comm (x i) (x j)]
    · intro i
      simp [M, shade]
    · intro i j k hij hik
      have a : S.Adj (x i) (x j) := by
        by_contra hn
        by_cases hg : G.Adj (x i) (x j) <;> simp [M, shade, hn, hg] at hij
      have b : S.Adj (x i) (x k) := by
        by_contra hn
        by_cases hg : G.Adj (x i) (x k) <;> simp [M, shade, hn, hg] at hik
      have ng := h.2 a b
      have ns : ¬ S.Adj (x j) (x k) := fun hc => ng (h.1 hc)
      simp [M, shade, ng, ns]
  have same (p : Equiv.Perm (Fin 4)) :
      (∑ x : Fin 4 → V, weight (fun i j => M x (p i) (p j))) =
        ∑ x : Fin 4 → V, weight (M x) := by
    let e : (Fin 4 → V) ≃ (Fin 4 → V) :=
      ⟨fun x i => x (p i), fun x i => x (p.symm i),
        fun x => funext fun i => by simp, fun x => funext fun i => by simp⟩
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  have hsum : (∑ x : Fin 4 → V, orbit weight (M x)) = 0 := by simp [local_zero]
  unfold orbit at hsum
  rw [sum_comm] at hsum
  simp only [same, sum_const, nsmul_eq_mul] at hsum
  rcases mul_eq_zero.mp hsum with hzero | hzero
  · exact False.elim (by exact (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hzero)
  · exact hzero

/-- The ordered four-vertex identity of Norin–Sun, with twice the discrepancy
summed over all tuples. Tuples with repeated vertices are included. -/
theorem four_vertex_identity {V : Type*} [Fintype V] (G S : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel S.Adj] (h : IndependentMarks G S) :
    (∑ x : Fin 4 → V, discrepancy (fun i j => shade G S (x i) (x j))) = 0 :=
  sum_eq_zero_of_orbit discrepancy orbit_certificate G S h

#print axioms four_vertex_identity

/-- The second integrand of §2.2, with the factor of one half cleared. -/
@[expose] def pivotTerm (m : Matrix) : ℤ :=
  let s := fun i j => mark (m i j)
  let c := fun i j => ordinary (m i j)
  let inside := s 0 2 + s 1 2
  let outside := 1 - s 0 3 - s 1 3
  s 0 1 * (2 * (3 * s 2 3 + c 2 3) * inside * outside +
    (1 - inside) * outside + 4 * s 2 3 * s 0 2 * s 1 3)

/-- The signed configuration excess on the right side of (25), retaining
the nonpositive contribution from the configurations R. -/
@[expose] def pivotExcess (m : Matrix) : ℤ :=
  let s := fun i j => mark (m i j)
  let n := fun i j => absent (m i j)
  let c := fun i j => ordinary (m i j)
  let walk := s 0 1 * s 1 2 * s 2 3
  let path := walk * (1 - s 3 0)
  let star := s 0 1 * s 0 2 * s 0 3
  let fork := (1 - s 0 1) * s 0 2 * s 0 3 * n 1 2 * n 1 3
  let r := s 0 1 * s 0 2 * n 2 3 * c 1 3
  2 * (walk - star + 2 * (path - fork) - 2 * r)

private def pivotDiscrepancy (m : Matrix) : ℤ :=
  pivotTerm m - mark (m 0 1) - pivotExcess m

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
private theorem pivot_certificate :
    ∀ a b c d e f : Shade, allowed a b d → allowed a c e →
      allowed b c f → allowed d e f → orbit pivotDiscrepancy (matrix a b c d e f) = 0 := by
  decide

/-- Exact pivot balance before applying the two inequalities of Lemma 6. -/
theorem pivot_balance {V : Type*} [Fintype V] (G S : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel S.Adj] (h : IndependentMarks G S) :
    (∑ x : Fin 4 → V, pivotTerm (fun i j => shade G S (x i) (x j))) =
      (∑ x : Fin 4 → V, mark (shade G S (x 0) (x 1))) +
      ∑ x : Fin 4 → V, pivotExcess (fun i j => shade G S (x i) (x j)) := by
  classical
  have hz := sum_eq_zero_of_orbit pivotDiscrepancy pivot_certificate G S h
  simp only [pivotDiscrepancy, sum_sub_distrib] at hz
  omega

#print axioms pivot_balance

end MarkedCut
