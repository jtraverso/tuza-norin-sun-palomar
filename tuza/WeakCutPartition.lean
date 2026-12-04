module

public import WeakTriangleCounting
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

@[expose] public section


/-! A common weak partition on the vertices incident with a finite family of
weighted ordered pairs. Rectangles may be restricted to a single pair of parts.
All errors and square losses here are unnormalised. -/

namespace TuzaSplit.WeakCutPartition

open Finset

variable {Ω V I : Type*} [Fintype Ω]

noncomputable def fiber (l : Ω → I) (i : I) : Finset Ω := by
  classical exact univ.filter (fun x => l x = i)

noncomputable def mean (W : Ω → ℝ) (l : Ω → I) (i : I) : ℝ :=
  (∑ x ∈ fiber l i, W x) / (fiber l i).card

theorem mean_mem_unit (W : Ω → ℝ) (l : Ω → I) (i : I)
    (h0 : ∀ x, 0 ≤ W x) (h1 : ∀ x, W x ≤ 1) :
    0 ≤ mean W l i ∧ mean W l i ≤ 1 := by
  classical
  unfold mean
  refine ⟨div_nonneg (sum_nonneg (fun x _ => h0 x)) (Nat.cast_nonneg _), ?_⟩
  by_cases h : (fiber l i).card = 0
  · simp [h]
  · apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h) : 0 < ((fiber l i).card : ℝ))).mpr
    simpa using (sum_le_sum (fun x (_ : x ∈ fiber l i) => h1 x))

private theorem cell_centered (W : Ω → ℝ) (l : Ω → I) (i : I) :
    (∑ x ∈ fiber l i, (W x - mean W l i)) = 0 := by
  classical
  by_cases h : (fiber l i).card = 0
  · simp [card_eq_zero.mp h]
  · rw [sum_sub_distrib]
    simp only [sum_const, nsmul_eq_mul, mean]
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr h), sub_self]

/-- Least-squares optimality on each cell, including empty cells. -/
theorem least_squares [Fintype I] (W : Ω → ℝ) (l : Ω → I) (v : I → ℝ) :
    (∑ x, (W x - mean W l (l x))^2) ≤ ∑ x, (W x-v (l x))^2 := by
  classical
  have onCell (i : I) :
      (∑ x ∈ fiber l i, (W x - mean W l i)^2) ≤ ∑ x ∈ fiber l i, (W x-v i)^2 := by
    have heq (x : Ω) : (W x - v i)^2 =
        (W x - mean W l i)^2 + (W x - mean W l i)*(2*(mean W l i-v i)) +
        (mean W l i-v i)^2 := by ring
    simp_rw [heq]
    rw [sum_add_distrib, sum_add_distrib, ← sum_mul, cell_centered]
    simp only [zero_mul, add_zero, le_add_iff_nonneg_right]
    exact sum_nonneg fun _ _ => sq_nonneg _
  have group (v' : I → ℝ) : (∑ i, ∑ x ∈ fiber l i, (W x - v' i)^2) =
      ∑ x, (W x-v' (l x))^2 := by
    calc
      _ = ∑ i, ∑ x ∈ fiber l i, (W x-v' (l x))^2 := by
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro x hx
        rw [(mem_filter.mp hx).2]
      _ = _ := by
        unfold fiber
        exact sum_fiberwise_of_maps_to (fun x _ => mem_univ (l x)) _
  rw [← group (mean W l), ← group v]
  exact sum_le_sum fun i _ => onCell i

private theorem shift_gain [DecidableEq Ω] (D : Ω → ℝ) (R : Finset Ω) (δ κ m : ℝ)
    (hδ : δ^2 = κ^2) (hcard : (R.card : ℝ) ≤ m)
    (hw : κ^2*m < δ * (∑ x ∈ R, D x)) :
    (∑ x, (D x - (if x ∈ R then δ else 0))^2) <
      (∑ x, (D x)^2) - κ^2*m := by
  classical
  have id (x : Ω) : (D x - (if x ∈ R then δ else 0))^2 =
      (D x)^2 + (if x ∈ R then (δ^2 - 2*δ*D x) else 0) := by
    split <;> ring
  simp_rw [id]
  rw [sum_add_distrib, ← sum_filter]
  have hf : univ.filter (fun x => x ∈ R) = R := by ext; simp
  rw [hf, sum_sub_distrib, ← mul_sum, hδ]
  simp only [sum_const, nsmul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_right hcard (sq_nonneg κ)]

abbrev Label (t : ℕ) := Fin t → Bool × Bool

def key (zone : Ω → Fin 3) {t : ℕ} (a b : Ω → V) (l : V → Label t) (x : Ω) := (zone x, l (a x), l (b x))

noncomputable def rectangle (a b : Ω → V) (S T : Finset V) : Finset Ω := by
  classical exact univ.filter fun x => a x ∈ S ∧ b x ∈ T

noncomputable def loss (zone : Ω → Fin 3) {t : ℕ} (W : Ω → ℝ) (a b : Ω → V) (l : V → Label t) :=
  ∑ x, (W x - mean W (key zone a b l) (key zone a b l x))^2

def Regular (zone : Ω → Fin 3) {t : ℕ} (W : Ω → ℝ) (a b : Ω → V) (l : V → Label t) (κ m : ℝ) : Prop :=
  ∀ S T : Finset V, ((rectangle a b S T).card : ℝ) ≤ m →
    |∑ x ∈ rectangle a b S T, (W x - mean W (key zone a b l) (key zone a b l x))| ≤ κ*m

private theorem refine_once (zone : Ω → Fin 3) {t : ℕ} (W : Ω → ℝ) (a b : Ω → V)
    (l : V → Label t) (κ m : ℝ) (hκ : 0 < κ) (h : ¬ Regular zone W a b l κ m) :
    ∃ l' : V → Label (t+1), loss zone W a b l' < loss zone W a b l - κ^2*m := by
  classical
  unfold Regular at h
  push Not at h
  obtain ⟨S,T,hcap,hw⟩ := h
  let R := rectangle a b S T
  let D := fun x => W x - mean W (key zone a b l) (key zone a b l x)
  let w := ∑ x ∈ R, D x
  change κ*m < |w| at hw
  let δ := if 0 ≤ w then κ else -κ
  have hd : δ^2 = κ^2 := by dsimp [δ]; split <;> ring
  have hδw : δ*w = κ*|w| := by
    dsimp [δ]
    split <;> rename_i he
    · rw [abs_of_nonneg he]
    · rw [abs_of_neg (lt_of_not_ge he), neg_mul, mul_neg]
  have gain := shift_gain D R δ κ m hd hcap (by
    change κ^2*m < δ*w
    rw [hδw]
    nlinarith [mul_lt_mul_of_pos_left hw hκ])
  let next : V → Label (t+1) := fun v => Fin.cons (decide (v ∈ S), decide (v ∈ T)) (l v)
  let candidate (z : Fin 3 × Label (t+1) × Label (t+1)) :=
    mean W (key zone a b l) (z.1, Fin.tail z.2.1, Fin.tail z.2.2) +
      if (z.2.1 0).1 = true ∧ (z.2.2 0).2 = true then δ else 0
  have hc (x : Ω) : W x - candidate (key zone a b next x) =
      D x - (if x ∈ R then δ else 0) := by
    simp [candidate, key, next, R, rectangle, D, sub_add_eq_sub_sub]
  refine ⟨next, (least_squares W (key zone a b next) candidate).trans_lt ?_⟩
  simpa only [hc, loss, D] using gain

/-- A single vertex partition controls every admissible rectangle. Each
iteration adds two bits per vertex, hence at most four subcells per old cell. -/
theorem exists_weak_partition (zone : Ω → Fin 3) (W : Ω → ℝ) (a b : Ω → V) (κ m : ℝ)
    (hκ : 0 < κ) (hm : 0 < m) (h0 : ∀ x, 0 ≤ W x) (h1 : ∀ x, W x ≤ 1)
    (rounds : ℕ) (hbudget : (Fintype.card Ω : ℝ) ≤ rounds * (κ^2*m)) :
    ∃ t ≤ rounds, ∃ l : V → Label t, Regular zone W a b l κ m := by
  classical
  have pos : 0 < κ^2*m := by positivity
  have go (fuel : ℕ) : ∀ (t : ℕ) (l : V → Label t),
      loss zone W a b l < (fuel+1 : ℝ)*(κ^2*m) →
      ∃ j ≤ t+fuel, ∃ l' : V → Label j, Regular zone W a b l' κ m := by
    induction fuel with
    | zero =>
      intro t l h
      refine ⟨t, by omega, l, ?_⟩
      by_contra hn
      obtain ⟨l',hh⟩ := refine_once zone W a b l κ m hκ hn
      have hz : 0 ≤ loss zone W a b l' := sum_nonneg fun _ _ => sq_nonneg _
      norm_num at h
      linarith
    | succ fuel ih =>
      intro t l h
      by_cases ht : Regular zone W a b l κ m
      · exact ⟨t, by omega, l, ht⟩
      obtain ⟨l',hh⟩ := refine_once zone W a b l κ m hκ ht
      push_cast at h
      obtain ⟨j,hj,hj'⟩ := ih (t+1) l' (by linarith)
      exact ⟨j, by omega, hj'⟩
  let initial : V → Label 0 := fun _ => Fin.elim0
  have bound : loss zone W a b initial ≤ Fintype.card Ω := calc
    _ ≤ ∑ x, (W x-(0 : ℝ))^2 := least_squares W (key zone a b initial) (fun _ => 0)
    _ ≤ ∑ _ : Ω, (1 : ℝ) := sum_le_sum fun x _ => by
      simp only [sub_zero]
      nlinarith [mul_nonneg (h0 x) (sub_nonneg.mpr (h1 x))]
    _ = _ := by simp
  simpa using go rounds 0 initial (by nlinarith)

#print axioms exists_weak_partition

end TuzaSplit.WeakCutPartition
