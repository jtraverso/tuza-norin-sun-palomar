module

public import FourVertex
public import PivotCut

public section
namespace MarkedCut

open Finset

/-- Sum over four labeled positions, expressed as four successive ordinary sums. -/
theorem sum_quad {V A : Type*} [Fintype V] [AddCommMonoid A]
    (f : V → V → V → V → A) :
    (∑ t : Fin 4 → V, f (t 0) (t 1) (t 2) (t 3)) =
      ∑ u, ∑ v, ∑ w, ∑ x, f u v w x := by
  let e : (Fin 4 → V) ≃ (V × V × V × V) :=
    ⟨fun t => (t 0, t 1, t 2, t 3), fun p => ![p.1, p.2.1, p.2.2.1, p.2.2.2],
      fun t => funext fun i => by fin_cases i <;> rfl,
      fun p => by rcases p with ⟨u, v, w, x⟩; rfl⟩
  calc
    _ = ∑ p : V × V × V × V, f p.1 p.2.1 p.2.2.1 p.2.2.2 :=
      Fintype.sum_equiv e _ _ fun _ => rfl
    _ = _ := by simp only [Fintype.sum_prod_type]

/-- The signed pivot balance implies the average estimate as soon as the
three configuration contributions have their respective signs. -/
theorem pivot_average_of_excess {V : Type*} [Fintype V] (G S : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel S.Adj] (h : IndependentMarks G S)
    (hexcess : (∑ x : Fin 4 → V, pivotExcess (fun i j => shade G S (x i) (x j))) ≤ 0) :
    (∑ x : Fin 4 → V, pivotTerm (fun i j => shade G S (x i) (x j))) ≤
      ∑ x : Fin 4 → V, mark (shade G S (x 0) (x 1)) := by
  rw [pivot_balance G S h]
  omega

#print axioms sum_quad
#print axioms pivot_average_of_excess


private theorem sum_weight_walk {V : Type*} [Fintype V] (a : V → V → ℤ) :
    (∑ u, ∑ v, ∑ w, ∑ x, a u v * a v w * a w x) =
      ∑ v, ∑ w, (∑ u, a u v) * a v w * (∑ x, a w x) := by
  classical
  calc
    _ = ∑ v, ∑ w, ∑ u, ∑ x, a u v * a v w * a w x := by
      rw [sum_comm]
      exact sum_congr rfl fun v _ => sum_comm
    _ = _ := by simp only [← mul_sum, ← sum_mul]

private theorem sum_weight_star {V : Type*} [Fintype V] (a : V → V → ℤ) :
    (∑ u, ∑ v, ∑ w, ∑ x, a u v * a u w * a u x) =
      ∑ u, ∑ v, a u v * (∑ w, a u w)^2 := by
  classical
  simp only [← mul_sum]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  rw [← sum_mul, ← mul_sum, pow_two, mul_assoc]

private theorem mark_shade {V : Type*} (G S : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel S.Adj] (u v : V) :
    mark (shade G S u v) = if S.Adj u v then 1 else 0 := by
  by_cases h : S.Adj u v
  · simp [shade, mark, h]
  · by_cases h' : G.Adj u v <;> simp [shade, mark, h, h']

/-- Equation (8) in the ordered-tuple representation used by pivot balance. -/
theorem quad_walk_le_star {V : Type*} [Fintype V] (G S : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel S.Adj] :
    (∑ t : Fin 4 → V, mark (shade G S (t 0) (t 1)) *
      mark (shade G S (t 1) (t 2)) * mark (shade G S (t 2) (t 3))) ≤
    ∑ t : Fin 4 → V, mark (shade G S (t 0) (t 1)) *
      mark (shade G S (t 0) (t 2)) * mark (shade G S (t 0) (t 3)) := by
  classical
  let a := fun u v : V => mark (shade G S u v)
  change (∑ t : Fin 4 → V, a (t 0) (t 1) * a (t 1) (t 2) * a (t 2) (t 3)) ≤
    ∑ t : Fin 4 → V, a (t 0) (t 1) * a (t 0) (t 2) * a (t 0) (t 3)
  rw [sum_quad (fun u v w x => a u v * a v w * a w x),
    sum_quad (fun u v w x => a u v * a u w * a u x), sum_weight_walk, sum_weight_star]
  have row (u : V) : (∑ v, a u v) = (near S u).card := by
    simp [a, mark_shade, near]
    exact congrArg Finset.card (Finset.ext fun v => by simp)
  have col (v : V) : (∑ u, a u v) = (near S v).card := by
    rw [← row v]
    exact sum_congr rfl fun u _ => by
      simp only [a, mark_shade, S.adj_comm u v]
  simp only [row, col]
  have walk : (∑ u, ∑ v, (near S u).card * a u v * (near S v).card) =
      ↑(∑ u, ∑ v ∈ near S u, (near S u).card * (near S v).card) := by
    simp only [Nat.cast_sum, sum_filter, near]
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    by_cases he : S.Adj u v <;> simp [a, mark_shade, he]
  have star : (∑ u, ∑ v, a u v * (↑(near S u).card : ℤ)^2) =
      ↑(∑ u, ∑ _v ∈ near S u, (near S u).card^2) := by
    simp only [Nat.cast_sum, sum_filter, near]
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    by_cases he : S.Adj u v <;> simp [a, mark_shade, he]
  rw [walk, star]
  exact_mod_cast walks_le_stars S

#print axioms quad_walk_le_star


private theorem absent_shade {V : Type*} [Fintype V] (G S : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel S.Adj] (h : IndependentMarks G S) (u v : V) :
    absent (shade G S u v) = if G.Adj u v then 0 else 1 := by
  by_cases hs : S.Adj u v
  · simp [shade, absent, hs, h.1 hs]
  · by_cases hg : G.Adj u v <;> simp [shade, absent, hs, hg]

private theorem sum_pair_indicator {V : Type*} [Fintype V] (E : Finset (V × V))
    (p : V → V → Prop) [DecidableRel p]
    (he : ∀ v w, (v, w) ∈ E ↔ p v w) :
    (∑ v, ∑ w, if p v w then (1 : ℤ) else 0) = E.card := by
  classical
  have hf : (univ.filter (fun q : V × V => p q.1 q.2)) = E := by
    ext q
    simpa using (he q.1 q.2).symm
  calc
    _ = ∑ q : V × V, if p q.1 q.2 then (1 : ℤ) else 0 :=
      (Fintype.sum_prod_type (fun q : V × V => if p q.1 q.2 then (1 : ℤ) else 0)).symm
    _ = _ := by rw [sum_boole, hf]

private theorem sum_rotate {V A : Type*} [Fintype V] [AddCommMonoid A]
    (f : V → V → V → A) : (∑ v, ∑ w, ∑ x, f v w x) = ∑ x, ∑ v, ∑ w, f v w x := by
  calc
    _ = ∑ v, ∑ x, ∑ w, f v w x := sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_comm

/-- Equation (9) in the same ordered-tuple representation as the pivot formula. -/
private theorem quad_path_compare {V : Type*} [Fintype V] (G S : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel S.Adj] (rel : ℤ → ℤ → Prop) (h : IndependentMarks G S) :
    rel (∑ t : Fin 4 → V, mark (shade G S (t 0) (t 1)) *
      mark (shade G S (t 1) (t 2)) * mark (shade G S (t 2) (t 3)) *
      (1 - mark (shade G S (t 3) (t 0)))) (
    ∑ t : Fin 4 → V, (1 - mark (shade G S (t 0) (t 1))) *
      mark (shade G S (t 0) (t 2)) * mark (shade G S (t 0) (t 3)) *
      absent (shade G S (t 1) (t 2)) * absent (shade G S (t 1) (t 3))) ↔
      rel (↑(∑ u, ∑ v, if S.Adj u v then 0 else (middlePairs S u v).card))
          (↑(∑ u, ∑ v, if S.Adj u v then 0 else (candidates G S u v).card ^ 2)) := by
  classical
  let a := fun u v : V => mark (shade G S u v)
  let n := fun u v : V => absent (shade G S u v)
  change rel (∑ t : Fin 4 → V, a (t 0) (t 1) * a (t 1) (t 2) * a (t 2) (t 3) *
      (1 - a (t 3) (t 0))) (
    ∑ t : Fin 4 → V, (1 - a (t 0) (t 1)) * a (t 0) (t 2) * a (t 0) (t 3) *
      n (t 1) (t 2) * n (t 1) (t 3)) ↔ _
  rw [sum_quad (fun u v w x => a u v * a v w * a w x * (1 - a x u)),
    sum_quad (fun u v w x => (1 - a u v) * a u w * a u x * n v w * n v x)]
  have path : (∑ u, ∑ v, ∑ w, ∑ x, a u v * a v w * a w x * (1 - a x u)) =
      ↑(∑ u, ∑ x, if S.Adj u x then 0 else (middlePairs S u x).card) := by
    simp only [Nat.cast_sum]
    apply sum_congr rfl
    intro u _
    rw [sum_rotate]
    apply sum_congr rfl
    intro x _
    by_cases he : S.Adj u x
    · simp [a, mark_shade, he, he.symm]
    · have hr : ¬ S.Adj x u := fun hx => he hx.symm
      simp only [he, ite_false]
      rw [← sum_pair_indicator (middlePairs S u x)
        (fun v w => (S.Adj u v ∧ S.Adj x w) ∧ S.Adj v w)
        (fun v w => by simp [middlePairs, near])]
      apply sum_congr rfl
      intro v _
      apply sum_congr rfl
      intro w _
      by_cases huv : S.Adj u v <;> by_cases hxw : S.Adj x w <;>
        by_cases hvw : S.Adj v w <;>
        simp [a, mark_shade, hr, huv, hxw, (S.adj_comm w x), hvw]
  have fork : (∑ u, ∑ v, ∑ w, ∑ x, (1 - a u v) * a u w * a u x * n v w * n v x) =
      ↑(∑ u, ∑ v, if S.Adj u v then 0 else (candidates G S u v).card ^ 2) := by
    simp only [Nat.cast_sum]
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    by_cases he : S.Adj u v
    · simp [a, mark_shade, he]
    · simp only [he, ite_false, pow_two]
      rw [← card_product]
      rw [← sum_pair_indicator ((candidates G S u v) ×ˢ (candidates G S u v))
        (fun w x => (S.Adj u w ∧ ¬ G.Adj v w) ∧ (S.Adj u x ∧ ¬ G.Adj v x))
        (fun w x => by simp [candidates, near])]
      apply sum_congr rfl
      intro w _
      apply sum_congr rfl
      intro x _
      by_cases huw : S.Adj u w <;> by_cases hux : S.Adj u x <;>
        by_cases hvw : G.Adj v w <;> by_cases hvx : G.Adj v x <;>
        simp [a, n, mark_shade, absent_shade G S h, he, huw, hux, hvw, hvx]
  rw [path, fork]


/-- Equation (9) in the same ordered-tuple representation as the pivot formula. -/
theorem quad_path_le_fork {V : Type*} [Fintype V] (G S : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel S.Adj] (h : IndependentMarks G S) :
    (∑ t : Fin 4 → V, mark (shade G S (t 0) (t 1)) *
      mark (shade G S (t 1) (t 2)) * mark (shade G S (t 2) (t 3)) *
      (1 - mark (shade G S (t 3) (t 0)))) ≤
    ∑ t : Fin 4 → V, (1 - mark (shade G S (t 0) (t 1))) *
      mark (shade G S (t 0) (t 2)) * mark (shade G S (t 0) (t 3)) *
      absent (shade G S (t 1) (t 2)) * absent (shade G S (t 1) (t 3)) := by
  apply (quad_path_compare G S (· ≤ ·) h).mpr
  exact_mod_cast open_walks_le_forks h

theorem quad_path_eq_fork {V : Type*} [Fintype V] (G S : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel S.Adj] (h : IndependentMarks G S)
    (htight : (∑ t : Fin 4 → V, pivotTerm (fun i j => shade G S (t i) (t j))) =
      ∑ t : Fin 4 → V, mark (shade G S (t 0) (t 1))) :
    (∑ t : Fin 4 → V, mark (shade G S (t 0) (t 1)) *
      mark (shade G S (t 1) (t 2)) * mark (shade G S (t 2) (t 3)) *
      (1 - mark (shade G S (t 3) (t 0)))) =
    ∑ t : Fin 4 → V, (1 - mark (shade G S (t 0) (t 1))) *
      mark (shade G S (t 0) (t 2)) * mark (shade G S (t 0) (t 3)) *
      absent (shade G S (t 1) (t 2)) * absent (shade G S (t 1) (t 3)) := by
  have hb := pivot_balance G S h
  rw [htight] at hb
  have hw := quad_walk_le_star G S
  have hp := quad_path_le_fork G S h
  have hR : 0 ≤ ∑ t : Fin 4 → V,
      mark (shade G S (t 0) (t 1)) * mark (shade G S (t 0) (t 2)) *
      absent (shade G S (t 2) (t 3)) * ordinary (shade G S (t 1) (t 3)) := by
    apply sum_nonneg
    intro t _
    unfold mark absent ordinary
    positivity
  simp only [pivotExcess, sum_sub_distrib, sum_add_distrib, ← mul_sum] at hb
  linarith

#print axioms quad_path_le_fork


/-- Equation (25), for the pivot integrand with the denominator cleared. -/
theorem pivot_average {V : Type*} [Fintype V] (G S : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel S.Adj] (h : IndependentMarks G S) :
    (∑ x : Fin 4 → V, pivotTerm (fun i j => shade G S (x i) (x j))) ≤
      ∑ x : Fin 4 → V, mark (shade G S (x 0) (x 1)) := by
  classical
  have hwalk := quad_walk_le_star G S
  have hpath := quad_path_le_fork G S h
  have hR : 0 ≤ ∑ t : Fin 4 → V,
      mark (shade G S (t 0) (t 1)) * mark (shade G S (t 0) (t 2)) *
      absent (shade G S (t 2) (t 3)) * ordinary (shade G S (t 1) (t 3)) := by
    apply sum_nonneg
    intro t _
    unfold mark absent ordinary
    positivity
  apply pivot_average_of_excess G S h
  simp only [pivotExcess, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  linarith

#print axioms pivot_average

/-- Tightness of the pivot average rules out a missing middle mark between
the two candidate neighborhoods in equation (9). -/
theorem middlePairs_eq_product_of_pivot_equality {V : Type*} [Fintype V]
    (G S : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel S.Adj]
    (h : IndependentMarks G S)
    (htight : (∑ t : Fin 4 → V, pivotTerm (fun i j => shade G S (t i) (t j))) =
      ∑ t : Fin 4 → V, mark (shade G S (t 0) (t 1)))
    {u v : V} (hn : ¬ S.Adj u v) :
    middlePairs S u v = (candidates G S u v) ×ˢ (candidates G S v u) := by
  apply middlePairs_eq_product_of_eq h _ hn
  have hs := (quad_path_compare G S (· = ·) h).mp (quad_path_eq_fork G S h htight)
  exact_mod_cast hs

#print axioms middlePairs_eq_product_of_pivot_equality


private theorem transpose_eq_pointwise {V : Type*} [Fintype V] (f : V → V → ℤ)
    (he : (∑ u, ∑ v, f u v * f v u) = ∑ u, ∑ v, (f u v)^2) (u v : V) :
    f u v = f v u := by
  classical
  have hs : (∑ u, ∑ v, (f u v - f v u)^2) = 0 := by
    have hs' : (∑ u, ∑ v, (f v u)^2) = ∑ u, ∑ v, (f u v)^2 := sum_comm
    simp only [sub_sq, sum_sub_distrib, sum_add_distrib, mul_assoc, ← mul_sum]
    rw [hs', he]
    ring
  have hle₁ : (f u v - f v u)^2 ≤ ∑ x, (f u x - f x u)^2 :=
    single_le_sum (f := fun x => (f u x - f x u)^2) (fun _ _ => sq_nonneg _) (mem_univ v)
  have hle₂ : (∑ x, (f u x - f x u)^2) ≤ ∑ y, ∑ x, (f y x - f x y)^2 :=
    single_le_sum (f := fun y => ∑ x, (f y x - f x y)^2)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ u)
  rw [hs] at hle₂
  nlinarith [hle₁.trans hle₂]

/-- Equality in the pivot average makes the marked degrees agree across
every marked edge. -/
theorem near_card_eq_of_pivot_equality {V : Type*} [Fintype V] (G S : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel S.Adj] (h : IndependentMarks G S)
    (htight : (∑ t : Fin 4 → V, pivotTerm (fun i j => shade G S (t i) (t j))) =
      ∑ t : Fin 4 → V, mark (shade G S (t 0) (t 1)))
    {u v : V} (he : S.Adj u v) : (near S u).card = (near S v).card := by
  classical
  have hb := pivot_balance G S h
  rw [htight] at hb
  have hp := quad_path_le_fork G S h
  have hR : 0 ≤ ∑ t : Fin 4 → V,
      mark (shade G S (t 0) (t 1)) * mark (shade G S (t 0) (t 2)) *
      absent (shade G S (t 2) (t 3)) * ordinary (shade G S (t 1) (t 3)) := by
    apply sum_nonneg
    intro t _
    unfold mark absent ordinary
    positivity
  have hw := quad_walk_le_star G S
  let a := fun x y : V => mark (shade G S x y)
  have hws : (∑ t : Fin 4 → V, a (t 0) (t 1) * a (t 1) (t 2) * a (t 2) (t 3)) =
      ∑ t : Fin 4 → V, a (t 0) (t 1) * a (t 0) (t 2) * a (t 0) (t 3) := by
    dsimp only [a]
    simp only [pivotExcess, sum_sub_distrib, sum_add_distrib, ← mul_sum] at hb
    linarith
  rw [sum_quad (fun u v w x => a u v * a v w * a w x),
    sum_quad (fun u v w x => a u v * a u w * a u x), sum_weight_walk, sum_weight_star] at hws
  let deg (x : V) := ∑ y, a x y
  have row (x : V) : deg x = (near S x).card := by
    simp [deg, a, mark_shade, near]
    exact congrArg Finset.card (Finset.ext fun v => by simp)
  have symm (x y : V) : a x y = a y x := by
    simp only [a, mark_shade, S.adj_comm x y]
  have col (y : V) : (∑ x, a x y) = deg y :=
    sum_congr rfl fun x _ => symm x y
  rw [show (∑ x, ∑ y, (∑ z, a z x) * a x y * ∑ z, a y z) =
      ∑ x, ∑ y, deg x * a x y * deg y by simp only [col, deg]] at hws
  let f := fun x y : V => a x y * deg x
  have hpairs (x y : V) : f x y * f y x = deg x * a x y * deg y := by
    by_cases hx : S.Adj x y
    · simp [f, a, mark_shade, hx, hx.symm]
    · have hy : ¬ S.Adj y x := fun hh => hx hh.symm
      simp [f, a, mark_shade, hx, hy]
  have hsquare (x y : V) : (f x y)^2 = a x y * (deg x)^2 := by
    by_cases hx : S.Adj x y <;> simp [f, a, mark_shade, hx]
  have hf : (∑ x, ∑ y, f x y * f y x) = ∑ x, ∑ y, (f x y)^2 := by
    simp only [hpairs, hsquare]
    exact hws
  have hdeg := transpose_eq_pointwise f hf u v
  simpa [f, a, mark_shade, he, he.symm, row] using hdeg

#print axioms near_card_eq_of_pivot_equality

end MarkedCut
