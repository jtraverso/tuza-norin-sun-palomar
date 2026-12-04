module

public import PivotAverage

public section
namespace MarkedCut

open Finset

private theorem mark_at {V : Type*} (G S : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel S.Adj] (u v : V) :
    mark (shade G S u v) = if S.Adj u v then 1 else 0 := by
  by_cases h : S.Adj u v
  · simp [shade, mark, h]
  · by_cases h' : G.Adj u v <;> simp [shade, mark, h, h']

private def termAt {V : Type*} (G S : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel S.Adj] (u v x y : V) : ℤ :=
  pivotTerm (fun i j => shade G S (![u, v, x, y] i) (![u, v, x, y] j))

private theorem term_swap {V : Type*} [Fintype V] (G S : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel S.Adj] (h : IndependentMarks G S)
    {u v : V} (huv : S.Adj u v) (x y : V) :
    termAt G S u v x y + termAt G S u v y x =
      (pivotBudgetAt G S (pivotSide S u v) x y : ℤ) +
        (pivotBudgetAt G S (pivotSide S u v) y x : ℤ) := by
  have hx : ¬ (S.Adj u x ∧ S.Adj v x) := fun e => h.2 e.1.symm e.2.symm (h.1 huv)
  have hy : ¬ (S.Adj u y ∧ S.Adj v y) := fun e => h.2 e.1.symm e.2.symm (h.1 huv)
  unfold termAt pivotTerm pivotBudgetAt pivotSide
  dsimp
  simp only [mark_at]
  have revS : S.Adj y x ↔ S.Adj x y := S.adj_comm y x
  have revG : G.Adj y x ↔ G.Adj x y := G.adj_comm y x
  by_cases hux : S.Adj u x <;> by_cases hvx : S.Adj v x <;>
    by_cases huy : S.Adj u y <;> by_cases hvy : S.Adj v y <;>
    by_cases hxy : S.Adj x y <;> by_cases gxy : G.Adj x y <;>
    simp_all [shade, ordinary] <;>
    first
    | exact gxy (h.1 hxy)
    | exact gxy (h.2 hux huy)
    | exact gxy (h.2 hvx hvy)
    | exact h.2 hux huy gxy
    | exact h.2 hvx hvy gxy

private theorem term_sum {V : Type*} [Fintype V] (G S : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel S.Adj] (h : IndependentMarks G S)
    {u v : V} (huv : S.Adj u v) :
    (∑ x, ∑ y, termAt G S u v x y) =
      ↑(∑ x, ∑ y, pivotBudgetAt G S (pivotSide S u v) x y) := by
  classical
  let B := fun x y => (pivotBudgetAt G S (pivotSide S u v) x y : ℤ)
  have hb := sum_congr (s₁ := (univ : Finset V)) rfl fun x _ =>
    sum_congr (s₁ := (univ : Finset V)) rfl fun y _ =>
      term_swap G S h huv x y
  simp only [sum_add_distrib] at hb
  change (∑ x, ∑ y, termAt G S u v x y) + (∑ x, ∑ y, termAt G S u v y x) =
    (∑ x, ∑ y, B x y) + (∑ x, ∑ y, B y x) at hb
  have ht : (∑ x, ∑ y, termAt G S u v y x) = ∑ x, ∑ y, termAt G S u v x y := sum_comm
  have hs : (∑ x, ∑ y, B y x) = ∑ x, ∑ y, B x y := sum_comm
  rw [ht, hs] at hb
  push_cast
  change (∑ x, ∑ y, termAt G S u v x y) = ∑ x, ∑ y, B x y
  omega

private theorem term_zero {V : Type*} (G S : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel S.Adj] {u v : V} (h : ¬ S.Adj u v) (x y : V) :
    termAt G S u v x y = 0 := by
  unfold termAt pivotTerm
  change mark (shade G S u v) * _ = 0
  suffices mark (shade G S u v) = 0 by rw [this, zero_mul]
  by_cases hg : G.Adj u v <;> simp [shade, mark, h, hg]

/-- The averaged bound selects a marked edge with a feasible pivot budget. -/
theorem exists_pivot_budget {V : Type*} [Fintype V] (G S : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel S.Adj] (h : IndependentMarks G S)
    (hn : ∃ u v, S.Adj u v) :
    ∃ u v, S.Adj u v ∧
      (∑ x, ∑ y, pivotBudgetAt G S (pivotSide S u v) x y) ≤ (Fintype.card V)^2 := by
  classical
  let costs (p : V × V) := ∑ x, ∑ y, termAt G S p.1 p.2 x y
  have ha := pivot_average G S h
  change (∑ t : Fin 4 → V, termAt G S (t 0) (t 1) (t 2) (t 3)) ≤ _ at ha
  rw [sum_quad (termAt G S),
    sum_quad (fun u v (_x _y : V) => mark (shade G S u v))] at ha

  have hc : (∑ p ∈ univ.filter (fun p : V × V => S.Adj p.1 p.2), costs p) =
      ∑ u, ∑ v, ∑ x, ∑ y, termAt G S u v x y := by
    rw [sum_filter, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    by_cases hp : S.Adj u v
    · simp [costs, hp]
    · simp [hp, term_zero G S hp]
  have hk : (∑ u, ∑ v, ∑ _x : V, ∑ _y : V, mark (shade G S u v)) =
      ((univ.filter (fun p : V × V => S.Adj p.1 p.2)).card : ℤ) * (Fintype.card V : ℤ)^2 := by
    simp only [mark_at]
    rw [← sum_boole (R := ℤ) (fun p : V × V => S.Adj p.1 p.2) univ,
      Fintype.sum_prod_type]
    simp only [sum_const, card_univ, nsmul_eq_mul, pow_two, ← mul_sum]
    ring
  obtain ⟨u, v, he, hcuv⟩ :=
    exists_pivot_of_average S costs ((Fintype.card V : ℤ)^2) hn (hc.trans_le (ha.trans_eq hk))
  refine ⟨u, v, he, ?_⟩
  dsimp [costs] at hcuv
  rw [term_sum G S h he] at hcuv
  exact_mod_cast hcuv

#print axioms exists_pivot_budget


/-- If every marked edge has budget at least the square of the order,
the global pivot average is tight. -/
theorem pivot_average_eq_of_lower {V : Type*} [Fintype V] (G S : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel S.Adj] (h : IndependentMarks G S)
    (hl : ∀ u v, S.Adj u v →
      (Fintype.card V)^2 ≤ ∑ x, ∑ y, pivotBudgetAt G S (pivotSide S u v) x y) :
    (∑ t : Fin 4 → V, pivotTerm (fun i j => shade G S (t i) (t j))) =
      ∑ t : Fin 4 → V, mark (shade G S (t 0) (t 1)) := by
  classical
  apply le_antisymm (pivot_average G S h)
  change _ ≤ ∑ t : Fin 4 → V, termAt G S (t 0) (t 1) (t 2) (t 3)
  rw [sum_quad (termAt G S), sum_quad (fun u v (_x _y : V) => mark (shade G S u v))]
  apply sum_le_sum
  intro u _
  apply sum_le_sum
  intro v _
  by_cases he : S.Adj u v
  · rw [term_sum G S h he]
    simp only [mark_at, he, ite_true, sum_const, card_univ, nsmul_eq_mul, mul_one]
    exact_mod_cast (show Fintype.card V * Fintype.card V ≤ _ from by
      simpa [pow_two] using hl u v he)
  · simp [mark_at, he, term_zero G S he]

/-- Tightness of the pivot average rules out the configuration R of §2.1. -/
theorem forbidden_R_of_pivot_equality {V : Type*} [Fintype V] (G S : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel S.Adj] (h : IndependentMarks G S)
    (he : (∑ t : Fin 4 → V, pivotTerm (fun i j => shade G S (t i) (t j))) =
      ∑ t : Fin 4 → V, mark (shade G S (t 0) (t 1)))
    {u v w x : V} (huv : S.Adj u v) (huw : S.Adj u w)
    (hn : ¬ G.Adj w x) (hg : G.Adj v x) (hs : ¬ S.Adj v x) : False := by
  classical
  have hsum := pivot_balance G S h
  rw [he] at hsum
  have hw := quad_walk_le_star G S
  have hp := quad_path_le_fork G S h
  let R (t : Fin 4 → V) := mark (shade G S (t 0) (t 1)) * mark (shade G S (t 0) (t 2)) *
    absent (shade G S (t 2) (t 3)) * ordinary (shade G S (t 1) (t 3))
  have hR : ∀ t, 0 ≤ R t := by
    intro t
    unfold R mark absent ordinary
    positivity
  let q : Fin 4 → V := ![u, v, w, x]
  have hq : R q = 1 := by
    have hh : ¬ S.Adj w x := fun hh => hn (h.1 hh)
    change mark (shade G S u v) * mark (shade G S u w) *
      absent (shade G S w x) * ordinary (shade G S v x) = 1
    simp [shade, mark, absent, ordinary, huv, huw, hn, hg, hs, hh]
  have hpos : 1 ≤ ∑ t, R t := by
    rw [← hq]
    exact single_le_sum (fun t _ => hR t) (mem_univ q)
  dsimp only [R] at hpos
  simp only [pivotExcess, sum_sub_distrib, sum_add_distrib, ← mul_sum] at hsum
  linarith

#print axioms pivot_average_eq_of_lower
#print axioms forbidden_R_of_pivot_equality

end MarkedCut
