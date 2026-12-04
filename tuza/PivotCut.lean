module

public import MarkedCount

public section
namespace MarkedCut

open Finset

/-- A partial cut prescribes the sides at the pivot's marked neighbors.
The residual cut can be used in either orientation. -/
def extendCut {V : Type*} (side : V → Option Bool) (c : V → Bool) (flip : Bool)
    (v : V) : Bool :=
  (side v).getD (if flip then !(c v) else c v)

@[expose] def internalAt {V : Type*} (c : V → Bool) (x y : V) : ℕ :=
  if c x = c y then 1 else 0

@[expose] def forcedCost {V : Type*} (side : V → Option Bool) (c : V → Bool)
    (x y : V) : ℕ :=
  match side x, side y with
  | none, none => 2 * internalAt c x y
  | some _, some _ => 0
  | _, _ => 1

private theorem orientations_at {V : Type*} (side : V → Option Bool) (c : V → Bool)
    (x y : V) (h : ∀ b, side x = some b → side y = some b → False) :
    internalAt (extendCut side c false) x y + internalAt (extendCut side c true) x y =
      forcedCost side c x y := by
  cases hx : side x with
  | none =>
    cases hy : side y with
    | none => cases hcx : c x <;> cases hcy : c y <;> simp [extendCut, internalAt, forcedCost, *]
    | some b => cases b <;> cases hcx : c x <;> simp [extendCut, internalAt, forcedCost, *]
  | some a =>
    cases hy : side y with
    | none => cases a <;> cases hcy : c y <;> simp [extendCut, internalAt, forcedCost, *]
    | some b =>
      have hab : a ≠ b := fun eq => h a hx (by rw [eq]; exact hy)
      simp [extendCut, internalAt, forcedCost, hx, hy, hab]

/-- Extending a cut from the free vertices costs at most half the boundary
edges. All quantities count ordered adjacent pairs. -/
theorem extend_cut_bound {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (side : V → Option Bool) (c : V → Bool)
    (h : ∀ x y b, side x = some b → side y = some b → ¬ G.Adj x y) :
    ∃ flip : Bool,
      2 * (∑ x, ∑ y, if G.Adj x y then internalAt (extendCut side c flip) x y else 0) ≤
        ∑ x, ∑ y, if G.Adj x y then forcedCost side c x y else 0 := by
  let value (flip : Bool) :=
    ∑ x, ∑ y, if G.Adj x y then internalAt (extendCut side c flip) x y else 0
  have hsum : value false + value true =
      ∑ x, ∑ y, if G.Adj x y then forcedCost side c x y else 0 := by
    unfold value
    simp only [← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    by_cases he : G.Adj x y
    · simp only [he, ite_true]
      exact orientations_at side c x y (fun b ha hb => h x y b ha hb he)
    · simp [he]
  change ∃ flip, 2 * value flip ≤ _
  rcases le_total (value false) (value true) with hl | hr
  · exact ⟨false, by omega⟩
  · exact ⟨true, by omega⟩

#print axioms extend_cut_bound

/-- The two marked neighborhoods at a marked edge specify the forced sides. -/
@[expose] def pivotSide {V : Type*} (S : SimpleGraph V) [DecidableRel S.Adj]
    (u v x : V) : Option Bool :=
  if S.Adj u x then some false else if S.Adj v x then some true else none

theorem pivot_side_independent {V : Type*} (G S : SimpleGraph V) [DecidableRel S.Adj]
    (h : IndependentMarks G S) (u v x y : V) (b : Bool)
    (hx : pivotSide S u v x = some b) (hy : pivotSide S u v y = some b) :
    ¬ G.Adj x y := by
  cases b
  · have hx' : S.Adj u x := by
      by_contra hn
      by_cases he : S.Adj v x <;> simp [pivotSide, hn, he] at hx
    have hy' : S.Adj u y := by
      by_contra hn
      by_cases he : S.Adj v y <;> simp [pivotSide, hn, he] at hy
    exact h.2 hx' hy'
  · have hx' : S.Adj v x := by
      by_contra hn
      by_cases he : S.Adj u x <;> simp [pivotSide, hn, he] at hx
    have hy' : S.Adj v y := by
      by_contra hn
      by_cases he : S.Adj u y <;> simp [pivotSide, hn, he] at hy
    exact h.2 hx' hy'

theorem pivot_residual_smaller {V : Type*} [Fintype V] (S : SimpleGraph V) [DecidableRel S.Adj]
    {u v : V} (h : S.Adj u v) :
    (univ.filter (fun x => pivotSide S u v x = none)).card < Fintype.card V := by
  apply card_lt_univ_of_notMem (x := v)
  intro hv
  have hn := (mem_filter.mp hv).2
  simp [pivotSide, h] at hn

#print axioms pivot_side_independent
#print axioms pivot_residual_smaller


/-- A bound on the sum of the costs of all ordered marked pivots gives
a pivot with cost at most the common bound. -/
theorem exists_pivot_of_average {V : Type*} [Fintype V] (S : SimpleGraph V)
    [DecidableRel S.Adj] (cost : V × V → ℤ) (bound : ℤ)
    (hn : ∃ x y, S.Adj x y)
    (hsum : ∑ p ∈ univ.filter (fun p : V × V => S.Adj p.1 p.2), cost p ≤
      ((univ.filter (fun p : V × V => S.Adj p.1 p.2)).card : ℤ) * bound) :
    ∃ x y, S.Adj x y ∧ cost (x, y) ≤ bound := by
  classical
  let pivots := univ.filter (fun p : V × V => S.Adj p.1 p.2)
  have hp : pivots.Nonempty := by
    obtain ⟨x, y, hxy⟩ := hn
    exact ⟨(x, y), mem_filter.mpr ⟨mem_univ _, hxy⟩⟩
  obtain ⟨p, hp', hmin⟩ := exists_min_image pivots cost hp
  have hlow : (pivots.card : ℤ) * cost p ≤ ∑ q ∈ pivots, cost q := by
    simpa only [sum_const, nsmul_eq_mul] using
      (sum_le_sum (s := pivots) fun q hq => hmin q hq)
  have hpos : (0 : ℤ) < pivots.card := by exact_mod_cast hp.card_pos
  exact ⟨p.1, p.2, (mem_filter.mp hp').2,
    le_of_mul_le_mul_left (hlow.trans hsum) hpos⟩

#print axioms exists_pivot_of_average


/-- The contribution of an ordered pair to the pivot budget. A free pair
pays for the square of the residual order. A mixed ambient edge pays for
one of the two orientations. A marked edge is charged outside the residual. -/
@[expose] def pivotBudgetAt {V : Type*} (G S : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel S.Adj] (side : V → Option Bool) (x y : V) : ℕ :=
  (if side x = none ∧ side y = none then 1 else 0) +
  (if (side x = none ↔ side y ≠ none) ∧ G.Adj x y then 1 else 0) +
  (if ¬(side x = none ∧ side y = none) ∧ S.Adj x y then 2 else 0)

/-- The cut cost plus marked edges on the full graph, in ordered-pair units. -/
@[expose] def markedCutAt {V : Type*} (G S : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel S.Adj] (c : V → Bool) (x y : V) : ℕ :=
  (if G.Adj x y then internalAt c x y else 0) + (if S.Adj x y then 1 else 0)

private theorem pivot_account_at {V : Type*} (G S : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel S.Adj] (side : V → Option Bool) (c : V → Bool)
    (x y : V) (h : ∀ b, side x = some b → side y = some b → ¬ G.Adj x y) :
    markedCutAt G S (extendCut side c false) x y + markedCutAt G S (extendCut side c true) x y +
      (if side x = none ∧ side y = none then 1 else 0) =
    pivotBudgetAt G S side x y +
      (if side x = none ∧ side y = none then 2 * markedCutAt G S c x y else 0) := by
  have hor : (if G.Adj x y then internalAt (extendCut side c false) x y else 0) +
      (if G.Adj x y then internalAt (extendCut side c true) x y else 0) =
      if G.Adj x y then forcedCost side c x y else 0 := by
    by_cases he : G.Adj x y
    · simp only [he, ite_true]
      exact orientations_at side c x y (fun b hx hy => h b hx hy he)
    · simp [he]
  unfold markedCutAt
  rw [show (if G.Adj x y then internalAt (extendCut side c false) x y else 0) +
        (if S.Adj x y then 1 else 0) +
        ((if G.Adj x y then internalAt (extendCut side c true) x y else 0) +
          (if S.Adj x y then 1 else 0)) =
      ((if G.Adj x y then internalAt (extendCut side c false) x y else 0) +
        (if G.Adj x y then internalAt (extendCut side c true) x y else 0)) +
        2 * (if S.Adj x y then 1 else 0) by omega, hor]
  cases hx : side x <;> cases hy : side y <;>
    by_cases hg : G.Adj x y <;> by_cases hs : S.Adj x y <;>
    simp [pivotBudgetAt, forcedCost, hx, hy, hg, hs] <;> omega

theorem pivot_lift_budget {V : Type*} [Fintype V] (G S : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel S.Adj] (side : V → Option Bool) (c : V → Bool)
    (hside : ∀ x y b, side x = some b → side y = some b → ¬ G.Adj x y)
    (hfree : (∑ x, ∑ y, if side x = none ∧ side y = none
      then 2 * markedCutAt G S c x y else 0) ≤
      ∑ x, ∑ y, if side x = none ∧ side y = none then 1 else 0) :
    ∃ c' : V → Bool, 2 * (∑ x, ∑ y, markedCutAt G S c' x y) ≤ ∑ x, ∑ y, pivotBudgetAt G S side x y := by
  classical
  have h := sum_congr (s₁ := (univ : Finset V)) rfl fun x _ =>
    sum_congr (s₁ := (univ : Finset V)) rfl fun y _ =>
      pivot_account_at G S side c x y (hside x y)
  simp only [sum_add_distrib] at h
  let f := fun b => ∑ x, ∑ y, markedCutAt G S (extendCut side c b) x y
  have hsum : f false + f true ≤ ∑ x, ∑ y, pivotBudgetAt G S side x y := by
    dsimp only [f]
    omega
  rcases le_total (f false) (f true) with hle | hle
  · exact ⟨extendCut side c false, by change 2 * f false ≤ _; omega⟩
  · exact ⟨extendCut side c true, by change 2 * f true ≤ _; omega⟩

/-- One orientation pays no more than the sum of the residual cut bound
and the pivot budget, with the residual order square charged only once. -/
theorem pivot_lift {V : Type*} [Fintype V] (G S : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel S.Adj] (side : V → Option Bool) (c : V → Bool)
    (hside : ∀ x y b, side x = some b → side y = some b → ¬ G.Adj x y)
    (hfree : (∑ x, ∑ y, if side x = none ∧ side y = none
      then 2 * markedCutAt G S c x y else 0) ≤
      ∑ x, ∑ y, if side x = none ∧ side y = none then 1 else 0)
    (hbudget : (∑ x, ∑ y, pivotBudgetAt G S side x y) ≤ (Fintype.card V)^2) :
    ∃ c' : V → Bool, 2 * (∑ x, ∑ y, markedCutAt G S c' x y) ≤ (Fintype.card V)^2 := by
  obtain ⟨c', hc'⟩ := pivot_lift_budget G S side c hside hfree
  exact ⟨c', hc'.trans hbudget⟩

#print axioms pivot_lift

end MarkedCut
