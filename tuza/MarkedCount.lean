module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic

/-! Counting estimates for the inequality of Norin and Sun, §2.1, Lemma 6.
Ordered walks may repeat vertices. Edges of the distinguished subgraph are marked.
The imports are exclusively from mathlib. -/

public section
namespace MarkedCut

open Finset

variable {V : Type*} [Fintype V]

/-- Swapping the ordered pair averages the two squares. -/
theorem transpose_bound (f : V → V → ℕ) :
    (∑ u, ∑ v, f u v * f v u) ≤ ∑ u, ∑ v, (f u v)^2 := by
  have pair (a b : ℕ) : 2*(a*b) ≤ a^2+b^2 := by
    rcases le_total a b with h | h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      nlinarith [Nat.zero_le (k^2)]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      nlinarith [Nat.zero_le (k^2)]
  have h := sum_le_sum (s := (univ : Finset V)) fun u _ =>
    sum_le_sum (s := (univ : Finset V)) fun v _ => pair (f u v) (f v u)
  simp only [←mul_sum, sum_add_distrib] at h
  have swap : (∑ u, ∑ v, (f v u)^2) = ∑ u, ∑ v, (f u v)^2 := sum_comm
  omega

@[expose] noncomputable def near (S : SimpleGraph V) (u : V) : Finset V := by
  classical exact univ.filter (S.Adj u)

/-- Grouping an ordered three-step walk at its middle marked edge leaves
independent choices of its two ends. The right side counts ordered marked stars. -/
theorem walks_le_stars (S : SimpleGraph V) :
    (∑ u, ∑ v ∈ near S u, (near S u).card * (near S v).card) ≤
      ∑ u, ∑ _v ∈ near S u, (near S u).card^2 := by
  classical
  let f (u v : V) := if S.Adj u v then (near S u).card else 0
  have hp (u v : V) : f u v * f v u =
      if S.Adj u v then (near S u).card * (near S v).card else 0 := by
    by_cases edge : S.Adj u v
    · simp [f, edge, edge.symm]
    · have rev : ¬ S.Adj v u := fun h => edge (h.symm)
      simp [f, edge, rev]
  have hs (u v : V) : (f u v)^2 =
      if S.Adj u v then (near S u).card^2 else 0 := by
    by_cases edge : S.Adj u v <;> simp [f, edge]
  simpa only [hp, hs, near, sum_filter] using transpose_bound f

/-- At a marked edge the marked neighborhoods of its endpoints are disjoint,
and within either neighborhood there are no ambient edges. -/
@[expose] def IndependentMarks (G S : SimpleGraph V) : Prop :=
  S ≤ G ∧ ∀ ⦃u x y⦄, S.Adj u x → S.Adj u y → ¬ G.Adj x y

@[expose] noncomputable def candidates (G S : SimpleGraph V) (u v : V) : Finset V := by
  classical exact (near S u).filter fun x => ¬ G.Adj v x

/-- For fixed ends, count the ordered middle vertices on a marked three-step walk. -/
@[expose] noncomputable def middlePairs (S : SimpleGraph V) (u v : V) : Finset (V × V) := by
  classical exact ((near S u) ×ˢ (near S v)).filter fun xy => S.Adj xy.1 xy.2

theorem middlePairs_subset {G S : SimpleGraph V} (h : IndependentMarks G S) (u v : V) :
    middlePairs S u v ⊆ (candidates G S u v) ×ˢ (candidates G S v u) := by
  classical
  intro xy hxy
  obtain ⟨⟨ux, vy⟩, mid⟩ := (show
    (S.Adj u xy.1 ∧ S.Adj v xy.2) ∧ S.Adj xy.1 xy.2 by
    simpa [middlePairs, near] using hxy)
  simpa [candidates, near, ux, vy] using
    And.intro (h.2 (vy.symm) (mid.symm)) (h.2 (ux.symm) mid)

/-- Equation (9). The left side counts open marked walks. The right side counts
ordered pairs of marked neighbors of one end that have no ambient edge to the other. -/
theorem open_walks_le_forks {G S : SimpleGraph V} [DecidableRel S.Adj] (h : IndependentMarks G S) :
    (∑ u, ∑ v, if S.Adj u v then 0 else (middlePairs S u v).card) ≤
    ∑ u, ∑ v, if S.Adj u v then 0 else (candidates G S u v).card^2 := by
  classical
  let f (u v : V) := if S.Adj u v then 0 else (candidates G S u v).card
  calc
    _ ≤ ∑ u, ∑ v, f u v * f v u := by
      apply sum_le_sum
      intro u _
      apply sum_le_sum
      intro v _
      by_cases e : S.Adj u v
      · simp [f, e]
      · have rev : ¬ S.Adj v u := fun b => e (b.symm)
        simpa [f, e, rev, card_product] using card_le_card (middlePairs_subset h u v)
    _ ≤ ∑ u, ∑ v, (f u v)^2 := transpose_bound f
    _ = _ := by
      apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro v _
      by_cases e : S.Adj u v <;> simp [f, e]


/-- Equality in (9) forces each product of candidate neighborhoods at a
nonmarked pair to consist entirely of valid middle pairs. -/
theorem middlePairs_eq_product_of_eq {V : Type*} [Fintype V]
    {G S : SimpleGraph V} [DecidableRel S.Adj] (h : IndependentMarks G S)
    (heq : (∑ u, ∑ v, if S.Adj u v then 0 else (middlePairs S u v).card) =
      ∑ u, ∑ v, if S.Adj u v then 0 else (candidates G S u v).card^2)
    {u v : V} (hn : ¬ S.Adj u v) :
    middlePairs S u v = (candidates G S u v) ×ˢ (candidates G S v u) := by
  classical
  let f (x y : V) := if S.Adj x y then 0 else (candidates G S x y).card
  let p (x y : V) := if S.Adj x y then 0 else (middlePairs S x y).card
  have hl (x y : V) : p x y ≤ f x y * f y x := by
    by_cases he : S.Adj x y
    · simp [p, f, he]
    · have hr : ¬ S.Adj y x := fun hy => he hy.symm
      simpa [p, f, he, hr, card_product] using card_le_card (middlePairs_subset h x y)
  have hsum := transpose_bound f
  have hfp : ∑ x, ∑ y, f x y * f y x = ∑ x, ∑ y, p x y := by
    apply le_antisymm ?_ (sum_le_sum fun x _ => sum_le_sum fun y _ => hl x y)
    have hf : (∑ x, ∑ y, (f x y)^2) = ∑ x, ∑ y, p x y := by
      unfold p
      rw [heq]
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      by_cases hb : S.Adj x y <;> simp [f, hb]
    exact hsum.trans_eq hf
  have hzero : ∑ x, ∑ y, (f x y * f y x - p x y) = 0 := by
    have hrow (x : V) : (∑ y, (f x y * f y x - p x y)) =
        (∑ y, f x y * f y x) - ∑ y, p x y :=
      sum_tsub_distrib _ (fun y _ => hl x y)
    simp_rw [hrow]
    rw [sum_tsub_distrib _ (fun x _ => sum_le_sum fun y _ => hl x y), hfp, tsub_self]
  have hindex : f u v * f v u - p u v = 0 := by
    have hi : f u v * f v u - p u v ≤ ∑ y, (f u y * f y u - p u y) :=
      single_le_sum (f := fun y => f u y * f y u - p u y)
        (fun _ _ => Nat.zero_le _) (mem_univ v)
    have hj : (∑ y, (f u y * f y u - p u y)) ≤ ∑ x, ∑ y, (f x y * f y x - p x y) :=
      single_le_sum (f := fun x => ∑ y, (f x y * f y x - p x y))
        (fun _ _ => Nat.zero_le _) (mem_univ u)
    omega
  have hcard : f u v * f v u = p u v := by have := hl u v; omega
  apply eq_of_subset_of_card_le (middlePairs_subset h u v)
  have hr : ¬ S.Adj v u := fun hu => hn hu.symm
  simpa [f, p, hn, hr, card_product] using hcard.le

#print axioms middlePairs_eq_product_of_eq

end MarkedCut

#print axioms MarkedCut.walks_le_stars
#print axioms MarkedCut.open_walks_le_forks
