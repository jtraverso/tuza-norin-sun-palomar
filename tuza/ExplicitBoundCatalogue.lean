module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Factorial.Basic

public section

namespace TuzaSplit.ExplicitBound

open Finset
open scoped BigOperators

/-- Distinct invariant keys make representative orbits disjoint. Equality of
the total orbit mass with the number of labeled objects then gives coverage. -/
theorem catalogue_complete_of_orbit_mass {G Key : Type*} [Fintype G] [DecidableEq G]
    (representatives : Finset G) (orbit : G → Finset G) (key : G → Key)
    (invariant : ∀ H ∈ representatives, ∀ J ∈ orbit H, key J = key H)
    (distinct : Set.InjOn key (↑representatives : Set G))
    (mass : (∑ H ∈ representatives, (orbit H).card) = Fintype.card G) :
    ∀ J : G, ∃ H ∈ representatives, J ∈ orbit H := by
  have hdis : (↑representatives : Set G).PairwiseDisjoint orbit := by
    intro H hH I hI hne
    apply disjoint_left.mpr
    intro J hJH hJI
    apply hne
    apply distinct hH hI
    exact (invariant H hH J hJH).symm.trans (invariant I hI J hJI)
  have hall : representatives.biUnion orbit = univ := by
    apply eq_univ_of_card
    rw [card_biUnion hdis, mass]
  intro J
  exact mem_biUnion.mp (hall ▸ mem_univ J)

/-- There are 36 possible edges in a labeled graph on nine vertices. -/
theorem nine_mask_card : Fintype.card (Fin 36 → Bool) = 2 ^ 36 := by
  simp

def compositions : ℕ → List (List ℕ)
  | 0 => [[]]
  | n+1 => (compositions n).flatMap fun
    | [] => [[1]]
    | a :: tail => [1 :: a :: tail, (a+1) :: tail]

def cyclePartitions (n : ℕ) : List (List ℕ) :=
  (compositions n).filter fun p => (p.zip p.tail).all fun (a,b) => decide (a ≤ b)

/-- The off-diagonal double sum counts each pair of vertex cycles twice. -/
def pairCycles (p : List ℕ) : ℕ :=
  (p.map (fun a => a / 2)).sum +
    ((p.map (fun a => (p.map (Nat.gcd a)).sum)).sum - p.sum) / 2

def permutationCycleMass (p : List ℕ) : ℕ :=
  let centralizer := p.prod * (p.eraseDups.map fun l => (p.count l).factorial).prod
  p.sum.factorial / centralizer * 2 ^ pairCycles p

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
/-- The numerical evaluation of the cycle-type expression for nine positions. -/
theorem nine_cycle_mass : ((cyclePartitions 9).map permutationCycleMass).sum =
    (9 : ℕ).factorial * 274668 := by
  decide

#print axioms catalogue_complete_of_orbit_mass
#print axioms nine_mask_card
#print axioms nine_cycle_mass

end TuzaSplit.ExplicitBound

