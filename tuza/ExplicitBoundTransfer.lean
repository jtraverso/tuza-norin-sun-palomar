module

public import SplitResidual

public section

namespace TuzaSplit.ExplicitBound
open TuzaSplit.SplitResidual

universe u

/-- Transfer the residual cut at clique order 1656 and above to a split cover. -/
theorem split_at_1656_of_residual
    (K : Type) (I : Type u) [DecidableEq K] [DecidableEq I] [Fintype K] [Fintype I]
    (residual : 1656 ≤ Fintype.card K → ResidualCut K)
    (hn : 1656 ≤ Fintype.card K) (N : I → Finset K) :
    ∃ P C, Packing N P ∧ Covers N C ∧ C.card ≤ 2 * P.card :=
  split_of_residual N (residual hn)

/-- The residual cut assertion at a fixed clique order. -/
def residualAtOrder (n : ℕ) : Prop :=
  ∀ (K : Type) [DecidableEq K] [Fintype K], Fintype.card K = n → ResidualCut K

/-- Assemble the seed at 1664 and the eight downward steps. Each finite step
must prove the residual cut statement for every graph at its order. -/
theorem residual_at_1656_of_window
    (seed : ∀ n, 1664 ≤ n → residualAtOrder n)
    (step : ∀ n, 1656 ≤ n → n < 1664 → residualAtOrder (n + 1) → residualAtOrder n)
    (n : ℕ) (hn : 1656 ≤ n) : residualAtOrder n := by
  by_cases hseed : 1664 ≤ n
  · exact seed n hseed
  · suffices h : ∀ k ≤ 8, residualAtOrder (1664 - k) by
      have hk : 1664 - n ≤ 8 := by omega
      simpa only [show 1664 - (1664 - n) = n by omega] using h (1664 - n) hk
    intro k
    induction k with
    | zero =>
      intro _
      simpa only [Nat.sub_zero] using seed 1664 (by decide)
    | succ k ih =>
      intro hk
      apply step _ (by omega) (by omega)
      simpa only [show 1664 - (k + 1) + 1 = 1664 - k by omega] using ih (by omega)

theorem split_at_1656_of_window
    (seed : ∀ n, 1664 ≤ n → residualAtOrder n)
    (step : ∀ n, 1656 ≤ n → n < 1664 → residualAtOrder (n + 1) → residualAtOrder n)
    (K : Type) (I : Type u) [DecidableEq K] [DecidableEq I] [Fintype K] [Fintype I]
    (hn : 1656 ≤ Fintype.card K) (N : I → Finset K) :
    ∃ P C, Packing N P ∧ Covers N C ∧ C.card ≤ 2 * P.card :=
  split_at_1656_of_residual K I
    (fun h => residual_at_1656_of_window seed step (Fintype.card K) h K rfl) hn N

end TuzaSplit.ExplicitBound

#print axioms TuzaSplit.ExplicitBound.split_at_1656_of_residual
#print axioms TuzaSplit.ExplicitBound.residual_at_1656_of_window
#print axioms TuzaSplit.ExplicitBound.split_at_1656_of_window
