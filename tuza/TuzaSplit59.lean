module

public import Entropy59HighClosure
public import AdaptiveLowBand
public import TuzaSplitLarge

@[expose] public section


namespace TuzaSplit

open SplitResidual

universe v

/-- Theorem 1a. Every sufficiently dense simple edge set on at least the explicit
cutoff admits a cut with at most twice its triangle packing number inside the parts.
The density hypothesis uses the size of a maximum edge-disjoint triangle packing. -/
theorem dense_cut_at_cutoff {K : Type} [DecidableEq K] [Fintype K]
    (hn : Entropy58Budget.cliqueCutoff ≤ Fintype.card K) : ResidualCut K := by
  intro E hE Q hQ hmax hd
  rcases le_total (340*Q.card) ((Fintype.card K)^2) with low | high
  · have large : 30000000 ≤ Fintype.card K :=
      (by norm_num : 30000000 ≤ (10:ℕ)^6*2^41).trans (Entropy58Budget.guard.trans hn)
    exact AdaptiveHolePeel.low_residual_band_340 (norinSun_finite K) large E hE Q hQ hmax hd low
  · exact Entropy93.high_residual_band_at_cutoff hn E hE Q hQ hmax hd high

/-- Tuza's inequality with an explicit tower bound on the order of the clique part. -/
theorem tuza_split_at_cutoff {K : Type} {I : Type v} [DecidableEq K] [DecidableEq I]
    [Fintype K] [Fintype I] (hn : Entropy58Budget.cliqueCutoff ≤ Fintype.card K) (N : I → Finset K) :
    ∃ P C, Packing N P ∧ Covers N C ∧ C.card ≤ 2*P.card := by
  exact split_of_residual N (dense_cut_at_cutoff hn)

theorem tuza_split_58 {K : Type} {I : Type v} [DecidableEq K] [DecidableEq I]
    [Fintype K] [Fintype I] (hn : Entropy93.twr 58 ≤ Fintype.card K) (N : I → Finset K) :
    ∃ P C, Packing N P ∧ Covers N C ∧ C.card ≤ 2*P.card :=
  tuza_split_at_cutoff (Entropy58Budget.clique_le_aux.trans (Entropy58Budget.cutoff_le_tower.trans hn)) N

theorem tuza_split_59 {K : Type} {I : Type v} [DecidableEq K] [DecidableEq I]
    [Fintype K] [Fintype I] (hn : Entropy93.twr 59 ≤ Fintype.card K) (N : I → Finset K) :
    ∃ P C, Packing N P ∧ Covers N C ∧ C.card ≤ 2*P.card :=
  tuza_split_58 ((Entropy93.twr_mono (by decide : 58 ≤ 59)).trans hn) N

#print axioms tuza_split_at_cutoff
#print axioms tuza_split_58
#print axioms tuza_split_59

end TuzaSplit
