module

public import AdaptiveSharpBand
public import TuzaSplitLarge

@[expose] public section


namespace TuzaSplit

open SplitResidual ResidualPrices

/-- Explicit cut bound on one residual, with Norin–Sun discharged. -/
theorem effective_residual_cut {V : Type} [DecidableEq V] [Fintype V]
    {E : Finset (Sym2 V)} (hE : E ⊆ cliqueEdges)
    {Q : Finset (Finset (Sym2 V))} (hq : PurePacking E Q)
    (hn : 1500000000000 ≤ Fintype.card V)
    (hd : (cliqueEdges : Finset (Sym2 V)).card + 2*Q.card ≤ 2*E.card)
    (z : Sym2 V → ℝ) (hz : ∀ e ∈ E, 0 ≤ z e)
    (hc : ∀ T, IsPureTriangle E T → 1 ≤ ∑ e ∈ T, z e)
    (hg :
      ((Fintype.card V)^2 ≤ 340*Q.card ∧
        (∑ e ∈ E, z e) ≤ (Q.card : ℝ)+(Fintype.card V : ℝ)^2/5900000000) ∨
      ((Fintype.card V)^2 ≤ 165*Q.card ∧
        (∑ e ∈ E, z e) ≤ (Q.card : ℝ)+(Fintype.card V : ℝ)^2/1100000000)) :
    ∃ c : V → Bool, (internal E c).card ≤ 2*Q.card := by
  rcases hg with ⟨hr,hg⟩ | ⟨hr,hg⟩
  · exact SharpHighBand.cut_of_fractional_cover_340 norinSun_finite hE hq hn hr hd z hz hc hg
  · exact SharpHighBand.cut_of_fractional_cover_165 norinSun_finite hE hq hn hr hd z hz hc hg

#print axioms effective_residual_cut

end TuzaSplit
