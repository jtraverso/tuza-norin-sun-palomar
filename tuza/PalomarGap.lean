module

public import ResidualGraph
public import PalomarTrianglePackingSolution

@[expose] public section


namespace TuzaSplit.PalomarGap

open Finset TuzaSplit.SplitResidual TuzaSplit.ResidualGraph

/-- The registered Haxell–Rödl theorem, applied to the actual edge
set and to the maximum packing of the same residual. -/
theorem residual_fractional_gap (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V],
      n₀ ≤ Fintype.card V → ∀ E ⊆ (cliqueEdges : Finset (Sym2 V)),
      ∀ Q : Finset (Finset (Sym2 V)), (∀ Z, PurePacking E Z → Z.card ≤ Q.card) →
      ∃ z : Sym2 V → ℝ, (∀ e, 0 ≤ z e) ∧
        (∀ T, IsPureTriangle E T → 1 ≤ ∑ e ∈ T, z e) ∧
        (∑ e ∈ E, z e) ≤ (Q.card : ℝ) + ε*(Fintype.card V : ℝ)^2 := by
  obtain ⟨n₀,hgap⟩ := AsymptoticTrianglePacking.triangle_cover_packing_gap ε hε
  refine ⟨n₀,?_⟩
  intro V _ _ hn E hE Q hm
  obtain ⟨P,z,hP,hz,hcost⟩ := hgap V (graph E) hn
  have h := transfer_price_witness hE hm P hP.1 hP.2 z
    (ε*(Fintype.card V : ℝ)^2) hz.2 hcost
  exact ⟨z,hz.1,h.1,h.2⟩

#print axioms residual_fractional_gap

end TuzaSplit.PalomarGap
