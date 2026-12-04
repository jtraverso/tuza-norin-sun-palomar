module

public import CyclicPriceOrders
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal

@[expose] public section


namespace TuzaSplit.CyclicPriceProjection

open Finset SimpleGraph
open scoped Sym2

section Removal

variable {L : ℕ} [NeZero L] {V : Type*} [DecidableEq V] [Fintype V]
variable {G : SimpleGraph (Fin 3 × V × ZMod L)} [DecidableRel G.Adj]

private theorem deleted_hits (G' : SimpleGraph (Fin 3 × V × ZMod L))
    [DecidableRel G'.Adj] (hG' : G'.CliqueFree 3) (a b c : V) (i j : ℕ)
    (t : ZMod L) (hs : shifted a b c i j t ⊆ G.edgeFinset) :
    ∃ e ∈ shifted a b c i j t, e ∈ G.edgeFinset \ G'.edgeFinset := by
  by_contra! h
  have hsub : shifted a b c i j t ⊆ G'.edgeFinset := by
    intro e he
    by_contra hh
    exact h e he (mem_sdiff.mpr ⟨hs he,hh⟩)
  apply hG' { (0,a,t), (1,b,t+i), (2,c,t+(i+j : ℕ)) }
  apply is3Clique_triple_iff.mpr
  refine ⟨?_,?_,?_⟩
  · exact mem_edgeFinset.mp (hsub (by simp [shifted,SplitResidual.pure]) :
      s((0,a,t),(1,b,t+i)) ∈ G'.edgeFinset)
  · exact mem_edgeFinset.mp (hsub (by simp [shifted,SplitResidual.pure]) :
      s((0,a,t),(2,c,t+(i+j : ℕ))) ∈ G'.edgeFinset)
  · exact mem_edgeFinset.mp (hsub (by simp [shifted,SplitResidual.pure]) :
      s((1,b,t+i),(2,c,t+(i+j : ℕ))) ∈ G'.edgeFinset)

/-- Removing auxiliary triangles gives an explicit fractional-cover budget.
The count hypothesis uses Mathlib's quantitative triangle-removal function. -/
theorem repair_of_triangle_count
    (η : ℝ) (hn : ((G.cliqueFinset 3).card : ℝ) <
      triangleRemovalBound η * (Fintype.card (Fin 3 × V × ZMod L) : ℝ)^3)
    (E : Finset (Sym2 V)) (hE : ∀ e ∈ G.edgeFinset, forgetPart e ∈ E)
    (k : ℝ) (hk : 0 ≤ k) (z : Sym2 V → ℝ) (hz : ∀ e ∈ E, 0 ≤ z e)
    (triangles : Finset (Sym2 V) → Prop) (htri : ∀ T, triangles T → T ⊆ E)
    (price : Sym2 V → ℕ)
    (hrep : ∀ T, triangles T → (1 ≤ k*(∑ e ∈ T, z e)) ∨
      ∃ a : Fin 3 ↪ V, (∀ i j : Fin 3, i ≠ j → s(a i,a j) ∈ T) ∧
      ∀ u : Equiv.Perm (Fin 3) × ZMod L, orderedShift a price u ⊆ G.edgeFinset) :
    ∃ z' : Sym2 V → ℝ, (∀ e ∈ E, 0 ≤ z' e) ∧
      (∀ T, triangles T → 1 ≤ ∑ e ∈ T, z' e) ∧
      (∑ e ∈ E, z' e) <
        k*(∑ e ∈ E, z e)+η*(Fintype.card (Fin 3 × V × ZMod L) : ℝ)^2/(6*L) := by
  classical
  obtain ⟨G', hle, _, hcost, hfree⟩ := triangle_removal (G := G) (ε := η) hn
  let D := G.edgeFinset \ G'.edgeFinset
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have h6L : (0 : ℝ) < 6*L := by positivity
  have hbound : (D.card : ℝ) < η*(Fintype.card (Fin 3 × V × ZMod L) : ℝ)^2 := by
    rw [show (D.card : ℝ) = (G.edgeFinset.card : ℝ) - G'.edgeFinset.card from
      cast_card_sdiff (edgeFinset_mono hle)]
    exact_mod_cast hcost
  have hpay (T : Finset (Sym2 V)) (hT : triangles T) :
      (1 ≤ k*(∑ e ∈ T, z e)) ∨ (6*L : ℝ) ≤ ∑ e ∈ T, (multiplicity D forgetPart e : ℝ) := by
    rcases hrep T hT with h | ⟨a,ha,hs⟩
    · exact Or.inl h
    · refine Or.inr ?_
      have hhit (u : Equiv.Perm (Fin 3) × ZMod L) :
          ∃ e ∈ orderedShift a price u, e ∈ D :=
        deleted_hits G' hfree _ _ _ _ _ u.2 (hs u)
      exact_mod_cast ordered_deletions_pay a price T ha D hhit
  obtain ⟨z', h0, hT, hw⟩ := repair_price D forgetPart E
    (fun e he => hE e (mem_sdiff.mp he).1) (6*L) k h6L hk z hz triangles htri hpay
  exact ⟨z', h0, hT, hw.trans_lt (add_lt_add_right ((div_lt_div_iff_of_pos_right h6L).mpr hbound) _)⟩

end Removal

#print axioms repair_of_triangle_count

end TuzaSplit.CyclicPriceProjection
