module

public import TuzaSplitEffectiveBand
public import Entropy59ResidualAlternative
public import Entropy59AuxCount

@[expose] public section


namespace TuzaSplit.Entropy93

open Finset ResidualGraph SplitResidual ResidualPrices CyclicPriceProjection
open Entropy59ResidualAlternative

/-- A dense residual which survives all cuts has an actual heavy layer.
Its mass, support, loads, and cyclic triangle count refer to the same prices. -/
theorem layer_of_unpaid {V : Type} [Fintype V] [DecidableEq V]
    {E : Finset (Sym2 V)} (hE : E ⊆ cliqueEdges)
    {Q : Finset (Finset (Sym2 V))} (hq : PurePacking E Q)
    (hm : ∀ P, PurePacking E P → P.card ≤ Q.card)
    (hn : 1500000000000 ≤ Fintype.card V) (hr : (Fintype.card V)^2 ≤ 340*Q.card)
    (hd : (cliqueEdges : Finset (Sym2 V)).card + 2*Q.card ≤ 2*E.card)
    (unpaid : ∀ c : V → Bool, 2*Q.card < (internal E c).card) :
    ∃ (z : Sym2 V → ℝ) (s : ℝ) (v : Finset V → ℝ),
      (∀ e, z e ∈ Set.Icc (0:ℝ) 1) ∧ s ∈ Set.Ioc (0:ℝ) 1 ∧ (∀ t, 0 ≤ v t) ∧
      (∀ t, 0 < v t → s+(∑ e ∈ triangleEdges t, z e) ≤ 1) ∧
      (∀ e ∈ E, (∑ t ∈ (graph E).cliqueFinset 3, if e ∈ triangleEdges t then v t else 0) ≤ 1) ∧
      let M := ⌈3/s⌉₊
      (3*((M:ℝ)*tagFactor M)/(198*(scale:ℝ)))*(Fintype.card V : ℝ)^2 <
        ∑ t ∈ (graph E).cliqueFinset 3, v t ∧
      ∀ (L : ℕ) [NeZero L], 2*(M-1) < L →
        (((auxiliary (L := L) E (fun e => ⌈(M:ℝ)*z e⌉₊) (M-1)).cliqueFinset 3).card : ℝ) ≤
        M*(L:ℝ)^3*(Fintype.card V : ℝ)^2/cap := by
  classical
  rcases price_or_layer E hE (by omega) with ⟨P,z,hP,hz,hc,hcost⟩ | ⟨z,s,v,hz,hs,hc,hv,hp,hl,hw⟩
  · have hz' (T) (hT : IsPureTriangle E T) : 1 ≤ ∑ e ∈ T, z e := by
      obtain ⟨U,hU,rfl⟩ := clique_of_triangle E hT
      exact hc U hU
    have le : (P.card : ℝ) ≤ Q.card := by exact_mod_cast hm P hP
    have cost : (∑ e ∈ E, z e) ≤ (Q.card : ℝ) + (Fintype.card V : ℝ)^2/5900000000 := by
      norm_num [scale] at hcost
      linarith only [hcost,le]
    obtain ⟨c,h⟩ := TuzaSplit.effective_residual_cut hE hq hn hd z (fun e _ => (hz e).1) hz'
      (Or.inl ⟨hr,cost⟩)
    exact (Nat.not_lt_of_ge h (unpaid c)).elim
  · refine ⟨z,s,v,hz,hs,hv,hp,hl,hw,?_⟩
    intro L _ hL
    have hM : 0 < ⌈3/s⌉₊ := Nat.ceil_pos.mpr (div_pos (by norm_num) hs.1)
    apply auxiliary_capped_count E hE _ hM hL z (fun e _ => (hz e).1) cap _ hc
    unfold cap EntropyCappedRounding.T EntropyCappedRounding.R scale
    positivity

#print axioms layer_of_unpaid

end TuzaSplit.Entropy93
