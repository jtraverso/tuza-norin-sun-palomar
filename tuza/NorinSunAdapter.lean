module

public import ResidualGraph
public import ResidualPrices
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

@[expose] public section


namespace TuzaSplit.NorinSunAdapter

open Finset SimpleGraph
open TuzaSplit.SplitResidual TuzaSplit.ResidualGraph TuzaSplit.ResidualPrices
open scoped Sym2

variable {V : Type*} [DecidableEq V] [Fintype V]

-- These definitions match Erdos621.TriangleIndep.
def graphIndependent (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset (Sym2 V)) : Prop :=
  T ⊆ G.edgeFinset ∧
  ∀ u v w : V, G.Adj u v → G.Adj v w → G.Adj u w →
    ({s(u,v), s(v,w), s(u,w)} ∩ T).card ≤ 1

noncomputable def alphaOne (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ := by
  classical
  exact (G.edgeFinset.powerset.filter (graphIndependent G)).sup Finset.card

noncomputable def bipCost (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  sInf (Finset.card '' {F : Finset (Sym2 V) | F ⊆ G.edgeFinset ∧
      (G.deleteEdges (F : Set (Sym2 V))).IsBipartite})

theorem internal_of_deletion {E F : Finset (Sym2 V)} (hE : E ⊆ cliqueEdges)
    (hb : ((graph E).deleteEdges (F : Set (Sym2 V))).IsBipartite) :
    ∃ cut, internal E cut ⊆ F := by
  classical
  obtain ⟨χ,hχ⟩ := hb
  let cut (v : V) := decide (χ v = 0)
  refine ⟨cut, ?_⟩
  intro e he
  induction e using Sym2.inductionOn with
  | _ x y =>
    obtain ⟨hm,heq⟩ := mem_internal_pair.mp he
    by_contra hne
    have hx : x ≠ y := (Sym2.mk_isDiag_iff (x := x) (y := y)).not.mp
      (mem_filter.mp (hE hm)).2
    have hxy : ((graph E).deleteEdges (F : Set (Sym2 V))).Adj x y :=
      deleteEdges_adj.mpr ⟨⟨hm,hx⟩,hne⟩
    have hneq := hχ hxy
    dsimp [cut] at heq
    have hx' : (χ x).val < 2 := (χ x).isLt
    have hy' : (χ y).val < 2 := (χ y).isLt
    have hsame : χ x = 0 ↔ χ y = 0 := decide_eq_decide.mp heq
    have hne' : (χ x).val ≠ (χ y).val := fun h => hneq (Fin.ext h)
    have hsame' : (χ x).val = 0 ↔ (χ y).val = 0 :=
      ⟨fun h => congrArg Fin.val (hsame.mp (Fin.ext h)),
       fun h => congrArg Fin.val (hsame.mpr (Fin.ext h))⟩
    omega

set_option maxHeartbeats 1500000 in
theorem norinSun_of_graph_inequality
    (ns : ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
      4*(alphaOne G + bipCost G) ≤ (Fintype.card V)^2) :
    NorinSun V := by
  classical
  intro E hE L hL hi
  let G := graph E
  have hTF : G.edgeFinset = E := edgeFinset_eq hE
  have hL' : graphIndependent G L := by
    refine ⟨?_, ?_⟩
    · rw [hTF]
      exact hL
    intro a b c hab hbc hac
    change (graph E).Adj a b at hab
    change (graph E).Adj a c at hac
    change (graph E).Adj b c at hbc
    have h1 : s(a,b) ∈ E := hab.1
    have h2 : s(a,c) ∈ E := hac.1
    have h3 : s(b,c) ∈ E := hbc.1
    have hT : IsPureTriangle E (SplitResidual.pure a b c) := by
      refine ⟨?_,a,b,c,hab.ne,hac.ne,hbc.ne,rfl⟩
      intro e he
      simp only [SplitResidual.pure,mem_insert,mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · exact h1
      · exact h2
      · exact h3
    obtain ⟨h12,h13,h23⟩ := hi a b c hT
    apply card_le_one.mpr
    intro e he f hf
    obtain ⟨he,hLe⟩ := mem_inter.mp he
    obtain ⟨hf,hLf⟩ := mem_inter.mp hf
    simp only [mem_insert,mem_singleton] at he hf
    rcases he with rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl <;> tauto
  have ha : L.card ≤ alphaOne G := by
    exact le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr hL'.1, hL'⟩)
  have hb : ∃ F : Finset (Sym2 V), F.card = bipCost G ∧
      (G.deleteEdges (F : Set (Sym2 V))).IsBipartite := by
    have hne : (Finset.card '' {F : Finset (Sym2 V) | F ⊆ G.edgeFinset ∧
        (G.deleteEdges (F : Set (Sym2 V))).IsBipartite}).Nonempty := by
      refine ⟨_,G.edgeFinset,⟨Subset.rfl,?_⟩,rfl⟩
      have hx : G.deleteEdges (G.edgeFinset : Set (Sym2 V)) = ⊥ :=
        deleteEdges_eq_bot.mpr (fun _ he => mem_edgeFinset.mpr he)
      rw [hx]
      exact IsBipartite.bot V
    obtain ⟨F,hF,hc⟩ := Nat.sInf_mem hne
    exact ⟨F,hc,hF.2⟩
  obtain ⟨F,hc,hF⟩ := hb
  obtain ⟨cut,hs⟩ := internal_of_deletion hE hF
  have hi := card_le_card hs
  have hn := ns G
  exact ⟨cut,by omega⟩

#print axioms norinSun_of_graph_inequality

end TuzaSplit.NorinSunAdapter
