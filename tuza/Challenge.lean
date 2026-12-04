module

public import Mathlib.Tactic
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Fintype.Sum

@[expose] public section
namespace TuzaSplit.SplitResidual

open Finset
open scoped Sym2

variable {K I : Type*} [DecidableEq K] [DecidableEq I]

abbrev Edge (K I : Type*) := Sym2 K ⊕ (I × K)

def cliqueEdges [Fintype K] : Finset (Sym2 K) :=
  univ.filter fun e => ¬e.IsDiag

def pure (a b c : K) : Finset (Sym2 K) := {s(a,b), s(a,c), s(b,c)}

noncomputable section

variable [Fintype K] [Fintype I]

def link (N : I → Finset K) (E : Finset (Sym2 K)) (i : I) : Finset (Sym2 K) :=
  E.filter fun e => e.toFinset ⊆ N i

def IsPureTriangle (E : Finset (Sym2 K)) (T : Finset (Sym2 K)) : Prop :=
  T ⊆ E ∧ ∃ a b c : K, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ T = pure a b c

def baseEmbed : Sym2 K ↪ Edge K I := ⟨Sum.inl, Sum.inl_injective⟩

def hostTriangle (i : I) (e : Sym2 K) : Finset (Edge K I) :=
  insert (Sum.inl e) (e.toFinset.image fun v => Sum.inr (i,v))

def IsTriangle (N : I → Finset K) (T : Finset (Edge K I)) : Prop :=
  (∃ U, IsPureTriangle cliqueEdges U ∧ T = U.map baseEmbed) ∨
    ∃ i e, e ∈ link N cliqueEdges i ∧ T = hostTriangle i e

def Packing (N : I → Finset K) (P : Finset (Finset (Edge K I))) : Prop :=
  (∀ T ∈ P, IsTriangle N T) ∧ (↑P : Set (Finset (Edge K I))).PairwiseDisjoint id

def Covers (N : I → Finset K) (C : Finset (Edge K I)) : Prop :=
  ∀ T, IsTriangle N T → ∃ e ∈ T, e ∈ C

def internal (E : Finset (Sym2 K)) (cut : K → Bool) : Finset (Sym2 K) :=
  E.filter fun e => ∀ v ∈ e.toFinset, ∀ w ∈ e.toFinset, cut v = cut w

def PurePacking (E : Finset (Sym2 K)) (Q : Finset (Finset (Sym2 K))) : Prop :=
  (∀ T ∈ Q, IsPureTriangle E T) ∧ (↑Q : Set (Finset (Sym2 K))).PairwiseDisjoint id

def ResidualCut (K : Type*) [DecidableEq K] [Fintype K] : Prop :=
  ∀ E ⊆ (cliqueEdges : Finset (Sym2 K)), ∀ Q, PurePacking E Q →
    (∀ Z, PurePacking E Z → Z.card ≤ Q.card) →
    (cliqueEdges : Finset (Sym2 K)).card + 2*Q.card + 1 ≤ 2*E.card →
    ∃ cut, (internal E cut).card ≤ 2*Q.card

end
end TuzaSplit.SplitResidual

namespace TuzaSplit.Entropy58Budget

set_option exponentiation.threshold 4000

noncomputable def freezeNat (n : ℕ) : ℕ :=
  Classical.choose (show ∃ v, v = n from ⟨n,rfl⟩)

noncomputable def classes : ℕ → ℕ
  | 0 => 2^102
  | i+1 => freezeNat (2^(2^742 * (classes i)^2))

noncomputable def cutoff : ℕ := (2^600 * 2^369) * (classes 53)^3

noncomputable def cliqueCutoff : ℕ := (cutoff+17)/18

attribute [irreducible] classes

end TuzaSplit.Entropy58Budget

namespace TuzaSplit.Entropy93

noncomputable def freeze (x : ℕ) : ℕ :=
  Classical.choose (show ∃ y, y = x from ⟨x,rfl⟩)

noncomputable def twr : ℕ → ℕ
  | 0 => 1
  | n+1 => freeze (2 ^ twr n)

end TuzaSplit.Entropy93

namespace TuzaSplitMilestone
open TuzaSplit.SplitResidual
universe u

theorem eventual_split :
    ∃ n₀ : ℕ, ∀ (K : Type) (I : Type u) [DecidableEq K] [DecidableEq I]
      [Fintype K] [Fintype I], n₀ ≤ Fintype.card K → ∀ N : I → Finset K,
        ∃ P C, Packing N P ∧ Covers N C ∧ C.card ≤ 2 * P.card :=
  by sorry

theorem eventual_residual_cut :
    ∃ n₀ : ℕ, ∀ (V : Type) [DecidableEq V] [Fintype V],
      n₀ ≤ Fintype.card V → ResidualCut V :=
  by sorry

theorem split_at_reference_cutoff {K : Type} {I : Type u} [DecidableEq K] [DecidableEq I]
    [Fintype K] [Fintype I] (hn : TuzaSplit.Entropy58Budget.cliqueCutoff ≤ Fintype.card K)
    (N : I → Finset K) :
    ∃ P C, Packing N P ∧ Covers N C ∧ C.card ≤ 2 * P.card :=
  by sorry

theorem split_at_tower58 {K : Type} {I : Type u} [DecidableEq K] [DecidableEq I]
    [Fintype K] [Fintype I] (hn : TuzaSplit.Entropy93.twr 58 ≤ Fintype.card K)
    (N : I → Finset K) :
    ∃ P C, Packing N P ∧ Covers N C ∧ C.card ≤ 2 * P.card :=
  by sorry


end TuzaSplitMilestone
