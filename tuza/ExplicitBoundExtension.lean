module

public import ExplicitBoundSaturation
public import ResidualGraph
public import LargeCliqueBands

public section

namespace TuzaSplit.ExplicitBound

open Finset TuzaSplit.SplitResidual
open scoped Sym2

variable {K : Type*} [DecidableEq K]

private def oldVertex : K ↪ Option K := ⟨some, fun _ _ h => Option.some.inj h⟩
private abbrev oldEdge : Sym2 K ↪ Sym2 (Option K) := oldVertex.sym2Map
private abbrev oldTriangle : Finset (Sym2 K) ↪ Finset (Sym2 (Option K)) :=
  (Finset.mapEmbedding oldEdge).toEmbedding
private def spoke : K ↪ Sym2 (Option K) :=
  ⟨fun v => s(none, some v), fun _ _ h => by simpa [Sym2.eq_iff] using h⟩

omit [DecidableEq K] in
@[simp] private theorem oldEdge_mk (a b : K) : oldEdge s(a,b) = s(some a,some b) := rfl

def independentExtension (E : Finset (Sym2 K)) (A : Finset K) : Finset (Sym2 (Option K)) :=
  E.map oldEdge ∪ A.map spoke

omit [DecidableEq K] in
private theorem spoke_is_new (e : Sym2 K) (v : K) : oldEdge e ≠ spoke v := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    change s(some x,some y) ≠ s(none,some v)
    simp

@[simp] private theorem old_mem_extension {E : Finset (Sym2 K)} {A : Finset K} {e : Sym2 K} :
    oldEdge e ∈ independentExtension E A ↔ e ∈ E := by
  rw [independentExtension, mem_union, mem_map']
  refine or_iff_left ?_
  intro h
  obtain ⟨v, _, hv⟩ := mem_map.mp h
  exact spoke_is_new e v hv.symm

@[simp] private theorem spoke_mem_extension {E : Finset (Sym2 K)} {A : Finset K} {v : K} :
    spoke v ∈ independentExtension E A ↔ v ∈ A := by
  rw [independentExtension, mem_union, mem_map']
  refine or_iff_right ?_
  intro h
  obtain ⟨e, _, hEq⟩ := mem_map.mp h
  exact spoke_is_new e v hEq

private theorem map_pure (a b c : K) :
    (SplitResidual.pure a b c).map oldEdge = SplitResidual.pure (some a) (some b) (some c) := by
  simp only [SplitResidual.pure, map_insert, map_singleton, oldEdge_mk]

private theorem triangle_avoids_new {E : Finset (Sym2 K)} {A : Finset K}
    (hind : ∀ u ∈ A, ∀ v ∈ A, s(u,v) ∉ E)
    {a b c : Option K} (hab : a ≠ b) (hac : a ≠ c)
    (h₁ : s(a,b) ∈ independentExtension E A)
    (h₂ : s(a,c) ∈ independentExtension E A)
    (h₃ : s(b,c) ∈ independentExtension E A) : a ≠ none := by
  intro ha
  subst a
  cases b with
  | none => exact hab rfl
  | some b =>
    cases c with
    | none => exact hac rfl
    | some c =>
      have hb : b ∈ A := spoke_mem_extension.mp h₁
      have hc : c ∈ A := spoke_mem_extension.mp h₂
      exact hind b hb c hc (old_mem_extension.mp h₃)

private theorem triangle_from_old {E : Finset (Sym2 K)} {A : Finset K}
    (hind : ∀ u ∈ A, ∀ v ∈ A, s(u,v) ∉ E) {T : Finset (Sym2 (Option K))}
    (hT : IsPureTriangle (independentExtension E A) T) :
    ∃ S, oldTriangle S = T ∧ IsPureTriangle E S := by
  obtain ⟨hsub, a, b, c, hab, hac, hbc, rfl⟩ := hT
  have h₁ : s(a,b) ∈ independentExtension E A := hsub (by simp [SplitResidual.pure])
  have h₂ : s(a,c) ∈ independentExtension E A := hsub (by simp [SplitResidual.pure])
  have h₃ : s(b,c) ∈ independentExtension E A := hsub (by simp [SplitResidual.pure])
  have ha := triangle_avoids_new hind hab hac h₁ h₂ h₃
  have hb := triangle_avoids_new hind hab.symm hbc (Sym2.eq_swap ▸ h₁) h₃ h₂
  have hc := triangle_avoids_new hind hac.symm hbc.symm (Sym2.eq_swap ▸ h₂) (Sym2.eq_swap ▸ h₃) h₁
  cases a with
  | none => exact (ha rfl).elim
  | some a =>
    cases b with
    | none => exact (hb rfl).elim
    | some b =>
      cases c with
      | none => exact (hc rfl).elim
      | some c =>
        refine ⟨SplitResidual.pure a b c, map_pure a b c, ?_, a, b, c, ?_, ?_, ?_, rfl⟩
        · intro e he
          apply old_mem_extension.mp
          apply hsub
          rw [← map_pure]
          exact mem_map_of_mem oldEdge he
        · exact fun h => hab (congrArg some h)
        · exact fun h => hac (congrArg some h)
        · exact fun h => hbc (congrArg some h)

theorem independent_extension_packing {E : Finset (Sym2 K)} {A : Finset K}
    (hind : ∀ u ∈ A, ∀ v ∈ A, s(u,v) ∉ E)
    {P : Finset (Finset (Sym2 (Option K)))} (hP : PurePacking (independentExtension E A) P) :
    ∃ Q, PurePacking E Q ∧ Q.card = P.card := by
  let Q := P.preimage oldTriangle oldTriangle.injective.injOn
  have hQmap : Q.map oldTriangle = P := by
    ext T
    rw [mem_map]
    constructor
    · rintro ⟨S, hS, rfl⟩
      exact mem_preimage.mp hS
    · intro hT
      obtain ⟨S, rfl, _⟩ := triangle_from_old hind (hP.1 T hT)
      exact ⟨S, mem_preimage.mpr hT, rfl⟩
  refine ⟨Q, ⟨fun S hS => ?_, fun S hS T hT hST => ?_⟩, ?_⟩
  · obtain ⟨U, hU, htri⟩ := triangle_from_old hind (hP.1 (oldTriangle S) (mem_preimage.mp hS))
    exact oldTriangle.injective hU ▸ htri
  · apply disjoint_left.mpr
    intro e heS heT
    exact disjoint_left.mp (hP.2 (mem_preimage.mp hS) (mem_preimage.mp hT)
      (fun h => hST (oldTriangle.injective h))) (mem_map_of_mem oldEdge heS) (mem_map_of_mem oldEdge heT)
  · rw [← hQmap, card_map]

/-- If the next order satisfies the residual implication, adjoining one vertex
with independent neighbors bounds the edge excess at the current failure. -/
theorem independent_extension_excess_of_bounded [Fintype K] {E : Finset (Sym2 K)}
    {Q : Finset (Finset (Sym2 K))} {A : Finset K} (hQ : ResidualFailure E Q)
    (hind : ∀ u ∈ A, ∀ v ∈ A, s(u,v) ∉ E)
    (hnext : LargeCliqueBands.ResidualBand (fun _ r => r ≤ Q.card) (Option K)) :
    2 * (E.card + A.card) ≤ (Fintype.card K + 1).choose 2 + 2 * Q.card := by
  obtain ⟨hE, _, hqmax, _, hcut⟩ := hQ
  let F := independentExtension E A
  have hF : F ⊆ cliqueEdges := by
    intro e he
    rcases mem_union.mp he with hOld | hSpoke
    · obtain ⟨a, ha, rfl⟩ := mem_map.mp hOld
      exact mem_filter.mpr ⟨mem_univ _, fun h =>
        (mem_filter.mp (hE ha)).2 ((Sym2.isDiag_map oldVertex.injective).mp h)⟩
    · obtain ⟨v, _, rfl⟩ := mem_map.mp hSpoke
      change s(none,some v) ∈ (cliqueEdges : Finset (Sym2 (Option K)))
      simp [cliqueEdges]
  have hcard : F.card = E.card + A.card := by
    change (E.map oldEdge ∪ A.map spoke).card = _
    rw [card_union_of_disjoint, card_map, card_map]
    apply disjoint_left.mpr
    intro z he ha
    obtain ⟨e, _, rfl⟩ := mem_map.mp he
    obtain ⟨v, _, hv⟩ := mem_map.mp ha
    exact spoke_is_new e v hv.symm
  have hfull : (cliqueEdges : Finset (Sym2 (Option K))).card =
      (Fintype.card K + 1).choose 2 := by
    rw [TuzaSplit.ResidualGraph.card_cliqueEdges, Fintype.card_option]
  obtain ⟨P, hP, hpmax⟩ := pure_maximum_exists F
  obtain ⟨S, hS, hSP⟩ := independent_extension_packing hind hP
  have hpq : P.card ≤ Q.card := hSP ▸ hqmax S hS
  by_contra! hexcess
  obtain ⟨cut, hpcut⟩ := hnext F hF P hP hpmax (by omega) hpq
  have hsub : (internal E (fun v => cut (some v))).map oldEdge ⊆ internal F cut := by
    intro a ha
    obtain ⟨e, he, rfl⟩ := mem_map.mp ha
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [oldEdge_mk, mem_internal_pair]
      rw [mem_internal_pair] at he
      exact ⟨old_mem_extension.mpr he.1, he.2⟩
  have hle := card_le_card hsub
  rw [card_map] at hle
  have hgt := hcut (fun v => cut (some v))
  omega

theorem independent_extension_excess [Fintype K] {E : Finset (Sym2 K)}
    {Q : Finset (Finset (Sym2 K))} {A : Finset K} (hQ : ResidualFailure E Q)
    (hind : ∀ u ∈ A, ∀ v ∈ A, s(u,v) ∉ E) (hnext : ResidualCut (Option K)) :
    2 * (E.card + A.card) ≤ (Fintype.card K + 1).choose 2 + 2 * Q.card :=
  independent_extension_excess_of_bounded hQ hind (fun F hF P hP hmax hd _ =>
    hnext F hF P hP hmax hd)

/-- Descending induction with a density cap, as used by the predecessor
certificates. The enlargement never increases the normalized packing size. -/
theorem independent_extension_excess_in_band [Fintype K] {E : Finset (Sym2 K)}
    {Q : Finset (Finset (Sym2 K))} {A : Finset K} {a b : ℕ}
    (hQ : ResidualFailure E Q) (hind : ∀ u ∈ A, ∀ v ∈ A, s(u,v) ∉ E)
    (hcap : b * Q.card ≤ a * (Fintype.card K)^2)
    (hnext : LargeCliqueBands.ResidualBand (fun n r => b*r ≤ a*n^2) (Option K)) :
    2 * (E.card + A.card) ≤ (Fintype.card K + 1).choose 2 + 2 * Q.card := by
  apply independent_extension_excess_of_bounded hQ hind
  intro F hF P hP hmax hd hpq
  apply hnext F hF P hP hmax hd
  rw [Fintype.card_option]
  exact (Nat.mul_le_mul_left b hpq).trans (hcap.trans (Nat.mul_le_mul_left a
    (Nat.pow_le_pow_left (Nat.le_succ _) 2)))

#print axioms independent_extension_packing
#print axioms independent_extension_excess
#print axioms independent_extension_excess_in_band

end TuzaSplit.ExplicitBound
