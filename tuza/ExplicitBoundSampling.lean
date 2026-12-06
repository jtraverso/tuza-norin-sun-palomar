module

public import ResidualGraph
public import Mathlib.Data.Finset.Powerset

public section

namespace TuzaSplit.ExplicitBound

open Finset SimpleGraph SplitResidual ResidualGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A triangle packing supported in the indicated block, written in vertex coordinates. -/
@[expose] def BlockPacking (E : Finset (Sym2 V)) (B : Finset V) (P : Finset (Finset V)) : Prop :=
  (∀ T ∈ P, T ∈ (graph E).cliqueFinset 3 ∧ T ⊆ B) ∧
    (↑P : Set (Finset V)).Pairwise (fun T U => (T ∩ U).card ≤ 1)

/-- Pair-disjoint blocks use disjoint physical edges. Their local packings
therefore combine with no loss in size. -/
theorem combine_block_packings {E : Finset (Sym2 V)} {ι : Type*}
    (indices : Finset ι) (block : ι → Finset V) (packing : ι → Finset (Finset V))
    (pairDisjoint : (↑indices : Set ι).Pairwise (fun i j => (block i ∩ block j).card ≤ 1))
    (localPacking : ∀ i ∈ indices, BlockPacking E (block i) (packing i)) :
    ∃ P, PurePacking E P ∧ P.card = ∑ i ∈ indices, (packing i).card := by
  classical
  have crossing {i j} (hi : i ∈ indices) (hj : j ∈ indices) (hne : i ≠ j)
      {T U} (hT : T ∈ packing i) (hU : U ∈ packing j) : (T ∩ U).card ≤ 1 := by
    apply le_trans (card_le_card (s := T ∩ U) (t := block i ∩ block j) ?_)
      (pairDisjoint hi hj hne)
    intro v hv
    exact mem_inter.mpr ⟨(localPacking i hi |>.1 T hT).2 (mem_inter.mp hv).1,
      (localPacking j hj |>.1 U hU).2 (mem_inter.mp hv).2⟩
  have familiesDisjoint : (↑indices : Set ι).PairwiseDisjoint packing := by
    intro i hi j hj hne
    apply Finset.disjoint_left.mpr
    intro T hT hT'
    have h := crossing hi hj hne hT hT'
    have hcard := (mem_cliqueFinset_iff.mp ((localPacking i hi).1 T hT).1).2
    simp [hcard] at h
  let Q := indices.biUnion packing
  have hQ : Q ⊆ (graph E).cliqueFinset 3 := by
    intro T hT
    obtain ⟨i, hi, hTi⟩ := mem_biUnion.mp hT
    exact ((localPacking i hi).1 T hTi).1
  have hsep : ∀ T ∈ Q, ∀ U ∈ Q, T ≠ U → (T ∩ U).card ≤ 1 := by
    intro T hT U hU hne
    obtain ⟨i, hi, hTi⟩ := mem_biUnion.mp hT
    obtain ⟨j, hj, hUj⟩ := mem_biUnion.mp hU
    by_cases h : i = j
    · subst j
      exact (localPacking i hi).2 hTi hUj hne
    · exact crossing hi hj h hTi hUj
  obtain ⟨hp, hc⟩ := of_vertex_packing E Q hQ hsep
  exact ⟨Q.image triangleEdges, hp, hc.trans (card_biUnion familiesDisjoint)⟩

/-- Restriction to a uniformly sampled `s`-subset counts each packed triangle
in exactly `choose (|B|-3) (s-3)` samples. The expectation is left in
cross-multiplied form so no division is needed. -/
theorem block_restriction_sum {E : Finset (Sym2 V)} {B : Finset V} {P : Finset (Finset V)}
    (packing : BlockPacking E B P) (s : ℕ) (hs : 3 ≤ s)
    (maximum : Finset V → ℕ)
    (bounds : ∀ U ∈ B.powersetCard s, ∀ Q, BlockPacking E U Q → Q.card ≤ maximum U) :
    P.card * (B.card - 3).choose (s - 3) ≤ ∑ U ∈ B.powersetCard s, maximum U := by
  classical
  calc
    _ = ∑ _T ∈ P, (B.card - 3).choose (s - 3) := by simp
    _ = ∑ T ∈ P, ((B.powersetCard s).filter (T ⊆ ·)).card := by
      apply sum_congr rfl
      intro T hT
      obtain ⟨hclique, hsub⟩ := packing.1 T hT
      have hcard := (mem_cliqueFinset_iff.mp hclique).2
      rw [card_filter_powersetCard_subset T B s hsub (hcard ▸ hs), hcard]
    _ = ∑ U ∈ B.powersetCard s, (P.filter (· ⊆ U)).card := by
      simp only [card_eq_sum_ones, sum_filter]
      exact sum_comm
    _ ≤ _ := by
      apply sum_le_sum
      intro U hU
      apply bounds U hU
      refine ⟨?_, ?_⟩
      · intro T hT
        obtain ⟨ht, hsub⟩ := mem_filter.mp hT
        exact ⟨(packing.1 T ht).1, hsub⟩
      · intro T hT W hW hne
        exact packing.2 (mem_filter.mp hT).1 (mem_filter.mp hW).1 hne

omit [Fintype V] in
/-- Sampling a `q`-set and then an `s`-set inside it gives the uniform law
on `s`-sets. This identity is the unnormalized finite sum. -/
theorem nested_subset_sum (B : Finset V) (s q : ℕ) (hsq : s ≤ q)
    (f : Finset V → ℕ) :
    (∑ Q ∈ B.powersetCard q, ∑ U ∈ Q.powersetCard s, f U) =
      (B.card - s).choose (q - s) * ∑ U ∈ B.powersetCard s, f U := by
  classical
  calc
    _ = ∑ Q ∈ B.powersetCard q, ∑ U ∈ B.powersetCard s, if U ⊆ Q then f U else 0 := by
      apply sum_congr rfl
      intro Q hQ
      rw [← sum_filter]
      congr 1
      ext U
      simp only [mem_powersetCard, mem_filter]
      exact ⟨fun h => ⟨⟨h.1.trans (mem_powersetCard.mp hQ).1, h.2⟩, h.1⟩,
        fun h => ⟨h.2, h.1.2⟩⟩
    _ = ∑ U ∈ B.powersetCard s, ((B.powersetCard q).filter (U ⊆ ·)).card * f U := by
      rw [sum_comm]
      apply sum_congr rfl
      intro U _
      rw [← sum_filter]
      simp
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro U hU
      obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hU
      rw [card_filter_powersetCard_subset U B q hsub (hcard ▸ hsq), hcard]

/-- The aggregate restriction inequality for maximum packings on `q`-sets,
compared with the sum of maxima on `s`-sets. Taking `q = 9` gives the
subset comparison in (6). -/
theorem sampled_packing_restriction {E : Finset (Sym2 V)} (B : Finset V) (s q : ℕ)
    (hs : 3 ≤ s) (hsq : s ≤ q) (maximum : Finset V → ℕ)
    (witness : ∀ Q ∈ B.powersetCard q, ∃ P, BlockPacking E Q P ∧ P.card = maximum Q)
    (bounds : ∀ U ∈ B.powersetCard s, ∀ P, BlockPacking E U P → P.card ≤ maximum U) :
    (q - 3).choose (s - 3) * (∑ Q ∈ B.powersetCard q, maximum Q) ≤
      (B.card - s).choose (q - s) * (∑ U ∈ B.powersetCard s, maximum U) := by
  rw [← nested_subset_sum B s q hsq, mul_sum]
  apply sum_le_sum
  intro Q hQ
  obtain ⟨P, hp, hcard⟩ := witness Q hQ
  have h := block_restriction_sum hp s hs maximum (fun U hU =>
    bounds U (powersetCard_mono (mem_powersetCard.mp hQ).1 hU))
  rw [hcard, (mem_powersetCard.mp hQ).2, mul_comm] at h
  exact h

/-- Cross-multiplied comparison of the two uniform means, with the exact
ratio `choose s 3 / choose q 3` for the survival of a packed triangle. -/
theorem sampled_packing_choose_ratio {E : Finset (Sym2 V)} (B : Finset V) (s q : ℕ)
    (hsq : s ≤ q) (maximum : Finset V → ℕ)
    (witness : ∀ Q ∈ B.powersetCard q, ∃ P, BlockPacking E Q P ∧ P.card = maximum Q)
    (bounds : ∀ U ∈ B.powersetCard s, ∀ P, BlockPacking E U P → P.card ≤ maximum U) :
    B.card.choose s * s.choose 3 * (∑ Q ∈ B.powersetCard q, maximum Q) ≤
      B.card.choose q * q.choose 3 * (∑ U ∈ B.powersetCard s, maximum U) := by
  by_cases hs : 3 ≤ s
  · have hq : 0 < q.choose s := Nat.choose_pos hsq
    apply Nat.le_of_mul_le_mul_left (c := q.choose s) _ hq
    have h := Nat.mul_le_mul_left (B.card.choose s * q.choose 3)
      (sampled_packing_restriction (E := E) B s q hs hsq maximum witness bounds)
    calc
      _ = B.card.choose s * (q.choose s * s.choose 3) *
          (∑ Q ∈ B.powersetCard q, maximum Q) := by ac_rfl
      _ = (B.card.choose s * q.choose 3) *
          ((q - 3).choose (s - 3) * ∑ Q ∈ B.powersetCard q, maximum Q) := by
        rw [Nat.choose_mul (n := q) (k := s) hs]
        ac_rfl
      _ ≤ (B.card.choose s * q.choose 3) *
          ((B.card - s).choose (q - s) * ∑ U ∈ B.powersetCard s, maximum U) := h
      _ = (B.card.choose s * (B.card - s).choose (q - s)) * q.choose 3 *
          (∑ U ∈ B.powersetCard s, maximum U) := by ac_rfl
      _ = _ := by
        rw [← Nat.choose_mul (n := B.card) (k := q) hsq]
        ac_rfl
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hs), mul_zero, zero_mul]
    exact Nat.zero_le _

#print axioms combine_block_packings
#print axioms block_restriction_sum
#print axioms sampled_packing_restriction
#print axioms sampled_packing_choose_ratio

end TuzaSplit.ExplicitBound
