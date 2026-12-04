module

public import CoreBand
public import FractionalPrices
public import PriceCleanup
public import K4Extraction
public import BlockCutAssembly
public import HalfCut
public import HighBandNumbers

@[expose] public section


namespace TuzaSplit.HighBand

open Finset TuzaSplit.SplitResidual TuzaSplit.ResidualPrices TuzaSplit.PriceCleanup
open TuzaSplit.WeightedCore TuzaSplit.VertexReservations

universe u

variable {V : Type u} [DecidableEq V] [Fintype V]

/-- The dense band with a fractional cover of the same residual. The
denominator is fixed before the graph is chosen. -/
theorem cut_of_fractional_cover
    (ns : ∀ (U : Type u) [DecidableEq U] [Fintype U], NorinSun U)
    {E : Finset (Sym2 V)} (hE : E ⊆ cliqueEdges)
    {Q : Finset (Finset (Sym2 V))} (hq : PurePacking E Q)
    (hn : 10^21 ≤ Fintype.card V)
    (hsize : (Fintype.card V)^2 ≤ 1000000*Q.card)
    (hden : (cliqueEdges : Finset (Sym2 V)).card + 2*Q.card ≤ 2*E.card)
    (z : Sym2 V → ℝ) (hz : ∀ e ∈ E, 0 ≤ z e)
    (hcover : ∀ T, IsPureTriangle E T → 1 ≤ ∑ e ∈ T, z e)
    (hgap : (∑ e ∈ E, z e) ≤ (Q.card : ℝ)+(Fintype.card V : ℝ)^2/(2*10^22)) :
    ∃ c : V → Bool, (internal E c).card ≤ 2*Q.card := by
  classical
  let n := Fintype.card V
  let r := Q.card
  let M : ℕ := 10^23
  let t : ℕ := 4000000000000
  let w := FractionalPrices.integerPrice z M
  let D := expensive E w M t
  let J := E \ D
  let L := cheap E w M t
  let price := (∑ e ∈ E, (w e : ℝ))/(3*(M : ℝ))
  let σ := (∑ e ∈ E, (max 0 ((w e : ℤ)-M) : ℝ))/(M : ℝ)
  by_contra! hf
  have hdensN : n^2+4*r ≤ 4*E.card+n := by
    have h := CoreBand.two_clique_edges (V := V) (by omega)
    change 2*(cliqueEdges : Finset (Sym2 V)).card+n=n^2 at h
    change (cliqueEdges : Finset (Sym2 V)).card+2*r ≤ 2*E.card at hden
    omega
  have heN : 2*E.card ≤ n^2 := by
    have h := CoreBand.two_clique_edges (V := V) (by omega)
    change 2*(cliqueEdges : Finset (Sym2 V)).card+n=n^2 at h
    have hl := card_le_card hE
    omega
  have hhalfN : 4*r ≤ E.card := by
    obtain ⟨c,hc⟩ := HalfCut.half_cut E hE
    have hb := hf c
    change 2*r < (internal E c).card at hb
    omega
  have hnr : (10:ℝ)^21 ≤ n := by exact_mod_cast hn
  have he : (E.card : ℝ) ≤ (n : ℝ)^2/2 := by
    have h : 2*(E.card : ℝ) ≤ (n : ℝ)^2 := by exact_mod_cast heN
    linarith only [h]
  have hdenr : (n : ℝ)^2+4*(r : ℝ) ≤ 4*(E.card : ℝ)+(n : ℝ) := by exact_mod_cast hdensN
  obtain ⟨hcaps,htri,hround⟩ := FractionalPrices.round_cover E hE z M hz hcover
  change (∑ e ∈ E, (w e : ℝ)) ≤ 3*(M : ℝ)*(∑ e ∈ E, z e)+E.card at hround
  have hMeq : price*(3*(M : ℝ)) = ∑ e ∈ E, (w e : ℝ) :=
    div_mul_cancel₀ _ (by norm_num [M])
  have hSeq : σ*(M : ℝ) = ∑ e ∈ E, (max 0 ((w e : ℤ)-M) : ℝ) :=
    div_mul_cancel₀ _ (by norm_num [M])
  have hprice : price ≤ (r : ℝ)+(n : ℝ)^2/10^22 := by
    change (∑ e ∈ E, z e) ≤ (r : ℝ)+(n : ℝ)^2/(2*10^22) at hgap
    norm_num [M] at hround hMeq
    linarith only [hround,hMeq,hgap,he,sq_nonneg (n : ℝ)]
  have hexcess : 2*σ ≤ 12*(price-(r : ℝ))+(n : ℝ) := by
    have h := excess_if_unpaid (ns V) E hE w M r hcaps htri hf
    have h' := (Int.cast_le (R := ℝ)).mpr h
    push_cast at h'
    norm_num [M] at h' hMeq hSeq
    linarith only [h',hMeq,hSeq,hdenr]
  have hD : 4*(D.card : ℝ)/10^11 ≤ σ := by
    have h := expensive_mass E w M t
    have h' := (Int.cast_le (R := ℝ)).mpr h
    push_cast at h'
    change (t : ℝ)*(D.card : ℝ) ≤ ∑ e ∈ E, (max 0 ((w e : ℤ)-M) : ℝ) at h'
    norm_num [M,t] at h' hSeq
    linarith only [h',hSeq]
  have hL : L ⊆ J := cheap_survives E w M t
  have hLmass : (E.card : ℝ) ≤ (L.card : ℝ)+3*price+8*(E.card : ℝ)/10^11 := by
    have h : (M : ℝ)*(E.card : ℝ) ≤ (M : ℝ)*(L.card : ℝ)+
        (∑ e ∈ E, (w e : ℝ))+2*(t : ℝ)*(E.card : ℝ) := by
      exact_mod_cast cheap_mass E w M t
    norm_num [M,t] at h hMeq
    linarith only [h,hMeq]
  have hweight : 3*(E.card : ℝ) ≤ (weight J L (univ : Finset V) : ℝ)+
      3*price+8*(E.card : ℝ)/10^11+2*(D.card : ℝ) := by
    have hi : weight J L (univ : Finset V) = 2*J.card+L.card := by simp [weight,induced]
    rw [hi]
    push_cast
    have h : (M : ℝ)*(3*(E.card : ℝ)) ≤ (M : ℝ)*(2*(J.card : ℝ)+(L.card : ℝ))+
        (∑ e ∈ E, (w e : ℝ))+2*(t : ℝ)*(E.card : ℝ)+2*(M : ℝ)*(D.card : ℝ) := by
      exact_mod_cast residual_weight E w M t
    norm_num [M,t] at h hMeq
    linarith only [h,hMeq]
  obtain ⟨hDsmall,hLlarge,hW⟩ := HighBandNumbers.front (n : ℝ) (r : ℝ) (E.card : ℝ) price
    (L.card : ℝ) (D.card : ℝ) (weight J L (univ : Finset V) : ℝ) σ
    hnr (Nat.cast_nonneg _) he hdenr (by exact_mod_cast hhalfN) hprice hexcess hD hLmass hweight
  obtain ⟨R,hR,hRsize⟩ := packing_after_edge_deletion hq D
  have hRlarge : n^2 ≤ 2000000*R.card := by
    have hs : (n : ℝ)^2 ≤ 1000000*(r : ℝ) := by exact_mod_cast hsize
    have ht : (r : ℝ) ≤ (R.card : ℝ)+(D.card : ℝ) := by exact_mod_cast hRsize
    exact_mod_cast (show (n : ℝ)^2 ≤ 2000000*(R.card : ℝ) by
      linarith only [hs,ht,hDsmall,sq_nonneg (n : ℝ)])
  have hW' : 100000000*(3*n^2) ≤ 100000000*(4*weight J L (univ : Finset V))+n^2 := by
    exact_mod_cast (show 100000000*(3*(n : ℝ)^2) ≤
      100000000*(4*(weight J L (univ : Finset V) : ℝ))+(n : ℝ)^2 by linarith only [hW])
  have hJ : J ⊆ cliqueEdges := sdiff_subset.trans hE
  have hbare := cheap_edges_bare E w M t htri
  have hnpos : 0 < n := by change 10^21 ≤ n at hn; omega
  obtain ⟨B,hB,hdB,hBsize⟩ := K4Extraction.extract hJ hL hbare hR hnpos hRlarge hW'
  let p := (n+255999999)/256000000
  have hpl : n ≤ 256000000*p := by dsimp [p]; omega
  have hpu : 128000000*p ≤ n := by
    change 10^21 ≤ n at hn
    dsimp [p]
    omega
  have hpB : p ≤ B.card := by
    change n ≤ 256000000*B.card at hBsize
    dsimp [p]
    omega
  obtain ⟨C,hC,hCsize⟩ := exists_subset_card_eq hpB
  have hdC : (↑C : Set (Finset V)).PairwiseDisjoint id :=
    fun _ hx _ hy hn => hdB (hC hx) (hC hy) hn
  obtain ⟨S,hS,hdS,havoid,hSsize⟩ := reserve_outside_blocks L
    (fun e he => (mem_filter.mp (hJ (hL he))).2) C hdC
    (fun _ hT => (SimpleGraph.mem_cliqueFinset_iff.mp (hB (hC hT))).2)
  have hLs : n^2 ≤ 20*L.card := by exact_mod_cast hLlarge
  have hs' : n ≤ 40*(S.card+4*p) := by
    rw [hCsize] at hSsize
    apply Nat.le_of_mul_le_mul_left (c := n) _ hnpos
    calc
      n*n = n^2 := by ring
      _ ≤ 20*L.card := hLs
      _ ≤ 20*(2*n*(S.card+4*p)) := Nat.mul_le_mul_left 20 hSsize
      _ = _ := by ring
  have hs : n ≤ 50*S.card := by omega
  obtain ⟨c,hpay⟩ := BlockCutAssembly.paid_cut ns hJ hL hbare C (hC.trans hB) hdC S hS hdS havoid
  have hlift : (internal E c).card ≤ (internal J c).card+D.card := by
    apply (card_le_card (t := internal J c ∪ D) ?_).trans (card_union_le _ _)
    intro e he
    have h := mem_filter.mp he
    by_cases hd : e ∈ D
    · exact mem_union_right _ hd
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨h.1,hd⟩,h.2⟩)
  rw [hCsize] at hpay
  have hpay' : 4*((internal E c).card+L.card)+4*p*(S.card+2) ≤ n^2+4*D.card := by
    change 4*((internal J c).card+L.card)+4*p*(S.card+2) ≤ n^2 at hpay
    omega
  exact HighBandNumbers.impossible_cut (n : ℝ) (r : ℝ) (E.card : ℝ) price
    (L.card : ℝ) (D.card : ℝ) (p : ℝ) (S.card : ℝ) ((internal E c).card : ℝ) hnr
    (by exact_mod_cast hpl) (by exact_mod_cast hs) hdenr he hprice hDsmall hLmass
    (by exact_mod_cast hpay') (by exact_mod_cast hf c)

#print axioms cut_of_fractional_cover

end TuzaSplit.HighBand
