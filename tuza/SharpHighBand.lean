module

public import HighBand
public import SharpCoreComposition

@[expose] public section


namespace TuzaSplit.SharpHighBand

open Finset TuzaSplit.SplitResidual TuzaSplit.ResidualPrices TuzaSplit.PriceCleanup
open TuzaSplit.WeightedCore TuzaSplit.VertexReservations

universe u
variable {V : Type u} [DecidableEq V] [Fintype V]

noncomputable def blockRate : ℝ := 119474/(10^6*113)
noncomputable def triangleRate : ℝ := 504991/(10^6*113)
noncomputable def matchingRate : ℝ := 1209/20000
def denom : ℕ := 113*10^7*10^12
def deviation : ℕ := 36582*10^12

/-- All four normalized estimates for the same graph. Here `x=n²`,
`w` is twice the retained edge count plus the number of cheap marks,
and the last two estimates pay the ceiling and the restoration. -/
theorem cut_arithmetic (x n e r d l w surv sum excess : ℝ)
    (hx : 0 < x) (hn : 1500000000000*n ≤ x)
    (he : 2*e ≤ x) (hr : x ≤ 113*r) (hden : x+4*r ≤ 4*e+n)
    (half : 4*r ≤ e) (survives : r ≤ surv+d)
    (rounds : sum ≤ 3*(denom : ℝ)*(r+x/5900000000)+e)
    (control : 2*excess ≤ 4*sum-4*(denom : ℝ)*(e+2*r)+(denom : ℝ)*x)
    (charges : (deviation : ℝ)*d ≤ excess)
    (marks : (denom : ℝ)*e ≤ (denom : ℝ)*l+sum+2*(deviation : ℝ)*e)
    (weight : w=2*(e-d)+l) :
    x*(4*blockRate+3*triangleRate) ≤ 2*surv ∧
    3*x+8*blockRate*x < 4*w+triangleRate*(2*(1-4*blockRate)-3*triangleRate)*x ∧
    matchingRate*x+4*(blockRate*x+n) ≤ l ∧
    x/4+d-l-2*r < blockRate*matchingRate*x := by
  norm_num [denom,deviation] at rounds control charges marks
  have hd : d ≤ (31425/10^9)*x := by
    linarith only [rounds,control,charges,hden,he,hn,hx]
  have hl : e-3*r ≤ l+(32375/10^9)*x := by
    linarith only [marks,rounds,he,hx]
  norm_num [blockRate,triangleRate,matchingRate]
  exact ⟨by linarith only [survives,hr,hd,hx],
    by linarith only [weight,hl,hd,hden,hn,hx],
    by linarith only [hl,half,hden,hr,hn,hx],
    by linarith only [hl,hd,hden,hn,hx]⟩

#print axioms cut_arithmetic

/-- A budget may choose all three reservation rates after seeing the edge and
packing counts. The resulting rates are then used for a single cut. -/
def Rates (x n r' l d w r : ℝ) : Prop := ∃ b t s : ℝ,
    0 ≤ b ∧ 0 ≤ t ∧ 0 ≤ s ∧
    x*(4*b+3*t) ≤ 2*r' ∧
    3*x+8*b*x < 4*w+t*(2*(1-4*b)-3*t)*x ∧
    s*x+4*(b*x+n) ≤ l ∧ x/4+d-l-2*r < b*s*x

def PriceBudget (den dev energy band : ℕ) : Prop :=
  ∀ x n e r d l w surv sum excess : ℝ,
  0 < x → 1500000000000*n ≤ x → 2*e ≤ x → x ≤ (band : ℝ)*r →
  x+4*r ≤ 4*e+n → 4*r ≤ e → r ≤ surv+d →
  sum ≤ 3*(den : ℝ)*(r+x/(energy : ℝ))+e →
  2*excess ≤ 4*sum-4*(den : ℝ)*(e+2*r)+(den : ℝ)*x →
  (dev : ℝ)*d ≤ excess →
  (den : ℝ)*e ≤ (den : ℝ)*l+sum+2*(dev : ℝ)*e →
  w=2*(e-d)+l → Rates x n surv l d w r

/-- Realizes all the rates of a price budget in the same residual and
restores all expensive edges in that same cut. -/
theorem paid_of_budget {den dev energy band : ℕ} (budget : PriceBudget den dev energy band)
    (ns : ∀ (U : Type u) [DecidableEq U] [Fintype U], NorinSun U)
    {E : Finset (Sym2 V)} (hE : E ⊆ cliqueEdges)
    {Q : Finset (Finset (Sym2 V))} (hq : PurePacking E Q)
    (hn : 1500000000000 ≤ Fintype.card V)
    (hsize : (Fintype.card V)^2 ≤ band*Q.card)
    (hden : (cliqueEdges : Finset (Sym2 V)).card + 2*Q.card ≤ 2*E.card)
    (z : Sym2 V → ℝ) (hz : ∀ e ∈ E, 0 ≤ z e)
    (hcover : ∀ T, IsPureTriangle E T → 1 ≤ ∑ e ∈ T, z e)
    (hgap : (∑ e ∈ E, z e) ≤ (Q.card : ℝ)+(Fintype.card V : ℝ)^2/(energy : ℝ)) :
    ∃ c : V → Bool, (internal E c).card ≤ 2*Q.card := by
  classical
  let n := Fintype.card V
  let N : ℝ := n
  let w := FractionalPrices.integerPrice z den
  let D := expensive E w den dev
  let J := E \ D
  let L := cheap E w den dev
  have hnpos : 0 < n := by change 1500000000000 ≤ n at hn; omega
  have hN : (0 : ℝ) < N := by dsimp only [N]; exact_mod_cast hnpos
  have hn' : 1500000000000 ≤ N := by dsimp only [N,n]; exact_mod_cast hn
  obtain ⟨hcaps,htri,hround⟩ := FractionalPrices.round_cover E hE z den hz hcover
  change (∑ e ∈ E, (w e : ℝ)) ≤ 3*(den : ℝ)*(∑ e ∈ E, z e)+E.card at hround
  obtain ⟨R,hR,hRsize⟩ := packing_after_edge_deletion hq D
  by_contra! hf
  have idn := CoreBand.two_clique_edges (V := V) (by omega)
  change 2*(cliqueEdges : Finset (Sym2 V)).card+n=n^2 at idn
  have se := card_le_card hE
  have hhalf : 4*Q.card ≤ E.card := by
    obtain ⟨c,hc⟩ := HalfCut.half_cut E hE
    have hb := hf c
    omega
  have de : n^2+4*Q.card ≤ 4*E.card+n := by omega
  have es : 2*E.card ≤ n^2 := by omega
  have cost := excess_if_unpaid (ns V) E hE w den Q.card hcaps htri hf
  have ec := (Int.cast_le (R := ℝ)).mpr cost
  push_cast at ec
  have dm := (Int.cast_le (R := ℝ)).mpr (expensive_mass E w den dev)
  push_cast at dm
  change (dev : ℝ)*(D.card : ℝ) ≤ _ at dm
  have lm : (den : ℝ)*(E.card : ℝ) ≤ (den : ℝ)*(L.card : ℝ)+
      (∑ e ∈ E, (w e : ℝ))+2*(dev : ℝ)*(E.card : ℝ) := by
    exact_mod_cast cheap_mass E w den dev
  have dep : J.card+D.card=E.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have Wi : weight J L univ = 2*J.card+L.card := by simp [weight,induced]
  have wr : (weight J L univ : ℝ) = 2*((E.card : ℝ)-(D.card : ℝ))+(L.card : ℝ) := by
    have a : (J.card : ℝ)+(D.card : ℝ)=(E.card : ℝ) := by exact_mod_cast dep
    have b : (weight J L univ : ℝ)= 2*(J.card : ℝ)+(L.card : ℝ) := by exact_mod_cast Wi
    linarith only [a,b]
  have rr : (∑ e ∈ E, (w e : ℝ)) ≤ 3*(den : ℝ)*((Q.card : ℝ)+N^2/(energy : ℝ))+E.card :=
    hround.trans (add_le_add (mul_le_mul_of_nonneg_left hgap
      (mul_nonneg (by norm_num) (Nat.cast_nonneg den) : (0 : ℝ) ≤ 3*(den : ℝ))) le_rfl)
  obtain ⟨br,tr,sr,hbr,htr,hsr,res,mass,marked,gain⟩ := budget (N^2) N (E.card : ℝ) (Q.card : ℝ)
    (D.card : ℝ) (L.card : ℝ) (weight J L univ : ℝ) (R.card : ℝ)
    (∑ e ∈ E, (w e : ℝ)) _ (sq_pos_of_pos hN) (by nlinarith only [mul_le_mul_of_nonneg_right hn' hN.le])
    (by dsimp only [N]; exact_mod_cast es) (by dsimp only [N,n]; exact_mod_cast hsize)
    (by dsimp only [N]; exact_mod_cast de) (by exact_mod_cast hhalf) (by exact_mod_cast hRsize)
    rr ec dm lm wr
  have hJ : J ⊆ cliqueEdges := sdiff_subset.trans hE
  have hL : L ⊆ J := cheap_survives E w den dev
  have hbare := cheap_edges_bare E w den dev htri
  obtain ⟨B,hB,hdB,hBsize⟩ := sharp_extract hJ hL hbare hR
    (b := br*N) (t := tr*N)
    (mul_nonneg htr hN.le) hnpos
    (by change N*(4*(br*N)+3*(tr*N)) ≤ _; linarith only [res])
    (by change 3*N^2+8*N*(br*N)<4*_+tr*N*(2*(N-4*(br*N))-3*(tr*N))
        linarith only [mass])
  let p := ⌈br*N⌉₊
  have hpB : p ≤ B.card := Nat.ceil_le.mpr hBsize
  have hpl : br*N ≤ (p : ℝ) := Nat.le_ceil _
  have hpu : (p : ℝ) ≤ br*N+1 := (Nat.ceil_lt_add_one (mul_nonneg
    hbr hN.le)).le
  obtain ⟨C,hC,hCsize⟩ := exists_subset_card_eq hpB
  have hdC : (↑C : Set (Finset V)).PairwiseDisjoint id :=
    fun _ hx _ hy hn => hdB (hC hx) (hC hy) hn
  have hCcard : (C.biUnion id).card = 4*p := by
    have h := card_vertices hdC (fun T hT => (SimpleGraph.mem_cliqueFinset_iff.mp (hB (hC hT))).2)
    simpa only [hCsize,Nat.mul_comm] using h
  obtain ⟨S,hS,hdS,havoid,hSsize⟩ := bare_matching_outside hJ hL hbare (C.biUnion id)
  rw [hCcard] at hSsize
  have hsreal : (L.card : ℝ) ≤ N*((S.card : ℝ)+4*(p : ℝ)) := by
    dsimp only [N,n]; exact_mod_cast hSsize
  have fill : sr*N ≤ (S.card : ℝ) := by
    apply le_of_mul_le_mul_left (a := N) _ hN
    nlinarith only [marked,hsreal,mul_le_mul_of_nonneg_left hpu hN.le]
  obtain ⟨c,hpaid⟩ := BlockCutAssembly.paid_cut ns hJ hL hbare C (hC.trans hB) hdC S hS hdS havoid
  have hlift : (internal E c).card ≤ (internal J c).card+D.card := by
    apply (card_le_card (t := internal J c ∪ D) ?_).trans (card_union_le _ _)
    intro e he
    obtain ⟨te,tc⟩ := mem_filter.mp he
    by_cases h : e ∈ D
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨te,h⟩,tc⟩)
  rw [hCsize] at hpaid
  have costr : 4*((internal J c).card+(L.card : ℝ))+4*(p : ℝ)*((S.card : ℝ)+2) ≤ N^2 := by
    dsimp only [N,n]; exact_mod_cast hpaid
  have lift : ((internal E c).card : ℝ) ≤ ((internal J c).card : ℝ)+(D.card : ℝ) := by exact_mod_cast hlift
  have neg : 2*(Q.card : ℝ) < (internal E c).card := by exact_mod_cast hf c
  have used := mul_le_mul hpl fill (mul_nonneg hsr hN.le) (Nat.cast_nonneg p)
  nlinarith only [gain,costr,lift,neg,used,Nat.cast_nonneg (α := ℝ) p]

/-- The strong upper band, at the published 59-level price tolerance. -/
theorem cut_of_fractional_cover
    (ns : ∀ (U : Type u) [DecidableEq U] [Fintype U], NorinSun U)
    {E : Finset (Sym2 V)} (hE : E ⊆ cliqueEdges)
    {Q : Finset (Finset (Sym2 V))} (hq : PurePacking E Q)
    (hn : 1500000000000 ≤ Fintype.card V)
    (hsize : (Fintype.card V)^2 ≤ 113*Q.card)
    (hden : (cliqueEdges : Finset (Sym2 V)).card + 2*Q.card ≤ 2*E.card)
    (z : Sym2 V → ℝ) (hz : ∀ e ∈ E, 0 ≤ z e)
    (hcover : ∀ T, IsPureTriangle E T → 1 ≤ ∑ e ∈ T, z e)
    (hgap : (∑ e ∈ E, z e) ≤ (Q.card : ℝ)+(Fintype.card V : ℝ)^2/5900000000) :
    ∃ c : V → Bool, (internal E c).card ≤ 2*Q.card := by
  apply paid_of_budget (den := denom) (dev := deviation) (energy := 5900000000)
    (band := 113) _ ns hE hq hn hsize hden z hz hcover hgap
  intro x n e r d l w surv sum excess hx hn he hr hd hh hsur hrd hco hde hma hwe
  exact ⟨blockRate,triangleRate,matchingRate,by norm_num [blockRate],
    by norm_num [triangleRate],by norm_num [matchingRate],
    cut_arithmetic x n e r d l w surv sum excess hx hn he hr hd hh hsur hrd hco hde hma hwe⟩

#print axioms paid_of_budget
#print axioms cut_of_fractional_cover

end TuzaSplit.SharpHighBand
