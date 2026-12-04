module

public import SharpHighBand

@[expose] public section


namespace TuzaSplit.SharpHighBand

open Finset TuzaSplit.SplitResidual TuzaSplit.ResidualPrices

universe u
variable {V : Type u} [DecidableEq V] [Fintype V]

/-- At lower packing density the leave has many more cheap marks,
so a smaller reservation of fours suffices. -/
theorem budget_340 : PriceBudget denom deviation 5900000000 340 := by
  intro x n e r d l w surv sum excess hx hn he hr hd hh hsur hrd hco hde hma hwe
  norm_num at hr
  by_cases high : x ≤ 113*r
  · exact ⟨blockRate,triangleRate,matchingRate,by norm_num [blockRate],
      by norm_num [triangleRate],by norm_num [matchingRate],
      cut_arithmetic x n e r d l w surv sum excess hx hn he high hd hh hsur hrd hco hde hma hwe⟩
  norm_num [denom,deviation] at hrd hco hde hma
  have dd : d ≤ (31425/10^9)*x := by linarith only [hrd,hco,hde,hd,he,hn,hx]
  have ll : e-3*r ≤ l+(32375/10^9)*x := by linarith only [hma,hrd,he,hx]
  refine ⟨3/10000,15/10000,22/100,by norm_num,by norm_num,by norm_num,?_,?_,?_,?_⟩
  · linarith only [hsur,hr,dd,hx]
  · linarith only [hwe,ll,dd,hd,hn,hx]
  · linarith only [ll,hd,high,hn,hx]
  · linarith only [ll,dd,hd,hn,hx]

/-- A larger tolerated gap covers the full range above the integral band.
The same threshold for individual prices works in each interval. -/
theorem budget_165 : PriceBudget (10^21) (75*10^15) 1100000000 165 := by
  intro x n e r d l w surv sum excess hx hn he hr hd hh hsur hrd hco hde hma hwe
  norm_num at hr
  norm_num at hrd hco hde hma
  have dd : d ≤ (72735/10^9)*x := by linarith only [hrd,hco,hde,hd,he,hn,hx]
  have ll : e-3*r ≤ l+(75004/10^9)*x := by linarith only [hma,hrd,he,hx]
  by_cases high : x ≤ 55*r
  · refine ⟨20/10000,88/10000,742/10000,by norm_num,by norm_num,by norm_num,?_,?_,?_,?_⟩
    · linarith only [hsur,high,dd,hx]
    · linarith only [hwe,ll,dd,hd,hn,hx]
    · linarith only [ll,hd,hh,hn,hx]
    · linarith only [ll,dd,hd,hn,hx]
  by_cases middle : x ≤ 130*r
  · refine ⟨72/100000,34/10000,21/100,by norm_num,by norm_num,by norm_num,?_,?_,?_,?_⟩
    · linarith only [hsur,middle,dd,hx]
    · linarith only [hwe,ll,dd,hd,hn,hx]
    · linarith only [ll,hd,high,hn,hx]
    · linarith only [ll,dd,hd,hn,hx]
  refine ⟨65/100000,31/10000,23/100,by norm_num,by norm_num,by norm_num,?_,?_,?_,?_⟩
  · linarith only [hsur,hr,dd,hx]
  · linarith only [hwe,ll,dd,hd,hn,hx]
  · linarith only [ll,hd,middle,hn,hx]
  · linarith only [ll,dd,hd,hn,hx]

theorem cut_of_fractional_cover_340
    (ns : ∀ (U : Type u) [DecidableEq U] [Fintype U], NorinSun U)
    {E : Finset (Sym2 V)} (hE : E ⊆ cliqueEdges)
    {Q : Finset (Finset (Sym2 V))} (hq : PurePacking E Q)
    (hn : 1500000000000 ≤ Fintype.card V)
    (hsize : (Fintype.card V)^2 ≤ 340*Q.card)
    (hden : (cliqueEdges : Finset (Sym2 V)).card + 2*Q.card ≤ 2*E.card)
    (z : Sym2 V → ℝ) (hz : ∀ e ∈ E, 0 ≤ z e)
    (hcover : ∀ T, IsPureTriangle E T → 1 ≤ ∑ e ∈ T, z e)
    (hgap : (∑ e ∈ E, z e) ≤ (Q.card : ℝ)+(Fintype.card V : ℝ)^2/5900000000) :
    ∃ c : V → Bool, (internal E c).card ≤ 2*Q.card := paid_of_budget budget_340 ns hE hq hn hsize hden z hz hcover hgap

theorem cut_of_fractional_cover_165
    (ns : ∀ (U : Type u) [DecidableEq U] [Fintype U], NorinSun U)
    {E : Finset (Sym2 V)} (hE : E ⊆ cliqueEdges)
    {Q : Finset (Finset (Sym2 V))} (hq : PurePacking E Q)
    (hn : 1500000000000 ≤ Fintype.card V)
    (hsize : (Fintype.card V)^2 ≤ 165*Q.card)
    (hden : (cliqueEdges : Finset (Sym2 V)).card + 2*Q.card ≤ 2*E.card)
    (z : Sym2 V → ℝ) (hz : ∀ e ∈ E, 0 ≤ z e)
    (hcover : ∀ T, IsPureTriangle E T → 1 ≤ ∑ e ∈ T, z e)
    (hgap : (∑ e ∈ E, z e) ≤ (Q.card : ℝ)+(Fintype.card V : ℝ)^2/1100000000) :
    ∃ c : V → Bool, (internal E c).card ≤ 2*Q.card := paid_of_budget budget_165 ns hE hq hn hsize hden z hz hcover hgap

#print axioms budget_340
#print axioms budget_165
#print axioms cut_of_fractional_cover_340
#print axioms cut_of_fractional_cover_165

end TuzaSplit.SharpHighBand
