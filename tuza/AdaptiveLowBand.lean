module

public import AdaptiveHoleSurface
public import AdaptiveHoleNumbers

@[expose] public section


namespace TuzaSplit.AdaptiveHolePeel

open Finset SplitResidual ResidualPrices PackingLeave CoreBand

/-- The full integral band joins the previous small-packing theorem
to the quantitative price-cut theorem at 1/340. -/
theorem low_residual_band_340 {V : Type*} [DecidableEq V] [Fintype V]
    (ns : NorinSun V) (hn : 30000000 ≤ Fintype.card V) :
    LargeCliqueBands.ResidualBand (fun n r => 340*r ≤ n^2) V := by
  intro E hE Q hq hm hd hr
  by_cases small : 1000000*Q.card ≤ (Fintype.card V)^2
  · exact low_residual_band (by omega) E hE Q hq hm hd small
  let H := leave E Q
  let n := Fintype.card V
  have np : (0:ℕ)<n := by dsimp [n]; omega
  have hcl := two_clique_edges (V:=V) np
  have he := card_leave hq
  obtain ⟨a,u,b,han,hs,hl,hc,cut,hcut⟩ := surface ns hE hq hm
  have den : n^2 ≤ 4*H.card+8*Q.card+n := by
    change H.card+3*Q.card=E.card at he
    change 2*(cliqueEdges : Finset (Sym2 V)).card+n=n^2 at hcl
    omega
  have h25 : 25*n ≤ Q.card := by
    change ¬1000000*Q.card ≤ n^2 at small
    have hn' : 25000000 ≤ n := by change 30000000 ≤ n at hn; omega
    nlinarith only [Nat.mul_le_mul_right n hn',small]
  have D : (n:ℝ)^2/4-H.card ≤ 201*(Q.card:ℝ)/100 := by
    have h1 : (n:ℝ)^2 ≤ 4*H.card+8*Q.card+n := by exact_mod_cast den
    have h2 : 25*(n:ℝ) ≤ Q.card := by exact_mod_cast h25
    linarith
  have b' : (b:ℝ) ≤ (n:ℝ)^2/4-H.card := by
    have h : 4*((b:ℝ)+H.card) ≤ (n:ℝ)^2 := by exact_mod_cast hs
    linarith
  have h := AdaptiveHoleNumbers.payments n Q.card a u b u.sqrt
    (by exact_mod_cast (show 1000≤n by change 30000000 ≤ n at hn; omega))
    (by exact_mod_cast (show 0<Q.card by omega))
    (by exact_mod_cast hr) (Nat.cast_nonneg _) (by exact_mod_cast han)
    (Nat.cast_nonneg _) (by exact_mod_cast Nat.sqrt_le' u) (b'.trans D)
    (hl.trans (by linarith only [D])) (by exact_mod_cast hc)
  have hpay : a*u.sqrt+a^2 ≤ Q.card := by exact_mod_cast h
  exact ⟨cut,by omega⟩

#print axioms low_residual_band_340

end TuzaSplit.AdaptiveHolePeel
