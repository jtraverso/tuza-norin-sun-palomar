module

public import Mathlib.Tactic

@[expose] public section


namespace TuzaSplit.HighBandNumbers

theorem front (n r e price l d w σ : ℝ)
    (hn : 10^21 ≤ n) (hr : 0 ≤ r) (he : e ≤ n^2/2)
    (hdensity : n^2+4*r ≤ 4*e+n) (hhalf : 4*r ≤ e)
    (hgap : price ≤ r+n^2/10^22)
    (hσ : 2*σ ≤ 12*(price-r)+n) (hd : 4*d/10^11 ≤ σ)
    (hl : e ≤ l+3*price+8*e/10^11)
    (hw : 3*e ≤ w+3*price+8*e/10^11+2*d) :
    d ≤ 3*n^2/10^11 ∧ n^2 ≤ 20*l ∧ 3*n^2 ≤ 4*w+n^2/10^8 := by
  have hn' : 0 ≤ n := by linarith
  have hn2 : n ≤ n^2/10^21 := by
    nlinarith only [mul_nonneg hn' (sub_nonneg.mpr hn)]
  have hd' : d ≤ 3*n^2/10^11 := by linarith [sq_nonneg n]
  exact ⟨hd',
    by linarith only [hr,he,hdensity,hhalf,hgap,hl,hn2,sq_nonneg n],
    by linarith only [he,hdensity,hgap,hw,hn2,hd',sq_nonneg n]⟩

theorem impossible_cut (n r e price l d p s b : ℝ)
    (hn : 10^21 ≤ n) (hp : n ≤ 256000000*p) (hs : n ≤ 50*s)
    (hden : n^2+4*r ≤ 4*e+n) (he : e ≤ n^2/2)
    (hgap : price ≤ r+n^2/10^22) (hd : d ≤ 3*n^2/10^11)
    (hl : e ≤ l+3*price+8*e/10^11)
    (hcut : 4*(b+l)+4*p*(s+2) ≤ n^2+4*d) (hbad : 2*r < b) :
    False := by
  have hn' : 0 < n := by linarith
  have hn2 : n ≤ n^2/10^21 := by
    nlinarith only [mul_nonneg hn'.le (sub_nonneg.mpr hn)]
  have hp' : 0 ≤ p := by linarith
  have hprod : n^2/12800000000 ≤ p*s := by
    nlinarith only [mul_nonneg hp' (sub_nonneg.mpr hs),
      mul_nonneg hn'.le (sub_nonneg.mpr hp)]
  linarith [sq_pos_of_pos hn']

#print axioms front
#print axioms impossible_cut

end TuzaSplit.HighBandNumbers
