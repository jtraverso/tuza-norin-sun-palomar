module

public import Mathlib.Tactic

@[expose] public section


namespace TuzaSplit.AdaptiveHoleNumbers

/-- Two uses of the same hole ledger. Variables P,A,W are r/n², a/n,
and floor(sqrt(u))/n; X,Y,B represent u/r, an/r, and b(H)/r. -/
theorem bootstrap (A P W X Y B N : ℝ)
    (a1 : A ≤ 1) (p340 : 340*P ≤ 1)
    (x0 : 0 ≤ X) (y0 : 0 ≤ Y) (n1 : N ≤ 1/1000)
    (area : A=P*Y) (holes : 340*W^2 ≤ X)
    (ledger : X + (1/4-N-A/8)*Y ≤ 201/100+B)
    (initial : B ≤ 201/100) (improve : B ≤ Y*(W+A)) :
    Y*(W+A) ≤ 1 := by
  have ax : 340*A ≤ Y := by nlinarith only [area,mul_le_mul_of_nonneg_right p340 y0]
  have y33 : Y ≤ 33 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr a1) y0, mul_nonneg (sub_nonneg.mpr n1) y0,
      x0,ledger,initial]
  have a10 : A ≤ 1/10 := by linarith only [ax,y33]
  have xy : X+(23/100)*Y ≤ 201/100+B := by
    nlinarith only [ledger,mul_nonneg (sub_nonneg.mpr a10) y0,
      mul_nonneg (sub_nonneg.mpr n1) y0, y0]
  have tangent : W ≤ 5*X/136+1/50 := by
    nlinarith only [holes,sq_nonneg (W-1/25)]
  have bound : W+A ≤ (201/100+B)*5/136+1/50-3*Y/544 := by
    linarith only [tangent,xy,ax]
  have b13 : B ≤ 13/10 := by
    have h : W+A ≤ 169/1000-3*Y/544 := by linarith only [bound,initial]
    nlinarith only [improve,mul_le_mul_of_nonneg_left h y0,sq_nonneg (Y-169*544/6000)]
  have h : W+A ≤ 143/1000-3*Y/544 := by linarith only [bound,b13]
  nlinarith only [mul_le_mul_of_nonneg_left h y0,sq_nonneg (Y-143*544/6000)]

theorem payments (n r a u b w : ℝ) (hn : 1000 ≤ n) (hr : 0 < r)
    (hs : 340*r ≤ n^2) (ha : 0 ≤ a) (han : a ≤ n) (hu : 0 ≤ u)
    (hw : w^2 ≤ u) (hb : b ≤ 201*r/100)
    (hl : u+a*(n/4-1)-a^2/8 ≤ 201*r/100+b)
    (hcost : b ≤ a*w+a^2) : a*w+a^2 ≤ r := by
  have posn : 0 < n := by linarith
  have nz := posn.ne'
  have rz := hr.ne'
  let Y := a*n/r
  let P := r/n^2
  let A := a/n
  let X := u/r
  let B := b/r
  let W := w/n
  have Aeq : A=P*Y := by dsimp [A,P,Y]; field_simp
  have wnorm : 340*W^2 ≤ X := by
    dsimp [W,X]
    rw [div_pow,←mul_div_assoc,div_le_div_iff₀ (sq_pos_of_pos posn) hr]
    nlinarith only [mul_le_mul_of_nonneg_right hs hu,mul_le_mul_of_nonneg_right hw hr.le]
  have lhs : X+(1/4-1/n-A/8)*Y = (u+a*(n/4-1)-a^2/8)/r := by
    dsimp [X,A,Y]
    field_simp
    ring
  have rhs : 201/100+B=(201*r/100+b)/r := by dsimp [B]; field_simp
  have bill : Y*(W+A)=(a*w+a^2)/r := by dsimp [Y,W,A]; field_simp
  have h' := bootstrap A P W X Y B (1/n)
    ((div_le_one posn).mpr han)
    (by dsimp [P]; rw [←mul_div_assoc,div_le_one (sq_pos_of_pos posn)]; exact hs)
    (div_nonneg hu hr.le) (div_nonneg (mul_nonneg ha posn.le) hr.le)
    (by rw [div_le_div_iff₀ posn (by norm_num : 0 < (1000:ℝ))]; linarith)
    Aeq wnorm (by rw [lhs,rhs]; exact div_le_div_of_nonneg_right hl hr.le)
    ((div_le_iff₀ hr).mpr (by linarith))
    (by rw [bill]; exact div_le_div_of_nonneg_right hcost hr.le)
  rwa [bill,div_le_one hr] at h'

#print axioms payments
#print axioms bootstrap

end TuzaSplit.AdaptiveHoleNumbers
