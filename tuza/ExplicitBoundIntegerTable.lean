module

public section

namespace TuzaSplit.ExplicitBound

/-- After scaling all rows to integer coefficients, the corner coordinates
are given by pairs of numerators with the same positive denominator. -/
@[expose] def affineTableCheck (denominator : Nat) (rows : List (Int × Int × Int))
    (corners : List (Int × Int)) : Bool :=
  decide (0 < denominator) && rows.all fun (a,b,c) =>
    corners.all fun (x,y) => decide (1 ≤ a * (denominator : Int) + b*x + c*y)

/-- The tables can be checked in independent blocks. The empty table still
requires a positive coordinate denominator. -/
theorem affineTableCheck_flatten {d : Nat} {corners : List (Int × Int)}
    (hd : 0 < d) (blocks : List (List (Int × Int × Int)))
    (hcheck : ∀ block ∈ blocks, affineTableCheck d block corners = true) :
    affineTableCheck d blocks.flatten corners = true := by
  induction blocks with
  | nil => simp [affineTableCheck, hd]
  | cons block tail ih =>
    have hhead := hcheck block (by simp)
    have htail := ih (fun b hb => hcheck b (by simp [hb]))
    simp only [affineTableCheck, hd, decide_true, Bool.true_and] at hhead htail ⊢
    simp [hhead, htail, List.all_append]

end TuzaSplit.ExplicitBound
