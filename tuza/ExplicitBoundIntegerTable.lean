module

public section

namespace TuzaSplit.ExplicitBound

/-- After scaling all rows to integer coefficients, the corner coordinates
are given by pairs of numerators with the same positive denominator. -/
@[expose] def affineTableCheck (denominator : Nat) (rows : List (Int × Int × Int))
    (corners : List (Int × Int)) : Bool :=
  decide (0 < denominator) && rows.all fun (a,b,c) =>
    corners.all fun (x,y) => decide (1 ≤ a * (denominator : Int) + b*x + c*y)

end TuzaSplit.ExplicitBound
