import Lean360.PairingExpansion

namespace Lean360

theorem chow360_of_expansion
    (hExpansion : outerAverage = 270 * (angularAverage (angleFunctions outerRadius)).re) :
    HasSum term (360 / Real.pi ^ 2) :=
  chow360_of_angular_average outerRadius hExpansion pairing_angularAverage_eq

theorem chow360 : HasSum term (360 / Real.pi ^ 2) := by
  apply chow360_of_expansion
  rw [angularAverage_eq_projected, projectedAngularAverage_eq, Complex.div_ofNat_re,
    Complex.ofReal_re]
  ring

end Lean360
