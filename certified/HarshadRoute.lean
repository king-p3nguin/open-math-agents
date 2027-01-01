import HarshadSweep

namespace HarshadSweep

/-- One level may consist of several independently verified slices. -/
theorem verify_append {a b : List Row} (ha : verify a = true) (hb : verify b = true) :
    verify (a ++ b) = true := by
  unfold verify at *
  rw [List.all_append, ha, hb]
  rfl

/-- The output order is used only for joining consecutive levels. Membership
    is sufficient for the eventual inclusion of the normalized frontier. -/
inductive Route : List Nat → Nat → List Nat → Prop where
  | step (rows : List Row) (valid : verify rows = true) :
      Route (input rows) 1 (output rows)
  | join {a b c d : List Nat} {i j : Nat} (left : Route a i b)
      (right : Route c j d) (link : (b == c) = true) : Route a (i+j) d

end HarshadSweep
