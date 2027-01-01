import Init

/-!
A finite certificate for the base-16 Harshad tree with multipliers 1 modulo 5.
Credits for the question and the restricted search are in README.md.
This part uses only the Lean kernel and the standard natural number operations.
-/

namespace HarshadSweep

structure Row where
  x : Nat
  d : Nat
  groups : Nat
  edges : List (Nat × Nat)

def factor (j : Nat) := 15*j + 6

def out (x : Nat) (p : Nat × Nat) :=
  (x * factor p.1) >>> (4*p.2)

def input (xs : List Row) := xs.map Row.x

def output (xs : List Row) :=
  xs.flatMap fun v => v.edges.map (out v.x)

/-- Geometric repetition of one lane. -/
def copies (w n a : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) a
    (fun i z => z + (z <<< (w*2^i))) n

/-- A block of the progression a, a+t, ... and the repeated increment. -/
def series (w n a t : Nat) : Nat × Nat :=
  Nat.rec (motive := fun _ => Nat × Nat) (a, t)
    (fun i z =>
      let s := w*2^i
      (z.1 + ((z.1 + z.2) <<< s), (z.2 + (z.2 <<< s))*2)) n

/-- In each lane combine adjacent digits, with base squared after each pass. -/
def foldPairs (d b mask x : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat)
    (fun _ z => z)
    (fun _ f a z =>
      let m := mask / (a+1)
      f (a*a) ((z &&& m) + ((z / a) &&& m))) d b x

def products (w i x : Nat) :=
  (series w 7 (x*factor (128*i)) (15*x)).1

def flagged (w i : Nat) (edges : List (Nat × Nat)) : Nat :=
  edges.foldr (fun p acc =>
    if p.1 / 128 == i then acc ||| (65536 <<< (w*(p.1%128))) else acc) 0

/-- In each lane the carry into bit 16 detects a nonzero difference. -/
def tile (x d i : Nat) (edges : List (Nat × Nat)) : Bool :=
  let w := 4 * 2^d
  let m := (1 <<< (w*128)) - 1
  let z := foldPairs d 16 m (products w i x)
  let high := copies w 7 65536
  let carry := ((z ^^^ products w i 1) + copies w 7 65535) &&& high
  (carry ||| flagged w i edges) == high

def proper (x : Nat) (p : Nat × Nat) : Bool :=
  let y := out x p
  x * factor p.1 == y <<< (4*p.2) && y % 16 != 0

def checked (v : Row) : Bool :=
  (v.x % 15 == 6 || v.x % 15 == 11) &&
  (decide (7 ≤ v.d) && decide (v.d ≤ 12)) &&
  (decide (0 < v.groups) && decide (v.groups * 128 ≤ 2^v.d)) &&
  decide (v.x < 1 <<< (4*(v.groups*128-6))) &&
  v.edges.all (proper v.x) &&
  (List.range v.groups).all (fun i => tile v.x v.d i v.edges)

def verify (xs : List Row) := xs.all checked

end HarshadSweep

