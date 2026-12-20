import Init

/-! Executable part of the residue certificate checker. No external libraries
are required to check the arithmetic certificates. The mathematical soundness
theorem is in `Hickerson.Residue`. -/

set_option autoImplicit false
namespace Hickerson.Residue

def window (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => (n-k) * window n k

def factorial : Nat → Nat
  | 0 => 1
  | k+1 => (k+1) * factorial k

structure Cert where
  digits : Nat
  witnesses : List (Nat × Nat)

def weights (Q : Nat) : List Nat → Nat → List (Nat × Nat)
  | [], _ => []
  | q :: qs, z => (q, (Q / q) * (z % q)) :: weights Q qs (z / q)

def total (cs : List (Nat × Nat)) : Nat := (cs.map Prod.snd).sum

def merge : Nat → List Nat → List Nat → List Nat
  | 0, xs, ys => xs ++ ys
  | _+1, xs, [] => xs
  | _+1, [], ys => ys
  | fuel+1, x::xs, y::ys =>
    bif Nat.ble x y then x::merge fuel xs (y::ys)
    else y::merge fuel (x::xs) ys

def rotate (Q t : Nat) (xs : List Nat) : List Nat :=
  let ok := fun x => Nat.blt x (Q - t)
  let add := fun x => (x + t) % Q
  ((xs.dropWhile ok).map add) ++ ((xs.takeWhile ok).map add)

def copies (Q c count : Nat) (xs : List Nat) : Nat → List Nat
  | 0 => xs
  | i+1 => merge count (copies Q c count xs i) (rotate Q ((c * (i+1)) % Q) xs)

def generate (Q d : Nat) : List (Nat × Nat) → List Nat
  | [] => [0]
  | r :: rs => copies Q r.2 (d ^ (rs.length + 1)) (generate Q d rs) (d-1)

def ordered : List Nat → Bool
  | [] => true
  | [_] => true
  | x::y::ys => Nat.ble x y && ordered (y::ys)

/-- Check further hits in the same row of the matching matrix. -/
def row (allow : Nat → Bool) (x H : Nat) : List Nat → Bool
  | [] => true
  | y::ys => Nat.blt (x+H) y || (allow (y-x) && row allow x H ys)

def scan (allow : Nat → Bool) (L H : Nat) : Nat → List Nat → List Nat → Bool
  | 0, _, _ => false
  | _+1, _, [] => true
  | _+1, [], _ => true
  | fuel+1, x::xs, y::ys =>
    bif Nat.blt y (x+L) then scan allow L H fuel (x::xs) ys
    else (Nat.blt (x+H) y || (allow (y-x) && row allow x H ys)) &&
      scan allow L H fuel xs (y::ys)

def exclude (d M : Nat) (w : List (Nat × Nat)) (n : Nat) : Bool :=
  w.any fun r => window n d % r.1 == 0 && (factorial M * r.2) % r.1 == 1 && 1 < r.1

def matchHalves (d L H M Q : Nat) (w : List (Nat × Nat))
    (a b : List (Nat × Nat)) : Bool :=
  let xs := ((generate Q d a).reverse.map fun x => Q-x)
  let bs := generate Q d b
  let ys := bs ++ bs.map (· + Q)
  ordered xs && ordered ys &&
    scan (exclude d M w) L H (d^a.length + 2*d^b.length + 1) xs ys

def check (d L H M : Nat) (mods : List (Nat × Nat)) (cert : Cert) : Bool :=
  let qs := mods.map (fun pe => pe.1 ^ pe.2)
  let Q := qs.prod
  let cs := weights Q qs cert.digits
  let k := (cs.length + 1) / 2
  Nat.blt H Q && (total cs % Q == 1) &&
    cs.all (fun r => (r.2 * r.1) % Q == 0) &&
    matchHalves d L H M Q cert.witnesses (cs.take k) (cs.drop k)

/-- One checked certificate for every job of a band, in order. -/
inductive Pass (d L H M : Nat) : List (List (Nat × Nat)) → Prop where
  | nil : Pass d L H M []
  | cons {mods : List (Nat × Nat)} {jobs : List (List (Nat × Nat))}
      (c : Cert) (h : check d L H M mods c = true) (hs : Pass d L H M jobs) :
      Pass d L H M (mods :: jobs)

end Hickerson.Residue
