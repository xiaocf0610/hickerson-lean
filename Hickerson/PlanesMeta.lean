module

public import Hickerson.PlanesTable
public meta import Lean.Elab.Command
public meta import Hickerson.PlanesTable

public meta section

/-!
Untrusted proof-term construction for Section 5.1. Each declaration is a
theorem with an explicit proof sent to the kernel. Closed numerical checks
are proved by reflexivity, including the factorial mantissa transitions.
-/
namespace Hickerson.Planes.Build
open Lean Elab Command

def emit (name : Name) (type value : Expr) : CoreM Unit :=
  addDecl (.thmDecl { name, levelParams := [], type, value })

def lit (x : ℕ) : Expr := mkRawNatLit x
def yes : Expr := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)
def nameOfRow (u : ℕ) := if u = 1 then ``first else `Hickerson.Planes ++ s!"fact_{u}".toName
def nameOfPrime (p : ℕ) := `Hickerson.Planes ++ s!"prime_{p}".toName
def nameOfPlane (p j b : ℕ) := `Hickerson.Planes ++ s!"bound_{p}_{j}_{b}".toName

/-- Maintain 65 significant bits, rounding the lower and upper bounds
outwards. Only 15 significant bits are needed for the power test. -/
def makeRows (start stop : ℕ) : CoreM Unit := do
  let mut j := 0
  let mut l := 1
  let mut z := 1
  let mut prev := #[lit 1,lit 0,lit 1,lit 1,lit 0,lit 0,lit 0]
  if start > 2 then
    prev := (← getConstInfo (nameOfRow (start-1))).type.getAppArgs
    j := prev[1]!.rawNatLit?.get!
    l := prev[2]!.rawNatLit?.get!
    z := prev[3]!.rawNatLit?.get!
  for u in [start:stop+1] do
    let i := (z*u).log2 - 64
    j := j+i
    l := (l*u) >>> i
    z := (z*u + (1<<<i)-1) >>> i
    let s := z.log2 - 14
    let t := (z + (1<<<s)-1) >>> s
    let w := (t^1024-1).log2+1
    let args := #[u,j,l,z,w+(s+j)*1024,v15 u 2,v15 u 3].map lit
    let pf := mkAppN (mkConst ``step) (prev ++ #[lit i,lit l,lit z,lit t,lit s,lit w,
      mkConst (nameOfRow (u-1)),yes,yes,yes,yes,yes])
    emit (nameOfRow u) (mkAppN (mkConst ``Row) args) pf
    prev := args

elab "#planeRows " m:num n:num : command =>
  liftCoreM <| makeRows m.getNat n.getNat

/-- The input encodes consecutive pairs (last index, coefficient). Each
new coefficient extends the previous theorem, checking the intervening
indices one by one. -/
def makePlanes (p j A B : ℕ) (pairs : Array ℕ) : CoreM Unit := do
  let mut u := 1
  let mut C := 0
  let mut pf := mkAppN (mkConst ``initial) (#[p,A,B].map lit)
  let hp := mkConst (nameOfPrime p)
  let small := p == 2 || p == 3
  for k in [:pairs.size/2] do
    let b := pairs[2*k]!
    let next := pairs[2*k+1]!
    for v in [u+1:b+1] do
      let row := nameOfRow v
      let args := (← getConstInfo row).type.getAppArgs
      let params := #[lit p,lit A,lit B,lit C,lit next,lit (v-1)] ++ args.extract 1 7
      let tail := #[pf,mkConst row,yes,yes,yes]
      pf := if small then mkAppN (mkConst ``extend23) (params ++ tail)
        else mkAppN (mkConst ``extend) (params ++ #[hp] ++ tail)
      C := next
    let name := nameOfPlane p j b
    emit name (mkAppN (mkConst ``Plane) (#[p,A,B,next,b].map lit)) pf
    pf := mkConst name
    u := b

elab "#planeBounds " p:num j:num a:num b:num "[" pairs:num,* "]" : command =>
  liftCoreM <| makePlanes p.getNat j.getNat a.getNat b.getNat
    (pairs.getElems.map fun x => x.getNat)

end Hickerson.Planes.Build
