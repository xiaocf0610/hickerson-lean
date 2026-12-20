import Hickerson.PlanesMeta
import Hickerson.PlanesSweep

/-!
Untrusted proof assembly for the band data. The input to #planeBand is
a space-separated sequence of naturals. The header gives the band index,
length, endpoint codes, M, floor(log₃ H), C₂, C₃. Length-prefixed jobs are
followed by slices. A slice gives the right endpoint, initial y, then a
list of rectangles. A rectangle gives the job index, upper y and the
chosen (plane number, cutoff) for each prime greater than three.

None of the indexing or choice of test is trusted. The proof for each
job contains its list membership proof and one application of a
rectangle lemma per power. The final theorem states BandCover directly.
-/
namespace Hickerson.Planes.Build
open Lean Elab Command

def natTy := mkConst ``Nat
def prodTy := mkApp2 (mkConst ``Prod [.zero,.zero]) natTy natTy
def jobTy := mkApp (mkConst ``List [.zero]) prodTy

def listNil (ty : Expr) := mkApp (mkConst ``List.nil [.zero]) ty
def listCons (ty a l : Expr) := mkApp3 (mkConst ``List.cons [.zero]) ty a l
def pair (p e : ℕ) := mkApp4 (mkConst ``Prod.mk [.zero,.zero]) natTy natTy (lit p) (lit e)

structure InputJob where
  pairs : Array (ℕ × ℕ)
  expr : Expr
  deriving Inhabited

def inputJob (ps : Array (ℕ × ℕ)) : InputJob :=
  ⟨ps, ps.foldr (fun (p,e) rest => listCons prodTy (pair p e) rest) (listNil prodTy)⟩

def jobSuffixes (jobs : Array InputJob) : Array Expr := Id.run do
  let mut arr := #[listNil jobTy]
  for j in jobs.reverse do
    arr := arr.push (listCons jobTy j.expr arr.back!)
  return arr.reverse

def membership (jobs : Array InputJob) (suffixes : Array Expr) (idx : ℕ) : Expr := Id.run do
  let target := jobs[idx]!.expr
  let mut pf := mkApp3 (mkConst ``List.Mem.head [.zero]) jobTy target suffixes[idx+1]!
  for k in [:idx] do
    let j := idx-1-k
    pf := mkAppN (mkConst ``List.Mem.tail [.zero])
      #[jobTy,target,jobs[j]!.expr,suffixes[j+1]!,pf]
  return pf

def makeRect (D : Expr) (l r s t : ℕ) (job : InputJob) (tests : Array (ℕ × ℕ)) :
    CoreM Expr := do
  let ctx := #[D,lit l,lit r,lit s,lit t]
  let mut pf := mkAppN (mkConst ``nil) ctx
  let mut tail := listNil prodTy
  let mut idx := tests.size
  for (p,k) in job.pairs.reverse do
    if p == 2 || p == 3 then
      pf := mkAppN (mkConst (if p == 2 then ``two else ``three))
        (ctx ++ #[lit k,tail,pf,yes])
    else
      idx := idx-1
      let (j,b) := tests[idx]!
      let name := nameOfPlane p j b
      let args := (← getConstInfo name).type.getAppArgs
      pf := mkAppN (mkConst ``other)
        (ctx ++ #[lit p,lit k,args[1]!,args[2]!,args[3]!,lit b,tail,pf,
          mkConst (nameOfPrime p),mkConst (nameOfPrime (b+1)),mkConst name,yes,yes])
    tail := listCons prodTy (pair p k) tail
  return pf

set_option exponentiation.threshold 10000 in
def makeBand (a : Array ℕ) : CoreM Unit := do
  let i := a[0]!
  let d := a[1]!
  let L := if a[2]! == 0 then 97528 else 2^a[2]!
  let H := if a[3]! == 0 then 10^10000 else 2^a[3]!-1
  let l := (L-d+1).log2
  let h := H.log2+1
  let M := a[4]!
  let g := a[5]!
  let c₂ := a[6]!
  let c₃ := a[7]!
  let mut pos := 9
  let mut jobs := #[]
  for _ in [:a[8]!] do
    let len := a[pos]!
    pos := pos+1
    let mut mods := #[]
    for _ in [:len] do
      mods := mods.push (a[pos]!,a[pos+1]!)
      pos := pos+2
    jobs := jobs.push (inputJob mods)
  let suffixes := jobSuffixes jobs
  let allJobs := suffixes[0]!
  let D := mkAppN (mkConst ``Band.mk) ((#[d,l*d*1024,M,h-1+v5 (d-1) 2,
    g+v5 (d-1) 3,c₂,c₃].map lit).push allJobs)
  let mut left := 1
  let mut slices := #[]
  let nSlices := a[pos]!
  pos := pos+1
  for _ in [:nSlices] do
    let right := a[pos]!
    let low := a[pos+1]!
    let nRects := a[pos+2]!
    pos := pos+3
    let mut bottom := low
    let mut rects := #[]
    for _ in [:nRects] do
      let idx := a[pos]!
      let top := a[pos+1]!
      pos := pos+2
      let job := jobs[idx]!
      let mut tests := #[]
      for (p,_) in job.pairs do
        if p > 3 then
          tests := tests.push (a[pos]!,a[pos+1]!)
          pos := pos+2
      let rect := ← makeRect D left right bottom top job tests
      rects := rects.push #[D,lit left,lit right,lit bottom,lit top,job.expr,
        membership jobs suffixes idx,rect]
      bottom := top+1
    let mut rows := mkAppN (mkConst ``endRows) #[D,lit left,lit right,lit bottom,yes]
    for args in rects.reverse do
      rows := mkAppN (mkConst ``row) (args.push rows)
    slices := slices.push #[D,lit left,lit right,lit low,rows]
    left := right+1
  if pos != a.size then throwError "unexpected trailing band data"
  let mut cover := mkApp (mkConst ``endSlices) D
  for args in slices.reverse do
    cover := mkAppN (mkConst ``slice) (args ++ #[cover,yes])
  let name := nameOfRow (M+1)
  let args := (← getConstInfo name).type.getAppArgs
  let hM := mkAppN (mkConst ``row_cap) (#[lit M] ++ args.extract 1 7 ++
    #[lit h,lit d,mkConst name,yes])
  let pf := mkAppN (mkConst ``finish)
    ((#[d,L,H,M,l,h,g,c₂,c₃].map lit) ++ #[allJobs,yes,yes,yes,yes,yes,
      mkConst (nameOfPrime (M+1)),hM,mkConst (nameOfPlane 2 0 M),
      mkConst (nameOfPlane 3 0 M),cover])
  let pow := fun x k => mkApp2 (mkConst ``Nat.pow) (lit x) (lit k)
  let lo := if a[2]! == 0 then lit L else pow 2 a[2]!
  let hi := if a[3]! == 0 then pow 10 10000 else
    mkApp2 (mkConst ``Nat.sub) (pow 2 a[3]!) (lit 1)
  let ty := mkAppN (mkConst ``BandCover) #[lit d,lo,hi,lit M,allJobs]
  emit (`Hickerson ++ s!"planes_{i}".toName) ty pf

elab "#planeBand " input:str : command =>
  liftCoreM <| makeBand (((input.getString.splitOn " ").map String.toNat!).toArray)

end Hickerson.Planes.Build
