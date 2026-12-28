import HellyNumbers.Search.Runtime

/-! # Anchored four-point census and determinant graphs -/

namespace HellyNumbers.Search
abbrev Triple := Nat × Nat × Nat

def choices (N : Nat) := (List.range (N/2+1)).filter (fun i => decide (1<i ∧ i.Coprime N))

/-- For a unit x, the table has only 2h potential entries. Insert
the two signs of each d*i modulo N, where d is a verified inverse. -/
def sparse (N d : Nat) : Nat → Nat
  | 0 => 0
  | i+1 =>
    let r := (d * (i+1)) % N
    sparse N d i ||| (if (i+1).Coprime N then (2^r ||| 2^(N-r)) else 0)

def mask (N h x : Nat) : Nat :=
  let d := x ^ (h*(h+1)-1) % N
  if d*x % N == 1 then sparse N d h else row N h x

def compatible (A X Y : Nat) : Bool :=
  let t := A &&& X &&& Y
  t != 0 && t != (A &&& X) && t != (A &&& Y)

def triples (N h : Nat) : List Triple :=
  let A := mask N h 1
  let us := choices N
  us.flatMap fun x =>
    let X := mask N h x
    let vs := us.filter fun y => decide (x < y) && compatible A X (mask N h y)
    vs.flatMap fun y =>
      let Y := mask N h y
      (vs.filter fun z =>
        let Z := mask N h z
        decide (y < z) && A &&& Y &&& Z != 0 &&
          A &&& X &&& Y &&& Z == 0 && X &&& Y &&& Z != 0).map fun z => (x,y,z)

def least (N v : Nat) := min (v % N) (N - v % N)

def signed (N v : Nat) : Int :=
  let r := v % N
  if 2 * r ≤ N then r else (r : Int) - N

/-- An anchor change on a prime square. The inverse identity is tested
for every input, independently of the exponent used to propose it. -/
def change (p a b c : Nat) : Triple :=
  let N := p*p
  let d := a ^ (p*(p-1)-1) % N
  let x := least N d
  let y := least N (d*b)
  let z := least N (d*c)
  (min x (min y z), max (min x y) (min (max x y) z), max x (max y z))

def inverseCheck (p : Nat) : Bool :=
  (choices (p*p)).all fun a => (a ^ (p*(p-1)-1) % (p*p)) * a % (p*p) == 1

def precedes (v w : Triple) : Bool :=
  v.1 < w.1 || (v.1 == w.1 &&
    (v.2.1 < w.2.1 || (v.2.1 == w.2.1 && v.2.2 < w.2.2)))

def canonical (p : Nat) (v : Triple) : Bool :=
  let (x,y,z) := v
  !(precedes (change p x y z) v || precedes (change p y x z) v ||
    precedes (change p z x y) v)

def determinant (N a b i j : Nat) : Int :=
  signed N (a*i) * signed N (b*j) - signed N (a*j) * signed N (b*i)

def edges (N x y z a b c d : Nat) : List Int :=
  [determinant N a b y z, determinant N a c x z, determinant N a d x y,
   determinant N b c 1 z, determinant N b d 1 y, determinant N c d 1 x]

/-- Edge order 12, 13, 14, 23, 24, 34. Complementary pairs of positions
represent disjoint edges. Index 6 flags a violation of parity. -/
def shape (ds : List Int) : Nat :=
  let nonzero := ds.map (· != 0)
  let opposite := nonzero == nonzero.reverse
  match nonzero.count true with
  | 0 => 0
  | 2 => if opposite then 2 else 1
  | 4 => if opposite then 4 else 3
  | 6 => 5
  | _ => 6

def graph (p : Nat) (v : Triple) : Nat :=
  let (x,y,z) := v
  let N := p*p
  let r := mask N (p-1)
  let A := r 1
  let X := r x
  let Y := r y
  let Z := r z
  shape (edges N x y z (X &&& Y &&& Z).log2 (A &&& Y &&& Z).log2
    (A &&& X &&& Z).log2 (A &&& X &&& Y).log2)

/-- Total anchored, total canonical, then the six graph counts. -/
def census (p : Nat) : List Nat :=
  let anchored := triples (p*p) (p-1)
  let types := (anchored.filter (canonical p)).map (graph p)
  anchored.length :: types.length :: (List.range 6).map (fun k => types.count k)

end HellyNumbers.Search
