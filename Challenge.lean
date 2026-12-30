module

public import Std

/-!
# Two ports of an integer permanent

Fix two indices a and b. Use the first index of a minor for its deleted
row and the second for its deleted column. The two crossed minors must
agree on one nonzero integer c. There is no prescribed set of nonzero
positions. Count positions, including repeated values and diagonal entries.

For each order determine the feasible parameters and the least support.
At order four, attain both minima with one matrix for each feasible pair
and transfer.
-/

@[expose] public section
namespace PortPermanent

abbrev Matrix (m n : Nat) := Fin m → Fin n → Int

variable {m n : Nat}

/-- Expand along the first retained row without alternating signs.
The permanent of the empty square is one. -/
def permanentOn (A : Matrix m n) : List (Fin m) → List (Fin n) → Int
  | [], [] => 1
  | [], _ :: _ => 0
  | i :: rows, cols =>
    (cols.map fun j => A i j * permanentOn A rows (cols.erase j)).sum

/-- Keep the original labels in increasing order after deletion. -/
def remaining (deleted : List (Fin n)) : List (Fin n) :=
  (List.finRange n).filter fun i => decide (i ∉ deleted)

def permanent (A : Matrix n n) : Int :=
  permanentOn A (List.finRange n) (List.finRange n)

def minor (A : Matrix m n) (delRows : List (Fin m)) (delCols : List (Fin n)) : Int :=
  permanentOn A (remaining delRows) (remaining delCols)

def single (A : Matrix m n) (i : Fin m) (j : Fin n) : Int :=
  minor A [i] [j]

/-- The two principal single deletions are separate requirements.
Both crossed single deletions use the same c. -/
structure Port (A : Matrix n n) (a b : Fin n) (c : Int) : Prop where
  distinct : a ≠ b
  whole : permanent A = 0
  first : single A a a = 0
  second : single A b b = 0
  interior : minor A [a,b] [a,b] = 0
  forward : single A a b = c
  backward : single A b a = c
  nonzero : c ≠ 0

def entries (A : Matrix m n) : List Int :=
  (List.finRange m).flatMap fun i => (List.finRange n).map (A i)

def countWhere (A : Matrix m n) (P : Int → Prop) [DecidablePred P] : Nat :=
  ((entries A).filter fun z => decide (P z)).length

def largeCount (A : Matrix m n) : Nat :=
  countWhere A (fun z => 1 < z.natAbs)

def nonzeroCount (A : Matrix m n) : Nat :=
  countWhere A (fun z => z ≠ 0)

end PortPermanent

namespace PortGlobal
open PortPermanent
variable {n : Nat}

/-- The minimum is attained separately at every feasible prescribed
pair and transfer. All competitors of that order, pair and transfer
are allowed, independently of their support and entry magnitudes. -/
theorem classification (a b : Fin n) (c : Int) :
    ((∃ A : Matrix n n, Port A a b c) ↔
      4 ≤ n ∧ a ≠ b ∧ c ≠ 0 ∧ (2 : Int) ∣ c) ∧
    (∀ A : Matrix n n, Port A a b c → n + 6 ≤ nonzeroCount A) ∧
    ((4 ≤ n ∧ a ≠ b ∧ c ≠ 0 ∧ (2 : Int) ∣ c) →
      ∃ A : Matrix n n, Port A a b c ∧ nonzeroCount A = n + 6 ∧
        ∀ B : Matrix n n, Port B a b c → nonzeroCount A ≤ nonzeroCount B) := by sorry

end PortGlobal

namespace PortFour
open PortPermanent

abbrev Index := Fin 4
abbrev Square := Matrix 4 4

/-- Numerical target for the large-entry count. The theorem must show
both that the bound holds and that it can be attained at feasible c. -/
def minimumLarge (c : Int) : Nat := if c = -2 ∨ c = 2 then 0 else 2

/-- Each competitor B is free to use any integer entries at the
same two ports and common value as the single witness M. -/
theorem classification (a b : Index) (c : Int) :
    ((∃ M : Square, Port M a b c) ↔ a ≠ b ∧ c ≠ 0 ∧ (2 : Int) ∣ c) ∧
    (∀ M : Square, Port M a b c →
       10 ≤ nonzeroCount M ∧ minimumLarge c ≤ largeCount M) ∧
    ((a ≠ b ∧ c ≠ 0 ∧ (2 : Int) ∣ c) →
      ∃ M : Square, Port M a b c ∧ nonzeroCount M = 10 ∧
        largeCount M = minimumLarge c ∧
        ∀ B : Square, Port B a b c →
          nonzeroCount M ≤ nonzeroCount B ∧ largeCount M ≤ largeCount B) := by sorry

end PortFour
end
