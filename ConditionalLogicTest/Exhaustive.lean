/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import ConditionalLogicTest.Examples

/-!
The semantics is evaluated in all similarity models on three worlds that are given by ranks. The
`#guard` checks are evaluated by the Lean interpreter and not checked by the kernel.
-/

namespace ConditionalLogicTest.Exhaustive

open ConditionalLogic Formula ConditionalLogicTest.Examples
open ModalLogic (Valuation)

/-- The possible ranks of the two other worlds. -/
def ranks : List (Option ℕ × Option ℕ) :=
  let l := [none, some 1, some 2]
  l.flatMap fun a => l.map fun b => (a, b)

/-- The rank function that gives the world itself rank `0`, and the others the given ranks. -/
def rankOf (f : Fin 3 → Option ℕ × Option ℕ) (w v : Fin 3) : Option ℕ :=
  if v = w then some 0 else if v = w + 1 then (f w).1 else (f w).2

/-- All sets of worlds. -/
def sets : List (List (Fin 3)) := [0, 1, 2].sublists

/-- All rank functions that are the same at all worlds, up to rotation. They are enough for formulas
without nested conditionals, which look only at one world. -/
def simple : List (Fin 3 → Fin 3 → Option ℕ) := ranks.map fun x => rankOf fun _ => x

/-- The rank functions without ties between the other worlds and with all worlds accessible, chosen
independently at each world. -/
def strict : List (Fin 3 → Fin 3 → Option ℕ) := do
  let l := [(some 1, some 2), (some 2, some 1)]
  let a ← l
  let b ← l
  let c ← l
  return rankOf ![a, b, c]

/-- Truth of a formula in the atoms `0`, `1`, `2` at world `0`, for all valuations. -/
def holdsIn (ms : List (Fin 3 → Fin 3 → Option ℕ)) (φ : Formula ℕ) : Bool :=
  ms.all fun m => sets.all fun P => sets.all fun Q => sets.all fun R =>
    decide ((0 : Fin 3) ∈ truth (ofRank m).would (val P Q R) φ)

/-- There are nine and eight models, and 512 valuations for each. -/
example : simple.length = 9 ∧ strict.length = 8 ∧ sets.length ^ 3 = 512 := by decide

/-! ### The schemes of VC hold, and CEM only without ties -/

#guard holdsIn simple (p ▷ p)
#guard holdsIn simple (((p ▷ r) ⋏ (q ▷ r)) ⇒ (p ⋎ q) ▷ r)
#guard holdsIn simple (((p ▷ q) ⋏ (p ▷ r)) ⇒ (p ⋏ q) ▷ r)
#guard holdsIn simple (((p ▷ q) ⋏ ∼(p ▷ ∼r)) ⇒ (p ⋏ r) ▷ q)
#guard holdsIn simple ((p ▷ q) ⇒ p ⇒ q)
#guard holdsIn simple ((p ⋏ q) ⇒ p ▷ q)
#guard holdsIn simple ((∼p ▷ p) ⇒ q ▷ p)
#guard holdsIn simple (((p ▷ q) ⋏ (q ▷ p)) ⇒ (p ▷ r).iff (q ▷ r))
#guard holdsIn simple ((p ▷ ∼q) ⋎ ((p ⋏ q) ▷ r).iff (p ▷ (q ⇒ r)))
#guard !holdsIn simple ((p ▷ q) ⋎ (p ▷ ∼q))
#guard holdsIn strict ((p ▷ q) ⋎ (p ▷ ∼q))

/-! ### Principles that fail also without ties -/

#guard !holdsIn strict ((p ▷ r) ⇒ (p ⋏ q) ▷ r)
#guard !holdsIn strict (((p ▷ q) ⋏ (q ▷ r)) ⇒ p ▷ r)
#guard !holdsIn strict ((p ▷ q) ⇒ ∼q ▷ ∼p)
#guard !holdsIn strict (((p ⋎ q) ▷ r) ⇒ q ▷ r)
#guard !holdsIn strict ((p ⋎ q) ⇒ ∼p ▷ q)
#guard !holdsIn strict ((p ▷ (q ▷ r)) ⇒ (p ⋏ q) ▷ r)
#guard !holdsIn strict (((p ⋏ q) ▷ r) ⇒ p ▷ (q ▷ r))

/-! ### Comparison with a direct evaluation

The truth condition of the library quantifies over worlds. Here the antecedent worlds of least rank
are computed instead. -/

/-- The antecedent worlds of least rank. -/
def closest (m : Fin 3 → Fin 3 → Option ℕ) (w : Fin 3) (A : List (Fin 3)) : List (Fin 3) :=
  match ((A.filterMap (m w)).min?) with
  | none => []
  | some k => A.filter fun v => m w v = some k

#guard simple.all fun m => [0, 1, 2].all fun w => sets.all fun A => sets.all fun B =>
  decide (w ∈ truth (ofRank m).would (val A B []) (p ▷ q)) = (closest m w A).all (· ∈ B)

end ConditionalLogicTest.Exhaustive
