/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import ConditionalLogic

/-!
# If Otto had come

Nobody came to the party last night. Think about what might have been:

* If Otto had come, it would have been lively.
* If Otto and Anna had come, it would have been dreary. They cannot stand each other.
* If Otto, Anna and Waldo had come, it would have been lively after all.

All three sentences can be true together. That is strange. Take an ordinary “if”: whenever it rains,
the street gets wet. Then it also gets wet whenever it rains and the sun shines. One can add
whatever one likes to such a condition. To “if Otto had come” one cannot. This page shows a logic
for such sentences. They are called **counterfactuals** or “would” conditionals.
-/

namespace ConditionalLogicTest.Tour

open ConditionalLogic Formula

/-- What the sentences are about. -/
inductive Fact
  | otto | anna | waldo | lively
  deriving DecidableEq

/-- Otto comes, Anna comes, Waldo comes. -/
abbrev otto : Formula Fact := atom .otto
abbrev anna : Formula Fact := atom .anna
abbrev waldo : Formula Fact := atom .waldo

/-- The party is lively. -/
abbrev lively : Formula Fact := atom .lively

/-!
In formulas `φ ▷ ψ` means: if `φ` were the case, `ψ` would be the case. The other signs are `∼` for
“not”, `⋏` for “and”, `⋎` for “or”, and `⇒` for the plain “if … then” that is false only if the
first part is true and the second is false.

# Only the closest worlds count

Robert Stalnaker and David Lewis gave the same basic answer around 1970. Consider the ways things
could have been, the *possible worlds*. Some differ from ours more than others. “If Otto had come”
is not about all worlds in which Otto comes. It is about those that differ from ours as little as
possible.

![Four nested spheres around the actual world](docs/party.svg)

World 0 is ours. In world 1 only Otto comes, and for that little has to change. In world 2 Anna
comes too, and in world 3 all three. A `Similarity` says which worlds count at all, and which of two
worlds is closer to a given one.
-/

/-- Every world is closest to itself. After that, a smaller number is closer. -/
def nights : Similarity (Fin 4) where
  access _ := Set.univ
  le w u v := u = w ∨ v ≠ w ∧ u ≤ v
  refl := by decide
  trans := by decide

/-- What is the case in the four worlds. -/
def facts : Fin 4 → Fact → Prop
  | w, .otto => 1 ≤ w
  | w, .anna => 2 ≤ w
  | w, .waldo => w = 3
  | w, .lively => w = 1 ∨ w = 3

instance (w : Fin 4) : DecidablePred (· ∈ nights.access w) :=
  fun _ => .isTrue trivial

instance (w u v : Fin 4) : Decidable (nights.le w u v) :=
  inferInstanceAs (Decidable (_ ∨ _))

instance : ∀ w a, Decidable (facts w a)
  | w, .otto => inferInstanceAs (Decidable (1 ≤ w))
  | w, .anna => inferInstanceAs (Decidable (2 ≤ w))
  | w, .waldo => inferInstanceAs (Decidable (w = 3))
  | w, .lively => inferInstanceAs (Decidable (w = 1 ∨ w = 3))

/-- `φ` is true in our world. -/
abbrev True₀ (φ : Formula Fact) : Prop := 0 ∈ truth nights.would facts φ

/-!
Now Lean can compute whether a sentence is true. Would it have been lively with Otto, with Otto and
Anna, with all three?
-/

/-- info: [true, false, true] -/
#guard_msgs in
#eval [otto, otto ⋏ anna, otto ⋏ anna ⋏ waldo].map fun φ => decide (True₀ (φ ▷ lively))

/-- With a proof: the three sentences from the beginning are true together. -/
example : True₀ (otto ▷ lively) ∧ True₀ ((otto ⋏ anna) ▷ ∼lively) ∧
    True₀ ((otto ⋏ anna ⋏ waldo) ▷ lively) := by decide

/-!
# Three steps that go wrong

With a plain “if … then” one may add to the condition, one may build chains, and one may turn a
sentence around. The party shows that none of the three is allowed here. In the table “with Otto,
lively” is short for “if Otto had come, it would have been lively”.

| step | true at the party | and still false |
| --- | --- | --- |
| add to the condition | with Otto, lively | with Otto and Anna, lively |
| build a chain | with Anna, Otto too; with Otto, lively | with Anna, lively |
| turn it around | with Otto, not Anna | with Anna, not Otto |
-/

example : True₀ (otto ▷ lively) ∧ ¬ True₀ ((otto ⋏ anna) ▷ lively) := by decide

example : True₀ (anna ▷ otto) ∧ True₀ (otto ▷ lively) ∧ ¬ True₀ (anna ▷ lively) := by
  decide

example : True₀ (otto ▷ ∼anna) ∧ ¬ True₀ (anna ▷ ∼otto) := by decide

/-!
The reason is the same each time. The closest world with Anna is world 2, and it is further away
than the closest world with Otto. The two parts of the argument speak about different worlds.

# Would the coin have landed heads?

A coin lies on the table. If it had been tossed, would it have landed heads? Or tails? Here Lewis
and Stalnaker disagree. Two worlds seem equally close, one with heads and one with tails.

```figure
u (1,0) "u" "heads" .accent
w (0,0.6) "w" "not tossed"
v (1,1.2) "v" "tails" .accent
w -- u
w -- v
caption: Two worlds that are equally close to world w.
```

Lewis allows this tie. A conditional must then be true in both worlds, so “it would have landed
heads” is false, and “it would have landed tails” is false too. For Stalnaker there is never more
than one closest world. So in each of his models one of the two sentences is true. This law is
called **conditional excluded middle**.

The two views give two logics. A logic is given here by axioms and rules, and `Proves` says that a
formula can be derived in it. Each system in the table adds something to the one above.

| system | new axioms | meaning |
| --- | --- | --- |
| `V` | ID, OR, CM, RM | worlds are ordered by similarity |
| `VW` | MP: `(φ ▷ ψ) ⇒ (φ ⇒ ψ)` | no world is closer to ours than ours |
| `VC` | CS: `(φ ⋏ ψ) ⇒ (φ ▷ ψ)` | no other world is equally close |
| `C2` | CEM: `(φ ▷ ψ) ⋎ (φ ▷ ∼ψ)` | there is at most one closest world |

The first three are due to Lewis, and `VC` is the one he defends. The last is Stalnaker's.
-/

example (φ ψ : Formula Fact) : Proves (axiomsOf C2) ((φ ▷ ψ) ⋎ (φ ▷ ∼ψ)) :=
  .ax ⟨.CEM, by simp [C2], φ, ψ, rfl⟩

example : ¬ Proves (axiomsOf VC) ((atom 0 ▷ atom 1) ⋎ (atom 0 ▷ ∼atom 1)) :=
  not_proves_VC_CEM

/-!
The table is more than a list of names. The library proves that each system is **complete**: one can
derive exactly the formulas that are true in all models of its kind. For Lewis the models are
systems of nested spheres, as in the picture. For `VC` our world is alone in the smallest sphere
that contains any world. For Stalnaker the models are functions that choose a world. Finite models
are enough for both.
-/

example (φ : Formula Fact) : Proves (axiomsOf VC) φ ↔
    ∀ (W : Type) [Finite W] (S : SphereSystem W), S.IsCentered → Valid S.would φ :=
  proves_VC_iff

example (φ : Formula Fact) : Proves (axiomsOf C2) φ ↔
    ∀ (W : Type) [Finite W] (F : StalnakerFrame W), Valid F.would φ :=
  proves_C2_iff

/-!
# When there is no closest world

Draw a line a little shorter than an inch. “If it were longer than an inch, …” Which world is the
closest one? If the line is longer by a tenth, a hundredth would be a smaller change, and a
thousandth a smaller one still. There are closer and closer worlds and no closest one.

This example is due to Lewis. He therefore does not speak of the closest worlds in his definition.
For him `φ ▷ ψ` is true if `ψ` holds in all `φ`-worlds that are close enough. More exactly: some
sphere contains a `φ`-world, and `ψ` is true in all `φ`-worlds of this sphere. If no sphere contains
a `φ`-world, the conditional is true as well.

Does this care change the logic? Not for single formulas. `IsRanked` describes selection functions
that always find closest worlds if there are any worlds to choose from, and they give the same
theorems (`proves_VC_iff_isRanked`). But it matters for infinitely many premises. There is an
infinite set from which one cannot derive a contradiction, and which is true at no world of such a
model.
-/

example : ∃ Γ : Set (Formula ℕ), ¬ DerivesFrom (axiomsOf C2) Γ falsum ∧
    ∀ (W : Type) (s : ModalLogic.Counterfactual.Selector W), IsRanked s →
      ∀ V w, ¬ ∀ γ ∈ Γ, w ∈ truth (ofSelection s) V γ :=
  ⟨descending, exists_consistent_not_satisfiable⟩

/-!
# One law too many

These two sentences sound the same:

* If Otto had come, then if Anna had come too, it would have been dreary.
* If Otto and Anna had come, it would have been dreary.

So why not add a law that lets us pass from one to the other, in both directions? Allan Gibbard
showed that this has a high price. Take any operation `c` on propositions that has this property,
that is true if `a` entails `b`, and that is false if `a` is true and `b` is false. Then `c a b` is
nothing but the plain “if … then”, which is “not `a`, or `b`”.
-/

example {α : Type} [BooleanAlgebra α] {c : α → α → α}
    (entails : ∀ a b, a ≤ b → c a b = ⊤)
    (modusPonens : ∀ a b, c a b ≤ aᶜ ⊔ b)
    (importExport : ∀ a b d, c a (c b d) = c (a ⊓ b) d) :
    ∀ a b, c a b = aᶜ ⊔ b :=
  gibbard_boolean entails modusPonens importExport

/-!
With the plain “if … then” all sentences about the party would be true, because nobody came. The
three wrong steps would be right again. So the logics above do without the law: `C2` proves neither
of the two directions (`not_proves_C2_import`, `not_proves_C2_export`).

There is a similar result about probability. One would like the probability of “if `a`, then `b`” to
be the conditional probability of `b` given `a`. Lewis proved that no operation on propositions does
this for all probabilities at once, except in very small cases. The exact statement is `triviality`.
-/

end ConditionalLogicTest.Tour
