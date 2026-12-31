/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.Data.Set.Basic
public import Mathlib.Tactic.Tauto
public import ModalLogic.Counterfactual
public import ModalLogic.Formula

/-!
# Formulas and truth

The language has atoms, falsity, implication and one binary conditional `φ ▷ ψ`, "if `φ` were the
case, then `ψ` would be". The other connectives are classical abbreviations.

Truth is defined for any interpretation of the conditional. An `Interpretation` says, for a world
and two sets of worlds, whether the conditional with this antecedent and this consequent is true at
the world. Selection functions, systems of spheres and similarity orderings each give an
interpretation, and two of them can be compared by comparing the interpretations.

## Main definitions

* `ConditionalLogic.Formula`: the language.
* `ConditionalLogic.Interpretation`, `ConditionalLogic.truth`: truth sets of formulas.
* `ConditionalLogic.ofSelection`: the interpretation given by a selection function, for the
  selection functions of `ModalLogic.Counterfactual`.

## Main statements

* `ConditionalLogic.truth_accessibleSelection`: the strict conditional as a special case. For the
  selection of all accessible worlds, `φ ▷ ψ` means `□(φ → ψ)`.

## References

* R. C. Stalnaker, *A theory of conditionals*, in: Studies in Logical Theory, 1968
* D. Lewis, *Counterfactuals*, 1973
* B. F. Chellas, *Basic conditional logic*, Journal of Philosophical Logic 4 (1975)
-/

@[expose] public section

namespace ConditionalLogic

universe u v

open ModalLogic (Frame Valuation)
open ModalLogic.Counterfactual

/-- Formulas of propositional logic with a binary conditional. -/
inductive Formula (Atom : Type u) where
  /-- An atomic formula. -/
  | atom : Atom → Formula Atom
  /-- Falsity. -/
  | falsum : Formula Atom
  /-- Material implication. -/
  | imp : Formula Atom → Formula Atom → Formula Atom
  /-- The conditional `φ ▷ ψ`. -/
  | cond : Formula Atom → Formula Atom → Formula Atom
  deriving Repr, DecidableEq

@[inherit_doc] scoped infixr:60 " ⇒ " => Formula.imp
@[inherit_doc] scoped infix:65 " ▷ " => Formula.cond

variable {Atom : Type u} {W : Type v}

namespace Formula

/-- Negation: `φ ⇒ ⊥`. -/
def neg (φ : Formula Atom) : Formula Atom := φ ⇒ falsum

/-- Truth, as `⊥ ⇒ ⊥`. -/
def verum : Formula Atom := falsum ⇒ falsum

/-- Conjunction, as `¬(φ ⇒ ¬ψ)`. -/
def conj (φ ψ : Formula Atom) : Formula Atom := neg (φ ⇒ neg ψ)

/-- Disjunction, as `¬φ ⇒ ψ`. -/
def disj (φ ψ : Formula Atom) : Formula Atom := neg φ ⇒ ψ

/-- Material equivalence. -/
def iff (φ ψ : Formula Atom) : Formula Atom := conj (φ ⇒ ψ) (ψ ⇒ φ)

/-- The "might" conditional, the dual of `▷`: `¬(φ ▷ ¬ψ)`. -/
def might (φ ψ : Formula Atom) : Formula Atom := neg (φ ▷ neg ψ)

/-- Necessity as Stalnaker and Lewis define it from the conditional: `¬φ ▷ φ`. -/
def box (φ : Formula Atom) : Formula Atom := neg φ ▷ φ

end Formula

@[inherit_doc] scoped prefix:75 "∼" => Formula.neg
@[inherit_doc] scoped infixr:70 " ⋏ " => Formula.conj
@[inherit_doc] scoped infixr:67 " ⋎ " => Formula.disj

open Formula

/-- An interpretation of the conditional on the worlds `W`: `C w A B` says that "if `A`, then `B`"
is true at `w`, where `A` and `B` are sets of worlds. -/
abbrev Interpretation (W : Type v) := W → Set W → Set W → Prop

/-- The set of worlds at which a formula is true. -/
def truth (C : Interpretation W) (V : Valuation W Atom) : Formula Atom → Set W
  | atom a => {w | V w a}
  | falsum => ∅
  | φ ⇒ ψ => {w | w ∈ truth C V φ → w ∈ truth C V ψ}
  | φ ▷ ψ => {w | C w (truth C V φ) (truth C V ψ)}

/-- `φ` is valid for the interpretation `C`: true at every world under every valuation. -/
def Valid (C : Interpretation W) (φ : Formula Atom) : Prop :=
  ∀ (V : Valuation W Atom) (w : W), w ∈ truth C V φ

section Truth

variable (C : Interpretation W) (V : Valuation W Atom) (φ ψ : Formula Atom)

/-- A negation is true at the worlds at which the formula is not. -/
theorem truth_neg : truth C V (∼φ) = (truth C V φ)ᶜ := rfl

theorem truth_verum : truth C V (verum : Formula Atom) = Set.univ :=
  Set.eq_univ_of_forall fun _ => id

/-- A conjunction is true at the worlds at which both parts are. -/
theorem truth_conj : truth C V (φ ⋏ ψ) = truth C V φ ∩ truth C V ψ := by
  ext w
  change ¬ (w ∈ truth C V φ → ¬ w ∈ truth C V ψ) ↔ _ ∧ _
  tauto

/-- A disjunction is true at the worlds at which one of the parts is. -/
theorem truth_disj : truth C V (φ ⋎ ψ) = truth C V φ ∪ truth C V ψ := by
  ext w
  change (¬ w ∈ truth C V φ → w ∈ truth C V ψ) ↔ _ ∨ _
  tauto

theorem mem_truth_iff (w : W) :
    w ∈ truth C V (φ.iff ψ) ↔ (w ∈ truth C V φ ↔ w ∈ truth C V ψ) := by
  rw [Formula.iff, truth_conj]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

/-- The truth condition of the material implication. -/
theorem mem_truth_imp (w : W) :
    w ∈ truth C V (φ ⇒ ψ) ↔ (w ∈ truth C V φ → w ∈ truth C V ψ) := Iff.rfl

/-- The truth condition of the conditional: the interpretation holds between the two propositions.
-/
theorem mem_truth_cond (w : W) :
    w ∈ truth C V (φ ▷ ψ) ↔ C w (truth C V φ) (truth C V ψ) := Iff.rfl

/-- The truth condition of outer necessity: `φ` would hold even if it did not. -/
theorem mem_truth_box (w : W) :
    w ∈ truth C V φ.box ↔ C w (truth C V φ)ᶜ (truth C V φ) := Iff.rfl

/-- The truth condition of "might": it is not so that `¬ψ` would hold if `φ`. -/
theorem mem_truth_might (w : W) :
    w ∈ truth C V (φ.might ψ) ↔ ¬ C w (truth C V φ) (truth C V ψ)ᶜ := Iff.rfl

end Truth

/-! ### Selection functions -/

/-- The interpretation given by a selection function: every selected world satisfies the
consequent. -/
def ofSelection (s : Selector W) : Interpretation W := fun w A B => Would s w A B

/-- The conditional of a selection function is true at `w` if and only if all worlds selected for
the antecedent belong to the consequent. -/
theorem ofSelection_iff {s : Selector W} {w : W} {A B : Set W} :
    ofSelection s w A B ↔ s w A ⊆ B := Iff.rfl

/-- The translation of conditional formulas into modal ones that reads `φ ▷ ψ` as the strict
conditional `□(φ → ψ)`. -/
def Formula.toStrict : Formula Atom → ModalLogic.Formula Atom
  | atom a => .atom a
  | falsum => .falsum
  | φ ⇒ ψ => .imp (toStrict φ) (toStrict ψ)
  | φ ▷ ψ => .box (.imp (toStrict φ) (toStrict ψ))

/-- If all accessible antecedent worlds are selected, then the conditional is the strict conditional
of modal logic. -/
theorem truth_accessibleSelection (F : Frame W) (V : Valuation W Atom) (φ : Formula Atom) (w : W) :
    w ∈ truth (ofSelection (accessibleSelection F)) V φ ↔ ModalLogic.Holds F V w φ.toStrict := by
  induction φ generalizing w with
  | atom a => exact Iff.rfl
  | falsum => exact Iff.rfl
  | imp φ ψ ih₁ ih₂ => exact imp_congr (ih₁ w) (ih₂ w)
  | cond φ ψ ih₁ ih₂ =>
    refine would_accessibleSelection_iff.trans ?_
    exact forall₂_congr fun v _ => imp_congr (ih₁ v) (ih₂ v)

end ConditionalLogic
