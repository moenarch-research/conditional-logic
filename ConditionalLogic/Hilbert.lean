/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import ConditionalLogic.Formula
public import ModalLogic.Calculus

/-!
# Schemes and Hilbert systems

The basic system CK of Chellas is given by the propositional tautologies, modus ponens, and three
principles for the conditional: replacement of equivalent antecedents, necessitation in the
consequent, and distribution over implication in the consequent. Stronger systems add schemes:

| system | schemes |
| --- | --- |
| CK | none |
| V | ID, OR, CM, RM |
| VW | V and MP |
| VC | VW and CS |
| C2 | VC and CEM |

V, VW and VC are logics of Lewis, and C2 is the logic of Stalnaker. Lewis's own axioms for V are ID,
MOD and EXP. `proves_lewisV_iff` proves that they give the same theorems.

Each scheme is stated as a scheme of formulas and as a condition on interpretations. In
`ConditionalLogic.Correspondence` these conditions are read as conditions on selection functions.

## Main definitions

* `ConditionalLogic.Scheme`, `ConditionalLogic.Scheme.instances`,
  `ConditionalLogic.Scheme.Holds`: the schemes, their instances, and their conditions.
* `ConditionalLogic.Proves`: theorems of the system with a given set of axioms.
* `ConditionalLogic.V`, `ConditionalLogic.VW`, `ConditionalLogic.VC`, `ConditionalLogic.C2`.

## Main statements

* `ConditionalLogic.Proves.sound`: soundness for all interpretations that satisfy the schemes.
* `ConditionalLogic.Scheme.holds_iff_valid`: a scheme is valid for an interpretation if and only if
  its condition holds.
* `ConditionalLogic.Proves.trans_axioms`: comparison of axiom systems.

## References

* D. Lewis, *Counterfactuals*, 1973
* P. Égré and H. Rott, *The logic of conditionals*, The Stanford Encyclopedia of Philosophy
-/

@[expose] public section

namespace ConditionalLogic

universe u v

open ModalLogic (Calculus Valuation)
open Formula

variable {Atom : Type u} {W : Type v}

/-! ### Tautologies -/

/-- An assignment of truth values that respects falsity and implication. Atoms and conditionals may
have any values. -/
structure IsBoolean (t : Formula Atom → Prop) : Prop where
  /-- Falsity is false. -/
  falsum : ¬ t falsum
  /-- The truth table of implication. -/
  imp (φ ψ : Formula Atom) : t (φ ⇒ ψ) ↔ (t φ → t ψ)

/-- An instance of a propositional tautology. -/
def IsTautology (φ : Formula Atom) : Prop := ∀ t, IsBoolean t → t φ

namespace IsBoolean

variable {t : Formula Atom → Prop} (ht : IsBoolean t) (φ ψ : Formula Atom)
include ht

theorem neg : t (∼φ) ↔ ¬ t φ :=
  (ht.imp _ _).trans (forall_congr' fun _ => iff_false_intro ht.falsum)

theorem conj : t (φ ⋏ ψ) ↔ t φ ∧ t ψ := by
  rw [Formula.conj, ht.neg, ht.imp, ht.neg]
  tauto

theorem disj : t (φ ⋎ ψ) ↔ t φ ∨ t ψ := by
  rw [Formula.disj, ht.imp, ht.neg]
  tauto

theorem iff : t (φ.iff ψ) ↔ (t φ ↔ t ψ) := by
  rw [Formula.iff, ht.conj, ht.imp, ht.imp]
  tauto

end IsBoolean

/-- Truth at a world respects falsity and implication. -/
theorem isBoolean_truth (C : Interpretation W) (V : Valuation W Atom) (w : W) :
    IsBoolean (w ∈ truth C V ·) := ⟨id, fun _ _ => Iff.rfl⟩

/-! ### Schemes -/

/-- Names of the schemes for the conditional. -/
inductive Scheme
  /-- Identity: `φ ▷ φ`. -/
  | ID
  /-- Disjunction of antecedents: `(φ ▷ χ) ∧ (ψ ▷ χ) → (φ ∨ ψ) ▷ χ`. -/
  | OR
  /-- Cautious monotonicity: `(φ ▷ ψ) ∧ (φ ▷ χ) → (φ ∧ ψ) ▷ χ`. -/
  | CM
  /-- Rational monotonicity: `(φ ▷ ψ) ∧ ¬(φ ▷ ¬χ) → (φ ∧ χ) ▷ ψ`. -/
  | RM
  /-- Modus ponens, or weak centering: `(φ ▷ ψ) → (φ → ψ)`. -/
  | MP
  /-- Conjunctive sufficiency, which together with MP gives centering: `φ ∧ ψ → (φ ▷ ψ)`. -/
  | CS
  /-- Conditional excluded middle: `(φ ▷ ψ) ∨ (φ ▷ ¬ψ)`. -/
  | CEM
  /-- What is necessary holds under every antecedent: `(¬φ ▷ φ) → (ψ ▷ φ)`. -/
  | MOD
  /-- Reciprocity: `(φ ▷ ψ) ∧ (ψ ▷ φ) → ((φ ▷ χ) ↔ (ψ ▷ χ))`. -/
  | CSO
  /-- Lewis's axiom (5): `(φ ▷ ¬ψ) ∨ (((φ ∧ ψ) ▷ χ) ↔ (φ ▷ (ψ → χ)))`. -/
  | EXP
  deriving DecidableEq, Repr

/-- The instances of a scheme. -/
def Scheme.instances : Scheme → Set (Formula Atom)
  | ID => {θ | ∃ φ, θ = φ ▷ φ}
  | OR => {θ | ∃ φ ψ χ, θ = ((φ ▷ χ) ⋏ (ψ ▷ χ)) ⇒ (φ ⋎ ψ) ▷ χ}
  | CM => {θ | ∃ φ ψ χ, θ = ((φ ▷ ψ) ⋏ (φ ▷ χ)) ⇒ (φ ⋏ ψ) ▷ χ}
  | RM => {θ | ∃ φ ψ χ, θ = ((φ ▷ ψ) ⋏ ∼(φ ▷ ∼χ)) ⇒ (φ ⋏ χ) ▷ ψ}
  | MP => {θ | ∃ φ ψ, θ = (φ ▷ ψ) ⇒ φ ⇒ ψ}
  | CS => {θ | ∃ φ ψ, θ = (φ ⋏ ψ) ⇒ φ ▷ ψ}
  | CEM => {θ | ∃ φ ψ, θ = (φ ▷ ψ) ⋎ (φ ▷ ∼ψ)}
  | MOD => {θ | ∃ φ ψ, θ = (∼φ ▷ φ) ⇒ ψ ▷ φ}
  | CSO => {θ | ∃ φ ψ χ, θ = ((φ ▷ ψ) ⋏ (ψ ▷ φ)) ⇒ (φ ▷ χ).iff (ψ ▷ χ)}
  | EXP => {θ | ∃ φ ψ χ, θ = (φ ▷ ∼ψ) ⋎ ((φ ⋏ ψ) ▷ χ).iff (φ ▷ (ψ ⇒ χ))}

/-- The condition that a scheme expresses, for antecedents and consequents in a given collection
`P` of sets. -/
def Scheme.HoldsOn (P : Set (Set W)) (C : Interpretation W) : Scheme → Prop
  | ID => ∀ w, ∀ A ∈ P, C w A A
  | OR => ∀ w, ∀ A ∈ P, ∀ B ∈ P, ∀ D ∈ P, C w A D → C w B D → C w (A ∪ B) D
  | CM => ∀ w, ∀ A ∈ P, ∀ B ∈ P, ∀ D ∈ P, C w A B → C w A D → C w (A ∩ B) D
  | RM => ∀ w, ∀ A ∈ P, ∀ B ∈ P, ∀ D ∈ P, C w A B → ¬ C w A Dᶜ → C w (A ∩ D) B
  | MP => ∀ w, ∀ A ∈ P, ∀ B ∈ P, C w A B → w ∈ A → w ∈ B
  | CS => ∀ w, ∀ A ∈ P, ∀ B ∈ P, w ∈ A → w ∈ B → C w A B
  | CEM => ∀ w, ∀ A ∈ P, ∀ B ∈ P, C w A B ∨ C w A Bᶜ
  | MOD => ∀ w, ∀ A ∈ P, ∀ B ∈ P, C w Aᶜ A → C w B A
  | CSO => ∀ w, ∀ A ∈ P, ∀ B ∈ P, ∀ D ∈ P, C w A B → C w B A → (C w A D ↔ C w B D)
  | EXP => ∀ w, ∀ A ∈ P, ∀ B ∈ P, ∀ D ∈ P,
      C w A Bᶜ ∨ (C w (A ∩ B) D ↔ C w A {v | v ∈ B → v ∈ D})

/-- The condition that a scheme expresses, for all sets of worlds. -/
abbrev Scheme.Holds (C : Interpretation W) (σ : Scheme) : Prop := σ.HoldsOn Set.univ C

/-- A condition for more sets is stronger. -/
theorem Scheme.HoldsOn.mono {P Q : Set (Set W)} {C : Interpretation W} {σ : Scheme}
    (h : σ.HoldsOn Q C) (hPQ : P ⊆ Q) : σ.HoldsOn P C := by
  cases σ with
  | ID => exact fun w A hA => h w A (hPQ hA)
  | MP | CS | CEM | MOD => exact fun w A hA B hB => h w A (hPQ hA) B (hPQ hB)
  | OR | CM | RM | CSO | EXP =>
    exact fun w A hA B hB D hD => h w A (hPQ hA) B (hPQ hB) D (hPQ hD)

/-- If the condition of a scheme holds for all truth sets of a model, then its instances are true in
the model. -/
theorem Scheme.HoldsOn.mem_truth {C : Interpretation W} {V : Valuation W Atom} {σ : Scheme}
    (h : σ.HoldsOn (Set.range (truth C V)) C) {θ : Formula Atom} (hθ : θ ∈ σ.instances) (w : W) :
    w ∈ truth C V θ := by
  have m (φ : Formula Atom) : truth C V φ ∈ Set.range (truth C V) := ⟨φ, rfl⟩
  cases σ with
  | ID => obtain ⟨φ, rfl⟩ := hθ; exact h w _ (m φ)
  | OR =>
    obtain ⟨φ, ψ, χ, rfl⟩ := hθ
    rw [mem_truth_imp, truth_conj, mem_truth_cond, truth_disj]
    exact fun h' => h w _ (m φ) _ (m ψ) _ (m χ) h'.1 h'.2
  | CM =>
    obtain ⟨φ, ψ, χ, rfl⟩ := hθ
    rw [mem_truth_imp, truth_conj, mem_truth_cond, truth_conj]
    exact fun h' => h w _ (m φ) _ (m ψ) _ (m χ) h'.1 h'.2
  | RM =>
    obtain ⟨φ, ψ, χ, rfl⟩ := hθ
    rw [mem_truth_imp, truth_conj, mem_truth_cond, truth_conj]
    exact fun h' => h w _ (m φ) _ (m ψ) _ (m χ) h'.1 h'.2
  | MP => obtain ⟨φ, ψ, rfl⟩ := hθ; exact h w _ (m φ) _ (m ψ)
  | CS =>
    obtain ⟨φ, ψ, rfl⟩ := hθ
    rw [mem_truth_imp, truth_conj]
    exact fun h' => h w _ (m φ) _ (m ψ) h'.1 h'.2
  | CEM => obtain ⟨φ, ψ, rfl⟩ := hθ; rw [truth_disj]; exact h w _ (m φ) _ (m ψ)
  | MOD => obtain ⟨φ, ψ, rfl⟩ := hθ; exact h w _ (m φ) _ (m ψ)
  | CSO =>
    obtain ⟨φ, ψ, χ, rfl⟩ := hθ
    rw [mem_truth_imp, truth_conj, mem_truth_iff]
    exact fun h' => h w _ (m φ) _ (m ψ) _ (m χ) h'.1 h'.2
  | EXP =>
    obtain ⟨φ, ψ, χ, rfl⟩ := hθ
    rw [truth_disj, Set.mem_union, mem_truth_iff, mem_truth_cond, mem_truth_cond, mem_truth_cond,
      truth_conj]
    exact h w _ (m φ) _ (m ψ) _ (m χ)

/-- **A scheme is valid for an interpretation if and only if its condition holds**, provided that
there are enough atoms. -/
theorem Scheme.holds_iff_valid {C : Interpretation W} {σ : Scheme} :
    σ.Holds C ↔ ∀ θ ∈ (σ.instances : Set (Formula ℕ)), Valid C θ := by
  refine ⟨fun h θ hθ V w => (h.mono (Set.subset_univ _)).mem_truth hθ w, fun h => ?_⟩
  let V (A B D : Set W) : Valuation W ℕ := fun w n =>
    w ∈ if n = 0 then A else if n = 1 then B else D
  have h₀ (A B D : Set W) : truth C (V A B D) (atom 0) = A := rfl
  have h₁ (A B D : Set W) : truth C (V A B D) (atom 1) = B := rfl
  have h₂ (A B D : Set W) : truth C (V A B D) (atom 2) = D := rfl
  cases σ with
  | ID => exact fun w A _ => h _ ⟨atom 0, rfl⟩ (V A A A) w
  | OR =>
    intro w A _ B _ D _ hA hB
    have := h _ ⟨atom 0, atom 1, atom 2, rfl⟩ (V A B D) w
    rw [mem_truth_imp, truth_conj, mem_truth_cond, truth_disj] at this
    exact this ⟨hA, hB⟩
  | CM =>
    intro w A _ B _ D _ hA hB
    have := h _ ⟨atom 0, atom 1, atom 2, rfl⟩ (V A B D) w
    rw [mem_truth_imp, truth_conj, mem_truth_cond, truth_conj] at this
    exact this ⟨hA, hB⟩
  | RM =>
    intro w A _ B _ D _ hA hB
    have := h _ ⟨atom 0, atom 1, atom 2, rfl⟩ (V A B D) w
    rw [mem_truth_imp, truth_conj, mem_truth_cond, truth_conj] at this
    exact this ⟨hA, hB⟩
  | MP => exact fun w A _ B _ => h _ ⟨atom 0, atom 1, rfl⟩ (V A B B) w
  | CS =>
    intro w A _ B _ hA hB
    have := h _ ⟨atom 0, atom 1, rfl⟩ (V A B B) w
    rw [mem_truth_imp, truth_conj] at this
    exact this ⟨hA, hB⟩
  | CEM =>
    intro w A _ B _
    have := h _ ⟨atom 0, atom 1, rfl⟩ (V A B B) w
    rwa [truth_disj] at this
  | MOD => exact fun w A _ B _ => h _ ⟨atom 0, atom 1, rfl⟩ (V A B B) w
  | CSO =>
    intro w A _ B _ D _ hA hB
    have := h _ ⟨atom 0, atom 1, atom 2, rfl⟩ (V A B D) w
    rw [mem_truth_imp, truth_conj, mem_truth_iff] at this
    exact this ⟨hA, hB⟩
  | EXP =>
    intro w A _ B _ D _
    have := h _ ⟨atom 0, atom 1, atom 2, rfl⟩ (V A B D) w
    rwa [truth_disj, Set.mem_union, mem_truth_iff, mem_truth_cond, mem_truth_cond, mem_truth_cond,
      truth_conj] at this

/-! ### The systems -/

/-- The theorems of the system with the axioms `Ax`. Without axioms this is Chellas's system CK. -/
inductive Proves (Ax : Set (Formula Atom)) : Formula Atom → Prop
  /-- Propositional tautologies. -/
  | taut {φ : Formula Atom} : IsTautology φ → Proves Ax φ
  /-- Axioms. -/
  | ax {φ : Formula Atom} : φ ∈ Ax → Proves Ax φ
  /-- Distribution in the consequent: `(φ ▷ (ψ → χ)) → (φ ▷ ψ) → (φ ▷ χ)`. -/
  | distrib (φ ψ χ : Formula Atom) : Proves Ax ((φ ▷ (ψ ⇒ χ)) ⇒ (φ ▷ ψ) ⇒ φ ▷ χ)
  /-- Modus ponens. -/
  | mp {φ ψ : Formula Atom} : Proves Ax (φ ⇒ ψ) → Proves Ax φ → Proves Ax ψ
  /-- Necessitation in the consequent. -/
  | nec {ψ : Formula Atom} (φ : Formula Atom) : Proves Ax ψ → Proves Ax (φ ▷ ψ)
  /-- Replacement of equivalent antecedents. -/
  | congr {φ ψ : Formula Atom} (χ : Formula Atom) :
      Proves Ax (φ ⇒ ψ) → Proves Ax (ψ ⇒ φ) → Proves Ax ((φ ▷ χ) ⇒ ψ ▷ χ)

/-- The axioms given by a set of schemes. -/
def axiomsOf (L : Set Scheme) : Set (Formula Atom) := {θ | ∃ σ ∈ L, θ ∈ σ.instances}

/-- The schemes of Lewis's logic V. -/
def V : Set Scheme := {.ID, .OR, .CM, .RM}
/-- The schemes of Lewis's logic VW, with weak centering. -/
def VW : Set Scheme := insert .MP V
/-- The schemes of Lewis's logic of counterfactuals VC, with centering. -/
def VC : Set Scheme := insert .CS VW
/-- The schemes of Stalnaker's logic C2, with conditional excluded middle. -/
def C2 : Set Scheme := insert .CEM VC
/-- Lewis's own schemes for V. -/
def lewisV : Set Scheme := {.ID, .MOD, .EXP}

/-- An interpretation is normal if the consequents of an antecedent at a world are closed under
logical consequence from finitely many premises. -/
structure IsNormal (C : Interpretation W) : Prop where
  /-- What is true everywhere is a consequent. -/
  univ (w : W) (A : Set W) : C w A Set.univ
  /-- Consequents are closed under modus ponens. -/
  mp {w : W} {A B D : Set W} : C w A {v | v ∈ B → v ∈ D} → C w A B → C w A D

/-- Selection functions give normal interpretations. -/
theorem isNormal_ofSelection (s : ModalLogic.Counterfactual.Selector W) :
    IsNormal (ofSelection s) :=
  ⟨fun _ _ => Set.subset_univ _, fun h₁ h₂ _ hv => h₁ hv (h₂ hv)⟩

/-- **Soundness.** If the axioms are true in a model with a normal interpretation, then so are all
theorems. -/
theorem Proves.sound {Ax : Set (Formula Atom)} {φ : Formula Atom} (h : Proves Ax φ)
    {C : Interpretation W} (hC : IsNormal C) {V : Valuation W Atom}
    (hAx : ∀ θ ∈ Ax, ∀ w, w ∈ truth C V θ) (w : W) : w ∈ truth C V φ := by
  induction h generalizing w with
  | taut h => exact h _ (isBoolean_truth C V w)
  | ax h => exact hAx _ h w
  | distrib φ ψ χ => exact hC.mp
  | mp _ _ ih₁ ih₂ => exact ih₁ w (ih₂ w)
  | nec φ _ ih =>
    rw [mem_truth_cond, Set.eq_univ_of_forall ih]
    exact hC.univ w _
  | congr χ _ _ ih₁ ih₂ =>
    rw [mem_truth_imp, mem_truth_cond, mem_truth_cond,
      (Set.Subset.antisymm ih₁ ih₂ : truth C V _ = _)]
    exact id

/-- Soundness for schemes: theorems are true in every model whose truth sets satisfy the
conditions. -/
theorem Proves.sound_model {L : Set Scheme} {φ : Formula Atom} (h : Proves (axiomsOf L) φ)
    {C : Interpretation W} (hC : IsNormal C) {V : Valuation W Atom}
    (hL : ∀ σ ∈ L, σ.HoldsOn (Set.range (truth C V)) C) (w : W) : w ∈ truth C V φ :=
  h.sound hC (fun _ ⟨σ, hσ, hθ⟩ => (hL σ hσ).mem_truth hθ) w

/-- Soundness for schemes: theorems are valid for every normal interpretation that satisfies the
conditions. -/
theorem Proves.valid {L : Set Scheme} {φ : Formula Atom} (h : Proves (axiomsOf L) φ)
    {C : Interpretation W} (hC : IsNormal C) (hL : ∀ σ ∈ L, σ.Holds C) : Valid C φ :=
  fun _ => h.sound_model hC fun σ hσ => (hL σ hσ).mono (Set.subset_univ _)

namespace Proves

variable {Ax Ax' : Set (Formula Atom)} {φ ψ χ θ : Formula Atom}

/-- If the axioms of one system are theorems of another, then so are its theorems. -/
theorem trans_axioms (h : Proves Ax φ) (hAx : ∀ θ ∈ Ax, Proves Ax' θ) : Proves Ax' φ := by
  induction h with
  | taut h => exact .taut h
  | ax h => exact hAx _ h
  | distrib φ ψ χ => exact .distrib φ ψ χ
  | mp _ _ ih₁ ih₂ => exact ih₁.mp ih₂
  | nec φ _ ih => exact ih.nec φ
  | congr χ _ _ ih₁ ih₂ => exact ih₁.congr χ ih₂

/-- More axioms prove more. -/
theorem mono (h : Proves Ax φ) (hAx : Ax ⊆ Ax') : Proves Ax' φ :=
  h.trans_axioms fun _ hθ => .ax (hAx hθ)

/-- What follows propositionally from a theorem is a theorem. -/
theorem of₁ (h₁ : Proves Ax φ) (h : ∀ t, IsBoolean t → t φ → t ψ) : Proves Ax ψ :=
  .mp (.taut fun t ht => (ht.imp _ _).mpr (h t ht)) h₁

/-- What follows propositionally from two theorems is a theorem. -/
theorem of₂ (h₁ : Proves Ax φ) (h₂ : Proves Ax ψ) (h : ∀ t, IsBoolean t → t φ → t ψ → t χ) :
    Proves Ax χ :=
  .mp (h₁.of₁ fun t ht hφ => (ht.imp _ _).mpr (h t ht hφ)) h₂

/-- What follows propositionally from three theorems is a theorem. -/
theorem of₃ (h₁ : Proves Ax φ) (h₂ : Proves Ax ψ) (h₃ : Proves Ax χ)
    (h : ∀ t, IsBoolean t → t φ → t ψ → t χ → t θ) : Proves Ax θ :=
  .mp (h₁.of₂ h₂ fun t ht hφ hψ => (ht.imp _ _).mpr (h t ht hφ hψ)) h₃

/-- Chellas's rule RCM: consequents may be weakened. -/
theorem weaken_right (h : Proves Ax (ψ ⇒ χ)) : Proves Ax ((φ ▷ ψ) ⇒ φ ▷ χ) :=
  .mp (.distrib φ ψ χ) (.nec φ h)

end Proves

/-- The set of theorems as a calculus in the sense of `ModalLogic.Calculus`. -/
def calculus (Ax : Set (Formula Atom)) : Calculus (Formula Atom) where
  bot := falsum
  imp := .imp
  Thm := Proves Ax
  mp := .mp
  weaken φ ψ := .taut fun t ht => by simp only [ht.imp]; tauto
  distrib φ ψ χ := .taut fun t ht => by simp only [ht.imp]; tauto
  dne φ := .taut fun t ht => by simp only [ht.imp, iff_false_intro ht.falsum]; tauto

/-- Derivability from premises. The rules `nec` and `congr` apply to theorems only, and from the
premises only modus ponens may be used. -/
abbrev DerivesFrom (Ax Γ : Set (Formula Atom)) (φ : Formula Atom) : Prop :=
  (calculus Ax).Derives Γ φ

/-- Soundness for derivations from premises, at each world of a model. -/
theorem DerivesFrom.sound {Ax Γ : Set (Formula Atom)} {φ : Formula Atom} (h : DerivesFrom Ax Γ φ)
    {C : Interpretation W} {V : Valuation W Atom} (hC : IsNormal C)
    (hAx : ∀ θ ∈ Ax, ∀ w, w ∈ truth C V θ) {w : W} (hΓ : ∀ γ ∈ Γ, w ∈ truth C V γ) :
    w ∈ truth C V φ := by
  induction h with
  | hyp h => exact hΓ _ h
  | thm h => exact Proves.sound h hC hAx w
  | mp _ _ ih₁ ih₂ => exact ih₁ ih₂

end ConditionalLogic
