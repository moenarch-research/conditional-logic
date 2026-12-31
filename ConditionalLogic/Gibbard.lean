/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import ConditionalLogic.Canonical
public import Mathlib.Order.Heyting.Basic

/-!
# Gibbard's collapse

Import and export identify `φ ▷ (ψ ▷ χ)` with `(φ ∧ ψ) ▷ χ`. Gibbard showed that a conditional with
this property that is at least as strong as the material conditional, and that holds whenever the
antecedent entails the consequent, is the material conditional.

The theorem is stated twice: for an operation on propositions, and for the systems of this library.
The first form needs only a Heyting algebra, and then the conclusion is that the conditional is
intuitionistic implication. In a Boolean algebra this is the material conditional.

## Main statements

* `ConditionalLogic.gibbard`: the collapse for operations on a Heyting algebra.
* `ConditionalLogic.proves_iff_material`: the collapse for extensions of CK.

## References

* A. Gibbard, *Two recent theories of conditionals*, in: Ifs, 1981
* P. Égré and H. Rott, *The logic of conditionals*, The Stanford Encyclopedia of Philosophy
-/

@[expose] public section

namespace ConditionalLogic

universe u v

open Formula

/-- **Gibbard's collapse theorem.** Let `c` be an operation on propositions such that `c a b` is
trivially true if `a` entails `b`, such that `c a b` entails the material conditional, and such that
import and export hold. Then `c` is the material conditional. -/
theorem gibbard {α : Type v} [HeytingAlgebra α] {c : α → α → α}
    (entail : ∀ a b, a ≤ b → c a b = ⊤) (material : ∀ a b, c a b ≤ a ⇨ b)
    (importExport : ∀ a b d, c a (c b d) = c (a ⊓ b) d) (a b : α) : c a b = a ⇨ b := by
  refine le_antisymm (material a b) ?_
  have h : c (a ⇨ b) (c a b) = ⊤ := by
    rw [importExport]
    exact entail _ _ himp_inf_le
  have h' := material (a ⇨ b) (c a b)
  rwa [h, top_le_iff, himp_eq_top_iff] at h'

/-- In a Boolean algebra the conclusion of `gibbard` is the classical material conditional
`¬a ∨ b`. -/
theorem gibbard_boolean {α : Type v} [BooleanAlgebra α] {c : α → α → α}
    (entail : ∀ a b, a ≤ b → c a b = ⊤) (material : ∀ a b, c a b ≤ aᶜ ⊔ b)
    (importExport : ∀ a b d, c a (c b d) = c (a ⊓ b) d) (a b : α) : c a b = aᶜ ⊔ b := by
  have h (a b : α) : a ⇨ b = aᶜ ⊔ b := by rw [himp_eq, sup_comm]
  rw [← h]
  exact gibbard entail (fun a b => (material a b).trans (h a b).ge) importExport a b

/-- **Gibbard's collapse for extensions of CK.** If a system has the schemes ID and MP and proves
export for all formulas, then it proves that the conditional is the material conditional. Import is
not needed. -/
theorem proves_iff_material {Atom : Type u} {Ax : Set (Formula Atom)}
    (hID : Scheme.ID.instances ⊆ Ax) (hMP : Scheme.MP.instances ⊆ Ax)
    (hExport : ∀ φ ψ χ, Proves Ax (((φ ⋏ ψ) ▷ χ) ⇒ φ ▷ (ψ ▷ χ))) (φ ψ : Formula Atom) :
    Proves Ax ((φ ▷ ψ).iff (φ ⇒ ψ)) := by
  refine proves_iff_forall_mem.mpr fun w => (w.isBoolean.iff _ _).mpr ⟨fun h => ?_, fun h => ?_⟩
  · exact (w.imp_mem _ _).mp (w.mem_of_proves (.ax (hMP ⟨φ, ψ, rfl⟩))) h
  · have h₁ : ((φ ⇒ ψ) ⋏ φ) ▷ ψ ∈ w.1 := by
      refine cond_mem_mono (w.mem_of_proves (.ax (hID ⟨(φ ⇒ ψ) ⋏ φ, rfl⟩))) fun v hv => ?_
      obtain ⟨h₁, h₂⟩ := (v.conj_mem _ _).mp hv
      exact (v.imp_mem _ _).mp h₁ h₂
    have h₂ := (w.imp_mem _ _).mp (w.mem_of_proves (hExport _ _ _)) h₁
    exact (w.imp_mem _ _).mp
      ((w.imp_mem _ _).mp (w.mem_of_proves (.ax (hMP ⟨φ ⇒ ψ, φ ▷ ψ, rfl⟩))) h₂) h

end ConditionalLogic
