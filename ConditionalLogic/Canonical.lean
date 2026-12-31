/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import ConditionalLogic.Hilbert

/-!
# Canonical worlds and completeness of CK

The canonical worlds of a system are its maximal consistent sets of formulas. A canonical world
selects, for an antecedent `φ`, all worlds that contain every `ψ` for which it contains `φ ▷ ψ`.
This gives completeness for the class of all selection functions, and it works at the same time for
the extensions of CK by any of the schemes ID, MP, CS and CEM.

An antecedent of a selection function is a set of worlds, and not every set of canonical worlds is
the truth set of a formula. For the other sets the canonical selection function takes the world of
evaluation, if it is in the set, and nothing otherwise. This choice satisfies all four conditions.

## Main definitions

* `ConditionalLogic.World`: canonical worlds.
* `ConditionalLogic.canonicalSelection`: the canonical selection function.

## Main statements

* `ConditionalLogic.derivesFrom_iff_selection`: strong soundness and completeness for CK extended by
  any subset of ID, MP, CS and CEM.
* `ConditionalLogic.proves_CK_iff`: a formula is a theorem of CK if and only if it is valid for all
  selection functions.

## References

* B. F. Chellas, *Basic conditional logic*, Journal of Philosophical Logic 4 (1975)
-/

@[expose] public section

namespace ConditionalLogic

universe u

open ModalLogic (Calculus Valuation)
open ModalLogic.Counterfactual
open Formula

variable {Atom : Type u} {Ax : Set (Formula Atom)}

/-- The canonical worlds of a system: its maximal consistent sets. -/
abbrev World (Ax : Set (Formula Atom)) := {T : Set (Formula Atom) // (calculus Ax).IsMaximal T}

/-- The set of canonical worlds that contain a formula. -/
def worldsOf (Ax : Set (Formula Atom)) (φ : Formula Atom) : Set (World Ax) := {v | φ ∈ v.1}

namespace World

variable (w : World Ax) (φ ψ : Formula Atom)

/-- Membership in a canonical world respects falsity and implication. -/
theorem isBoolean : IsBoolean (· ∈ w.1) := ⟨w.2.bot_notMem, fun _ _ => w.2.imp_mem_iff⟩

theorem imp_mem : (φ ⇒ ψ) ∈ w.1 ↔ (φ ∈ w.1 → ψ ∈ w.1) := w.isBoolean.imp φ ψ
theorem neg_mem : ∼φ ∈ w.1 ↔ φ ∉ w.1 := w.isBoolean.neg φ
theorem conj_mem : φ ⋏ ψ ∈ w.1 ↔ φ ∈ w.1 ∧ ψ ∈ w.1 := w.isBoolean.conj φ ψ
theorem disj_mem : φ ⋎ ψ ∈ w.1 ↔ φ ∈ w.1 ∨ ψ ∈ w.1 := w.isBoolean.disj φ ψ
theorem falsum_notMem : falsum ∉ w.1 := w.isBoolean.falsum
theorem verum_mem : verum ∈ w.1 := (w.imp_mem _ _).mpr id

variable {w φ ψ}

/-- Theorems belong to every canonical world. -/
theorem mem_of_proves (h : Proves Ax φ) : φ ∈ w.1 := w.2.mem_of_thm h

/-- One canonical world contains another only if they are equal. -/
theorem eq_of_subset {v : World Ax} (h : w.1 ⊆ v.1) : w = v :=
  Subtype.ext (w.2.eq_of_subset v.2 h)

end World

/-- A formula is a theorem if and only if it belongs to all canonical worlds. -/
theorem proves_iff_forall_mem {φ : Formula Atom} : Proves Ax φ ↔ ∀ w : World Ax, φ ∈ w.1 :=
  (Calculus.thm_iff_forall_mem (C := calculus Ax)).trans
    ⟨fun h w => h w.1 w.2, fun h T hT => h ⟨T, hT⟩⟩

/-- An implication is a theorem if and only if it holds in all canonical worlds. -/
theorem proves_imp_iff {φ ψ : Formula Atom} :
    Proves Ax (φ ⇒ ψ) ↔ ∀ w : World Ax, φ ∈ w.1 → ψ ∈ w.1 :=
  proves_iff_forall_mem.trans (forall_congr' fun w => w.imp_mem φ ψ)

/-- Formulas with the same canonical worlds are interchangeable as antecedents. -/
theorem cond_mem_congr {w : World Ax} {φ φ' ψ : Formula Atom}
    (h : ∀ v : World Ax, φ ∈ v.1 ↔ φ' ∈ v.1) : φ ▷ ψ ∈ w.1 ↔ φ' ▷ ψ ∈ w.1 := by
  have h₁ := proves_imp_iff.mpr fun v => (h v).mp
  have h₂ := proves_imp_iff.mpr fun v => (h v).mpr
  exact ⟨(w.imp_mem _ _).mp (w.mem_of_proves (.congr ψ h₁ h₂)),
    (w.imp_mem _ _).mp (w.mem_of_proves (.congr ψ h₂ h₁))⟩

/-- The worlds that a canonical world selects for the antecedent `φ`. -/
def selected (w : World Ax) (φ : Formula Atom) : Set (World Ax) :=
  {v | ∀ ψ, φ ▷ ψ ∈ w.1 → ψ ∈ v.1}

/-- **Existence lemma.** A canonical world contains `φ ▷ ψ` if and only if all worlds that it
selects for `φ` contain `ψ`. -/
theorem cond_mem_iff {w : World Ax} {φ ψ : Formula Atom} :
    φ ▷ ψ ∈ w.1 ↔ ∀ v ∈ selected w φ, ψ ∈ v.1 := by
  refine ⟨fun h v hv => hv ψ h, fun h => ?_⟩
  have key : ∀ χ, (calculus Ax).Derives {θ | φ ▷ θ ∈ w.1} χ → φ ▷ χ ∈ w.1 := by
    intro χ hχ
    induction hχ with
    | hyp h => exact h
    | thm h => exact w.mem_of_proves (.nec φ h)
    | @mp ψ θ _ _ ih₁ ih₂ =>
      have := w.mem_of_proves (.distrib φ ψ θ)
      exact (w.imp_mem _ _).mp ((w.imp_mem _ _).mp this ih₁) ih₂
  by_contra hψ
  obtain ⟨T, hT, hsub, hnot⟩ := Calculus.exists_isMaximal fun hd => hψ (key ψ hd)
  exact hnot (h ⟨T, hT⟩ hsub)

/-- Consequents are closed under consequence in the canonical worlds. -/
theorem cond_mem_mono {w : World Ax} {φ ψ χ : Formula Atom} (h : φ ▷ ψ ∈ w.1)
    (hψ : ∀ v : World Ax, ψ ∈ v.1 → χ ∈ v.1) : φ ▷ χ ∈ w.1 :=
  cond_mem_iff.mpr fun v hv => hψ v (hv ψ h)

/-- Consequents are closed under consequence from two premises in the canonical worlds. -/
theorem cond_mem_mono₂ {w : World Ax} {φ ψ₁ ψ₂ χ : Formula Atom} (h₁ : φ ▷ ψ₁ ∈ w.1)
    (h₂ : φ ▷ ψ₂ ∈ w.1) (h : ∀ v : World Ax, ψ₁ ∈ v.1 → ψ₂ ∈ v.1 → χ ∈ v.1) : φ ▷ χ ∈ w.1 :=
  cond_mem_iff.mpr fun v hv => h v (hv ψ₁ h₁) (hv ψ₂ h₂)

/-! ### Completeness for selection functions -/

open Classical in
/-- The canonical selection function. For the truth set of `φ` it is `selected w φ`. -/
noncomputable def canonicalSelection (Ax : Set (Formula Atom)) : Selector (World Ax) := fun w X =>
  if h : ∃ φ, worldsOf Ax φ = X then selected w h.choose else X ∩ {w}

/-- For the proposition of a formula `φ` the canonical selection function selects the worlds that
contain all `ψ` with `φ ▷ ψ` in `w`. -/
theorem canonicalSelection_worldsOf (w : World Ax) (φ : Formula Atom) :
    canonicalSelection Ax w (worldsOf Ax φ) = selected w φ := by
  have h : ∃ ψ, worldsOf Ax ψ = worldsOf Ax φ := ⟨φ, rfl⟩
  have heq := h.choose_spec
  rw [canonicalSelection, dite_eq_left h]
  ext v
  exact forall_congr' fun ψ => imp_congr_left (cond_mem_congr fun u => Set.ext_iff.mp heq u)

/-- The canonical valuation. -/
def canonicalValuation (Ax : Set (Formula Atom)) : Valuation (World Ax) Atom :=
  fun w a => atom a ∈ w.1

/-- An interpretation on the canonical worlds with the right value for truth sets of formulas makes
a formula true exactly at the worlds that contain it. -/
theorem truth_canonicalValuation {C : Interpretation (World Ax)}
    (hC : ∀ w φ ψ, C w (worldsOf Ax φ) (worldsOf Ax ψ) ↔ φ ▷ ψ ∈ w.1) (φ : Formula Atom) :
    truth C (canonicalValuation Ax) φ = worldsOf Ax φ := by
  induction φ with
  | atom a => rfl
  | falsum => exact (Set.eq_empty_of_forall_notMem fun w => w.falsum_notMem).symm
  | imp φ ψ ih₁ ih₂ =>
    ext w
    rw [mem_truth_imp, ih₁, ih₂]
    exact (w.imp_mem φ ψ).symm
  | cond φ ψ ih₁ ih₂ =>
    ext w
    rw [mem_truth_cond, ih₁, ih₂]
    exact hC w φ ψ

/-- For propositions of formulas, the conditional of the canonical selection function is membership
of `φ ▷ ψ`. -/
theorem ofSelection_canonicalSelection (w : World Ax) (φ ψ : Formula Atom) :
    ofSelection (canonicalSelection Ax) w (worldsOf Ax φ) (worldsOf Ax ψ) ↔ φ ▷ ψ ∈ w.1 := by
  rw [ofSelection_iff, canonicalSelection_worldsOf, cond_mem_iff]
  exact Iff.rfl

/-- The schemes for which the canonical selection function satisfies the condition on all sets of
worlds. -/
def selectionSchemes : Set Scheme := {.ID, .MP, .CS, .CEM}

/-- The canonical selection function satisfies those of the conditions ID, MP, CS and CEM that are
schemes of the system. -/
theorem holds_canonicalSelection {σ : Scheme} (hσ : σ ∈ selectionSchemes)
    (hAx : σ.instances ⊆ Ax) : σ.Holds (ofSelection (canonicalSelection Ax)) := by
  have mem {w : World Ax} {θ : Formula Atom} (h : θ ∈ σ.instances) : θ ∈ w.1 :=
    w.mem_of_proves (.ax (hAx h))
  have cases (w : World Ax) (X : Set (World Ax)) :
      (∃ φ, X = worldsOf Ax φ) ∨ canonicalSelection Ax w X = X ∩ {w} := by
    by_cases h : ∃ φ, worldsOf Ax φ = X
    · exact .inl (h.imp fun _ => Eq.symm)
    · exact .inr (dite_eq_right h)
  rcases hσ with rfl | rfl | rfl | rfl
  · intro w X _
    rcases cases w X with ⟨φ, rfl⟩ | h
    · exact (ofSelection_canonicalSelection w φ φ).mpr (mem ⟨φ, rfl⟩)
    · exact h.subset.trans Set.inter_subset_left
  · intro w X _ Y _ hXY hw
    rcases cases w X with ⟨φ, rfl⟩ | h
    · refine hXY ?_
      rw [canonicalSelection_worldsOf]
      exact fun ψ hψ => (w.imp_mem _ _).mp ((w.imp_mem _ _).mp (mem ⟨φ, ψ, rfl⟩) hψ) hw
    · exact hXY (h.superset ⟨hw, rfl⟩)
  · intro w X _ Y _ hw hY
    rcases cases w X with ⟨φ, rfl⟩ | h
    · intro v hv
      rw [canonicalSelection_worldsOf] at hv
      have : w = v := World.eq_of_subset fun ψ hψ =>
        hv ψ ((w.imp_mem _ _).mp (mem ⟨φ, ψ, rfl⟩) ((w.conj_mem _ _).mpr ⟨hw, hψ⟩))
      exact this ▸ hY
    · exact h.subset.trans fun v hv => (hv.2 : v = w) ▸ hY
  · intro w X _ Y _
    have hsub : (canonicalSelection Ax w X).Subsingleton := by
      rcases cases w X with ⟨φ, rfl⟩ | h
      · rw [canonicalSelection_worldsOf]
        intro v hv u hu
        refine World.eq_of_subset fun ψ hψ => ?_
        rcases (w.disj_mem _ _).mp (mem ⟨φ, ψ, rfl⟩) with h | h
        · exact hu ψ h
        · exact absurd hψ ((v.neg_mem ψ).mp (hv _ h))
      · rw [h]
        exact Set.subsingleton_singleton.anti Set.inter_subset_right
    by_cases h : ∃ v ∈ canonicalSelection Ax w X, v ∈ Y
    · obtain ⟨v, hv, hY⟩ := h
      exact .inl fun u hu => hsub hv hu ▸ hY
    · exact .inr fun u hu hY => h ⟨u, hu, hY⟩

/-- **Strong soundness and completeness** for CK and its extensions by any of ID, MP, CS and CEM:
the derivable consequences of a set of premises are its local consequences for the selection
functions that satisfy the conditions of the schemes. -/
theorem derivesFrom_iff_selection {L : Set Scheme} (hL : L ⊆ selectionSchemes)
    {Γ : Set (Formula Atom)} {φ : Formula Atom} :
    DerivesFrom (axiomsOf L) Γ φ ↔
      ∀ (W : Type u) (s : Selector W), (∀ σ ∈ L, σ.Holds (ofSelection s)) →
        ∀ (V : Valuation W Atom) (w : W), (∀ γ ∈ Γ, w ∈ truth (ofSelection s) V γ) →
          w ∈ truth (ofSelection s) V φ := by
  constructor
  · intro h W s hs V w hΓ
    refine h.sound (isNormal_ofSelection s) (fun θ ⟨σ, hσ, hθ⟩ => ?_) hΓ
    exact ((hs σ hσ).mono (Set.subset_univ _)).mem_truth hθ
  · intro h
    by_contra hφ
    obtain ⟨T, hT, hΓ, hnot⟩ := Calculus.exists_isMaximal hφ
    have htruth (χ : Formula Atom) :
        truth (ofSelection (canonicalSelection (axiomsOf L))) (canonicalValuation _) χ =
          worldsOf (axiomsOf L) χ :=
      truth_canonicalValuation ofSelection_canonicalSelection χ
    refine hnot ?_
    have := h (World (axiomsOf L)) (canonicalSelection _)
      (fun σ hσ => holds_canonicalSelection (hL hσ) fun θ hθ => ⟨σ, hσ, hθ⟩)
      (canonicalValuation _) ⟨T, hT⟩ (fun γ hγ => (htruth γ).superset (hΓ hγ))
    exact (htruth φ).subset this

/-- Soundness and completeness of CK and its extensions by any of ID, MP, CS and CEM, for
theorems. -/
theorem proves_iff_selection {L : Set Scheme} (hL : L ⊆ selectionSchemes) {φ : Formula Atom} :
    Proves (axiomsOf L) φ ↔
      ∀ (W : Type u) (s : Selector W), (∀ σ ∈ L, σ.Holds (ofSelection s)) →
        Valid (ofSelection s) φ := by
  refine Calculus.derives_empty_iff.symm.trans ((derivesFrom_iff_selection hL).trans ?_)
  exact ⟨fun h W s hs V w => h W s hs V w (fun _ h => h.elim), fun h W s hs V w _ => h W s hs V w⟩

/-- **Soundness and completeness of CK**: its theorems are the formulas that are valid for all
selection functions. -/
theorem proves_CK_iff {φ : Formula Atom} :
    Proves ∅ φ ↔ ∀ (W : Type u) (s : Selector W), Valid (ofSelection s) φ := by
  have h : axiomsOf (∅ : Set Scheme) = (∅ : Set (Formula Atom)) :=
    Set.eq_empty_of_forall_notMem fun _ ⟨_, h, _⟩ => h
  have := proves_iff_selection (φ := φ) (Set.empty_subset selectionSchemes)
  rw [h] at this
  exact this.trans (forall₂_congr fun W s => ⟨fun h => h fun _ h => h.elim, fun h _ => h⟩)

end ConditionalLogic
