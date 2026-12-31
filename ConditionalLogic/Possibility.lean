/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import ConditionalLogic.Canonical

/-!
# Comparative possibility

Lewis defines comparative possibility from the conditional: `φ` is more possible than `ψ` if `φ` is
possible and, supposing `φ ∨ ψ`, it would not be `ψ`. This file proves the laws of this order for
the canonical worlds of any system that contains the schemes ID, OR and CM, and for
`MorePossible.or_morePossible` also RM. The canonical similarity order in
`ConditionalLogic.Completeness` is built from it.

The same methods show that Lewis's own axioms ID, MOD and EXP give the logic V.

## Main definitions

* `ConditionalLogic.MorePossible`: the strict order of comparative possibility at a canonical world.

## Main statements

* `ConditionalLogic.cond_mem_iff_morePossible`: the conditional in terms of comparative possibility.
* `ConditionalLogic.proves_lewisV_iff`: Lewis's axioms for V are equivalent to ID, OR, CM and RM.

## References

* D. Lewis, *Counterfactuals*, 1973, §§2.5, 6.1
* D. Lewis, *Counterfactuals and comparative possibility*, Journal of Philosophical Logic 2 (1973)
-/

@[expose] public section

namespace ConditionalLogic

universe u

open Formula

variable {Atom : Type u} {Ax : Set (Formula Atom)}

/-- The axioms contain all instances of the schemes in `L`. -/
def Contains (Ax : Set (Formula Atom)) (L : Set Scheme) : Prop := axiomsOf L ⊆ Ax

/-- Axioms that contain the schemes in `L` contain the schemes in every subset of `L`. -/
theorem Contains.mono {L L' : Set Scheme} (h : Contains Ax L) (hL : L' ⊆ L) : Contains Ax L' :=
  fun _ ⟨σ, hσ, hθ⟩ => h ⟨σ, hL hσ, hθ⟩

/-- Instances of the schemes belong to every canonical world. -/
theorem Contains.mem {L : Set Scheme} (h : Contains Ax L) {σ : Scheme} (hσ : σ ∈ L)
    {θ : Formula Atom} (hθ : θ ∈ σ.instances) (w : World Ax) : θ ∈ w.1 :=
  w.mem_of_proves (.ax (h ⟨σ, hσ, hθ⟩))

/-- Membership of a compound formula in a canonical world, in terms of its parts. -/
local macro "mem_simp" : tactic =>
  `(tactic| simp only [World.imp_mem, World.neg_mem, World.conj_mem, World.disj_mem,
      World.falsum_notMem, IsBoolean.iff (World.isBoolean _)] at *)

section V

variable (hV : Contains Ax V) {w : World Ax} {φ φ' ψ ψ' χ : Formula Atom}
include hV

theorem cond_self_mem (w : World Ax) (φ : Formula Atom) : φ ▷ φ ∈ w.1 :=
  hV.mem (σ := .ID) (by simp [V]) ⟨φ, rfl⟩ w

theorem cond_disj_mem (h₁ : φ ▷ χ ∈ w.1) (h₂ : ψ ▷ χ ∈ w.1) : (φ ⋎ ψ) ▷ χ ∈ w.1 :=
  (w.imp_mem _ _).mp (hV.mem (σ := .OR) (by simp [V]) ⟨φ, ψ, χ, rfl⟩ w)
    ((w.conj_mem _ _).mpr ⟨h₁, h₂⟩)

theorem cond_conj_mem (h₁ : φ ▷ ψ ∈ w.1) (h₂ : φ ▷ χ ∈ w.1) : (φ ⋏ ψ) ▷ χ ∈ w.1 :=
  (w.imp_mem _ _).mp (hV.mem (σ := .CM) (by simp [V]) ⟨φ, ψ, χ, rfl⟩ w)
    ((w.conj_mem _ _).mpr ⟨h₁, h₂⟩)

theorem cond_conj_mem' (h₁ : φ ▷ ψ ∈ w.1) (h₂ : φ ▷ ∼χ ∉ w.1) : (φ ⋏ χ) ▷ ψ ∈ w.1 :=
  (w.imp_mem _ _).mp (hV.mem (σ := .RM) (by simp [V]) ⟨φ, ψ, χ, rfl⟩ w)
    ((w.conj_mem _ _).mpr ⟨h₁, (w.neg_mem _).mpr h₂⟩)

/-- What would hold under a stronger antecedent `φ'` would hold under `φ` conditionally on `φ'`. -/
theorem cond_mem_of_stronger (h : φ' ▷ χ ∈ w.1) (hφ : ∀ v : World Ax, φ' ∈ v.1 → φ ∈ v.1) :
    φ ▷ (φ' ⇒ χ) ∈ w.1 := by
  have h₁ : φ' ▷ (φ' ⇒ χ) ∈ w.1 := cond_mem_mono h fun v hv => (v.imp_mem _ _).mpr fun _ => hv
  have h₂ : (φ ⋏ ∼φ') ▷ (φ' ⇒ χ) ∈ w.1 := by
    refine cond_mem_mono (cond_self_mem hV w _) fun v hv => ?_
    mem_simp
    exact fun h => absurd h hv.2
  refine (cond_mem_congr fun v => ?_).mp (cond_disj_mem hV h₁ h₂)
  have := hφ v
  mem_simp
  tauto

/-- An antecedent may be replaced by a stronger one that it would imply. -/
theorem cond_mem_of_would (h : φ ▷ χ ∈ w.1) (hφ' : φ ▷ φ' ∈ w.1)
    (hφ : ∀ v : World Ax, φ' ∈ v.1 → φ ∈ v.1) : φ' ▷ χ ∈ w.1 := by
  refine (cond_mem_congr fun v => ?_).mp (cond_conj_mem hV hφ' h)
  have := hφ v
  mem_simp
  tauto

end V

/-! ### The order -/

/-- `φ` is possible at `w`: not everything would hold if `φ`. -/
def Possible (w : World Ax) (φ : Formula Atom) : Prop := φ ▷ falsum ∉ w.1

/-- **Comparative possibility**: `φ` is more possible than `ψ` at `w`. -/
def MorePossible (w : World Ax) (φ ψ : Formula Atom) : Prop :=
  (φ ⋎ ψ) ▷ ∼ψ ∈ w.1 ∧ Possible w (φ ⋎ ψ)

section Order

variable (hV : Contains Ax V) {w : World Ax} {φ φ' ψ ψ' χ : Formula Atom}
include hV

/-- To show that `φ` is more possible than `ψ` it is enough to look at a weaker antecedent that
would imply `φ ∨ ψ`. -/
theorem morePossible_of {τ : Formula Atom} (hτ : Possible w τ) (h : τ ▷ ∼ψ ∈ w.1)
    (hor : τ ▷ (φ ⋎ ψ) ∈ w.1) (hsub : ∀ v : World Ax, φ ⋎ ψ ∈ v.1 → τ ∈ v.1) :
    MorePossible w φ ψ := by
  refine ⟨cond_mem_of_would hV h hor hsub, fun hbot => hτ ?_⟩
  refine cond_mem_mono₂ (cond_mem_of_stronger hV hbot hsub) hor fun v h₁ h₂ => ?_
  exact (v.imp_mem _ _).mp h₁ h₂

/-- A weaker formula is possible if a stronger one is. -/
theorem Possible.mono (h : Possible w φ) (hφ : ∀ v : World Ax, φ ∈ v.1 → ψ ∈ v.1) :
    Possible w ψ := by
  intro hψ
  refine h (cond_mem_of_would hV hψ (cond_mem_mono hψ fun v hv => ?_) hφ)
  exact absurd hv v.falsum_notMem

/-- Comparative possibility is asymmetric. -/
theorem MorePossible.asymm (h : MorePossible w φ ψ) : ¬ MorePossible w ψ φ := by
  intro h'
  have h₁ : (φ ⋎ ψ) ▷ ∼φ ∈ w.1 := (cond_mem_congr fun v => by mem_simp; tauto).mp h'.1
  refine h.2 (cond_mem_iff.mpr fun v hv => ?_)
  have h₂ := hv _ h₁
  have h₃ := hv _ h.1
  have h₄ := hv _ (cond_self_mem hV w _)
  mem_simp
  tauto

/-- Nothing is more possible than itself. -/
theorem MorePossible.irrefl : ¬ MorePossible w φ φ := fun h => h.asymm hV h

/-- What is more possible than something is possible. -/
theorem MorePossible.possible (h : MorePossible w φ ψ) : Possible w φ := by
  intro hφ
  have h₁ := cond_mem_of_stronger (φ := φ ⋎ ψ) hV hφ fun v hv => (v.disj_mem _ _).mpr (.inl hv)
  refine h.2 (cond_mem_iff.mpr fun v hv => ?_)
  have h₂ := hv _ h₁
  have h₃ := hv _ h.1
  have h₄ := hv _ (cond_self_mem hV w _)
  mem_simp
  tauto

/-- A stronger formula is less possible. -/
theorem MorePossible.mono_right (h : MorePossible w φ ψ)
    (hψ : ∀ v : World Ax, ψ' ∈ v.1 → ψ ∈ v.1) : MorePossible w φ ψ' := by
  refine morePossible_of hV h.2 (cond_mem_mono h.1 fun v hv => ?_)
    (cond_mem_mono₂ h.1 (cond_self_mem hV w _) fun v h₁ h₂ => ?_) fun v hv => ?_
  all_goals
    have := hψ v
    mem_simp
    tauto

/-- If `φ` is more possible than two formulas, then it is more possible than their disjunction. -/
theorem MorePossible.disj (h₁ : MorePossible w φ ψ) (h₂ : MorePossible w φ ψ') :
    MorePossible w φ (ψ ⋎ ψ') := by
  have key {θ : Formula Atom} (h : MorePossible w φ θ)
      (hsub : ∀ v : World Ax, φ ⋎ θ ∈ v.1 → φ ⋎ (ψ ⋎ ψ') ∈ v.1) :
      (φ ⋎ (ψ ⋎ ψ')) ▷ ∼θ ∈ w.1 :=
    cond_mem_mono (cond_mem_of_stronger hV h.1 hsub) fun v hv => by mem_simp; tauto
  refine ⟨cond_mem_mono₂ (key h₁ fun v hv => ?_) (key h₂ fun v hv => ?_) fun v h h' => ?_,
    h₁.possible hV |>.mono hV fun v hv => ?_⟩
  all_goals
    mem_simp
    tauto

/-- Everything possible is more possible than falsity. -/
theorem Possible.morePossible_falsum (h : Possible w φ) : MorePossible w φ falsum := by
  refine ⟨w.mem_of_proves (.nec _ (.taut fun t ht => ht.neg _ |>.mpr ht.falsum)),
    h.mono hV fun v hv => (v.disj_mem _ _).mpr (.inl hv)⟩

/-- Possible formulas are more possible than impossible ones. -/
theorem Possible.morePossible (h : Possible w φ) (hψ : ¬ Possible w ψ) : MorePossible w φ ψ := by
  refine ⟨cond_mem_mono (cond_mem_of_stronger hV (Classical.not_not.mp hψ) fun v hv => ?_)
    fun v hv => hv, h.mono hV fun v hv => ?_⟩
  all_goals
    mem_simp
    tauto

/-- **Negative transitivity** of comparative possibility. If `φ` is more possible than `ψ`, then for
every `χ` either `φ` is more possible than `χ`, or `χ` is more possible than `ψ`. This is where RM
is used. -/
theorem MorePossible.or_morePossible (h : MorePossible w φ ψ) (χ : Formula Atom) :
    MorePossible w φ χ ∨ MorePossible w χ ψ := by
  let τ := (φ ⋎ ψ) ⋎ χ
  have hτ : Possible w τ := h.2.mono hV fun v hv => (v.disj_mem _ _).mpr (.inl hv)
  have hself : τ ▷ τ ∈ w.1 := cond_self_mem hV w τ
  have h₁ : τ ▷ ∼ψ ∈ w.1 := by
    refine cond_mem_mono (cond_mem_of_stronger (φ := τ) hV h.1
      fun v hv => (v.disj_mem _ _).mpr (.inl hv)) fun v hv => ?_
    mem_simp
    tauto
  by_cases hc : τ ▷ ∼χ ∈ w.1
  · refine .inl (morePossible_of hV hτ hc (cond_mem_iff.mpr fun v hv => ?_) fun v hv => ?_)
    · have h₂ := hv _ h₁
      have h₃ := hv _ hc
      have h₄ := hv _ hself
      simp only [τ] at h₄
      mem_simp
      tauto
    · simp only [τ]
      mem_simp
      tauto
  · have hc' : τ ▷ ∼(χ ⋎ ψ) ∉ w.1 := fun hn => hc (cond_mem_mono hn fun v hv => by
      mem_simp; tauto)
    have hiff (v : World Ax) : τ ⋏ (χ ⋎ ψ) ∈ v.1 ↔ χ ⋎ ψ ∈ v.1 := by
      simp only [τ]
      mem_simp
      tauto
    refine .inr ⟨(cond_mem_congr hiff).mp (cond_conj_mem' hV h₁ hc'), fun hbot => hc' ?_⟩
    refine cond_mem_mono (cond_mem_of_stronger (φ := τ) hV hbot fun v hv => ?_) fun v hv => hv
    simp only [τ]
    mem_simp
    tauto

/-- **The conditional in terms of comparative possibility** (Lewis): `φ ▷ ψ` holds if and only if
`φ` is impossible or `φ ∧ ψ` is more possible than `φ ∧ ¬ψ`. -/
theorem cond_mem_iff_morePossible :
    φ ▷ ψ ∈ w.1 ↔ ¬ Possible w φ ∨ MorePossible w (φ ⋏ ψ) (φ ⋏ ∼ψ) := by
  have hiff (v : World Ax) : (φ ⋏ ψ) ⋎ (φ ⋏ ∼ψ) ∈ v.1 ↔ φ ∈ v.1 := by
    mem_simp
    tauto
  constructor
  · intro h
    refine or_iff_not_imp_left.mpr fun hφ => ⟨(cond_mem_congr hiff).mpr
      (cond_mem_mono h fun v hv => ?_), (Classical.not_not.mp hφ).mono hV fun v => (hiff v).mpr⟩
    mem_simp
    tauto
  · rintro (h | h)
    · exact cond_mem_mono (Classical.not_not.mp h) fun v hv => absurd hv v.falsum_notMem
    · refine cond_mem_mono₂ ((cond_mem_congr hiff).mp h.1) (cond_self_mem hV w φ) fun v h₁ h₂ => ?_
      mem_simp
      tauto

end Order

/-! ### Lewis's axioms for V -/

/-- If all instances of the schemes in `L'` belong to all canonical worlds of the system with the
schemes `L`, then the system of `L'` is contained in the system of `L`. -/
private theorem proves_of_forall_mem {L L' : Set Scheme} {φ : Formula Atom}
    (h : ∀ σ ∈ L', ∀ θ ∈ (σ.instances : Set (Formula Atom)), ∀ w : World (axiomsOf L), θ ∈ w.1)
    (hφ : Proves (axiomsOf L') φ) : Proves (axiomsOf L) φ :=
  hφ.trans_axioms fun θ ⟨σ, hσ, hθ⟩ => proves_iff_forall_mem.mpr (h σ hσ θ hθ)

/-- **Lewis's axioms for V.** The schemes ID, MOD and EXP, which Lewis uses, give the same theorems
as ID, OR, CM and RM. -/
theorem proves_lewisV_iff {φ : Formula Atom} :
    Proves (axiomsOf lewisV) φ ↔ Proves (axiomsOf V) φ := by
  constructor
  · refine proves_of_forall_mem ?_
    have hV : Contains (axiomsOf V : Set (Formula Atom)) V := subset_rfl
    rintro σ (rfl | rfl | rfl)
    · rintro _ ⟨φ, rfl⟩ w
      exact cond_self_mem hV w φ
    · rintro _ ⟨φ, ψ, rfl⟩ w
      refine (w.imp_mem _ _).mpr fun h => ?_
      have h₁ : ∼φ ▷ falsum ∈ w.1 := cond_mem_mono₂ h (cond_self_mem hV w _) fun v h₁ h₂ =>
        absurd h₁ ((v.neg_mem _).mp h₂)
      have h₂ : (ψ ⋏ ∼φ) ▷ φ ∈ w.1 :=
        cond_mem_of_would hV h (cond_mem_mono h₁ fun v hv => absurd hv v.falsum_notMem)
          fun v hv => ((v.conj_mem _ _).mp hv).2
      refine cond_mem_mono₂ (cond_mem_of_stronger (φ := ψ) hV h₂
        fun v hv => ((v.conj_mem _ _).mp hv).1) (cond_self_mem hV w ψ) fun v h₁ h₂ => ?_
      mem_simp
      tauto
    · rintro _ ⟨φ, ψ, χ, rfl⟩ w
      refine (w.disj_mem _ _).mpr (or_iff_not_imp_left.mpr fun h => ?_)
      refine (w.isBoolean.iff _ _).mpr ⟨fun h' => ?_, fun h' => ?_⟩
      · refine cond_mem_mono₂ (cond_mem_of_stronger (φ := φ) hV h'
          fun v hv => ((v.conj_mem _ _).mp hv).1) (cond_self_mem hV w φ) fun v h₁ h₂ => ?_
        mem_simp
        tauto
      · refine cond_mem_mono₂ (cond_conj_mem' hV h' h) (cond_self_mem hV w _) fun v h₁ h₂ => ?_
        mem_simp
        tauto
  · refine proves_of_forall_mem ?_
    have hL : Contains (axiomsOf lewisV : Set (Formula Atom)) lewisV := subset_rfl
    have hID (w : World (axiomsOf lewisV)) (φ : Formula Atom) : φ ▷ φ ∈ w.1 :=
      hL.mem (σ := .ID) (by simp [lewisV]) ⟨φ, rfl⟩ w
    have hEXP (w : World (axiomsOf lewisV)) (φ ψ χ : Formula Atom) : φ ▷ ∼ψ ∈ w.1 ∨
        ((φ ⋏ ψ) ▷ χ ∈ w.1 ↔ φ ▷ (ψ ⇒ χ) ∈ w.1) := by
      have := hL.mem (σ := .EXP) (by simp [lewisV]) ⟨φ, ψ, χ, rfl⟩ w
      rwa [w.disj_mem, w.isBoolean.iff] at this
    rintro σ (rfl | rfl | rfl | rfl)
    · rintro _ ⟨φ, rfl⟩ w
      exact hID w φ
    · rintro _ ⟨φ, ψ, χ, rfl⟩ w
      refine (w.imp_mem _ _).mpr fun h => ?_
      obtain ⟨h₁, h₂⟩ := (w.conj_mem _ _).mp h
      have key {θ : Formula Atom} (h : θ ▷ χ ∈ w.1)
          (hθ : ∀ v : World (axiomsOf lewisV), θ ∈ v.1 → φ ⋎ ψ ∈ v.1) :
          (φ ⋎ ψ) ▷ (θ ⇒ χ) ∈ w.1 := by
        rcases hEXP w (φ ⋎ ψ) θ χ with h' | h'
        · exact cond_mem_mono h' fun v hv => by mem_simp; tauto
        · refine h'.mp ((cond_mem_congr fun v => ?_).mp h)
          have := hθ v
          mem_simp
          tauto
      refine cond_mem_iff.mpr fun v hv => ?_
      have h₃ := hv _ (key h₁ fun v hv => (v.disj_mem _ _).mpr (.inl hv))
      have h₄ := hv _ (key h₂ fun v hv => (v.disj_mem _ _).mpr (.inr hv))
      have h₅ := hv _ (hID w _)
      mem_simp
      tauto
    · rintro _ ⟨φ, ψ, χ, rfl⟩ w
      refine (w.imp_mem _ _).mpr fun h => ?_
      obtain ⟨h₁, h₂⟩ := (w.conj_mem _ _).mp h
      rcases hEXP w φ ψ χ with h' | h'
      · -- Here `φ` is impossible, and MOD applies.
        have h₃ : φ ▷ ∼φ ∈ w.1 := cond_mem_mono₂ h₁ h' fun v h h' => absurd h ((v.neg_mem _).mp h')
        have h₄ : ∼∼φ ▷ ∼φ ∈ w.1 := (cond_mem_congr fun v => by mem_simp; tauto).mp h₃
        have h₅ : (φ ⋏ ψ) ▷ ∼φ ∈ w.1 :=
          (w.imp_mem _ _).mp (hL.mem (σ := .MOD) (by simp [lewisV]) ⟨∼φ, φ ⋏ ψ, rfl⟩ w) h₄
        exact cond_mem_mono₂ h₅ (hID w _) fun v h h' =>
          absurd ((v.conj_mem _ _).mp h').1 ((v.neg_mem _).mp h)
      · exact h'.mpr (cond_mem_mono h₂ fun v hv => (v.imp_mem _ _).mpr fun _ => hv)
    · rintro _ ⟨φ, ψ, χ, rfl⟩ w
      refine (w.imp_mem _ _).mpr fun h => ?_
      obtain ⟨h₁, h₂⟩ := (w.conj_mem _ _).mp h
      refine ((hEXP w φ χ ψ).resolve_left ((w.neg_mem _).mp h₂)).mpr ?_
      exact cond_mem_mono h₁ fun v hv => (v.imp_mem _ _).mpr fun _ => hv

end ConditionalLogic
