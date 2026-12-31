/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import ConditionalLogic.Limit

/-!
# Invalid principles

The material and the strict conditional satisfy principles that fail for the conditionals of
Stalnaker and Lewis: strengthening of the antecedent, transitivity and contraposition. This file
shows that they are not theorems even of C2, the strongest of the systems here, together with three
more principles that are discussed in the literature: import and export, simplification of
disjunctive antecedents, and the step from "or" to "if". All countermodels use one frame, in which
the worlds are the natural numbers and smaller numbers are closer.

It also shows that the systems are different: conditional excluded middle separates C2 from VC,
centering separates VC from VW, modus ponens separates VW from V, and rational monotonicity does
not follow from the other schemes of V.

## Main statements

* `ConditionalLogic.not_proves_C2_strengthening`, `not_proves_C2_transitivity`,
  `not_proves_C2_contraposition`, `not_proves_C2_export`, `not_proves_C2_import`,
  `not_proves_C2_simplification`, `not_proves_C2_orToIf`.
* `ConditionalLogic.not_proves_VC_CEM`, `ConditionalLogic.not_proves_VW_CS`,
  `ConditionalLogic.not_proves_V_MP`, `ConditionalLogic.not_proves_RM`.
* `ConditionalLogic.strengthening_iff_strict`: strengthening the antecedent is valid exactly for the
  strict conditionals.

## References

* R. C. Stalnaker, *A theory of conditionals*, in: Studies in Logical Theory, 1968
* D. Lewis, *Counterfactuals*, 1973, §3.4
* P. Égré and H. Rott, *The logic of conditionals*, The Stanford Encyclopedia of Philosophy
-/

@[expose] public section

namespace ConditionalLogic

universe v

open ModalLogic (Frame Valuation)
open ModalLogic.Counterfactual
open Formula

variable {W : Type v}

/-- The valuation of three atoms by three sets of worlds. -/
def threeSets (P Q R : Set W) : Valuation W ℕ
  | w, 0 => w ∈ P
  | w, 1 => w ∈ Q
  | w, _ => w ∈ R

/-! ### Principles that fail in C2 -/

/-- A formula that is false somewhere in the frame on the natural numbers is not a theorem of C2. -/
theorem not_proves_C2_of_nat {φ : Formula ℕ} (V : Valuation ℕ ℕ) (w : ℕ)
    (h : w ∉ truth StalnakerFrame.nat.would V φ) : ¬ Proves (axiomsOf C2) φ :=
  fun hφ => h (hφ.valid (isNormal_ofSelection _) StalnakerFrame.nat.holds_C2 V w)

/-- **Strengthening of the antecedent** `(p ▷ r) → (p ∧ q) ▷ r` is not a theorem of C2. -/
theorem not_proves_C2_strengthening :
    ¬ Proves (axiomsOf C2) ((atom 0 ▷ atom 2) ⇒ (atom 0 ⋏ atom 1) ▷ atom 2) := by
  refine not_proves_C2_of_nat (threeSets {0, 1} {1} {0}) 2 fun h => ?_
  rw [mem_truth_imp, mem_truth_cond, mem_truth_cond, truth_conj] at h
  have h₁ := (StalnakerFrame.would_nat (w := 2) (n := 0) (A := {0, 1}) (by simp)
    ⟨by simp, fun n _ => n.zero_le⟩).mpr (show 0 ∈ ({0} : Set ℕ) from rfl)
  have h₂ := (StalnakerFrame.would_nat (w := 2) (n := 1) (A := {0, 1} ∩ {1}) (by simp)
    ⟨by simp, fun n hn => (hn.2 : n = 1).ge⟩).mp (h h₁)
  exact absurd (show (1 : ℕ) = 0 from h₂) one_ne_zero

/-- **Transitivity** `(p ▷ q) ∧ (q ▷ r) → (p ▷ r)` is not a theorem of C2. -/
theorem not_proves_C2_transitivity :
    ¬ Proves (axiomsOf C2) (((atom 0 ▷ atom 1) ⋏ (atom 1 ▷ atom 2)) ⇒ atom 0 ▷ atom 2) := by
  refine not_proves_C2_of_nat (threeSets {1} {0, 1} {0}) 2 fun h => ?_
  rw [mem_truth_imp, truth_conj] at h
  have least₁ : IsLeast ({1} : Set ℕ) 1 := isLeast_singleton
  have h₁ := (StalnakerFrame.would_nat (w := 2) (by simp) least₁).mpr
    (show 1 ∈ ({0, 1} : Set ℕ) by simp)
  have h₂ := (StalnakerFrame.would_nat (w := 2) (n := 0) (A := {0, 1}) (by simp)
    ⟨by simp, fun n _ => n.zero_le⟩).mpr (show 0 ∈ ({0} : Set ℕ) from rfl)
  have h₃ := (StalnakerFrame.would_nat (w := 2) (by simp) least₁).mp (h ⟨h₁, h₂⟩)
  exact absurd (show (1 : ℕ) = 0 from h₃) one_ne_zero

/-- **Contraposition** `(p ▷ q) → (¬q ▷ ¬p)` is not a theorem of C2. -/
theorem not_proves_C2_contraposition :
    ¬ Proves (axiomsOf C2) ((atom 0 ▷ atom 1) ⇒ ∼atom 1 ▷ ∼atom 0) := by
  refine not_proves_C2_of_nat (threeSets {0, 1} {1}ᶜ ∅) 2 fun h => ?_
  rw [mem_truth_imp, mem_truth_cond, mem_truth_cond, truth_neg, truth_neg] at h
  have h₁ := (StalnakerFrame.would_nat (w := 2) (n := 0) (A := {0, 1}) (by simp)
    ⟨by simp, fun n _ => n.zero_le⟩).mpr (show 0 ∈ ({1}ᶜ : Set ℕ) by simp)
  have h₂ := (StalnakerFrame.would_nat (w := 2) (n := 1) (A := {1}ᶜᶜ) (by simp)
    ⟨by simp, fun n hn => by rw [compl_compl] at hn; exact (hn : n = 1).ge⟩).mp (h h₁)
  exact h₂ (show 1 ∈ ({0, 1} : Set ℕ) by simp)

/-- **Import** `(p ▷ (q ▷ r)) → (p ∧ q) ▷ r` is not a theorem of C2. -/
theorem not_proves_C2_import :
    ¬ Proves (axiomsOf C2)
      ((atom 0 ▷ (atom 1 ▷ atom 2)) ⇒ (atom 0 ⋏ atom 1) ▷ atom 2) := by
  refine not_proves_C2_of_nat (threeSets {1, 3} {0, 3} {0}) 2 fun h => ?_
  rw [mem_truth_imp, mem_truth_cond, mem_truth_cond, truth_conj] at h
  have h₁ := (StalnakerFrame.would_nat (w := 2) (n := 1) (A := {1, 3})
    (B := {n | StalnakerFrame.nat.would n {0, 3} {0}}) (by simp)
    ⟨by simp, fun n hn => by rcases hn with rfl | rfl <;> simp⟩).mpr
    ((StalnakerFrame.would_nat (w := 1) (n := 0) (A := {0, 3}) (by simp)
      ⟨by simp, fun n _ => n.zero_le⟩).mpr (show 0 ∈ ({0} : Set ℕ) from rfl))
  have h₂ := (StalnakerFrame.would_nat (w := 2) (n := 3) (A := {1, 3} ∩ {0, 3}) (by simp)
    ⟨by simp, fun n hn => by rcases hn with ⟨rfl | rfl, h | h⟩ <;> simp_all⟩).mp (h h₁)
  exact absurd (show (3 : ℕ) = 0 from h₂) (by simp)

/-- **Export** `((p ∧ q) ▷ r) → (p ▷ (q ▷ r))` is not a theorem of C2. -/
theorem not_proves_C2_export :
    ¬ Proves (axiomsOf C2)
      (((atom 0 ⋏ atom 1) ▷ atom 2) ⇒ atom 0 ▷ (atom 1 ▷ atom 2)) := by
  refine not_proves_C2_of_nat (threeSets {1, 3} {0, 3} {3}) 2 fun h => ?_
  rw [mem_truth_imp, mem_truth_cond, mem_truth_cond, truth_conj] at h
  have h₂ := (StalnakerFrame.would_nat (w := 2) (n := 3) (A := {1, 3} ∩ {0, 3}) (by simp)
    ⟨by simp, fun n hn => by rcases hn with ⟨rfl | rfl, h | h⟩ <;> simp_all⟩).mpr
    (show 3 ∈ ({3} : Set ℕ) from rfl)
  have h₁ := (StalnakerFrame.would_nat (w := 2) (n := 1) (A := {1, 3}) (by simp)
    ⟨by simp, fun n hn => by rcases hn with rfl | rfl <;> simp⟩).mp (h h₂)
  have h₃ := (StalnakerFrame.would_nat (w := 1) (n := 0) (A := {0, 3}) (by simp)
    ⟨by simp, fun n _ => n.zero_le⟩).mp h₁
  exact absurd (show (0 : ℕ) = 3 from h₃) (by simp)

/-- **Simplification of disjunctive antecedents** `((p ∨ q) ▷ r) → (q ▷ r)` is not a theorem of
C2. -/
theorem not_proves_C2_simplification :
    ¬ Proves (axiomsOf C2) (((atom 0 ⋎ atom 1) ▷ atom 2) ⇒ atom 1 ▷ atom 2) := by
  refine not_proves_C2_of_nat (threeSets {0} {1} {0}) 2 fun h => ?_
  rw [mem_truth_imp, mem_truth_cond, mem_truth_cond, truth_disj] at h
  have h₁ := (StalnakerFrame.would_nat (w := 2) (n := 0) (A := {0} ∪ {1}) (by simp)
    ⟨by simp, fun n _ => n.zero_le⟩).mpr (show 0 ∈ ({0} : Set ℕ) from rfl)
  have h₂ := (StalnakerFrame.would_nat (w := 2) (by simp)
    (isLeast_singleton : IsLeast ({1} : Set ℕ) 1)).mp (h h₁)
  exact absurd (show (1 : ℕ) = 0 from h₂) one_ne_zero

/-- **From "or" to "if"** `(p ∨ q) → (¬p ▷ q)` is not a theorem of C2. -/
theorem not_proves_C2_orToIf :
    ¬ Proves (axiomsOf C2) ((atom 0 ⋎ atom 1) ⇒ ∼atom 0 ▷ atom 1) := by
  refine not_proves_C2_of_nat (threeSets {2} ∅ ∅) 2 fun h => ?_
  rw [mem_truth_imp, mem_truth_cond, truth_disj, truth_neg] at h
  exact (StalnakerFrame.would_nat (w := 2) (n := 0) (A := {2}ᶜ) (by simp)
    ⟨by simp, fun n _ => n.zero_le⟩).mp (h (.inl rfl))

/-! ### The systems are different -/

/-- The similarity order in which every world is closest to itself and all other worlds are equally
similar. -/
def Similarity.flat (W : Type v) : Similarity W where
  access _ := Set.univ
  le w u v := v = w → u = w
  refl _ _ := id
  trans _ _ _ _ h₁ h₂ := h₁ ∘ h₂

/-- The flat order is total. -/
theorem Similarity.isTotal_flat (W : Type v) : (Similarity.flat W).IsTotal := by
  intro w u _ v _
  by_cases h : u = w
  · exact .inl fun _ => h
  · exact .inr fun h' => absurd h' h

/-- The flat order is centered: no other world is as similar to a world as the world itself. -/
theorem Similarity.isCentered_flat (W : Type v) : (Similarity.flat W).IsCentered :=
  ⟨fun _ => ⟨trivial, fun _ _ _ => rfl⟩, fun _ _ _ h => h rfl⟩

/-- **Conditional excluded middle** is not a theorem of Lewis's logic VC. It is an axiom of
Stalnaker's logic C2. -/
theorem not_proves_VC_CEM :
    ¬ Proves (axiomsOf VC) ((atom 0 ▷ atom 1) ⋎ (atom 0 ▷ ∼atom 1)) := by
  intro h
  have hM := Similarity.isTotal_flat ℕ
  have := h.valid (Similarity.isNormal_would _)
    (Similarity.holds_VC hM (Similarity.isCentered_flat ℕ)) (threeSets {0, 1} {0} ∅) 2
  rw [truth_disj] at this
  rcases this with h | h
  · obtain ⟨v, -, hv, -, hB⟩ := h 0 trivial (.inl rfl)
    refine absurd (hB 1 trivial (.inr rfl) fun hv' => ?_) one_ne_zero
    subst hv'
    exact absurd hv (by simp [truth, threeSets])
  · obtain ⟨v, -, hv, -, hB⟩ := h 0 trivial (.inl rfl)
    refine hB 0 trivial (.inl rfl) (fun hv' => ?_) rfl
    subst hv'
    exact absurd hv (by simp [truth, threeSets])

/-- The similarity order in which all worlds are equally similar. -/
def Similarity.indifferent (W : Type v) : Similarity W where
  access _ := Set.univ
  le _ _ _ := True
  refl _ _ := trivial
  trans _ _ _ _ _ _ := trivial

/-- **Conjunctive sufficiency** `p ∧ q → (p ▷ q)` is not a theorem of VW. -/
theorem not_proves_VW_CS :
    ¬ Proves (axiomsOf VW) ((atom 0 ⋏ atom 1) ⇒ atom 0 ▷ atom 1) := by
  intro h
  have := h.valid (Similarity.isNormal_would (Similarity.indifferent ℕ))
    (Similarity.holds_VW (fun _ _ _ _ _ => .inl trivial) fun _ => ⟨trivial, fun _ _ => trivial⟩)
    (threeSets {0, 1} {0} ∅) 0
  rw [mem_truth_imp, truth_conj] at this
  obtain ⟨v, -, -, -, hB⟩ := this ⟨.inl rfl, rfl⟩ 0 trivial (.inl rfl)
  exact one_ne_zero (hB 1 trivial (.inr rfl) trivial)

/-- **Modus ponens** for the conditional is not a theorem of V. -/
theorem not_proves_V_MP : ¬ Proves (axiomsOf V) ((atom 0 ▷ atom 1) ⇒ atom 0 ⇒ atom 1) := by
  intro h
  let M : Similarity Unit := ⟨fun _ => ∅, fun _ _ _ => True, fun _ _ => trivial,
    fun _ _ _ _ _ _ => trivial⟩
  exact h.valid M.isNormal_would (Similarity.holds_V fun _ _ h => h.elim)
    (threeSets Set.univ ∅ ∅) () (fun _ h => h.elim) trivial

/-- **Rational monotonicity** does not follow from the schemes ID, OR and CM, together with
centering. The countermodel has two worlds that are not comparable. -/
theorem not_proves_RM : ¬ Proves (axiomsOf {.ID, .OR, .CM, .MP, .CS})
    (((atom 0 ▷ atom 1) ⋏ ∼(atom 0 ▷ ∼atom 2)) ⇒ (atom 0 ⋏ atom 2) ▷ atom 1) := by
  intro h
  -- From the point of view of any world `w`, the world `w` is closest, and `0` is closer than `1`.
  let M : Similarity ℕ :=
    { access := fun _ => Set.univ
      le := fun w u v => u = w ∨ u = v ∧ v ≠ w ∨ u = 0 ∧ v = 1 ∧ v ≠ w
      refl := fun w u => by omega
      trans := fun w u v x => by omega }
  have hC : M.IsCentered := by
    refine ⟨fun w => ⟨trivial, fun v _ => .inl rfl⟩, fun w v _ (h : _ ∨ _ ∨ _) => ?_⟩
    omega
  have := h.valid M.isNormal_would (by
    rintro σ (rfl | rfl | rfl | rfl | rfl)
    exacts [M.holds_ID, M.holds_OR, M.holds_CM, Similarity.holds_MP hC.1, Similarity.holds_CS hC])
    (threeSets {0, 1, 2} {0, 2} {1, 2}) 3
  rw [mem_truth_imp, truth_conj, truth_neg, mem_truth_cond, truth_conj] at this
  have h₁ : M.would 3 {0, 1, 2} {0, 2} := by
    rintro u - (rfl | rfl | rfl)
    · refine ⟨0, trivial, .inl rfl, M.refl _ _, fun z _ hz (h : _ ∨ _ ∨ _) => ?_⟩
      rcases hz with rfl | rfl | rfl <;> simp at h ⊢
    · refine ⟨0, trivial, .inl rfl, .inr (.inr ⟨rfl, rfl, by simp⟩),
        fun z _ hz (h : _ ∨ _ ∨ _) => ?_⟩
      rcases hz with rfl | rfl | rfl <;> simp at h ⊢
    · refine ⟨2, trivial, .inr (.inr rfl), M.refl _ _, fun z _ hz (h : _ ∨ _ ∨ _) => ?_⟩
      rcases hz with rfl | rfl | rfl <;> simp at h ⊢
  have h₂ : ¬ M.would 3 {0, 1, 2} {1, 2}ᶜ := by
    intro h
    obtain ⟨v, -, hv, hle, hB⟩ := h 2 trivial (.inr (.inr rfl))
    have : v = 2 := by
      change _ ∨ _ ∨ _ at hle
      rcases hv with rfl | rfl | rfl <;> simp at hle ⊢
    subst this
    exact hB 2 trivial (.inr (.inr rfl)) (M.refl _ _) (.inr rfl)
  obtain ⟨v, -, hv, hle, hB⟩ := this ⟨h₁, h₂⟩ 1 trivial ⟨.inr (.inl rfl), .inl rfl⟩
  have h₃ : (1 : ℕ) ∈ ({0, 2} : Set ℕ) :=
    hB 1 trivial ⟨.inr (.inl rfl), .inl rfl⟩ (by
      change _ ∨ _ ∨ _ at hle ⊢
      have hv' : v = 1 ∨ v = 2 := hv.2
      omega)
  simp at h₃

/-! ### Strengthening and the strict conditional -/

/-- **Strengthening the antecedent and the strict conditional.** Among the selection functions that
satisfy the conditions of ID and OR, those that allow strengthening of the antecedent are exactly
those that select all accessible antecedent worlds. -/
theorem strengthening_iff_strict {s : Selector W} (hID : Success s)
    (hOR : ∀ w A B, s w (A ∪ B) ⊆ s w A ∪ s w B) :
    (∀ w A B D, Would s w A D → Would s w (A ∩ B) D) ↔
      ∃ F : Frame W, s = accessibleSelection F := by
  constructor
  · intro h
    refine ⟨⟨fun w v => v ∈ s w Set.univ⟩, ?_⟩
    funext w A
    refine Set.Subset.antisymm (fun v hv => ⟨?_, hID w A hv⟩) fun v ⟨hv, hA⟩ => ?_
    · have := h w Set.univ A _ subset_rfl
      rw [Set.univ_inter] at this
      exact this hv
    · have := hOR w A Aᶜ
      rw [Set.union_compl_self] at this
      exact (this hv).resolve_right fun h => hID w _ h hA
  · rintro ⟨F, rfl⟩ w A B D h v ⟨hv, hA, -⟩
    exact h ⟨hv, hA⟩

end ConditionalLogic
