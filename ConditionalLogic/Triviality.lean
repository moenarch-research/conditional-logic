/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import ConditionalLogic.Selection
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Triviality

Stalnaker proposed that the probability of a conditional is the conditional probability of the
consequent given the antecedent. Lewis proved that this fails, for every way to assign propositions
to conditionals, if it is to hold for a class of probability measures that is closed under
conditioning, except in trivial cases.

The statement has three parts. The class `𝓜` of probability measures is closed under conditioning on
events of positive probability. The conditional is any operation `arrow` that sends two events to an
event, the same for all measures in the class. The hypothesis is that the probability of `arrow A C`
is the conditional probability `P[C | A]` for all measures in the class that give `A` positive
probability. The conclusion is that no measure in the class gives positive probability to three
disjoint events.

The conditional of Stalnaker has another probability, which Lewis found by *imaging*: each world
gives its probability to the closest world at which the antecedent is true.

## Main statements

* `ConditionalLogic.prob_arrow_eq`: the probability of the conditional would be the probability of
  the consequent.
* `ConditionalLogic.triviality`: there are no three disjoint events of positive probability.
* `ConditionalLogic.StalnakerFrame.prob_would`: the probability of Stalnaker's conditional.

## References

* D. Lewis, *Probabilities of conditionals and conditional probabilities*, The Philosophical Review
  85 (1976)
-/

@[expose] public section

namespace ConditionalLogic

universe v

open MeasureTheory ProbabilityTheory

variable {Ω : Type v} [MeasurableSpace Ω]

/-- A class of probability measures that is closed under conditioning on events of positive
probability. -/
structure IsClosedUnderConditioning (𝓜 : Set (Measure Ω)) : Prop where
  /-- All members are probability measures. -/
  isProbabilityMeasure {P : Measure Ω} : P ∈ 𝓜 → IsProbabilityMeasure P
  /-- Conditioning stays in the class. -/
  cond_mem {P : Measure Ω} {B : Set Ω} : P ∈ 𝓜 → MeasurableSet B → P B ≠ 0 → P[|B] ∈ 𝓜

/-- The hypothesis that Lewis refutes: `arrow` sends events to events, and the probability of
`arrow A C` is the conditional probability of `C` given `A`, for all measures in the class that give
`A` positive probability. -/
structure IsProbabilityConditional (𝓜 : Set (Measure Ω)) (arrow : Set Ω → Set Ω → Set Ω) :
    Prop where
  /-- Conditionals are events. -/
  measurableSet {A C : Set Ω} : MeasurableSet A → MeasurableSet C → MeasurableSet (arrow A C)
  /-- The probability of the conditional is the conditional probability. -/
  prob_eq {P : Measure Ω} {A C : Set Ω} : P ∈ 𝓜 → MeasurableSet A → MeasurableSet C → P A ≠ 0 →
    P (arrow A C) = P[C | A]

variable {𝓜 : Set (Measure Ω)} {arrow : Set Ω → Set Ω → Set Ω}

/-- **Lewis's lemma.** If the consequent and its negation are both compatible with the antecedent,
then the probability of the conditional is the probability of the consequent. -/
theorem prob_arrow_eq (h𝓜 : IsClosedUnderConditioning 𝓜) (h : IsProbabilityConditional 𝓜 arrow)
    {P : Measure Ω} (hP : P ∈ 𝓜) {A C : Set Ω} (hA : MeasurableSet A) (hC : MeasurableSet C)
    (h₁ : P (A ∩ C) ≠ 0) (h₂ : P (A ∩ Cᶜ) ≠ 0) : P (arrow A C) = P C := by
  have := h𝓜.isProbabilityMeasure hP
  have hX := h.measurableSet hA hC
  -- Conditioning on `D` makes the conditional have the probability of `C` given `D ∩ A`.
  have key {D : Set Ω} (hD : MeasurableSet D) (hAD : P (A ∩ D) ≠ 0) :
      P (D ∩ arrow A C) = P[C | D ∩ A] * P D := by
    have hD0 : P D ≠ 0 := fun h0 => hAD (measure_mono_null Set.inter_subset_right h0)
    have hDA : P[A | D] ≠ 0 := by
      rw [cond_apply hD, Set.inter_comm]
      exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (measure_ne_top P D)) hAD
    rw [← cond_cond_eq_cond_inter hD hA, ← h.prob_eq (h𝓜.cond_mem hP hD hD0) hA hC hDA,
      cond_mul_eq_inter hD]
  have hC1 : P[C | C ∩ A] = 1 := by
    rw [cond_apply (hC.inter hA), Set.inter_right_comm, Set.inter_self]
    exact ENNReal.inv_mul_cancel (Set.inter_comm A C ▸ h₁) (measure_ne_top _ _)
  have hC0 : P[C | Cᶜ ∩ A] = 0 := by
    rw [cond_apply (hC.compl.inter hA), Set.inter_right_comm, Set.compl_inter_self,
      Set.empty_inter, measure_empty, mul_zero]
  rw [← measure_inter_add_sdiff (arrow A C) hC, Set.sdiff_eq, Set.inter_comm _ C,
    Set.inter_comm _ Cᶜ, key hC h₁, key hC.compl h₂, hC1, hC0, one_mul, zero_mul, add_zero]

/-- **Lewis's triviality theorem.** If a class of probability measures is closed under conditioning
and has a conditional whose probability is always the conditional probability, then no measure in
the class gives positive probability to three pairwise disjoint events. -/
theorem triviality (h𝓜 : IsClosedUnderConditioning 𝓜) (h : IsProbabilityConditional 𝓜 arrow)
    {P : Measure Ω} (hP : P ∈ 𝓜) {C D E : Set Ω} (hC : MeasurableSet C) (hD : MeasurableSet D)
    (hE : MeasurableSet E) (hCD : Disjoint C D) (hCE : Disjoint C E) (hDE : Disjoint D E) :
    P C = 0 ∨ P D = 0 ∨ P E = 0 := by
  by_contra! hne
  obtain ⟨hC0, hD0, hE0⟩ := hne
  have := h𝓜.isProbabilityMeasure hP
  have hA := hC.union hD
  have hAC : (C ∪ D) ∩ C = C := Set.inter_eq_self_of_subset_right Set.subset_union_left
  have hsub : D ⊆ (C ∪ D) ∩ Cᶜ := fun x hx => ⟨.inr hx, Set.disjoint_right.mp hCD hx⟩
  have h₁ := prob_arrow_eq h𝓜 h hP hA hC (hAC.symm ▸ hC0)
    fun h0 => hD0 (measure_mono_null hsub h0)
  have hA0 : P (C ∪ D) ≠ 0 := fun h0 => hC0 (measure_mono_null Set.subset_union_left h0)
  -- So `P C = P C / P (C ∪ D)`, and `C ∪ D` has probability one.
  rw [h.prob_eq hP hA hC hA0] at h₁
  have h₂ := cond_mul_eq_inter hA C P
  rw [h₁, hAC] at h₂
  have h₃ : P (C ∪ D) = 1 := by
    have := (ENNReal.mul_right_inj hC0 (measure_ne_top P C)).mp (h₂.trans (mul_one _).symm)
    exact this
  have h₄ : P (C ∪ D) + P E ≤ 1 := by
    rw [← measure_union (Set.disjoint_union_left.mpr ⟨hCE, hDE⟩) hE]
    exact prob_le_one
  rw [h₃] at h₄
  exact hE0 (nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp
    (h₄.trans (add_zero 1).ge)))

/-- **Imaging.** In a Stalnaker frame in which `A` is possible at every world, let `f w` be the
world that `w` selects for `A`. The probability of Stalnaker's conditional `A > C` is the
probability of `C` after each world has given its probability to the world that it selects. -/
theorem StalnakerFrame.prob_would {W : Type v} (F : StalnakerFrame W) {A : Set W} {f : W → W}
    (hf : ∀ w, F.choose w A = some (f w)) (P : PMF W) (C : Set W) :
    P.toOuterMeasure {w | F.would w A C} = (P.map f).toOuterMeasure C := by
  rw [PMF.toOuterMeasure_map_apply]
  congr 1
  ext w
  exact ModalLogic.Counterfactual.would_singleSelection_iff (hf w)

end ConditionalLogic
