/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import ConditionalLogic.FiniteModel

/-!
# The limit assumption

The limit assumption says that among the accessible antecedent worlds there are always most similar
ones. Lewis rejected it and Stalnaker accepted it. This file shows what depends on it.

* It is equivalent to the principle that the consequents of an antecedent are closed under
  arbitrary intersections, and not only finite ones.
* It is not expressed by any formula, because the theorems of VC are the same with and without it
  (`ConditionalLogic.proves_VC_iff_isRanked`). But it is not harmless for infinite sets of premises.
  There is a set of formulas that is consistent in C2 and that no selection function with Lewis's
  conditions satisfies. So for the frames of Stalnaker completeness holds for theorems and not for
  consequences of infinite sets.

## Main definitions

* `ConditionalLogic.StalnakerFrame.nat`: the frame on the natural numbers in which each number is
  closest to itself, and then smaller numbers are closer.

## Main statements

* `ConditionalLogic.Similarity.limitAssumption_iff`: the limit assumption and infinite closure.
* `ConditionalLogic.exists_consistent_not_satisfiable`: C2 is not strongly complete for Stalnaker
  frames, and VC is not for selection functions.

## References

* D. Lewis, *Counterfactuals*, 1973, §1.4
* H. G. Herzberger, *Counterfactuals and consistency*, The Journal of Philosophy 76 (1979)
-/

@[expose] public section

namespace ConditionalLogic

universe v

open ModalLogic (Valuation)
open ModalLogic.Counterfactual
open Formula

variable {W : Type v}

/-- **The limit assumption is infinite closure.** For a total similarity order the limit assumption
holds if and only if all the consequents of an antecedent are true together: if `A`, then the
intersection of all `B` such that if `A`, then `B`. -/
theorem Similarity.limitAssumption_iff {M : Similarity W} (hM : M.IsTotal) :
    M.LimitAssumption ↔ ∀ w A, M.would w A (⋂₀ {B | M.would w A B}) := by
  constructor
  · intro h w A
    rw [would_iff_select hM (h w A)]
    exact fun v hv B hB => (would_iff_select hM (h w A)).mp hB hv
  · rintro h w A ⟨u, hu, huA⟩
    obtain ⟨v, hv, hvA, -, hvB⟩ := h w A u hu huA
    refine ⟨v, hv, hvA, fun x hx hxA => ?_⟩
    refine hvB v hv hvA (M.refl w v) {z | M.le w z x} ?_
    exact (would_iff_of_isTotal hM).mpr (.inr ⟨x, hx, hxA, fun z _ _ hz => hz⟩)

open Classical in
/-- The Stalnaker frame on the natural numbers in which each number is closest to itself, and
otherwise a smaller number is closer than a larger one. -/
noncomputable def StalnakerFrame.nat : StalnakerFrame ℕ where
  choose w A := if w ∈ A then some w else if h : ∃ n, n ∈ A then some (Nat.find h) else none
  success {w v A} hv := by
    split_ifs at hv with h₁ h₂
    · exact Option.some.inj hv ▸ h₁
    · exact Option.some.inj hv ▸ Nat.find_spec h₂
  centered hw := ite_eq_left hw
  reciprocity {w A B} hA hB := by
    simp only [singleSelection, Set.subset_def, Set.mem_ofPred_eq] at hA hB
    have key {X Y : Set ℕ} (hX : ∀ v, (if w ∈ X then some w else
        if h : ∃ n, n ∈ X then some (Nat.find h) else none) = some v → v ∈ Y) (hw : w ∈ X) :
        w ∈ Y := hX w (ite_eq_left hw)
    by_cases hwA : w ∈ A
    · rw [ite_eq_left hwA, ite_eq_left (key hA hwA)]
    · have hwB : w ∉ B := fun h => hwA (key hB h)
      simp only [ite_eq_right hwA, ite_eq_right hwB] at hA hB ⊢
      by_cases h₁ : ∃ n, n ∈ A
      · have h₂ : Nat.find h₁ ∈ B := hA _ (dite_eq_left h₁)
        have h₃ : Nat.find ⟨_, h₂⟩ ∈ A := hB _ (dite_eq_left ⟨_, h₂⟩)
        rw [dite_eq_left h₁, dite_eq_left ⟨_, h₂⟩]
        exact congrArg some (le_antisymm (Nat.find_min' _ h₃) (Nat.find_min' _ h₂))
      · by_cases h₂ : ∃ n, n ∈ B
        · exact absurd ⟨_, hB _ (dite_eq_left h₂)⟩ h₁
        · rw [dite_eq_right h₁, dite_eq_right h₂]

/-- In the frame on the natural numbers the least number with `A` is selected, if the world of
evaluation does not satisfy `A`. -/
theorem StalnakerFrame.would_nat {w n : ℕ} {A B : Set ℕ} (hw : w ∉ A) (hn : IsLeast A n) :
    StalnakerFrame.nat.would w A B ↔ n ∈ B := by
  refine would_singleSelection_iff ?_
  classical
  have hA : ∃ n, n ∈ A := ⟨n, hn.1⟩
  change (if w ∈ A then some w else if h : ∃ n, n ∈ A then some (Nat.find h) else none) = _
  rw [ite_eq_right hw, dite_eq_left hA]
  exact congrArg some (le_antisymm (Nat.find_min' hA hn.1) (hn.2 (Nat.find_spec hA)))

/-- In the frame on the natural numbers every world is possible. -/
theorem StalnakerFrame.possible_nat (w n : ℕ) : n ∈ StalnakerFrame.nat.possible w := by
  by_cases h : w = n
  · exact h ▸ StalnakerFrame.nat.mem_possible_self w
  · cases hc : StalnakerFrame.nat.choose w {n} with
    | none =>
      have hsub : singleSelection StalnakerFrame.nat.choose w {n} ⊆ ∅ :=
        (StalnakerFrame.nat.singleSelection_eq_empty hc).subset
      exact ((StalnakerFrame.would_nat h isLeast_singleton).mp hsub).elim
    | some v =>
      have hv : v = n := StalnakerFrame.nat.success hc
      exact hc.trans (congrArg some hv)

/-- The premises that say of infinitely many propositions that the first is possible and each one is
strictly less similar than the next. -/
def descending : Set (Formula ℕ) :=
  insert (∼(atom 0 ▷ falsum)) {θ | ∃ n, θ = (atom n ⋎ atom (n + 1)) ▷ ∼atom n}

/-- **Failure of strong completeness under the limit assumption.** The set `descending` is
consistent in C2, but no selection function that satisfies Lewis's conditions makes it true at a
world. In particular no Stalnaker frame does. -/
theorem exists_consistent_not_satisfiable :
    ¬ DerivesFrom (axiomsOf C2) descending falsum ∧
      ∀ (W : Type v) (s : Selector W), IsRanked s → ∀ (V : Valuation W ℕ) (w : W),
        ¬ ∀ γ ∈ descending, w ∈ truth (ofSelection s) V γ := by
  constructor
  · intro h
    obtain ⟨Δ, hΔ, hfin, hd⟩ := h.exists_finite
    -- Only finitely many of the premises are used, those for `n ≤ N`.
    obtain ⟨N, hN⟩ : ∃ N, ∀ n, (atom n ⋎ atom (n + 1)) ▷ ∼atom n ∈ Δ → n ≤ N := by
      have hinj : Function.Injective fun n : ℕ => (atom n ⋎ atom (n + 1)) ▷ ∼atom n := by
        intro m n hmn
        simp only [Formula.disj, Formula.neg, Formula.cond.injEq, Formula.imp.injEq,
          Formula.atom.injEq] at hmn
        exact hmn.2.1
      obtain ⟨N, hN⟩ := (hfin.preimage hinj.injOn).bddAbove
      exact ⟨N, fun n hn => hN hn⟩
    let V : Valuation ℕ ℕ := fun v n => v + n = N + 1
    let F := StalnakerFrame.nat
    refine DerivesFrom.sound_model hd (w := N + 2) (V := V) (isNormal_ofSelection _)
      (fun σ hσ => (F.holds_C2 σ hσ).mono (Set.subset_univ _)) fun γ hγ => ?_
    rcases hΔ hγ with rfl | ⟨n, rfl⟩
    · have h0 : IsLeast (truth F.would V (atom 0)) (N + 1) := by
        refine ⟨rfl, fun v (hv : v + 0 = N + 1) => ?_⟩
        omega
      have hw : N + 2 ∉ truth F.would V (atom 0) := fun (h : N + 2 + 0 = N + 1) => by omega
      exact fun h => (StalnakerFrame.would_nat hw h0).mp h
    · have hn := hN n hγ
      rw [mem_truth_cond, truth_disj]
      have h0 : IsLeast (truth F.would V (atom n) ∪ truth F.would V (atom (n + 1))) (N - n) := by
        constructor
        · right
          change N - n + (n + 1) = N + 1
          omega
        · rintro v ((hv : v + n = N + 1) | (hv : v + (n + 1) = N + 1)) <;> omega
      refine (StalnakerFrame.would_nat ?_ h0).mpr ?_
      · rintro ((hv : N + 2 + n = N + 1) | (hv : N + 2 + (n + 1) = N + 1)) <;> omega
      · change ¬ (N - n + n = N + 1)
        omega
  · intro W s hs V w h
    have h0 : (s w (truth (ofSelection s) V (atom 0))).Nonempty :=
      Set.ne_empty_iff_nonempty.mp fun he => h _ (.inl rfl) he.subset
    let A : Set W := ⋃ n, truth (ofSelection s) V (atom n)
    have hA (n : ℕ) : truth (ofSelection s) V (atom n) ⊆ A :=
      Set.subset_iUnion (fun n => truth (ofSelection s) V (atom n)) n
    obtain ⟨v, hv⟩ := hs.nonempty_mono w (hA 0) h0
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hs.success w A hv)
    have h₁ := h _ (.inr ⟨n, rfl⟩)
    rw [mem_truth_cond, truth_disj, ofSelection_iff,
      hs.inter w (Set.union_subset (hA n) (hA (n + 1))) ⟨v, .inl hn, hv⟩] at h₁
    exact h₁ ⟨.inl hn, hv⟩ hn

end ConditionalLogic
