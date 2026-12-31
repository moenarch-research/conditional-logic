/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import ConditionalLogic.Hilbert

/-!
# Frame correspondence

Each scheme for the conditional expresses a condition on selection functions. This file has one
theorem for all ten schemes: the scheme is valid for a selection function if and only if the
selection function satisfies the condition.

| scheme | condition on the selection function `s` |
| --- | --- |
| ID | `s w A ⊆ A` |
| MP | if `w ∈ A`, then `w ∈ s w A` |
| CS | if `w ∈ A`, then `s w A ⊆ {w}` |
| CEM | `s w A` has at most one element |
| OR | `s w (A ∪ B) ⊆ s w A ∪ s w B` |
| CM | if `s w A ⊆ B`, then `s w (A ∩ B) ⊆ s w A` |
| RM | if `s w A` meets `B`, then `s w (A ∩ B) ⊆ s w A` |
| MOD | if `s w Aᶜ ⊆ A`, then `s w B ⊆ A` for all `B` |
| CSO | if `s w A ⊆ B` and `s w B ⊆ A`, then `s w A = s w B` |
| EXP | if `s w A` meets `B`, then `s w (A ∩ B) = s w A ∩ B` |

## Main statements

* `ConditionalLogic.holds_ofSelection_iff`: the correspondence, for conditions on interpretations.
* `ConditionalLogic.valid_iff_selectionCondition`: the correspondence, for validity of the scheme.

## References

* D. Lewis, *Counterfactuals*, 1973, §2.7
* B. F. Chellas, *Basic conditional logic*, Journal of Philosophical Logic 4 (1975)
-/

@[expose] public section

namespace ConditionalLogic

universe v

open ModalLogic.Counterfactual

variable {W : Type v}

/-- The condition on selection functions that corresponds to a scheme. -/
def Scheme.SelectionCondition (s : Selector W) : Scheme → Prop
  | ID => Success s
  | OR => ∀ w A B, s w (A ∪ B) ⊆ s w A ∪ s w B
  | CM => ∀ w A B, s w A ⊆ B → s w (A ∩ B) ⊆ s w A
  | RM => ∀ w A B, (s w A ∩ B).Nonempty → s w (A ∩ B) ⊆ s w A
  | MP => Centered s
  | CS => ∀ w A, w ∈ A → s w A ⊆ {w}
  | CEM => ∀ w A, (s w A).Subsingleton
  | MOD => ∀ w A B, s w Aᶜ ⊆ A → s w B ⊆ A
  | CSO => ∀ w A B, s w A ⊆ B → s w B ⊆ A → s w A = s w B
  | EXP => ∀ w A B, (s w A ∩ B).Nonempty → s w (A ∩ B) = s w A ∩ B

private theorem not_subset_compl_iff {A B : Set W} : ¬ A ⊆ Bᶜ ↔ (A ∩ B).Nonempty := by
  rw [Set.not_subset]
  exact ⟨fun ⟨x, hx, hB⟩ => ⟨x, hx, Set.notMem_compl_iff.mp hB⟩,
    fun ⟨x, hx, hB⟩ => ⟨x, hx, fun h => h hB⟩⟩

/-- **Frame correspondence** for all schemes: a selection function gives an interpretation that
satisfies a scheme if and only if it satisfies the corresponding condition. -/
theorem holds_ofSelection_iff {s : Selector W} (σ : Scheme) :
    σ.Holds (ofSelection s) ↔ σ.SelectionCondition s := by
  have u (A : Set W) : A ∈ Set.univ := Set.mem_univ A
  cases σ with
  | ID => exact ⟨fun h w A => h w A (u A), fun h w A _ => h w A⟩
  | OR =>
    refine ⟨fun h w A B => ?_, fun h w A _ B _ D _ hA hB => ?_⟩
    · exact h w A (u _) B (u _) _ (u _) Set.subset_union_left Set.subset_union_right
    · exact (h w A B).trans (Set.union_subset hA hB)
  | CM =>
    refine ⟨fun h w A B hB => h w A (u _) B (u _) _ (u _) hB subset_rfl, ?_⟩
    exact fun h w A _ B _ D _ hB hD => (h w A B hB).trans hD
  | RM =>
    refine ⟨fun h w A B hB => ?_, fun h w A _ B _ D _ hB hD => ?_⟩
    · exact h w A (u _) _ (u _) B (u _) subset_rfl (not_subset_compl_iff.mpr hB)
    · exact (h w A D (not_subset_compl_iff.mp hD)).trans hB
  | MP =>
    refine ⟨fun h w A hw => h w A (u _) _ (u _) subset_rfl hw, ?_⟩
    exact fun h w A _ B _ hB hw => hB (h w A hw)
  | CS =>
    refine ⟨fun h w A hw => h w A (u _) {w} (u _) hw rfl, ?_⟩
    exact fun h w A _ B _ hw hB => (h w A hw).trans (Set.singleton_subset_iff.mpr hB)
  | CEM =>
    refine ⟨fun h w A x hx y hy => ?_, fun h w A _ B _ => ?_⟩
    · rcases h w A (u _) {y} (u _) with h | h
      · exact h hx
      · exact absurd rfl (h hy)
    · by_cases hB : s w A ⊆ Bᶜ
      · exact .inr hB
      · obtain ⟨x, hx, hxB⟩ := not_subset_compl_iff.mp hB
        exact .inl fun y hy => h w A hx hy ▸ hxB
  | MOD => exact ⟨fun h w A B => h w A (u _) B (u _), fun h w A _ B _ => h w A B⟩
  | CSO =>
    refine ⟨fun h w A B hA hB => Set.Subset.antisymm ?_ ?_, fun h w A _ B _ D _ hA hB => ?_⟩
    · exact (h w A (u _) B (u _) _ (u _) hA hB).mpr subset_rfl
    · exact (h w A (u _) B (u _) _ (u _) hA hB).mp subset_rfl
    · rw [ofSelection_iff, ofSelection_iff, h w A B hA hB]
  | EXP =>
    refine ⟨fun h w A B hB => Set.Subset.antisymm ?_ ?_, fun h w A _ B _ D _ => ?_⟩
    · have h' (D : Set W) :=
        (h w A (u _) B (u _) D (u _)).resolve_left (not_subset_compl_iff.mpr hB)
      exact (h' _).mpr fun x hx hxB => ⟨hx, hxB⟩
    · have h' (D : Set W) :=
        (h w A (u _) B (u _) D (u _)).resolve_left (not_subset_compl_iff.mpr hB)
      exact fun x hx => (h' _).mp subset_rfl hx.1 hx.2
    · by_cases hB : s w A ⊆ Bᶜ
      · exact .inl hB
      · rw [ofSelection_iff, ofSelection_iff, h w A B (not_subset_compl_iff.mp hB)]
        exact .inr ⟨fun h x hx hxB => h ⟨hx, hxB⟩, fun h x hx => h hx.1 hx.2⟩

/-- **Frame correspondence** in terms of formulas: all instances of a scheme are valid for a
selection function if and only if it satisfies the corresponding condition. -/
theorem valid_iff_selectionCondition {s : Selector W} (σ : Scheme) :
    (∀ θ ∈ (σ.instances : Set (Formula ℕ)), Valid (ofSelection s) θ) ↔ σ.SelectionCondition s :=
  Scheme.holds_iff_valid.symm.trans (holds_ofSelection_iff σ)

end ConditionalLogic
