/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import ConditionalLogic.Correspondence
public import ConditionalLogic.Spheres

/-!
# Selection functions of Lewis and Stalnaker

Under the limit assumption a similarity order gives a selection function: the most similar
antecedent worlds. Lewis characterised the selection functions that arise in this way. This file
proves his characterisation, with the order recovered from the selection: `u` is at least as similar
as `v` if `u` is selected from `{u, v}`.

Stalnaker's selection functions pick at most one world. His conditions are a special case. The order
is then a total order of the accessible worlds in which every nonempty set has a least element.

## Main definitions

* `ConditionalLogic.IsRanked`: Lewis's conditions on selection functions, without centering.
* `ConditionalLogic.StalnakerFrame`: Stalnaker's conditions on selection functions.

## Main statements

* `ConditionalLogic.isRanked_iff_exists_similarity`: Lewis's conditions characterise the selection
  functions of total similarity orders with the limit assumption.
* `ConditionalLogic.isRanked_iff_holds_V`: they are the conditions expressed by the logic V.
* `ConditionalLogic.StalnakerFrame.holds_C2`: Stalnaker's frames validate C2.
* `ConditionalLogic.exists_stalnakerFrame_iff`: a selection function comes from a Stalnaker frame if
  and only if it satisfies the conditions expressed by the logic C2.

## References

* R. C. Stalnaker, *A theory of conditionals*, in: Studies in Logical Theory, 1968
* D. Lewis, *Counterfactuals*, 1973, §§2.7, 3.4
-/

@[expose] public section

namespace ConditionalLogic

universe v

open ModalLogic.Counterfactual

variable {W : Type v}

/-! ### Ranked selection functions -/

/-- Lewis's conditions on set selection functions, without centering. -/
structure IsRanked (s : Selector W) : Prop where
  /-- Selected worlds satisfy the antecedent. -/
  success : Success s
  /-- If something is selected for `A`, then something is selected for every weaker antecedent. -/
  nonempty_mono (w : W) {A B : Set W} : A ⊆ B → (s w A).Nonempty → (s w B).Nonempty
  /-- If some worlds selected for `B` satisfy the stronger antecedent `A`, then these are the worlds
  selected for `A`. -/
  inter (w : W) {A B : Set W} : A ⊆ B → (A ∩ s w B).Nonempty → s w A = A ∩ s w B

/-- The similarity order revealed by a selection function: a world is accessible if it is selected
from its singleton, and `u` is at least as similar as `v` if it is selected from `{u, v}`. -/
def IsRanked.similarity {s : Selector W} (hs : IsRanked s) : Similarity W where
  access w := {v | v ∈ s w {v}}
  le w u v := v ∈ s w {v} → u ∈ s w {u, v}
  refl w u h := by rwa [Set.pair_eq_singleton]
  trans := by
    intro w u v x huv hvx hx
    have hx' := hvx hx
    -- What is selected from a larger set is accessible.
    have acc {y : W} {A : Set W} (hy : y ∈ s w A) : y ∈ s w {y} := by
      have hyA := hs.success w A hy
      rw [hs.inter w (Set.singleton_subset_iff.mpr hyA) ⟨y, rfl, hy⟩]
      exact ⟨rfl, hy⟩
    have huv' := huv (acc hx')
    let T : Set W := {u, v, x}
    have hT : (s w T).Nonempty :=
      hs.nonempty_mono w (Set.singleton_subset_iff.mpr (.inr (.inr rfl))) ⟨x, hx⟩
    have hvxT : ({v, x} : Set W) ⊆ T := Set.subset_insert _ _
    have huvT : ({u, v} : Set W) ⊆ T := Set.insert_subset_insert (by simp)
    have huxT : ({u, x} : Set W) ⊆ T := Set.insert_subset_insert (by simp)
    have hv_of (h : v ∈ s w T) : u ∈ s w T := by
      rw [hs.inter w huvT ⟨v, .inr rfl, h⟩] at huv'
      exact huv'.2
    have hu : u ∈ s w T := by
      obtain ⟨y, hy⟩ := hT
      rcases hs.success w T hy with rfl | rfl | rfl
      · exact hy
      · exact hv_of hy
      · rw [hs.inter w hvxT ⟨_, .inr rfl, hy⟩] at hx'
        exact hv_of hx'.2
    rw [hs.inter w huxT ⟨u, .inl rfl, hu⟩]
    exact ⟨.inl rfl, hu⟩

namespace IsRanked

variable {s : Selector W} (hs : IsRanked s)
include hs

/-- Selected worlds are accessible in the revealed order. -/
theorem mem_access {w v : W} {A : Set W} (hv : v ∈ s w A) : v ∈ hs.similarity.access w := by
  have hvA := hs.success w A hv
  change v ∈ s w {v}
  rw [hs.inter w (Set.singleton_subset_iff.mpr hvA) ⟨v, rfl, hv⟩]
  exact ⟨rfl, hv⟩

/-- The revealed similarity order of a ranked selection function is total. -/
theorem isTotal_similarity : hs.similarity.IsTotal := by
  intro w u hu v hv
  obtain ⟨y, hy⟩ : (s w {u, v}).Nonempty := hs.nonempty_mono w (by simp) ⟨u, hu⟩
  rcases hs.success w _ hy with rfl | rfl
  · exact .inl fun _ => hy
  · exact .inr fun _ => Set.pair_comm u _ ▸ hy

/-- The most similar worlds of the revealed order are the selected worlds. -/
theorem select_similarity : hs.similarity.select = s := by
  funext w A
  ext v
  constructor
  · rintro ⟨hv, hvA, hmin⟩
    obtain ⟨u, hu⟩ : (s w A).Nonempty :=
      hs.nonempty_mono w (Set.singleton_subset_iff.mpr hvA) ⟨v, hv⟩
    have huA := hs.success w A hu
    have := hmin u (hs.mem_access hu) huA (hs.mem_access hu)
    rw [hs.inter w (Set.insert_subset hvA (Set.singleton_subset_iff.mpr huA))
      ⟨u, .inr rfl, hu⟩] at this
    exact this.2
  · intro hv
    have hvA := hs.success w A hv
    refine ⟨hs.mem_access hv, hvA, fun u _ huA _ => ?_⟩
    rw [hs.inter w (Set.insert_subset hvA (Set.singleton_subset_iff.mpr huA)) ⟨v, .inl rfl, hv⟩]
    exact ⟨.inl rfl, hv⟩

/-- The revealed similarity order of a ranked selection function satisfies the limit assumption. -/
theorem limitAssumption_similarity : hs.similarity.LimitAssumption := by
  rintro w A ⟨v, hv, hvA⟩
  rw [hs.select_similarity]
  exact hs.nonempty_mono w (Set.singleton_subset_iff.mpr hvA) ⟨v, hv⟩

/-- A ranked selection function and its similarity order give the same conditionals. -/
theorem would_similarity : hs.similarity.would = ofSelection s := by
  rw [Similarity.would_eq_ofSelection hs.isTotal_similarity hs.limitAssumption_similarity,
    hs.select_similarity]

end IsRanked

/-- The selection function of a similarity order with the limit assumption satisfies Lewis's
conditions. The limit assumption as stated, with a most similar world and not only a minimal one,
makes the order total on the accessible worlds. -/
theorem Similarity.isRanked_select {M : Similarity W} (hL : M.LimitAssumption) :
    IsRanked M.select where
  success _ _ _ hv := hv.2.1
  nonempty_mono w _ _ hAB := fun ⟨v, hv⟩ => hL w _ ⟨v, hv.1, hAB hv.2.1⟩
  inter w A B hAB := by
    rintro ⟨x, hxA, hx, hxB, hmin⟩
    ext v
    constructor
    · rintro ⟨hv, hvA, hv'⟩
      exact ⟨hvA, hv, hAB hvA, fun u hu huB => M.trans w (hv' x hx hxA) (hmin u hu huB)⟩
    · rintro ⟨hvA, hv, -, hv'⟩
      exact ⟨hv, hvA, fun u hu huA => hv' u hu (hAB huA)⟩

/-- **Lewis's characterisation**: a selection function picks the most similar antecedent worlds of
some total similarity order with the limit assumption if and only if it satisfies his conditions. -/
theorem isRanked_iff_exists_similarity {s : Selector W} :
    IsRanked s ↔ ∃ M : Similarity W, M.IsTotal ∧ M.LimitAssumption ∧ M.select = s := by
  constructor
  · intro hs
    exact ⟨hs.similarity, hs.isTotal_similarity, hs.limitAssumption_similarity,
      hs.select_similarity⟩
  · rintro ⟨M, -, hL, rfl⟩
    exact M.isRanked_select hL

/-- Lewis's conditions on selection functions are those that the schemes of V express. -/
theorem isRanked_iff_holds_V {s : Selector W} :
    IsRanked s ↔ ∀ σ ∈ V, σ.Holds (ofSelection s) := by
  constructor
  · intro hs
    rw [← hs.would_similarity]
    exact Similarity.holds_V hs.isTotal_similarity
  · intro h
    have hID := (holds_ofSelection_iff _).mp (h .ID (by simp [V]))
    have hOR := (holds_ofSelection_iff _).mp (h .OR (by simp [V]))
    have hCM := (holds_ofSelection_iff _).mp (h .CM (by simp [V]))
    have hRM := (holds_ofSelection_iff _).mp (h .RM (by simp [V]))
    refine ⟨hID, fun w A B hAB hA => ?_, fun w A B hAB hne => ?_⟩
    · by_contra hB
      rw [Set.not_nonempty_iff_eq_empty] at hB
      have := hCM w B A (hB ▸ Set.empty_subset _)
      rw [Set.inter_eq_self_of_subset_right hAB, hB] at this
      exact hA.ne_empty (Set.subset_empty_iff.mp this)
    · refine Set.Subset.antisymm (fun v hv => ⟨hID w A hv, ?_⟩) fun v hv => ?_
      · have := hRM w B A (Set.inter_comm A _ ▸ hne)
        rw [Set.inter_eq_self_of_subset_right hAB] at this
        exact this hv
      · have := hOR w A (B \ A)
        rw [Set.union_sdiff_cancel hAB] at this
        exact (this hv.2).resolve_right fun h => (hID w _ h).2 hv.1

/-! ### Stalnaker's selection functions -/

/-- A selection function in the sense of Stalnaker, which picks at most one world. The value `none`
stands for his absurd world, at which everything is true.

Stalnaker's second condition says that the absurd world is selected only if there is no possible
antecedent world. He takes the accessibility relation as given. Here the possible worlds are
defined from the selection, and the condition becomes the theorem
`StalnakerFrame.choose_eq_none_iff`. -/
structure StalnakerFrame (W : Type v) where
  /-- The selected world, if there is one. -/
  choose : W → Set W → Option W
  /-- The selected world satisfies the antecedent. -/
  success {w v : W} {A : Set W} : choose w A = some v → v ∈ A
  /-- A world that satisfies the antecedent selects itself. -/
  centered {w : W} {A : Set W} : w ∈ A → choose w A = some w
  /-- If `B` is true at the world selected for `A` and `A` at the one selected for `B`, then the two
  are the same. Everything is true at the absurd world. -/
  reciprocity {w : W} {A B : Set W} : singleSelection choose w A ⊆ B →
    singleSelection choose w B ⊆ A → choose w A = choose w B

namespace StalnakerFrame

variable (F : StalnakerFrame W)

/-- The interpretation of the conditional in a Stalnaker frame. -/
abbrev would : Interpretation W := ofSelection (singleSelection F.choose)

/-- The possible worlds of a world: those selected for their singleton. -/
def possible (w : W) : Set W := {v | F.choose w {v} = some v}

/-- Accessibility in a Stalnaker frame is reflexive. -/
theorem mem_possible_self (w : W) : w ∈ F.possible w := F.centered rfl

/-- If Stalnaker’s function selects the absurd world, no world is selected. -/
theorem singleSelection_eq_empty {w : W} {A : Set W} (h : F.choose w A = none) :
    singleSelection F.choose w A = ∅ :=
  Set.eq_empty_of_forall_notMem fun v (hv : _ = _) => by simp [h] at hv

/-- **Stalnaker's second condition**: the absurd world is selected if and only if the antecedent is
true at no possible world. -/
theorem choose_eq_none_iff {w : W} {A : Set W} :
    F.choose w A = none ↔ ∀ v ∈ F.possible w, v ∉ A := by
  constructor
  · intro h v hv hvA
    have h₁ : singleSelection F.choose w A ⊆ {v} := by
      rw [F.singleSelection_eq_empty h]
      exact Set.empty_subset _
    have h₂ : singleSelection F.choose w {v} ⊆ A := fun u hu => by
      rw [Set.mem_singleton_iff.mp (F.success hu)]
      exact hvA
    have := F.reciprocity h₁ h₂
    rw [h, show F.choose w {v} = some v from hv] at this
    exact absurd this (by simp)
  · intro h
    cases hu : F.choose w A with
    | none => rfl
    | some u =>
      refine absurd (F.success hu) (h u ?_)
      have h₁ : singleSelection F.choose w A ⊆ {u} := fun v (hv : _ = _) =>
        (Option.some.inj (hv.symm.trans hu) : v = u)
      have h₂ : singleSelection F.choose w {u} ⊆ A := fun v hv => by
        rw [Set.mem_singleton_iff.mp (F.success hv)]
        exact F.success hu
      exact (F.reciprocity h₁ h₂).symm.trans hu

/-- Stalnaker's conditions imply Lewis's. -/
theorem isRanked : IsRanked (singleSelection F.choose) where
  success _ _ _ hv := F.success hv
  nonempty_mono w A B hAB := by
    rintro ⟨v, hv⟩
    by_contra hB
    rw [Set.not_nonempty_iff_eq_empty] at hB
    have := F.reciprocity (w := w) (A := A) (B := B) (fun _ hu => hAB (F.success hu))
      (hB ▸ Set.empty_subset _)
    have hv' : v ∈ singleSelection F.choose w B := this.symm.trans hv
    exact (hB ▸ hv' : v ∈ (∅ : Set W))
  inter w A B hAB := by
    rintro ⟨v, hvA, hv⟩
    have hsub : singleSelection F.choose w B ⊆ A := fun u (hu : _ = _) =>
      Option.some.inj (hu.symm.trans hv) ▸ hvA
    have := F.reciprocity (fun _ hu => hAB (F.success hu)) hsub
    ext u
    exact ⟨fun hu => ⟨F.success hu, this.symm.trans hu⟩, fun hu => this.trans hu.2⟩

/-- **Stalnaker's frames validate C2.** -/
theorem holds_C2 : ∀ σ ∈ C2, σ.Holds F.would := by
  rintro σ (rfl | rfl | rfl | h)
  · exact fun w A _ B _ => singleSelection_excluded_middle F.choose w A B
  · refine (holds_ofSelection_iff _).mpr fun w A hw v (hv : _ = _) => ?_
    exact Option.some.inj (hv.symm.trans (F.centered hw))
  · exact (holds_ofSelection_iff _).mpr fun w A hw => F.centered hw
  · exact isRanked_iff_holds_V.mp F.isRanked σ h

end StalnakerFrame

/-- **The selection functions of Stalnaker frames** are those that satisfy the conditions expressed
by the schemes of C2. -/
theorem exists_stalnakerFrame_iff {s : Selector W} :
    (∃ F : StalnakerFrame W, singleSelection F.choose = s) ↔
      ∀ σ ∈ C2, σ.Holds (ofSelection s) := by
  constructor
  · rintro ⟨F, rfl⟩
    exact F.holds_C2
  · intro h
    have hs : IsRanked s := isRanked_iff_holds_V.mpr fun σ hσ => h σ (.inr (.inr (.inr hσ)))
    have hMP := (holds_ofSelection_iff _).mp (h .MP (by simp [C2, VC, VW]))
    have hCEM := (holds_ofSelection_iff _).mp (h .CEM (by simp [C2]))
    classical
    let c (w : W) (A : Set W) : Option W := if h : (s w A).Nonempty then some h.some else none
    have hc : singleSelection c = s := by
      funext w A
      ext v
      by_cases hA : (s w A).Nonempty
      · have : v ∈ singleSelection c w A ↔ hA.some = v := by
          change (if h : _ then _ else _) = some v ↔ _
          rw [dite_eq_left hA, Option.some_inj]
        rw [this]
        exact ⟨fun h => h ▸ hA.some_mem, fun h => hCEM w A hA.some_mem h⟩
      · have : ¬ v ∈ singleSelection c w A := by
          change ¬ (if h : _ then _ else _) = some v
          rw [dite_eq_right hA]
          simp
        exact ⟨fun h => absurd h this, fun h => absurd ⟨v, h⟩ hA⟩
    refine ⟨⟨c, fun {w v A} hv => ?_, fun {w A} hw => ?_, fun {w A B} hA hB => ?_⟩, hc⟩
    · exact hs.success w A (hc ▸ (hv : v ∈ singleSelection c w A))
    · exact (hc.symm ▸ hMP w A hw : w ∈ singleSelection c w A)
    · rw [hc] at hA hB
      -- Both selections are the selection for the union.
      have key : s w A = s w B := by
        have hOR := (holds_ofSelection_iff _).mp (isRanked_iff_holds_V.mp hs .OR (by simp [V]))
        have side {X Y : Set W} (hX : s w X ⊆ Y) (hY : s w Y ⊆ X) : s w X ⊆ s w (X ∪ Y) := by
          intro v hv
          obtain ⟨u, hu⟩ := hs.nonempty_mono w (Set.subset_union_left (t := Y)) ⟨v, hv⟩
          have huX : u ∈ X := (hOR w X Y hu).elim (fun h => hs.success w X h) fun h => hY h
          rw [hs.inter w Set.subset_union_left ⟨u, huX, hu⟩] at hv
          exact hv.2
        have side' {X Y : Set W} (hX : s w X ⊆ Y) (hY : s w Y ⊆ X) : s w X ⊆ s w Y := by
          intro v hv
          have := side hX hY hv
          rw [hs.inter w Set.subset_union_right ⟨v, hX hv, this⟩]
          exact ⟨hX hv, this⟩
        exact Set.Subset.antisymm (side' hA hB) (side' hB hA)
      change (if h : _ then _ else _) = if h : _ then _ else _
      simp only [key]

end ConditionalLogic
