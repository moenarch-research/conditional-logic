/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import ConditionalLogic

/-! Each central definition holds in one case and fails in another, and the hypotheses of the main
theorems can be satisfied together. -/

namespace ConditionalLogicTest.Sanity

open ConditionalLogic Formula
open ModalLogic (Frame Valuation)
open ModalLogic.Counterfactual
open MeasureTheory ProbabilityTheory

/-! ### Tautologies and consistency -/

example (φ : Formula ℕ) : IsTautology (φ ⋎ ∼φ) := fun t ht => by
  rw [ht.disj, ht.neg]
  exact Classical.em _

/-- The assignment that makes all atoms and all conditionals false. -/
def allFalse : Formula ℕ → Prop
  | atom _ => False
  | falsum => False
  | φ ⇒ ψ => allFalse φ → allFalse ψ
  | _ ▷ _ => False

/-- A conditional counts as an atom for tautologies, also if it is an instance of ID. -/
example : ¬ IsTautology (atom 0 ▷ atom 0 : Formula ℕ) :=
  fun h => h allFalse ⟨id, fun _ _ => Iff.rfl⟩

/-- C2 is consistent, and so are the weaker systems. -/
theorem not_proves_falsum : ¬ Proves (axiomsOf C2 : Set (Formula ℕ)) falsum := fun h =>
  h.valid (isNormal_ofSelection _) StalnakerFrame.nat.holds_C2 (fun _ _ => True) 0

/-- There are canonical worlds of C2. -/
example : Nonempty (World (axiomsOf C2 : Set (Formula ℕ))) := by
  by_contra h
  exact not_proves_falsum (proves_iff_forall_mem.mpr fun w => (h ⟨w⟩).elim)

/-- ID is not a theorem of CK. -/
example : ¬ Proves (∅ : Set (Formula ℕ)) (atom 0 ▷ atom 0) := fun h =>
  proves_CK_iff.mp h Unit (fun _ _ => Set.univ) (fun _ _ => False) () (Set.mem_univ ())

/-- An interpretation that is not normal: no conditional is true. -/
example : ¬ IsNormal (fun _ _ _ => False : Interpretation Unit) := fun h => h.univ () ∅

/-! ### Conditions on selection functions

Each condition of the correspondence theorem holds for one selection function and fails for
another. -/

/-- The selection function of a Stalnaker frame satisfies all ten conditions. -/
theorem all_conditions {W : Type} (F : StalnakerFrame W) (σ : Scheme) :
    σ.SelectionCondition (singleSelection F.choose) := by
  have h2 := F.holds_C2
  have hmem {τ : Scheme} (hτ : τ ∈ lewisV) : τ.SelectionCondition (singleSelection F.choose) :=
    (valid_iff_selectionCondition τ).mp fun φ h =>
      (proves_lewisV_iff.mp (.ax ⟨τ, hτ, h⟩)).valid (isNormal_ofSelection _) fun σ hσ =>
        h2 σ (.inr (.inr (.inr hσ)))
  cases σ with
  | MOD | EXP => exact hmem (by simp [lewisV])
  | CSO =>
    intro w A B hA hB
    have h := F.reciprocity hA hB
    exact Set.ext fun v => iff_of_eq (congrArg (· = some v) h)
  | ID | OR | CM | RM | MP | CS | CEM =>
    exact (holds_ofSelection_iff _).mp (h2 _ (by simp [C2, VC, VW, V]))

example (σ : Scheme) : σ.SelectionCondition (singleSelection StalnakerFrame.nat.choose) :=
  all_conditions _ σ

/-- All worlds are selected for every antecedent: ID, CS and CEM fail. -/
example : ¬ Scheme.ID.SelectionCondition (fun _ _ => Set.univ : Selector Bool) :=
  fun h => h true ∅ (Set.mem_univ true)
example : ¬ Scheme.CS.SelectionCondition (fun _ _ => Set.univ : Selector Bool) :=
  fun h => absurd (h true Set.univ trivial (Set.mem_univ false)) (by simp)
example : ¬ Scheme.CEM.SelectionCondition (fun _ _ => Set.univ : Selector Bool) :=
  fun h => absurd (h true ∅ (Set.mem_univ true) (Set.mem_univ false)) (by simp)

/-- No world is selected: MP fails. -/
example : ¬ Scheme.MP.SelectionCondition (fun _ _ => ∅ : Selector Bool) :=
  fun h => h true Set.univ trivial

theorem singleton_ne : ({true} : Set Bool) ≠ Set.univ :=
  fun h => absurd (Set.ext_iff.mp h false) (by simp)

theorem compl_ne : ({true}ᶜ : Set Bool) ≠ Set.univ :=
  fun h => absurd (Set.ext_iff.mp h true) (by simp)

/-- Something is selected only for the universal set: OR and MOD fail. -/
example : ¬ Scheme.OR.SelectionCondition (fun _ A => {_v | A = Set.univ} : Selector Bool) := by
  intro h
  rcases h true {true} {true}ᶜ (a := true) (Set.union_compl_self _) with h | h
  exacts [singleton_ne h, compl_ne h]
example : ¬ Scheme.MOD.SelectionCondition (fun _ A => {_v | A = Set.univ} : Selector Bool) := by
  intro h
  have : false ∈ ({true} : Set Bool) :=
    h true {true} Set.univ (fun _ hv => absurd hv compl_ne) (a := false) rfl
  simp at this

/-- Something is selected unless the antecedent is universal: CM fails. -/
example : ¬ Scheme.CM.SelectionCondition (fun _ A => {_v | A ≠ Set.univ} : Selector Bool) := by
  intro h
  have := h true Set.univ {true} (fun _ hv => absurd rfl hv)
  rw [Set.univ_inter] at this
  exact this (a := true) singleton_ne rfl

/-- For the universal set only `true` is selected, and otherwise everything: RM and EXP fail. -/
example : ¬ Scheme.RM.SelectionCondition
    (fun _ A => {v | A = Set.univ → v = true} : Selector Bool) := by
  intro h
  have := h true Set.univ {true} ⟨true, fun _ => rfl, rfl⟩
  rw [Set.univ_inter] at this
  exact Bool.false_ne_true (this (a := false) (fun h => absurd h singleton_ne) rfl)
example : ¬ Scheme.EXP.SelectionCondition
    (fun _ A => {v | A = Set.univ → v = true} : Selector Bool) := by
  intro h
  have := h true Set.univ {true} ⟨true, fun _ => rfl, rfl⟩
  rw [Set.univ_inter] at this
  exact Bool.false_ne_true ((Set.ext_iff.mp this false).mp fun h => absurd h singleton_ne).2

/-- Something is selected for `{true}` and nothing for the universal set: CSO fails. -/
example : ¬ Scheme.CSO.SelectionCondition
    (fun _ A => {v | v = true ∧ A ≠ Set.univ} : Selector Bool) := by
  intro h
  have := h true {true} Set.univ (Set.subset_univ _) fun _ hv => absurd rfl hv.2
  exact ((Set.ext_iff.mp this true).mp ⟨rfl, singleton_ne⟩).2 rfl

/-- Lewis's conditions fail for the selection of all worlds. -/
example : ¬ IsRanked (fun _ _ => Set.univ : Selector Bool) :=
  fun h => h.success true ∅ (Set.mem_univ true)

/-- There are Lewis selections that are not of Stalnaker's kind. -/
example : IsRanked (Similarity.flat (Fin 3)).select ∧
    ¬ ∃ F : StalnakerFrame (Fin 3),
      singleSelection F.choose = (Similarity.flat (Fin 3)).select := by
  refine ⟨Similarity.isRanked_select
    (Similarity.limitAssumption_of_finite (Similarity.isTotal_flat _)), ?_⟩
  rintro ⟨F, hF⟩
  have mem (v : Fin 3) (hv : v ≠ 0) : v ∈ (Similarity.flat (Fin 3)).select 0 {0}ᶜ :=
    ⟨trivial, hv, fun u _ hu h => absurd h hu⟩
  have h₁ : F.choose 0 {0}ᶜ = some 1 := (congrFun₂ hF 0 {0}ᶜ).superset (mem 1 (by simp))
  have h₂ : F.choose 0 {0}ᶜ = some 2 := (congrFun₂ hF 0 {0}ᶜ).superset (mem 2 (by simp))
  exact absurd (h₁.symm.trans h₂) (by simp)

/-! ### Spheres and similarity -/

/-- The system in which no world is in any sphere is not weakly centered. -/
def noSpheres : SphereSystem Bool where
  spheres _ := {∅}
  nested _ _ _ hS _ := .inl (hS ▸ Set.empty_subset _)
  sUnion_mem _ _ hK := Set.sUnion_eq_empty.mpr hK
  sInter_mem _ _ hK := fun ⟨_, hS⟩ => Set.subset_empty_iff.mp fun _ hv => hK hS ▸ hv _ hS

example : ¬ noSpheres.IsWeaklyCentered := fun h =>
  let ⟨⟨_, hS, _, hv⟩, _⟩ := h true
  (hS ▸ hv : _ ∈ (∅ : Set Bool))

/-- In it all conditionals are true. -/
example (A B : Set Bool) : noSpheres.would true A B :=
  .inl fun _ hS ⟨_, hv, _⟩ => (hS ▸ hv : _ ∈ (∅ : Set Bool))

/-- A centered system. -/
example : ((Similarity.flat ℕ).toSpheres (Similarity.isTotal_flat ℕ)).IsCentered :=
  (Similarity.isCentered_flat ℕ).toSpheres _

/-- A weakly centered system that is not centered. -/
example : (Similarity.indifferent Bool).IsWeaklyCentered ∧
    ¬ (Similarity.indifferent Bool).IsCentered :=
  ⟨fun _ => ⟨trivial, fun _ _ => trivial⟩,
    fun h => absurd (h.2 true false trivial trivial) (by simp)⟩

/-- A similarity order that is not total. -/
example : ¬ (⟨fun _ => Set.univ, fun _ u v => u = v, fun _ _ => rfl, fun _ _ _ _ => Eq.trans⟩ :
    Similarity Bool).IsTotal :=
  fun h => absurd (h true true trivial false trivial) (by simp)

/-- Stalnaker's assumption fails with a tie. -/
example : ¬ ((Similarity.flat ℕ).toSpheres (Similarity.isTotal_flat ℕ)).StalnakerAssumption
    (threeSets {0, 1} ∅ ∅) := by
  intro h
  obtain ⟨S, hS, v, ⟨hvS, hv⟩, huniq⟩ := h 2 (atom 0)
    ⟨Set.univ, ⟨fun _ _ => trivial, fun _ _ _ _ _ => trivial⟩, 0, trivial, .inl rfl⟩
  have hv2 : v ≠ 2 := by
    rintro rfl
    exact absurd hv (by simp [truth, threeSets])
  have mem (u : ℕ) : u ∈ S := hS.2 v hvS u trivial fun h => absurd h hv2
  exact absurd ((huniq 0 ⟨mem 0, .inl rfl⟩).trans (huniq 1 ⟨mem 1, .inr rfl⟩).symm) (by simp)

/-- It holds in the canonical model of C2, so the class of models in the completeness theorem for C2
is not empty. -/
example : (canonicalSpheres (Ax := (axiomsOf C2 : Set (Formula ℕ)))
    fun _ ⟨σ, hσ, h⟩ => ⟨σ, .inr (.inr (.inr hσ)), h⟩).StalnakerAssumption (canonicalValuation _) :=
  stalnakerAssumption_canonicalSpheres subset_rfl _

/-! ### Gibbard's hypotheses

Each of the three hypotheses is needed: without one of them there is another conditional. -/

/-- Without "`c a b` is true if `a` entails `b`". -/
example : ∃ c : Prop → Prop → Prop, (∀ a b, c a b ≤ aᶜ ⊔ b) ∧
    (∀ a b d, c a (c b d) = c (a ⊓ b) d) ∧ ¬ c True True :=
  ⟨fun _ _ => False, fun _ _ h => h.elim, fun _ _ _ => rfl, id⟩

/-- Without modus ponens. -/
example : ∃ c : Prop → Prop → Prop, (∀ a b, a ≤ b → c a b = ⊤) ∧
    (∀ a b d, c a (c b d) = c (a ⊓ b) d) ∧ c True False :=
  ⟨fun _ _ => True, fun _ _ _ => rfl, fun _ _ _ => rfl, trivial⟩

/-- Without import and export: the strict conditional. -/
example : ∃ c : Set Bool → Set Bool → Set Bool, (∀ a b, a ≤ b → c a b = ⊤) ∧
    (∀ a b, c a b ≤ aᶜ ⊔ b) ∧ c {true} ∅ ≠ {true}ᶜ ⊔ ∅ := by
  refine ⟨fun a b => {_v | a ⊆ b}, fun a b h => Set.eq_univ_of_forall fun _ => h,
    fun a b v h => ?_, fun h => ?_⟩
  · by_cases hv : v ∈ a
    exacts [.inr (h hv), .inl hv]
  · exact (h.superset (.inl (by simp)) : false ∈ {_v : Bool | ({true} : Set Bool) ⊆ ∅}) rfl

/-! ### Triviality -/

/-- All probability measures on a space form a class that is closed under conditioning. -/
theorem isClosed_all (Ω : Type) [MeasurableSpace Ω] :
    IsClosedUnderConditioning {P : Measure Ω | IsProbabilityMeasure P} where
  isProbabilityMeasure := id
  cond_mem := fun hP _ h => by
    have : IsProbabilityMeasure _ := hP
    exact cond_isProbabilityMeasure h

open Classical in
/-- **The hypotheses of the triviality theorem can be satisfied**: on two points there is a
conditional whose probability is the conditional probability, for all probability measures. -/
example : IsProbabilityConditional {P : Measure Bool | IsProbabilityMeasure P}
    fun A C => if A = Set.univ then C else if A ⊆ C then Set.univ else ∅ where
  measurableSet _ _ := MeasurableSet.of_discrete
  prob_eq {P A C} hP _ _ hA0 := by
    have : IsProbabilityMeasure P := hP
    by_cases hA : A = Set.univ
    · rw [ite_eq_left hA, hA, cond_univ]
    · rw [ite_eq_right hA, cond_apply MeasurableSet.of_discrete]
      by_cases hAC : A ⊆ C
      · rw [ite_eq_left hAC, measure_univ, Set.inter_eq_self_of_subset_left hAC,
          ENNReal.inv_mul_cancel hA0 (measure_ne_top _ _)]
      · rw [ite_eq_right hAC]
        obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem A).mp hA
        obtain ⟨y, hy, hyC⟩ := Set.not_subset.mp hAC
        have : A ∩ C = ∅ := Set.eq_empty_of_forall_notMem fun z ⟨hz, hzC⟩ => by
          have h₁ : z ≠ x := fun h => hx (h ▸ hz)
          have h₂ : y ≠ x := fun h => hx (h ▸ hy)
          have h₃ : z ≠ y := fun h => hyC (h ▸ hzC)
          revert h₁ h₂ h₃
          cases x <;> cases y <;> cases z <;> simp
        simp [this]

/-- On three points there is none. -/
example : ¬ ∃ arrow, IsProbabilityConditional
    {P : Measure (Fin 3) | IsProbabilityMeasure P} arrow := by
  rintro ⟨arrow, h⟩
  let P : Measure (Fin 3) := Measure.count[|Set.univ]
  have hP (i : Fin 3) : P {i} ≠ 0 := by
    simp [P, cond_apply]
  have := triviality (isClosed_all (Fin 3)) h (P := P) (cond_isProbabilityMeasure (by simp))
    (C := {0}) (D := {1}) (E := {2}) MeasurableSet.of_discrete MeasurableSet.of_discrete
    MeasurableSet.of_discrete (by simp) (by simp) (by simp)
  exact this.elim (hP 0) (Or.rec (hP 1) (hP 2))

end ConditionalLogicTest.Sanity
