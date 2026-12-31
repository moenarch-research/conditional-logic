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

/-! ### Defined connectives -/

/-- Truth is true at every world, whatever the interpretation of the conditional, and its negation
at none. -/
example (C : Interpretation Bool) (w : Bool) (V : Valuation Bool ℕ) :
    w ∈ truth C V verum ∧ w ∉ truth C V (∼verum) :=
  ⟨id, fun h => h id⟩

/-- **The outer necessity.** In every similarity model `□φ`, which is defined as `¬φ ▷ φ`, says that
`φ` is true at all accessible worlds. -/
theorem mem_truth_box_iff {W : Type} (M : Similarity W) (V : Valuation W ℕ) (φ : Formula ℕ)
    (w : W) : w ∈ truth M.would V φ.box ↔ M.access w ⊆ truth M.would V φ := by
  rw [mem_truth_box]
  constructor
  · intro h u hu
    by_contra hn
    obtain ⟨v, hv, hvn, -, hB⟩ := h u hu hn
    exact hvn (hB v hv hvn (M.refl w v))
  · exact fun h u hu hn => absurd (h hu) hn

/-- So `□` depends on what is accessible: `p` is true at `0` and `1`. It is necessary at `0` if only
these two worlds are accessible, and not if `2` is. -/
example : let V : Valuation (Fin 3) ℕ := fun w _ => w ≠ 2
    0 ∈ truth (⟨fun _ => {0, 1}, fun _ _ _ => True, fun _ _ => trivial,
      fun _ _ _ _ _ _ => trivial⟩ : Similarity (Fin 3)).would V (atom 0).box ∧
    0 ∉ truth (Similarity.indifferent (Fin 3)).would V (atom 0).box := by
  refine ⟨(mem_truth_box_iff ..).mpr ?_, fun h => ?_⟩
  on_goal 2 => exact (mem_truth_box_iff ..).mp h (trivial : (2 : Fin 3) ∈ Set.univ) rfl
  rintro _ (rfl | rfl)
  exacts [(by decide : (0 : Fin 3) ≠ 2), (by decide : (1 : Fin 3) ≠ 2)]

/-- The strict reading allows strengthening of the antecedent, on every frame, and the reading with
most similar worlds does not. Here `0` is the world, and `p` is true at `1` and `2`, but only `1`,
satisfies `r`. If `1` is more similar, `p ▷ r` is true there with most similar worlds. -/
example : (∀ (W : Type) (F : Frame W) (V : Valuation W ℕ) (w : W),
      ModalLogic.Holds F V w
        ((atom 0 ▷ atom 2) ⇒ (atom 0 ⋏ atom 1) ▷ atom 2 : Formula ℕ).toStrict) ∧
    let V : Valuation (Fin 3) ℕ := fun w a => if a = 0 then w ≠ 0 else w = 1
    ¬ ModalLogic.Holds ⟨fun _ _ => True⟩ V 0 (atom 0 ▷ atom 2 : Formula ℕ).toStrict := by
  refine ⟨fun W F V w h v hv hpq => h v hv (Classical.byContradiction fun hn => ?_), fun h => ?_⟩
  · exact hpq fun hp => (hn hp).elim
  · exact absurd (h 2 trivial (show (2 : Fin 3) ≠ 0 by decide)) (show ¬ (2 : Fin 3) = 1 by decide)

/-- The strict reading takes the defined `□` to the box of modal logic. -/
example {W : Type} (F : Frame W) (V : Valuation W ℕ) (w : W) (φ : Formula ℕ) :
    ModalLogic.Holds F V w φ.box.toStrict ↔ ModalLogic.Holds F V w (.box φ.toStrict) :=
  forall₂_congr fun _ _ => ⟨fun h => Classical.byContradiction fun hn => hn (h hn), fun h _ => h⟩

/-- Subformulas of the antecedent and of the consequent count, and a formula is one of its own. -/
example : (atom 0 ▷ (atom 1 ⇒ falsum) : Formula ℕ).subformulas =
    [atom 0 ▷ (atom 1 ⇒ falsum), atom 0, atom 1 ⇒ falsum, atom 1, falsum] := by decide

/-- The canonical worlds at which a formula is true are all worlds if the formula is a theorem, and
otherwise not. For C2 they are not all for `⊥`. -/
example (Ax : Set (Formula ℕ)) (φ : Formula ℕ) : (worldsOf Ax φ = Set.univ ↔ Proves Ax φ) ∧
    worldsOf (axiomsOf C2 : Set (Formula ℕ)) falsum ≠ Set.univ := by
  have key (Ax : Set (Formula ℕ)) (φ : Formula ℕ) : worldsOf Ax φ = Set.univ ↔ Proves Ax φ :=
    Set.eq_univ_iff_forall.trans proves_iff_forall_mem.symm
  exact ⟨key Ax φ, fun h => not_proves_falsum ((key _ _).mp h)⟩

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

/-- The spheres are the initial segments of the natural numbers, around every world. -/
def segments : SphereSystem ℕ where
  spheres _ := {S | ∀ v ∈ S, ∀ u ≤ v, u ∈ S}
  nested w S T hS hT := by
    by_contra! h
    obtain ⟨⟨u, hu, huT⟩, v, hv, hvS⟩ := And.imp Set.not_subset.mp Set.not_subset.mp h
    rcases le_total u v with h | h
    exacts [huT (hT v hv u h), hvS (hS u hu v h)]
  sUnion_mem _ _ hK := fun v ⟨S, hS, hv⟩ u hu => ⟨S, hS, hK hS v hv u hu⟩
  sInter_mem _ _ hK _ := fun v hv u hu S hS => hK hS v (hv S hS) u hu

/-- Their similarity order is the order of the numbers: what lies in more spheres is more similar.
And without spheres no world is accessible. -/
example (w u v : ℕ) : (segments.toSimilarity.le w u v ↔ u ≤ v) ∧
    segments.toSimilarity.access w = Set.univ ∧ noSpheres.toSimilarity.access true = ∅ := by
  refine ⟨⟨fun h => h {x | x ≤ v} (fun x hx y hy => hy.trans hx) (le_refl v),
    fun h S hS hv => hS v hv u h⟩, Set.eq_univ_of_forall fun x => ?_, ?_⟩
  · exact ⟨Set.univ, fun _ _ _ _ => trivial, trivial⟩
  · exact Set.sUnion_eq_empty.mpr fun _ h => h

/-- The selection of the least number of a set. -/
def least : Selector ℕ := fun _ A => {n | n ∈ A ∧ ∀ m ∈ A, n ≤ m}

theorem isRanked_least : IsRanked least where
  success _ _ _ h := h.1
  nonempty_mono w A B hAB := fun ⟨n, hn, _⟩ => by
    classical
    exact ⟨Nat.find ⟨n, hAB hn⟩, Nat.find_spec ⟨n, hAB hn⟩, fun m hm => Nat.find_min' _ hm⟩
  inter w A B hAB := fun ⟨n, hn, hnB⟩ => Set.ext fun m =>
    ⟨fun h => ⟨h.1, hAB h.1, fun k hk => (h.2 n hn).trans (hnB.2 k hk)⟩,
      fun h => ⟨h.1, fun k hk => h.2.2 k (hAB hk)⟩⟩

/-- The order that this selection reveals is the order of the numbers. -/
example (w u v : ℕ) : isRanked_least.similarity.le w u v ↔ u ≤ v := by
  refine ⟨fun h => (h ⟨rfl, fun _ hm => hm.ge⟩).2 v (.inr rfl), fun h _ => ⟨.inl rfl, ?_⟩⟩
  rintro _ (rfl | rfl)
  exacts [le_rfl, h]

/-- Numbers are never equally similar, and in the indifferent order all worlds are. -/
example : isRanked_least.similarity.IsAntisymm ∧ ¬ (Similarity.indifferent Bool).IsAntisymm := by
  refine ⟨fun w u hu v hv h h' => ?_, fun h => ?_⟩
  · exact le_antisymm ((h hv).2 v (.inr rfl)) ((h' hu).2 u (.inr rfl))
  · exact Bool.noConfusion (h true true trivial false trivial trivial trivial)

/-- The numbers below 4 by parity: some even number is below every odd one, and no odd number is
below `0`. So "even" is more similar than "odd". -/
example : let M : Similarity (Fin 4) :=
      ⟨fun _ => Set.univ, fun _ u v => u ≤ v, fun _ => le_refl, fun _ _ _ _ => le_trans⟩
    let N := M.quotient (fun n => n.val % 2 == 0) fun _ => 0
    N.access true = Set.univ ∧ N.le true true false ∧ ¬ N.le true false true := by
  refine ⟨Set.eq_univ_of_forall fun b => ?_, fun _ _ _ => ⟨0, trivial, rfl, Fin.zero_le _⟩,
    fun h => ?_⟩
  · cases b
    exacts [⟨1, trivial, rfl⟩, ⟨0, trivial, rfl⟩]
  · obtain ⟨v, -, hv, hle⟩ := h 0 trivial rfl
    revert v; decide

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
