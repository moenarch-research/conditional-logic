/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import ConditionalLogic.Completeness
public import ConditionalLogic.Selection
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Finite models

A formula that fails in a model with a total similarity order fails in a finite one. The worlds of
the finite model are the sets of subformulas that are true at the worlds of the given model. A set
`p` is at least as similar as `q` if every world of type `q` has a world of type `p` that is at
least as similar.

The finite models satisfy the limit assumption, so V, VW and VC are also complete for selection
functions. For C2 the finite order is antisymmetric, and the result is completeness for the frames
of Stalnaker, with his four conditions for all sets of worlds.

## Main definitions

* `ConditionalLogic.Similarity.quotient`: the similarity order on types.
* `ConditionalLogic.Similarity.decidableTruth`: truth in a finite model is decidable.

## Main statements

* `ConditionalLogic.Similarity.exists_filtration`: the finite model, with at most `2 ^ n` worlds for
  a formula with `n` subformulas.
* `ConditionalLogic.proves_V_iff`, `ConditionalLogic.proves_VW_iff`,
  `ConditionalLogic.proves_VC_iff`: soundness and completeness for finite systems of spheres.
* `ConditionalLogic.proves_C2_iff`: soundness and completeness for finite Stalnaker frames.

## References

* D. Lewis, *Counterfactuals*, 1973
* R. C. Stalnaker and R. H. Thomason, *A semantic analysis of conditional logic*, Theoria 36 (1970)
-/

@[expose] public section

namespace ConditionalLogic

universe u v

open ModalLogic (Valuation)
open ModalLogic.Counterfactual
open Formula

/-! ### The similarity order on types -/

namespace Similarity

variable {W : Type v} {Q : Type u} (M : Similarity W) (e : W → Q) (r : Q → W)

/-- The similarity order on the values of `e : W → Q`. The world `r q` represents `q`. A value is
accessible if some accessible world has it, and `p₁` is at least as similar as `p₂` if every
accessible world with the value `p₂` has an accessible world with the value `p₁` that is at least as
similar. -/
def quotient : Similarity Q where
  access q := {p | ∃ v ∈ M.access (r q), e v = p}
  le q p₁ p₂ := ∀ v₂ ∈ M.access (r q), e v₂ = p₂ →
    ∃ v₁ ∈ M.access (r q), e v₁ = p₁ ∧ M.le (r q) v₁ v₂
  refl q _ v hv h := ⟨v, hv, h, M.refl _ v⟩
  trans q p₁ p₂ p₃ h₁ h₂ v₃ hv₃ h₃ := by
    obtain ⟨v₂, hv₂, h₂', h₂₃⟩ := h₂ v₃ hv₃ h₃
    obtain ⟨v₁, hv₁, h₁', h₁₂⟩ := h₁ v₂ hv₂ h₂'
    exact ⟨v₁, hv₁, h₁', M.trans _ h₁₂ h₂₃⟩

variable {M e r}

/-- The quotient of a total similarity order is total. -/
theorem isTotal_quotient (hM : M.IsTotal) : (M.quotient e r).IsTotal := by
  rintro q _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
  by_cases h : (M.quotient e r).le q (e u) (e v)
  · exact .inl h
  · simp only [quotient, not_forall] at h
    obtain ⟨v₂, hv₂, he, hn⟩ := h
    refine .inr fun u₂ hu₂ he' => ⟨v₂, hv₂, he, ?_⟩
    exact (hM _ v₂ hv₂ u₂ hu₂).resolve_right fun h => hn ⟨u₂, hu₂, he', h⟩

/-- The quotient of a weakly centered similarity order is weakly centered. -/
theorem IsWeaklyCentered.quotient (hM : M.IsWeaklyCentered) (hr : ∀ q, e (r q) = q) :
    (M.quotient e r).IsWeaklyCentered := by
  refine fun q => ⟨⟨r q, (hM _).1, hr q⟩, ?_⟩
  exact fun p _ v hv _ => ⟨r q, (hM _).1, hr q, (hM _).2 v hv⟩

/-- The quotient of a centered similarity order is centered. -/
theorem IsCentered.quotient (hM : M.IsCentered) (hr : ∀ q, e (r q) = q) :
    (M.quotient e r).IsCentered := by
  refine ⟨IsWeaklyCentered.quotient hM.1 hr, fun q p _ h => ?_⟩
  obtain ⟨v, hv, rfl, hle⟩ := h (r q) (hM.1 _).1 (hr q)
  rw [hM.2 _ v hv hle, hr]

/-- Conditionals with antecedents and consequents that depend only on the value of `e` are the same
in the given order and in the finite order on values. -/
theorem would_quotient [Finite Q] (hM : M.IsTotal) {q : Q} {A B : Set Q} :
    (M.quotient e r).would q A B ↔ M.would (r q) (e ⁻¹' A) (e ⁻¹' B) := by
  have hQ : (M.quotient e r).IsTotal := isTotal_quotient hM
  rw [would_iff_of_isTotal hM, would_iff_of_isTotal hQ]
  constructor
  · rintro (h | ⟨p, ⟨v₀, hv₀, he₀⟩, hpA, hp⟩)
    · exact .inl fun v hv hvA => h (e v) ⟨v, hv, rfl⟩ hvA
    · -- One world of type `p` is strictly closer than all antecedent worlds outside `B`.
      have key (T : Set Q) (hT : T.Finite) (hbad : ∀ p' ∈ T, ¬ (M.quotient e r).le q p' p) :
          ∃ v ∈ M.access (r q), e v = p ∧
            ∀ z ∈ M.access (r q), e z ∈ T → ¬ M.le (r q) z v := by
        induction T, hT using Set.Finite.induction_on with
        | empty => exact ⟨v₀, hv₀, he₀, fun _ _ h => h.elim⟩
        | @insert p' T _ _ ih =>
          obtain ⟨v, hv, he, h⟩ := ih fun p'' hp'' => hbad p'' (.inr hp'')
          have hp' := hbad p' (.inl rfl)
          simp only [Similarity.quotient, not_forall] at hp'
          obtain ⟨v₂, hv₂, he₂, hn⟩ := hp'
          rcases hM _ v hv v₂ hv₂ with hle | hle
          · refine ⟨v, hv, he, fun z hz hzT hzv => ?_⟩
            rcases hzT with hz' | hzT
            · exact hn ⟨z, hz, hz', M.trans _ hzv hle⟩
            · exact h z hz hzT hzv
          · refine ⟨v₂, hv₂, he₂, fun z hz hzT hzv => ?_⟩
            rcases hzT with hz' | hzT
            · exact hn ⟨z, hz, hz', hzv⟩
            · exact h z hz hzT (M.trans _ hzv hle)
      obtain ⟨v, hv, he, h⟩ := key {p' | p' ∈ (M.quotient e r).access q ∧ p' ∈ A ∧ p' ∉ B}
        (Set.toFinite _) fun p' hp' hle => hp'.2.2 (hp p' hp'.1 hp'.2.1 hle)
      refine .inr ⟨v, hv, (congrArg (· ∈ A) he).mpr hpA, fun z hz hzA hzv => ?_⟩
      by_contra hzB
      exact h z hz ⟨⟨z, hz, rfl⟩, hzA, hzB⟩ hzv
  · rintro (h | ⟨v, hv, hvA, hB⟩)
    · exact .inl fun p ⟨v, hv, he⟩ hpA =>
        h v hv ((congrArg (· ∈ A) he).mpr hpA)
    · obtain ⟨p, hp, hpA, hmin⟩ := limitAssumption_of_finite hQ q A ⟨e v, ⟨v, hv, rfl⟩, hvA⟩
      obtain ⟨v₁, hv₁, rfl, hle⟩ := hmin (e v) ⟨v, hv, rfl⟩ hvA v hv rfl
      refine .inr ⟨_, hp, hpA, fun p' _ hp'A hp' => ?_⟩
      obtain ⟨z, hz, rfl, hzv⟩ := hp' v₁ hv₁ rfl
      exact hB z hz hp'A (M.trans _ hzv hle)

/-- No two different accessible worlds are equally similar. -/
def IsAntisymm (M : Similarity W) : Prop :=
  ∀ w, ∀ u ∈ M.access w, ∀ v ∈ M.access w, M.le w u v → M.le w v u → u = v

/-- Conditional excluded middle for antecedents with two elements makes a total order
antisymmetric. -/
theorem isAntisymm_of_forall_pair (hM : M.IsTotal)
    (h : ∀ w u v, M.would w {u, v} {u} ∨ M.would w {u, v} {u}ᶜ) : M.IsAntisymm := by
  intro w u hu v hv huv hvu
  rcases h w u v with h | h
  · rcases (would_iff_of_isTotal hM).mp h with h | ⟨x, -, hx, h⟩
    · exact absurd (.inl rfl) (h u hu)
    · refine (h v hv (.inr rfl) ?_).symm
      rcases hx with rfl | rfl
      exacts [hvu, M.refl w _]
  · rcases (would_iff_of_isTotal hM).mp h with h | ⟨x, -, hx, h⟩
    · exact absurd (.inl rfl) (h u hu)
    · refine absurd rfl (h u hu (.inl rfl) ?_)
      rcases hx with rfl | rfl
      exacts [M.refl w _, huv]

/-- Antisymmetric similarity orders select at most one world. -/
theorem IsAntisymm.subsingleton_select (hM : M.IsAntisymm) (w : W) (A : Set W) :
    (M.select w A).Subsingleton :=
  fun _ hu _ hv => hM w _ hu.1 _ hv.1 (hu.2.2 _ hv.1 hv.2.1) (hv.2.2 _ hu.1 hu.2.1)

end Similarity

/-! ### Filtration -/

variable {Atom : Type u} {W : Type v}

/-- The subformulas of a formula, with repetitions. -/
def Formula.subformulas : Formula Atom → List (Formula Atom)
  | atom a => [atom a]
  | falsum => [falsum]
  | φ ⇒ ψ => (φ ⇒ ψ) :: (subformulas φ ++ subformulas ψ)
  | φ ▷ ψ => (φ ▷ ψ) :: (subformulas φ ++ subformulas ψ)

theorem Formula.mem_subformulas_self (φ : Formula Atom) : φ ∈ φ.subformulas := by
  cases φ <;> simp [subformulas]

theorem Formula.subformulas_subset {φ ψ : Formula Atom} (h : ψ ∈ φ.subformulas) :
    ψ.subformulas ⊆ φ.subformulas := by
  induction φ with
  | atom a => rw [List.mem_singleton.mp h]
  | falsum => rw [List.mem_singleton.mp h]
  | imp φ χ ih₁ ih₂ | cond φ χ ih₁ ih₂ =>
    rcases List.mem_cons.mp h with rfl | h
    · exact List.Subset.refl _
    · refine List.subset_cons_of_subset _ ?_
      rcases List.mem_append.mp h with h | h
      · exact (ih₁ h).trans (List.subset_append_left _ _)
      · exact (ih₂ h).trans (List.subset_append_right _ _)

namespace Similarity

variable {M : Similarity W} {V : Valuation W Atom}

/-- The set of worlds that agree with `w` on finitely many formulas is expressed by a formula. -/
private theorem agree_mem_range (C : Interpretation W) (V : Valuation W Atom) (w : W)
    (l : List (Formula Atom)) :
    {v | ∀ ψ ∈ l, v ∈ truth C V ψ ↔ w ∈ truth C V ψ} ∈ Set.range (truth C V) := by
  induction l with
  | nil => exact ⟨verum, by simp [truth_verum]⟩
  | cons ψ l ih =>
    obtain ⟨χ, hχ⟩ := ih
    by_cases hw : w ∈ truth C V ψ
    · refine ⟨ψ ⋏ χ, ?_⟩
      rw [truth_conj, hχ]
      ext v
      simp [hw]
    · refine ⟨∼ψ ⋏ χ, ?_⟩
      rw [truth_conj, truth_neg, hχ]
      ext v
      simp [hw]

/-- **Filtration.** For a model with a total similarity order and a formula `φ` there is a model on
at most `2 ^ n` worlds, where `n` is the number of subformulas of `φ`, and a map onto it that keeps
the truth of `φ`. The conditions on the order carry over, and conditional excluded middle for the
propositions expressed in the given model makes the finite order antisymmetric. -/
theorem exists_filtration (hM : M.IsTotal) (V : Valuation W Atom) (φ : Formula Atom) :
    ∃ (Q : Type u) (N : Similarity Q) (V' : Valuation Q Atom) (e : W → Q),
      Finite Q ∧ Nat.card Q ≤ 2 ^ φ.subformulas.length ∧ N.IsTotal ∧
      (M.IsWeaklyCentered → N.IsWeaklyCentered) ∧ (M.IsCentered → N.IsCentered) ∧
      (Scheme.CEM.HoldsOn (Set.range (truth M.would V)) M.would → N.IsAntisymm) ∧
      ∀ w, e w ∈ truth N.would V' φ ↔ w ∈ truth M.would V φ := by
  let I := Fin φ.subformulas.length
  let type (w : W) : Set I := {i | w ∈ truth M.would V φ.subformulas[i]}
  let Q := ULift.{u} (Set.range type)
  let e (w : W) : Q := ⟨type w, w, rfl⟩
  let r (q : Q) : W := q.down.2.choose
  have hr (q : Q) : e (r q) = q := ULift.ext (Subtype.ext q.down.2.choose_spec)
  have he {v w : W} (h : e v = e w) {ψ : Formula Atom} (hψ : ψ ∈ φ.subformulas) :
      v ∈ truth M.would V ψ ↔ w ∈ truth M.would V ψ := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hψ
    have h' : type v = type w := congrArg (fun q : Q => q.down.1) h
    exact Set.ext_iff.mp h' ⟨i, hi⟩
  have he' {v w : W} (h : ∀ ψ ∈ φ.subformulas, v ∈ truth M.would V ψ ↔ w ∈ truth M.would V ψ) :
      e v = e w :=
    ULift.ext (Subtype.ext (Set.ext fun i => h _ (List.getElem_mem i.2)))
  let N := M.quotient e r
  let V' : Valuation Q Atom := fun q a => V (r q) a
  have hN : N.IsTotal := isTotal_quotient hM
  refine ⟨Q, N, V', e, inferInstance, ?_, hN, fun h => h.quotient hr, fun h => h.quotient hr,
    fun h => ?_, fun w => ?_⟩
  · calc Nat.card Q = Nat.card (Set.range type) := Nat.card_congr Equiv.ulift
      _ ≤ Nat.card (Set I) := Nat.card_le_card_of_injective _ Subtype.val_injective
      _ = 2 ^ φ.subformulas.length := by simp [I, Nat.card_eq_fintype_card]
  · refine isAntisymm_of_forall_pair hN fun q p₁ p₂ => ?_
    have hdef (p : Q) : e ⁻¹' {p} ∈ Set.range (truth M.would V) := by
      convert agree_mem_range M.would V (r p) φ.subformulas using 1
      ext v
      refine ⟨fun hv ψ hψ => he (hv.trans (hr p).symm) hψ, fun hv => (he' hv).trans (hr p)⟩
    obtain ⟨χ₁, h₁⟩ := hdef p₁
    obtain ⟨χ₂, h₂⟩ := hdef p₂
    have h₁₂ : e ⁻¹' {p₁, p₂} = truth M.would V (χ₁ ⋎ χ₂) := by
      rw [truth_disj, h₁, h₂]
      rfl
    rw [would_quotient hM, would_quotient hM, Set.preimage_compl, h₁₂, ← h₁]
    exact h (r q) _ ⟨_, rfl⟩ _ ⟨_, rfl⟩
  · suffices H : ∀ ψ, ψ ∈ φ.subformulas →
        e ⁻¹' truth N.would V' ψ = truth M.would V ψ from
      Set.ext_iff.mp (H φ φ.mem_subformulas_self) w
    intro ψ
    induction ψ with
    | atom a => exact fun hψ => Set.ext fun v => he (hr (e v)) hψ
    | falsum => exact fun _ => rfl
    | imp ψ χ ih₁ ih₂ =>
      intro hψ
      have hsub := subformulas_subset hψ
      have h₁ := ih₁ (hsub (by simp [subformulas, mem_subformulas_self]))
      have h₂ := ih₂ (hsub (by simp [subformulas, mem_subformulas_self]))
      ext v
      exact imp_congr (Set.ext_iff.mp h₁ v) (Set.ext_iff.mp h₂ v)
    | cond ψ χ ih₁ ih₂ =>
      intro hψ
      have hsub := subformulas_subset hψ
      have h₁ := ih₁ (hsub (by simp [subformulas, mem_subformulas_self]))
      have h₂ := ih₂ (hsub (by simp [subformulas, mem_subformulas_self]))
      ext v
      refine Iff.trans ?_ (he (hr (e v)) hψ)
      rw [Set.mem_preimage, mem_truth_cond, mem_truth_cond, would_quotient hM, h₁, h₂]

end Similarity

/-! ### Completeness for finite models -/

/-- A formula that is not a theorem of a system that contains V fails in a finite similarity model
with the conditions that the system expresses. -/
theorem exists_finite_countermodel {Ax : Set (Formula Atom)} (hV : Contains Ax V)
    {φ : Formula Atom} (hφ : ¬ Proves Ax φ) :
    ∃ (Q : Type u) (N : Similarity Q) (V' : Valuation Q Atom) (q : Q),
      Finite Q ∧ Nat.card Q ≤ 2 ^ φ.subformulas.length ∧ N.IsTotal ∧
      (Contains Ax VW → N.IsWeaklyCentered) ∧ (Contains Ax VC → N.IsCentered) ∧
      (Contains Ax C2 → N.IsAntisymm) ∧ q ∉ truth N.would V' φ := by
  obtain ⟨w, hw⟩ := not_forall.mp (proves_iff_forall_mem.not.mp hφ)
  obtain ⟨Q, N, V', e, hfin, hcard, hN, hW, hC, hA, h⟩ :=
    Similarity.exists_filtration (isTotal_canonicalSimilarity hV) (canonicalValuation Ax) φ
  refine ⟨Q, N, V', e w, hfin, hcard, hN, fun h => hW (isWeaklyCentered_canonicalSimilarity h),
    fun h => hC (isCentered_canonicalSimilarity h), fun h2 => hA ?_, fun hn => hw ?_⟩
  · rintro w _ ⟨φ, rfl⟩ _ ⟨ψ, rfl⟩
    rw [← truth_neg, truth_canonicalSimilarity hV, truth_canonicalSimilarity hV,
      truth_canonicalSimilarity hV, would_canonicalSimilarity hV, would_canonicalSimilarity hV,
      ← w.disj_mem]
    exact h2.mem (.inl rfl) ⟨φ, ψ, rfl⟩ w
  · have := (h w).mp hn
    rwa [truth_canonicalSimilarity hV] at this

variable {φ : Formula Atom}

/-- **Soundness and completeness of V** for finite systems of spheres. -/
theorem proves_V_iff : Proves (axiomsOf V) φ ↔
    ∀ (W : Type u) [Finite W] (𝔖 : SphereSystem W), Valid 𝔖.would φ := by
  refine ⟨fun h W _ 𝔖 => h.valid 𝔖.isNormal_would 𝔖.holds_V, fun h => ?_⟩
  by_contra hn
  obtain ⟨Q, N, V', q, _, -, hN, -, -, -, hq⟩ := exists_finite_countermodel subset_rfl hn
  exact hq (Similarity.would_toSpheres hN ▸ h Q (N.toSpheres hN) V' q)

/-- **Soundness and completeness of VW** for finite weakly centered systems of spheres. -/
theorem proves_VW_iff : Proves (axiomsOf VW) φ ↔
    ∀ (W : Type u) [Finite W] (𝔖 : SphereSystem W), 𝔖.IsWeaklyCentered → Valid 𝔖.would φ := by
  refine ⟨fun h W _ 𝔖 h𝔖 => h.valid 𝔖.isNormal_would (𝔖.holds_VW h𝔖), fun h => ?_⟩
  by_contra hn
  have hW : Contains (axiomsOf VW : Set (Formula Atom)) VW := subset_rfl
  obtain ⟨Q, N, V', q, _, -, hN, hC, -, -, hq⟩ :=
    exists_finite_countermodel (hW.mono (Set.subset_insert _ _)) hn
  exact hq (Similarity.would_toSpheres hN ▸ h Q _ ((hC hW).toSpheres hN) V' q)

/-- **Soundness and completeness of VC** for finite centered systems of spheres. -/
theorem proves_VC_iff : Proves (axiomsOf VC) φ ↔
    ∀ (W : Type u) [Finite W] (𝔖 : SphereSystem W), 𝔖.IsCentered → Valid 𝔖.would φ := by
  refine ⟨fun h W _ 𝔖 h𝔖 => h.valid 𝔖.isNormal_would (𝔖.holds_VC h𝔖), fun h => ?_⟩
  by_contra hn
  have hC : Contains (axiomsOf VC : Set (Formula Atom)) VC := subset_rfl
  obtain ⟨Q, N, V', q, _, -, hN, -, hC', -, hq⟩ :=
    exists_finite_countermodel (hC.mono (L' := V) fun _ hσ => .inr (.inr hσ)) hn
  exact hq (Similarity.would_toSpheres hN ▸ h Q _ ((hC' hC).toSpheres hN) V' q)

/-- **VC and the limit assumption.** The theorems of VC are also the formulas that are valid for the
centered selection functions that satisfy Lewis's conditions. The limit assumption makes no
difference for theorems. It does for consequences of infinite sets of premises, see
`ConditionalLogic.exists_consistent_not_satisfiable`. -/
theorem proves_VC_iff_isRanked : Proves (axiomsOf VC) φ ↔
    ∀ (W : Type u) (s : Selector W), IsRanked s → (∀ w A, w ∈ A → s w A = {w}) →
      Valid (ofSelection s) φ := by
  constructor
  · intro h W s hs hc
    refine h.valid (isNormal_ofSelection s) ?_
    rintro σ (rfl | rfl | hσ)
    · exact (holds_ofSelection_iff _).mpr fun w A hw => (hc w A hw).subset
    · exact (holds_ofSelection_iff _).mpr fun w A hw => (hc w A hw).superset rfl
    · exact isRanked_iff_holds_V.mp hs σ hσ
  · intro h
    by_contra hn
    have hC : Contains (axiomsOf VC : Set (Formula Atom)) VC := subset_rfl
    obtain ⟨Q, N, V', q, _, -, hN, -, hC', -, hq⟩ :=
      exists_finite_countermodel (hC.mono (L' := V) fun _ hσ => .inr (.inr hσ)) hn
    have hL := Similarity.limitAssumption_of_finite hN
    rw [Similarity.would_eq_ofSelection hN hL] at hq
    refine hq (h Q _ (Similarity.isRanked_select hL) (fun w A hw => ?_) V' q)
    have hc := hC' hC
    refine Set.Subset.antisymm (fun v hv => ?_) ?_
    · exact hc.2 w v hv.1 (hv.2.2 w (hc.1 w).1 hw)
    · rintro _ rfl
      exact ⟨(hc.1 _).1, hw, fun u hu _ => (hc.1 _).2 u hu⟩

/-- **Soundness and completeness of C2** for finite Stalnaker frames. -/
theorem proves_C2_iff : Proves (axiomsOf C2) φ ↔
    ∀ (W : Type u) [Finite W] (F : StalnakerFrame W), Valid F.would φ := by
  refine ⟨fun h W _ F => h.valid (isNormal_ofSelection _) F.holds_C2, fun h => ?_⟩
  by_contra hn
  have h2 : Contains (axiomsOf C2 : Set (Formula Atom)) C2 := subset_rfl
  have hVC := h2.mono (L' := VC) (Set.subset_insert _ _)
  obtain ⟨Q, N, V', q, _, -, hN, -, hC, hA, hq⟩ :=
    exists_finite_countermodel (h2.mono (L' := V) fun _ hσ => .inr (.inr (.inr hσ))) hn
  have hL := Similarity.limitAssumption_of_finite hN
  have heq := Similarity.would_eq_ofSelection hN hL
  obtain ⟨F, hF⟩ := exists_stalnakerFrame_iff.mpr fun σ hσ => by
    rcases hσ with rfl | hσ
    · exact (holds_ofSelection_iff (s := N.select) _).mpr (hA h2).subsingleton_select
    · exact heq ▸ Similarity.holds_VC hN (hC hVC) σ hσ
  rw [heq, ← hF] at hq
  exact hq (h Q F V' q)

/-! ### Decidable truth in finite models -/

namespace Similarity

variable {W : Type v} [Fintype W] (M : Similarity W) [∀ w, DecidablePred (· ∈ M.access w)]
  [∀ w u v, Decidable (M.le w u v)]

/-- Truth of a conditional is decidable in a finite model. -/
instance decidableWould (w : W) (A B : Set W) [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] :
    Decidable (M.would w A B) :=
  inferInstanceAs (Decidable (∀ u, u ∈ M.access w → u ∈ A → ∃ v, v ∈ M.access w ∧ v ∈ A ∧
    M.le w v u ∧ ∀ z, z ∈ M.access w → z ∈ A → M.le w z v → z ∈ B))

/-- Truth of a formula is decidable in a finite model. -/
instance decidableTruth (V : Valuation W Atom) [∀ w a, Decidable (V w a)] :
    ∀ φ : Formula Atom, DecidablePred (· ∈ truth M.would V φ)
  | atom a => fun w => inferInstanceAs (Decidable (V w a))
  | falsum => fun _ => isFalse id
  | φ ⇒ ψ => fun w =>
    let _ := decidableTruth V φ w
    let _ := decidableTruth V ψ w
    inferInstanceAs (Decidable (w ∈ truth M.would V φ → w ∈ truth M.would V ψ))
  | φ ▷ ψ => fun w =>
    let _ := decidableTruth V φ
    let _ := decidableTruth V ψ
    inferInstanceAs (Decidable (M.would w (truth M.would V φ) (truth M.would V ψ)))

end Similarity

end ConditionalLogic
