/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import ConditionalLogic.Possibility
public import ConditionalLogic.Spheres

/-!
# Completeness for spheres

Strong soundness and completeness of Lewis's logics V, VW and VC for systems of spheres, and of C2
for the systems of spheres that satisfy Stalnaker's assumption.

The canonical similarity order at a world `w` is defined from comparative possibility. For a
formula `φ` that is possible at `w`, the *neighbourhood* of `φ` contains the worlds in which every
formula is at least as possible as `φ`. The neighbourhoods are nested, and `u` is at least as
similar to `w` as `v` if it belongs to all neighbourhoods to which `v` belongs.

## Main definitions

* `ConditionalLogic.canonicalSimilarity`: the canonical similarity order.
* `ConditionalLogic.SphereSystem.StalnakerAssumption`: Lewis's form of Stalnaker's assumption for
  the propositions that the formulas express in a model.

## Main statements

* `ConditionalLogic.derivesFrom_V_iff`, `ConditionalLogic.derivesFrom_VW_iff`,
  `ConditionalLogic.derivesFrom_VC_iff`, `ConditionalLogic.derivesFrom_C2_iff`.

## References

* D. Lewis, *Counterfactuals*, 1973, §§3.4, 6.1
* D. Lewis, *Counterfactuals and comparative possibility*, Journal of Philosophical Logic 2 (1973)
-/

@[expose] public section

namespace ConditionalLogic

universe u

open ModalLogic (Calculus Valuation)
open Formula

variable {Atom : Type u} {Ax : Set (Formula Atom)}

/-- The canonical worlds in which every formula is at least as possible as `φ`, from the point of
view of `w`. -/
def neighbourhood (w : World Ax) (φ : Formula Atom) : Set (World Ax) :=
  {v | ∀ ψ ∈ v.1, ¬ MorePossible w φ ψ}

/-- **The canonical similarity order.** A world is accessible if it belongs to some neighbourhood,
and `u` is at least as similar as `v` if it belongs to all neighbourhoods to which `v` belongs. -/
def canonicalSimilarity (Ax : Set (Formula Atom)) : Similarity (World Ax) where
  access w := {v | ∃ φ, Possible w φ ∧ v ∈ neighbourhood w φ}
  le w u v := ∀ φ, Possible w φ → v ∈ neighbourhood w φ → u ∈ neighbourhood w φ
  refl _ _ _ _ := id
  trans _ _ _ _ h₁ h₂ φ hφ := h₁ φ hφ ∘ h₂ φ hφ

section

variable (hV : Contains Ax V)
include hV

/-- The canonical similarity order is total, if the axioms contain those of V. -/
theorem isTotal_canonicalSimilarity : (canonicalSimilarity Ax).IsTotal := by
  intro w u _ v _
  by_contra! h
  simp only [canonicalSimilarity, neighbourhood, Set.mem_ofPred_eq, not_forall, not_not] at h
  obtain ⟨⟨φ, -, hv, ψ, hψ, hφψ⟩, φ', -, hu, ψ', hψ', hφψ'⟩ := h
  have h₁ := (hφψ.or_morePossible hV φ').resolve_right (hu ψ hψ)
  have h₂ := (hφψ'.or_morePossible hV φ).resolve_right (hv ψ' hψ')
  exact h₁.asymm hV h₂

/-- **Existence lemma.** A possible formula belongs to a world in its own neighbourhood. -/
theorem exists_mem_neighbourhood {w : World Ax} {φ : Formula Atom} (hφ : Possible w φ) :
    ∃ v ∈ neighbourhood w φ, φ ∈ v.1 := by
  let Γ : Set (Formula Atom) := insert φ {θ | ∃ ψ, θ = ∼ψ ∧ MorePossible w φ ψ}
  -- Whatever follows from `Γ` follows from `φ` and the negation of one formula less possible.
  have key : ∀ θ, (calculus Ax).Derives Γ θ →
      ∃ ψ, MorePossible w φ ψ ∧ ∀ v : World Ax, φ ∈ v.1 → ψ ∉ v.1 → θ ∈ v.1 := by
    intro θ hθ
    induction hθ with
    | hyp h =>
      rcases h with rfl | ⟨ψ, rfl, hψ⟩
      · exact ⟨falsum, hφ.morePossible_falsum hV, fun _ h _ => h⟩
      · exact ⟨ψ, hψ, fun v _ h => (v.neg_mem ψ).mpr h⟩
    | thm h => exact ⟨falsum, hφ.morePossible_falsum hV, fun v _ _ => v.mem_of_proves h⟩
    | mp _ _ ih₁ ih₂ =>
      obtain ⟨ψ₁, h₁, h₁'⟩ := ih₁
      obtain ⟨ψ₂, h₂, h₂'⟩ := ih₂
      refine ⟨ψ₁ ⋎ ψ₂, h₁.disj hV h₂, fun v hv hn => ?_⟩
      rw [v.disj_mem, not_or] at hn
      exact (v.imp_mem _ _).mp (h₁' v hv hn.1) (h₂' v hv hn.2)
  have hcons : ¬ (calculus Ax).Derives Γ falsum := by
    intro h
    obtain ⟨ψ, hψ, h'⟩ := key _ h
    refine (hψ.mono_right hV fun v hv => ?_ : MorePossible w φ φ).irrefl hV
    by_contra hn
    exact v.falsum_notMem (h' v hv hn)
  obtain ⟨T, hT, hΓ, -⟩ := Calculus.exists_isMaximal hcons
  refine ⟨⟨T, hT⟩, fun ψ hψ h => ?_, hΓ (.inl rfl)⟩
  exact (World.neg_mem ⟨T, hT⟩ ψ).mp (hΓ (.inr ⟨ψ, rfl, h⟩)) hψ

/-- A world in the neighbourhood of a possible formula contains only possible formulas. -/
theorem possible_of_mem_neighbourhood {w v : World Ax} {φ ψ : Formula Atom} (hφ : Possible w φ)
    (hv : v ∈ neighbourhood w φ) (hψ : ψ ∈ v.1) : Possible w ψ := by
  by_contra h
  exact hv ψ hψ (hφ.morePossible hV h)

/-- **Truth lemma** for the canonical similarity order. -/
theorem would_canonicalSimilarity (w : World Ax) (φ ψ : Formula Atom) :
    (canonicalSimilarity Ax).would w (worldsOf Ax φ) (worldsOf Ax ψ) ↔ φ ▷ ψ ∈ w.1 := by
  have split (v : World Ax) : φ ⋏ ψ ∈ v.1 ∨ φ ⋏ ∼ψ ∈ v.1 ↔ φ ∈ v.1 := by
    rw [v.conj_mem, v.conj_mem, v.neg_mem]
    tauto
  rw [Similarity.would_iff_of_isTotal (isTotal_canonicalSimilarity hV),
    cond_mem_iff_morePossible hV]
  constructor
  · rintro (h | ⟨v, ⟨χ, hχ, hv⟩, hvφ, h⟩)
    · refine .inl fun hφ => ?_
      obtain ⟨v, hv, hvφ⟩ := exists_mem_neighbourhood hV hφ
      exact h v ⟨φ, hφ, hv⟩ hvφ
    · right
      by_contra hn
      -- Otherwise a world with `φ ∧ ¬ψ` is at least as similar as `v`.
      have hχ' {χ : Formula Atom} (hv : v ∈ neighbourhood w χ) :
          ¬ MorePossible w χ (φ ⋏ ∼ψ) := by
        intro h₁
        have h₂ := (h₁.or_morePossible hV (φ ⋏ ψ)).resolve_right hn
        exact hv φ hvφ ((h₂.disj hV h₁).mono_right hV fun u hu =>
          (u.disj_mem _ _).mpr ((split u).mpr hu))
      have hpos : Possible w (φ ⋏ ∼ψ) := by
        by_contra himp
        exact hχ' hv (hχ.morePossible hV himp)
      obtain ⟨z, hz, hzφ⟩ := exists_mem_neighbourhood hV hpos
      have hz' := (z.conj_mem _ _).mp hzφ
      refine (z.neg_mem ψ).mp hz'.2 (h z ⟨_, hpos, hz⟩ hz'.1 fun θ _ hθ δ hδ hmore => ?_)
      exact (hmore.or_morePossible hV (φ ⋏ ∼ψ)).elim (hχ' hθ) (hz δ hδ)
  · by_cases hφ : Possible w φ
    · intro h
      replace h := h.resolve_left (not_not_intro hφ)
      have hpos := h.possible hV
      obtain ⟨v, hv, hvφ⟩ := exists_mem_neighbourhood hV hpos
      refine .inr ⟨v, ⟨_, hpos, hv⟩, ((v.conj_mem _ _).mp hvφ).1, fun z _ hzφ hzv => ?_⟩
      by_contra hzψ
      exact hzv _ hpos hv (φ ⋏ ∼ψ) ((z.conj_mem _ _).mpr ⟨hzφ, (z.neg_mem ψ).mpr hzψ⟩) h
    · exact fun _ => .inl fun v ⟨χ, hχ, hv⟩ hvφ =>
        hφ (possible_of_mem_neighbourhood hV hχ hv hvφ)

end

/-- With the scheme MP, all formulas that are true at `w` are at least as possible as any other. -/
theorem isWeaklyCentered_canonicalSimilarity (h : Contains Ax VW) :
    (canonicalSimilarity Ax).IsWeaklyCentered := by
  have hV : Contains Ax V := h.mono (Set.subset_insert _ _)
  have mp {w : World Ax} {φ ψ : Formula Atom} (h' : φ ▷ ψ ∈ w.1) (hφ : φ ∈ w.1) : ψ ∈ w.1 :=
    (w.imp_mem _ _).mp ((w.imp_mem _ _).mp (h.mem (.inl rfl) ⟨φ, ψ, rfl⟩ w) h') hφ
  have hmem (w : World Ax) (φ : Formula Atom) : w ∈ neighbourhood w φ := fun ψ hψ hmore =>
    (w.neg_mem ψ).mp (mp hmore.1 ((w.disj_mem _ _).mpr (.inr hψ))) hψ
  refine fun w => ⟨⟨verum, fun hn => w.falsum_notMem (mp hn w.verum_mem), hmem w _⟩, ?_⟩
  exact fun v _ φ _ _ => hmem w φ

/-- With the scheme CS, no other world is as similar to `w` as `w`. -/
theorem isCentered_canonicalSimilarity (h : Contains Ax VC) :
    (canonicalSimilarity Ax).IsCentered := by
  have hW := isWeaklyCentered_canonicalSimilarity (h.mono (Set.subset_insert _ _))
  refine ⟨hW, fun w v _ hvw => ?_⟩
  have hV : Contains Ax V := h.mono fun _ hσ => .inr (.inr hσ)
  have hpos : Possible w verum := by
    obtain ⟨φ, hφ, -⟩ := (hW w).1
    exact hφ.mono hV fun v _ => v.verum_mem
  have hv : v ∈ neighbourhood w verum :=
    hvw _ hpos fun ψ hψ hmore => by
      refine (w.neg_mem ψ).mp ?_ hψ
      have := h.mem (σ := .MP) (by simp [VC, VW]) ⟨verum ⋎ ψ, ∼ψ, rfl⟩ w
      exact (w.imp_mem _ _).mp ((w.imp_mem _ _).mp this hmore.1) ((w.disj_mem _ _).mpr (.inr hψ))
  refine (World.eq_of_subset fun ψ hψ => ?_).symm
  by_contra hψv
  refine hv (∼ψ) ((v.neg_mem ψ).mpr hψv) ⟨?_, hpos.mono hV fun u h => (u.disj_mem _ _).mpr (.inl h)⟩
  refine (w.imp_mem _ _).mp (h.mem (.inl rfl) ⟨verum ⋎ ∼ψ, ∼∼ψ, rfl⟩ w) ?_
  rw [w.conj_mem, w.disj_mem, w.neg_mem, w.neg_mem]
  exact ⟨.inl w.verum_mem, (w.neg_mem ψ).not.mpr (not_not_intro hψ)⟩

/-- The canonical similarity order makes a formula true exactly at the worlds that contain it. -/
theorem truth_canonicalSimilarity (hV : Contains Ax V) (φ : Formula Atom) :
    truth (canonicalSimilarity Ax).would (canonicalValuation Ax) φ = worldsOf Ax φ :=
  truth_canonicalValuation (would_canonicalSimilarity hV) φ

/-! ### Strong completeness for spheres -/

/-- The canonical system of spheres. -/
def canonicalSpheres (hV : Contains Ax V) : SphereSystem (World Ax) :=
  (canonicalSimilarity Ax).toSpheres (isTotal_canonicalSimilarity hV)

/-- The truth lemma for the canonical system of spheres: a formula is true at the canonical worlds
that contain it. -/
theorem truth_canonicalSpheres (hV : Contains Ax V) (φ : Formula Atom) :
    truth (canonicalSpheres hV).would (canonicalValuation Ax) φ = worldsOf Ax φ := by
  rw [canonicalSpheres, Similarity.would_toSpheres, truth_canonicalSimilarity hV]

/-- A formula that is not derivable fails at a canonical world at which the premises are true. -/
theorem exists_canonicalSpheres_countermodel (hV : Contains Ax V) {Γ : Set (Formula Atom)}
    {φ : Formula Atom} (h : ¬ DerivesFrom Ax Γ φ) :
    ∃ w, (∀ γ ∈ Γ, w ∈ truth (canonicalSpheres hV).would (canonicalValuation Ax) γ) ∧
      w ∉ truth (canonicalSpheres hV).would (canonicalValuation Ax) φ := by
  obtain ⟨T, hT, hΓ, hφ⟩ := Calculus.exists_isMaximal h
  refine ⟨⟨T, hT⟩, fun γ hγ => ?_, ?_⟩
  · rw [truth_canonicalSpheres]
    exact hΓ hγ
  · rw [truth_canonicalSpheres]
    exact hφ

namespace SphereSystem

variable {W : Type*} (𝔖 : SphereSystem W)

/-- Systems of spheres give normal interpretations. -/
theorem isNormal_would : IsNormal 𝔖.would :=
  𝔖.would_toSimilarity ▸ 𝔖.toSimilarity.isNormal_would

/-- Systems of spheres validate V. -/
theorem holds_V : ∀ σ ∈ V, σ.Holds 𝔖.would :=
  𝔖.would_toSimilarity ▸ Similarity.holds_V 𝔖.isTotal_toSimilarity

/-- Weakly centered systems of spheres validate VW. -/
theorem holds_VW (h : 𝔖.IsWeaklyCentered) : ∀ σ ∈ VW, σ.Holds 𝔖.would :=
  𝔖.would_toSimilarity ▸ Similarity.holds_VW 𝔖.isTotal_toSimilarity h.toSimilarity

/-- Centered systems of spheres validate VC. -/
theorem holds_VC (h : 𝔖.IsCentered) : ∀ σ ∈ VC, σ.Holds 𝔖.would :=
  𝔖.would_toSimilarity ▸ Similarity.holds_VC 𝔖.isTotal_toSimilarity h.toSimilarity

/-- **Stalnaker's assumption** in the form that Lewis gives it, for the propositions expressed in a
model: if a formula is true at some world in the spheres around `w`, then some sphere around `w` has
exactly one world at which it is true. This contains the limit assumption for these propositions,
and adds that the closest world is unique. Nothing is required of propositions that no formula
expresses. -/
def StalnakerAssumption (V : Valuation W Atom) : Prop :=
  ∀ (w : W) (φ : Formula Atom), (∃ S ∈ 𝔖.spheres w, (S ∩ truth 𝔖.would V φ).Nonempty) →
    ∃ S ∈ 𝔖.spheres w, ∃! v, v ∈ S ∩ truth 𝔖.would V φ

/-- Stalnaker's assumption gives conditional excluded middle for the propositions expressed in the
model. -/
theorem StalnakerAssumption.holdsOn {V : Valuation W Atom} (h : 𝔖.StalnakerAssumption V) :
    Scheme.CEM.HoldsOn (Set.range (truth 𝔖.would V)) 𝔖.would := by
  rintro w _ ⟨φ, rfl⟩ B -
  by_cases hφ : ∃ S ∈ 𝔖.spheres w, (S ∩ truth 𝔖.would V φ).Nonempty
  · obtain ⟨S, hS, v, hv, huniq⟩ := h w φ hφ
    by_cases hB : v ∈ B
    · exact .inl (.inr ⟨S, hS, ⟨v, hv⟩, fun u hu => huniq u hu ▸ hB⟩)
    · exact .inr (.inr ⟨S, hS, ⟨v, hv⟩, fun u hu => huniq u hu ▸ hB⟩)
  · exact .inl (.inl fun S hS hne => hφ ⟨S, hS, hne⟩)

end SphereSystem

variable {Γ : Set (Formula Atom)} {φ : Formula Atom}

/-- Soundness for derivations from premises, for a system given by schemes. -/
theorem DerivesFrom.sound_model {L : Set Scheme} (h : DerivesFrom (axiomsOf L) Γ φ) {W : Type*}
    {C : Interpretation W} {V : Valuation W Atom} (hC : IsNormal C)
    (hL : ∀ σ ∈ L, σ.HoldsOn (Set.range (truth C V)) C) {w : W} (hΓ : ∀ γ ∈ Γ, w ∈ truth C V γ) :
    w ∈ truth C V φ :=
  h.sound hC (fun _ ⟨σ, hσ, hθ⟩ => (hL σ hσ).mem_truth hθ) hΓ

/-- **Strong soundness and completeness of V** for systems of spheres. -/
theorem derivesFrom_V_iff :
    DerivesFrom (axiomsOf V) Γ φ ↔ ∀ (W : Type u) (𝔖 : SphereSystem W) (V : Valuation W Atom)
      (w : W), (∀ γ ∈ Γ, w ∈ truth 𝔖.would V γ) → w ∈ truth 𝔖.would V φ := by
  refine ⟨fun h W 𝔖 V w hΓ => h.sound_model 𝔖.isNormal_would
    (fun σ hσ => (𝔖.holds_V σ hσ).mono (Set.subset_univ _)) hΓ, fun h => ?_⟩
  by_contra hn
  obtain ⟨w, hΓ, hφ⟩ := exists_canonicalSpheres_countermodel subset_rfl hn
  exact hφ (h _ _ _ w hΓ)

/-- **Strong soundness and completeness of VW** for weakly centered systems of spheres. -/
theorem derivesFrom_VW_iff :
    DerivesFrom (axiomsOf VW) Γ φ ↔ ∀ (W : Type u) (𝔖 : SphereSystem W), 𝔖.IsWeaklyCentered →
      ∀ (V : Valuation W Atom) (w : W), (∀ γ ∈ Γ, w ∈ truth 𝔖.would V γ) →
        w ∈ truth 𝔖.would V φ := by
  refine ⟨fun h W 𝔖 h𝔖 V w hΓ => h.sound_model 𝔖.isNormal_would
    (fun σ hσ => (𝔖.holds_VW h𝔖 σ hσ).mono (Set.subset_univ _)) hΓ, fun h => ?_⟩
  by_contra hn
  have hW : Contains (axiomsOf VW : Set (Formula Atom)) VW := subset_rfl
  obtain ⟨w, hΓ, hφ⟩ := exists_canonicalSpheres_countermodel (hW.mono (Set.subset_insert _ _)) hn
  exact hφ (h _ _ ((isWeaklyCentered_canonicalSimilarity hW).toSpheres _) _ w hΓ)

/-- **Strong soundness and completeness of VC**, Lewis's logic of counterfactuals, for centered
systems of spheres. -/
theorem derivesFrom_VC_iff :
    DerivesFrom (axiomsOf VC) Γ φ ↔ ∀ (W : Type u) (𝔖 : SphereSystem W), 𝔖.IsCentered →
      ∀ (V : Valuation W Atom) (w : W), (∀ γ ∈ Γ, w ∈ truth 𝔖.would V γ) →
        w ∈ truth 𝔖.would V φ := by
  refine ⟨fun h W 𝔖 h𝔖 V w hΓ => h.sound_model 𝔖.isNormal_would
    (fun σ hσ => (𝔖.holds_VC h𝔖 σ hσ).mono (Set.subset_univ _)) hΓ, fun h => ?_⟩
  by_contra hn
  have hC : Contains (axiomsOf VC : Set (Formula Atom)) VC := subset_rfl
  have hV := hC.mono (L' := V) fun _ hσ => .inr (.inr hσ)
  obtain ⟨w, hΓ, hφ⟩ := exists_canonicalSpheres_countermodel hV hn
  exact hφ (h _ _ ((isCentered_canonicalSimilarity hC).toSpheres _) _ w hΓ)

/-- With the scheme CEM the canonical system of spheres satisfies Stalnaker's assumption. -/
theorem stalnakerAssumption_canonicalSpheres (h : Contains Ax C2) (hV : Contains Ax V) :
    (canonicalSpheres hV).StalnakerAssumption (canonicalValuation Ax) := by
  rintro w φ ⟨S, hS, v, hvS, hv⟩
  rw [truth_canonicalSpheres] at hv ⊢
  obtain ⟨χ, hχ, hvχ⟩ := hS.1 hvS
  have hφ : Possible w φ := possible_of_mem_neighbourhood hV hχ hvχ hv
  obtain ⟨z, hz, hzφ⟩ := exists_mem_neighbourhood hV hφ
  refine ⟨neighbourhood w φ, ⟨fun u hu => ⟨φ, hφ, hu⟩, fun u hu x _ hxu => hxu φ hφ hu⟩, z,
    ⟨hz, hzφ⟩, ?_⟩
  -- If the consequent `ψ` would hold, then every world of the neighbourhood with `φ` has `ψ`.
  have key {ψ : Formula Atom} (hψ : φ ▷ ψ ∈ w.1) {x : World Ax} (hx : x ∈ neighbourhood w φ)
      (hxφ : φ ∈ x.1) : ψ ∈ x.1 := by
    by_contra hn
    have h₁ := ((cond_mem_iff_morePossible hV).mp hψ).resolve_left (not_not_intro hφ)
    have h₂ := (h₁.or_morePossible hV φ).resolve_right
      (hx _ ((x.conj_mem _ _).mpr ⟨hxφ, (x.neg_mem ψ).mpr hn⟩))
    exact (h₂.mono_right hV fun u hu => ((u.conj_mem _ _).mp hu).1).irrefl hV
  rintro u ⟨hu, huφ⟩
  refine World.eq_of_subset fun ψ hψ => ?_
  rcases (w.disj_mem _ _).mp (h.mem (.inl rfl) ⟨φ, ψ, rfl⟩ w) with h' | h'
  · exact key h' hz hzφ
  · exact absurd hψ ((u.neg_mem ψ).mp (key h' hu huφ))

/-- **Strong soundness and completeness of C2**, Stalnaker's logic, for centered systems of spheres
that satisfy Stalnaker's assumption for the propositions expressed in the model. -/
theorem derivesFrom_C2_iff :
    DerivesFrom (axiomsOf C2) Γ φ ↔ ∀ (W : Type u) (𝔖 : SphereSystem W) (V : Valuation W Atom),
      𝔖.IsCentered → 𝔖.StalnakerAssumption V →
        ∀ w : W, (∀ γ ∈ Γ, w ∈ truth 𝔖.would V γ) → w ∈ truth 𝔖.would V φ := by
  constructor
  · intro h W 𝔖 V h𝔖 hS w hΓ
    refine h.sound_model 𝔖.isNormal_would ?_ hΓ
    rintro σ (rfl | hσ)
    exacts [hS.holdsOn, (𝔖.holds_VC h𝔖 σ hσ).mono (Set.subset_univ _)]
  · intro h
    by_contra hn
    have h2 : Contains (axiomsOf C2 : Set (Formula Atom)) C2 := subset_rfl
    have hC := h2.mono (L' := VC) (Set.subset_insert _ _)
    have hV := h2.mono (L' := V) fun _ hσ => .inr (.inr (.inr hσ))
    obtain ⟨w, hΓ, hφ⟩ := exists_canonicalSpheres_countermodel hV hn
    exact hφ (h _ _ _ ((isCentered_canonicalSimilarity hC).toSpheres _)
      (stalnakerAssumption_canonicalSpheres h2 hV) w hΓ)

end ConditionalLogic
