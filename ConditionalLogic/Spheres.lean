/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import ConditionalLogic.Hilbert
public import Mathlib.Order.Preorder.Finite

/-!
# Spheres and similarity

Lewis gives two equivalent forms of his semantics. In the first, every world has a nested system of
spheres around it, and a conditional is true if there is no antecedent world in any sphere, or if
some sphere that contains an antecedent world has the consequent true at all antecedent worlds in
it. In the second, every world has a set of accessible worlds and an order of comparative similarity
on them.

This file defines both and gives the translations. The order is a preorder here, not always total,
and the truth condition is Burgess's, which agrees with Lewis's for total orders
(`Similarity.would_iff_of_isTotal`). The preorders that are not total are known as preference
models.

## Deviations from the sources

* Lewis (§2.3) also asks that inaccessible worlds are maximal and less similar than accessible ones.
  Here the order among inaccessible worlds is ignored by the truth condition, and no such
  normalisation is needed.
* Centering is a separate condition, because Lewis's weaker logics V and VW do without it.

## Main definitions

* `ConditionalLogic.SphereSystem`, `ConditionalLogic.SphereSystem.would`: Lewis's systems of
  spheres.
* `ConditionalLogic.Similarity`, `ConditionalLogic.Similarity.would`: accessibility with a
  similarity preorder.
* `ConditionalLogic.SphereSystem.toSimilarity`, `ConditionalLogic.Similarity.toSpheres`:
  the translations.

## Main statements

* `ConditionalLogic.SphereSystem.would_toSimilarity`,
  `ConditionalLogic.Similarity.would_toSpheres`: the translations keep the truth of conditionals.
* `ConditionalLogic.SphereSystem.toSpheres_toSimilarity`,
  `ConditionalLogic.Similarity.toSimilarity_toSpheres`: the round trips.
* `ConditionalLogic.Similarity.holds_ID`, `holds_OR`, `holds_CM`, `holds_RM`, `holds_MP`,
  `holds_CS`: which conditions validate which schemes.

## References

* D. Lewis, *Counterfactuals*, 1973, §§1.3, 2.3
* J. P. Burgess, *Quick completeness proofs for some logics of conditionals*, Notre Dame Journal of
  Formal Logic 22 (1981)
-/

@[expose] public section

namespace ConditionalLogic

universe v

variable {W : Type v}

/-! ### Systems of spheres -/

/-- A system of spheres in the sense of Lewis: around each world a nested set of sets of worlds,
closed under unions and nonempty intersections. The empty set is always a sphere, as the union of no
spheres. -/
structure SphereSystem (W : Type v) where
  /-- The spheres around a world. -/
  spheres : W → Set (Set W)
  /-- Of two spheres one contains the other. -/
  nested (w : W) {S T : Set W} : S ∈ spheres w → T ∈ spheres w → S ⊆ T ∨ T ⊆ S
  /-- A union of spheres is a sphere. -/
  sUnion_mem (w : W) {K : Set (Set W)} : K ⊆ spheres w → ⋃₀ K ∈ spheres w
  /-- An intersection of some spheres, at least one, is a sphere. -/
  sInter_mem (w : W) {K : Set (Set W)} : K ⊆ spheres w → K.Nonempty → ⋂₀ K ∈ spheres w

namespace SphereSystem

variable (𝔖 : SphereSystem W)

/-- Lewis's truth condition for `A □→ B`: no sphere contains an `A`-world, or some sphere contains
an `A`-world and all `A`-worlds in it are `B`-worlds. -/
def would : Interpretation W := fun w A B =>
  (∀ S ∈ 𝔖.spheres w, ¬ (S ∩ A).Nonempty) ∨ ∃ S ∈ 𝔖.spheres w, (S ∩ A).Nonempty ∧ S ∩ A ⊆ B

/-- Weak centering: there is a nonempty sphere around `w`, and `w` is in each of them. -/
def IsWeaklyCentered : Prop :=
  ∀ w, (∃ S ∈ 𝔖.spheres w, S.Nonempty) ∧ ∀ S ∈ 𝔖.spheres w, S.Nonempty → w ∈ S

/-- Centering: the set of `w` alone is a sphere around `w`. -/
def IsCentered : Prop := ∀ w, {w} ∈ 𝔖.spheres w

variable {𝔖}

/-- Centering implies weak centering. -/
theorem IsCentered.isWeaklyCentered (h : 𝔖.IsCentered) : 𝔖.IsWeaklyCentered := by
  refine fun w => ⟨⟨{w}, h w, w, rfl⟩, fun S hS ⟨v, hv⟩ => ?_⟩
  rcases 𝔖.nested w hS (h w) with hsub | hsub
  · exact (hsub hv : v = w) ▸ hv
  · exact hsub rfl

end SphereSystem

/-! ### Similarity preorders -/

/-- For each world a set of accessible worlds and a preorder of similarity. `M.le w u v` says that
`u` is at least as similar to `w` as `v` is. -/
structure Similarity (W : Type v) where
  /-- The accessible worlds. -/
  access : W → Set W
  /-- `le w u v`: `u` is at least as similar to `w` as `v` is. -/
  le : W → W → W → Prop
  /-- Reflexivity. -/
  refl (w u : W) : le w u u
  /-- Transitivity. -/
  trans (w : W) {u v x : W} : le w u v → le w v x → le w u x

namespace Similarity

variable (M : Similarity W)

/-- Truth of a conditional: every accessible antecedent world has an accessible antecedent world at
least as similar, from which on all antecedent worlds satisfy the consequent. -/
def would : Interpretation W := fun w A B =>
  ∀ u ∈ M.access w, u ∈ A → ∃ v ∈ M.access w, v ∈ A ∧ M.le w v u ∧
    ∀ z ∈ M.access w, z ∈ A → M.le w z v → z ∈ B

/-- Any two accessible worlds are comparable. -/
def IsTotal : Prop := ∀ w, ∀ u ∈ M.access w, ∀ v ∈ M.access w, M.le w u v ∨ M.le w v u

/-- Weak centering: every world is accessible from itself, and no accessible world is more similar
to it. -/
def IsWeaklyCentered : Prop := ∀ w, w ∈ M.access w ∧ ∀ v ∈ M.access w, M.le w w v

/-- Centering: moreover no other accessible world is equally similar. -/
def IsCentered : Prop := M.IsWeaklyCentered ∧ ∀ w, ∀ v ∈ M.access w, M.le w v w → v = w

/-- The most similar accessible antecedent worlds. -/
def select : ModalLogic.Counterfactual.Selector W := fun w A =>
  {v | v ∈ M.access w ∧ v ∈ A ∧ ∀ u ∈ M.access w, u ∈ A → M.le w v u}

/-- **The limit assumption** for the antecedent `A` at `w`: if there is an accessible `A`-world,
then there is a most similar one. -/
def LimitAt (w : W) (A : Set W) : Prop :=
  (M.access w ∩ A).Nonempty → (M.select w A).Nonempty

/-- The limit assumption for all antecedents at all worlds. -/
def LimitAssumption : Prop := ∀ w A, M.LimitAt w A

variable {M}

/-- For a total order the truth condition is Lewis's: there is no accessible antecedent world, or
there is one from which on all antecedent worlds satisfy the consequent. -/
theorem would_iff_of_isTotal (hM : M.IsTotal) {w : W} {A B : Set W} :
    M.would w A B ↔ (∀ v ∈ M.access w, v ∉ A) ∨
      ∃ v ∈ M.access w, v ∈ A ∧ ∀ z ∈ M.access w, z ∈ A → M.le w z v → z ∈ B := by
  constructor
  · intro h
    by_cases hA : ∀ v ∈ M.access w, v ∉ A
    · exact .inl hA
    · push Not at hA
      obtain ⟨u, hu, huA⟩ := hA
      obtain ⟨v, hv, hvA, -, hB⟩ := h u hu huA
      exact .inr ⟨v, hv, hvA, hB⟩
  · rintro (h | ⟨v, hv, hvA, hB⟩) u hu huA
    · exact absurd huA (h u hu)
    · rcases hM w v hv u hu with h | h
      · exact ⟨v, hv, hvA, h, hB⟩
      · exact ⟨u, hu, huA, M.refl w u, fun z hz hzA hzu => hB z hz hzA (M.trans w hzu h)⟩

/-- **Under the limit assumption** a conditional is true if and only if all the most similar
antecedent worlds satisfy the consequent. -/
theorem would_iff_select (hM : M.IsTotal) {w : W} {A B : Set W} (hA : M.LimitAt w A) :
    M.would w A B ↔ ofSelection M.select w A B := by
  rw [would_iff_of_isTotal hM]
  constructor
  · rintro (h | ⟨v, hv, hvA, hB⟩) u ⟨hu, huA, hmin⟩
    · exact absurd huA (h u hu)
    · exact hB u hu huA (hmin v hv hvA)
  · intro h
    by_cases hA' : (M.access w ∩ A).Nonempty
    · obtain ⟨v, hv, hvA, hmin⟩ := hA hA'
      exact .inr ⟨v, hv, hvA, fun z hz hzA hzv =>
        h ⟨hz, hzA, fun u hu huA => M.trans w hzv (hmin u hu huA)⟩⟩
    · exact .inl fun v hv hvA => hA' ⟨v, hv, hvA⟩

/-- Under the limit assumption the interpretation is that of the selection function. -/
theorem would_eq_ofSelection (hM : M.IsTotal) (hL : M.LimitAssumption) :
    M.would = ofSelection M.select := by
  funext w A B
  exact propext (would_iff_select hM (hL w A))

/-- On finitely many worlds the limit assumption holds. -/
theorem limitAssumption_of_finite [Finite W] (hM : M.IsTotal) : M.LimitAssumption := by
  intro w A hne
  let _ : Preorder W :=
    { le := M.le w, le_refl := M.refl w, le_trans := fun _ _ _ => M.trans w }
  obtain ⟨v, hv, hmin⟩ := (Set.toFinite (M.access w ∩ A)).exists_minimal hne
  refine ⟨v, hv.1, hv.2, fun u hu huA => ?_⟩
  rcases hM w v hv.1 u hu with h | h
  · exact h
  · exact hmin ⟨hu, huA⟩ h

/-! ### Which conditions validate which schemes -/

/-- Similarity orders give normal interpretations. -/
theorem isNormal_would (M : Similarity W) : IsNormal M.would := by
  refine ⟨fun w A u hu huA => ⟨u, hu, huA, M.refl w u, fun _ _ _ _ => trivial⟩, ?_⟩
  intro w A B D h₁ h₂ u hu huA
  obtain ⟨v, hv, hvA, hvu, hB⟩ := h₁ u hu huA
  obtain ⟨x, hx, hxA, hxv, hD⟩ := h₂ v hv hvA
  exact ⟨x, hx, hxA, M.trans w hxv hvu, fun z hz hzA hzx =>
    hB z hz hzA (M.trans w hzx hxv) (hD z hz hzA hzx)⟩

/-- The scheme ID holds in every similarity order. -/
theorem holds_ID (M : Similarity W) : Scheme.ID.Holds M.would :=
  fun w _ _ u hu huA => ⟨u, hu, huA, M.refl w u, fun _ _ hz _ => hz⟩

/-- The scheme OR holds in every similarity order. -/
theorem holds_OR (M : Similarity W) : Scheme.OR.Holds M.would := by
  intro w A _ B _ D _ hA hB
  -- Going below `u` first for the antecedent of `u` and then, if needed, for the other one.
  have key {X Y : Set W} (hX : M.would w X D) (hY : M.would w Y D) (u : W) (hu : u ∈ M.access w)
      (huX : u ∈ X) : ∃ v ∈ M.access w, (v ∈ X ∨ v ∈ Y) ∧ M.le w v u ∧
        ∀ z ∈ M.access w, z ∈ X ∨ z ∈ Y → M.le w z v → z ∈ D := by
    obtain ⟨v, hv, hvX, hvu, hD⟩ := hX u hu huX
    by_cases h : ∃ y ∈ M.access w, y ∈ Y ∧ M.le w y v
    · obtain ⟨y, hy, hyY, hyv⟩ := h
      obtain ⟨x, hx, hxY, hxy, hD'⟩ := hY y hy hyY
      have hxv := M.trans w hxy hyv
      exact ⟨x, hx, .inr hxY, M.trans w hxv hvu, fun z hz hzXY hzx =>
        hzXY.elim (fun hzX => hD z hz hzX (M.trans w hzx hxv)) fun hzY => hD' z hz hzY hzx⟩
    · exact ⟨v, hv, .inl hvX, hvu, fun z hz hzXY hzv =>
        hzXY.elim (fun hzX => hD z hz hzX hzv) fun hzY => absurd ⟨z, hz, hzY, hzv⟩ h⟩
  rintro u hu (huA | huB)
  · exact key hA hB u hu huA
  · obtain ⟨v, hv, h, hvu, hD⟩ := key hB hA u hu huB
    exact ⟨v, hv, h.symm, hvu, fun z hz h => hD z hz h.symm⟩

/-- The scheme CM holds in every similarity order. -/
theorem holds_CM (M : Similarity W) : Scheme.CM.Holds M.would := by
  rintro w A - B - D - hB hD u hu ⟨huA, -⟩
  obtain ⟨v, hv, hvA, hvu, hvB⟩ := hB u hu huA
  obtain ⟨x, hx, hxA, hxv, hxD⟩ := hD v hv hvA
  exact ⟨x, hx, ⟨hxA, hvB x hx hxA hxv⟩, M.trans w hxv hvu,
    fun z hz hzAB hzx => hxD z hz hzAB.1 hzx⟩

/-- Rational monotonicity holds for total orders. -/
theorem holds_RM (hM : M.IsTotal) : Scheme.RM.Holds M.would := by
  rintro w A - B - D - hB hD
  rw [would_iff_of_isTotal hM] at hB hD ⊢
  push Not at hD
  obtain ⟨⟨a, ha, haA⟩, hD⟩ := hD
  rcases hB with h | ⟨v, hv, hvA, hB⟩
  · exact absurd haA (h a ha)
  · obtain ⟨x, hx, hxA, hxv, hxD⟩ := hD v hv hvA
    exact .inr ⟨x, hx, ⟨hxA, Set.notMem_compl_iff.mp hxD⟩,
      fun z hz hzA hzx => hB z hz hzA.1 (M.trans w hzx hxv)⟩

/-- Weak centering gives modus ponens. -/
theorem holds_MP (hM : M.IsWeaklyCentered) : Scheme.MP.Holds M.would := by
  rintro w A - B - h hw
  obtain ⟨v, hv, -, -, hB⟩ := h w (hM w).1 hw
  exact hB w (hM w).1 hw ((hM w).2 v hv)

/-- Centering gives conjunctive sufficiency. -/
theorem holds_CS (hM : M.IsCentered) : Scheme.CS.Holds M.would := by
  rintro w A - B - hA hB u hu -
  exact ⟨w, (hM.1 w).1, hA, (hM.1 w).2 u hu, fun z hz _ hzw => hM.2 w z hz hzw ▸ hB⟩

/-- Total similarity orders validate Lewis's logic V. -/
theorem holds_V (hM : M.IsTotal) : ∀ σ ∈ V, σ.Holds M.would := by
  rintro σ (rfl | rfl | rfl | rfl)
  exacts [holds_ID M, holds_OR M, holds_CM M, holds_RM hM]

/-- Weakly centered total similarity orders validate Lewis's logic VW. -/
theorem holds_VW (hM : M.IsTotal) (hC : M.IsWeaklyCentered) : ∀ σ ∈ VW, σ.Holds M.would := by
  rintro σ (rfl | h)
  exacts [holds_MP hC, holds_V hM σ h]

/-- Centered total similarity orders validate Lewis's logic VC. -/
theorem holds_VC (hM : M.IsTotal) (hC : M.IsCentered) : ∀ σ ∈ VC, σ.Holds M.would := by
  rintro σ (rfl | h)
  exacts [holds_CS hC, holds_VW hM hC.1 σ h]

/-! ### From similarity to spheres -/

/-- The spheres of a total similarity order: the sets of accessible worlds that contain with a world
all accessible worlds at least as similar. -/
def toSpheres (M : Similarity W) (hM : M.IsTotal) : SphereSystem W where
  spheres w := {S | S ⊆ M.access w ∧ ∀ v ∈ S, ∀ u ∈ M.access w, M.le w u v → u ∈ S}
  nested := by
    intro w S T hS hT
    by_contra! h
    obtain ⟨⟨u, huS, huT⟩, v, hvT, hvS⟩ := h.imp Set.not_subset.mp Set.not_subset.mp
    rcases hM w u (hS.1 huS) v (hT.1 hvT) with h | h
    · exact huT (hT.2 v hvT u (hS.1 huS) h)
    · exact hvS (hS.2 u huS v (hT.1 hvT) h)
  sUnion_mem := fun w K hK => ⟨Set.sUnion_subset fun S hS => (hK hS).1,
    fun v ⟨S, hS, hv⟩ u hu huv => ⟨S, hS, (hK hS).2 v hv u hu huv⟩⟩
  sInter_mem := fun w K hK ⟨S, hS⟩ => ⟨(Set.sInter_subset_of_mem hS).trans (hK hS).1,
    fun v hv u hu huv T hT => (hK hT).2 v (hv T hT) u hu huv⟩

/-- **From similarity to spheres** the truth of conditionals is kept. -/
theorem would_toSpheres (hM : M.IsTotal) : (M.toSpheres hM).would = M.would := by
  funext w A B
  refine propext (Iff.trans ?_ (would_iff_of_isTotal hM).symm)
  let down (v : W) : Set W := {u | u ∈ M.access w ∧ M.le w u v}
  have hdown (v : W) : down v ∈ (M.toSpheres hM).spheres w :=
    ⟨fun _ hu => hu.1, fun u hu x hx hxu => ⟨hx, M.trans w hxu hu.2⟩⟩
  refine or_congr ⟨fun h v hv hvA => ?_, fun h S hS ⟨v, hvS, hvA⟩ => ?_⟩
    ⟨fun ⟨S, hS, ⟨v, hvS, hvA⟩, hB⟩ => ?_, fun ⟨v, hv, hvA, hB⟩ => ?_⟩
  · exact h (down v) (hdown v) ⟨v, ⟨hv, M.refl w v⟩, hvA⟩
  · exact h v (hS.1 hvS) hvA
  · exact ⟨v, hS.1 hvS, hvA, fun z hz hzA hzv => hB ⟨hS.2 v hvS z hz hzv, hzA⟩⟩
  · exact ⟨down v, hdown v, ⟨v, ⟨hv, M.refl w v⟩, hvA⟩, fun z hz => hB z hz.1.1 hz.2 hz.1.2⟩

/-- A weakly centered total order gives a weakly centered system of spheres. -/
theorem IsWeaklyCentered.toSpheres (hM : M.IsTotal) (hC : M.IsWeaklyCentered) :
    (M.toSpheres hM).IsWeaklyCentered := by
  refine fun w => ⟨⟨M.access w, ⟨subset_rfl, fun _ _ u hu _ => hu⟩, w, (hC w).1⟩, ?_⟩
  exact fun S hS ⟨v, hv⟩ => hS.2 v hv w (hC w).1 ((hC w).2 v (hS.1 hv))

/-- A centered total order gives a centered system of spheres. -/
theorem IsCentered.toSpheres (hM : M.IsTotal) (hC : M.IsCentered) :
    (M.toSpheres hM).IsCentered := by
  refine fun w => ⟨Set.singleton_subset_iff.mpr (hC.1 w).1, ?_⟩
  rintro v rfl u hu huv
  exact hC.2 v u hu huv

end Similarity

/-! ### From spheres to similarity -/

namespace SphereSystem

variable (𝔖 : SphereSystem W)

/-- The similarity order of a system of spheres: `u` is at least as similar as `v` if every sphere
that contains `v` contains `u`. The accessible worlds are those in some sphere. -/
def toSimilarity : Similarity W where
  access w := ⋃₀ 𝔖.spheres w
  le w u v := ∀ S ∈ 𝔖.spheres w, v ∈ S → u ∈ S
  refl _ _ _ _ := id
  trans _ _ _ _ h₁ h₂ S hS := h₁ S hS ∘ h₂ S hS

/-- The similarity order of a system of spheres is total. -/
theorem isTotal_toSimilarity : 𝔖.toSimilarity.IsTotal := by
  intro w u _ v _
  by_contra! h
  obtain ⟨h₁, h₂⟩ := h
  simp only [toSimilarity, not_forall] at h₁ h₂
  obtain ⟨S, hS, hvS, huS⟩ := h₁
  obtain ⟨T, hT, huT, hvT⟩ := h₂
  rcases 𝔖.nested w hS hT with h | h
  · exact hvT (h hvS)
  · exact huS (h huT)

/-- **From spheres to similarity** the truth of conditionals is kept. The proof uses that an
intersection of spheres is a sphere. -/
theorem would_toSimilarity : 𝔖.toSimilarity.would = 𝔖.would := by
  funext w A B
  refine propext ((Similarity.would_iff_of_isTotal 𝔖.isTotal_toSimilarity).trans ?_)
  refine or_congr ⟨fun h S hS ⟨v, hvS, hvA⟩ => h v ⟨S, hS, hvS⟩ hvA,
    fun h v ⟨S, hS, hvS⟩ hvA => h S hS ⟨v, hvS, hvA⟩⟩
    ⟨fun ⟨v, ⟨S, hS, hvS⟩, hvA, hB⟩ => ?_, fun ⟨S, hS, ⟨v, hvS, hvA⟩, hB⟩ => ?_⟩
  · have hK : {T | T ∈ 𝔖.spheres w ∧ v ∈ T} ⊆ 𝔖.spheres w := fun _ hT => hT.1
    refine ⟨_, 𝔖.sInter_mem w hK ⟨S, hS, hvS⟩, ⟨v, fun T hT => hT.2, hvA⟩, fun z hz => ?_⟩
    exact hB z ⟨S, hS, hz.1 S ⟨hS, hvS⟩⟩ hz.2 fun T hT hvT => hz.1 T ⟨hT, hvT⟩
  · exact ⟨v, ⟨S, hS, hvS⟩, hvA, fun z _ hzA hzv => hB ⟨hzv S hS hvS, hzA⟩⟩

/-- **The round trip** from spheres to similarity and back gives the same spheres. The proof uses
that a union of spheres is a sphere. -/
theorem toSpheres_toSimilarity (w : W) :
    (𝔖.toSimilarity.toSpheres 𝔖.isTotal_toSimilarity).spheres w = 𝔖.spheres w := by
  ext S
  constructor
  · rintro ⟨hacc, hdown⟩
    let least (v : W) : Set W := ⋂₀ {T | T ∈ 𝔖.spheres w ∧ v ∈ T}
    have hleast {v : W} (hv : v ∈ S) : least v ∈ 𝔖.spheres w :=
      let ⟨T, hT, hvT⟩ := hacc hv
      𝔖.sInter_mem w (fun _ hT => hT.1) ⟨T, hT, hvT⟩
    have : S = ⋃₀ (least '' S) := by
      refine Set.Subset.antisymm (fun v hv => ⟨least v, ⟨v, hv, rfl⟩, fun T hT => hT.2⟩) ?_
      rintro u ⟨_, ⟨v, hv, rfl⟩, hu⟩
      exact hdown v hv u ⟨_, hleast hv, hu⟩ fun T hT hvT => hu T ⟨hT, hvT⟩
    rw [this]
    refine 𝔖.sUnion_mem w ?_
    rintro _ ⟨v, hv, rfl⟩
    exact hleast hv
  · intro hS
    exact ⟨Set.subset_sUnion_of_mem hS, fun v hv u _ huv => huv S hS hv⟩

variable {𝔖}

/-- A weakly centered system of spheres gives a weakly centered order. -/
theorem IsWeaklyCentered.toSimilarity (h : 𝔖.IsWeaklyCentered) :
    𝔖.toSimilarity.IsWeaklyCentered := by
  intro w
  obtain ⟨⟨S, hS, hne⟩, hw⟩ := h w
  exact ⟨⟨S, hS, hw S hS hne⟩, fun v _ T hT hv => hw T hT ⟨v, hv⟩⟩

/-- A centered system of spheres gives a centered order. -/
theorem IsCentered.toSimilarity (h : 𝔖.IsCentered) : 𝔖.toSimilarity.IsCentered :=
  ⟨h.isWeaklyCentered.toSimilarity, fun w _ _ hv => hv {w} (h w) rfl⟩

end SphereSystem

namespace Similarity

/-- The round trip from a total similarity order to spheres and back gives the same accessible
worlds, and the same order on them. -/
theorem toSimilarity_toSpheres {M : Similarity W} (hM : M.IsTotal) (w : W) :
    (M.toSpheres hM).toSimilarity.access w = M.access w ∧
      ∀ u ∈ M.access w, ∀ v ∈ M.access w,
        ((M.toSpheres hM).toSimilarity.le w u v ↔ M.le w u v) := by
  refine ⟨Set.Subset.antisymm (Set.sUnion_subset fun S hS => hS.1) fun v hv =>
    ⟨M.access w, ⟨subset_rfl, fun _ _ u hu _ => hu⟩, hv⟩, fun u hu v hv => ⟨fun h => ?_, ?_⟩⟩
  · refine (h {x | x ∈ M.access w ∧ M.le w x v} ⟨fun _ hx => hx.1, ?_⟩ ⟨hv, M.refl w v⟩).2
    exact fun y hy x hx hxy => ⟨hx, M.trans w hxy hy.2⟩
  · exact fun huv S hS hvS => hS.2 v hvS u hu huv

end Similarity

end ConditionalLogic
