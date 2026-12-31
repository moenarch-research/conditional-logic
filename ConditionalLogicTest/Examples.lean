/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import ConditionalLogic

/-! Textbook examples for the semantics and the proof systems. -/

namespace ConditionalLogicTest.Examples

open ConditionalLogic Formula
open ModalLogic (Frame Valuation)
open ModalLogic.Counterfactual

/-- The atom `p`. -/
abbrev p : Formula ℕ := atom 0
/-- The atom `q`. -/
abbrev q : Formula ℕ := atom 1
/-- The atom `r`. -/
abbrev r : Formula ℕ := atom 2

/-! ### Finite models by ranks

A world `w` gives each world `v` the rank `rank w v`, and `none` if `v` is not accessible. -/

/-- The similarity order given by ranks. -/
def ofRank {W : Type} (rank : W → W → Option ℕ) : Similarity W where
  access w := {v | (rank w v).isSome}
  le w u v := (rank w u).getD 0 ≤ (rank w v).getD 0
  refl _ _ := le_rfl
  trans _ _ _ _ := le_trans

instance {W : Type} (rank : W → W → Option ℕ) (w : W) :
    DecidablePred (· ∈ (ofRank rank).access w) :=
  fun v => inferInstanceAs (Decidable ((rank w v).isSome = true))

instance {W : Type} (rank : W → W → Option ℕ) (w u v : W) : Decidable ((ofRank rank).le w u v) :=
  inferInstanceAs (Decidable (_ ≤ _))

/-- A valuation of three atoms by lists of worlds. -/
def val {n : ℕ} (P Q R : List (Fin n)) : Valuation (Fin n) ℕ
  | w, 0 => w ∈ P
  | w, 1 => w ∈ Q
  | w, _ => w ∈ R

instance {n : ℕ} (P Q R : List (Fin n)) : ∀ w a, Decidable (val P Q R w a)
  | w, 0 => inferInstanceAs (Decidable (w ∈ P))
  | w, 1 => inferInstanceAs (Decidable (w ∈ Q))
  | w, _ + 2 => inferInstanceAs (Decidable (w ∈ R))

/-- Three worlds. From each of them the world itself is closest, and then smaller numbers. -/
def line : Fin 4 → Fin 4 → Option ℕ := fun w v => some (if v = w then 0 else v.val + 1)

/-! ### 1. The Sobel sequence

"If Otto had come, it would have been a lively party. But if both Otto and Anna had come, it would
have been a dreary party. But if Waldo had come as well, it would have been lively." -/

example : (3 : Fin 4) ∈ truth (ofRank line).would (val [0, 1, 2] [1, 2] [0])
    ((p ▷ r) ⋏ ((p ⋏ q) ▷ ∼r)) := by decide

/-- For the strict conditional the first two sentences exclude each other if the second antecedent
is possible. -/
example {W : Type} (F : Frame W) (V : Valuation W ℕ) (w : W)
    (h₁ : w ∈ truth (ofSelection (accessibleSelection F)) V (p ▷ r))
    (h₂ : w ∈ truth (ofSelection (accessibleSelection F)) V ((p ⋏ q) ▷ ∼r)) :
    ∀ v, F.access w v → ¬ v ∈ truth (ofSelection (accessibleSelection F)) V (p ⋏ q) := by
  intro v hv hpq
  have hp := hpq
  rw [truth_conj] at hp
  exact h₂ (⟨hv, hpq⟩ : v ∈ accessibleSelection F w _) (h₁ ⟨hv, hp.1⟩)

/-! ### 2. Bizet and Verdi

"If Bizet and Verdi were compatriots, Bizet would be Italian", and "... Verdi would be French". In
world `0` they are not compatriots. In world `1` both are Italian, and in world `2` both French. -/

/-- Worlds `1` and `2` are equally similar to world `0`. -/
def tie : Fin 3 → Fin 3 → Option ℕ := fun w v => some (if v = w then 0 else 1)

/-- Lewis: neither conditional is true, and both "might" conditionals are. -/
example : (0 : Fin 3) ∈ truth (ofRank tie).would (val [1, 2] [1] [2])
    (∼(p ▷ q) ⋏ ∼(p ▷ ∼q) ⋏ p.might q ⋏ p.might (∼q)) := by decide

/-- For Stalnaker one of them is true in every model. -/
example {W : Type} (F : StalnakerFrame W) : Valid F.would ((p ▷ q) ⋎ (p ▷ ∼q)) :=
  Proves.valid (.ax ⟨.CEM, by simp [C2], p, q, rfl⟩) (isNormal_ofSelection _) F.holds_C2

/-! ### 3. Transitivity

"If Hoover had been a communist, he would have been a traitor. If Hoover had been born in Russia, he
would have been a communist." It does not follow that if he had been born in Russia, he would have
been a traitor. World `0`: born in America, communist, traitor. World `1`: born in Russia,
communist, loyal. -/

example : (3 : Fin 4) ∈ truth (ofRank line).would (val [1] [0, 1] [0])
    ((p ▷ q) ⋏ (q ▷ r) ⋏ ∼(p ▷ r)) := by decide

/-- The restricted form, with `p ∧ q` in place of `q`, is a theorem already of V. -/
example : Proves (axiomsOf V) (((p ▷ q) ⋏ ((p ⋏ q) ▷ r)) ⇒ p ▷ r) := by
  refine proves_iff_forall_mem.mpr fun w => (w.imp_mem _ _).mpr fun h => ?_
  obtain ⟨h₁, h₂⟩ := (w.conj_mem _ _).mp h
  have h₃ := cond_mem_of_stronger (φ := p) subset_rfl h₂ fun v hv => ((v.conj_mem _ _).mp hv).1
  refine cond_mem_iff.mpr fun v hv => ?_
  have h₄ := hv _ (cond_self_mem subset_rfl w p)
  exact (v.imp_mem _ _).mp (hv _ h₃) ((v.conj_mem _ _).mpr ⟨h₄, hv _ h₁⟩)

/-! ### 4. Contraposition and simplification -/

example : (3 : Fin 4) ∈ truth (ofRank line).would (val [0, 1] [0, 2, 3] [])
    ((p ▷ q) ⋏ ∼(∼q ▷ ∼p)) := by decide

/-- "If Spain had fought for the Allies or the Axis, it would have fought for the Axis", but not:
"if Spain had fought for the Allies, it would have fought for the Axis". -/
example : (3 : Fin 4) ∈ truth (ofRank line).would (val [1] [0] [])
    (((p ⋎ q) ▷ q) ⋏ ∼(p ▷ q)) := by decide

/-! ### 5. A line longer than an inch

A printed line is just under an inch long. World `n + 1` has a line of length `1 + 1 / (n + 1)`
inches, and a shorter line is more similar to the actual world `0`. Then there is no most similar
world with a line longer than an inch. -/

/-- Larger numbers are closer to `0`, and `0` is closest. -/
def inch : Similarity ℕ where
  access _ := Set.univ
  le _ u v := u = 0 ∨ v ≠ 0 ∧ v ≤ u
  refl _ _ := by omega
  trans _ _ _ _ := by omega

theorem isTotal_inch : inch.IsTotal := by
  intro _ u _ v _
  change (u = 0 ∨ v ≠ 0 ∧ v ≤ u) ∨ (v = 0 ∨ u ≠ 0 ∧ u ≤ v)
  omega

/-- For each bound, if the line were longer than an inch, then it would be shorter than the bound.
-/
theorem would_inch (k : ℕ) : inch.would 0 {0}ᶜ {n | k < n} := by
  rw [Similarity.would_iff_of_isTotal isTotal_inch]
  refine .inr ⟨k + 1, trivial, by simp, fun z _ hz (h : z = 0 ∨ _) => ?_⟩
  have : z ≠ 0 := hz
  change k < z
  omega

/-- The limit assumption fails. -/
example : ¬ inch.LimitAssumption := by
  intro h
  obtain ⟨v, -, hv, h⟩ := h 0 {0}ᶜ ⟨1, trivial, by simp⟩
  have h' : v = 0 ∨ v + 1 ≠ 0 ∧ v + 1 ≤ v := h (v + 1) trivial (by simp)
  have : v ≠ 0 := hv
  omega

/-- All the consequents together are impossible, although the antecedent is possible. -/
example : ¬ inch.would 0 {0}ᶜ (⋂ k, {n | k < n}) := by
  intro h
  obtain ⟨v, hv, hv', -, hB⟩ := h 1 trivial (by simp)
  exact lt_irrefl v (Set.mem_iInter.mp (hB v hv hv' (inch.refl 0 v)) v)

/-! ### 6. Derivations

Chellas's derived rules and theorems of CK. -/

/-- The rule RCK for two premises. -/
example (φ ψ₁ ψ₂ χ : Formula ℕ) (h : Proves ∅ (ψ₁ ⇒ ψ₂ ⇒ χ)) :
    Proves ∅ ((φ ▷ ψ₁) ⇒ (φ ▷ ψ₂) ⇒ φ ▷ χ) :=
  (Proves.weaken_right h).of₂ (.distrib φ ψ₂ χ) fun t ht h₁ h₂ => by
    simp only [ht.imp] at h₁ h₂ ⊢
    exact fun h h' => h₂ (h₁ h) h'

/-- Consequents may be conjoined. -/
example (φ ψ χ : Formula ℕ) : Proves ∅ ((φ ▷ ψ) ⇒ (φ ▷ χ) ⇒ φ ▷ (ψ ⋏ χ)) :=
  (Proves.weaken_right (.taut fun t ht => (ht.imp _ _).mpr fun h => (ht.imp _ _).mpr fun h' =>
    (ht.conj _ _).mpr ⟨h, h'⟩)).of₂ (.distrib φ χ (ψ ⋏ χ)) fun t ht h₁ h₂ => by
    simp only [ht.imp] at h₁ h₂ ⊢
    exact fun h h' => h₂ (h₁ h) h'

/-- **Distribution over disjunction in the consequent** is Stalnaker's axiom (a6) and a theorem of
C2. -/
example (φ ψ χ : Formula ℕ) : Proves (axiomsOf C2) ((φ ▷ (ψ ⋎ χ)) ⇒ (φ ▷ ψ) ⋎ (φ ▷ χ)) := by
  refine proves_iff_forall_mem.mpr fun w => (w.imp_mem _ _).mpr fun h => (w.disj_mem _ _).mpr ?_
  have hCEM : (φ ▷ ψ) ⋎ (φ ▷ ∼ψ) ∈ w.1 := w.mem_of_proves (.ax ⟨.CEM, by simp [C2], φ, ψ, rfl⟩)
  refine ((w.disj_mem _ _).mp hCEM).imp id fun h' => cond_mem_mono₂ h h' fun v h₁ h₂ => ?_
  exact ((v.disj_mem _ _).mp h₁).resolve_left ((v.neg_mem _).mp h₂)

/-- It fails in VC. -/
example : (0 : Fin 3) ∉ truth (ofRank tie).would (val [1, 2] [1] [2])
    ((p ▷ (q ⋎ r)) ⇒ (p ▷ q) ⋎ (p ▷ r)) := by decide

/-! ### 7. Completeness gives theorems -/

/-- With a true antecedent the conditional of VC is the material one. The proof is by the semantics
and completeness. -/
example (φ ψ : Formula ℕ) : Proves (axiomsOf VC) (φ ⇒ (φ ▷ ψ).iff (φ ⇒ ψ)) := by
  refine proves_VC_iff.mpr fun W _ 𝔖 h𝔖 V w => ?_
  rw [mem_truth_imp, mem_truth_iff]
  have h := 𝔖.holds_VC h𝔖
  refine fun hw => ⟨fun h' => h .MP (by simp [VC, VW]) w _ trivial _ trivial h', fun h' => ?_⟩
  exact h .CS (by simp [VC]) w _ trivial _ trivial hw (h' hw)

/-! ### 8. Import and export with modus ponens: collapse -/

/-- On two truth values the material conditional is the only conditional that satisfies the
hypotheses of Gibbard's theorem. -/
example (c : Prop → Prop → Prop) (h₁ : ∀ a b : Prop, a ≤ b → c a b = ⊤)
    (h₂ : ∀ a b : Prop, c a b ≤ aᶜ ⊔ b) (h₃ : ∀ a b d : Prop, c a (c b d) = c (a ⊓ b) d)
    (a b : Prop) : c a b ↔ (a → b) := by
  rw [gibbard_boolean h₁ h₂ h₃]
  exact imp_iff_not_or.symm

/-! ### 9. Imaging

Three worlds with probability `1/3` each. If `A = {0, 1}`, then world `2` gives its probability to
its closest `A`-world, which is `0`. So the probability of "if `A`, then `0`" is `2/3`, although the
conditional probability is `1/2`. The statement is for the frame on the natural numbers. -/

example (P : PMF ℕ) :
    P.toOuterMeasure {w | StalnakerFrame.nat.would w {0, 1} {0}} =
      (P.map fun w => if w = 1 then 1 else 0).toOuterMeasure {0} := by
  refine StalnakerFrame.nat.prob_would (fun w => ?_) P _
  by_cases hw : w ∈ ({0, 1} : Set ℕ)
  · rw [StalnakerFrame.nat.centered hw]
    rcases hw with rfl | rfl <;> simp
  · have h : StalnakerFrame.nat.would w {0, 1} {0} := (StalnakerFrame.would_nat (n := 0) hw
      ⟨by simp, fun n _ => n.zero_le⟩).mpr rfl
    cases hc : StalnakerFrame.nat.choose w {0, 1} with
    | none => exact absurd (.inl rfl) (StalnakerFrame.nat.choose_eq_none_iff.mp hc 0
        (StalnakerFrame.possible_nat w 0))
    | some v =>
      have hv : v = 0 := h hc
      have : w ≠ 1 := fun h => hw (.inr h)
      simp [hv, this]

end ConditionalLogicTest.Examples
