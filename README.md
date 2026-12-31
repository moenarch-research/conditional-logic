# conditional-logic

[![CI](https://github.com/moenarch-research/conditional-logic/actions/workflows/ci.yml/badge.svg)](https://github.com/moenarch-research/conditional-logic/actions/workflows/ci.yml)

The logic of “if … would …”: selection functions, spheres and similarity orders, with completeness for CK, V, VW, VC and C2, in Lean 4 on top of Mathlib.

**[Tour with examples](https://moenarch-research.github.io/conditional-logic/)** · [all definitions and theorems](https://moenarch-research.github.io/conditional-logic/reference/)

## Contents

| Module | What it covers |
| --- | --- |
| [`ConditionalLogic.Formula`](ConditionalLogic/Formula.lean) | the language, truth for any interpretation of the conditional, the strict conditional as a special case |
| [`ConditionalLogic.Hilbert`](ConditionalLogic/Hilbert.lean) | ten schemes, the systems CK, V, VW, VC and C2, soundness |
| [`ConditionalLogic.Maximal`](ConditionalLogic/Maximal.lean) | maximal consistent sets and Lindenbaum’s lemma |
| [`ConditionalLogic.Canonical`](ConditionalLogic/Canonical.lean) | strong completeness for selection functions: CK with any of the schemes ID, MP, CS and CEM |
| [`ConditionalLogic.Spheres`](ConditionalLogic/Spheres.lean) | Lewis’s systems of spheres, similarity orders, and the translations between them |
| [`ConditionalLogic.Correspondence`](ConditionalLogic/Correspondence.lean) | for each of the ten schemes, the condition on selection functions that it expresses |
| [`ConditionalLogic.Selection`](ConditionalLogic/Selection.lean) | the selection functions of Lewis and Stalnaker, and which of them come from similarity orders |
| [`ConditionalLogic.Possibility`](ConditionalLogic/Possibility.lean) | comparative possibility; Lewis’s own axioms for V |
| [`ConditionalLogic.Completeness`](ConditionalLogic/Completeness.lean) | strong completeness of V, VW, VC and C2 for systems of spheres |
| [`ConditionalLogic.FiniteModel`](ConditionalLogic/FiniteModel.lean) | filtration, completeness for finite models, completeness of C2 for Stalnaker’s frames |
| [`ConditionalLogic.Limit`](ConditionalLogic/Limit.lean) | what depends on the limit assumption |
| [`ConditionalLogic.Countermodels`](ConditionalLogic/Countermodels.lean) | principles that fail in C2, and the difference between the systems |
| [`ConditionalLogic.Gibbard`](ConditionalLogic/Gibbard.lean) | Gibbard’s collapse to the material conditional |
| [`ConditionalLogic.Triviality`](ConditionalLogic/Triviality.lean) | Lewis’s triviality theorem, and the probability of Stalnaker’s conditional |

For example:

```lean
theorem proves_C2_iff : Proves (axiomsOf C2) φ ↔
    ∀ (W : Type u) [Finite W] (F : StalnakerFrame W), Valid F.would φ
```

## Use

Add this to `lakefile.toml`:

```toml
[[require]]
name = "ConditionalLogic"
git = "https://github.com/moenarch-research/conditional-logic"
rev = "v0.1.0"
```

Then `import ConditionalLogic`, or a single module. Version 0.1.0 is built with Lean 4.37.1 and Mathlib v4.37.1. Names may still change before 1.0.

## Scope

The library is about propositional logic with one conditional. C2 is strongly complete for systems of spheres, but only weakly complete for Stalnaker’s frames: `exists_consistent_not_satisfiable` is a counterexample for infinite sets of premises.

Missing are:

* completeness for similarity orders that are not total. Soundness and the truth condition of Burgess are here;
* a decision procedure for the systems. The finite models are bounded in size, but no `Decidable` instance for theorems is defined;
* Lewis’s further systems, for example those with uniformity or absoluteness;
* quantifiers.

## Related work

* [linglib-community/linglib](https://github.com/linglib-community/linglib): a Lean 4 library for linguistics. It has selection functions, variably strict conditionals over similarity orders, Lewis’s translation between spheres and orders, and correspondence results. It proves soundness for more of Lewis’s logics than this library, including those with uniformity and absoluteness, and lists their completeness as open work.
* [lucianofloridi/DWS-logic-lean4](https://github.com/lucianofloridi/DWS-logic-lean4): an intuitionistic modal logic with a conditional for reasoning about design.
* [moenarch-research/modal-logic](https://github.com/moenarch-research/modal-logic): selection functions on propositions, without a language or a calculus. This library uses its definitions.

## Checks

CI builds the library with warnings as errors, runs the Batteries linters, and replays the proofs with `leanchecker`. A test makes sure that every declaration uses at most Lean’s standard axioms `propext`, `Classical.choice` and `Quot.sound`, so there is no `sorry`.

Some tests evaluate the schemes and the invalid principles in small models: at most nine models with three worlds, each with all 512 valuations of three atoms. These tests use `#guard`: the results are computed by Lean’s evaluator and not checked by its kernel.

A second workflow runs `lake check --paranoid`. It replays the library, with everything it uses from Lean and Mathlib, through Lean’s kernel and the independent checkers lean4lean, nanoda, con-leche and con-ron.

To run the checks yourself:

```sh
lake exe cache get
lake build --wfail
lake test
lake lint
lake check --paranoid # slow, needs bubblewrap
```

## References

* R. C. Stalnaker, *A theory of conditionals*, in *Studies in Logical Theory*, 1968
* R. C. Stalnaker and R. H. Thomason, *A semantic analysis of conditional logic*, Theoria 36, 1970
* D. Lewis, *Counterfactuals*, 1973
* B. F. Chellas, *Basic conditional logic*, Journal of Philosophical Logic 4, 1975
* D. Lewis, *Counterfactuals and comparative possibility*, Journal of Philosophical Logic 2, 1973
* D. Lewis, *Probabilities of conditionals and conditional probabilities*, The Philosophical Review 85, 1976
* H. G. Herzberger, *Counterfactuals and consistency*, The Journal of Philosophy 76, 1979
* J. P. Burgess, *Quick completeness proofs for some logics of conditionals*, Notre Dame Journal of Formal Logic 22, 1981
* A. Gibbard, *Two recent theories of conditionals*, in *Ifs*, 1981
* P. Égré and H. Rott, *[The Logic of Conditionals](https://plato.stanford.edu/entries/logic-conditionals/)*, The Stanford Encyclopedia of Philosophy

## Origin

Written for moenarch-research.

## Licence

[Apache 2.0](LICENSE)
