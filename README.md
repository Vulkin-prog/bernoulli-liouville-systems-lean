# Bernoulli components and single-pair tests in logarithmic Liouville systems

Lean 4 development for [Brice Pouly’s paper](https://doi.org/10.5281/zenodo.24578887).

**Partial formalization.** The independent [comparison interface](Challenge.lean) has 59 statements. The [coverage table](docs/findings.md) maps these to the article and records the structural inputs that are still needed. The project is intended for a single Palomar record. No registry submission has been made.

* [Finite and infinite prediction](docs/finite-pasts.md) includes a summable bound on the loss from observing only the filtered past, and a closed formula for the four-phase example.
* [Uniform recurrence](docs/recurrence.md) works with fractional visits and smaller denominators. The separate integer search gives optimal coefficients for two to nine sites in the specified class.
* [The research log](docs/findings.md) gives the variance proof for the smallest word masses and a stronger lower bound retaining all spectral atoms in the four-prime rectangle.

## Verification

The project pins [Lean 4.37.0-rc2](lean-toolchain) and its [Mathlib revision](lake-manifest.json). With the project dependencies and the comparator toolchain available, run

```sh
lake build
lake comparator --paranoid --json
python3 scripts/axioms.py
python3 scripts/check_sources.py
python3 scripts/example.py
python3 scripts/prices.py
python3 scripts/optimal.py
```

[Solution](Solution.lean) imports the [research library](BernoulliComponents.lean). Deliberate statement holes are confined to the independent challenge. Local checks are recorded in [validation](docs/validation.json), [the comparator report](docs/comparator-report.json), [the axiom inventory](docs/axioms.json) and [the rendering report](docs/rendering.json). The [source index](docs/concordance.md) covers all 13 numbered source statements.

The code is under [Apache-2.0](LICENSE). Article excerpts and headings retain [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). OpenAI Codex (GPT-6) prepared the formalization and research notes at the author's request.
