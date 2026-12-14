# Source concordance

Brice Pouly, [Bernoulli components and single-pair tests in logarithmic Liouville systems](https://doi.org/10.5281/zenodo.24578887). The statement headings and source locations refer to the [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) Zenodo release. This index pairs the printed headings with TeX environments in input order. It includes 13 entries. Labels, when shown, are taken from the statement. A heading may introduce an external input, a conditional statement or a result proved in the paper. The index records their locations without assigning proof status.

Page numbers count PDF pages starting at one. File paths are relative to the root of the source ZIP. [The machine-readable index](statements.json) includes full paths and SHA-256 digests of the inclusive line spans, with LF line endings and no final newline. The `refs` field lists explicit LaTeX cross-references in the statement only. It does not describe the proof dependencies.

## `Bernoulli_Components_and_Single_Pair_Tests.pdf`


### `bernoulli-components.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Theorem 1.1 | 2 | 47–57 | `Prediction at one lag` |
| Theorem 1.2 | 2 | 61–68 | `Mass of the Bernoulli component` |
| Theorem 2.1 | 3 | 83–96 | `Intrinsic conditional sign law` |
| Proposition 2.2 | 5 | 135–137 | `finite` |
| Lemma 2.3 | 5 | 148–158 | `Vertical cancellation with a prescribed step class` |
| Proposition 3.1 | 7 | 202–215 | `Prediction of a finite product` |
| Lemma 3.3 | 9 | 267–272 | `recur` |
| Proposition 4.1 | 10 | 303–305 | `words` |
| Theorem 5.1 | 11 | 338–349 | `quart` |
| Lemma 5.2 | 13 | 376–383 | `maxatom` |
| Lemma 5.3 | 13 | 400–414 | `Discrete projection of a pair on progression space` |
| Theorem 6.1 | 16 | 477–485 | `rect` |
| Proposition 6.2 | 17 | 531–541 | `sector` |

## Reproduce the source check

Run `python3 scripts/check_sources.py` from the project root, or supply a directory containing the original ZIP and PDF files as its argument. It checks every artifact against [the pinned release](source.json), reads the TeX in memory and verifies the span digests. This is a source-integrity check. Correct interpretation of every statement still requires reading the paper.
