# Supersingular Places Give David's Relative Lehmer Bound in Every Dimension, Up to Epsilon

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1` (December 17, 2026)

This repository contains the frozen manuscript (`v1`), public LaTeX source, and Lean 4 formalization companion (`lean/` and `comparator/`) for *Supersingular Places Give David's Relative Lehmer Bound in Every Dimension, Up to Epsilon*.

## Summary

Let `A` be an abelian variety over a number field `K` with infinitely many places of good supersingular reduction, and put `F = K^ab(A_tors)`. We prove the relative Lehmer bound of David up to `ε`, in every dimension and without a complex multiplication or large image hypothesis. For a point `P` on a power of `A` of dimension `g`, lying in no proper algebraic subgroup, its Néron–Tate height is at least `c [F(P) : F]^(−1/g−ε)`. In particular this applies to all powers of every elliptic curve over the rationals. For `n` points on such a curve independent over its geometric endomorphisms, the product of their heights is at least `c D^(−1−ε)`, with `D` their joint degree over `F`.

More generally, let `V` be a proper irreducible subvariety of a power of `A` contained in no proper torsion coset. Its essential minimum is at least `c ω^(−1−ε)`, where `ω` is the least degree raised to the reciprocal codimension among proper equidimensional subvarieties defined over `F` containing `V`. The constants depend only on the fixed ambient data and `ε`. Thus the torsion subgroup is a Dobrowolski group in the sense of Checcoli and Dill, giving the torsion case of Rémond's conjecture up to `ε` for these varieties; we do not obtain the endpoint.

The proof compares ranks of evaluation matrices under multiplication lifting Frobenius. Products of lifted equations control the rank to high precision. Growth of degrees then excludes positive-dimensional obstructions apart from translates, which we treat by descent to quotients. For isolated points we use affine inertia orbits in the full torsion tower and simultaneous interpolation on local parametrizations of ramified conjugates across Frobenius levels.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/relative_lehmer_arbitrary_dimension_torsion_fields_v1.pdf` | Frozen `v1` manuscript PDF (21 pages) |
| `paper/relative_lehmer_arbitrary_dimension_torsion_fields.tex` | Public LaTeX source for `v1` |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`RelLehmerArbDim`, `17` self-contained `PROVED` + `3` explicit-hypothesis deductions = `20` mapped declarations across `13` `.lean` files, `0` custom axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`17` self-contained `PROVED` + `3` explicit-hypothesis deductions = `20` mapped declarations, `0` custom axioms; abelian varieties, Néron–Tate heights, and the full Theorem of Section 1.1 kept in paper):** Selected steps of the proof are verified in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) and checked with `lake comparator` using `nanoda 0.4.32`. For abstract numerical data, the deduction of the essential-minimum bound (1) in Section 9.3 from the interpolation lemma and the exclusion of small points, the deduction of the point bound (2) from (1), and the deduction of the product bound (3) from (2) are proved under explicit hypotheses. A full continuous cocycle extension theorem (Lemma 6.2) is proved under its group and module hypotheses, together with selected counting, interpolation, and asymptotic steps across Sections 2, 3, 4, 7, 8, and 9. Abelian varieties, Néron–Tate heights, Hilbert functions, and the ramification theory of the torsion tower remain outside the formalization. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && lake build && lake env lean PrintAxioms.lean)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).
