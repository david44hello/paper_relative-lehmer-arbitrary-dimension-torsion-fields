# Supersingular Places Give David's Relative Lehmer Bound in Every Dimension, Up to Epsilon

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v2  
**Permanent record:** https://mathpreprints.org/MSZET.PHNZN  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25568702  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25322674  
**Hexagon:** https://hexagonmath.org/2612.04114  

## Summary

Let A be an abelian variety over a number field K with infinitely many places of good supersingular reduction. Put F = K^ab(A_tors). We prove the relative Lehmer bound of David up to ε, in every dimension and without a complex multiplication or large image hypothesis. For a point P on a power of A of dimension g, lying in no proper algebraic subgroup, its Néron–Tate height is at least c [F(P) : F]^(−1/g−ε). In particular this applies to all powers of every elliptic curve over the rationals. For n points on such a curve independent over its geometric endomorphisms, the product of their heights is at least c D^(−1−ε), with D their joint degree over F. More generally let V be a proper irreducible subvariety of a power of A contained in no proper torsion coset. Its essential minimum is at least c ω^(−1−ε), where ω is the least degree raised to the reciprocal codimension among proper equidimensional subvarieties defined over F containing V. The constants depend only on the fixed ambient data and ε. Thus the torsion subgroup is a Dobrowolski group in the sense of Checcoli and Dill, giving the torsion case of Rémond's conjecture up to ε for these varieties. We do not obtain the endpoint. The proof compares ranks of evaluation matrices under multiplication lifting Frobenius. Products of lifted equations control the rank to high precision. Growth of degrees then excludes positive-dimensional obstructions apart from translates, which we treat by descent to quotients. For isolated points we use affine inertia orbits in the full torsion tower and simultaneous interpolation on local parametrizations of ramified conjugates across Frobenius levels.

## Repository Contents

- `paper/relative_lehmer_arbitrary_dimension_torsion_fields_v2.pdf` — Frozen `v2` manuscript PDF (21 pages).
- `paper/relative_lehmer_arbitrary_dimension_torsion_fields_v2.tex` — Public LaTeX source for `v2`.
- `lean/`, `comparator/` — Pure-Mathlib Lean 4 companion and `lake comparator` challenge harness (pinned at tag [`v1`](https://github.com/david44hello/paper_relative-lehmer-arbitrary-dimension-torsion-fields/tree/v1/lean), Apache License 2.0).
- Earlier release: tag [`v1`](https://github.com/david44hello/paper_relative-lehmer-arbitrary-dimension-torsion-fields/tree/v1).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_relative-lehmer-arbitrary-dimension-torsion-fields/tree/v1/lean (checked with `lake comparator` using `nanoda` 0.4.32). 15 of 20 checked statements are proved unconditionally (the continuous cocycle extension theorem and key step of Lemma 6.2, omitted-exponent counting in Section 2.2, consecutive-repeat and exponent-gap steps in Sections 4.2 and 4.4, small-orbit and depth-growth steps of Lemma 7.2, drop-count and constant-interval bounds in Section 8.1, projective separation and union-rank lemmas in Section 9.1, and the four Case A and Case B rank-ratio and height asymptotics in Section 9.2), and 5 (the main essential-minimum deduction of display 1 in Section 9.3, the point-bound deduction of display 2 in Section 1.1, the product-bound deduction of display 3 in Section 3.1, the rank consequence in Section 2.1, and the translate bound of display 8 in Section 3.3) are proved from unformalized geometric and arithmetic conclusions established in Sections 1.1, 2.1, 3.3, 4.2, and 9.2 of this paper including the point-reduction and degree bound of Section 4.2, the exclusion of small points in Section 9.2, display 1, the division-point bound of display 2, determinant inequality 4, and the preceding height comparison from displays 3 and 7, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). the full theorems of Section 1.1, abelian varieties, Néron–Tate heights, Hilbert functions, upper-numbered ramification, and the geometric arguments of Sections 2–9 are not formalized as stated.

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

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 14:36:25 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981319** (`2026-12-23 15:19:56 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
