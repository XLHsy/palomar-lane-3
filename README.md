# Six Erdős results on extremal graphs, geometry and number theory

The six results cover a degree-four polynomial counterexample, planar unit distances, a local Ramsey bound, harmonic sums under an LCM restriction, the Erdős–Pomerance prime-matching bound and additive subbases.

Formalizations by [znhjsnb](https://github.com/znhjsnb). XLHsy prepared this collection for Palomar with author approval. Each linked directory contains the original statement, proof and source metadata. The comparison checks only the specific variants listed here.

| Original project | Unchanged proof | Checked declaration |
|---|---|---|
| [erdos_1047](https://github.com/znhjsnb/palomar-proofs/tree/62b2eeac1984d8b767ee9cb8f4094c5ae02513b5/erdos_1047) | [`Erdos1047`](Solution/Erdos1047.lean) | `Erdos1047.erdos_1047.variants.goodman_simple_roots` |
| [erdos_1084](https://github.com/znhjsnb/palomar-proofs/tree/62b2eeac1984d8b767ee9cb8f4094c5ae02513b5/erdos_1084) | [`Erdos1084`](Solution/Erdos1084.lean) | `Erdos1084.erdos_1084.variants.upper_d2` |
| [erdos_805](https://github.com/znhjsnb/palomar-proofs/tree/62b2eeac1984d8b767ee9cb8f4094c5ae02513b5/erdos_805) | [`Erdos805`](Solution/Erdos805.lean) | `Erdos805.erdos_805.variants.alon_sudakov` |
| [erdos_856](https://github.com/znhjsnb/palomar-proofs/tree/62b2eeac1984d8b767ee9cb8f4094c5ae02513b5/erdos_856) | [`Erdos856`](Solution/Erdos856.lean) | `Erdos856.erdos_856.variants.erdos_upper` |
| [erdos_860_pomerance](https://github.com/znhjsnb/palomar-proofs/tree/62b2eeac1984d8b767ee9cb8f4094c5ae02513b5/erdos_860_pomerance) | [`Erdos860Pomerance`](Solution/Erdos860Pomerance.lean) | `Erdos860.erdos_860.variants.erdos_pomerance_upper` |
| [erdos_868](https://github.com/znhjsnb/palomar-proofs/tree/62b2eeac1984d8b767ee9cb8f4094c5ae02513b5/erdos_868) | [`Erdos868`](Solution/Erdos868.lean) | `Erdos868.erdos_868.variants.fixed_ε` |

## Scope

### Erdos Problem 1047: Goodman Degree-4 Simple-Roots Non-Convex Sublevel Set

Lean 4 formalization of a variant of Goodman's counterexample, using a different monic quartic and a closed sublevel set: there exist a monic polynomial f in C[X] of degree 4 with 4 distinct roots and a threshold c > 0 such that {z : |f(z)| <= c} has 4 connected components, at least one of which is not convex.

### Erdos Problem 1084: Unit Distances in Planar 1-Separated Point Sets

Lean 4 formalization of Erdős's classical planar upper bound f_2(n) < 3n - c sqrt(n) for some c > 0 and all n >= 1, where f_2(n) counts the maximum number of unit-distance pairs in 1-separated planar point sets. Harborth (1974) determined the exact value f_2(n) = ⌊3n − √(12n − 3)⌋ for n >= 1 (background context not verified by this theorem).

### Erdos Problem 805: Alon-Sudakov Local Ramsey Bound

Lean 4 formalization of the Alon-Sudakov theorem variant for Erdos Problem 805 on local Ramsey properties.

### Erdos Problem 856: Upper Bound for Harmonic Sums Without Equal-LCM k-Tuples

Lean 4 formalization of Erdős's upper bound for Problem 856: for every k >= 3, the maximum harmonic sum f_k(N) of a subset A of {1, ..., N} avoiding k distinct elements with identical pairwise LCM satisfies f_k(N) <= C * (log N / log log N) for sufficiently large N.

### Erdos Problem 860: Erdos-Pomerance Prime-Covering Interval Upper Bound

Lean 4 formalization of the Erdos-Pomerance upper bound for Erdos Problem 860 on intervals admitting prime-divisibility matchings.

### Erdos Problem 868: Fixed-Epsilon Variant on Additive Bases

Lean 4 formalization of erdos_868.variants.fixed_ε on the existence of minimal asymptotic additive subbases of order two.

## Verification

Run `lake build` from the repository root. Palomar uses the root `comparator.json` to compare `Challenge.lean` with `Solution.lean`. Source notices and the Apache 2.0 license are retained.
