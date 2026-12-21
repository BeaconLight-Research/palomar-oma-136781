# OMA `S_mo_136781`: Ratio-Sorted Prefix Optimizer for Power-Denominator Objectives

Machine-checked Lean 4 / Mathlib formalization of [MathOverflow #136781](https://mathoverflow.net/questions/136781), structured for verification by the [Palomar Registry](https://palomar-registry.org).

## Theorem Formalized

- **`OMA.S_mo_136781.main`**: Self-contained Lean 4 / Mathlib formalization proving that for any finite family of positive pairs (a_i, b_i) and 0 < γ < 1, there exists a nonempty maximizing subset S of (∑_{i∈S} a_i) / (∑_{i∈S} b_i)^γ that is a ratio-sorted prefix (a_j / b_j ≤ a_i / b_i for all i ∈ S, j ∉ S).

### Proof Overview

Uses `Finset.exists_max_image` and strict concavity `(1 + t)^γ < 1 + γ t` (proved via `strictConvexOn_exp`) to show any global maximizer S satisfies `a j / b j < γ (A / B) < a i / b i` for all `i ∈ S`, `j ∉ S`.

## Repository Layout

- `Challenge.lean` — Minimal statement surface (`OMA.S_mo_136781.main` with `sorry`).
- `OMA136781.lean` — Complete, zero-sorry proof of `OMA.S_mo_136781.main`.
- `Solution.lean` — Thin re-export of `OMA136781` for Palomar Comparator verification.
- `comparator.json` — Palomar Comparator configuration targeting `OMA.S_mo_136781.main` under standard axioms (`propext`, `Quot.sound`, `Classical.choice`).
- `formalization.yaml` — `formalization.yaml` v0.4 metadata.

## Building

```bash
lake exe cache get
lake --wfail build OMA136781
lake --wfail build Solution
lake build Challenge
```

## License

Apache License 2.0 (see [LICENSE](LICENSE)).
