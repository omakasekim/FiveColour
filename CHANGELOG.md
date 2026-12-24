# Changelog

Versions: a fix increments `0.0.X`; new results, tooling or build-time work increment `0.X.0`.

## [0.3.0] - 2026-12-24

- New theorems showing that the hypothesis of `five_colour` is neither empty nor automatic:
  `edge_bound_of_card_le_four` (every graph with at most four vertices satisfies it),
  `complete_five_not_edge_bound` (the complete graph on five vertices does not) and
  `complete_not_five_colourable` (the conclusion fails for complete graphs on more than five
  vertices). Supporting definitions: `Graph.complete`, `IsMinor.card_le`.
- `Check.lean` also covers these three and `Graph.sparse_iff_edges`.
- README: the class covered by the theorem is larger than the planar graphs (`K3,3`, by hand);
  it said "may be larger".

## [0.2.0] - 2026-12-22

- `FiveColour.lean` imports four Mathlib modules instead of all of Mathlib: `lake build` needs 876
  jobs instead of 8,707, and elaborating the file took 8.4 s of CPU time instead of 57.8 s
  (`lake env lean FiveColour.lean`, same machine, Mathlib already built). Statements and proofs are
  unchanged apart from one step.
- `exists_free_colour` closes its cardinality step with `rw [card_univ, Fintype.card_fin]` instead of
  a bare `simp`, so it no longer depends on the default simp set.
- `Check.lean` now fails instead of printing: each `#print axioms` sits under `#guard_msgs` with the
  expected output, and it also covers `six_colour_of_closed`, `Graph.not_sparse_of_K5` and
  `Graph.handshake`.
- CI: `.github/workflows/lean.yml` builds with the Mathlib cache (`leanprover/lean-action`) and runs
  `Check.lean`.
- `lakefile.toml` declares `version = "0.2.0"`.

## [0.1.0] - 2026-12-19

- Five colour theorem, combinatorial core (`five_colour`, `five_colour_of_edge_bound`,
  `five_colour_of_closed`), six colour theorem, handshake lemma; no `sorry`, standard axioms only.
