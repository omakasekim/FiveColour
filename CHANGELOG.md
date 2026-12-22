# Changelog

Versions: a fix increments `0.0.X`; new results, tooling or build-time work increment `0.X.0`.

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
