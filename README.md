# FiveColour

A complete Lean 4 + Mathlib proof of the combinatorial core of the five colour
theorem. No `sorry`, no added axioms.

## What is proved

File: `FiveColour.lean` (399 lines including comments). It imports four Mathlib modules
(finite sums over `Finset`, their order lemmas, group actions and `ring`), not all of Mathlib.

A graph is a finite set of natural-number vertices with a symmetric, loopless
adjacency relation (`FiveColour.Graph`). A minor is anything obtained by repeatedly
restricting to a subset of the vertices or contracting an edge (`FiveColour.IsMinor`).

Headline theorem, verbatim:

```lean
theorem five_colour (G : Graph)
    (h : ∀ H, IsMinor H G → 3 ≤ H.verts.card →
      ∑ v ∈ H.verts, H.deg v + 12 ≤ 6 * H.verts.card) :
    ∃ c : ℕ → Fin 5, ∀ u v, G.adj u v → c u ≠ c v
```

In plain words: if every minor of `G` with at least three vertices has degree sum at
most `6|V| - 12`, that is `|E| ≤ 3|V| - 6`, then the vertices of `G` can be coloured
with five colours so that adjacent vertices get different colours.

The same statement with the edge count written out literally is
`five_colour_of_edge_bound` (hypothesis `H.numEdges ≤ 3 * H.verts.card - 6`); the
handshake lemma `Graph.handshake` (`∑ deg = 2|E|`) connects the two forms.

Also included:

- `five_colour_of_closed`: the same result for any class of graphs closed under
  induced subgraphs and edge contraction whose members all satisfy the bound.
- `six_colour`, `six_colour_of_closed`: six colours, needing only closure under
  vertex deletion (greedy removal of a vertex of degree at most five).
- `Graph.not_sparse_of_K5`: the complete graph on five vertices violates the bound.

The hypothesis is neither empty nor automatic, which is also proved in Lean:

- `edge_bound_of_card_le_four`: every graph with at most four vertices satisfies it, the
  complete graph on four vertices included (there the bound is an equality).
- `complete_five_not_edge_bound`: the complete graph on five vertices does not. It is
  5-colourable all the same, so the hypothesis is sufficient and not necessary.
- `complete_not_five_colourable`: a complete graph on more than five vertices has no proper
  5-colouring, so the conclusion is a real restriction.

`Check.lean` states, with `#guard_msgs`, the exact output of `#print axioms` for
`five_colour`, `five_colour_of_edge_bound`, `five_colour_of_closed`, `six_colour`,
`six_colour_of_closed`, `Graph.not_sparse_of_K5`, `Graph.handshake`, `Graph.sparse_iff_edges`
and the three theorems above; for each it is

```
'FiveColour.five_colour' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`lake env lean Check.lean` reports an error, and CI fails, if any of them depends on
`sorryAx` or on any other axiom.

These are Lean's three standard axioms; nothing else is assumed.

## What is assumed outside Lean

Planarity is not formalised. Mathlib has no planar embeddings, so the theorem cannot
mention planar graphs. To get the classical five colour theorem for planar graphs from
this file you need two standard facts that are not proved here:

1. Euler's formula `V - E + F = 2` implies `|E| ≤ 3|V| - 6` for every simple planar
   graph with at least three vertices.
2. Minors of planar graphs are planar (deleting vertices and contracting edges keeps
   a plane drawing).

Together they say every planar graph satisfies the hypothesis of `five_colour`. The
class of graphs covered by the theorem contains all planar graphs and is larger: the
complete bipartite graph `K3,3` is not planar but satisfies the bound (9 edges, at most 12
allowed; contracting an edge leaves 5 vertices and 8 edges, at most 9 allowed; every other
minor has fewer edges on 5 vertices or at most four vertices). That example is worked by
hand here, not in Lean.

## How the proof works

Heawood-style, without Kempe chains. Strong induction on the number of vertices:

1. A sparse nonempty graph has a vertex `v` of degree at most five (if all degrees
   were at least six the degree sum would exceed `6|V| - 12`).
2. If `deg v ≤ 4`, delete `v`, colour the rest, and give `v` a colour its neighbours
   do not use.
3. If `deg v = 5`, two neighbours `x, y` are non-adjacent, since otherwise the
   neighbourhood is a `K5`, which violates the bound. Contract `v` into `x`, then `y`
   into `x` (both are edge contractions). The result has two fewer vertices; colour it,
   give `y` the colour of `x` (proper since `x` and `y` are not adjacent), and now the
   five neighbours of `v` use at most four colours, leaving one for `v`.

The same method does not reach four colours: after identifying one non-adjacent pair,
the five neighbours of `v` can still use four different colours, so no colour is
guaranteed to be free. The four colour theorem instead needs an unavoidable set of
reducible configurations. That case is not formalised here.

## Relation to the four colour theorem

The four colour theorem was formally verified by Georges Gonthier (with Benjamin
Werner) in Coq in 2005, including the planarity side through hypermaps and a
discrete Jordan curve theorem, plus a large computer-checked case analysis. This
project is much smaller: five colours, a short combinatorial argument, and the
planarity step left outside the formal proof as described above.

## Building

Requires `elan`. Toolchain `leanprover/lean4:v4.33.1`, Mathlib `v4.33.1`.

```
lake exe cache get   # only needed if Mathlib is not already built
lake build
lake env lean Check.lean
```

Measured for version 0.2.0 with Mathlib already built: `lake build` takes about 20 seconds. It needs 876 build jobs
(8,707 when the file imported all of Mathlib), and checking the file took 8 s of CPU
time instead of 58 s.

CI (`.github/workflows/lean.yml`) builds with the Mathlib cache through
`leanprover/lean-action` and runs `Check.lean` on every push and pull request.
