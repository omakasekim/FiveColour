# FiveColour

A complete Lean 4 + Mathlib proof of the combinatorial core of the five colour
theorem. No `sorry`, no added axioms.

## What is proved

File: `FiveColour.lean` (344 lines including comments).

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

`lake env lean Check.lean` prints:

```
'FiveColour.five_colour' depends on axioms: [propext, Classical.choice, Quot.sound]
'FiveColour.five_colour_of_edge_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'FiveColour.five_colour_of_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
'FiveColour.six_colour' depends on axioms: [propext, Classical.choice, Quot.sound]
```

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
class of graphs covered by the theorem contains all planar graphs and may be larger.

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

With Mathlib already built, `lake build` takes about 20 seconds.
