import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# The five colour theorem: combinatorial core

Mathlib has no notion of a planar embedding, so this file does **not** state the five
colour theorem for planar graphs. It proves the purely combinatorial statement that
every finite simple graph all of whose minors satisfy Euler's edge bound
`|E| ≤ 3|V| - 6` (for minors with at least three vertices) is properly 5-colourable.

Planarity stays outside Lean. The bridge to the classical theorem is two standard facts
that are *not* formalised here: Euler's formula gives `|E| ≤ 3|V| - 6` for every simple
planar graph with at least three vertices, and minors (vertex deletions, edge
contractions) of planar graphs are planar. No axioms are added.

The proof is Heawood-style and avoids Kempe chains: take a vertex `v` of degree at most
five; if its degree is at most four, delete it; if it is five, two neighbours `x, y` are
non-adjacent (else they span a `K5`, which violates the bound), so contract `v` and `y`
into `x`, colour the smaller graph, give `y` the colour of `x`, and colour `v` with the
colour its five neighbours leave free.

Main results: `FiveColour.five_colour`, `FiveColour.five_colour_of_edge_bound`,
`FiveColour.five_colour_of_closed`, `FiveColour.six_colour`. That the hypothesis is neither
empty nor automatic: `FiveColour.edge_bound_of_card_le_four`,
`FiveColour.complete_five_not_edge_bound`, `FiveColour.complete_not_five_colourable`.
-/

open Classical Finset

namespace FiveColour

structure Graph where
  verts : Finset ℕ
  adj : ℕ → ℕ → Prop
  symm : ∀ {u v}, adj u v → adj v u
  loopless : ∀ v, ¬ adj v v
  mem : ∀ {u v}, adj u v → u ∈ verts

namespace Graph

variable (G : Graph)

noncomputable def nbrs (v : ℕ) : Finset ℕ := G.verts.filter (G.adj v ·)

noncomputable def deg (v : ℕ) : ℕ := (G.nbrs v).card

def Sparse : Prop :=
  3 ≤ G.verts.card → ∑ v ∈ G.verts, G.deg v + 12 ≤ 6 * G.verts.card

def induce (S : Finset ℕ) : Graph where
  verts := S
  adj p q := p ∈ S ∧ q ∈ S ∧ G.adj p q
  symm h := ⟨h.2.1, h.1, G.symm h.2.2⟩
  loopless v h := G.loopless v h.2.2
  mem h := h.1

def contract (a b : ℕ) : Graph where
  verts := G.verts.erase b
  adj p q := p ∈ G.verts.erase b ∧ q ∈ G.verts.erase b ∧ p ≠ q ∧
    (G.adj p q ∨ (p = a ∧ G.adj b q) ∨ (q = a ∧ G.adj p b))
  symm := by
    rintro p q ⟨hp, hq, hne, h | ⟨rfl, h⟩ | ⟨rfl, h⟩⟩
    · exact ⟨hq, hp, hne.symm, Or.inl (G.symm h)⟩
    · exact ⟨hq, hp, hne.symm, Or.inr (Or.inr ⟨rfl, G.symm h⟩)⟩
    · exact ⟨hq, hp, hne.symm, Or.inr (Or.inl ⟨rfl, G.symm h⟩)⟩
  loopless v h := h.2.2.1 rfl
  mem h := h.1

variable {G}

lemma mem_nbrs {v w : ℕ} : w ∈ G.nbrs v ↔ G.adj v w := by
  simp only [nbrs, mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨G.mem (G.symm h), h⟩⟩

lemma deg_le {v : ℕ} (hv : v ∈ G.verts) : G.deg v ≤ G.verts.card - 1 := by
  rw [← card_erase_of_mem hv]
  apply card_le_card
  intro w hw
  rw [mem_nbrs] at hw
  exact mem_erase.2 ⟨fun h => G.loopless v (h ▸ hw), G.mem (G.symm hw)⟩

/-- A sparse nonempty graph has a vertex of degree at most five. -/
lemma exists_deg_le_five (hs : G.Sparse) (hne : G.verts.Nonempty) :
    ∃ v ∈ G.verts, G.deg v ≤ 5 := by
  by_contra h
  push Not at h
  obtain ⟨v, hv⟩ := hne
  have h1 := deg_le hv
  have h2 := h v hv
  have hsum : ∑ _v ∈ G.verts, 6 ≤ ∑ v ∈ G.verts, G.deg v :=
    sum_le_sum fun w hw => h w hw
  rw [sum_const, smul_eq_mul] at hsum
  have := hs (by omega)
  omega

/-- The complete graph on five vertices violates the edge bound. -/
lemma not_sparse_of_K5 (h5 : G.verts.card = 5)
    (hc : ∀ u ∈ G.verts, ∀ w ∈ G.verts, u ≠ w → G.adj u w) : ¬ G.Sparse := by
  intro hs
  have hdeg : ∀ u ∈ G.verts, G.deg u = 4 := by
    intro u hu
    have : G.nbrs u = G.verts.erase u := by
      ext w
      rw [mem_nbrs, mem_erase]
      exact ⟨fun h => ⟨fun e => G.loopless u (e ▸ h), G.mem (G.symm h)⟩,
        fun h => hc u hu w h.2 (Ne.symm h.1)⟩
    rw [deg, this, card_erase_of_mem hu, h5]
  have := hs (by omega)
  rw [sum_congr rfl hdeg, sum_const, smul_eq_mul, h5] at this
  omega

/-- The edge set, each edge `{p, q}` recorded once as the pair `(p, q)` with `p < q`. -/
noncomputable def edges (G : Graph) : Finset (ℕ × ℕ) :=
  (G.verts ×ˢ G.verts).filter (fun p => p.1 < p.2 ∧ G.adj p.1 p.2)

/-- `|E|`, the number of edges. -/
noncomputable def numEdges (G : Graph) : ℕ := G.edges.card

/-- Handshake lemma: the degree sum is twice the number of edges. -/
lemma handshake (G : Graph) : ∑ v ∈ G.verts, G.deg v = 2 * G.numEdges := by
  set D := (G.verts ×ˢ G.verts).filter (fun p => G.adj p.1 p.2) with hD
  have h1 : ∑ v ∈ G.verts, G.deg v = D.card := by
    rw [hD, card_filter, sum_product]
    refine sum_congr rfl fun a _ => ?_
    rw [deg, nbrs, card_filter]
  have h2 := card_filter_add_card_filter_not (s := D) (p := fun p => p.1 < p.2)
  have h3 : D.filter (fun p => p.1 < p.2) = G.edges := by
    ext p
    simp only [hD, edges, mem_filter]
    tauto
  have h4 : (D.filter (fun p => ¬ p.1 < p.2)).card = G.edges.card := by
    apply card_nbij' Prod.swap Prod.swap
    · intro p hp
      simp only [hD, edges, mem_filter, mem_product, Prod.fst_swap, Prod.snd_swap,
        mem_coe] at hp ⊢
      have hne : p.1 ≠ p.2 := fun e => G.loopless p.1 (e ▸ hp.1.2)
      exact ⟨⟨hp.1.1.2, hp.1.1.1⟩, by omega, G.symm hp.1.2⟩
    · intro p hp
      simp only [hD, edges, mem_filter, mem_product, Prod.fst_swap, Prod.snd_swap,
        mem_coe] at hp ⊢
      exact ⟨⟨⟨hp.1.2, hp.1.1⟩, G.symm hp.2.2⟩, by omega⟩
    · intro p _; rfl
    · intro p _; rfl
  rw [h1, ← h2, h3, h4, numEdges]
  ring

/-- The degree-sum form of the bound is exactly `|E| ≤ 3|V| - 6`. -/
lemma sparse_iff_edges (G : Graph) :
    G.Sparse ↔ (3 ≤ G.verts.card → G.numEdges ≤ 3 * G.verts.card - 6) := by
  unfold Sparse
  rw [handshake]
  constructor <;> intro h h3 <;> have := h h3 <;> omega

end Graph

open _root_.FiveColour.Graph

/-- `IsMinor H G`: `H` is obtained from `G` by a finite sequence of
vertex-set restrictions and edge contractions. -/
inductive IsMinor : Graph → Graph → Prop
  | refl (G : Graph) : IsMinor G G
  | induce {H G : Graph} (S : Finset ℕ) : IsMinor H G → S ⊆ H.verts → IsMinor (H.induce S) G
  | contract {H G : Graph} (a b : ℕ) : IsMinor H G → H.adj a b → IsMinor (H.contract a b) G

lemma exists_free_colour {k : ℕ} (s : Finset (Fin k)) (hs : s.card < k) : ∃ i, i ∉ s := by
  by_contra h
  push Not at h
  have := card_le_card (fun i (_ : i ∈ (univ : Finset (Fin k))) => h i)
  rw [card_univ, Fintype.card_fin] at this
  omega

/-- Extend a colouring that is proper away from `v`, provided the neighbours of `v`
miss at least one of the `k` colours. -/
lemma extend {G : Graph} {v k : ℕ} (c : ℕ → Fin k)
    (hc : ∀ u w, G.adj u w → u ≠ v → w ≠ v → c u ≠ c w)
    (himg : ((G.nbrs v).image c).card < k) :
    ∃ c : ℕ → Fin k, ∀ u w, G.adj u w → c u ≠ c w := by
  obtain ⟨i, hk⟩ := exists_free_colour _ himg
  refine ⟨fun z => if z = v then i else c z, fun u w h => ?_⟩
  have hfree : ∀ w, G.adj v w → c w ≠ i := fun w h e =>
    hk (mem_image.2 ⟨w, mem_nbrs.2 h, e⟩)
  by_cases hu : u = v
  · subst hu
    have hw : w ≠ u := fun e => G.loopless u (e ▸ h)
    simp only [if_neg hw]
    exact (hfree w h).symm
  · by_cases hw : w = v
    · subst hw
      simp only [if_neg hu]
      exact hfree u (G.symm h)
    · simp only [if_neg hu, if_neg hw]
      exact hc u w h hu hw

/-- **Five colour theorem, combinatorial core.** Every graph in a class that is
closed under taking induced subgraphs and contracting edges, and whose members all
satisfy the edge bound `|E| ≤ 3|V| - 6` (in degree-sum form), is properly
5-colourable. -/
theorem five_colour_of_closed (P : Graph → Prop)
    (hind : ∀ G S, P G → S ⊆ G.verts → P (G.induce S))
    (hcon : ∀ G a b, P G → G.adj a b → P (G.contract a b))
    (hsparse : ∀ G, P G → G.Sparse) :
    ∀ G, P G → ∃ c : ℕ → Fin 5, ∀ u v, G.adj u v → c u ≠ c v := by
  suffices ∀ n, ∀ G : Graph, G.verts.card = n → P G →
      ∃ c : ℕ → Fin 5, ∀ u v, G.adj u v → c u ≠ c v from
    fun G hG => this _ G rfl hG
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G hn hP
  rcases G.verts.eq_empty_or_nonempty with he | hne
  · exact ⟨fun _ => 0, fun u v h => absurd (G.mem h) (by simp [he])⟩
  obtain ⟨v, hv, hdeg⟩ := exists_deg_le_five (hsparse G hP) hne
  rcases Nat.lt_or_ge (G.deg v) 5 with hlt | hge
  · -- degree at most four: delete `v`
    obtain ⟨c, hc⟩ := ih (G.verts.erase v).card
      (by rw [card_erase_of_mem hv]; have := card_pos.2 hne; omega) (G.induce (G.verts.erase v)) rfl
      (hind _ _ hP (erase_subset _ _))
    apply extend c
    · intro u w h hu hw
      exact hc u w ⟨mem_erase.2 ⟨hu, G.mem h⟩, mem_erase.2 ⟨hw, G.mem (G.symm h)⟩, h⟩
    · exact lt_of_le_of_lt card_image_le hlt
  · -- degree exactly five
    have h5 : G.deg v = 5 := by omega
    -- two non-adjacent neighbours exist, otherwise the neighbourhood is a K5
    obtain ⟨x, hx, y, hy, hxy, hnxy⟩ : ∃ x ∈ G.nbrs v, ∃ y ∈ G.nbrs v, x ≠ y ∧ ¬ G.adj x y := by
      by_contra hcon'
      push Not at hcon'
      have hK : P (G.induce (G.nbrs v)) := hind _ _ hP (filter_subset _ _)
      refine not_sparse_of_K5 (G := G.induce (G.nbrs v)) h5 ?_ (hsparse _ hK)
      intro u hu w hw hne'
      exact ⟨hu, hw, hcon' u hu w hw hne'⟩
    rw [mem_nbrs] at hx hy
    have hxv : x ≠ v := fun e => G.loopless v (e ▸ hx)
    have hyv : y ≠ v := fun e => G.loopless v (e ▸ hy)
    have hxV : x ∈ G.verts := G.mem (G.symm hx)
    have hyV : y ∈ G.verts := G.mem (G.symm hy)
    -- first contraction: merge `v` into `x`
    set G1 := G.contract x v with hG1
    have hP1 : P G1 := hcon _ _ _ hP (G.symm hx)
    have hx1 : x ∈ G1.verts := mem_erase.2 ⟨hxv, hxV⟩
    have hy1 : y ∈ G1.verts := mem_erase.2 ⟨hyv, hyV⟩
    have hadj1 : G1.adj x y := ⟨hx1, hy1, hxy, Or.inr (Or.inl ⟨rfl, hy⟩)⟩
    -- second contraction: merge `y` into `x`
    set H := G1.contract x y with hH
    have hPH : P H := hcon _ _ _ hP1 hadj1
    have hHcard : H.verts.card < n := by
      show ((G.verts.erase v).erase y).card < n
      rw [card_erase_of_mem (mem_erase.2 ⟨hyv, hyV⟩ : y ∈ G.verts.erase v),
        card_erase_of_mem hv]
      have : 0 < G.verts.card := card_pos.2 hne
      omega
    obtain ⟨c, hc⟩ := ih _ hHcard H rfl hPH
    -- membership in `H`
    have memH : ∀ z ∈ G.verts, z ≠ v → z ≠ y → z ∈ H.verts := fun z hz h1 h2 =>
      mem_erase.2 ⟨h2, mem_erase.2 ⟨h1, hz⟩⟩
    have hxH : x ∈ H.verts := memH x hxV hxv hxy
    let c0 : ℕ → Fin 5 := fun z => if z = y then c x else c z
    -- an edge `y – w` of `G` becomes the edge `x – w` of `H`
    have key : ∀ w, G.adj y w → w ≠ v → c0 y ≠ c0 w := by
      intro w h hw
      have hwy : w ≠ y := fun e => G.loopless y (e ▸ h)
      have hwx : w ≠ x := fun e => hnxy (G.symm (e ▸ h))
      have hwV : w ∈ G.verts := G.mem (G.symm h)
      have hw1 : w ∈ G1.verts := mem_erase.2 ⟨hw, hwV⟩
      simp only [c0, if_pos rfl, if_neg hwy]
      exact hc x w ⟨hxH, memH w hwV hw hwy, hwx.symm,
        Or.inr (Or.inl ⟨rfl, ⟨hy1, hw1, hwy.symm, Or.inl h⟩⟩)⟩
    apply extend c0
    · intro u w h hu hw
      by_cases huy : u = y
      · subst huy; exact key w h hw
      by_cases hwy : w = y
      · subst hwy; exact (key u (G.symm h) hu).symm
      have huV : u ∈ G.verts := G.mem h
      have hwV : w ∈ G.verts := G.mem (G.symm h)
      have hne' : u ≠ w := fun e => G.loopless u (e ▸ h)
      simp only [c0, if_neg huy, if_neg hwy]
      exact hc u w ⟨memH u huV hu huy, memH w hwV hw hwy, hne',
        Or.inl ⟨mem_erase.2 ⟨hu, huV⟩, mem_erase.2 ⟨hw, hwV⟩, hne', Or.inl h⟩⟩
    · -- `x` and `y` share a colour, so `N(v)` uses at most four colours
      have hsub : (G.nbrs v).image c0 ⊆ ((G.nbrs v).erase y).image c0 := by
        intro k hk
        obtain ⟨z, hz, rfl⟩ := mem_image.1 hk
        by_cases hzy : z = y
        · subst hzy
          refine mem_image.2 ⟨x, mem_erase.2 ⟨hxy, mem_nbrs.2 hx⟩, ?_⟩
          simp [c0]
        · exact mem_image_of_mem _ (mem_erase.2 ⟨hzy, hz⟩)
      have := (card_le_card hsub).trans card_image_le
      rw [card_erase_of_mem (mem_nbrs.2 hy)] at this
      change _ ≤ G.deg v - 1 at this
      omega

/-- **Five colour theorem (combinatorial form).** If every minor of `G` with at least
three vertices satisfies Euler's edge bound `|E| ≤ 3|V| - 6` (stated via the degree
sum `∑ deg = 2|E|`), then `G` is properly 5-colourable. -/
theorem five_colour (G : Graph)
    (h : ∀ H, IsMinor H G → 3 ≤ H.verts.card →
      ∑ v ∈ H.verts, H.deg v + 12 ≤ 6 * H.verts.card) :
    ∃ c : ℕ → Fin 5, ∀ u v, G.adj u v → c u ≠ c v :=
  five_colour_of_closed (fun H => IsMinor H G)
    (fun _ S hH hS => IsMinor.induce S hH hS)
    (fun _ a b hH hab => IsMinor.contract a b hH hab)
    (fun H hH => h H hH) G (IsMinor.refl G)

/-- **Five colour theorem, edge-count form.** If every minor `H` of `G` with at least
three vertices has `|E(H)| ≤ 3|V(H)| - 6`, then `G` is properly 5-colourable. -/
theorem five_colour_of_edge_bound (G : Graph)
    (h : ∀ H, IsMinor H G → 3 ≤ H.verts.card → H.numEdges ≤ 3 * H.verts.card - 6) :
    ∃ c : ℕ → Fin 5, ∀ u v, G.adj u v → c u ≠ c v :=
  five_colour G fun H hH => (sparse_iff_edges H).2 (h H hH)

/-- **Six colour theorem, combinatorial core.** Only closure under induced subgraphs
is needed: greedily delete a vertex of degree at most five. -/
theorem six_colour_of_closed (P : Graph → Prop)
    (hind : ∀ G S, P G → S ⊆ G.verts → P (G.induce S))
    (hsparse : ∀ G, P G → G.Sparse) :
    ∀ G, P G → ∃ c : ℕ → Fin 6, ∀ u v, G.adj u v → c u ≠ c v := by
  suffices ∀ n, ∀ G : Graph, G.verts.card = n → P G →
      ∃ c : ℕ → Fin 6, ∀ u v, G.adj u v → c u ≠ c v from
    fun G hG => this _ G rfl hG
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G hn hP
  rcases G.verts.eq_empty_or_nonempty with he | hne
  · exact ⟨fun _ => 0, fun u v h => absurd (G.mem h) (by simp [he])⟩
  obtain ⟨v, hv, hdeg⟩ := exists_deg_le_five (hsparse G hP) hne
  obtain ⟨c, hc⟩ := ih (G.verts.erase v).card
    (by rw [card_erase_of_mem hv]; have := card_pos.2 hne; omega)
    (G.induce (G.verts.erase v)) rfl (hind _ _ hP (erase_subset _ _))
  apply extend c
  · intro u w h hu hw
    exact hc u w ⟨mem_erase.2 ⟨hu, G.mem h⟩, mem_erase.2 ⟨hw, G.mem (G.symm h)⟩, h⟩
  · exact lt_of_le_of_lt card_image_le (by change G.deg v < 6; omega)

/-- Six colour theorem for graphs whose minors all satisfy the edge bound. -/
theorem six_colour (G : Graph)
    (h : ∀ H, IsMinor H G → 3 ≤ H.verts.card →
      ∑ v ∈ H.verts, H.deg v + 12 ≤ 6 * H.verts.card) :
    ∃ c : ℕ → Fin 6, ∀ u v, G.adj u v → c u ≠ c v :=
  six_colour_of_closed (fun H => IsMinor H G)
    (fun _ S hH hS => IsMinor.induce S hH hS)
    (fun H hH => h H hH) G (IsMinor.refl G)

/-! ### The hypothesis is neither empty nor automatic

`five_colour` would say nothing if no graph satisfied its hypothesis, and would be false
if every graph did. The next results pin both ends down on concrete graphs. -/

/-- The complete graph on the vertex set `S`. -/
def Graph.complete (S : Finset ℕ) : Graph where
  verts := S
  adj p q := p ∈ S ∧ q ∈ S ∧ p ≠ q
  symm h := ⟨h.2.1, h.1, h.2.2.symm⟩
  loopless _ h := h.2.2 rfl
  mem h := h.1

/-- Taking a minor never adds vertices. -/
lemma IsMinor.card_le {H G : Graph} (h : IsMinor H G) : H.verts.card ≤ G.verts.card := by
  induction h with
  | refl => exact le_rfl
  | induce S _ hS ih => exact (card_le_card hS).trans ih
  | contract a b _ _ ih => exact (card_le_card (erase_subset _ _)).trans ih

/-- Every graph with at most four vertices satisfies the hypothesis of `five_colour`. -/
theorem edge_bound_of_card_le_four {G : Graph} (h4 : G.verts.card ≤ 4) :
    ∀ H, IsMinor H G → 3 ≤ H.verts.card →
      ∑ v ∈ H.verts, H.deg v + 12 ≤ 6 * H.verts.card := by
  intro H hH h3
  have hle := hH.card_le.trans h4
  have hsum : ∑ v ∈ H.verts, H.deg v ≤ ∑ _v ∈ H.verts, (H.verts.card - 1) :=
    sum_le_sum fun v hv => deg_le hv
  rw [sum_const, smul_eq_mul] at hsum
  have h34 : H.verts.card = 3 ∨ H.verts.card = 4 := by omega
  rcases h34 with e | e <;> rw [e] at hsum ⊢ <;> omega

/-- The complete graph on five vertices does not satisfy the hypothesis of `five_colour`,
although it is 5-colourable: the hypothesis is sufficient, not necessary. -/
theorem complete_five_not_edge_bound {S : Finset ℕ} (h5 : S.card = 5) :
    ¬ ∀ H, IsMinor H (Graph.complete S) → 3 ≤ H.verts.card →
      ∑ v ∈ H.verts, H.deg v + 12 ≤ 6 * H.verts.card := fun h =>
  not_sparse_of_K5 (G := Graph.complete S) h5 (fun _ hu _ hw hne => ⟨hu, hw, hne⟩)
    (h _ (IsMinor.refl _))

/-- A complete graph on more than five vertices has no proper 5-colouring, so the
conclusion of `five_colour` really fails for some graphs. -/
theorem complete_not_five_colourable {S : Finset ℕ} (h6 : 5 < S.card) :
    ¬ ∃ c : ℕ → Fin 5, ∀ u v, (Graph.complete S).adj u v → c u ≠ c v := by
  rintro ⟨c, hc⟩
  obtain ⟨u, hu, v, hv, hne, e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (t := (univ : Finset (Fin 5))) (by rw [card_univ, Fintype.card_fin]; exact h6)
    (fun a (_ : a ∈ S) => mem_univ (c a))
  exact hc u v ⟨hu, hv, hne⟩ e

end FiveColour
