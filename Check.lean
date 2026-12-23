import FiveColour

/-!
Axiom check. `lake env lean Check.lean` fails (each `#guard_msgs` reports an error) if any
of these declarations depends on `sorryAx` or on an axiom beyond Lean's three standard ones.
-/

#check @FiveColour.five_colour
#check @FiveColour.five_colour_of_edge_bound

/-- info: 'FiveColour.five_colour' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FiveColour.five_colour

/--
info: 'FiveColour.five_colour_of_edge_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FiveColour.five_colour_of_edge_bound

/--
info: 'FiveColour.five_colour_of_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FiveColour.five_colour_of_closed

/-- info: 'FiveColour.six_colour' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FiveColour.six_colour

/--
info: 'FiveColour.six_colour_of_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FiveColour.six_colour_of_closed

/--
info: 'FiveColour.Graph.not_sparse_of_K5' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FiveColour.Graph.not_sparse_of_K5

/--
info: 'FiveColour.Graph.handshake' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FiveColour.Graph.handshake

/--
info: 'FiveColour.Graph.sparse_iff_edges' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FiveColour.Graph.sparse_iff_edges

/--
info: 'FiveColour.edge_bound_of_card_le_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FiveColour.edge_bound_of_card_le_four

/--
info: 'FiveColour.complete_five_not_edge_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FiveColour.complete_five_not_edge_bound

/--
info: 'FiveColour.complete_not_five_colourable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FiveColour.complete_not_five_colourable
