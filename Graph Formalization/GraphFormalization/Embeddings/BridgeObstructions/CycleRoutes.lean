import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.Push
import GraphFormalization.Embeddings.SphericalRotation

/-!
# Cycle bridges and routes

Alternating attachments or three common attachments make two bridges conflict. A
conflict cycle of odd length obstructs a two-side assignment.
-/

/-! ## Cycle bridges and their conflict graph -/

section

/-!
A bridge is a chord or a connected component outside the cycle together with its
incident edges to the cycle. Every edge outside the cycle belongs to one bridge.
Connecting paths in distinct bridges have disjoint interiors, as required for a
topological-minor model.
-/

set_option maxHeartbeats 1000000

namespace GraphFormalization.CycleBridge
universe u v
open SimpleGraph
variable {V : Type u} {G : SimpleGraph V}

/-- A simple cycle, with a chosen starting vertex and direction. -/
structure Cycle (G : SimpleGraph V) where
  base : V
  walk : G.Walk base base
  isCycle : walk.IsCycle

namespace Cycle
variable (C : Cycle G)

/-- Cycle vertices, without multiplicities. -/
def vertices : Set V := {x | x ∈ C.walk.support}

/-- The undirected edges traversed by the cycle. -/
def edges : Set (Sym2 V) := {e | e ∈ C.walk.edges}

/-- Delete all cycle vertices from the host graph. -/
abbrev outsideGraph : SimpleGraph ↥(C.verticesᶜ) := G.induce C.verticesᶜ

/-- A chord has both ends on the cycle, but is not a cycle edge. -/
def IsChord (e : Sym2 V) : Prop :=
  e ∈ G.edgeSet ∧ e ∉ C.edges ∧ ∀ x ∈ e, x ∈ C.vertices

abbrev Chord := {e : Sym2 V // C.IsChord e}

/-- The two kinds of bridge: a chord or an off-cycle component. -/
abbrev Bridge := C.Chord ⊕ C.outsideGraph.ConnectedComponent

lemma edges_subset : C.edges ⊆ G.edgeSet := C.walk.edges_subset_edgeSet

lemma vertex_mem_of_mem_edge {e : Sym2 V} (he : e ∈ C.edges)
    {x : V} (hx : x ∈ e) : x ∈ C.vertices :=
  SimpleGraph.Walk.mem_support_of_mem_edges he hx

lemma base_mem : C.base ∈ C.vertices := C.walk.start_mem_support

namespace Bridge
variable {C}

/-- Off-cycle vertices belonging to the bridge. A chord has no interior. -/
def interior : C.Bridge → Set V
  | .inl _ => ∅
  | .inr c => Subtype.val '' c.supp

/-- The cycle vertices incident to a bridge. -/
def attachments : C.Bridge → Set V
  | .inl e => {x | x ∈ e.val}
  | .inr c => {x | x ∈ C.vertices ∧
      ∃ y, y ∈ interior (.inr c) ∧ G.Adj x y}

/-- A component bridge contains the host edges incident to its interior. -/
def edges : C.Bridge → Set (Sym2 V)
  | .inl e => {e.val}
  | .inr c => {e | e ∈ G.edgeSet ∧
      ∃ x, x ∈ e ∧ x ∈ interior (.inr c)}

@[simp] lemma interior_chord (e : C.Chord) :
    interior (.inl e : C.Bridge) = ∅ := rfl

@[simp] lemma mem_interior_component (c : C.outsideGraph.ConnectedComponent)
    {x : V} : x ∈ interior (.inr c : C.Bridge) ↔
      ∃ hx : x ∉ C.vertices, (⟨x, hx⟩ : ↥(C.verticesᶜ)) ∈ c.supp := by
  constructor
  · rintro ⟨⟨y, hy⟩, hc, rfl⟩; exact ⟨hy, hc⟩
  · rintro ⟨hx, hc⟩; exact ⟨⟨x, hx⟩, hc, rfl⟩

lemma interior_not_on_cycle (B : C.Bridge) {x : V}
    (hx : x ∈ B.interior) : x ∉ C.vertices := by
  cases B with
  | inl e => exact hx.elim
  | inr c => obtain ⟨h, _⟩ := (mem_interior_component c).mp hx; exact h

lemma attachments_subset (B : C.Bridge) : B.attachments ⊆ C.vertices := by
  cases B with
  | inl e => exact fun _ hx => e.property.2.2 _ hx
  | inr c => exact fun _ hx => hx.1

lemma disjoint_interior_attachments (B : C.Bridge) :
    Disjoint B.interior B.attachments :=
  Set.disjoint_left.mpr fun _ hx ha => B.interior_not_on_cycle hx (B.attachments_subset ha)

lemma component_interior_nonempty (c : C.outsideGraph.ConnectedComponent) :
    (interior (.inr c : C.Bridge)).Nonempty := by
  obtain ⟨x, hx⟩ := c.nonempty_supp
  exact ⟨x.val, x, hx, rfl⟩

lemma eq_of_common_interior {B D : C.Bridge} {x : V}
    (hB : x ∈ B.interior) (hD : x ∈ D.interior) : B = D := by
  cases B with
  | inl e => exact hB.elim
  | inr c =>
    cases D with
    | inl e => exact hD.elim
    | inr d =>
      obtain ⟨hx, hc⟩ := (mem_interior_component c).mp hB
      obtain ⟨hx', hd⟩ := (mem_interior_component d).mp hD
      exact congrArg Sum.inr (ConnectedComponent.eq_of_common_vertex hc hd)

lemma interiors_disjoint {B D : C.Bridge} (hne : B ≠ D) :
    Disjoint B.interior D.interior :=
  Set.disjoint_left.mpr fun _ hB hD => hne (eq_of_common_interior hB hD)

/-- A step from an interior stays in the same bridge unless it reaches
an attachment on the cycle. -/
lemma adjacent_interior_or_attachment (B : C.Bridge) {x y : V}
    (hx : x ∈ B.interior) (hxy : G.Adj x y) :
    y ∈ B.interior ∨ y ∈ B.attachments := by
  classical
  cases B with
  | inl e => exact hx.elim
  | inr c =>
    by_cases hy : y ∈ C.vertices
    · exact Or.inr ⟨hy, x, hx, hxy.symm⟩
    · left
      obtain ⟨hx', hc⟩ := (mem_interior_component c).mp hx
      exact (mem_interior_component c).mpr ⟨hy,
        c.mem_supp_of_adj_mem_supp hc
          (show C.outsideGraph.Adj ⟨x, hx'⟩ ⟨y, hy⟩ from hxy)⟩

lemma interior_of_adj_of_not_on_cycle (B : C.Bridge) {x y : V}
    (hx : x ∈ B.interior) (hxy : G.Adj x y) (hy : y ∉ C.vertices) :
    y ∈ B.interior := by
  rcases B.adjacent_interior_or_attachment hx hxy with h | h
  · exact h
  · exact (hy (B.attachments_subset h)).elim

lemma edges_subset (B : C.Bridge) : B.edges ⊆ G.edgeSet := by
  cases B with
  | inl e => rintro x rfl; exact e.property.1
  | inr c => exact fun _ h => h.1

lemma edge_not_on_cycle (B : C.Bridge) {e : Sym2 V}
    (he : e ∈ B.edges) : e ∉ C.edges := by
  cases B with
  | inl e => rcases he with rfl; exact e.property.2.1
  | inr c =>
    obtain ⟨_, x, hxe, hx⟩ := he
    exact fun h => Bridge.interior_not_on_cycle (C := C) (.inr c) hx
      (C.vertex_mem_of_mem_edge h hxe)

/-- Every endpoint of a bridge edge is an interior vertex or attachment. -/
lemma endpoint_mem (B : C.Bridge) {e : Sym2 V}
    (he : e ∈ B.edges) {x : V} (hx : x ∈ e) :
    x ∈ B.interior ∨ x ∈ B.attachments := by
  classical
  cases B with
  | inl d => rcases he with rfl; exact Or.inr hx
  | inr c =>
    obtain ⟨hG, y, hy, hyI⟩ := he
    by_cases hxy : x = y
    · exact Or.inl (hxy.symm ▸ hyI)
    · have heq : e = s(y, x) := (Sym2.mem_and_mem_iff (Ne.symm hxy)).mp ⟨hy, hx⟩
      have hyx : G.Adj y x := by
        change s(y, x) ∈ G.edgeSet
        exact heq ▸ hG
      exact Bridge.adjacent_interior_or_attachment (C := C) (.inr c) hyI hyx

lemma interior_of_endpoint_not_on_cycle (B : C.Bridge) {e : Sym2 V}
    (he : e ∈ B.edges) {x : V} (hx : x ∈ e) (hxc : x ∉ C.vertices) :
    x ∈ B.interior := by
  rcases B.endpoint_mem he hx with h | h
  · exact h
  · exact (hxc (B.attachments_subset h)).elim

/-- Distinct bridges have no common edge. -/
lemma eq_of_common_edge {B D : C.Bridge} {e : Sym2 V}
    (hB : e ∈ B.edges) (hD : e ∈ D.edges) : B = D := by
  cases B with
  | inl b =>
    rcases hB with rfl
    cases D with
    | inl d => exact congrArg Sum.inl (Subtype.ext hD)
    | inr d =>
      obtain ⟨_, x, hxe, hx⟩ := hD
      exact (Bridge.interior_not_on_cycle (C := C) (.inr d) hx
        (b.property.2.2 x hxe)).elim
  | inr b =>
    obtain ⟨hG, x, hxe, hx⟩ := hB
    exact eq_of_common_interior hx (D.interior_of_endpoint_not_on_cycle hD hxe
      (Bridge.interior_not_on_cycle (C := C) (.inr b) hx))

lemma edges_disjoint {B D : C.Bridge} (hne : B ≠ D) :
    Disjoint B.edges D.edges :=
  Set.disjoint_left.mpr fun _ hB hD => hne (eq_of_common_edge hB hD)
end Bridge

/-- Every host edge outside the cycle belongs to exactly one bridge. -/
theorem existsUnique_bridge_of_edge {e : Sym2 V}
    (he : e ∈ G.edgeSet) (hne : e ∉ C.edges) :
    ∃! B : C.Bridge, e ∈ B.edges := by
  classical
  have hex : ∃ B : C.Bridge, e ∈ B.edges := by
    by_cases hall : ∀ x ∈ e, x ∈ C.vertices
    · exact ⟨.inl ⟨e, he, hne, hall⟩, rfl⟩
    · push Not at hall
      obtain ⟨x, hxe, hx⟩ := hall
      let c := C.outsideGraph.connectedComponentMk ⟨x, hx⟩
      exact ⟨.inr c, he, x, hxe, ⟨x, hx⟩,
        ConnectedComponent.connectedComponentMk_mem, rfl⟩
  obtain ⟨B, hB⟩ := hex
  exact ⟨B, hB, fun D hD => Bridge.eq_of_common_edge hD hB⟩

/-- Decomposition of the entire host edge set. -/
theorem edge_decomposition : G.edgeSet = C.edges ∪ ⋃ B : C.Bridge, B.edges := by
  classical
  ext e
  constructor
  · intro he
    by_cases hc : e ∈ C.edges
    · exact Or.inl hc
    · obtain ⟨B, hB, _⟩ := C.existsUnique_bridge_of_edge he hc
      exact Or.inr (Set.mem_iUnion.mpr ⟨B, hB⟩)
  · rintro (hc | hb)
    · exact C.edges_subset hc
    · obtain ⟨B, hB⟩ := Set.mem_iUnion.mp hb; exact B.edges_subset hB

lemma cycle_edges_disjoint_bridge (B : C.Bridge) : Disjoint C.edges B.edges :=
  Set.disjoint_left.mpr fun _ hc hb => B.edge_not_on_cycle hb hc

namespace Bridge
variable {C}

/-- Deleting the attachments traps walks that start in the interior. -/
theorem walk_stays_in_interior (B : C.Bridge) {a b : V}
    (p : G.Walk a b) (ha : a ∈ B.interior)
    (havoid : ∀ x ∈ p.support, x ∉ B.attachments) :
    ∀ x ∈ p.support, x ∈ B.interior := by
  induction p with
  | nil => simpa only [Walk.support_nil, List.mem_singleton, forall_eq] using ha
  | @cons a y b hay q ih =>
    have hy : y ∈ B.interior := by
      rcases B.adjacent_interior_or_attachment ha hay with hi | ht
      · exact hi
      · exact (havoid y (List.mem_cons_of_mem a q.start_mem_support) ht).elim
    have hq := ih hy (fun x hx => havoid x (List.mem_cons_of_mem a hx))
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    · exact hq x hx

/-- Every walk from the interior to the cycle meets an attachment. -/
theorem walk_meets_attachment (B : C.Bridge) {a b : V}
    (p : G.Walk a b) (ha : a ∈ B.interior) (hb : b ∈ C.vertices) :
    ∃ x ∈ p.support, x ∈ B.attachments := by
  classical
  by_contra h
  push Not at h
  exact B.interior_not_on_cycle
    (B.walk_stays_in_interior p ha h b p.end_mem_support) hb

/-- In a preconnected host, no bridge is unattached. -/
theorem attachments_nonempty (B : C.Bridge) (hG : G.Preconnected) :
    B.attachments.Nonempty := by
  cases B with
  | inl e =>
    change ∃ x, x ∈ e.val
    exact Sym2.inductionOn e.val (fun a b => ⟨a, Sym2.mem_mk_left a b⟩)
  | inr c =>
    obtain ⟨a, ha⟩ := component_interior_nonempty c
    obtain ⟨p⟩ := hG a C.base
    obtain ⟨x, _, hx⟩ := Bridge.walk_meets_attachment (C := C) (.inr c) p ha C.base_mem
    exact ⟨x, hx⟩

/-- Attachment deletion separates the interior from surviving cycle vertices. -/
theorem not_reachable_delete_attachments (B : C.Bridge)
    {a b : V} (ha : a ∈ B.interior) (hb : b ∈ C.vertices)
    (ha' : a ∉ B.attachments) (hb' : b ∉ B.attachments) :
    ¬(G.induce B.attachmentsᶜ).Reachable ⟨a, ha'⟩ ⟨b, hb'⟩ := by
  rintro ⟨p⟩
  let f : G.induce B.attachmentsᶜ →g G :=
    (SimpleGraph.Embedding.induce B.attachmentsᶜ).toHom
  obtain ⟨x, hx, hxa⟩ := B.walk_meets_attachment (p.map f) ha hb
  rw [Walk.support_map] at hx
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
  exact y.property hxa

/-- A simple path joining two different attachments, using only this
bridge's edges and meeting the cycle only at its endpoints. -/
structure Route (B : C.Bridge) (a b : V) where
  walk : G.Walk a b
  isPath : walk.IsPath
  endpoints_ne : a ≠ b
  left_attachment : a ∈ B.attachments
  right_attachment : b ∈ B.attachments
  edges_subset : ∀ e ∈ walk.edges, e ∈ B.edges
  internal_mem : ∀ x ∈ walk.support, x ≠ a → x ≠ b → x ∈ B.interior

/-- Connectedness of the actual off-cycle component supplies an interior walk. -/
lemma exists_interior_walk (B : C.Bridge) {a b : V}
    (ha : a ∈ B.interior) (hb : b ∈ B.interior) :
    ∃ p : G.Walk a b, ∀ x ∈ p.support, x ∈ B.interior := by
  cases B with
  | inl e => exact ha.elim
  | inr c =>
    obtain ⟨ha', hac⟩ := (mem_interior_component c).mp ha
    obtain ⟨hb', hbc⟩ := (mem_interior_component c).mp hb
    obtain ⟨q⟩ := c.reachable_toSimpleGraph hac hbc
    let f : c.toSimpleGraph →g G :=
      { toFun := fun x => x.val.val
        map_rel' := fun h => h }
    refine ⟨q.map f, ?_⟩
    intro x hx
    rw [Walk.support_map] at hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact ⟨y.val, y.property, rfl⟩

private lemma component_edges_of_interior_support
    (c : C.outsideGraph.ConnectedComponent) {a b : V} (p : G.Walk a b)
    (hp : ∀ x ∈ p.support, x ∈ interior (.inr c : C.Bridge)) :
    ∀ e ∈ p.edges, e ∈ edges (.inr c : C.Bridge) := by
  intro e
  induction e using Sym2.inductionOn with
  | hf x y =>
    intro he
    exact ⟨p.edges_subset_edgeSet he, x, Sym2.mem_mk_left x y,
      hp x (p.fst_mem_support_of_mem_edges he)⟩

/-- A route between distinct attachments has all its internal vertices in the bridge
interior. -/
theorem exists_route (B : C.Bridge) {a b : V}
    (ha : a ∈ B.attachments) (hb : b ∈ B.attachments) (hne : a ≠ b) :
    Nonempty (B.Route a b) := by
  classical
  cases B with
  | inl e =>
    have heq : e.val = s(a, b) := (Sym2.mem_and_mem_iff hne).mp ⟨ha, hb⟩
    have hab : G.Adj a b := by
      change s(a, b) ∈ G.edgeSet
      exact heq ▸ e.property.1
    refine ⟨⟨hab.toWalk, Walk.IsPath.of_adj hab, hne, ha, hb, ?_, ?_⟩⟩
    · intro d hd
      have hd' : d = s(a, b) := by
        simpa only [SimpleGraph.Adj.toWalk, Walk.edges_cons, Walk.edges_nil,
          List.mem_singleton] using hd
      exact hd'.trans heq.symm
    · intro x hx hxa hxb
      have hx' : x = a ∨ x = b := by
        simpa only [SimpleGraph.Adj.toWalk, Walk.support_cons, Walk.support_nil,
          List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] using hx
      exact (hx'.elim hxa hxb).elim
  | inr c =>
    obtain ⟨haC, x, hx, hax⟩ := ha
    obtain ⟨hbC, y, hy, hby⟩ := hb
    obtain ⟨q, hq⟩ := Bridge.exists_interior_walk (C := C) (.inr c) hx hy
    let p : G.Walk a b := (hax.toWalk.append q).append hby.symm.toWalk
    have hpSupport : ∀ z ∈ p.support,
        z = a ∨ z = b ∨ z ∈ interior (.inr c : C.Bridge) := by
      intro z hz
      have hz' : (z = a ∨ z = x) ∨ (z ∈ q.support ∨ (z = y ∨ z = b)) := by
        simpa only [p, Walk.mem_support_append_iff, SimpleGraph.Adj.toWalk,
          Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_singleton,
          List.not_mem_nil, or_false, false_or, or_assoc] using hz
      rcases hz' with (rfl | rfl) | hqz | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hx)
      · exact Or.inr (Or.inr (hq z hqz))
      · exact Or.inr (Or.inr hy)
      · exact Or.inr (Or.inl rfl)
    have hpEdges : ∀ e ∈ p.edges, e ∈ edges (.inr c : C.Bridge) := by
      intro e he
      have he' : e = s(a, x) ∨ e ∈ q.edges ∨ e = s(y, b) := by
        simpa only [p, Walk.edges_append, SimpleGraph.Adj.toWalk, Walk.edges_cons,
          Walk.edges_nil, List.mem_append, List.mem_singleton, or_assoc] using he
      rcases he' with rfl | hqE | rfl
      · exact ⟨hax, x, Sym2.mem_mk_right a x, hx⟩
      · exact component_edges_of_interior_support c q hq _ hqE
      · exact ⟨hby.symm, y, Sym2.mem_mk_left y b, hy⟩
    refine ⟨⟨p.toPath.val, p.toPath.property, hne,
      ⟨haC, x, hx, hax⟩, ⟨hbC, y, hy, hby⟩, ?_, ?_⟩⟩
    · exact fun e he => hpEdges e (p.edges_toPath_subset he)
    · intro z hz hza hzb
      rcases hpSupport z (p.support_toPath_subset hz) with h | h | h
      · exact (hza h).elim
      · exact (hzb h).elim
      · exact h

/-- Choose a route between the specified attachments. -/
noncomputable def route (B : C.Bridge) {a b : V}
    (ha : a ∈ B.attachments) (hb : b ∈ B.attachments) (hne : a ≠ b) :
    B.Route a b := Classical.choice (B.exists_route ha hb hne)

namespace Route
variable {B D : C.Bridge} {a b c d : V}

lemma internal_not_on_cycle (P : B.Route a b) {x : V}
    (hx : x ∈ P.walk.support) (hxa : x ≠ a) (hxb : x ≠ b) : x ∉ C.vertices :=
  B.interior_not_on_cycle (P.internal_mem x hx hxa hxb)

lemma on_cycle_iff_endpoint (P : B.Route a b) {x : V}
    (hx : x ∈ P.walk.support) : x ∈ C.vertices ↔ x = a ∨ x = b := by
  classical
  constructor
  · intro hc
    by_contra h
    push Not at h
    exact P.internal_not_on_cycle hx h.1 h.2 hc
  · rintro (rfl | rfl)
    · exact B.attachments_subset P.left_attachment
    · exact B.attachments_subset P.right_attachment

/-- Paths in different bridges can share only endpoints. -/
theorem common_vertex_is_endpoint (P : B.Route a b) (Q : D.Route c d)
    (hne : B ≠ D) {x : V} (hxP : x ∈ P.walk.support) (hxQ : x ∈ Q.walk.support) :
    (x = a ∨ x = b) ∧ (x = c ∨ x = d) := by
  classical
  have hxC : x ∈ C.vertices := by
    by_contra hxC
    have hxa : x ≠ a := fun h => hxC (h.symm ▸ B.attachments_subset P.left_attachment)
    have hxb : x ≠ b := fun h => hxC (h.symm ▸ B.attachments_subset P.right_attachment)
    have hxc : x ≠ c := fun h => hxC (h.symm ▸ D.attachments_subset Q.left_attachment)
    have hxd : x ≠ d := fun h => hxC (h.symm ▸ D.attachments_subset Q.right_attachment)
    exact Set.disjoint_left.mp (interiors_disjoint hne)
      (P.internal_mem x hxP hxa hxb) (Q.internal_mem x hxQ hxc hxd)
  exact ⟨(P.on_cycle_iff_endpoint hxP).mp hxC, (Q.on_cycle_iff_endpoint hxQ).mp hxC⟩

/-- Definitionally the disjointness required by `internalVertexSet`. -/
theorem internally_disjoint (P : B.Route a b) (Q : D.Route c d) (hne : B ≠ D) :
    Disjoint {x | x ∈ P.walk.support ∧ x ≠ a ∧ x ≠ b}
      {x | x ∈ Q.walk.support ∧ x ≠ c ∧ x ≠ d} := by
  apply Set.disjoint_left.mpr
  rintro x ⟨hxP, hxa, hxb⟩ ⟨hxQ, _, _⟩
  exact ((P.common_vertex_is_endpoint Q hne hxP hxQ).1).elim hxa hxb

theorem edges_disjoint (P : B.Route a b) (Q : D.Route c d) (hne : B ≠ D) :
    Disjoint {e | e ∈ P.walk.edges} {e | e ∈ Q.walk.edges} := by
  apply Set.disjoint_left.mpr
  intro e heP heQ
  exact Set.disjoint_left.mp (Bridge.edges_disjoint hne)
    (P.edges_subset e heP) (Q.edges_subset e heQ)
end Route

/-- Simultaneous routes in distinct bridges are automatically internally disjoint. -/
theorem exists_route_family {I : Type v} (B : I → C.Bridge)
    (hB : Function.Injective B) (a b : I → V)
    (ha : ∀ i, a i ∈ (B i).attachments)
    (hb : ∀ i, b i ∈ (B i).attachments) (hne : ∀ i, a i ≠ b i) :
    ∃ P : ∀ i, (B i).Route (a i) (b i),
      Pairwise (fun i j =>
        Disjoint {x | x ∈ (P i).walk.support ∧ x ≠ a i ∧ x ≠ b i}
          {x | x ∈ (P j).walk.support ∧ x ≠ a j ∧ x ≠ b j}) := by
  classical
  let P := fun i => (B i).route (ha i) (hb i) (hne i)
  exact ⟨P, fun i j hij => (P i).internally_disjoint (P j) (fun h => hij (hB h))⟩
end Bridge

/-- Index around the cycle without repeating its closing vertex. -/
def vertexAt : Fin C.walk.length ↪ V where
  toFun i := C.walk.getVert i.val
  inj' := by
    intro i j h
    apply Fin.ext
    exact C.isCycle.getVert_injOn' (by have := i.isLt; change i.val ≤ _; omega)
      (by have := j.isLt; change j.val ≤ _; omega) h

lemma vertexAt_mem (i : Fin C.walk.length) : C.vertexAt i ∈ C.vertices :=
  C.walk.getVert_mem_support i.val

/-- The index embedding enumerates exactly the cycle vertices. -/
theorem range_vertexAt : Set.range C.vertexAt = C.vertices := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩; exact C.vertexAt_mem i
  · intro hx
    obtain ⟨n, hn, hnle⟩ := Walk.mem_support_iff_exists_getVert.mp hx
    by_cases hlt : n < C.walk.length
    · exact ⟨⟨n, hlt⟩, hn⟩
    · have hnlen : n = C.walk.length := by omega
      have hlen := C.isCycle.three_le_length
      refine ⟨⟨0, by omega⟩, ?_⟩
      change C.walk.getVert 0 = x
      rw [hnlen, Walk.getVert_length] at hn
      simpa only [Walk.getVert_zero] using hn

lemma exists_vertex_ne (x : V) : ∃ y ∈ C.vertices, y ≠ x := by
  classical
  have hlen := C.isCycle.three_le_length
  let i : Fin C.walk.length := ⟨0, by omega⟩
  let j : Fin C.walk.length := ⟨1, by omega⟩
  by_cases hi : C.vertexAt i = x
  · refine ⟨C.vertexAt j, C.vertexAt_mem j, ?_⟩
    intro hj
    have hij := C.vertexAt.injective (hj.trans hi.symm)
    have : (1 : ℕ) = 0 := congrArg Fin.val hij
    omega
  · exact ⟨C.vertexAt i, C.vertexAt_mem i, hi⟩

variable {C}

/-- If deletion of any one vertex preserves preconnectedness, every bridge
has two distinct attachments. -/
theorem Bridge.exists_two_attachments (B : C.Bridge)
    (hG : G.Preconnected)
    (hdelete : ∀ x : V, (G.induce ({x} : Set V)ᶜ).Preconnected) :
    ∃ a ∈ B.attachments, ∃ b ∈ B.attachments, a ≠ b := by
  classical
  obtain ⟨a, ha⟩ := B.attachments_nonempty hG
  by_contra h
  have hall : ∀ b ∈ B.attachments, b = a := by
    intro b hb
    by_contra hba
    exact h ⟨a, ha, b, hb, (fun hab => hba hab.symm)⟩
  cases B with
  | inl e =>
    have hae : a ∈ e.val := ha
    let b := Sym2.Mem.other hae
    have hb : b ∈ e.val := Sym2.other_mem hae
    exact (G.edge_other_ne e.property.1 hae) (hall b hb)
  | inr c =>
    obtain ⟨x, hx⟩ := Bridge.component_interior_nonempty c
    obtain ⟨y, hy, hya⟩ := C.exists_vertex_ne a
    have hxa : x ≠ a := fun hxa =>
      Bridge.interior_not_on_cycle (C := C) (.inr c) hx
        (hxa.symm ▸ Bridge.attachments_subset (C := C) (.inr c) ha)
    obtain ⟨p⟩ := hdelete a ⟨x, hxa⟩ ⟨y, hya⟩
    let f : G.induce ({a} : Set V)ᶜ →g G :=
      (SimpleGraph.Embedding.induce ({a} : Set V)ᶜ).toHom
    obtain ⟨z, hz, hza⟩ := Bridge.walk_meets_attachment (C := C) (.inr c)
      (p.map f) hx hy
    rw [Walk.support_map] at hz
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
    exact w.property (hall (f w) hza)

variable (C)

/-- Four distinct cycle positions with alternating memberships. Both
choices of which set occurs first are allowed. -/
def Alternates (A B : Set V) : Prop :=
  ∃ i j k l : Fin C.walk.length,
    i < j ∧ j < k ∧ k < l ∧
      ((C.vertexAt i ∈ A ∧ C.vertexAt j ∈ B ∧
        C.vertexAt k ∈ A ∧ C.vertexAt l ∈ B) ∨
       (C.vertexAt i ∈ B ∧ C.vertexAt j ∈ A ∧
        C.vertexAt k ∈ B ∧ C.vertexAt l ∈ A))

lemma alternates_symm {A B : Set V} (h : C.Alternates A B) : C.Alternates B A := by
  obtain ⟨i, j, k, l, hij, hjk, hkl, h⟩ := h
  exact ⟨i, j, k, l, hij, hjk, hkl, h.symm⟩

lemma alternates_comm (A B : Set V) : C.Alternates A B ↔ C.Alternates B A :=
  ⟨C.alternates_symm, C.alternates_symm⟩

/-- The second standard conflict case, expressed without a cardinality
instance: three distinct common attachments. -/
def ThreeCommon (A B : Set V) : Prop :=
  ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    a ∈ A ∩ B ∧ b ∈ A ∩ B ∧ c ∈ A ∩ B

lemma threeCommon_symm {A B : Set V} (h : ThreeCommon A B) : ThreeCommon B A := by
  obtain ⟨a, b, c, hab, hac, hbc, ha, hb, hc⟩ := h
  exact ⟨a, b, c, hab, hac, hbc, ha.symm, hb.symm, hc.symm⟩

variable {C}

/-- A combinatorial conflict, without a nonplanarity conclusion. -/
def Bridge.Conflicts (B D : C.Bridge) : Prop :=
  C.Alternates B.attachments D.attachments ∨ ThreeCommon B.attachments D.attachments

lemma Bridge.conflicts_symm {B D : C.Bridge} (h : B.Conflicts D) : D.Conflicts B :=
  h.elim (fun h => Or.inl (C.alternates_symm h)) (fun h => Or.inr (threeCommon_symm h))

variable (C)

/-- The overlap graph of the cycle bridges. -/
def conflictGraph : SimpleGraph C.Bridge := SimpleGraph.fromRel Bridge.Conflicts

@[simp] theorem conflictGraph_adj (B D : C.Bridge) :
    C.conflictGraph.Adj B D ↔ B ≠ D ∧ B.Conflicts D := by
  change (B ≠ D ∧ (B.Conflicts D ∨ D.Conflicts B)) ↔ _
  exact ⟨fun h => ⟨h.1, h.2.elim id Bridge.conflicts_symm⟩,
    fun h => ⟨h.1, Or.inl h.2⟩⟩

instance finiteBridge [Finite V] : Finite C.Bridge := by
  classical
  letI : Fintype V := Fintype.ofFinite V
  letI : Fintype C.Chord := Fintype.ofFinite _
  letI : Fintype C.outsideGraph.ConnectedComponent := Fintype.ofFinite _
  infer_instance

/-- A proper assignment of bridges to two sides; equivalently, a graph
homomorphism from the conflict graph to the complete graph on two vertices. -/
abbrev SideAssignment := C.conflictGraph →g (⊤ : SimpleGraph (Fin 2))

variable {C}

lemma SideAssignment.valid (s : C.SideAssignment)
    {B D : C.Bridge} (h : C.conflictGraph.Adj B D) : s B ≠ s D := s.map_rel h

lemma SideAssignment.ne_of_conflicts (s : C.SideAssignment)
    {B D : C.Bridge} (hne : B ≠ D) (h : B.Conflicts D) : s B ≠ s D :=
  s.valid ((C.conflictGraph_adj B D).mpr ⟨hne, h⟩)

/-- Distinct bridges on the same side satisfy both compatibility conditions. -/
theorem SideAssignment.compatible_of_eq (s : C.SideAssignment)
    {B D : C.Bridge} (hne : B ≠ D) (heq : s B = s D) :
    ¬C.Alternates B.attachments D.attachments ∧
      ¬ThreeCommon B.attachments D.attachments :=
  ⟨fun h => s.ne_of_conflicts hne (Or.inl h) heq,
    fun h => s.ne_of_conflicts hne (Or.inr h) heq⟩


/-- Walking across an edge flips the assigned side, so path length
parity is determined by the sides of its endpoints. -/
lemma SideAssignment.walk_parity (s : C.SideAssignment) {B D : C.Bridge}
    (p : C.conflictGraph.Walk B D) :
    p.length % 2 = ((s B).val + (s D).val) % 2 := by
  induction p with
  | nil => simp only [Walk.length_nil]; omega
  | @cons B E D h q ih =>
    have hne : (s B).val ≠ (s E).val := fun he => s.valid h (Fin.ext he)
    have hB := (s B).isLt
    have hE := (s E).isLt
    have hD := (s D).isLt
    simp only [Walk.length_cons]
    omega

lemma SideAssignment.closedWalk_even (s : C.SideAssignment) {B : C.Bridge}
    (p : C.conflictGraph.Walk B B) : p.length % 2 = 0 := by
  have h := s.walk_parity p
  omega

/-- Construct a side assignment by choosing a root in each connected
component and taking the parity of a walk from that root. The closed-walk
hypothesis makes adjacent vertices receive different parities. -/
theorem sideAssignment_of_even_closedWalks
    (h : ∀ B : C.Bridge, ∀ p : C.conflictGraph.Walk B B, p.length % 2 = 0) :
    Nonempty C.SideAssignment := by
  classical
  let F := C.conflictGraph
  let root : F.ConnectedComponent → C.Bridge :=
    fun c => c.nonempty_supp.choose
  have hroot (c : F.ConnectedComponent) : root c ∈ c.supp :=
    c.nonempty_supp.choose_spec
  have hreach (B : C.Bridge) : F.Reachable (root (F.connectedComponentMk B)) B :=
    (F.connectedComponentMk B).reachable_of_mem_supp (hroot _) (by rfl)
  let p (B : C.Bridge) := (hreach B).some
  refine ⟨{ toFun := fun B => ⟨(p B).length % 2, Nat.mod_lt _ (by decide)⟩
            map_rel' := ?_ }⟩
  intro B D hBD
  change (⟨(p B).length % 2, _⟩ : Fin 2) ≠ ⟨(p D).length % 2, _⟩
  intro heq
  have he := congrArg Fin.val heq
  have hc : F.connectedComponentMk B = F.connectedComponentMk D :=
    ConnectedComponent.sound hBD.reachable
  have hr := congrArg root hc
  let q : F.Walk (root (F.connectedComponentMk B)) D := (p D).copy hr.symm rfl
  have hloop := h _ ((p B).append (hBD.toWalk.append q.reverse))
  simp only [q, Walk.length_append, Walk.length_reverse, Walk.length_copy,
    SimpleGraph.Adj.toWalk, Walk.length_cons, Walk.length_nil] at hloop
  change (p B).length % 2 = (p D).length % 2 at he
  omega

/-- A repeated vertex splits a non-simple walk into a prefix, a nonempty
closed middle walk, and a suffix. -/
private lemma split_nonpath {a b : V} (p : G.Walk a b) (hp : ¬p.IsPath) :
    ∃ x, ∃ r : G.Walk a x, ∃ q : G.Walk x x, ∃ t : G.Walk x b,
      p = r.append (q.append t) ∧ 0 < q.length := by
  classical
  induction p with
  | nil => exact (hp Walk.IsPath.nil).elim
  | @cons a y b hay p ih =>
    by_cases hpath : p.IsPath
    · have ha : a ∈ p.support := by
        by_contra ha
        exact hp ((Walk.cons_isPath_iff hay p).mpr ⟨hpath, ha⟩)
      obtain ⟨r, t, rfl⟩ := Walk.mem_support_iff_exists_append.mp ha
      exact ⟨a, .nil, .cons hay r, t, rfl, by simp only [Walk.length_cons]; omega⟩
    · obtain ⟨x, r, q, t, heq, hq⟩ := ih hpath
      refine ⟨x, .cons hay r, q, t, ?_, hq⟩
      rw [heq]
      rfl

/-- An odd closed walk contains an odd simple cycle. Splitting at a
repeated vertex leaves a strictly shorter odd closed walk in one of the
two pieces, so strong induction terminates at a simple cycle. -/
private theorem odd_cycle_of_odd_closedWalk {a : V} (p : G.Walk a a)
    (hodd : p.length % 2 = 1) :
    ∃ x, ∃ q : G.Walk x x, q.IsCycle ∧ q.length % 2 = 1 := by
  classical
  suffices aux : ∀ n : ℕ, ∀ x, ∀ q : G.Walk x x, q.length = n → q.length % 2 = 1 →
      ∃ y, ∃ r : G.Walk y y, r.IsCycle ∧ r.length % 2 = 1 from aux _ _ p rfl hodd
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x q hlen hodd
    have hnotone : q.length ≠ 1 := fun h => (Walk.adj_of_length_eq_one h).ne rfl
    have hthree : 3 ≤ q.length := by omega
    have hnon : ¬q.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
    by_cases hpath : q.tail.IsPath
    · exact ⟨x, q, Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨hpath, hthree⟩, hodd⟩
    · obtain ⟨y, r, s, t, hsplit, hspos⟩ := split_nonpath q.tail hpath
      have hcount : q.length = 1 + r.length + s.length + t.length := by
        have ht := Walk.length_tail_add_one hnon
        rw [hsplit, Walk.length_append, Walk.length_append] at ht
        omega
      by_cases hsodd : s.length % 2 = 1
      · exact ih s.length (by omega) y s rfl hsodd
      · let q' : G.Walk x x := .cons (q.adj_snd hnon) (r.append t)
        have hq' : q'.length = 1 + r.length + t.length := by
          simp only [q', Walk.length_cons, Walk.length_append]
          omega
        exact ih q'.length (by omega) x q' rfl (by omega)

/-- The exact combinatorial alternative needed by the routing layer:
a two-side assignment, or an actual odd simple cycle of conflicting bridges. -/
theorem sideAssignment_or_odd_conflict_cycle :
    Nonempty C.SideAssignment ∨
      ∃ B : C.Bridge, ∃ p : C.conflictGraph.Walk B B,
        p.IsCycle ∧ p.length % 2 = 1 := by
  classical
  by_cases h : ∀ B : C.Bridge, ∀ p : C.conflictGraph.Walk B B, p.length % 2 = 0
  · exact Or.inl (sideAssignment_of_even_closedWalks h)
  · push Not at h
    obtain ⟨B, p, hp⟩ := h
    exact Or.inr (odd_cycle_of_odd_closedWalk p (by omega))

/-- Bipartiteness of the conflict graph, expressed in the side-assignment
interface, is equivalent to the absence of odd conflict cycles. -/
theorem sideAssignment_iff_no_odd_conflict_cycle :
    Nonempty C.SideAssignment ↔
      ¬∃ B : C.Bridge, ∃ p : C.conflictGraph.Walk B B,
        p.IsCycle ∧ p.length % 2 = 1 := by
  constructor
  · rintro ⟨s⟩ ⟨B, p, _, hp⟩
    have he := s.closedWalk_even p
    omega
  · intro h
    exact sideAssignment_or_odd_conflict_cycle.resolve_right h

end Cycle
end GraphFormalization.CycleBridge

end

/-! ## Routing paths and extracting subdivisions -/

section

set_option maxHeartbeats 200000000

/-!
## Chordless walks

A chordless walk contains every ambient edge between vertices of its support.
-/
namespace SimpleGraph.Walk

universe u

variable {V : Type u} {G : SimpleGraph V} {a b : V}

/-- A walk is chordless if every ambient edge joining two vertices on the walk
already occurs among the edges of the walk. -/
def IsChordless (p : G.Walk a b) : Prop :=
  ∀ ⦃x y : V⦄,
    x ∈ p.support → y ∈ p.support → G.Adj x y → s(x, y) ∈ p.edges

theorem isChordless_iff_forall_mem_edges {p : G.Walk a b} :
    p.IsChordless ↔
      ∀ ⦃x y : V⦄,
        x ∈ p.support → y ∈ p.support → G.Adj x y → s(x, y) ∈ p.edges :=
  Iff.rfl

theorem IsChordless.mem_edges {p : G.Walk a b}
    (h : p.IsChordless) {x y : V}
    (hx : x ∈ p.support) (hy : y ∈ p.support)
    (hxy : G.Adj x y) : s(x, y) ∈ p.edges :=
  h hx hy hxy

/-- The support of the left walk is contained in the support of an append. -/
lemma support_subset_support_append_left {c : V}
    (p : G.Walk a b) (q : G.Walk b c) :
    p.support ⊆ (p.append q).support := by
  intro x hx
  exact (mem_support_append_iff p q).2 (Or.inl hx)

/-- The support of the right walk is contained in the support of an append. -/
lemma support_subset_support_append_right {c : V}
    (p : G.Walk a b) (q : G.Walk b c) :
    q.support ⊆ (p.append q).support := by
  intro x hx
  exact (mem_support_append_iff p q).2 (Or.inr hx)

end SimpleGraph.Walk

namespace SimpleGraph.Walk
universe u
variable {V : Type u} {G : SimpleGraph V} {a : V}

/-- A shortest odd cycle has no chord: a chord splits it into two shorter
cycles, exactly one of which is odd. -/
lemma IsCycle.isChordless_of_minimal_odd {p : G.Walk a a}
    (hp : p.IsCycle) (hodd : p.length % 2 = 1)
    (hmin : ∀ (b : V) (q : G.Walk b b),
      q.IsCycle → q.length % 2 = 1 → p.length ≤ q.length) : p.IsChordless := by
  classical
  apply isChordless_iff_forall_mem_edges.mpr
  intro x y hx hy hxy
  by_contra hnot
  let q := p.rotate x hx
  have hq : q.IsCycle := hp.rotate hx
  have hyq : y ∈ q.support := (p.mem_support_rotate_iff x hx).mpr hy
  let r := q.takeUntil y hyq
  let t := q.dropUntil y hyq
  have hsplit : r.append t = q := q.take_spec hyq
  have happ : (r.append t).IsCycle := hsplit.symm ▸ hq
  have hr : r.IsPath := hq.isPath_takeUntil hyq
  have ht : t.IsPath := happ.isPath_of_append_right (not_nil_of_ne hxy.ne)
  have hnotq : s(x, y) ∉ q.edges := by
    intro he
    exact hnot ((p.rotate_edges x hx).perm.mem_iff.mp he)
  have hnotr : s(x, y) ∉ r.edges := by
    intro he
    apply hnotq
    rw [← hsplit, edges_append]
    exact List.mem_append.mpr (Or.inl he)
  have hnott : s(x, y) ∉ t.edges := by
    intro he
    apply hnotq
    rw [← hsplit, edges_append]
    exact List.mem_append.mpr (Or.inr he)
  have hrc : (cons hxy.symm r).IsCycle :=
    (cons_isCycle_iff r hxy.symm).mpr ⟨hr, by simpa only [Sym2.eq_swap] using hnotr⟩
  have htc : (cons hxy t).IsCycle := (cons_isCycle_iff t hxy).mpr ⟨ht, hnott⟩
  have hrl := hrc.three_le_length
  have htl := htc.three_le_length
  have hlen : r.length + t.length = p.length := by
    have hh := congrArg Walk.length hsplit
    simpa only [length_append, q, length_rotate] using hh
  simp only [length_cons] at hrl htl
  by_cases hro : (cons hxy.symm r).length % 2 = 1
  · have hle := hmin y _ hrc hro
    simp only [length_cons] at hle
    omega
  · have hto : (cons hxy t).length % 2 = 1 := by
      simp only [length_cons] at hro ⊢
      omega
    have hle := hmin x _ htc hto
    simp only [length_cons] at hle
    omega

/-- Every odd simple cycle yields a chordless odd cycle of no greater length. -/
theorem IsCycle.exists_odd_chordless_cycle {p : G.Walk a a}
    (hp : p.IsCycle) (hodd : p.length % 2 = 1) :
    ∃ b, ∃ q : G.Walk b b,
      q.IsCycle ∧ q.IsChordless ∧ q.length % 2 = 1 ∧ q.length ≤ p.length := by
  classical
  let P (n : ℕ) : Prop := ∃ b, ∃ q : G.Walk b b,
    q.IsCycle ∧ q.length % 2 = 1 ∧ q.length = n
  have hex : ∃ n, P n := ⟨p.length, a, p, hp, hodd, rfl⟩
  obtain ⟨b, q, hq, hqo, hqn⟩ := Nat.find_spec hex
  have hmin (c : V) (r : G.Walk c c) (hr : r.IsCycle)
      (hro : r.length % 2 = 1) : q.length ≤ r.length := by
    rw [hqn]
    exact Nat.find_min' hex ⟨c, r, hr, hro, rfl⟩
  exact ⟨b, q, hq, hq.isChordless_of_minimal_odd hqo hmin, hqo, hmin a p hp hodd⟩

end SimpleGraph.Walk

namespace SimpleGraph.Walk
universe u
variable {V : Type u} {G : SimpleGraph V} {a b c : V}

/-- Two simple paths concatenate to a simple path when their only common
vertex is their common endpoint. -/
lemma IsPath.append_of_common_eq {p : G.Walk a b} {q : G.Walk b c}
    (hp : p.IsPath) (hq : q.IsPath)
    (h : ∀ x ∈ p.support, x ∈ q.support → x = b) :
    (p.append q).IsPath := by
  rw [isPath_def, support_append, List.nodup_append']
  refine ⟨hp.support_nodup, hq.support_nodup.tail, ?_⟩
  intro x hx hy
  have he := h x hx (List.mem_of_mem_tail hy)
  subst x
  have hb := hq.support_nodup
  cases q with
  | nil => simp at hy
  | cons h q => exact (List.nodup_cons.mp hb).1 hy

/-- Stop at the first vertex in a given set. The preceding vertices avoid
that set, including when the original walk is not simple. -/
lemma exists_first_intersection (p : G.Walk a b) (s : Set V) (hb : b ∈ s) :
    ∃ x ∈ s, ∃ q : G.Walk a x, ∃ r : G.Walk x b,
      p = q.append r ∧ ∀ y ∈ q.support, y ∈ s → y = x := by
  classical
  induction p with
  | nil => exact ⟨_, hb, .nil, .nil, rfl, by simp⟩
  | @cons a z b haz p ih =>
    by_cases ha : a ∈ s
    · exact ⟨a, ha, .nil, .cons haz p, rfl, by simp⟩
    · obtain ⟨x, hx, q, r, heq, hq⟩ := ih hb
      refine ⟨x, hx, .cons haz q, r, ?_, ?_⟩
      · rw [heq]; rfl
      · intro y hy hys
        rcases List.mem_cons.mp hy with rfl | hy
        · exact (ha hys).elim
        · exact hq y hy hys
end SimpleGraph.Walk

namespace GraphFormalization.TopologicalMinor
universe u v w
open _root_.SimpleGraph
variable {V : Type u} {W : Type v} {U : Type w}
variable {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph U}

namespace Model

/-- A branch vertex on a represented path is one of its endpoints. -/
lemma branch_mem_path_support_iff (M : Model H G) (d : H.Dart) (x : W) :
    M.branch x ∈ (M.path d).support ↔ x = d.fst ∨ x = d.snd := by
  classical
  constructor
  · intro hx
    by_cases ha : x = d.fst
    · exact Or.inl ha
    by_cases hb : x = d.snd
    · exact Or.inr hb
    exact (M.branch_avoids_internal d _
      ⟨hx, fun h => ha (M.branch.injective h),
        fun h => hb (M.branch.injective h)⟩ ⟨x, rfl⟩).elim
  · rintro (rfl | rfl)
    · exact (M.path d).start_mem_support
    · exact (M.path d).end_mem_support

/-- Different represented edges can meet only at common branch endpoints. -/
lemma common_vertex_is_endpoint (M : Model H G) {d e : H.Dart}
    (hne : d.edge ≠ e.edge) {x : V}
    (hd : x ∈ (M.path d).support) (he : x ∈ (M.path e).support) :
    (x = M.branch d.fst ∨ x = M.branch d.snd) ∧
      (x = M.branch e.fst ∨ x = M.branch e.snd) := by
  classical
  have hx : x ∈ Set.range M.branch := by
    by_contra hx
    have hnd : x ∈ internalVertexSet (M.path d) :=
      ⟨hd, fun h => hx ⟨_, h.symm⟩, fun h => hx ⟨_, h.symm⟩⟩
    have hne' : x ∈ internalVertexSet (M.path e) :=
      ⟨he, fun h => hx ⟨_, h.symm⟩, fun h => hx ⟨_, h.symm⟩⟩
    exact Set.disjoint_left.mp (M.internally_disjoint d e hne) hnd hne'
  obtain ⟨y, rfl⟩ := hx
  exact ⟨((M.branch_mem_path_support_iff d y).mp hd).imp
      (congrArg M.branch) (congrArg M.branch),
    ((M.branch_mem_path_support_iff e y).mp he).imp
      (congrArg M.branch) (congrArg M.branch)⟩

/-- Different represented edges have disjoint edge sets. -/
lemma edges_disjoint (M : Model H G) {d e : H.Dart} (hne : d.edge ≠ e.edge) :
    Disjoint {f | f ∈ (M.path d).edges} {f | f ∈ (M.path e).edges} := by
  apply Set.disjoint_left.mpr
  intro f hd he
  induction f using Sym2.inductionOn with
  | hf x y =>
    have hx := M.common_vertex_is_endpoint hne
      ((M.path d).fst_mem_support_of_mem_edges hd)
      ((M.path e).fst_mem_support_of_mem_edges he)
    have hy := M.common_vertex_is_endpoint hne
      ((M.path d).snd_mem_support_of_mem_edges hd)
      ((M.path e).snd_mem_support_of_mem_edges he)
    have hxy := ((M.path d).adj_of_mem_edges hd).ne
    have hdxy : s(x, y) = Sym2.map M.branch d.edge := by
      rcases hx.1 with rfl | rfl <;> rcases hy.1 with hy | hy
      · exact (hxy hy.symm).elim
      · rw [hy]; rfl
      · rw [hy]; exact Sym2.eq_swap
      · exact (hxy hy.symm).elim
    have hexy : s(x, y) = Sym2.map M.branch e.edge := by
      rcases hx.2 with rfl | rfl <;> rcases hy.2 with hy | hy
      · exact (hxy hy.symm).elim
      · rw [hy]; rfl
      · rw [hy]; exact Sym2.eq_swap
      · exact (hxy hy.symm).elim
    exact hne (Sym2.map.injective M.branch.injective (hdxy.symm.trans hexy))

/-- Replace each traversed edge by its represented path. -/
def liftWalk (M : Model H G) {a b : W} : H.Walk a b → G.Walk (M.branch a) (M.branch b)
  | .nil => .nil
  | .cons h p => (M.path ⟨(_, _), h⟩).append (M.liftWalk p)

@[simp] lemma liftWalk_nil (M : Model H G) (a : W) :
    M.liftWalk (.nil : H.Walk a a) = .nil := rfl

@[simp] lemma liftWalk_cons (M : Model H G) {a b c : W}
    (h : H.Adj a b) (p : H.Walk b c) :
    M.liftWalk (.cons h p) = (M.path ⟨(a, b), h⟩).append (M.liftWalk p) := rfl

@[simp] lemma liftWalk_append (M : Model H G) {a b c : W}
    (p : H.Walk a b) (q : H.Walk b c) :
    M.liftWalk (p.append q) = (M.liftWalk p).append (M.liftWalk q) := by
  induction p with
  | nil => rfl
  | cons h p ih => simp only [Walk.cons_append, liftWalk_cons, ih, Walk.append_assoc]

@[simp] lemma liftWalk_reverse (M : Model H G) {a b : W} (p : H.Walk a b) :
    M.liftWalk p.reverse = (M.liftWalk p).reverse := by
  induction p with
  | nil => rfl
  | @cons a b c h p ih =>
    rw [Walk.reverse_cons, M.liftWalk_append]
    simp only [liftWalk_cons, liftWalk_nil, Walk.append_nil, ih, Walk.reverse_append]
    congr 1
    exact M.path_reverse ⟨(a, b), h⟩

lemma branch_mem_support_liftWalk (M : Model H G) {a b x : W}
    (p : H.Walk a b) (hx : x ∈ p.support) : M.branch x ∈ (M.liftWalk p).support := by
  induction p with
  | nil => simpa using hx
  | cons h p ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (M.liftWalk (.cons h p)).start_mem_support
    · exact Walk.support_subset_support_append_right _ _ (ih hx)

lemma path_support_subset_liftWalk (M : Model H G) {a b : W}
    (p : H.Walk a b) {d : H.Dart} (hd : d ∈ p.darts) :
    (M.path d).support ⊆ (M.liftWalk p).support := by
  induction p with
  | nil => simp at hd
  | cons h p ih =>
    rcases List.mem_cons.mp hd with rfl | hd
    · exact Walk.support_subset_support_append_left _ _
    · exact fun _ hx => Walk.support_subset_support_append_right _ _ (ih hd hx)

/-- Every vertex of a lifted walk is either an old vertex, or an interior
vertex of one of the represented edges traversed by the walk. -/
lemma mem_support_liftWalk_iff (M : Model H G) {a b : W} (p : H.Walk a b) (x : V) :
    x ∈ (M.liftWalk p).support ↔
      (∃ y ∈ p.support, M.branch y = x) ∨
        ∃ d ∈ p.darts, x ∈ internalVertexSet (M.path d) := by
  classical
  constructor
  · induction p with
    | @nil a =>
      intro hx
      exact Or.inl ⟨a, by simp, (List.mem_singleton.mp hx).symm⟩
    | @cons a b c h p ih =>
      intro hx
      rcases (Walk.mem_support_append_iff _ _).mp hx with hx | hx
      · by_cases ha : x = M.branch a
        · exact Or.inl ⟨a, by simp, ha.symm⟩
        by_cases hb : x = M.branch b
        · exact Or.inl ⟨b, List.mem_cons_of_mem _ p.start_mem_support, hb.symm⟩
        exact Or.inr ⟨⟨(a, b), h⟩, by simp, hx, ha, hb⟩
      · rcases ih hx with ⟨y, hy, he⟩ | ⟨d, hd, he⟩
        · exact Or.inl ⟨y, List.mem_cons_of_mem _ hy, he⟩
        · exact Or.inr ⟨d, List.mem_cons_of_mem _ hd, he⟩
  · rintro (⟨y, hy, rfl⟩ | ⟨d, hd, hx⟩)
    · exact M.branch_mem_support_liftWalk p hy
    · exact M.path_support_subset_liftWalk p hd hx.1

@[simp] lemma branch_mem_support_liftWalk_iff (M : Model H G) {a b x : W}
    (p : H.Walk a b) : M.branch x ∈ (M.liftWalk p).support ↔ x ∈ p.support := by
  constructor
  · intro hx
    rcases (M.mem_support_liftWalk_iff p _).mp hx with ⟨y, hy, he⟩ | ⟨d, _, hd⟩
    · exact M.branch.injective he ▸ hy
    · exact (M.branch_avoids_internal d _ hd ⟨x, rfl⟩).elim
  · exact M.branch_mem_support_liftWalk p

/-- Edge replacement preserves simplicity. -/
lemma liftWalk_isPath (M : Model H G) {a b : W} {p : H.Walk a b}
    (hp : p.IsPath) : (M.liftWalk p).IsPath := by
  induction p with
  | nil => exact Walk.IsPath.nil
  | @cons a b c h p ih =>
    obtain ⟨hp, ha⟩ := (Walk.cons_isPath_iff h p).mp hp
    apply (M.path_isPath ⟨(a, b), h⟩).append_of_common_eq (ih hp)
    intro x hx hy
    rcases (M.mem_support_liftWalk_iff p x).mp hy with ⟨y, hyp, rfl⟩ | ⟨d, hd, hy⟩
    · rcases (M.branch_mem_path_support_iff ⟨(a, b), h⟩ y).mp hx with rfl | rfl
      · exact (ha hyp).elim
      · rfl
    · have hne : (⟨(a, b), h⟩ : H.Dart).edge ≠ d.edge := by
        intro he
        have hed : d.edge ∈ p.edges := List.mem_map.mpr ⟨d, hd, rfl⟩
        change s(a, b) = d.edge at he
        rw [← he] at hed
        exact ha (p.fst_mem_support_of_mem_edges hed)
      have hc := M.common_vertex_is_endpoint hne hx hy.1
      exact (hc.2.elim hy.2.1 hy.2.2).elim

/-- Substitution of represented paths composes subdivisions. -/
def comp (M : Model H G) (N : Model K H) : Model K G where
  branch := N.branch.trans M.branch
  path := fun d => M.liftWalk (N.path d)
  path_isPath := fun d => M.liftWalk_isPath (N.path_isPath d)
  path_reverse := by
    intro d
    change M.liftWalk (N.path d.symm) = (M.liftWalk (N.path d)).reverse
    exact (congrArg (fun p => M.liftWalk p) (N.path_reverse d)).trans
      (M.liftWalk_reverse (N.path d))
  branch_avoids_internal := by
    intro d x hx
    rintro ⟨y, rfl⟩
    have hz : N.branch y ∈ (N.path d).support :=
      (M.branch_mem_support_liftWalk_iff _).mp hx.1
    have hnd : N.branch y ∈ internalVertexSet (N.path d) :=
      ⟨hz, fun h => hx.2.1 (congrArg M.branch h),
        fun h => hx.2.2 (congrArg M.branch h)⟩
    exact N.branch_avoids_internal d _ hnd ⟨y, rfl⟩
  internally_disjoint := by
    intro d e hde
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases (M.mem_support_liftWalk_iff (N.path d) x).mp hx.1 with
      ⟨y, hyd, rfl⟩ | ⟨f, hfd, hxf⟩
    · have hye : y ∈ (N.path e).support :=
        (M.branch_mem_support_liftWalk_iff _).mp hy.1
      exact Set.disjoint_left.mp (N.internally_disjoint d e hde)
        ⟨hyd, fun h => hx.2.1 (congrArg M.branch h),
          fun h => hx.2.2 (congrArg M.branch h)⟩
        ⟨hye, fun h => hy.2.1 (congrArg M.branch h),
          fun h => hy.2.2 (congrArg M.branch h)⟩
    · rcases (M.mem_support_liftWalk_iff (N.path e) x).mp hy.1 with
        ⟨y, _, rfl⟩ | ⟨g, hge, hxg⟩
      · exact M.branch_avoids_internal f _ hxf ⟨y, rfl⟩
      · by_cases hfg : f.edge = g.edge
        · have hf : f.edge ∈ (N.path d).edges := List.mem_map.mpr ⟨f, hfd, rfl⟩
          have hg : g.edge ∈ (N.path e).edges := List.mem_map.mpr ⟨g, hge, rfl⟩
          exact Set.disjoint_left.mp (N.edges_disjoint hde) hf (hfg.symm ▸ hg)
        · exact Set.disjoint_left.mp (M.internally_disjoint f g hfg) hxf hxg
end Model

/-- Topological-minor containment is transitive, with the host graph first. -/
theorem HasTopologicalMinor.trans (hGH : HasTopologicalMinor G H)
    (hHK : HasTopologicalMinor H K) : HasTopologicalMinor G K := by
  obtain ⟨M⟩ := hGH
  obtain ⟨N⟩ := hHK
  exact ⟨M.comp N⟩
end GraphFormalization.TopologicalMinor

namespace GraphFormalization.TopologicalMinor.Model
universe u v w
open _root_.SimpleGraph
variable {V : Type u} {L : Type v} {R : Type w} {G : SimpleGraph V}

/-- Orient every bipartite edge from its left endpoint to its right endpoint.
Supplying each path once suffices: the reverse darts use reversed paths. -/
def ofBipartitePaths (b : L ⊕ R ↪ V)
    (p : ∀ i j, G.Walk (b (.inl i)) (b (.inr j)))
    (hp : ∀ i j, (p i j).IsPath)
    (ha : ∀ i j x, x ∈ internalVertexSet (p i j) → x ∉ Set.range b)
    (hd : ∀ i j k l, (i, j) ≠ (k, l) →
      Disjoint (internalVertexSet (p i j)) (internalVertexSet (p k l))) :
    Model (completeBipartiteGraph L R) G := by
  let q (x y : L ⊕ R) (h : (completeBipartiteGraph L R).Adj x y) :
      G.Walk (b x) (b y) := by
    rcases x with i | j <;> rcases y with k | l
    · exact (show False by simp [completeBipartiteGraph_adj] at h).elim
    · exact p i l
    · exact (p k j).reverse
    · exact (show False by simp [completeBipartiteGraph_adj] at h).elim
  refine {
    branch := b
    path := fun d => q d.fst d.snd d.adj
    path_isPath := ?_
    path_reverse := ?_
    branch_avoids_internal := ?_
    internally_disjoint := ?_ }
  · rintro ⟨⟨i | j, k | l⟩, h⟩
    · simp [completeBipartiteGraph_adj] at h
    · exact hp i l
    · exact (hp k j).reverse
    · simp [completeBipartiteGraph_adj] at h
  · rintro ⟨⟨i | j, k | l⟩, h⟩
    · simp [completeBipartiteGraph_adj] at h
    · rfl
    · exact (Walk.reverse_reverse _).symm
    · simp [completeBipartiteGraph_adj] at h
  · rintro ⟨⟨i | j, k | l⟩, h⟩ x hx
    · simp [completeBipartiteGraph_adj] at h
    · exact ha i l x hx
    · apply ha k j x
      change x ∈ internalVertexSet ((p k j).reverse) at hx
      rwa [internalVertexSet_reverse] at hx
    · simp [completeBipartiteGraph_adj] at h
  · rintro ⟨⟨i | j, k | l⟩, h⟩ ⟨⟨m | n, r | s⟩, h'⟩ hne <;>
      try simp [completeBipartiteGraph_adj] at h h'
    · apply hd i l m s
      intro he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact hne rfl
    · change Disjoint (internalVertexSet (p i l)) (internalVertexSet ((p r n).reverse))
      rw [internalVertexSet_reverse]
      apply hd i l r n
      intro he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact hne Sym2.eq_swap
    · change Disjoint (internalVertexSet ((p k j).reverse)) (internalVertexSet (p m s))
      rw [internalVertexSet_reverse]
      apply hd k j m s
      intro he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact hne Sym2.eq_swap
    · change Disjoint (internalVertexSet ((p k j).reverse)) (internalVertexSet ((p r n).reverse))
      rw [internalVertexSet_reverse, internalVertexSet_reverse]
      apply hd k j r n
      intro he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact hne rfl
end GraphFormalization.TopologicalMinor.Model

namespace GraphFormalization.CycleBridge.Cycle.Bridge
universe u
open _root_.SimpleGraph
open TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} {C : Cycle G}

/-- A subdivision of a three-leaf star contained in one bridge. Its center
is outside the cycle, and its arms meet only at the center. -/
structure Tripod (B : C.Bridge) (a : Fin 3 ↪ V) where
  center : V
  center_mem : center ∈ B.interior
  arm : ∀ i, G.Walk center (a i)
  arm_isPath : ∀ i, (arm i).IsPath
  support_mem : ∀ i x, x ∈ (arm i).support → x ≠ a i → x ∈ B.interior
  common_eq_center : ∀ i j, i ≠ j →
    ∀ x ∈ (arm i).support, x ∈ (arm j).support → x = center

namespace Tripod
variable {B D : C.Bridge} {a : Fin 3 ↪ V}

lemma center_not_on_cycle (T : B.Tripod a) : T.center ∉ C.vertices :=
  B.interior_not_on_cycle T.center_mem

/-- Every internal vertex of a tripod arm belongs to the interior of
the bridge containing the tripod. -/
lemma mem_interior_of_mem_internalVertexSet_arm
    (T : B.Tripod a) (i : Fin 3) {x : V}
    (hx : x ∈ internalVertexSet (T.arm i)) :
    x ∈ B.interior :=
  T.support_mem i x hx.1 hx.2.2

/-- An arm meets the cycle only at its designated attachment. -/
lemma eq_attachment_of_on_cycle (T : B.Tripod a) {i : Fin 3} {x : V}
    (hx : x ∈ (T.arm i).support) (hc : x ∈ C.vertices) : x = a i := by
  classical
  by_contra hne
  exact B.interior_not_on_cycle (T.support_mem i x hx hne) hc

/-- Arms in different bridges can meet only at their attachments. -/
lemma common_vertex_is_attachment (T : B.Tripod a) (S : D.Tripod a)
    (hBD : B ≠ D) {i j : Fin 3} {x : V}
    (hx : x ∈ (T.arm i).support) (hy : x ∈ (S.arm j).support)
    (ha : ∀ k, a k ∈ C.vertices) : x = a i ∧ x = a j := by
  classical
  have hc : x ∈ C.vertices := by
    by_contra hc
    exact Set.disjoint_left.mp (interiors_disjoint hBD)
      (T.support_mem i x hx (fun h => hc (h.symm ▸ ha i)))
      (S.support_mem j x hy (fun h => hc (h.symm ▸ ha j)))
  exact ⟨T.eq_attachment_of_on_cycle hx hc, S.eq_attachment_of_on_cycle hy hc⟩
end Tripod

/-- Three distinct attachments belong to a component bridge, never a chord. -/
lemma exists_component_of_three_attachments (B : C.Bridge) (a : Fin 3 ↪ V)
    (ha : ∀ i, a i ∈ B.attachments) :
    ∃ c : C.outsideGraph.ConnectedComponent, B = .inr c := by
  cases B with
  | inr c => exact ⟨c, rfl⟩
  | inl e =>
    have h01 : a 0 ≠ a 1 := fun h => (by decide : (0 : Fin 3) ≠ 1) (a.injective h)
    have he : e.val = s(a 0, a 1) := (Sym2.mem_and_mem_iff h01).mp ⟨ha 0, ha 1⟩
    have h2 : a 2 ∈ s(a 0, a 1) := he ▸ ha 2
    rcases Sym2.mem_iff.mp h2 with h | h
    · exact (show (2 : Fin 3) ≠ 0 by decide) (a.injective h) |>.elim
    · exact (show (2 : Fin 3) ≠ 1 by decide) (a.injective h) |>.elim

/-- Construct a tripod from three attachments. First join two attachments.
Join the third to an interior point of that route through the component,
and stop at the first intersection. Splitting the first route there gives
three simple arms with precisely one common vertex. -/
theorem exists_tripod (B : C.Bridge) (a : Fin 3 ↪ V)
    (ha : ∀ i, a i ∈ B.attachments) : Nonempty (B.Tripod a) := by
  classical
  obtain ⟨c, rfl⟩ := B.exists_component_of_three_attachments a ha
  let B : C.Bridge := .inr c
  have haC (i : Fin 3) : a i ∈ C.vertices := B.attachments_subset (ha i)
  have h01 : a 0 ≠ a 1 := fun h =>
    (by decide : (0 : Fin 3) ≠ 1) (a.injective h)
  let P := B.route (ha 0) (ha 1) h01
  have h2P : a 2 ∉ P.walk.support := by
    intro h
    rcases (P.on_cycle_iff_endpoint h).mp (haC 2) with h | h
    · exact (show (2 : Fin 3) ≠ 0 by decide) (a.injective h)
    · exact (show (2 : Fin 3) ≠ 1 by decide) (a.injective h)
  have hnon : ¬P.walk.Nil := Walk.not_nil_of_ne h01
  let d := P.walk.firstDart hnon
  have hd : d.edge ∈ P.walk.edges :=
    List.mem_map.mpr ⟨d, P.walk.firstDart_mem_darts hnon, rfl⟩
  have he : d.edge ∈ B.edges := P.edges_subset _ hd
  obtain ⟨_, y, hyEdge, hyI⟩ := he
  have hyP : y ∈ P.walk.support :=
    Walk.mem_support_of_mem_edges hd hyEdge
  obtain ⟨_, v, hvI, hav⟩ := ha 2
  obtain ⟨q, hq⟩ := B.exists_interior_walk hvI hyI
  let w : G.Walk (a 2) y := hav.toWalk.append q
  have hw (x : V) (hx : x ∈ w.support) :
      x = a 2 ∨ x ∈ B.interior := by
    rcases (Walk.mem_support_append_iff _ _).mp hx with hx | hx
    · have hx' : x = a 2 ∨ x = v := by
        simpa [SimpleGraph.Adj.toWalk] using hx
      rcases hx' with h | rfl
      · exact Or.inl h
      · exact Or.inr hvI
    · exact Or.inr (hq x hx)

  obtain ⟨x, hxP, t, u, hwtu, hfirst⟩ :=
    w.toPath.val.exists_first_intersection {x | x ∈ P.walk.support}
      (show y ∈ P.walk.support from hyP)

  have htpath : t.IsPath :=
    Walk.IsPath.of_append_left (hwtu ▸ w.toPath.property)

  have htSupport : t.support ⊆ w.support := by
    intro z hz
    apply Walk.support_toPath_subset w
    rw [hwtu]
    exact (Walk.mem_support_append_iff t u).2 (Or.inl hz)

  have hxI : x ∈ B.interior := by
    rcases hw x (htSupport t.end_mem_support) with h | h
    · exact (h2P (h ▸ hxP)).elim
    · exact h

  obtain ⟨r, s, hP⟩ := (Walk.mem_support_iff_exists_append).mp hxP
  have hrs : (r.append s).IsPath := hP ▸ P.isPath

  have hrP : r.support ⊆ P.walk.support := by
    rw [hP]
    exact Walk.support_subset_support_append_left _ _

  have hsP : s.support ⊆ P.walk.support := by
    rw [hP]
    exact Walk.support_subset_support_append_right _ _

  have hrmem {z : V} (hz : z ∈ r.support)
      (hne : z ≠ a 0) : z ∈ B.interior := by
    have hn1 : z ≠ a 1 := by
      intro h
      have hax : a 1 ≠ x :=
        fun h => B.interior_not_on_cycle hxI (h ▸ haC 1)
      exact hrs.ne_of_mem_support_of_append hax hz s.end_mem_support h
    exact P.internal_mem z (hrP hz) hne hn1

  have hsmem {z : V} (hz : z ∈ s.support)
      (hne : z ≠ a 1) : z ∈ B.interior := by
    have hn0 : z ≠ a 0 := by
      intro h
      have hax : a 0 ≠ x :=
        fun h => B.interior_not_on_cycle hxI (h ▸ haC 0)
      exact hrs.ne_of_mem_support_of_append
        hax r.start_mem_support (h ▸ hz) rfl
    exact P.internal_mem z (hsP hz) hn0 hne

  have htmem {z : V} (hz : z ∈ t.support)
      (hne : z ≠ a 2) : z ∈ B.interior :=
    (hw z (htSupport hz)).resolve_left hne

  have hrsmeet {z : V} (hr : z ∈ r.support)
      (hs : z ∈ s.support) : z = x := by
    by_contra hne
    exact hrs.ne_of_mem_support_of_append hne hr hs rfl

  have hrtmeet {z : V} (hr : z ∈ r.support)
      (ht : z ∈ t.support) : z = x :=
    hfirst z ht (hrP hr)

  have hstmeet {z : V} (hs : z ∈ s.support)
      (ht : z ∈ t.support) : z = x :=
    hfirst z ht (hsP hs)

  refine ⟨{
    center := x
    center_mem := hxI
    arm :=
      Fin.cases r.reverse
        (Fin.cases s (Fin.cases t.reverse (fun i => i.elim0)))
    arm_isPath := ?_
    support_mem := ?_
    common_eq_center := ?_
  }⟩

  · intro i
    fin_cases i
    · exact hrs.of_append_left.reverse
    · exact hrs.of_append_right
    · exact htpath.reverse

  · intro i z hz hne
    fin_cases i
    · change z ∈ r.reverse.support at hz
      exact hrmem
        (by
          simpa only [Walk.support_reverse, List.mem_reverse] using hz)
        hne
    · exact hsmem hz hne
    · change z ∈ t.reverse.support at hz
      exact htmem
        (by
          simpa only [Walk.support_reverse, List.mem_reverse] using hz)
        hne

  · intro i j hij z hi hj
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · change z ∈ r.reverse.support at hi
      exact hrsmeet
        (by
          simpa only [Walk.support_reverse, List.mem_reverse] using hi)
        hj
    · change z ∈ r.reverse.support at hi
      change z ∈ t.reverse.support at hj
      exact hrtmeet
        (by
          simpa only [Walk.support_reverse, List.mem_reverse] using hi)
        (by
          simpa only [Walk.support_reverse, List.mem_reverse] using hj)
    · change z ∈ r.reverse.support at hj
      exact hrsmeet
        (by
          simpa only [Walk.support_reverse, List.mem_reverse] using hj)
        hi
    · exact (hij rfl).elim
    · change z ∈ t.reverse.support at hj
      exact hstmeet hi
        (by
          simpa only [Walk.support_reverse, List.mem_reverse] using hj)
    · change z ∈ r.reverse.support at hj
      change z ∈ t.reverse.support at hi
      exact hrtmeet
        (by
          simpa only [Walk.support_reverse, List.mem_reverse] using hj)
        (by
          simpa only [Walk.support_reverse, List.mem_reverse] using hi)
    · change z ∈ t.reverse.support at hi
      exact hstmeet hj
        (by
          simpa only [Walk.support_reverse, List.mem_reverse] using hi)
    · exact (hij rfl).elim
end GraphFormalization.CycleBridge.Cycle.Bridge

namespace GraphFormalization.CycleBridge.Cycle.Bridge
universe u
open _root_.SimpleGraph
variable {V : Type u} {G : SimpleGraph V} {C : Cycle G}

/-- An attachment can be joined to any interior vertex by a simple path
whose other vertices lie in the bridge interior. -/
lemma exists_attachment_interior_path (B : C.Bridge) {x y : V}
    (hx : x ∈ B.attachments) (hy : y ∈ B.interior) :
    ∃ p : G.Walk x y, p.IsPath ∧
      ∀ z ∈ p.support, z ≠ x → z ∈ B.interior := by
  classical
  cases B with
  | inl e => exact hy.elim
  | inr c =>
    obtain ⟨_, v, hv, hxv⟩ := hx
    obtain ⟨q, hq⟩ :=
      exists_interior_walk (.inr c : C.Bridge) hv hy
    let p : G.Walk x y := .cons hxv q
    refine ⟨p.toPath.val, p.toPath.property, ?_⟩
    intro z hz hzx
    have hz' : z ∈ p.support :=
      Walk.support_toPath_subset p hz
    have hzq : z ∈ q.support :=
      (List.mem_cons.mp hz').resolve_left hzx
    exact hq z hzq

namespace Tripod
variable {B : C.Bridge} {a : Fin 3 ↪ V}

/-- Attach a fourth terminal to an existing tripod at its first intersection.
Splitting the arm met there gives the two possible four-terminal tree
shapes: the intersection is either the old center or a new branch point.
The new path meets every old arm only at that intersection. -/
theorem exists_extension_at_arm (T : B.Tripod a)
    (ha : ∀ i, a i ∈ B.attachments) {x : V}
    (hx : x ∈ B.attachments) (hxa : x ∉ Set.range a) :
    ∃ i : Fin 3, ∃ z ∈ B.interior,
      ∃ q : G.Walk x z, ∃ r : G.Walk T.center z, ∃ s : G.Walk z (a i),
        T.arm i = r.append s ∧ q.IsPath ∧ r.IsPath ∧ s.IsPath ∧
        (∀ y ∈ q.support, y ≠ x → y ∈ B.interior) ∧
        (∀ j y, y ∈ q.support → y ∈ (T.arm j).support → y = z) ∧
        (∀ y ∈ r.support, y ∈ s.support → y = z) ∧
        (z = T.center ∨ z ∈ TopologicalMinor.internalVertexSet (T.arm i)) := by
  classical
  let U : Set V := {y | ∃ i, y ∈ (T.arm i).support}
  have hcU : T.center ∈ U := ⟨0, (T.arm 0).start_mem_support⟩
  have hxU : x ∉ U := by
    rintro ⟨i, hi⟩
    exact hxa ⟨i, (T.eq_attachment_of_on_cycle hi (B.attachments_subset hx)).symm⟩
  obtain ⟨p, hp, hpI⟩ := B.exists_attachment_interior_path hx T.center_mem
  obtain ⟨z, hzU, q, t, hpqt, hfirst⟩ := p.exists_first_intersection U hcU
  have hq : q.IsPath := Walk.IsPath.of_append_left (hpqt ▸ hp)
  have hqSupport : q.support ⊆ p.support := by
    rw [hpqt]
    exact Walk.support_subset_support_append_left _ _
  have hqI : ∀ y ∈ q.support, y ≠ x → y ∈ B.interior :=
    fun y hy hne => hpI y (hqSupport hy) hne
  have hzI : z ∈ B.interior :=
    hqI z q.end_mem_support (fun he => hxU (he ▸ hzU))
  obtain ⟨i, hi⟩ := hzU
  obtain ⟨r, s, hrs⟩ := Walk.mem_support_iff_exists_append.mp hi
  have hpath : (r.append s).IsPath := hrs ▸ T.arm_isPath i
  refine ⟨i, z, hzI, q, r, s, hrs, hq, hpath.of_append_left,
    hpath.of_append_right, hqI, ?_, ?_, ?_⟩
  · intro j y hy hyj
    exact hfirst y hy ⟨j, hyj⟩
  · intro y hyr hys
    by_contra hne
    exact hpath.ne_of_mem_support_of_append hne hyr hys rfl
  · by_cases he : z = T.center
    · exact Or.inl he
    · exact Or.inr ⟨hi, he,
        fun hz => B.interior_not_on_cycle hzI (hz.symm ▸ B.attachments_subset (ha i))⟩

end Tripod
end GraphFormalization.CycleBridge.Cycle.Bridge

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- Three distinct bridges attached to the same three cycle vertices
contain a subdivision of `K₃,₃`. The branch vertices on one side are the
three tripod centers; those on the other side are the three attachments. -/
theorem hasTopologicalMinor_K33_of_three_bridges
    (B : Fin 3 ↪ C.Bridge) (a : Fin 3 ↪ V)
    (ha : ∀ i j, a j ∈ (B i).attachments) : HasTopologicalMinor G K33 := by
  classical
  let T (i : Fin 3) : (B i).Tripod a := Classical.choice ((B i).exists_tripod a (ha i))
  have haC (j : Fin 3) : a j ∈ C.vertices := (B 0).attachments_subset (ha 0 j)
  have hc (i : Fin 3) : (T i).center ∉ C.vertices := (T i).center_not_on_cycle
  have hcInj : Function.Injective (fun i => (T i).center) := by
    intro i j h
    change (T i).center = (T j).center at h
    apply B.injective
    exact Bridge.eq_of_common_interior (T i).center_mem (h.symm ▸ (T j).center_mem)
  let b : Fin 3 ⊕ Fin 3 ↪ V :=
    { toFun := Sum.elim (fun i => (T i).center) a
      inj' := by
        rintro (i | i) (j | j) h
        · exact congrArg Sum.inl (hcInj h)
        · change (T i).center = a j at h
          exact (hc i (h.symm ▸ haC j)).elim
        · change a i = (T j).center at h
          exact (hc j (h ▸ haC i)).elim
        · exact congrArg Sum.inr (a.injective h) }
  have havoid (i j : Fin 3) {x : V}
      (hx : x ∈ internalVertexSet ((T i).arm j)) : x ∉ Set.range b := by
    have hxI := (T i).support_mem j x hx.1 hx.2.2
    rintro ⟨k | k, h⟩
    · by_cases hik : i = k
      · subst k; exact hx.2.1 h.symm
      · have hBI : B i ≠ B k := fun h => hik (B.injective h)
        exact Set.disjoint_left.mp (Bridge.interiors_disjoint hBI) hxI
          (h ▸ (T k).center_mem)
    · exact (B i).interior_not_on_cycle hxI (h ▸ haC k)
  have hdisj (i j k l : Fin 3) (hne : (i, j) ≠ (k, l)) :
      Disjoint (internalVertexSet ((T i).arm j))
        (internalVertexSet ((T k).arm l)) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    by_cases hik : i = k
    · subst k
      have hjl : j ≠ l := fun h => hne (by rw [h])
      exact hx.2.1 ((T i).common_eq_center j l hjl x hx.1 hy.1)
    · exact Set.disjoint_left.mp (Bridge.interiors_disjoint
        (fun h => hik (B.injective h)))
        ((T i).support_mem j x hx.1 hx.2.2)
        ((T k).support_mem l x hy.1 hy.2.2)
  exact ⟨Model.ofBipartitePaths b (fun i j => (T i).arm j)
    (fun i j => (T i).arm_isPath j) (fun i j _ hx => havoid i j hx) hdisj⟩
end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- The forward arc between two ordered positions, without passing through
the closing occurrence of the base vertex. -/
def forwardArc (i j : Fin C.walk.length) (hij : i ≤ j) :
    G.Walk (C.vertexAt i) (C.vertexAt j) :=
  ((C.walk.take j).drop i).copy
    (by rw [Walk.take_getVert, Nat.min_eq_right hij]; rfl) rfl

lemma forwardArc_isPath (i j : Fin C.walk.length) (hij : i ≤ j) :
    (C.forwardArc i j hij).IsPath := by
  apply (Walk.isPath_copy _ _ _).mpr
  have hdrop : ¬ (C.walk.drop j).Nil := by
    rw [Walk.not_nil_iff_lt_length, Walk.drop_length]
    exact Nat.sub_pos_of_lt j.isLt
  have htake : (C.walk.take j).IsPath := by
    apply Walk.IsCycle.isPath_of_append_left hdrop
    simpa only [Walk.append_take_drop_eq] using C.isCycle
  exact Walk.isPath_of_isSubwalk
    (Walk.isSubwalk_drop (C.walk.take j) i) htake

/-- The vertices of a forward arc have indices in the corresponding
closed interval. -/
lemma mem_forwardArc_support {i j : Fin C.walk.length} (hij : i ≤ j)
    {x : V} (hx : x ∈ (C.forwardArc i j hij).support) :
    ∃ k : Fin C.walk.length, i ≤ k ∧ k ≤ j ∧ C.vertexAt k = x := by
  obtain ⟨n, hn, _⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  let k : Fin C.walk.length := ⟨min j.val (i.val + n), lt_of_le_of_lt (Nat.min_le_left ..) j.isLt⟩
  refine ⟨k, ?_, ?_, ?_⟩
  · change i.val ≤ min j.val (i.val + n)
    exact Nat.le_min.mpr ⟨hij, Nat.le_add_right ..⟩
  · exact Nat.min_le_left ..
  · change C.walk.getVert (min j.val (i.val + n)) = x
    have hc := Walk.getVert_copy ((C.walk.take j).drop i) n
      (show (C.walk.take j).getVert i = C.vertexAt i by
        rw [Walk.take_getVert, Nat.min_eq_right hij]; rfl)
      (rfl : C.walk.getVert j = C.vertexAt j)
    exact ((hc.trans (Walk.drop_getVert _ i n)).trans
      (Walk.take_getVert _ j (i.val + n))).symm.trans hn

lemma internal_forwardArc {i j : Fin C.walk.length} (hij : i ≤ j)
    {x : V} (hx : x ∈ internalVertexSet (C.forwardArc i j hij)) :
    ∃ k : Fin C.walk.length, i < k ∧ k < j ∧ C.vertexAt k = x := by
  obtain ⟨k, hik, hkj, hk⟩ := C.mem_forwardArc_support hij hx.1
  refine ⟨k, lt_of_le_of_ne hik ?_, lt_of_le_of_ne hkj ?_, hk⟩
  · intro h; subst k; exact hx.2.1 hk.symm
  · intro h; subst k; exact hx.2.2 hk.symm

private lemma mem_drop_support {i : Fin C.walk.length} {x : V}
    (hx : x ∈ (C.walk.drop i).support) :
    ∃ k : ℕ, i.val ≤ k ∧ k ≤ C.walk.length ∧ C.walk.getVert k = x := by
  obtain ⟨n, hn, hlen⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  refine ⟨i.val + n, Nat.le_add_right .., ?_, ?_⟩
  · rw [Walk.drop_length] at hlen
    have := i.isLt
    omega
  · simpa only [Walk.drop_getVert] using hn

private lemma mem_take_support {j : Fin C.walk.length} {x : V}
    (hx : x ∈ (C.walk.take j).support) :
    ∃ k : Fin C.walk.length, k ≤ j ∧ C.vertexAt k = x := by
  obtain ⟨n, hn, _⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  refine ⟨⟨min j.val n, lt_of_le_of_lt (Nat.min_le_left ..) j.isLt⟩,
    Nat.min_le_left .., ?_⟩
  change C.walk.getVert (min j.val n) = x
  simpa only [Walk.take_getVert] using hn

/-- The remaining arc goes through the base vertex. Its endpoints occur
in the reverse linear order. -/
def wrapArc (i j : Fin C.walk.length) : G.Walk (C.vertexAt i) (C.vertexAt j) :=
  (C.walk.drop i).append (C.walk.take j)

lemma wrapArc_isPath {i j : Fin C.walk.length} (hji : j < i) :
    (C.wrapArc i j).IsPath := by
  have hji' : j.val < i.val := hji
  have hi : 0 < i.val := by omega
  have htake_i : ¬ (C.walk.take i).Nil := by
    rw [Walk.not_nil_iff_lt_length, Walk.take_length,
      Nat.min_eq_left (Nat.le_of_lt i.isLt)]
    exact hi
  have hdrop_j : ¬ (C.walk.drop j).Nil := by
    rw [Walk.not_nil_iff_lt_length, Walk.drop_length]
    exact Nat.sub_pos_of_lt j.isLt
  have hcycle_i :
      ((C.walk.take i).append (C.walk.drop i)).IsCycle := by
    simpa only [Walk.append_take_drop_eq] using C.isCycle
  have hcycle_j :
      ((C.walk.take j).append (C.walk.drop j)).IsCycle := by
    simpa only [Walk.append_take_drop_eq] using C.isCycle
  have hdropPath : (C.walk.drop i).IsPath :=
    Walk.IsCycle.isPath_of_append_right htake_i hcycle_i
  have htakePath : (C.walk.take j).IsPath :=
    Walk.IsCycle.isPath_of_append_left hdrop_j hcycle_j
  refine hdropPath.append_of_common_eq htakePath ?_
  intro x hx hy
  obtain ⟨k, hik, hklen, hk⟩ := C.mem_drop_support hx
  obtain ⟨l, hlj, hl⟩ := C.mem_take_support hy
  by_cases hkl : k = C.walk.length
  · simpa only [hkl, Walk.getVert_length] using hk.symm
  · have hklt : k < C.walk.length := lt_of_le_of_ne hklen hkl
    have heq : (⟨k, hklt⟩ : Fin C.walk.length) = l :=
      C.vertexAt.injective (hk.trans hl.symm)
    have hval := congrArg Fin.val heq
    change k = l.val at hval
    change l.val ≤ j.val at hlj
    omega

lemma mem_wrapArc_support {i j : Fin C.walk.length} {x : V}
    (hx : x ∈ (C.wrapArc i j).support) :
    ∃ k : Fin C.walk.length, (i ≤ k ∨ k ≤ j) ∧ C.vertexAt k = x := by
  rcases (Walk.mem_support_append_iff _ _).mp hx with hx | hx
  · obtain ⟨k, hik, hklen, hk⟩ := C.mem_drop_support hx
    by_cases hkl : k = C.walk.length
    · have hlen := C.isCycle.three_le_length
      refine ⟨⟨0, by omega⟩, Or.inr (Nat.zero_le _), ?_⟩
      change C.walk.getVert 0 = x
      simpa only [Walk.getVert_zero, hkl, Walk.getVert_length] using hk
    · exact ⟨⟨k, lt_of_le_of_ne hklen hkl⟩, Or.inl hik, hk⟩
  · obtain ⟨k, hkj, hk⟩ := C.mem_take_support hx
    exact ⟨k, Or.inr hkj, hk⟩

lemma internal_wrapArc {i j : Fin C.walk.length} {x : V}
    (hx : x ∈ internalVertexSet (C.wrapArc i j)) :
    ∃ k : Fin C.walk.length, (i < k ∨ k < j) ∧ C.vertexAt k = x := by
  obtain ⟨k, hik | hkj, hk⟩ := C.mem_wrapArc_support hx.1
  · refine ⟨k, Or.inl (lt_of_le_of_ne hik ?_), hk⟩
    intro h; subst k; exact hx.2.1 hk.symm
  · refine ⟨k, Or.inr (lt_of_le_of_ne hkj ?_), hk⟩
    intro h; subst k; exact hx.2.2 hk.symm
end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- The open cyclic interval immediately after one marked vertex. -/
def Gap {n : ℕ} (f : Fin n ↪o Fin C.walk.length) (s : Fin n)
    (k : Fin C.walk.length) : Prop :=
  if hs : s.val + 1 < n then f s < k ∧ k < f ⟨s.val + 1, hs⟩
  else f s < k ∨ k < f ⟨0, lt_of_le_of_lt (Nat.zero_le s.val) s.isLt⟩

lemma gap_avoids_marked {n : ℕ} (f : Fin n ↪o Fin C.walk.length)
    (s j : Fin n) {k : Fin C.walk.length} (hk : C.Gap f s k) : k ≠ f j := by
  intro he
  subst k
  unfold Gap at hk
  split_ifs at hk with hs
  · have hsj : s < j := f.lt_iff_lt.mp hk.1
    have hjs : j < (⟨s.val + 1, hs⟩ : Fin n) := f.lt_iff_lt.mp hk.2
    change s.val < j.val at hsj
    change j.val < s.val + 1 at hjs
    omega
  · rcases hk with hk | hk
    · have hsj : s < j := f.lt_iff_lt.mp hk
      change s.val < j.val at hsj
      have := j.isLt
      omega
    · have hj0 := f.lt_iff_lt.mp hk
      change j.val < 0 at hj0
      omega

lemma gap_disjoint {n : ℕ}
    (f : Fin n ↪o Fin C.walk.length)
    {s t : Fin n} (hst : s ≠ t) {k : Fin C.walk.length}
    (hs : C.Gap f s k) (ht : C.Gap f t k) : False := by
  suffices aux :
      ∀ s t : Fin n, s < t →
        C.Gap f s k → C.Gap f t k → False by
    rcases lt_or_gt_of_ne hst with h | h
    · exact aux s t h hs ht
    · exact aux t s h ht hs
  intro s t hst hs ht
  have hsucc : s.val + 1 < n := by
    have := t.isLt
    change s.val < t.val at hst
    omega
  have hst' : (⟨s.val + 1, hsucc⟩ : Fin n) ≤ t := by
    change s.val + 1 ≤ t.val
    exact hst
  have hmon := f.monotone hst'
  simp [Gap, hsucc] at hs
  unfold Gap at ht
  split_ifs at ht with ht'
  · exact
      (not_lt_of_ge
        (le_trans (le_of_lt hs.2) hmon)) ht.1
  · rcases ht with ht | ht
    · exact
        (not_lt_of_ge
          (le_trans (le_of_lt hs.2) hmon)) ht
    · have hzero := f.monotone
        (show
          (⟨0, lt_of_le_of_lt (Nat.zero_le t.val) t.isLt⟩ : Fin n) ≤ s
          from Nat.zero_le _)
      exact
        (not_lt_of_ge
          (le_trans (le_of_lt ht) hzero)) hs.1

/-- Three bridge paths with alternating opposite endpoints on a cycle give
a subdivision of `K₃,₃`. The six cycle arcs provide six edges; the three
bridge routes provide the remaining matching. -/
theorem hasTopologicalMinor_K33_of_three_alternating_routes
    (f : Fin 6 ↪o Fin C.walk.length) (B : Fin 3 ↪ C.Bridge)
    (h0 : C.vertexAt (f 0) ∈ (B 0).attachments)
    (h3 : C.vertexAt (f 3) ∈ (B 0).attachments)
    (h2 : C.vertexAt (f 2) ∈ (B 1).attachments)
    (h5 : C.vertexAt (f 5) ∈ (B 1).attachments)
    (h4 : C.vertexAt (f 4) ∈ (B 2).attachments)
    (h1 : C.vertexAt (f 1) ∈ (B 2).attachments) : HasTopologicalMinor G K33 := by
  classical
  let a : Fin 6 ↪ V := f.toEmbedding.trans C.vertexAt
  have hne (i j : Fin 6) (hij : i ≠ j) : a i ≠ a j := fun h => hij (a.injective h)
  let P := (B 0).route h0 h3 (hne 0 3 (by decide))
  let Q := (B 1).route h2 h5 (hne 2 5 (by decide))
  let R := (B 2).route h4 h1 (hne 4 1 (by decide))
  let A01 := C.forwardArc (f 0) (f 1) (f.monotone (by decide))
  let A12 := C.forwardArc (f 1) (f 2) (f.monotone (by decide))
  let A23 := C.forwardArc (f 2) (f 3) (f.monotone (by decide))
  let A34 := C.forwardArc (f 3) (f 4) (f.monotone (by decide))
  let A45 := C.forwardArc (f 4) (f 5) (f.monotone (by decide))
  let A50 := C.wrapArc (f 5) (f 0)
  let ix : Fin 3 ⊕ Fin 3 ↪ Fin 6 :=
    { toFun := Sum.elim ![0, 2, 4] ![3, 5, 1]
      inj' := by decide }
  let b := ix.trans a
  let p : ∀ i j : Fin 3, G.Walk (b (.inl i)) (b (.inr j)) :=
    Fin.cases
      (Fin.cases P.walk (Fin.cases A50.reverse (Fin.cases A01 (fun i => i.elim0))))
      (Fin.cases
        (Fin.cases A23 (Fin.cases Q.walk (Fin.cases A12.reverse (fun i => i.elim0))))
        (Fin.cases
          (Fin.cases A34.reverse (Fin.cases A45 (Fin.cases R.walk (fun i => i.elim0))))
          (fun i => i.elim0)))
  let sector : Fin 3 → Fin 3 → Fin 6 := ![![0, 5, 0], ![2, 0, 1], ![3, 4, 0]]
  have hsector {i j k l : Fin 3} (hij : i ≠ j) (hkl : k ≠ l)
      (h : (i, j) ≠ (k, l)) : sector i j ≠ sector k l := by
    revert hij hkl h
    exact (by decide : ∀ i j k l : Fin 3, i ≠ j → k ≠ l → (i, j) ≠ (k, l) →
      (![![0, 5, 0], ![2, 0, 1], ![3, 4, 0]] : Fin 3 → Fin 3 → Fin 6) i j ≠
        (![![0, 5, 0], ![2, 0, 1], ![3, 4, 0]] : Fin 3 → Fin 3 → Fin 6) k l) i j k l
  have hp (i j : Fin 3) : (p i j).IsPath := by
    fin_cases i <;> fin_cases j
    · exact P.isPath
    · exact (C.wrapArc_isPath (f.strictMono (by decide))).reverse
    · exact C.forwardArc_isPath (f 0) (f 1) (f.monotone (by decide))
    · exact C.forwardArc_isPath (f 2) (f 3) (f.monotone (by decide))
    · exact Q.isPath
    · exact (C.forwardArc_isPath (f 1) (f 2) (f.monotone (by decide))).reverse
    · exact (C.forwardArc_isPath (f 3) (f 4) (f.monotone (by decide))).reverse
    · exact C.forwardArc_isPath (f 4) (f 5) (f.monotone (by decide))
    · exact R.isPath
  have hloc (i j : Fin 3) {x : V} (hx : x ∈ internalVertexSet (p i j)) :
      if i = j then x ∈ (B i).interior else
        ∃ k, C.Gap f (sector i j) k ∧ C.vertexAt k = x := by
    fin_cases i <;> fin_cases j <;> simp only [↓reduceIte]
    · exact P.internal_mem x hx.1 hx.2.1 hx.2.2
    · change x ∈ internalVertexSet A50.reverse at hx
      rw [internalVertexSet_reverse] at hx
      obtain ⟨k, hk, he⟩ := C.internal_wrapArc hx
      exact ⟨k, hk, he⟩
    · change x ∈ internalVertexSet A01 at hx
      obtain ⟨k, h0k, hk1, he⟩ := C.internal_forwardArc _ hx
      exact ⟨k, ⟨h0k, hk1⟩, he⟩
    · change x ∈ internalVertexSet A23 at hx
      obtain ⟨k, h2k, hk3, he⟩ := C.internal_forwardArc _ hx
      exact ⟨k, ⟨h2k, hk3⟩, he⟩
    · exact Q.internal_mem x hx.1 hx.2.1 hx.2.2
    · change x ∈ internalVertexSet A12.reverse at hx
      rw [internalVertexSet_reverse] at hx
      obtain ⟨k, h1k, hk2, he⟩ := C.internal_forwardArc _ hx
      exact ⟨k, ⟨h1k, hk2⟩, he⟩
    · change x ∈ internalVertexSet A34.reverse at hx
      rw [internalVertexSet_reverse] at hx
      obtain ⟨k, h3k, hk4, he⟩ := C.internal_forwardArc _ hx
      exact ⟨k, ⟨h3k, hk4⟩, he⟩
    · change x ∈ internalVertexSet A45 at hx
      obtain ⟨k, h4k, hk5, he⟩ := C.internal_forwardArc _ hx
      exact ⟨k, ⟨h4k, hk5⟩, he⟩
    · exact R.internal_mem x hx.1 hx.2.1 hx.2.2
  have ha (i j : Fin 3) (x : V) (hx : x ∈ internalVertexSet (p i j)) :
      x ∉ Set.range b := by
    rintro ⟨y, hy⟩
    have hloc := hloc i j hx
    by_cases hij : i = j
    · simp only [if_pos hij] at hloc
      exact (B i).interior_not_on_cycle hloc
        (hy ▸ C.vertexAt_mem (f (ix y)))
    · simp only [if_neg hij] at hloc
      obtain ⟨k, hk, he⟩ := hloc
      apply C.gap_avoids_marked f (sector i j) (ix y) hk
      exact C.vertexAt.injective (he.trans hy.symm)

  have hd (i j k l : Fin 3) (hne : (i, j) ≠ (k, l)) :
      Disjoint (internalVertexSet (p i j))
        (internalVertexSet (p k l)) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hxloc := hloc i j hx
    have hyloc := hloc k l hy
    by_cases hij : i = j <;> by_cases hkl : k = l
    · simp only [if_pos hij] at hxloc
      simp only [if_pos hkl] at hyloc
      have hik : i ≠ k := by
        rintro rfl
        exact hne (by rw [← hij, ← hkl])
      exact Set.disjoint_left.mp
        (Bridge.interiors_disjoint
          (fun h => hik (B.injective h)))
        hxloc hyloc
    · simp only [if_pos hij] at hxloc
      simp only [if_neg hkl] at hyloc
      obtain ⟨t, _, ht⟩ := hyloc
      exact (B i).interior_not_on_cycle hxloc
        (ht ▸ C.vertexAt_mem t)
    · simp only [if_neg hij] at hxloc
      simp only [if_pos hkl] at hyloc
      obtain ⟨s, _, hs⟩ := hxloc
      exact (B k).interior_not_on_cycle hyloc
        (hs ▸ C.vertexAt_mem s)
    · simp only [if_neg hij] at hxloc
      simp only [if_neg hkl] at hyloc
      obtain ⟨s, hs, hse⟩ := hxloc
      obtain ⟨t, ht, hte⟩ := hyloc
      have he : s = t :=
        C.vertexAt.injective (hse.trans hte.symm)
      subst t
      exact C.gap_disjoint f (hsector hij hkl hne) hs ht

  exact ⟨Model.ofBipartitePaths b p hp ha hd⟩
end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- Five distinct bridges joining the five nonconsecutive pairs of five
cyclically ordered vertices give a subdivision of `K₅`. The five cycle
arcs and the five bridge routes provide all ten represented edges. -/
theorem hasTopologicalMinor_K5_of_five_bridges
    (f : Fin 5 ↪o Fin C.walk.length) (B : Fin 5 ↪ C.Bridge)
    (h02 : C.vertexAt (f 0) ∈ (B 0).attachments ∧ C.vertexAt (f 2) ∈ (B 0).attachments)
    (h03 : C.vertexAt (f 0) ∈ (B 1).attachments ∧ C.vertexAt (f 3) ∈ (B 1).attachments)
    (h13 : C.vertexAt (f 1) ∈ (B 2).attachments ∧ C.vertexAt (f 3) ∈ (B 2).attachments)
    (h14 : C.vertexAt (f 1) ∈ (B 3).attachments ∧ C.vertexAt (f 4) ∈ (B 3).attachments)
    (h24 : C.vertexAt (f 2) ∈ (B 4).attachments ∧ C.vertexAt (f 4) ∈ (B 4).attachments) :
    HasTopologicalMinor G K5 := by
  classical
  let a : Fin 5 ↪ V := f.toEmbedding.trans C.vertexAt
  have hne (i j : Fin 5) (h : i ≠ j) : a i ≠ a j := fun he => h (a.injective he)
  let P0 := (B 0).route h02.1 h02.2 (hne 0 2 (by decide))
  let P1 := (B 1).route h03.1 h03.2 (hne 0 3 (by decide))
  let P2 := (B 2).route h13.1 h13.2 (hne 1 3 (by decide))
  let P3 := (B 3).route h14.1 h14.2 (hne 1 4 (by decide))
  let P4 := (B 4).route h24.1 h24.2 (hne 2 4 (by decide))
  let A01 := C.forwardArc (f 0) (f 1) (f.monotone (by decide))
  let A12 := C.forwardArc (f 1) (f 2) (f.monotone (by decide))
  let A23 := C.forwardArc (f 2) (f 3) (f.monotone (by decide))
  let A34 := C.forwardArc (f 3) (f 4) (f.monotone (by decide))
  let A40 := C.wrapArc (f 4) (f 0)
  let label : Fin 5 → Fin 5 → Fin 10 :=
    ![![0, 0, 5, 6, 4], ![0, 0, 1, 7, 8], ![5, 1, 0, 2, 9],
      ![6, 7, 2, 0, 3], ![4, 8, 9, 3, 0]]
  have hlabel : ∀ i j k l : Fin 5, i ≠ j → k ≠ l →
      label i j = label k l → s(i, j) = s(k, l) := by decide
  let region (t : Fin 10) (x : V) : Prop :=
    if ht : t.val < 5 then ∃ k, C.Gap f ⟨t.val, ht⟩ k ∧ C.vertexAt k = x
    else x ∈ (B ⟨t.val - 5, by have := t.isLt; omega⟩).interior
  have hav (t : Fin 10) {x : V} (hx : region t x) : x ∉ Set.range a := by
    rintro ⟨j, he⟩
    dsimp only [region] at hx
    split_ifs at hx with ht
    · obtain ⟨k, hk, hke⟩ := hx
      exact C.gap_avoids_marked f _ j hk (C.vertexAt.injective (hke.trans he.symm))
    · exact (B _).interior_not_on_cycle hx (he ▸ C.vertexAt_mem (f j))
  have hdisj {t u : Fin 10} (hne : t ≠ u) {x : V}
      (htx : region t x) (hux : region u x) : False := by
    dsimp only [region] at htx hux
    by_cases ht : t.val < 5 <;> by_cases hu : u.val < 5
    · simp [ht] at htx
      simp [hu] at hux
      obtain ⟨k, hk, hke⟩ := htx
      obtain ⟨l, hl, hle⟩ := hux
      have he : k = l :=
        C.vertexAt.injective (hke.trans hle.symm)
      subst l
      exact C.gap_disjoint f
        (fun h =>
          hne (Fin.ext (congrArg (Fin.val : Fin 5 → ℕ) h)))
        hk hl
    · simp [ht] at htx
      simp [hu] at hux
      obtain ⟨k, _, hk⟩ := htx
      exact (B _).interior_not_on_cycle hux
        (hk ▸ C.vertexAt_mem k)
    · simp [ht] at htx
      simp [hu] at hux
      obtain ⟨k, _, hk⟩ := hux
      exact (B _).interior_not_on_cycle htx
        (hk ▸ C.vertexAt_mem k)
    · simp [ht] at htx
      simp [hu] at hux
      have hB :=
        B.injective (Bridge.eq_of_common_interior htx hux)
      have hv := congrArg Fin.val hB
      have he : t = u := by
        apply Fin.ext
        change t.val - 5 = u.val - 5 at hv
        omega
      exact hne he
  have hA01 {x : V} (hx : x ∈ internalVertexSet A01) : region 0 x := by
    obtain ⟨k, hik, hkj, hk⟩ := C.internal_forwardArc _ hx
    exact ⟨k, ⟨hik, hkj⟩, hk⟩
  have hA12 {x : V} (hx : x ∈ internalVertexSet A12) : region 1 x := by
    obtain ⟨k, hik, hkj, hk⟩ := C.internal_forwardArc _ hx
    exact ⟨k, ⟨hik, hkj⟩, hk⟩
  have hA23 {x : V} (hx : x ∈ internalVertexSet A23) : region 2 x := by
    obtain ⟨k, hik, hkj, hk⟩ := C.internal_forwardArc _ hx
    exact ⟨k, ⟨hik, hkj⟩, hk⟩
  have hA34 {x : V} (hx : x ∈ internalVertexSet A34) : region 3 x := by
    obtain ⟨k, hik, hkj, hk⟩ := C.internal_forwardArc _ hx
    exact ⟨k, ⟨hik, hkj⟩, hk⟩
  have hA40 {x : V} (hx : x ∈ internalVertexSet A40) : region 4 x := by
    obtain ⟨k, hk, he⟩ := C.internal_wrapArc hx
    exact ⟨k, hk, he⟩
  have hP0 {x : V} (hx : x ∈ internalVertexSet P0.walk) : region 5 x :=
    P0.internal_mem x hx.1 hx.2.1 hx.2.2
  have hP1 {x : V} (hx : x ∈ internalVertexSet P1.walk) : region 6 x :=
    P1.internal_mem x hx.1 hx.2.1 hx.2.2
  have hP2 {x : V} (hx : x ∈ internalVertexSet P2.walk) : region 7 x :=
    P2.internal_mem x hx.1 hx.2.1 hx.2.2
  have hP3 {x : V} (hx : x ∈ internalVertexSet P3.walk) : region 8 x :=
    P3.internal_mem x hx.1 hx.2.1 hx.2.2
  have hP4 {x : V} (hx : x ∈ internalVertexSet P4.walk) : region 9 x :=
    P4.internal_mem x hx.1 hx.2.1 hx.2.2
  let p : ∀ i j : Fin 5, G.Walk (a i) (a j) :=
    (Fin.cases
        (Fin.cases Walk.nil (Fin.cases A01 (Fin.cases P0.walk (Fin.cases P1.walk (Fin.cases A40.reverse (fun i => i.elim0))))))
        (Fin.cases
            (Fin.cases A01.reverse (Fin.cases Walk.nil (Fin.cases A12 (Fin.cases P2.walk (Fin.cases P3.walk (fun i => i.elim0))))))
            (Fin.cases
                (Fin.cases P0.walk.reverse (Fin.cases A12.reverse (Fin.cases Walk.nil (Fin.cases A23 (Fin.cases P4.walk (fun i => i.elim0))))))
                (Fin.cases
                    (Fin.cases P1.walk.reverse (Fin.cases P2.walk.reverse (Fin.cases A23.reverse (Fin.cases Walk.nil (Fin.cases A34 (fun i => i.elim0))))))
                    (Fin.cases
                        (Fin.cases A40 (Fin.cases P3.walk.reverse (Fin.cases P4.walk.reverse (Fin.cases A34.reverse (Fin.cases Walk.nil (fun i => i.elim0))))))
                        (fun i => i.elim0))))))
  have hp (i j : Fin 5) : (p i j).IsPath := by
    fin_cases i <;> fin_cases j
    · exact Walk.IsPath.nil
    · exact C.forwardArc_isPath (f 0) (f 1) (f.monotone (by decide))
    · exact P0.isPath
    · exact P1.isPath
    · exact (C.wrapArc_isPath (f.strictMono (by decide))).reverse
    · exact (C.forwardArc_isPath (f 0) (f 1) (f.monotone (by decide))).reverse
    · exact Walk.IsPath.nil
    · exact C.forwardArc_isPath (f 1) (f 2) (f.monotone (by decide))
    · exact P2.isPath
    · exact P3.isPath
    · exact (P0.isPath).reverse
    · exact (C.forwardArc_isPath (f 1) (f 2) (f.monotone (by decide))).reverse
    · exact Walk.IsPath.nil
    · exact C.forwardArc_isPath (f 2) (f 3) (f.monotone (by decide))
    · exact P4.isPath
    · exact (P1.isPath).reverse
    · exact (P2.isPath).reverse
    · exact (C.forwardArc_isPath (f 2) (f 3) (f.monotone (by decide))).reverse
    · exact Walk.IsPath.nil
    · exact C.forwardArc_isPath (f 3) (f 4) (f.monotone (by decide))
    · exact C.wrapArc_isPath (f.strictMono (by decide))
    · exact (P3.isPath).reverse
    · exact (P4.isPath).reverse
    · exact (C.forwardArc_isPath (f 3) (f 4) (f.monotone (by decide))).reverse
    · exact Walk.IsPath.nil
  have hrev (i j : Fin 5) : p j i = (p i j).reverse := by
    fin_cases i <;> fin_cases j <;> first | rfl | exact (Walk.reverse_reverse _).symm
  have hloc (i j : Fin 5) (hij : i ≠ j) {x : V}
      (hx : x ∈ internalVertexSet (p i j)) : region (label i j) x := by
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · change x ∈ internalVertexSet (A01) at hx
      exact hA01 hx
    · change x ∈ internalVertexSet (P0.walk) at hx
      exact hP0 hx
    · change x ∈ internalVertexSet (P1.walk) at hx
      exact hP1 hx
    · change x ∈ internalVertexSet (A40.reverse) at hx
      rw [internalVertexSet_reverse] at hx
      exact hA40 hx
    · change x ∈ internalVertexSet (A01.reverse) at hx
      rw [internalVertexSet_reverse] at hx
      exact hA01 hx
    · exact (hij rfl).elim
    · change x ∈ internalVertexSet (A12) at hx
      exact hA12 hx
    · change x ∈ internalVertexSet (P2.walk) at hx
      exact hP2 hx
    · change x ∈ internalVertexSet (P3.walk) at hx
      exact hP3 hx
    · change x ∈ internalVertexSet (P0.walk.reverse) at hx
      rw [internalVertexSet_reverse] at hx
      exact hP0 hx
    · change x ∈ internalVertexSet (A12.reverse) at hx
      rw [internalVertexSet_reverse] at hx
      exact hA12 hx
    · exact (hij rfl).elim
    · change x ∈ internalVertexSet (A23) at hx
      exact hA23 hx
    · change x ∈ internalVertexSet (P4.walk) at hx
      exact hP4 hx
    · change x ∈ internalVertexSet (P1.walk.reverse) at hx
      rw [internalVertexSet_reverse] at hx
      exact hP1 hx
    · change x ∈ internalVertexSet (P2.walk.reverse) at hx
      rw [internalVertexSet_reverse] at hx
      exact hP2 hx
    · change x ∈ internalVertexSet (A23.reverse) at hx
      rw [internalVertexSet_reverse] at hx
      exact hA23 hx
    · exact (hij rfl).elim
    · change x ∈ internalVertexSet (A34) at hx
      exact hA34 hx
    · change x ∈ internalVertexSet (A40) at hx
      exact hA40 hx
    · change x ∈ internalVertexSet (P3.walk.reverse) at hx
      rw [internalVertexSet_reverse] at hx
      exact hP3 hx
    · change x ∈ internalVertexSet (P4.walk.reverse) at hx
      rw [internalVertexSet_reverse] at hx
      exact hP4 hx
    · change x ∈ internalVertexSet (A34.reverse) at hx
      rw [internalVertexSet_reverse] at hx
      exact hA34 hx
    · exact (hij rfl).elim
  refine ⟨{
    branch := a
    path := fun d => p d.fst d.snd
    path_isPath := fun d => hp d.fst d.snd
    path_reverse := fun d => hrev d.fst d.snd
    branch_avoids_internal := ?_
    internally_disjoint := ?_ }⟩
  · intro d x hx
    exact hav (label d.fst d.snd) (hloc d.fst d.snd d.fst_ne_snd hx)
  · intro d e hde
    apply Set.disjoint_left.mpr
    intro x hx hy
    apply hdisj (fun h => hde (hlabel _ _ _ _ d.fst_ne_snd e.fst_ne_snd h))
    · exact hloc d.fst d.snd d.fst_ne_snd hx
    · exact hloc e.fst e.snd e.fst_ne_snd hy

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.TopologicalMinor
universe u v w
open _root_.SimpleGraph
variable {V : Type u} {W : Type v} {U : Type w}
variable {G : SimpleGraph V} {H : SimpleGraph W} {F : SimpleGraph U}

/-- An injective graph homomorphism is a model whose represented paths
have one edge. -/
def Model.ofInjectiveHom (f : H →g G) (hf : Function.Injective f) : Model H G where
  branch := ⟨f, hf⟩
  path := fun d => (f.map_rel d.adj).toWalk
  path_isPath := fun d => Walk.IsPath.of_adj (f.map_rel d.adj)
  path_reverse := by
    intro d
    simp only [SimpleGraph.Adj.toWalk, Walk.reverse_cons, Walk.reverse_nil, Walk.nil_append]
    rfl
  branch_avoids_internal := by intro d x hx; simp at hx
  internally_disjoint := by intro d e hde; simp

/-- A subdivision remains a subdivision under an injective graph homomorphism. -/
theorem HasTopologicalMinor.map (h : HasTopologicalMinor G H)
    (f : G →g F) (hf : Function.Injective f) : HasTopologicalMinor F H := by
  obtain ⟨M⟩ := h
  exact ⟨(Model.ofInjectiveHom f hf).comp M⟩

/-- Lift a subdivision from an induced subgraph to the original host graph. -/
theorem HasTopologicalMinor.of_induce {s : Set V}
    (h : HasTopologicalMinor (G.induce s) H) : HasTopologicalMinor G H :=
  h.map (SimpleGraph.Embedding.induce s).toHom Subtype.val_injective

end GraphFormalization.TopologicalMinor

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- The successor position wraps the last cycle vertex back to the first. -/
lemma vertexAt_succ_mod (i : Fin C.walk.length) :
    C.vertexAt ⟨(i.val + 1) % C.walk.length,
      Nat.mod_lt _ (lt_of_lt_of_le (by decide : 0 < 3) C.isCycle.three_le_length)⟩ =
      C.walk.getVert (i.val + 1) := by
  by_cases hi : i.val + 1 < C.walk.length
  · change C.walk.getVert ((i.val + 1) % C.walk.length) = _
    rw [Nat.mod_eq_of_lt hi]
  · have he : i.val + 1 = C.walk.length := by have := i.isLt; omega
    change C.walk.getVert ((i.val + 1) % C.walk.length) = _
    rw [he, Nat.mod_self, Walk.getVert_zero, Walk.getVert_length]

/-- An edge of a simple cycle joins consecutive positions, including
its closing edge. -/
lemma mk_mem_edges_vertexAt_iff (i j : Fin C.walk.length) :
    s(C.vertexAt i, C.vertexAt j) ∈ C.edges ↔
      (i.val + 1) % C.walk.length = j.val ∨
      (j.val + 1) % C.walk.length = i.val := by
  classical
  have hpos : 0 < C.walk.length :=
    lt_of_lt_of_le (by decide : 0 < 3) C.isCycle.three_le_length

  have hmem (x y : V) :
      s(x, y) ∈ C.walk.edges ↔
        ∃ k, ∃ hk : k < C.walk.length,
          s(C.walk.getVert k, C.walk.getVert (k + 1)) = s(x, y) := by
    constructor
    · intro he
      change s(x, y) ∈
        C.walk.darts.map (fun d : G.Dart => d.edge) at he
      obtain ⟨d, hd, hde⟩ := List.mem_map.mp he
      rw [List.mem_iff_getElem] at hd
      obtain ⟨k, hkD, hkd⟩ := hd
      have hk : k < C.walk.length := by
        simpa only [Walk.length_darts] using hkD
      have hget :=
        C.walk.darts_getElem_eq_getVert k hkD
      have hed :
          d.edge =
            s(C.walk.getVert k, C.walk.getVert (k + 1)) := by
        rw [← hkd]
        exact congrArg Dart.edge hget
      exact ⟨k, hk, hed.symm.trans hde⟩
    · rintro ⟨k, hk, hke⟩
      have hkD : k < C.walk.darts.length := by
        simpa only [Walk.length_darts] using hk
      change s(x, y) ∈
        C.walk.darts.map (fun d : G.Dart => d.edge)
      apply List.mem_map.mpr
      refine ⟨C.walk.darts[k], ?_, ?_⟩
      · rw [List.mem_iff_getElem]
        exact ⟨k, hkD, rfl⟩
      · have hget :=
          C.walk.darts_getElem_eq_getVert k hkD
        exact (congrArg Dart.edge hget).trans hke

  constructor
  · intro he
    change s(C.vertexAt i, C.vertexAt j) ∈ C.walk.edges at he
    obtain ⟨k, hk, hke⟩ :=
      (hmem (C.vertexAt i) (C.vertexAt j)).mp he
    let l : Fin C.walk.length := ⟨k, hk⟩
    let m : Fin C.walk.length :=
      ⟨(k + 1) % C.walk.length, Nat.mod_lt _ hpos⟩
    have hm :
        C.vertexAt m = C.walk.getVert (k + 1) :=
      C.vertexAt_succ_mod l
    change
      s(C.vertexAt l, C.walk.getVert (k + 1)) =
        s(C.vertexAt i, C.vertexAt j) at hke
    rw [← hm, Sym2.eq_iff] at hke
    rcases hke with ⟨hli, hmj⟩ | ⟨hlj, hmi⟩
    · have hli' : l = i := C.vertexAt.injective hli
      have hmj' : m = j := C.vertexAt.injective hmj
      have hki : k = i.val := by
        have hv := congrArg Fin.val hli'
        simpa only [l] using hv
      left
      have hv := congrArg Fin.val hmj'
      change (k + 1) % C.walk.length = j.val at hv
      simpa only [hki] using hv
    · have hlj' : l = j := C.vertexAt.injective hlj
      have hmi' : m = i := C.vertexAt.injective hmi
      have hkj : k = j.val := by
        have hv := congrArg Fin.val hlj'
        simpa only [l] using hv
      right
      have hv := congrArg Fin.val hmi'
      change (k + 1) % C.walk.length = i.val at hv
      simpa only [hkj] using hv

  · rintro (hij | hji)
    · change s(C.vertexAt i, C.vertexAt j) ∈ C.walk.edges
      apply (hmem (C.vertexAt i) (C.vertexAt j)).mpr
      refine ⟨i.val, i.isLt, ?_⟩
      have hsucc := C.vertexAt_succ_mod i
      have he :
          (⟨(i.val + 1) % C.walk.length, Nat.mod_lt _ hpos⟩ :
              Fin C.walk.length) = j :=
        Fin.ext hij
      rw [he] at hsucc
      exact
        congrArg (fun x => s(C.vertexAt i, x)) hsucc.symm

    · change s(C.vertexAt i, C.vertexAt j) ∈ C.walk.edges
      apply (hmem (C.vertexAt i) (C.vertexAt j)).mpr
      refine ⟨j.val, j.isLt, ?_⟩
      have hsucc := C.vertexAt_succ_mod j
      have he :
          (⟨(j.val + 1) % C.walk.length, Nat.mod_lt _ hpos⟩ :
              Fin C.walk.length) = i :=
        Fin.ext hji
      rw [he] at hsucc
      exact
        (congrArg (fun x => s(C.vertexAt j, x)) hsucc.symm).trans
          Sym2.eq_swap

/-- In a chordless cycle, ambient adjacency is exactly cyclic adjacency
of the vertex indices. -/
theorem adj_vertexAt_iff_of_isChordless (hc : C.walk.IsChordless)
    (i j : Fin C.walk.length) :
    G.Adj (C.vertexAt i) (C.vertexAt j) ↔
      (i.val + 1) % C.walk.length = j.val ∨
      (j.val + 1) % C.walk.length = i.val := by
  rw [← C.mk_mem_edges_vertexAt_iff i j]
  constructor
  · exact hc.mem_edges (C.vertexAt_mem i) (C.vertexAt_mem j)
  · exact C.walk.adj_of_mem_edges

/-- Nonconsecutive vertices of a chordless conflict cycle are compatible
in both senses: their attachments do not alternate and they have no three
common attachments. -/
theorem compatible_of_nonconsecutive_conflict_cycle
    (D : Cycle C.conflictGraph) (hD : D.walk.IsChordless)
    {i j : Fin D.walk.length} (hij : i ≠ j)
    (hi : (i.val + 1) % D.walk.length ≠ j.val)
    (hj : (j.val + 1) % D.walk.length ≠ i.val) :
    ¬ C.Alternates (D.vertexAt i).attachments (D.vertexAt j).attachments ∧
      ¬ ThreeCommon (D.vertexAt i).attachments (D.vertexAt j).attachments := by
  have hnot : ¬ C.conflictGraph.Adj (D.vertexAt i) (D.vertexAt j) := by
    rw [D.adj_vertexAt_iff_of_isChordless hD]
    exact not_or.mpr ⟨hi, hj⟩
  have hne : D.vertexAt i ≠ D.vertexAt j := fun he => hij (D.vertexAt.injective he)
  constructor
  · intro h
    exact hnot ((C.conflictGraph_adj _ _).mpr ⟨hne, Or.inl h⟩)
  · intro h
    exact hnot ((C.conflictGraph_adj _ _).mpr ⟨hne, Or.inr h⟩)

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- Failure of a two-side assignment already appears on a chordless odd
cycle in the conflict graph. No other pair of its bridges conflicts. -/
theorem sideAssignment_or_odd_chordless_conflict_cycle :
    Nonempty C.SideAssignment ∨
      ∃ B : C.Bridge, ∃ p : C.conflictGraph.Walk B B,
        p.IsCycle ∧ p.IsChordless ∧ p.length % 2 = 1 := by
  rcases C.sideAssignment_or_odd_conflict_cycle with h | ⟨B, p, hp, ho⟩
  · exact Or.inl h
  · obtain ⟨D, q, hq, hc, hqo, _⟩ := hp.exists_odd_chordless_cycle ho
    exact Or.inr ⟨D, q, hq, hc, hqo⟩

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- A bridge attached at four cyclically ordered vertices, together with
routes in two other bridges joining the opposite pairs, contains a
subdivision of `K₅` or `K₃,₃`. -/
theorem hasTopologicalMinor_of_four_attachments
    (f : Fin 4 ↪o Fin C.walk.length) (B : Fin 3 ↪ C.Bridge)
    (h0 : ∀ i, C.vertexAt (f i) ∈ (B 0).attachments)
    (h02 : C.vertexAt (f 0) ∈ (B 1).attachments ∧
      C.vertexAt (f 2) ∈ (B 1).attachments)
    (h13 : C.vertexAt (f 1) ∈ (B 2).attachments ∧
      C.vertexAt (f 3) ∈ (B 2).attachments) :
    HasTopologicalMinor G K5 ∨ HasTopologicalMinor G K33 := by
  classical
  -- The cycle arcs and two opposite routes provide the six edges of a K4 frame.
  let a : Fin 4 ↪ V := f.toEmbedding.trans C.vertexAt
  have ha (i : Fin 4) : a i ∈ C.vertices := C.vertexAt_mem (f i)
  have hne {i j : Fin 4} (h : i ≠ j) : a i ≠ a j := fun he => h (a.injective he)
  let P := (B 1).route h02.1 h02.2 (hne (by decide))
  let Q := (B 2).route h13.1 h13.2 (hne (by decide))
  let A01 := C.forwardArc (f 0) (f 1) (f.monotone (by decide))
  let A12 := C.forwardArc (f 1) (f 2) (f.monotone (by decide))
  let A23 := C.forwardArc (f 2) (f 3) (f.monotone (by decide))
  let A30 := C.wrapArc (f 3) (f 0)
  let label : Fin 4 → Fin 4 → Fin 6 :=
    ![![0, 0, 4, 3], ![0, 0, 1, 5], ![4, 1, 0, 2], ![3, 5, 2, 0]]
  have hlabel : ∀ i j k l : Fin 4, i ≠ j → k ≠ l →
      label i j = label k l → s(i, j) = s(k, l) := by decide
  let region (t : Fin 6) (x : V) : Prop :=
    if ht : t.val < 4 then ∃ k, C.Gap f ⟨t.val, ht⟩ k ∧ C.vertexAt k = x
    else x ∈ (B ⟨t.val - 4 + 1, by have := t.isLt; omega⟩).interior
  have hav (t : Fin 6) {x : V} (hx : region t x) : x ∉ Set.range a := by
    rintro ⟨j, he⟩
    dsimp only [region] at hx
    split_ifs at hx with ht
    · obtain ⟨k, hk, hke⟩ := hx
      exact C.gap_avoids_marked f _ j hk (C.vertexAt.injective (hke.trans he.symm))
    · exact (B _).interior_not_on_cycle hx (he ▸ C.vertexAt_mem (f j))
  have hdisj {t u : Fin 6} (hne : t ≠ u) {x : V}
      (htx : region t x) (hux : region u x) : False := by
    dsimp only [region] at htx hux
    by_cases ht : t.val < 4 <;> by_cases hu : u.val < 4
    · simp [ht] at htx
      simp [hu] at hux
      obtain ⟨k, hk, hke⟩ := htx
      obtain ⟨l, hl, hle⟩ := hux
      have he : k = l := C.vertexAt.injective (hke.trans hle.symm)
      subst l
      exact C.gap_disjoint f
        (fun h => hne (Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) h))) hk hl
    · simp [ht] at htx
      simp [hu] at hux
      obtain ⟨k, _, hk⟩ := htx
      exact (B _).interior_not_on_cycle hux (hk ▸ C.vertexAt_mem k)
    · simp [ht] at htx
      simp [hu] at hux
      obtain ⟨k, _, hk⟩ := hux
      exact (B _).interior_not_on_cycle htx (hk ▸ C.vertexAt_mem k)
    · simp [ht] at htx
      simp [hu] at hux
      have hB := B.injective (Bridge.eq_of_common_interior htx hux)
      have hv := congrArg Fin.val hB
      have he : t = u := by
        apply Fin.ext
        change t.val - 4 + 1 = u.val - 4 + 1 at hv
        omega
      exact hne he
  have hout (t : Fin 6) {x : V} (hx : region t x) : x ∉ (B 0).interior := by
    intro h0x
    dsimp only [region] at hx
    split_ifs at hx with ht
    · obtain ⟨k, _, hk⟩ := hx
      exact (B 0).interior_not_on_cycle h0x (hk ▸ C.vertexAt_mem k)
    · have he := congrArg Fin.val (B.injective (Bridge.eq_of_common_interior hx h0x))
      change t.val - 4 + 1 = 0 at he
      omega
  have hA01 {x : V} (hx : x ∈ internalVertexSet A01) : region 0 x := by
    obtain ⟨k, hik, hkj, hk⟩ := C.internal_forwardArc _ hx
    exact ⟨k, ⟨hik, hkj⟩, hk⟩
  have hA12 {x : V} (hx : x ∈ internalVertexSet A12) : region 1 x := by
    obtain ⟨k, hik, hkj, hk⟩ := C.internal_forwardArc _ hx
    exact ⟨k, ⟨hik, hkj⟩, hk⟩
  have hA23 {x : V} (hx : x ∈ internalVertexSet A23) : region 2 x := by
    obtain ⟨k, hik, hkj, hk⟩ := C.internal_forwardArc _ hx
    exact ⟨k, ⟨hik, hkj⟩, hk⟩
  have hA30 {x : V} (hx : x ∈ internalVertexSet A30) : region 3 x := by
    obtain ⟨k, hk, he⟩ := C.internal_wrapArc hx
    exact ⟨k, hk, he⟩
  have hP {x : V} (hx : x ∈ internalVertexSet P.walk) : region 4 x :=
    P.internal_mem x hx.1 hx.2.1 hx.2.2
  have hQ {x : V} (hx : x ∈ internalVertexSet Q.walk) : region 5 x :=
    Q.internal_mem x hx.1 hx.2.1 hx.2.2
  let q : ∀ i j : Fin 4, G.Walk (a i) (a j) :=
    (Fin.cases
      (Fin.cases Walk.nil (Fin.cases A01 (Fin.cases P.walk (Fin.cases A30.reverse (fun i => i.elim0)))))
      (Fin.cases
        (Fin.cases A01.reverse (Fin.cases Walk.nil (Fin.cases A12 (Fin.cases Q.walk (fun i => i.elim0)))))
        (Fin.cases
          (Fin.cases P.walk.reverse (Fin.cases A12.reverse (Fin.cases Walk.nil (Fin.cases A23 (fun i => i.elim0)))))
          (Fin.cases
            (Fin.cases A30 (Fin.cases Q.walk.reverse (Fin.cases A23.reverse (Fin.cases Walk.nil (fun i => i.elim0)))))
            (fun i => i.elim0)))))
  have hp (i j : Fin 4) : (q i j).IsPath := by
    fin_cases i <;> fin_cases j
    · exact Walk.IsPath.nil
    · exact C.forwardArc_isPath (f 0) (f 1) (f.monotone (by decide))
    · exact P.isPath
    · exact (C.wrapArc_isPath (f.strictMono (by decide))).reverse
    · exact (C.forwardArc_isPath (f 0) (f 1) (f.monotone (by decide))).reverse
    · exact Walk.IsPath.nil
    · exact C.forwardArc_isPath (f 1) (f 2) (f.monotone (by decide))
    · exact Q.isPath
    · exact (P.isPath).reverse
    · exact (C.forwardArc_isPath (f 1) (f 2) (f.monotone (by decide))).reverse
    · exact Walk.IsPath.nil
    · exact C.forwardArc_isPath (f 2) (f 3) (f.monotone (by decide))
    · exact C.wrapArc_isPath (f.strictMono (by decide))
    · exact (Q.isPath).reverse
    · exact (C.forwardArc_isPath (f 2) (f 3) (f.monotone (by decide))).reverse
    · exact Walk.IsPath.nil
  have hrev (i j : Fin 4) : q j i = (q i j).reverse := by
    fin_cases i <;> fin_cases j <;> first | rfl | exact (Walk.reverse_reverse _).symm
  have hloc (i j : Fin 4) (hij : i ≠ j) {x : V}
      (hx : x ∈ internalVertexSet (q i j)) : region (label i j) x := by
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · change x ∈ internalVertexSet (A01) at hx
      exact hA01 hx
    · change x ∈ internalVertexSet (P.walk) at hx
      exact hP hx
    · change x ∈ internalVertexSet (A30.reverse) at hx
      rw [internalVertexSet_reverse] at hx
      exact hA30 hx
    · change x ∈ internalVertexSet (A01.reverse) at hx
      rw [internalVertexSet_reverse] at hx
      exact hA01 hx
    · exact (hij rfl).elim
    · change x ∈ internalVertexSet (A12) at hx
      exact hA12 hx
    · change x ∈ internalVertexSet (Q.walk) at hx
      exact hQ hx
    · change x ∈ internalVertexSet (P.walk.reverse) at hx
      rw [internalVertexSet_reverse] at hx
      exact hP hx
    · change x ∈ internalVertexSet (A12.reverse) at hx
      rw [internalVertexSet_reverse] at hx
      exact hA12 hx
    · exact (hij rfl).elim
    · change x ∈ internalVertexSet (A23) at hx
      exact hA23 hx
    · change x ∈ internalVertexSet (A30) at hx
      exact hA30 hx
    · change x ∈ internalVertexSet (Q.walk.reverse) at hx
      rw [internalVertexSet_reverse] at hx
      exact hQ hx
    · change x ∈ internalVertexSet (A23.reverse) at hx
      rw [internalVertexSet_reverse] at hx
      exact hA23 hx
    · exact (hij rfl).elim
  have hqa (i j : Fin 4) (hij : i ≠ j) {x : V}
      (hx : x ∈ internalVertexSet (q i j)) : x ∉ Set.range a :=
    hav _ (hloc i j hij hx)
  have hqo (i j : Fin 4) (hij : i ≠ j) {x : V}
      (hx : x ∈ internalVertexSet (q i j)) : x ∉ (B 0).interior :=
    hout _ (hloc i j hij hx)
  have hqd (i j k l : Fin 4) (hij : i ≠ j) (hkl : k ≠ l)
      (he : s(i, j) ≠ s(k, l)) :
      Disjoint (internalVertexSet (q i j)) (internalVertexSet (q k l)) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hdisj (fun h => he (hlabel i j k l hij hkl h))
      (hloc i j hij hx) (hloc k l hkl hy)
  -- The fourth attachment meets either the tripod center or the inside of an arm.
  let a3 : Fin 3 ↪ V := ⟨fun i => a i.castSucc, by
    intro i j h
    exact Fin.castSucc_inj.mp (a.injective h)⟩
  obtain ⟨T⟩ := (B 0).exists_tripod a3 (fun i => h0 i.castSucc)
  have hcI := T.center_mem
  have hc := T.center_not_on_cycle
  obtain ⟨i, z, hzI, t, r, s, hrs, ht, hr, hs, htI, htmeet, hrsmeet, hz⟩ :=
    T.exists_extension_at_arm (fun i => h0 i.castSucc) (h0 3) (by
      rintro ⟨j, he⟩
      have h := congrArg Fin.val (a.injective he)
      change j.val = 3 at h
      have := j.isLt
      omega)

  rcases hz with hz | hz
  · subst z
    let u : ∀ j : Fin 4, G.Walk T.center (a j) :=
      Fin.cases (T.arm 0) (Fin.cases (T.arm 1)
        (Fin.cases (T.arm 2) (Fin.cases t.reverse (fun j => j.elim0))))
    have hu (j : Fin 4) : (u j).IsPath := by
      fin_cases j
      · exact T.arm_isPath 0
      · exact T.arm_isPath 1
      · exact T.arm_isPath 2
      · exact ht.reverse
    have huI (j : Fin 4) {x : V} (hx : x ∈ (u j).support)
        (hne : x ≠ a j) : x ∈ (B 0).interior := by
      fin_cases j
      · exact T.support_mem 0 x hx hne
      · exact T.support_mem 1 x hx hne
      · exact T.support_mem 2 x hx hne
      · change x ∈ t.reverse.support at hx
        exact htI x (by simpa only [Walk.support_reverse, List.mem_reverse] using hx) hne
    have hum (j k : Fin 4) (hjk : j ≠ k) {x : V}
        (hx : x ∈ (u j).support) (hy : x ∈ (u k).support) : x = T.center := by
      fin_cases j <;> fin_cases k
      · exact (hjk rfl).elim
      · exact T.common_eq_center 0 1 (by decide) x hx hy
      · exact T.common_eq_center 0 2 (by decide) x hx hy
      · change x ∈ t.reverse.support at hy
        exact htmeet 0 x
          (by simpa only [Walk.support_reverse, List.mem_reverse] using hy) hx
      · exact T.common_eq_center 1 0 (by decide) x hx hy
      · exact (hjk rfl).elim
      · exact T.common_eq_center 1 2 (by decide) x hx hy
      · change x ∈ t.reverse.support at hy
        exact htmeet 1 x
          (by simpa only [Walk.support_reverse, List.mem_reverse] using hy) hx
      · exact T.common_eq_center 2 0 (by decide) x hx hy
      · exact T.common_eq_center 2 1 (by decide) x hx hy
      · exact (hjk rfl).elim
      · change x ∈ t.reverse.support at hy
        exact htmeet 2 x
          (by simpa only [Walk.support_reverse, List.mem_reverse] using hy) hx
      · change x ∈ t.reverse.support at hx
        exact htmeet 0 x
          (by simpa only [Walk.support_reverse, List.mem_reverse] using hx) hy
      · change x ∈ t.reverse.support at hx
        exact htmeet 1 x
          (by simpa only [Walk.support_reverse, List.mem_reverse] using hx) hy
      · change x ∈ t.reverse.support at hx
        exact htmeet 2 x
          (by simpa only [Walk.support_reverse, List.mem_reverse] using hx) hy
      · exact (hjk rfl).elim
    have hca (j : Fin 4) : T.center ≠ a j := fun h => hc (h.symm ▸ ha j)
    let b : Fin 5 ↪ V :=
      { toFun := ![a 0, a 1, a 2, a 3, T.center]
        inj' := by
          intro j k h
          fin_cases j <;> fin_cases k
          · rfl
          · exact (hne (by decide) h).elim
          · exact (hne (by decide) h).elim
          · exact (hne (by decide) h).elim
          · exact (hca 0 h.symm).elim
          · exact (hne (by decide) h).elim
          · rfl
          · exact (hne (by decide) h).elim
          · exact (hne (by decide) h).elim
          · exact (hca 1 h.symm).elim
          · exact (hne (by decide) h).elim
          · exact (hne (by decide) h).elim
          · rfl
          · exact (hne (by decide) h).elim
          · exact (hca 2 h.symm).elim
          · exact (hne (by decide) h).elim
          · exact (hne (by decide) h).elim
          · exact (hne (by decide) h).elim
          · rfl
          · exact (hca 3 h.symm).elim
          · exact (hca 0 h).elim
          · exact (hca 1 h).elim
          · exact (hca 2 h).elim
          · exact (hca 3 h).elim
          · rfl }
    have hb (j : Fin 5) : b j ∈ Set.range a ∨ b j = T.center := by
      fin_cases j
      · exact Or.inl ⟨0, rfl⟩
      · exact Or.inl ⟨1, rfl⟩
      · exact Or.inl ⟨2, rfl⟩
      · exact Or.inl ⟨3, rfl⟩
      · exact Or.inr rfl
    let lab : Fin 5 → Fin 5 → Fin 10 :=
      ![![0, 0, 4, 3, 6], ![0, 0, 1, 5, 7], ![4, 1, 0, 2, 8],
        ![3, 5, 2, 0, 9], ![6, 7, 8, 9, 0]]
    have hlab : ∀ j k l m : Fin 5, j ≠ k → l ≠ m →
        lab j k = lab l m → s(j, k) = s(l, m) := by decide
    let reg (n : Fin 10) (x : V) : Prop :=
      if hn : n.val < 6 then region ⟨n.val, hn⟩ x
      else x ∈ internalVertexSet (u ⟨n.val - 6, by have := n.isLt; omega⟩)
    have hregA (n : Fin 10) {x : V} (hx : reg n x) : x ∉ Set.range b := by
      rintro ⟨j, he⟩
      have hbx := he ▸ hb j
      dsimp only [reg] at hx
      split_ifs at hx with hn
      · rcases hbx with hbx | hbx
        · exact hav _ hx hbx
        · exact hout _ hx (hbx.symm ▸ hcI)
      · rcases hbx with ⟨k, hk⟩ | hbx
        · exact (B 0).interior_not_on_cycle (huI _ hx.1 hx.2.2) (hk ▸ ha k)
        · exact hx.2.1 hbx
    have hregD {n m : Fin 10} (hnm : n ≠ m) {x : V}
        (hnx : reg n x) (hmx : reg m x) : False := by
      dsimp only [reg] at hnx hmx
      by_cases hn : n.val < 6 <;> by_cases hm : m.val < 6
      · simp [hn] at hnx
        simp [hm] at hmx
        exact hdisj
          (fun h => hnm (Fin.ext (congrArg (Fin.val : Fin 6 → ℕ) h)))
          hnx hmx
      · simp [hn] at hnx
        simp [hm] at hmx
        exact hout _ hnx (huI _ hmx.1 hmx.2.2)
      · simp [hn] at hnx
        simp [hm] at hmx
        exact hout _ hmx (huI _ hnx.1 hnx.2.2)
      · simp [hn] at hnx
        simp [hm] at hmx
        apply hnx.2.1
        apply hum _ _ _ hnx.1 hmx.1
        intro h
        apply hnm
        apply Fin.ext
        have hv := congrArg (Fin.val : Fin 4 → ℕ) h
        change n.val - 6 = m.val - 6 at hv
        omega
    let p : ∀ j k : Fin 5, G.Walk (b j) (b k) :=
      (Fin.cases
        (Fin.cases Walk.nil (Fin.cases (q 0 1) (Fin.cases (q 0 2) (Fin.cases (q 0 3) (Fin.cases (u 0).reverse (fun i => i.elim0))))))
        (Fin.cases
          (Fin.cases (q 1 0) (Fin.cases Walk.nil (Fin.cases (q 1 2) (Fin.cases (q 1 3) (Fin.cases (u 1).reverse (fun i => i.elim0))))))
          (Fin.cases
            (Fin.cases (q 2 0) (Fin.cases (q 2 1) (Fin.cases Walk.nil (Fin.cases (q 2 3) (Fin.cases (u 2).reverse (fun i => i.elim0))))))
            (Fin.cases
              (Fin.cases (q 3 0) (Fin.cases (q 3 1) (Fin.cases (q 3 2) (Fin.cases Walk.nil (Fin.cases (u 3).reverse (fun i => i.elim0))))))
              (Fin.cases
                (Fin.cases (u 0) (Fin.cases (u 1) (Fin.cases (u 2) (Fin.cases (u 3) (Fin.cases Walk.nil (fun i => i.elim0))))))
                (fun i => i.elim0))))))
    have hpath (j k : Fin 5) : (p j k).IsPath := by
      fin_cases j <;> fin_cases k
      · exact Walk.IsPath.nil
      · exact hp 0 1
      · exact hp 0 2
      · exact hp 0 3
      · exact (hu 0).reverse
      · exact hp 1 0
      · exact Walk.IsPath.nil
      · exact hp 1 2
      · exact hp 1 3
      · exact (hu 1).reverse
      · exact hp 2 0
      · exact hp 2 1
      · exact Walk.IsPath.nil
      · exact hp 2 3
      · exact (hu 2).reverse
      · exact hp 3 0
      · exact hp 3 1
      · exact hp 3 2
      · exact Walk.IsPath.nil
      · exact (hu 3).reverse
      · exact hu 0
      · exact hu 1
      · exact hu 2
      · exact hu 3
      · exact Walk.IsPath.nil
    have hreverse (j k : Fin 5) : p k j = (p j k).reverse := by
      fin_cases j <;> fin_cases k <;>
        first | rfl | exact hrev _ _ | exact (Walk.reverse_reverse _).symm
    have hwhere (j k : Fin 5) (hjk : j ≠ k) {x : V}
        (hx : x ∈ internalVertexSet (p j k)) : reg (lab j k) x := by
      fin_cases j <;> fin_cases k
      · exact (hjk rfl).elim
      · exact hloc 0 1 (by decide) hx
      · exact hloc 0 2 (by decide) hx
      · exact hloc 0 3 (by decide) hx
      · change x ∈ internalVertexSet ((u 0).reverse) at hx
        rw [internalVertexSet_reverse] at hx
        exact hx
      · exact hloc 1 0 (by decide) hx
      · exact (hjk rfl).elim
      · exact hloc 1 2 (by decide) hx
      · exact hloc 1 3 (by decide) hx
      · change x ∈ internalVertexSet ((u 1).reverse) at hx
        rw [internalVertexSet_reverse] at hx
        exact hx
      · exact hloc 2 0 (by decide) hx
      · exact hloc 2 1 (by decide) hx
      · exact (hjk rfl).elim
      · exact hloc 2 3 (by decide) hx
      · change x ∈ internalVertexSet ((u 2).reverse) at hx
        rw [internalVertexSet_reverse] at hx
        exact hx
      · exact hloc 3 0 (by decide) hx
      · exact hloc 3 1 (by decide) hx
      · exact hloc 3 2 (by decide) hx
      · exact (hjk rfl).elim
      · change x ∈ internalVertexSet ((u 3).reverse) at hx
        rw [internalVertexSet_reverse] at hx
        exact hx
      · exact hx
      · exact hx
      · exact hx
      · exact hx
      · exact (hjk rfl).elim
    apply Or.inl
    refine ⟨{
      branch := b
      path := fun d => p d.fst d.snd
      path_isPath := fun d => hpath d.fst d.snd
      path_reverse := fun d => hreverse d.fst d.snd
      branch_avoids_internal := fun d _ hx => hregA _ (hwhere _ _ d.fst_ne_snd hx)
      internally_disjoint := ?_ }⟩
    intro d e hde
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hregD (fun h => hde (hlab _ _ _ _ d.fst_ne_snd e.fst_ne_snd h))
      (hwhere _ _ d.fst_ne_snd hx) (hwhere _ _ e.fst_ne_snd hy)

  · have hzc : z ≠ T.center := hz.2.1
    have hzC := (B 0).interior_not_on_cycle hzI
    let e : Fin 3 ≃ Fin 3 := Equiv.swap 0 i
    let j : Fin 3 := e 1
    let k : Fin 3 := e 2
    have he0 : e 0 = i := Equiv.swap_apply_left 0 i
    have hij : i ≠ j := by
      rw [← he0]
      exact e.injective.ne (by decide)
    have hik : i ≠ k := by
      rw [← he0]
      exact e.injective.ne (by decide)
    have hjk : j ≠ k := e.injective.ne (by decide)
    let I : Fin 4 := i.castSucc
    let J : Fin 4 := j.castSucc
    let K : Fin 4 := k.castSucc
    have hJI : J ≠ I := fun h => hij.symm (Fin.castSucc_inj.mp h)
    have hKI : K ≠ I := fun h => hik.symm (Fin.castSucc_inj.mp h)
    have hJK : J ≠ K := fun h => hjk (Fin.castSucc_inj.mp h)
    have hI3 : I ≠ 3 := ne_of_lt i.castSucc_lt_last
    have hJ3 : J ≠ 3 := ne_of_lt j.castSucc_lt_last
    have hK3 : K ≠ 3 := ne_of_lt k.castSucc_lt_last
    have hrsub : r.support ⊆ (T.arm i).support := by
      rw [hrs]
      exact Walk.support_subset_support_append_left _ _
    have hssub : s.support ⊆ (T.arm i).support := by
      rw [hrs]
      exact Walk.support_subset_support_append_right _ _
    have hrI {x : V} (hx : x ∈ r.support) : x ∈ (B 0).interior := by
      by_cases he : x = a I
      · have hxz := hrsmeet x hx (he.symm ▸ s.end_mem_support)
        exact hxz.symm ▸ hzI
      · exact T.support_mem i x (hrsub hx) he
    let inner : Fin 5 → Set V := ![internalVertexSet r, internalVertexSet s,
      internalVertexSet t, internalVertexSet (T.arm j), internalVertexSet (T.arm k)]
    have hinner (n : Fin 5) {x : V} (hx : x ∈ inner n) :
        x ∈ (B 0).interior ∧ x ≠ T.center ∧ x ≠ z := by
      fin_cases n
      · exact ⟨hrI hx.1, hx.2.1, hx.2.2⟩
      · refine ⟨T.support_mem i x (hssub hx.1) hx.2.2, ?_, hx.2.1⟩
        intro he
        exact hzc (he ▸ (hrsmeet x (he.symm ▸ r.start_mem_support) hx.1).symm)
      · refine ⟨htI x hx.1 hx.2.1, ?_, hx.2.2⟩
        intro he
        exact hx.2.2 (htmeet i x hx.1 (he.symm ▸ (T.arm i).start_mem_support))
      · refine ⟨T.mem_interior_of_mem_internalVertexSet_arm j hx, hx.2.1, ?_⟩
        intro he
        exact hzc (he ▸ T.common_eq_center i j hij x (he.symm ▸ hz.1) hx.1)
      · refine ⟨T.support_mem k x hx.1 hx.2.2, hx.2.1, ?_⟩
        intro he
        exact hzc (he ▸ T.common_eq_center i k hik x (he.symm ▸ hz.1) hx.1)
    have hinnerLt (n m : Fin 5) (hnm : n < m) : Disjoint (inner n) (inner m) := by
      apply Set.disjoint_left.mpr
      intro x hx hy
      fin_cases n <;> fin_cases m <;> norm_num at hnm
      · exact hx.2.2 (hrsmeet x hx.1 hy.1)
      · exact hx.2.2 (htmeet i x hy.1 (hrsub hx.1))
      · exact hx.2.1 (T.common_eq_center i j hij x (hrsub hx.1) hy.1)
      · exact hx.2.1 (T.common_eq_center i k hik x (hrsub hx.1) hy.1)
      · exact hx.2.1 (htmeet i x hy.1 (hssub hx.1))
      · exact (hinner 1 hx).2.1 (T.common_eq_center i j hij x (hssub hx.1) hy.1)
      · exact (hinner 1 hx).2.1 (T.common_eq_center i k hik x (hssub hx.1) hy.1)
      · exact hx.2.2 (htmeet j x hx.1 hy.1)
      · exact hx.2.2 (htmeet k x hx.1 hy.1)
      · exact hx.2.1 (T.common_eq_center j k hjk x hx.1 hy.1)
    have hinnerD {n m : Fin 5} (hnm : n ≠ m) : Disjoint (inner n) (inner m) := by
      rcases lt_or_gt_of_ne hnm with h | h
      · exact hinnerLt n m h
      · exact (hinnerLt m n h).symm
    have hca (l : Fin 4) : T.center ≠ a l := fun h => hc (h.symm ▸ ha l)
    have hza (l : Fin 4) : z ≠ a l := fun h => hzC (h.symm ▸ ha l)
    let b : Fin 3 ⊕ Fin 3 ↪ V :=
      { toFun := Sum.elim ![z, a J, a K] ![T.center, a I, a 3]
        inj' := by
          rintro (n | n) (m | m) h <;> fin_cases n <;> fin_cases m
          · rfl
          · exact (hza J h).elim
          · exact (hza K h).elim
          · exact (hza J h.symm).elim
          · rfl
          · exact (hne (hJK) h).elim
          · exact (hza K h.symm).elim
          · exact (hne (hJK.symm) h).elim
          · rfl
          · exact (hzc h).elim
          · exact (hza I h).elim
          · exact (hza 3 h).elim
          · exact (hca J h.symm).elim
          · exact (hne (hJI) h).elim
          · exact (hne (hJ3) h).elim
          · exact (hca K h.symm).elim
          · exact (hne (hKI) h).elim
          · exact (hne (hK3) h).elim
          · exact (hzc h.symm).elim
          · exact (hca J h).elim
          · exact (hca K h).elim
          · exact (hza I h.symm).elim
          · exact (hne (hJI.symm) h).elim
          · exact (hne (hKI.symm) h).elim
          · exact (hza 3 h.symm).elim
          · exact (hne (hJ3.symm) h).elim
          · exact (hne (hK3.symm) h).elim
          · rfl
          · exact (hca I h).elim
          · exact (hca 3 h).elim
          · exact (hca I h.symm).elim
          · rfl
          · exact (hne (hI3) h).elim
          · exact (hca 3 h.symm).elim
          · exact (hne (hI3.symm) h).elim
          · rfl }
    have hb (y : Fin 3 ⊕ Fin 3) :
        b y = z ∨ b y = T.center ∨ b y ∈ Set.range a := by
      rcases y with n | n <;> fin_cases n
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨J, rfl⟩)
      · exact Or.inr (Or.inr ⟨K, rfl⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨I, rfl⟩)
      · exact Or.inr (Or.inr ⟨3, rfl⟩)
    let src : Fin 4 → Fin 4 := ![J, J, K, K]
    let dst : Fin 4 → Fin 4 := ![I, 3, I, 3]
    have hsd (n : Fin 4) : src n ≠ dst n := by
      fin_cases n
      · exact hJI
      · exact hJ3
      · exact hKI
      · exact hK3
    have hedge (n m : Fin 4) (hnm : n ≠ m) :
        s(src n, dst n) ≠ s(src m, dst m) := by
      intro he
      fin_cases n <;> fin_cases m <;> try exact hnm rfl
      all_goals simp [src, dst, hJI, hKI, hJK, hI3, hJ3, hK3,
        hJI.symm, hKI.symm, hJK.symm, hI3.symm, hJ3.symm, hK3.symm] at he
    let reg (n : Fin 9) (x : V) : Prop :=
      if hn : n.val < 5 then x ∈ inner ⟨n.val, hn⟩
      else x ∈ internalVertexSet
        (q (src ⟨n.val - 5, by have := n.isLt; omega⟩)
          (dst ⟨n.val - 5, by have := n.isLt; omega⟩))
    have hregA (n : Fin 9) {x : V} (hx : reg n x) : x ∉ Set.range b := by
      rintro ⟨l, he⟩
      have hbx := he ▸ hb l
      dsimp only [reg] at hx
      split_ifs at hx with hn
      · obtain ⟨hxI, hxc, hxz⟩ := hinner _ hx
        rcases hbx with hbx | hbx | ⟨m, hm⟩
        · exact hxz hbx
        · exact hxc hbx
        · exact (B 0).interior_not_on_cycle hxI (hm ▸ ha m)
      · rcases hbx with hbx | hbx | hbx
        · exact hqo _ _ (hsd _) hx (hbx.symm ▸ hzI)
        · exact hqo _ _ (hsd _) hx (hbx.symm ▸ hcI)
        · exact hqa _ _ (hsd _) hx hbx
    have hregD {n m : Fin 9} (hnm : n ≠ m) {x : V}
        (hnx : reg n x) (hmx : reg m x) : False := by
      dsimp only [reg] at hnx hmx
      by_cases hn : n.val < 5 <;> by_cases hm : m.val < 5
      · simp [hn] at hnx
        simp [hm] at hmx
        exact Set.disjoint_left.mp
          (hinnerD
            (fun h =>
              hnm (Fin.ext (congrArg (Fin.val : Fin 5 → ℕ) h))))
          hnx hmx
      · simp [hn] at hnx
        simp [hm] at hmx
        exact hqo _ _ (hsd _) hmx (hinner _ hnx).1
      · simp [hn] at hnx
        simp [hm] at hmx
        exact hqo _ _ (hsd _) hnx (hinner _ hmx).1
      · simp [hn] at hnx
        simp [hm] at hmx
        apply Set.disjoint_left.mp
          (hqd _ _ _ _ (hsd _) (hsd _) _) hnx hmx
        apply hedge
        intro h
        apply hnm
        apply Fin.ext
        have hv := congrArg (Fin.val : Fin 4 → ℕ) h
        change n.val - 5 = m.val - 5 at hv
        omega
    let p : ∀ n m : Fin 3, G.Walk (b (.inl n)) (b (.inr m)) :=
      Fin.cases
        (Fin.cases r.reverse (Fin.cases s (Fin.cases t.reverse (fun n => n.elim0))))
        (Fin.cases
          (Fin.cases (T.arm j).reverse (Fin.cases (q J I) (Fin.cases (q J 3) (fun n => n.elim0))))
          (Fin.cases
            (Fin.cases (T.arm k).reverse (Fin.cases (q K I) (Fin.cases (q K 3) (fun n => n.elim0))))
            (fun n => n.elim0)))
    let lab : Fin 3 → Fin 3 → Fin 9 := ![![0, 1, 2], ![3, 5, 6], ![4, 7, 8]]
    have hlab : ∀ n m l o : Fin 3, (n, m) ≠ (l, o) → lab n m ≠ lab l o := by decide
    have hpath (n m : Fin 3) : (p n m).IsPath := by
      fin_cases n <;> fin_cases m
      · exact hr.reverse
      · exact hs
      · exact ht.reverse
      · exact (T.arm_isPath j).reverse
      · exact hp J I
      · exact hp J 3
      · exact (T.arm_isPath k).reverse
      · exact hp K I
      · exact hp K 3
    have hwhere (n m : Fin 3) {x : V}
        (hx : x ∈ internalVertexSet (p n m)) : reg (lab n m) x := by
      fin_cases n <;> fin_cases m
      · change x ∈ internalVertexSet r.reverse at hx
        rw [internalVertexSet_reverse] at hx
        exact hx
      · exact hx
      · change x ∈ internalVertexSet t.reverse at hx
        rw [internalVertexSet_reverse] at hx
        exact hx
      · change x ∈ internalVertexSet (T.arm j).reverse at hx
        rw [internalVertexSet_reverse] at hx
        exact hx
      · exact hx
      · exact hx
      · change x ∈ internalVertexSet (T.arm k).reverse at hx
        rw [internalVertexSet_reverse] at hx
        exact hx
      · exact hx
      · exact hx
    apply Or.inr
    refine ⟨Model.ofBipartitePaths b p hpath (fun n m _ hx => hregA _ (hwhere n m hx)) ?_⟩
    intro n m l o hne
    exact Set.disjoint_left.mpr (fun _ hx hy =>
      hregD (hlab n m l o hne) (hwhere n m hx) (hwhere l o hy))

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- Three common cycle vertices and one further vertex in either set
already force alternation. -/
lemma alternates_of_three_common_of_fourth {A B : Set V}
    {a b c x : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∈ A ∩ B) (hb : b ∈ A ∩ B) (hc : c ∈ A ∩ B)
    (hx : x ∈ A) (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c)
    (haC : a ∈ C.vertices) (hbC : b ∈ C.vertices)
    (hcC : c ∈ C.vertices) (hxC : x ∈ C.vertices) : C.Alternates A B := by
  classical
  obtain ⟨ia, rfl⟩ := C.range_vertexAt.symm ▸ haC
  obtain ⟨ib, rfl⟩ := C.range_vertexAt.symm ▸ hbC
  obtain ⟨ic, rfl⟩ := C.range_vertexAt.symm ▸ hcC
  obtain ⟨ix, rfl⟩ := C.range_vertexAt.symm ▸ hxC
  have hidx {j k : Fin C.walk.length} (h : C.vertexAt j ≠ C.vertexAt k) : j ≠ k :=
    fun he => h (congrArg C.vertexAt he)
  let s : Finset (Fin C.walk.length) := {ia, ib, ic, ix}
  have hs : s.card = 4 := by
    simp [s, hidx hab, hidx hac, hidx hbc,
      (hidx hxa).symm, (hidx hxb).symm, (hidx hxc).symm]
  let f : Fin 4 ↪o Fin C.walk.length := s.orderEmbOfFin hs
  have hf (j : Fin 4) : f j = ia ∨ f j = ib ∨ f j = ic ∨ f j = ix := by
    simpa only [s, Finset.mem_insert, Finset.mem_singleton] using s.orderEmbOfFin_mem hs j
  have hA (j : Fin 4) : C.vertexAt (f j) ∈ A := by
    rcases hf j with h | h | h | h
    · exact h.symm ▸ ha.1
    · exact h.symm ▸ hb.1
    · exact h.symm ▸ hc.1
    · exact h.symm ▸ hx
  have hB (j : Fin 4) (hj : C.vertexAt (f j) ∉ B) : f j = ix := by
    rcases hf j with h | h | h | h
    · exact (hj (h.symm ▸ ha.2)).elim
    · exact (hj (h.symm ▸ hb.2)).elim
    · exact (hj (h.symm ▸ hc.2)).elim
    · exact h
  have hB' {j k : Fin 4} (hjk : j ≠ k)
      (hj : C.vertexAt (f j) ∉ B) : C.vertexAt (f k) ∈ B := by
    by_contra hk
    exact hjk (f.injective ((hB j hj).trans (hB k hk).symm))
  refine ⟨f 0, f 1, f 2, f 3, f.strictMono (by decide),
    f.strictMono (by decide), f.strictMono (by decide), ?_⟩
  by_cases h1 : C.vertexAt (f 1) ∈ B
  · by_cases h3 : C.vertexAt (f 3) ∈ B
    · exact Or.inl ⟨hA 0, h1, hA 2, h3⟩
    · exact Or.inr ⟨hB' (by decide : (3 : Fin 4) ≠ 0) h3, hA 1,
        hB' (by decide : (3 : Fin 4) ≠ 2) h3, hA 3⟩
  · exact Or.inr ⟨hB' (by decide : (1 : Fin 4) ≠ 0) h1, hA 1,
      hB' (by decide : (1 : Fin 4) ≠ 2) h1, hA 3⟩

/-- Without alternation, three common vertices exhaust both sets. -/
theorem eq_triple_of_threeCommon_not_alternates {A B : Set V}
    (hAC : A ⊆ C.vertices) (hBC : B ⊆ C.vertices)
    (h3 : ThreeCommon A B) (hnot : ¬C.Alternates A B) :
    ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      A = {a, b, c} ∧ B = {a, b, c} := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, ha, hb, hc⟩ := h3
  have hA : A ⊆ ({a, b, c} : Set V) := by
    intro x hx
    by_contra hmem
    have hne : x ≠ a ∧ x ≠ b ∧ x ≠ c := by simpa using hmem
    exact hnot (C.alternates_of_three_common_of_fourth hab hac hbc ha hb hc
      hx hne.1 hne.2.1 hne.2.2 (hAC ha.1) (hAC hb.1) (hAC hc.1) (hAC hx))
  have hB : B ⊆ ({a, b, c} : Set V) := by
    intro x hx
    by_contra hmem
    have hne : x ≠ a ∧ x ≠ b ∧ x ≠ c := by simpa using hmem
    apply hnot
    apply C.alternates_symm
    exact C.alternates_of_three_common_of_fourth hab hac hbc ha.symm hb.symm hc.symm
      hx hne.1 hne.2.1 hne.2.2 (hBC ha.2) (hBC hb.2) (hBC hc.2) (hBC hx)
  refine ⟨a, b, c, hab, hac, hbc, hA.antisymm ?_, hB.antisymm ?_⟩
  · intro x hx
    rcases hx with rfl | rfl | hx
    · exact ha.1
    · exact hb.1
    · exact (Set.mem_singleton_iff.mp hx).symm ▸ hc.1
  · intro x hx
    rcases hx with rfl | rfl | hx
    · exact ha.2
    · exact hb.2
    · exact (Set.mem_singleton_iff.mp hx).symm ▸ hc.2

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

lemma alternates_mono {A B A' B' : Set V} (hA : A ⊆ A') (hB : B ⊆ B')
    (h : C.Alternates A B) : C.Alternates A' B' := by
  obtain ⟨i, j, k, l, hij, hjk, hkl, h | h⟩ := h
  · exact ⟨i, j, k, l, hij, hjk, hkl, Or.inl ⟨hA h.1, hB h.2.1, hA h.2.2.1, hB h.2.2.2⟩⟩
  · exact ⟨i, j, k, l, hij, hjk, hkl, Or.inr ⟨hB h.1, hA h.2.1, hB h.2.2.1, hA h.2.2.2⟩⟩

/-- A pair alternates with a set exactly when the set meets both open
arcs cut out by the pair. -/
lemma alternates_pair_iff {A : Set V} (i j : Fin C.walk.length) (hij : i < j) :
    C.Alternates A {C.vertexAt i, C.vertexAt j} ↔
      ∃ x y : Fin C.walk.length, C.vertexAt x ∈ A ∧ C.vertexAt y ∈ A ∧
        i < x ∧ x < j ∧ (y < i ∨ j < y) := by
  have hmem (k : Fin C.walk.length) :
      C.vertexAt k ∈ ({C.vertexAt i, C.vertexAt j} : Set V) ↔ k = i ∨ k = j := by
    simp
  constructor
  · rintro ⟨a, b, c, d, hab, hbc, hcd, h | h⟩
    · have hb := (hmem b).mp h.2.1
      have hd := (hmem d).mp h.2.2.2
      rcases hb with rfl | rfl <;> rcases hd with rfl | rfl <;> try omega
      exact ⟨c, a, h.2.2.1, h.1, hbc, hcd, Or.inl hab⟩
    · have ha := (hmem a).mp h.1
      have hc := (hmem c).mp h.2.2.1
      rcases ha with rfl | rfl <;> rcases hc with rfl | rfl <;> try omega
      exact ⟨b, d, h.2.1, h.2.2.2, hab, hbc, Or.inr hcd⟩
  · rintro ⟨x, y, hx, hy, hix, hxj, hyi | hjy⟩
    · exact ⟨y, i, x, j, hyi, hix, hxj, Or.inl ⟨hy, by simp, hx, by simp⟩⟩
    · exact ⟨i, x, j, y, hix, hxj, hjy, Or.inr ⟨by simp, hx, by simp, hy⟩⟩

/-- An alternating relation has a witness using just two points of its
second set. -/
lemma exists_pair_subset_alternates {A B : Set V} (h : C.Alternates A B) :
    ∃ i j : Fin C.walk.length, i < j ∧ C.vertexAt i ∈ B ∧ C.vertexAt j ∈ B ∧
      C.Alternates A {C.vertexAt i, C.vertexAt j} := by
  obtain ⟨i, j, k, l, hij, hjk, hkl, h | h⟩ := h
  · exact ⟨j, l, lt_trans hjk hkl, h.2.1, h.2.2.2,
      i, j, k, l, hij, hjk, hkl, Or.inl ⟨h.1, by simp, h.2.2.1, by simp⟩⟩
  · exact ⟨i, k, lt_trans hij hjk, h.1, h.2.2.1,
      i, j, k, l, hij, hjk, hkl, Or.inr ⟨by simp, h.2.1, by simp, h.2.2.2⟩⟩

/-- If two sets do not alternate, any set alternating with both contains
a pair still alternating with both. Choose points in the disjoint open
arcs of two noncrossing witnessing pairs. -/
theorem exists_pair_alternating_both {A L R : Set V}
    (hAL : C.Alternates A L) (hAR : C.Alternates A R)
    (hLR : ¬C.Alternates L R) :
    ∃ x y : V, x ∈ A ∧ y ∈ A ∧ x ≠ y ∧
      C.Alternates {x, y} L ∧ C.Alternates {x, y} R := by
  classical
  obtain ⟨i, j, hij, hiL, hjL, hL⟩ := C.exists_pair_subset_alternates hAL
  obtain ⟨k, l, hkl, hkR, hlR, hR⟩ := C.exists_pair_subset_alternates hAR
  obtain ⟨u, v, huA, hvA, hiu, huj, hv⟩ := (C.alternates_pair_iff i j hij).mp hL
  obtain ⟨w, z, hwA, hzA, hkw, hwl, hz⟩ := (C.alternates_pair_iff k l hkl).mp hR
  have hcross : ¬(i < k ∧ k < j ∧ j < l) := by
    rintro ⟨hik, hkj, hjl⟩
    exact hLR ⟨i, k, j, l, hik, hkj, hjl, Or.inl ⟨hiL, hkR, hjL, hlR⟩⟩
  have hcross' : ¬(k < i ∧ i < l ∧ l < j) := by
    rintro ⟨hki, hil, hlj⟩
    exact hLR ⟨k, i, l, j, hki, hil, hlj, Or.inr ⟨hkR, hiL, hlR, hjL⟩⟩
  have horder : j ≤ k ∨ l ≤ i ∨ (i ≤ k ∧ l ≤ j) ∨ (k ≤ i ∧ j ≤ l) := by omega
  have mk (x y : Fin C.walk.length) (hxA : C.vertexAt x ∈ A) (hyA : C.vertexAt y ∈ A)
      (hxL : (i < x ∧ x < j ∧ (y < i ∨ j < y)) ∨
        (i < y ∧ y < j ∧ (x < i ∨ j < x)))
      (hxR : (k < x ∧ x < l ∧ (y < k ∨ l < y)) ∨
        (k < y ∧ y < l ∧ (x < k ∨ l < x))) :
      ∃ x y : V, x ∈ A ∧ y ∈ A ∧ x ≠ y ∧
        C.Alternates {x, y} L ∧ C.Alternates {x, y} R := by
    have hxy : C.vertexAt x ≠ C.vertexAt y := by
      intro he
      have he' := C.vertexAt.injective he
      subst y
      rcases hxL with ⟨_, _, h | h⟩ | ⟨_, _, h | h⟩ <;> omega
    refine ⟨C.vertexAt x, C.vertexAt y, hxA, hyA, hxy, ?_, ?_⟩
    · apply C.alternates_mono (Set.Subset.rfl) (show {C.vertexAt i, C.vertexAt j} ⊆ L by
        intro a ha; rcases ha with rfl | ha
        · exact hiL
        · exact (Set.mem_singleton_iff.mp ha).symm ▸ hjL)
      apply (C.alternates_pair_iff i j hij).mpr
      rcases hxL with ⟨hix, hxj, hy⟩ | ⟨hiy, hyj, hx⟩
      · exact ⟨x, y, by simp, by simp, hix, hxj, hy⟩
      · exact ⟨y, x, by simp, by simp, hiy, hyj, hx⟩
    · apply C.alternates_mono (Set.Subset.rfl) (show {C.vertexAt k, C.vertexAt l} ⊆ R by
        intro a ha; rcases ha with rfl | ha
        · exact hkR
        · exact (Set.mem_singleton_iff.mp ha).symm ▸ hlR)
      apply (C.alternates_pair_iff k l hkl).mpr
      rcases hxR with ⟨hkx, hxl, hy⟩ | ⟨hky, hyl, hx⟩
      · exact ⟨x, y, by simp, by simp, hkx, hxl, hy⟩
      · exact ⟨y, x, by simp, by simp, hky, hyl, hx⟩
  rcases horder with hjk | hli | ⟨hik, hlj⟩ | ⟨hki, hjl⟩
  · exact mk u w huA hwA
      (Or.inl ⟨hiu, huj, Or.inr (lt_of_le_of_lt hjk hkw)⟩)
      (Or.inr ⟨hkw, hwl, Or.inl (lt_of_lt_of_le huj hjk)⟩)
  · exact mk u w huA hwA
      (Or.inl ⟨hiu, huj, Or.inl (lt_of_lt_of_le hwl hli)⟩)
      (Or.inr ⟨hkw, hwl, Or.inr (lt_of_le_of_lt hli hiu)⟩)
  · apply mk w v hwA hvA
    · exact Or.inl ⟨lt_of_le_of_lt hik hkw, lt_of_lt_of_le hwl hlj, hv⟩
    · refine Or.inl ⟨hkw, hwl, ?_⟩
      rcases hv with hv | hv
      · exact Or.inl (lt_of_lt_of_le hv hik)
      · exact Or.inr (lt_of_le_of_lt hlj hv)
  · apply mk u z huA hzA
    · refine Or.inl ⟨hiu, huj, ?_⟩
      rcases hz with hz | hz
      · exact Or.inl (lt_of_lt_of_le hz hki)
      · exact Or.inr (lt_of_le_of_lt hjl hz)
    · exact Or.inl ⟨lt_of_le_of_lt hki hiu, lt_of_lt_of_le huj hjl, hz⟩

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u v
open _root_.SimpleGraph
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- Shrink a finite cyclic family one set at a time. At each step the
chosen pair preserves alternation with both current neighbors; shrinking
sets cannot introduce alternation between previously compatible neighbors. -/
theorem exists_pairs_preserving_successive_alternation
    {ι : Type v} [Fintype ι] (σ : Equiv.Perm ι) (A : ι → Set V)
    (hA : ∀ i, C.Alternates (A i) (A (σ i)))
    (hN : ∀ i, ¬C.Alternates (A (σ.symm i)) (A (σ i))) :
    ∃ P : ι → Set V, (∀ i, P i ⊆ A i) ∧
      (∀ i, ∃ x y : V, x ≠ y ∧ P i = {x, y}) ∧
      ∀ i, C.Alternates (P i) (P (σ i)) := by
  classical
  have hfix (i : ι) : σ i ≠ i := by
    intro hi
    have hb : σ.symm i = i := by
      apply σ.injective
      simpa only [σ.apply_symm_apply] using hi.symm
    exact hN i (by simpa only [hb, hi] using hA i)
  have aux (s : Finset ι) :
      ∃ F : ι → Set V, (∀ i, F i ⊆ A i) ∧
        (∀ i, C.Alternates (F i) (F (σ i))) ∧
        ∀ i ∈ s, ∃ x y : V, x ≠ y ∧ F i = {x, y} := by
    induction s using Finset.induction_on with
    | empty => exact ⟨A, fun _ => Set.Subset.rfl, hA, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨F, hF, hE, hP⟩ := ih
      have hprev : C.Alternates (F i) (F (σ.symm i)) :=
        C.alternates_symm (by simpa only [σ.apply_symm_apply] using hE (σ.symm i))
      have hneighbors : ¬C.Alternates (F (σ.symm i)) (F (σ i)) :=
        fun h => hN i (C.alternates_mono (hF _) (hF _) h)
      obtain ⟨x, y, hx, hy, hxy, hleft, hright⟩ :=
        C.exists_pair_alternating_both hprev (hE i) hneighbors
      let F' : ι → Set V := Function.update F i {x, y}
      refine ⟨F', ?_, ?_, ?_⟩
      · intro j a ha
        by_cases hj : j = i
        · subst j
          have ha' : a = x ∨ a = y := by simpa [F'] using ha
          rcases ha' with rfl | rfl
          · exact hF i hx
          · exact hF i hy
        · exact hF j (by simpa [F', hj] using ha)
      · intro j
        by_cases hj : j = i
        · subst j
          simpa [F', hfix i] using hright
        · by_cases he : σ j = i
          · have hj' : j = σ.symm i := (σ.eq_symm_apply).mpr he
            have hleft' : C.Alternates (F j) {x, y} := by
              simpa only [hj'] using C.alternates_symm hleft
            simpa only [F', he, Function.update_self, Function.update_of_ne hj] using hleft'
          · simpa [F', hj, he] using hE j
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact ⟨x, y, hxy, Function.update_self _ _ _⟩
        · have hji : j ≠ i := fun he => hi (he ▸ hj)
          obtain ⟨u, v, huv, huv'⟩ := hP j hj
          exact ⟨u, v, huv, by simpa [F', hji] using huv'⟩
  obtain ⟨P, hP, hE, hpair⟩ := aux Finset.univ
  exact ⟨P, hP, fun i => hpair i (Finset.mem_univ i), hE⟩

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- Every edge of a chordless conflict cycle of length at least four is
witnessed by alternation. A conflict witnessed only by three common
attachments would give equal attachment sets and hence an extra chord. -/
theorem alternates_successive_of_isChordless
    (D : Cycle C.conflictGraph) (hD : D.walk.IsChordless)
    (hlen : 4 ≤ D.walk.length) (i : Fin D.walk.length) :
    C.Alternates (D.vertexAt i).attachments
      (D.vertexAt ⟨(i.val + 1) % D.walk.length,
        Nat.mod_lt _ (by omega)⟩).attachments := by
  classical
  let n := D.walk.length
  have hn : 4 ≤ n := hlen
  have hin : i.val < n := i.isLt
  let j : Fin D.walk.length := ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  let k : Fin D.walk.length := ⟨(i.val + 2) % n, Nat.mod_lt _ (by omega)⟩
  have hkn : k.val < n := k.isLt
  have hjn : j.val < n := j.isLt
  have hcases :
      (j.val = i.val + 1 ∧ k.val = i.val + 2) ∨
      (i.val + 2 = n ∧ j.val + 1 = n ∧ k.val = 0) ∨
      (i.val + 1 = n ∧ j.val = 0 ∧ k.val = 1) := by
    by_cases hlt : i.val + 2 < n
    · exact Or.inl ⟨Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hlt⟩
    · by_cases he : i.val + 2 = n
      · right; left
        refine ⟨he, ?_, ?_⟩
        · change (i.val + 1) % n + 1 = n
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
        · change (i.val + 2) % n = 0
          rw [he, Nat.mod_self]
      · right; right
        have he1 : i.val + 1 = n := by omega
        refine ⟨he1, ?_, ?_⟩
        · change (i.val + 1) % n = 0
          rw [he1, Nat.mod_self]
        · change (i.val + 2) % n = 1
          have he2 : i.val + 2 = n + 1 := by omega
          rw [he2]
          simp [Nat.mod_eq_of_lt (show 1 < n by omega)]
  have hij : i ≠ j := by
    intro he
    have hv := congrArg Fin.val he
    rcases hcases with h | h | h <;> omega
  have hik : i ≠ k := by
    intro he
    have hv := congrArg Fin.val he
    rcases hcases with h | h | h <;> omega
  have hjk : j ≠ k := by
    intro he
    have hv := congrArg Fin.val he
    rcases hcases with h | h | h <;> omega
  have hjnext : (j.val + 1) % n = k.val := by
    rcases hcases with h | h | h
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [h.2.1, Nat.mod_self, h.2.2]
    · rw [h.2.1, Nat.zero_add, Nat.mod_eq_of_lt (by omega), h.2.2]
  have hknext : (k.val + 1) % n ≠ i.val := by
    by_cases hk : k.val + 1 < n
    · rw [Nat.mod_eq_of_lt hk]
      rcases hcases with h | h | h <;> omega
    · have hk' : k.val + 1 = n := by omega
      rw [hk', Nat.mod_self]
      rcases hcases with h | h | h <;> omega
  have hadj : C.conflictGraph.Adj (D.vertexAt i) (D.vertexAt j) :=
    (D.adj_vertexAt_iff_of_isChordless hD i j).mpr (Or.inl rfl)
  have hadj' : C.conflictGraph.Adj (D.vertexAt j) (D.vertexAt k) :=
    (D.adj_vertexAt_iff_of_isChordless hD j k).mpr (Or.inl hjnext)
  change C.Alternates (D.vertexAt i).attachments (D.vertexAt j).attachments
  by_contra hnot
  have hthree := ((C.conflictGraph_adj _ _).mp hadj).2.resolve_left hnot
  obtain ⟨a, b, c, _, _, _, hi, hj⟩ := C.eq_triple_of_threeCommon_not_alternates
    (D.vertexAt i).attachments_subset (D.vertexAt j).attachments_subset hthree hnot
  have hatt : (D.vertexAt i).attachments = (D.vertexAt j).attachments := hi.trans hj.symm
  have hconf : (D.vertexAt i).Conflicts (D.vertexAt k) := by
    change C.Alternates (D.vertexAt i).attachments (D.vertexAt k).attachments ∨
      ThreeCommon (D.vertexAt i).attachments (D.vertexAt k).attachments
    rw [hatt]
    exact ((C.conflictGraph_adj _ _).mp hadj').2
  have hchord := (C.conflictGraph_adj _ _).mpr
    ⟨fun he => hik (D.vertexAt.injective he), hconf⟩
  rcases (D.adj_vertexAt_iff_of_isChordless hD i k).mp hchord with he | he
  · exact hjk (Fin.ext he)
  · exact hknext he

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor Fin.NatCast
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- Replace every bridge of a long chordless conflict cycle by an actual
route. The routes are internally disjoint and their endpoint pairs
alternate exactly at consecutive positions of the original conflict cycle. -/
theorem exists_routes_of_isChordless_conflict_cycle
    (D : Cycle C.conflictGraph) (hD : D.walk.IsChordless)
    (hlen : 4 ≤ D.walk.length) :
    ∃ x y : Fin D.walk.length → V,
      ∃ routes : ∀ i, (D.vertexAt i).Route (x i) (y i),
        (∀ i j, i ≠ j →
          (C.Alternates {x i, y i} {x j, y j} ↔
            finRotate D.walk.length i = j ∨ finRotate D.walk.length j = i)) ∧
        ∀ i j, i ≠ j → Disjoint (internalVertexSet (routes i).walk)
          (internalVertexSet (routes j).walk) := by
  classical
  let n := D.walk.length
  have hn : 4 ≤ n := hlen
  let : NeZero n := ⟨by omega⟩
  let σ : Equiv.Perm (Fin D.walk.length) := finRotate n
  have hval (i : Fin D.walk.length) : (σ i).val = (i.val + 1) % n := by
    change (finRotate n i).val = (i.val + 1) % n
    rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < n by omega)]
  have hstep (r : ℕ) (hr : 0 < r) (hrn : r < n) (i : Fin n) : i + (r : Fin n) ≠ i := by
    intro he
    have he' : (r : Fin n) = 0 := add_left_cancel (he.trans (add_zero i).symm)
    have hv := congrArg Fin.val he'
    simp only [Fin.val_natCast, Fin.val_zero, Nat.mod_eq_of_lt hrn] at hv
    omega
  have h1 (i : Fin D.walk.length) : σ i ≠ i := by
    change finRotate n i ≠ i
    rw [finRotate_apply]
    exact hstep 1 (by omega) (by omega) i
  have h2 (i : Fin D.walk.length) : σ (σ i) ≠ i := by
    change finRotate n (finRotate n i) ≠ i
    simp only [finRotate_apply, add_assoc, one_add_one_eq_two]
    exact hstep 2 (by omega) (by omega) i
  have h3 (i : Fin D.walk.length) : σ (σ (σ i)) ≠ i := by
    have he : (1 : Fin n) + (1 + 1) = 3 := by
      apply Fin.ext
      change (1 % n + (1 % n + 1 % n) % n) % n = 3 % n
      rw [Nat.mod_eq_of_lt (show 1 < n by omega),
        Nat.mod_eq_of_lt (show 1 + 1 < n by omega)]
    change finRotate n (finRotate n (finRotate n i)) ≠ i
    simp only [finRotate_apply, add_assoc, he]
    exact hstep 3 (by omega) (by omega) i
  let A (i : Fin D.walk.length) : Set V := (D.vertexAt i).attachments
  have hA (i : Fin D.walk.length) : C.Alternates (A i) (A (σ i)) := by
    have he : σ i = ⟨(i.val + 1) % D.walk.length, Nat.mod_lt _ (by omega)⟩ :=
      Fin.ext (hval i)
    simpa only [A, he] using C.alternates_successive_of_isChordless D hD hlen i
  have hN (i : Fin D.walk.length) : ¬C.Alternates (A (σ.symm i)) (A (σ i)) := by
    intro h
    have hne : σ.symm i ≠ σ i := by
      intro he
      apply h2 i
      simpa only [σ.apply_symm_apply] using (congrArg σ he).symm
    have hadj := (C.conflictGraph_adj _ _).mpr
      ⟨fun he => hne (D.vertexAt.injective he), Or.inl h⟩
    rcases (D.adj_vertexAt_iff_of_isChordless hD (σ.symm i) (σ i)).mp hadj with he | he
    · have he' : σ (σ.symm i) = σ i := Fin.ext ((hval _).trans he)
      exact h1 i (by simpa only [σ.apply_symm_apply] using he'.symm)
    · have he' : σ (σ i) = σ.symm i := Fin.ext ((hval _).trans he)
      exact h3 i ((congrArg σ he').trans (σ.apply_symm_apply i))
  obtain ⟨P, hP, hpair, hE⟩ := C.exists_pairs_preserving_successive_alternation σ A hA hN
  choose x y hxy heq using hpair
  have hx (i : Fin D.walk.length) : x i ∈ (D.vertexAt i).attachments :=
    hP i (by rw [heq i]; simp)
  have hy (i : Fin D.walk.length) : y i ∈ (D.vertexAt i).attachments :=
    hP i (by rw [heq i]; simp)
  let routes (i : Fin D.walk.length) : (D.vertexAt i).Route (x i) (y i) :=
    (D.vertexAt i).route (hx i) (hy i) (hxy i)
  refine ⟨x, y, routes, ?_, ?_⟩
  · intro i j hij
    rw [← heq i, ← heq j]
    constructor
    · intro h
      have hadj := (C.conflictGraph_adj _ _).mpr
        ⟨fun he => hij (D.vertexAt.injective he), Or.inl (C.alternates_mono (hP i) (hP j) h)⟩
      rcases (D.adj_vertexAt_iff_of_isChordless hD i j).mp hadj with he | he
      · exact Or.inl (Fin.ext ((hval i).trans he))
      · exact Or.inr (Fin.ext ((hval j).trans he))
    · rintro (he | he)
      · exact he ▸ hE i
      · exact C.alternates_symm (he ▸ hE j)
  · intro i j hij
    exact (routes i).internally_disjoint (routes j) (fun h => hij (D.vertexAt.injective h))

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- Alternation is witnessed by two two-element subsets. -/
lemma exists_finset_pairs_alternating {A B : Set V} (h : C.Alternates A B) :
    ∃ s t : Finset V, s.card = 2 ∧ t.card = 2 ∧
      (s : Set V) ⊆ A ∧ (t : Set V) ⊆ B ∧ C.Alternates s t := by
  classical
  obtain ⟨i, j, hij, hiB, hjB, hB⟩ := C.exists_pair_subset_alternates h
  obtain ⟨k, l, hkl, hkA, hlA, hA⟩ :=
    C.exists_pair_subset_alternates (C.alternates_symm hB)
  have hij' : C.vertexAt i ≠ C.vertexAt j := C.vertexAt.injective.ne hij.ne
  have hkl' : C.vertexAt k ≠ C.vertexAt l := C.vertexAt.injective.ne hkl.ne
  refine ⟨{C.vertexAt k, C.vertexAt l}, {C.vertexAt i, C.vertexAt j},
    by simp [hkl'], by simp [hij'], ?_, ?_, ?_⟩
  · intro x hx
    have hx' : x = C.vertexAt k ∨ x = C.vertexAt l := by simpa using hx
    rcases hx' with rfl | rfl
    · exact hkA
    · exact hlA
  · intro x hx
    have hx' : x = C.vertexAt i ∨ x = C.vertexAt j := by simpa using hx
    rcases hx' with rfl | rfl
    · exact hiB
    · exact hjB
  · simpa using C.alternates_symm hA

/-- Three pairwise alternating sets retain all three alternating relations
after keeping at most four points in each set. The simultaneous choice
uses at most twelve distinct cycle vertices in total. -/
theorem exists_small_subsets_of_pairwise_alternates (A : Fin 3 → Set V)
    (hA : ∀ i j, i ≠ j → C.Alternates (A i) (A j)) :
    ∃ s : Fin 3 → Finset V,
      (∀ i, (s i : Set V) ⊆ A i) ∧
      (∀ i, 2 ≤ (s i).card ∧ (s i).card ≤ 4) ∧
      (∀ i j, i ≠ j → C.Alternates (s i) (s j)) ∧
      ((s 0 : Set V) ∪ (s 1 : Set V) ∪ (s 2 : Set V)).ncard ≤ 12 := by
  classical
  obtain ⟨s01, t01, hs01, ht01, hS01, hT01, h01⟩ :=
    C.exists_finset_pairs_alternating (hA 0 1 (by decide))
  obtain ⟨s02, t02, hs02, ht02, hS02, hT02, h02⟩ :=
    C.exists_finset_pairs_alternating (hA 0 2 (by decide))
  obtain ⟨s12, t12, hs12, ht12, hS12, hT12, h12⟩ :=
    C.exists_finset_pairs_alternating (hA 1 2 (by decide))
  let s : Fin 3 → Finset V := ![s01 ∪ s02, t01 ∪ s12, t02 ∪ t12]
  have hsub (i : Fin 3) : (s i : Set V) ⊆ A i := by
    fin_cases i
    · intro x hx
      exact (Finset.mem_union.mp hx).elim (fun h => hS01 h) (fun h => hS02 h)
    · intro x hx
      exact (Finset.mem_union.mp hx).elim (fun h => hT01 h) (fun h => hS12 h)
    · intro x hx
      exact (Finset.mem_union.mp hx).elim (fun h => hT02 h) (fun h => hT12 h)
  have hsize (i : Fin 3) : 2 ≤ (s i).card ∧ (s i).card ≤ 4 := by
    fin_cases i
    · change 2 ≤ (s01 ∪ s02).card ∧ (s01 ∪ s02).card ≤ 4
      have hle := Finset.card_le_card (Finset.subset_union_left : s01 ⊆ s01 ∪ s02)
      have hge := Finset.card_union_le s01 s02
      omega
    · change 2 ≤ (t01 ∪ s12).card ∧ (t01 ∪ s12).card ≤ 4
      have hle := Finset.card_le_card (Finset.subset_union_left : t01 ⊆ t01 ∪ s12)
      have hge := Finset.card_union_le t01 s12
      omega
    · change 2 ≤ (t02 ∪ t12).card ∧ (t02 ∪ t12).card ≤ 4
      have hle := Finset.card_le_card (Finset.subset_union_left : t02 ⊆ t02 ∪ t12)
      have hge := Finset.card_union_le t02 t12
      omega
  have h01' : C.Alternates (s 0) (s 1) :=
    C.alternates_mono (fun _ hx => Finset.mem_union_left _ hx)
      (fun _ hx => Finset.mem_union_left _ hx) h01
  have h02' : C.Alternates (s 0) (s 2) :=
    C.alternates_mono (fun _ hx => Finset.mem_union_right _ hx)
      (fun _ hx => Finset.mem_union_left _ hx) h02
  have h12' : C.Alternates (s 1) (s 2) :=
    C.alternates_mono (fun _ hx => Finset.mem_union_right _ hx)
      (fun _ hx => Finset.mem_union_right _ hx) h12
  refine ⟨s, hsub, hsize, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact h01'
    · exact h02'
    · exact C.alternates_symm h01'
    · exact (hij rfl).elim
    · exact h12'
    · exact C.alternates_symm h02'
    · exact C.alternates_symm h12'
    · exact (hij rfl).elim
  · simp only [← Finset.coe_union, Set.ncard_coe_finset]
    have h01 := Finset.card_union_le (s 0) (s 1)
    have h012 := Finset.card_union_le (s 0 ∪ s 1) (s 2)
    have h0 := (hsize 0).2
    have h1 := (hsize 1).2
    have h2 := (hsize 2).2
    omega

end GraphFormalization.CycleBridge.Cycle

namespace SimpleGraph.Walk
universe u
open GraphFormalization.TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} {a b x y : V}

/-- Two internal vertices of a simple path can be joined without visiting
either endpoint of the original path. -/
theorem IsPath.exists_path_in_internal {p : G.Walk a b} (hp : p.IsPath)
    (hx : x ∈ internalVertexSet p) (hy : y ∈ internalVertexSet p) :
    ∃ q : G.Walk x y, q.IsPath ∧
      ∀ z ∈ q.support, z ∈ internalVertexSet p := by
  classical
  induction p with
  | nil =>
      exact (hx.2.1 (by simpa using hx.1)).elim
  | @cons a c b h p ih =>
    obtain ⟨hp, ha⟩ := (cons_isPath_iff h p).mp hp
    have hxP : x ∈ p.support :=
      (List.mem_cons.mp hx.1).resolve_left hx.2.1
    have hyP : y ∈ p.support :=
      (List.mem_cons.mp hy.1).resolve_left hy.2.1
    have lift {z : V} (hz : z ∈ p.support) (hzb : z ≠ b) :
        z ∈ internalVertexSet (cons h p) :=
      ⟨List.mem_cons_of_mem _ hz, fun he => ha (he ▸ hz), hzb⟩
    by_cases hxc : x = c
    · subst x
      refine ⟨p.takeUntil y hyP, hp.takeUntil hyP, ?_⟩
      intro z hz
      have hzP : z ∈ p.support := by
        have hz' :
            z ∈ ((p.takeUntil y hyP).append
              (p.dropUntil y hyP)).support :=
          (Walk.mem_support_append_iff _ _).2 (Or.inl hz)
        rw [Walk.take_spec p hyP] at hz'
        exact hz'
      exact lift hzP
        (fun he =>
          endpoint_notMem_support_takeUntil
            hp hyP hy.2.2.symm (he ▸ hz))
    by_cases hyc : y = c
    · subst y
      refine ⟨(p.takeUntil x hxP).reverse,
        (hp.takeUntil hxP).reverse, ?_⟩
      intro z hz
      have hz' : z ∈ (p.takeUntil x hxP).support := by
        simpa only [support_reverse, List.mem_reverse] using hz
      have hzP : z ∈ p.support := by
        have hz'' :
            z ∈ ((p.takeUntil x hxP).append
              (p.dropUntil x hxP)).support :=
          (Walk.mem_support_append_iff _ _).2 (Or.inl hz')
        rw [Walk.take_spec p hxP] at hz''
        exact hz''
      exact lift hzP
        (fun he =>
          endpoint_notMem_support_takeUntil
            hp hxP hx.2.2.symm (he ▸ hz'))
    obtain ⟨q, hq, hsub⟩ :=
      ih hp ⟨hxP, hxc, hx.2.2⟩ ⟨hyP, hyc, hy.2.2⟩
    exact ⟨q, hq,
      fun z hz => lift (hsub z hz).1 (hsub z hz).2.2⟩
end SimpleGraph.Walk

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- A route between the interiors of complementary cycle arcs gives a
three-arm fan. Split one arc at the first route endpoint and join the
other endpoint to the third terminal inside the other arc. -/
private theorem exists_fan_across_arcs (a : Fin 3 ↪ V) {B : C.Bridge}
    (p : G.Walk (a 0) (a 1)) (q : G.Walk (a 1) (a 0))
    (hp : p.IsPath) (hq : q.IsPath)
    (hpC : ∀ z ∈ p.support, z ∈ C.vertices)
    (hqC : ∀ z ∈ q.support, z ∈ C.vertices)
    (hmeet : ∀ z ∈ p.support, z ∈ q.support → z = a 0 ∨ z = a 1)
    {x y : V} (hx : x ∈ internalVertexSet p)
    (hy : y ∈ internalVertexSet q) (ha2 : a 2 ∈ internalVertexSet q)
    (R : B.Route x y) :
    x ∉ Set.range a ∧ ∃ r : ∀ i, G.Walk x (a i),
      (∀ i, (r i).IsPath) ∧
      (∀ i z, z ∈ (r i).support → z ∈ C.vertices ∨ z ∈ B.interior) ∧
      ∀ i j, i ≠ j → ∀ z ∈ (r i).support, z ∈ (r j).support → z = x := by
  classical
  have disj {z : V} (hzp : z ∈ p.support) (hzq : z ∈ internalVertexSet q) : False :=
    (hmeet z hzp hzq.1).elim hzq.2.2 hzq.2.1
  have hxA : x ∉ Set.range a := by
    rintro ⟨i, hi⟩
    fin_cases i
    · exact hx.2.1 hi.symm
    · exact hx.2.2 hi.symm
    · exact disj hx.1 (hi ▸ ha2)
  obtain ⟨t, ht, htq⟩ := hq.exists_path_in_internal hy ha2
  have hRt : (R.walk.append t).IsPath := by
    apply R.isPath.append_of_common_eq ht
    intro z hzR hzt
    rcases (R.on_cycle_iff_endpoint hzR).mp (hqC z (htq z hzt).1) with h | h
    · exact (disj (h.symm ▸ hx.1) (htq z hzt)).elim
    · exact h
  let p0 := p.takeUntil x hx.1
  let p1 := p.dropUntil x hx.1
  have hsplit : p0.append p1 = p := p.take_spec hx.1
  have hsplitPath : (p0.append p1).IsPath := hsplit.symm ▸ hp
  have hp0 : p0.support ⊆ p.support := by
    intro z hz
    rw [← hsplit]
    exact (Walk.mem_support_append_iff p0 p1).2 (Or.inl hz)

  have hp1 : p1.support ⊆ p.support := by
    intro z hz
    rw [← hsplit]
    exact (Walk.mem_support_append_iff p0 p1).2 (Or.inr hz)
  have h01 {z : V} (h0 : z ∈ p0.support) (h1 : z ∈ p1.support) : z = x := by
    by_contra hne
    exact hsplitPath.ne_of_mem_support_of_append hne h0 h1 rfl
  have hpt {z : V} (hzp : z ∈ p.support)
      (hzt : z ∈ (R.walk.append t).support) : z = x := by
    rcases (Walk.mem_support_append_iff _ _).mp hzt with hzR | hzt
    · rcases (R.on_cycle_iff_endpoint hzR).mp (hpC z hzp) with he | he
      · exact he
      · exact (disj hzp (he.symm ▸ hy)).elim
    · exact (disj hzp (htq z hzt)).elim
  let r : ∀ i : Fin 3, G.Walk x (a i) :=
    Fin.cases p0.reverse (Fin.cases p1 (Fin.cases (R.walk.append t) (fun i => i.elim0)))
  have hr0 {z : V} (hz : z ∈ (r 0).support) : z ∈ p0.support := by
    change z ∈ p0.reverse.support at hz
    simpa only [Walk.support_reverse, List.mem_reverse] using hz
  refine ⟨hxA, r, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact (hp.takeUntil hx.1).reverse
    · exact hp.dropUntil hx.1
    · exact hRt
  · intro i z hz
    fin_cases i
    · apply Or.inl
      exact hpC z (hp0 (hr0 hz))
    · exact Or.inl (hpC z (hp1 hz))
    · rcases (Walk.mem_support_append_iff _ _).mp hz with hzR | hzt
      · by_cases hzx : z = x
        · exact Or.inl (hzx.symm ▸ hpC x hx.1)
        by_cases hzy : z = y
        · exact Or.inl (hzy.symm ▸ hqC y hy.1)
        exact Or.inr (R.internal_mem z hzR hzx hzy)
      · exact Or.inl (hqC z (htq z hzt).1)
  · intro i j hij z hi hj
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact h01 (hr0 hi) hj
    · exact hpt (hp0 (hr0 hi)) hj
    · exact h01 (hr0 hj) hi
    · exact (hij rfl).elim
    · exact hpt (hp1 hi) hj
    · exact hpt (hp0 (hr0 hj)) hi
    · exact hpt (hp1 hj) hi
    · exact (hij rfl).elim

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- Two bridge tripods and a third fan whose vertices avoid the interiors
of those bridges give the nine paths of a subdivision of `K₃,₃`. -/
private theorem hasTopologicalMinor_K33_of_two_tripods_and_fan
    (B : Fin 3 ↪ C.Bridge) (a : Fin 3 ↪ V)
    (ha : ∀ i : Fin 2, ∀ j, a j ∈ (B i.castSucc).attachments)
    {x : V} (hxC : x ∈ C.vertices) (hxA : x ∉ Set.range a)
    (r : ∀ j, G.Walk x (a j)) (hr : ∀ j, (r j).IsPath)
    (hrC : ∀ j z, z ∈ (r j).support → z ∈ C.vertices ∨ z ∈ (B 2).interior)
    (hrmeet : ∀ i j, i ≠ j → ∀ z ∈ (r i).support, z ∈ (r j).support → z = x) :
    HasTopologicalMinor G K33 := by
  classical
  let T (i : Fin 2) : (B i.castSucc).Tripod a :=
    Classical.choice ((B i.castSucc).exists_tripod a (ha i))
  have haC (j : Fin 3) : a j ∈ C.vertices := (B 0).attachments_subset (ha 0 j)
  have hout (i : Fin 2) (j : Fin 3) {z : V} (hz : z ∈ (r j).support) :
      z ∉ (B i.castSucc).interior := by
    intro hzi
    rcases hrC j z hz with hC | hB
    · exact (B i.castSucc).interior_not_on_cycle hzi hC
    · exact Set.disjoint_left.mp (Bridge.interiors_disjoint
        (B.injective.ne (ne_of_lt i.castSucc_lt_last))) hzi hB
  let c : Fin 3 → V := Fin.cases (T 0).center (Fin.cases (T 1).center (fun _ => x))
  have hc0 : (T 0).center ≠ (T 1).center := by
    intro h
    have he := B.injective (Bridge.eq_of_common_interior (T 0).center_mem
      (h.symm ▸ (T 1).center_mem))
    exact (by decide : (0 : Fin 3) ≠ 1) he
  have hcx (i : Fin 2) : (T i).center ≠ x :=
    fun he => (T i).center_not_on_cycle (he.symm ▸ hxC)
  have hc : Function.Injective c := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hc0 h).elim
    · exact (hcx 0 h).elim
    · exact (hc0 h.symm).elim
    · rfl
    · exact (hcx 1 h).elim
    · exact (hcx 0 h.symm).elim
    · exact (hcx 1 h.symm).elim
    · rfl
  have hcA (i j : Fin 3) : c i ≠ a j := by
    fin_cases i
    · intro he
      change (T 0).center = a j at he
      exact (T 0).center_not_on_cycle (he.symm ▸ haC j)
    · intro he
      change (T 1).center = a j at he
      exact (T 1).center_not_on_cycle (he.symm ▸ haC j)
    · exact fun he => hxA ⟨j, he.symm⟩
  let b : Fin 3 ⊕ Fin 3 ↪ V :=
    { toFun := Sum.elim c a
      inj' := by
        rintro (i | i) (j | j) h
        · exact congrArg Sum.inl (hc h)
        · exact (hcA i j h).elim
        · exact (hcA j i h.symm).elim
        · exact congrArg Sum.inr (a.injective h) }
  let p : ∀ i j : Fin 3, G.Walk (b (.inl i)) (b (.inr j)) :=
    Fin.cases (T 0).arm (Fin.cases (T 1).arm (Fin.cases r (fun i => i.elim0)))
  have hTa (i : Fin 2) (j : Fin 3) {z : V}
      (hz : z ∈ internalVertexSet ((T i).arm j)) : z ∉ Set.range b := by
    have hzi := (T i).support_mem j z hz.1 hz.2.2
    rintro ⟨k | k, hk⟩
    · have ht (l : Fin 2) (he : (T l).center = z) : False := by
        by_cases hil : i = l
        · subst l
          exact hz.2.1 he.symm
        · exact Set.disjoint_left.mp (Bridge.interiors_disjoint
            (B.injective.ne (fun hh => hil (Fin.castSucc_inj.mp hh))))
            hzi (he ▸ (T l).center_mem)
      fin_cases k
      · exact ht 0 hk
      · exact ht 1 hk
      · exact (B i.castSucc).interior_not_on_cycle hzi (hk ▸ hxC)
    · exact (B i.castSucc).interior_not_on_cycle hzi (hk ▸ haC k)
  have hra (j : Fin 3) {z : V} (hz : z ∈ internalVertexSet (r j)) :
      z ∉ Set.range b := by
    rintro ⟨k | k, hk⟩
    · fin_cases k
      · exact hout 0 j hz.1 (hk ▸ (T 0).center_mem)
      · exact hout 1 j hz.1 (hk ▸ (T 1).center_mem)
      · exact hz.2.1 hk.symm
    · by_cases hjk : j = k
      · subst k
        exact hz.2.2 hk.symm
      · exact hz.2.1 (hrmeet j k hjk z hz.1 (hk ▸ (r k).end_mem_support))
  have hTT (i k : Fin 2) (j l : Fin 3) (hne : (i, j) ≠ (k, l)) :
      Disjoint (internalVertexSet ((T i).arm j)) (internalVertexSet ((T k).arm l)) := by
    apply Set.disjoint_left.mpr
    intro z hz ht
    by_cases hik : i = k
    · subst k
      exact hz.2.1 ((T i).common_eq_center j l
        (fun he => hne (by rw [he])) z hz.1 ht.1)
    · exact Set.disjoint_left.mp (Bridge.interiors_disjoint
        (B.injective.ne (fun he => hik (Fin.castSucc_inj.mp he))))
        ((T i).support_mem j z hz.1 hz.2.2)
        ((T k).support_mem l z ht.1 ht.2.2)
  have hTr (i : Fin 2) (j l : Fin 3) :
      Disjoint (internalVertexSet ((T i).arm j)) (internalVertexSet (r l)) :=
        Set.disjoint_left.mpr (fun z hz ht =>
      hout i l ht.1 ((T i).support_mem j z hz.1 hz.2.2))
  refine ⟨Model.ofBipartitePaths b p ?_ ?_ ?_⟩
  · intro i j
    fin_cases i
    · exact (T 0).arm_isPath j
    · exact (T 1).arm_isPath j
    · exact hr j
  · intro i j z hz
    fin_cases i
    · exact hTa 0 j hz
    · exact hTa 1 j hz
    · exact hra j hz
  · intro i j k l hne
    fin_cases i <;> fin_cases k
    · exact hTT 0 0 j l (fun he => hne (congrArg (fun t : Fin 2 × Fin 3 =>
        (t.1.castSucc, t.2)) he))
    · exact hTT 0 1 j l (by intro he; exact (by decide : (0 : Fin 2) ≠ 1) (Prod.mk.inj he).1)
    · exact hTr 0 j l
    · exact (hTT 0 1 l j (by intro he; exact (by decide : (0 : Fin 2) ≠ 1) (Prod.mk.inj he).1)).symm
    · exact hTT 1 1 j l (fun he => hne (congrArg (fun t : Fin 2 × Fin 3 =>
        (t.1.castSucc, t.2)) he))
    · exact hTr 1 j l
    · exact (hTr 0 l j).symm
    · exact (hTr 1 l j).symm
    · exact Set.disjoint_left.mpr (fun z hz ht => hz.2.1
        (hrmeet j l (fun he => hne (by rw [he])) z hz.1 ht.1))

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

lemma vertexAt_mem_forwardArc {i j k : Fin C.walk.length}
    (hij : i ≤ j) (hik : i ≤ k) (hkj : k ≤ j) :
    C.vertexAt k ∈ (C.forwardArc i j hij).support := by
  have hs : (C.forwardArc i j hij).support = ((C.walk.take j).drop i).support :=
    Walk.support_copy ((C.walk.take j).drop i)
      (by rw [Walk.take_getVert, Nat.min_eq_right hij]; rfl) rfl
  rw [hs]
  apply (Walk.mem_support_iff_exists_getVert (p := (C.walk.take j).drop i)).mpr
  refine ⟨k.val - i.val, ?_, ?_⟩
  · simp only [Walk.drop_getVert, Walk.take_getVert]
    rw [Nat.add_sub_of_le hik, Nat.min_eq_right hkj]
    rfl
  · simp only [Walk.drop_length, Walk.take_length]
    rw [Nat.min_eq_left j.isLt.le]
    exact Nat.sub_le_sub_right hkj _

lemma vertexAt_mem_wrapArc {i j k : Fin C.walk.length}
    (hk : i ≤ k ∨ k ≤ j) : C.vertexAt k ∈ (C.wrapArc i j).support := by
  change C.vertexAt k ∈ ((C.walk.drop i).append (C.walk.take j)).support
  apply (Walk.mem_support_append_iff (C.walk.drop i) (C.walk.take j)).mpr
  rcases hk with hik | hkj
  · left
    apply Walk.mem_support_iff_exists_getVert.mpr
    refine ⟨k.val - i.val, ?_, ?_⟩
    · rw [Walk.drop_getVert, Nat.add_sub_of_le hik]
      rfl
    · rw [Walk.drop_length]
      exact Nat.sub_le_sub_right k.isLt.le _
  · right
    apply Walk.mem_support_iff_exists_getVert.mpr
    refine ⟨k.val, ?_, ?_⟩
    · rw [Walk.take_getVert, Nat.min_eq_right hkj]
      rfl
    · rw [Walk.take_length, Nat.min_eq_left j.isLt.le]
      exact hkj

lemma vertexAt_mem_internal_forwardArc {i j k : Fin C.walk.length}
    (hij : i ≤ j) (hik : i < k) (hkj : k < j) :
    C.vertexAt k ∈ internalVertexSet (C.forwardArc i j hij) :=
  ⟨C.vertexAt_mem_forwardArc hij hik.le hkj.le,
    C.vertexAt.injective.ne hik.ne', C.vertexAt.injective.ne hkj.ne⟩

lemma vertexAt_mem_internal_wrapArc {i j k : Fin C.walk.length}
    (hji : j < i) (hk : i < k ∨ k < j) :
    C.vertexAt k ∈ internalVertexSet (C.wrapArc i j) := by
  refine ⟨C.vertexAt_mem_wrapArc (hk.imp le_of_lt le_of_lt), ?_, ?_⟩
  · apply C.vertexAt.injective.ne
    rcases hk with hk | hk <;> omega
  · apply C.vertexAt.injective.ne
    rcases hk with hk | hk <;> omega

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- A pair alternating with three marked points crosses one of the three
open gaps: one endpoint is inside that gap and the other is strictly
inside its complementary arc. Endpoints may coincide with the third mark. -/
private lemma gap_crossing_of_alternates_triple
    (f : Fin 3 ↪o Fin C.walk.length) {u v : Fin C.walk.length} (huv : u < v)
    (h : C.Alternates (Set.range (f.toEmbedding.trans C.vertexAt))
      {C.vertexAt u, C.vertexAt v}) :
    (f 0 < u ∧ u < f 1 ∧ (v < f 0 ∨ f 1 < v)) ∨
    (f 1 < u ∧ u < f 2 ∧ (v < f 1 ∨ f 2 < v)) ∨
    ((u < f 0 ∨ f 2 < u) ∧ f 0 < v ∧ v < f 2) ∨
    (f 0 < v ∧ v < f 1 ∧ (u < f 0 ∨ f 1 < u)) ∨
    (f 1 < v ∧ v < f 2 ∧ (u < f 1 ∨ f 2 < u)) ∨
    ((v < f 0 ∨ f 2 < v) ∧ f 0 < u ∧ u < f 2) := by
  obtain ⟨x, y, ⟨i, hi⟩, ⟨j, hj⟩, hux, hxv, hy⟩ :=
    (C.alternates_pair_iff u v huv).mp h
  have hxi : f i = x := C.vertexAt.injective hi
  have hyj : f j = y := C.vertexAt.injective hj
  subst x
  subst y
  have h01 := f.strictMono (show (0 : Fin 3) < 1 by decide)
  have h12 := f.strictMono (show (1 : Fin 3) < 2 by decide)
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
    rcases hy with hy | hy <;> omega

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- If two bridges share three cycle vertices and a third bridge alternates
with those three vertices, the cycle and the three bridges contain an
actual subdivision of `K₃,₃`. -/
theorem hasTopologicalMinor_K33_of_two_bridges_alternating_third
    (f : Fin 3 ↪o Fin C.walk.length) (B : Fin 3 ↪ C.Bridge)
    (ha : ∀ i : Fin 2, ∀ j, C.vertexAt (f j) ∈ (B i.castSucc).attachments)
    (hAlt : C.Alternates (Set.range (f.toEmbedding.trans C.vertexAt))
      (B 2).attachments) : HasTopologicalMinor G K33 := by
  classical
  let a := f.toEmbedding.trans C.vertexAt
  have hpC (i j : Fin C.walk.length) (hij : i ≤ j) :
      ∀ z ∈ (C.forwardArc i j hij).support, z ∈ C.vertices := by
    intro z hz
    obtain ⟨k, _, _, hk⟩ := C.mem_forwardArc_support hij hz
    exact hk ▸ C.vertexAt_mem k
  have hqC (i j : Fin C.walk.length) :
      ∀ z ∈ (C.wrapArc i j).support, z ∈ C.vertices := by
    intro z hz
    obtain ⟨k, _, hk⟩ := C.mem_wrapArc_support hz
    exact hk ▸ C.vertexAt_mem k
  have hmeet (i j : Fin C.walk.length) (hij : i ≤ j) :
      ∀ z ∈ (C.forwardArc i j hij).support, z ∈ (C.wrapArc j i).support →
        z = C.vertexAt i ∨ z = C.vertexAt j := by
    intro z hz hq
    obtain ⟨k, hik, hkj, hk⟩ := C.mem_forwardArc_support hij hz
    obtain ⟨l, hl, he⟩ := C.mem_wrapArc_support hq
    have hkl := C.vertexAt.injective (hk.trans he.symm)
    subst l
    have hki : k = i ∨ k = j := by rcases hl with hl | hl <;> omega
    rcases hki with rfl | rfl
    · exact Or.inl hk.symm
    · exact Or.inr hk.symm
  have finish (e : Equiv.Perm (Fin 3))
      (p : G.Walk (a (e 0)) (a (e 1))) (q : G.Walk (a (e 1)) (a (e 0)))
      (hp : p.IsPath) (hq : q.IsPath)
      (hpC : ∀ z ∈ p.support, z ∈ C.vertices)
      (hqC : ∀ z ∈ q.support, z ∈ C.vertices)
      (hm : ∀ z ∈ p.support, z ∈ q.support → z = a (e 0) ∨ z = a (e 1))
      {u v : Fin C.walk.length} (R : (B 2).Route (C.vertexAt u) (C.vertexAt v))
      (hu : C.vertexAt u ∈ internalVertexSet p)
      (hv : C.vertexAt v ∈ internalVertexSet q)
      (h2 : a (e 2) ∈ internalVertexSet q) : HasTopologicalMinor G K33 := by
    let a' := e.toEmbedding.trans a
    obtain ⟨hroot, r, hr, hrC, hrmeet⟩ :=
      C.exists_fan_across_arcs a' p q hp hq hpC hqC hm hu hv h2 R
    exact C.hasTopologicalMinor_K33_of_two_tripods_and_fan B a'
      (fun i j => ha i (e j)) (C.vertexAt_mem u) hroot r hr hrC hrmeet
  have forward (e : Equiv.Perm (Fin 3)) (he : f (e 0) < f (e 1))
      (he2 : f (e 1) < f (e 2) ∨ f (e 2) < f (e 0))
      {u v : Fin C.walk.length} (R : (B 2).Route (C.vertexAt u) (C.vertexAt v))
      (hu : f (e 0) < u ∧ u < f (e 1))
      (hv : f (e 1) < v ∨ v < f (e 0)) : HasTopologicalMinor G K33 :=
        finish e (C.forwardArc _ _ he.le) (C.wrapArc _ _)
      (C.forwardArc_isPath _ _ he.le) (C.wrapArc_isPath he)
      (hpC _ _ he.le) (hqC _ _) (hmeet _ _ he.le) R
      (C.vertexAt_mem_internal_forwardArc he.le hu.1 hu.2)
      (C.vertexAt_mem_internal_wrapArc he hv)
      (C.vertexAt_mem_internal_wrapArc he he2)
  have wrap (e : Equiv.Perm (Fin 3)) (he : f (e 1) < f (e 0))
      (he2 : f (e 1) < f (e 2) ∧ f (e 2) < f (e 0))
      {u v : Fin C.walk.length} (R : (B 2).Route (C.vertexAt u) (C.vertexAt v))
      (hu : f (e 0) < u ∨ u < f (e 1))
      (hv : f (e 1) < v ∧ v < f (e 0)) : HasTopologicalMinor G K33 :=
        finish e (C.wrapArc _ _) (C.forwardArc _ _ he.le)
      (C.wrapArc_isPath he) (C.forwardArc_isPath _ _ he.le)
      (hqC _ _) (hpC _ _ he.le)
      (fun z hz hq => (hmeet _ _ he.le z hq hz).symm) R
      (C.vertexAt_mem_internal_wrapArc he hu)
      (C.vertexAt_mem_internal_forwardArc he.le hv.1 hv.2)
      (C.vertexAt_mem_internal_forwardArc he.le he2.1 he2.2)
  obtain ⟨u, v, huv, huB, hvB, hpairs⟩ := C.exists_pair_subset_alternates hAlt
  let R := (B 2).route huB hvB (C.vertexAt.injective.ne huv.ne)
  let S := (B 2).route hvB huB (C.vertexAt.injective.ne huv.ne')
  have h01 := f.strictMono (show (0 : Fin 3) < 1 by decide)
  have h12 := f.strictMono (show (1 : Fin 3) < 2 by decide)
  have h02 := lt_trans h01 h12
  rcases C.gap_crossing_of_alternates_triple f huv hpairs with
    ⟨hu0, hu1, hv⟩ | ⟨hu1, hu2, hv⟩ | ⟨hu, hv0, hv2⟩ |
    ⟨hv0, hv1, hu⟩ | ⟨hv1, hv2, hu⟩ | ⟨hv, hu0, hu2⟩
  · exact forward 1 h01 (Or.inl h12) R ⟨hu0, hu1⟩ hv.symm
  · exact forward (finRotate 3) h12 (Or.inr h01) R ⟨hu1, hu2⟩ hv.symm
  · exact wrap (finRotate 3 ^ 2) h02 ⟨h01, h12⟩ R hu.symm ⟨hv0, hv2⟩
  · exact forward 1 h01 (Or.inl h12) S ⟨hv0, hv1⟩ hu.symm
  · exact forward (finRotate 3) h12 (Or.inr h01) S ⟨hv1, hv2⟩ hu.symm
  · exact wrap (finRotate 3 ^ 2) h02 ⟨h01, h12⟩ S hv.symm ⟨hu0, hu2⟩

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

private lemma order_three_vertices {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∈ C.vertices) (hb : b ∈ C.vertices) (hc : c ∈ C.vertices) :
    ∃ f : Fin 3 ↪o Fin C.walk.length,
      Set.range (f.toEmbedding.trans C.vertexAt) = {a, b, c} := by
  classical
  obtain ⟨i, rfl⟩ := C.range_vertexAt.symm ▸ ha
  obtain ⟨j, rfl⟩ := C.range_vertexAt.symm ▸ hb
  obtain ⟨k, rfl⟩ := C.range_vertexAt.symm ▸ hc
  have hij : i ≠ j := fun he => hab (congrArg C.vertexAt he)
  have hik : i ≠ k := fun he => hac (congrArg C.vertexAt he)
  have hjk : j ≠ k := fun he => hbc (congrArg C.vertexAt he)
  let s : Finset (Fin C.walk.length) := {i, j, k}
  have hs : s.card = 3 := by
    simp [s, hij, hik, hjk]
  refine ⟨s.orderEmbOfFin hs, ?_⟩
  change Set.range (C.vertexAt ∘ s.orderEmbOfFin hs) = _
  rw [Set.range_comp, Finset.range_orderEmbOfFin]
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    simp only [s, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> simp
  · intro hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact ⟨i, by simp [s], rfl⟩
    · exact ⟨j, by simp [s], rfl⟩
    · exact ⟨k, by simp [s], rfl⟩

/-- A nonalternating conflict forces two bridges to have the same three
attachments. A third bridge conflicting with either one then supplies
the third tripod, directly or by a route across complementary cycle arcs. -/
theorem hasTopologicalMinor_K33_of_non_alternating_conflicts
    (B : Fin 3 ↪ C.Bridge) (h01 : (B 0).Conflicts (B 1))
    (h02 : (B 0).Conflicts (B 2))
    (hnot : ¬ C.Alternates (B 0).attachments (B 1).attachments) :
    HasTopologicalMinor G K33 := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, hA, hB⟩ :=
    C.eq_triple_of_threeCommon_not_alternates (B 0).attachments_subset
      (B 1).attachments_subset (h01.resolve_left hnot) hnot
  have hAB : (B 0).attachments = (B 1).attachments := hA.trans hB.symm
  rcases h02 with hAlt | hCommon
  · have haC : a ∈ C.vertices := (B 0).attachments_subset (hA.symm ▸ (by simp))
    have hbC : b ∈ C.vertices := (B 0).attachments_subset (hA.symm ▸ (by simp))
    have hcC : c ∈ C.vertices := (B 0).attachments_subset (hA.symm ▸ (by simp))
    obtain ⟨f, hf⟩ := C.order_three_vertices hab hac hbc haC hbC hcC
    have hfA : Set.range (f.toEmbedding.trans C.vertexAt) = (B 0).attachments :=
      hf.trans hA.symm
    apply C.hasTopologicalMinor_K33_of_two_bridges_alternating_third f B
    · intro i j
      have hj : C.vertexAt (f j) ∈ (B 0).attachments := hfA ▸ Set.mem_range_self j
      fin_cases i
      · exact hj
      · exact hAB ▸ hj
    · exact hfA.symm ▸ hAlt
  · obtain ⟨d, e, g, hde, hdg, heg, hd, he, hg⟩ := hCommon
    obtain ⟨f, hf⟩ := C.order_three_vertices hde hdg heg
      ((B 0).attachments_subset hd.1) ((B 0).attachments_subset he.1)
      ((B 0).attachments_subset hg.1)
    have hm (j : Fin 3) :
        C.vertexAt (f j) ∈ (B 0).attachments ∩ (B 2).attachments := by
      have hj : C.vertexAt (f j) ∈ ({d, e, g} : Set V) := hf ▸ Set.mem_range_self j
      rcases hj with hj | hj | hj
      · exact hj.symm ▸ hd
      · exact hj.symm ▸ he
      · exact (Set.mem_singleton_iff.mp hj).symm ▸ hg
    apply C.hasTopologicalMinor_K33_of_three_bridges B (f.toEmbedding.trans C.vertexAt)
    intro i j
    fin_cases i
    · exact (hm j).1
    · exact hAB ▸ (hm j).1
    · exact (hm j).2

/-- Every conflict triangle having at least one nonalternating edge gives
a subdivision of `K₃,₃`, regardless of the ordering of its three bridges. -/
theorem hasTopologicalMinor_K33_of_conflict_triangle_not_all_alternates
    (B : Fin 3 ↪ C.Bridge)
    (hconf : ∀ i j, i ≠ j → (B i).Conflicts (B j))
    (hnot : ¬ ∀ i j, i ≠ j → C.Alternates (B i).attachments (B j).attachments) :
    HasTopologicalMinor G K33 := by
  classical
  have hperm : ∀ i j : Fin 3, i ≠ j →
      ∃ e : Equiv.Perm (Fin 3), e 0 = i ∧ e 1 = j := by decide
  push Not at hnot
  obtain ⟨i, j, hij, hnot⟩ := hnot
  obtain ⟨e, he0, he1⟩ := hperm i j hij
  apply C.hasTopologicalMinor_K33_of_non_alternating_conflicts (e.toEmbedding.trans B)
  · exact hconf (e 0) (e 1) (e.injective.ne (by decide))
  · exact hconf (e 0) (e 2) (e.injective.ne (by decide))
  · simpa only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply, he0, he1] using hnot

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- Two ordered pairs alternate exactly when their endpoints interleave. -/
lemma alternates_pairs_iff (i j k l : Fin C.walk.length) (hij : i < j) (hkl : k < l) :
    C.Alternates {C.vertexAt i, C.vertexAt j} {C.vertexAt k, C.vertexAt l} ↔
      (i < k ∧ k < j ∧ j < l) ∨ (k < i ∧ i < l ∧ l < j) := by
  rw [C.alternates_pair_iff k l hkl]
  constructor
  · rintro ⟨x, y, hx, hy, hkx, hxl, hyout⟩
    have hx' : x = i ∨ x = j := by simpa using hx
    have hy' : y = i ∨ y = j := by simpa using hy
    rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;>
      rcases hyout with hyout | hyout <;> omega
  · rintro (⟨hik, hkj, hjl⟩ | ⟨hki, hil, hlj⟩)
    · exact ⟨j, i, by simp, by simp, hkj, hjl, Or.inl hik⟩
    · exact ⟨i, j, by simp, by simp, hki, hil, Or.inr hlj⟩

/-- A pair participating in an alternation has distinct endpoints. -/
lemma left_ne_of_alternates_pair {x y : V} {A : Set V}
    (h : C.Alternates {x, y} A) : x ≠ y := by
  rintro rfl
  obtain ⟨i, j, k, l, hij, hjk, hkl, h | h⟩ := h
  · have hi : C.vertexAt i = x := by simpa using h.1
    have hk : C.vertexAt k = x := by simpa using h.2.2.1
    exact (lt_trans hij hjk).ne (C.vertexAt.injective (hi.trans hk.symm))
  · have hj : C.vertexAt j = x := by simpa using h.2.1
    have hl : C.vertexAt l = x := by simpa using h.2.2.2
    exact (lt_trans hjk hkl).ne (C.vertexAt.injective (hj.trans hl.symm))

/-- Three ordered endpoint pairs that alternate pairwise have cyclic order
`x₀ x₁ x₂ y₀ y₁ y₂` after reindexing. Hence their bridge routes and the
cycle arcs give a subdivision of `K₃,₃`. -/
theorem hasTopologicalMinor_K33_of_ordered_alternating_pairs
    (B : Fin 3 ↪ C.Bridge) (x y : Fin 3 → Fin C.walk.length)
    (hxy : ∀ i, x i < y i)
    (hx : ∀ i, C.vertexAt (x i) ∈ (B i).attachments)
    (hy : ∀ i, C.vertexAt (y i) ∈ (B i).attachments)
    (hAlt : ∀ i j, i ≠ j →
      C.Alternates {C.vertexAt (x i), C.vertexAt (y i)}
        {C.vertexAt (x j), C.vertexAt (y j)}) : HasTopologicalMinor G K33 := by
  classical
  have cross (i j : Fin 3) (hij : i ≠ j) :=
    (C.alternates_pairs_iff (x i) (y i) (x j) (y j) (hxy i) (hxy j)).mp (hAlt i j hij)
  have finish (e : Fin 3 ↪ Fin 3) (h01 : x (e 0) < x (e 1))
      (h12 : x (e 1) < x (e 2)) : HasTopologicalMinor G K33 := by
    have h02 := lt_trans h01 h12
    have hcross01 := cross (e 0) (e 1) (e.injective.ne (by decide))
    have hcross02 := cross (e 0) (e 2) (e.injective.ne (by decide))
    have hcross12 := cross (e 1) (e 2) (e.injective.ne (by decide))
    have h20 : x (e 2) < y (e 0) := by rcases hcross02 with h | h <;> omega
    have hy01 : y (e 0) < y (e 1) := by rcases hcross01 with h | h <;> omega
    have hy12 : y (e 1) < y (e 2) := by rcases hcross12 with h | h <;> omega
    let w : Fin 6 → Fin C.walk.length :=
      ![x (e 0), x (e 1), x (e 2), y (e 0), y (e 1), y (e 2)]
    have hw : StrictMono w := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      fin_cases i
      · exact h01
      · exact h12
      · exact h20
      · exact hy01
      · exact hy12
    let f : Fin 6 ↪o Fin C.walk.length := OrderEmbedding.ofStrictMono w hw
    let e' : Fin 3 ↪ Fin 3 := ⟨![0, 2, 1], by decide⟩
    exact C.hasTopologicalMinor_K33_of_three_alternating_routes f
      (e'.trans (e.trans B)) (hx (e 0)) (hy (e 0))
      (hx (e 2)) (hy (e 2)) (hy (e 1)) (hx (e 1))
  have h01 := cross 0 1 (by decide)
  have h02 := cross 0 2 (by decide)
  have h12 := cross 1 2 (by decide)
  have horder :
      (x 0 < x 1 ∧ x 1 < x 2) ∨ (x 0 < x 2 ∧ x 2 < x 1) ∨
      (x 1 < x 0 ∧ x 0 < x 2) ∨ (x 1 < x 2 ∧ x 2 < x 0) ∨
      (x 2 < x 0 ∧ x 0 < x 1) ∨ (x 2 < x 1 ∧ x 1 < x 0) := by
    rcases h01 with h01 | h01 <;> rcases h02 with h02 | h02 <;>
      rcases h12 with h12 | h12 <;> omega
  rcases horder with h | h | h | h | h | h
  · exact finish ⟨![0, 1, 2], by decide⟩ h.1 h.2
  · exact finish ⟨![0, 2, 1], by decide⟩ h.1 h.2
  · exact finish ⟨![1, 0, 2], by decide⟩ h.1 h.2
  · exact finish ⟨![1, 2, 0], by decide⟩ h.1 h.2
  · exact finish ⟨![2, 0, 1], by decide⟩ h.1 h.2
  · exact finish ⟨![2, 1, 0], by decide⟩ h.1 h.2

/-- Pairwise alternation of three bridge endpoint pairs gives a `K₃,₃`
subdivision without assumptions about their initial orientation or order. -/
theorem hasTopologicalMinor_K33_of_pairwise_alternating_pairs
    (B : Fin 3 ↪ C.Bridge) (x y : Fin 3 → V)
    (hx : ∀ i, x i ∈ (B i).attachments) (hy : ∀ i, y i ∈ (B i).attachments)
    (hAlt : ∀ i j, i ≠ j → C.Alternates {x i, y i} {x j, y j}) :
    HasTopologicalMinor G K33 := by
  classical
  have hu : ∀ i, ∃ u : Fin C.walk.length, C.vertexAt u = x i := by
    intro i
    change x i ∈ Set.range C.vertexAt
    rw [C.range_vertexAt]
    exact (B i).attachments_subset (hx i)
  have hv : ∀ i, ∃ v : Fin C.walk.length, C.vertexAt v = y i := by
    intro i
    change y i ∈ Set.range C.vertexAt
    rw [C.range_vertexAt]
    exact (B i).attachments_subset (hy i)
  choose u hu using hu
  choose v hv using hv
  have hne (i : Fin 3) : u i ≠ v i := by
    have hj : i ≠ finRotate 3 i := by fin_cases i <;> decide
    have hxy := C.left_ne_of_alternates_pair (hAlt i (finRotate 3 i) hj)
    exact fun he => hxy ((hu i).symm.trans ((congrArg C.vertexAt he).trans (hv i)))
  let l (i : Fin 3) := min (u i) (v i)
  let r (i : Fin 3) := max (u i) (v i)
  have hlr (i : Fin 3) : l i < r i := by
    rcases lt_or_gt_of_ne (hne i) with h | h
    · simpa only [l, r, min_eq_left h.le, max_eq_right h.le] using h
    · simpa only [l, r, min_eq_right h.le, max_eq_left h.le] using h
  have hp (i : Fin 3) : ({C.vertexAt (l i), C.vertexAt (r i)} : Set V) = {x i, y i} := by
    rcases le_total (u i) (v i) with h | h
    · simp only [l, r, min_eq_left h, max_eq_right h, hu, hv]
    · simp only [l, r, min_eq_right h, max_eq_left h, hu, hv, Set.pair_comm]
  have hsub (i : Fin 3) : ({C.vertexAt (l i), C.vertexAt (r i)} : Set V) ⊆ (B i).attachments := by
    rw [hp]
    intro z hz
    rcases hz with rfl | hz
    · exact hx i
    · exact (Set.mem_singleton_iff.mp hz).symm ▸ hy i
  apply C.hasTopologicalMinor_K33_of_ordered_alternating_pairs B l r hlr
    (fun i => hsub i (by simp)) (fun i => hsub i (by simp))
  intro i j hij
  rw [hp, hp]
  exact hAlt i j hij

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- If a set meets both parts of each of two partitions, some pair of its
points is separated by both partitions simultaneously. -/
private lemma exists_pair_separated_by_two_predicates {α : Type*} {S : Set α}
    {P Q : α → Prop}
    (hP : ∃ a ∈ S, ∃ b ∈ S, P a ∧ ¬ P b)
    (hQ : ∃ c ∈ S, ∃ d ∈ S, Q c ∧ ¬ Q d) :
    ∃ a ∈ S, ∃ b ∈ S, P a ∧ ¬ P b ∧
      ((Q a ∧ ¬ Q b) ∨ (Q b ∧ ¬ Q a)) := by
  classical
  obtain ⟨a, ha, b, hb, hPa, hPb⟩ := hP
  obtain ⟨c, hc, d, hd, hQc, hQd⟩ := hQ
  by_cases hQa : Q a
  · by_cases hQb : Q b
    · by_cases hPd : P d
      · exact ⟨d, hd, b, hb, hPd, hPb, Or.inr ⟨hQb, hQd⟩⟩
      · exact ⟨a, ha, d, hd, hPa, hPd, Or.inl ⟨hQa, hQd⟩⟩
    · exact ⟨a, ha, b, hb, hPa, hPb, Or.inl ⟨hQa, hQb⟩⟩
  · by_cases hQb : Q b
    · exact ⟨a, ha, b, hb, hPa, hPb, Or.inr ⟨hQb, hQa⟩⟩
    · by_cases hPc : P c
      · exact ⟨c, hc, b, hb, hPc, hPb, Or.inl ⟨hQc, hQb⟩⟩
      · exact ⟨a, ha, c, hc, hPa, hPc, Or.inr ⟨hQc, hQa⟩⟩

/-- When a set avoids both neighboring sets, it can be reduced to two
points while retaining both alternating relations, even when its two
neighbors themselves alternate. -/
theorem exists_pair_alternating_both_of_disjoint {A L R : Set V}
    (hAL : C.Alternates A L) (hAR : C.Alternates A R)
    (hdL : Disjoint A L) (hdR : Disjoint A R) :
    ∃ x y : V, x ∈ A ∧ y ∈ A ∧ x ≠ y ∧
      C.Alternates {x, y} L ∧ C.Alternates {x, y} R := by
  classical
  obtain ⟨i, j, hij, hiL, hjL, hL⟩ := C.exists_pair_subset_alternates hAL
  obtain ⟨k, l, hkl, hkR, hlR, hR⟩ := C.exists_pair_subset_alternates hAR
  obtain ⟨u, v, huA, hvA, hiu, huj, hvout⟩ := (C.alternates_pair_iff i j hij).mp hL
  obtain ⟨w, z, hwA, hzA, hkw, hwl, hzout⟩ := (C.alternates_pair_iff k l hkl).mp hR
  have hP : ∃ a ∈ {t | C.vertexAt t ∈ A}, ∃ b ∈ {t | C.vertexAt t ∈ A},
      (i < a ∧ a < j) ∧ ¬ (i < b ∧ b < j) := ⟨u, huA, v, hvA, ⟨hiu, huj⟩, by rcases hvout with h | h <;> omega⟩
  have hQ : ∃ a ∈ {t | C.vertexAt t ∈ A}, ∃ b ∈ {t | C.vertexAt t ∈ A},
      (k < a ∧ a < l) ∧ ¬ (k < b ∧ b < l) := ⟨w, hwA, z, hzA, ⟨hkw, hwl⟩, by rcases hzout with h | h <;> omega⟩
  obtain ⟨a, ha, b, hb, hPa, hPb, hQ⟩ := exists_pair_separated_by_two_predicates hP hQ
  have houtL {t : Fin C.walk.length} (ht : C.vertexAt t ∈ A)
      (hnot : ¬ (i < t ∧ t < j)) : t < i ∨ j < t := by
    have hti : t ≠ i := fun he => Set.disjoint_left.mp hdL ht (he.symm ▸ hiL)
    have htj : t ≠ j := fun he => Set.disjoint_left.mp hdL ht (he.symm ▸ hjL)
    omega
  have houtR {t : Fin C.walk.length} (ht : C.vertexAt t ∈ A)
      (hnot : ¬ (k < t ∧ t < l)) : t < k ∨ l < t := by
    have htk : t ≠ k := fun he => Set.disjoint_left.mp hdR ht (he.symm ▸ hkR)
    have htl : t ≠ l := fun he => Set.disjoint_left.mp hdR ht (he.symm ▸ hlR)
    omega
  have hab : C.vertexAt a ≠ C.vertexAt b := by
    intro he
    exact hPb (C.vertexAt.injective he ▸ hPa)
  have hpairL : ({C.vertexAt i, C.vertexAt j} : Set V) ⊆ L := by
    intro t ht
    rcases ht with rfl | ht
    · exact hiL
    · exact (Set.mem_singleton_iff.mp ht).symm ▸ hjL
  have hpairR : ({C.vertexAt k, C.vertexAt l} : Set V) ⊆ R := by
    intro t ht
    rcases ht with rfl | ht
    · exact hkR
    · exact (Set.mem_singleton_iff.mp ht).symm ▸ hlR
  refine ⟨C.vertexAt a, C.vertexAt b, ha, hb, hab, ?_, ?_⟩
  · apply C.alternates_mono Set.Subset.rfl hpairL
    exact (C.alternates_pair_iff i j hij).mpr
      ⟨a, b, by simp, by simp, hPa.1, hPa.2, houtL hb hPb⟩
  · apply C.alternates_mono Set.Subset.rfl hpairR
    apply (C.alternates_pair_iff k l hkl).mpr
    rcases hQ with ⟨hQa, hQb⟩ | ⟨hQb, hQa⟩
    · exact ⟨a, b, by simp, by simp, hQa.1, hQa.2, houtR hb hQb⟩
    · exact ⟨b, a, by simp, by simp, hQb.1, hQb.2, houtR ha hQa⟩

/-- Three disjoint sets that alternate pairwise admit simultaneous
two-point choices preserving all three alternating relations. -/
theorem exists_pairs_of_pairwise_disjoint_alternates (A : Fin 3 → Set V)
    (hd : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hAlt : ∀ i j, i ≠ j → C.Alternates (A i) (A j)) :
    ∃ x y : Fin 3 → V, (∀ i, x i ∈ A i ∧ y i ∈ A i) ∧
      ∀ i j, i ≠ j → C.Alternates {x i, y i} {x j, y j} := by
  classical
  obtain ⟨x0, y0, hx0, hy0, _, h01, h02⟩ := C.exists_pair_alternating_both_of_disjoint
    (hAlt 0 1 (by decide)) (hAlt 0 2 (by decide))
    (hd 0 1 (by decide)) (hd 0 2 (by decide))
  have hP0 : ({x0, y0} : Set V) ⊆ A 0 := Set.pair_subset hx0 hy0
  obtain ⟨x1, y1, hx1, hy1, _, h10, h12⟩ := C.exists_pair_alternating_both_of_disjoint
    (C.alternates_symm h01) (hAlt 1 2 (by decide))
    ((hd 1 0 (by decide)).mono_right hP0) (hd 1 2 (by decide))
  have hP1 : ({x1, y1} : Set V) ⊆ A 1 := Set.pair_subset hx1 hy1
  obtain ⟨x2, y2, hx2, hy2, _, h20, h21⟩ := C.exists_pair_alternating_both_of_disjoint
    (C.alternates_symm h02) (C.alternates_symm h12)
    ((hd 2 0 (by decide)).mono_right hP0) ((hd 2 1 (by decide)).mono_right hP1)
  refine ⟨![x0, x1, x2], ![y0, y1, y2], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨hx0, hy0⟩
    · exact ⟨hx1, hy1⟩
    · exact ⟨hx2, hy2⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact C.alternates_symm h10
    · exact C.alternates_symm h20
    · exact h10
    · exact (hij rfl).elim
    · exact C.alternates_symm h21
    · exact h20
    · exact h21
    · exact (hij rfl).elim

/-- A conflict triangle with pairwise disjoint attachment sets contains
a subdivision of `K₃,₃`; both endpoint selection and routing are proved. -/
theorem hasTopologicalMinor_K33_of_disjoint_alternating_attachments
    (B : Fin 3 ↪ C.Bridge)
    (hd : ∀ i j, i ≠ j → Disjoint (B i).attachments (B j).attachments)
    (hAlt : ∀ i j, i ≠ j → C.Alternates (B i).attachments (B j).attachments) :
    HasTopologicalMinor G K33 := by
  obtain ⟨x, y, hxy, hAlt⟩ :=
    C.exists_pairs_of_pairwise_disjoint_alternates (fun i => (B i).attachments) hd hAlt
  exact C.hasTopologicalMinor_K33_of_pairwise_alternating_pairs B x y
    (fun i => (hxy i).1) (fun i => (hxy i).2) hAlt

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- A tripod attached at positions 0, 2, 4, crossed by routes 0--3 and
1--4 in two other bridges, gives a subdivision of `K₃,₃`. This includes
shared attachments, for which simultaneous alternating pair selection
can fail. -/
theorem hasTopologicalMinor_K33_of_tripod_and_two_crossing_routes
    (f : Fin 5 ↪o Fin C.walk.length) (B : Fin 3 ↪ C.Bridge)
    (hT : ∀ j : Fin 3, C.vertexAt (f (![0, 2, 4] j)) ∈ (B 0).attachments)
    (h03 : C.vertexAt (f 0) ∈ (B 1).attachments ∧ C.vertexAt (f 3) ∈ (B 1).attachments)
    (h14 : C.vertexAt (f 1) ∈ (B 2).attachments ∧ C.vertexAt (f 4) ∈ (B 2).attachments) :
    HasTopologicalMinor G K33 := by
  classical
  let a : Fin 5 ↪ V := f.toEmbedding.trans C.vertexAt
  have ha (i : Fin 5) : a i ∈ C.vertices := C.vertexAt_mem (f i)
  have hne (i j : Fin 5) (h : i ≠ j) : a i ≠ a j := a.injective.ne h
  let L : Fin 2 ↪ Fin 5 := ⟨![1, 3], by decide⟩
  let R : Fin 3 ↪ Fin 5 := ⟨![0, 2, 4], by decide⟩
  obtain ⟨T⟩ := (B 0).exists_tripod (R.trans a) hT
  let P := (B 1).route h03.1 h03.2 (hne 0 3 (by decide))
  let Q := (B 2).route h14.1 h14.2 (hne 1 4 (by decide))
  let A01 := C.forwardArc (f 0) (f 1) (f.monotone (by decide))
  let A12 := C.forwardArc (f 1) (f 2) (f.monotone (by decide))
  let A23 := C.forwardArc (f 2) (f 3) (f.monotone (by decide))
  let A34 := C.forwardArc (f 3) (f 4) (f.monotone (by decide))
  let region (t : Fin 6) (x : V) : Prop :=
    if ht : t.val < 4 then ∃ k, C.Gap f ⟨t.val, by omega⟩ k ∧ C.vertexAt k = x
    else x ∈ (B ⟨t.val - 4 + 1, by have := t.isLt; omega⟩).interior
  have hav (t : Fin 6) {x : V} (hx : region t x) : x ∉ Set.range a := by
    rintro ⟨j, he⟩
    dsimp only [region] at hx
    split_ifs at hx with ht
    · obtain ⟨k, hk, hke⟩ := hx
      exact C.gap_avoids_marked f _ j hk (C.vertexAt.injective (hke.trans he.symm))
    · exact (B _).interior_not_on_cycle hx (he ▸ C.vertexAt_mem (f j))
  have hdisj {t u : Fin 6} (hne : t ≠ u) {x : V}
      (htx : region t x) (hux : region u x) : False := by
    dsimp only [region] at htx hux
    by_cases ht : t.val < 4 <;> by_cases hu : u.val < 4
    · simp [ht] at htx
      simp [hu] at hux
      obtain ⟨k, hk, hke⟩ := htx
      obtain ⟨l, hl, hle⟩ := hux
      have he : k = l := C.vertexAt.injective (hke.trans hle.symm)
      subst l
      exact C.gap_disjoint f
        (fun h =>
          hne (Fin.ext (congrArg (Fin.val : Fin 5 → ℕ) h)))
        hk hl

    · simp [ht] at htx
      simp [hu] at hux
      obtain ⟨k, _, hk⟩ := htx
      exact (B _).interior_not_on_cycle hux
        (hk ▸ C.vertexAt_mem k)

    · simp [ht] at htx
      simp [hu] at hux
      obtain ⟨k, _, hk⟩ := hux
      exact (B _).interior_not_on_cycle htx
        (hk ▸ C.vertexAt_mem k)

    · simp [ht] at htx
      simp [hu] at hux
      have hB :=
        B.injective (Bridge.eq_of_common_interior htx hux)
      have hv := congrArg Fin.val hB
      have he : t = u := by
        apply Fin.ext
        change t.val - 4 + 1 = u.val - 4 + 1 at hv
        omega
      exact hne he
  have hout (t : Fin 6) {x : V} (hx : region t x) : x ∉ (B 0).interior := by
    intro h0x
    dsimp only [region] at hx
    split_ifs at hx with ht
    · obtain ⟨k, _, hk⟩ := hx
      exact (B 0).interior_not_on_cycle h0x (hk ▸ C.vertexAt_mem k)
    · have he := congrArg Fin.val (B.injective (Bridge.eq_of_common_interior hx h0x))
      change t.val - 4 + 1 = 0 at he
      omega

  let q : ∀ i : Fin 2, ∀ j : Fin 3, G.Walk (a (L i)) (a (R j)) :=
    Fin.cases
      (Fin.cases A01.reverse (Fin.cases A12 (Fin.cases Q.walk (fun j => j.elim0))))
      (Fin.cases
        (Fin.cases P.walk.reverse (Fin.cases A23.reverse (Fin.cases A34 (fun j => j.elim0))))
        (fun i => i.elim0))
  let label : Fin 2 → Fin 3 → Fin 6 := ![![0, 1, 5], ![4, 2, 3]]
  have hlabel : ∀ i j k l, (i, j) ≠ (k, l) → label i j ≠ label k l := by decide
  have hq (i : Fin 2) (j : Fin 3) : (q i j).IsPath := by
    fin_cases i <;> fin_cases j
    · exact (C.forwardArc_isPath (f 0) (f 1) (f.monotone (by decide))).reverse
    · exact C.forwardArc_isPath (f 1) (f 2) (f.monotone (by decide))
    · exact Q.isPath
    · exact P.isPath.reverse
    · exact (C.forwardArc_isPath (f 2) (f 3) (f.monotone (by decide))).reverse
    · exact C.forwardArc_isPath (f 3) (f 4) (f.monotone (by decide))
  have hloc (i : Fin 2) (j : Fin 3) {x : V}
      (hx : x ∈ internalVertexSet (q i j)) : region (label i j) x := by
    fin_cases i <;> fin_cases j
    · change x ∈ internalVertexSet A01.reverse at hx
      rw [internalVertexSet_reverse] at hx
      obtain ⟨k, hik, hkj, hk⟩ := C.internal_forwardArc _ hx
      exact ⟨k, ⟨hik, hkj⟩, hk⟩
    · change x ∈ internalVertexSet A12 at hx
      obtain ⟨k, hik, hkj, hk⟩ := C.internal_forwardArc _ hx
      exact ⟨k, ⟨hik, hkj⟩, hk⟩
    · exact Q.internal_mem x hx.1 hx.2.1 hx.2.2
    · change x ∈ internalVertexSet P.walk.reverse at hx
      rw [internalVertexSet_reverse] at hx
      exact P.internal_mem x hx.1 hx.2.1 hx.2.2
    · change x ∈ internalVertexSet A23.reverse at hx
      rw [internalVertexSet_reverse] at hx
      obtain ⟨k, hik, hkj, hk⟩ := C.internal_forwardArc _ hx
      exact ⟨k, ⟨hik, hkj⟩, hk⟩
    · change x ∈ internalVertexSet A34 at hx
      obtain ⟨k, hik, hkj, hk⟩ := C.internal_forwardArc _ hx
      exact ⟨k, ⟨hik, hkj⟩, hk⟩
  have hcenter (i : Fin 5) : T.center ≠ a i :=
    fun he => T.center_not_on_cycle (he.symm ▸ ha i)
  let b : Fin 3 ⊕ Fin 3 ↪ V :=
    { toFun := Sum.elim (Fin.cases T.center (Fin.cases (a 1) (fun _ => a 3))) (fun j => a (R j))
      inj' := by
        rintro (i | i) (j | j) h <;> fin_cases i <;> fin_cases j <;>
          first | rfl | exact (hcenter _ h).elim | exact (hcenter _ h.symm).elim |
            exact (hne _ _ (by decide) h).elim }
  let p : ∀ i j : Fin 3, G.Walk (b (.inl i)) (b (.inr j)) :=
    Fin.cases T.arm (Fin.cases (q 0) (Fin.cases (q 1) (fun i => i.elim0)))
  have hTa (j : Fin 3) {x : V} (hx : x ∈ internalVertexSet (T.arm j)) :
      x ∉ Set.range b := by
    have hxI := T.mem_interior_of_mem_internalVertexSet_arm j hx
    rintro ⟨k | k, hk⟩
    · fin_cases k
      · exact hx.2.1 hk.symm
      · exact (B 0).interior_not_on_cycle hxI (hk ▸ ha 1)
      · exact (B 0).interior_not_on_cycle hxI (hk ▸ ha 3)
    · exact (B 0).interior_not_on_cycle hxI (hk ▸ ha (R k))
  have hqa (i : Fin 2) (j : Fin 3) {x : V} (hx : x ∈ internalVertexSet (q i j)) :
      x ∉ Set.range b := by
    have hl := hloc i j hx
    rintro ⟨k | k, hk⟩
    · fin_cases k
      · exact hout _ hl (hk ▸ T.center_mem)
      · exact hav _ hl ⟨1, hk⟩
      · exact hav _ hl ⟨3, hk⟩
    · exact hav _ hl ⟨R k, hk⟩
  have hTq (j : Fin 3) (i : Fin 2) (l : Fin 3) :
      Disjoint (internalVertexSet (T.arm j)) (internalVertexSet (q i l)) :=
        Set.disjoint_left.mpr (fun x hx hy =>
      hout _ (hloc i l hy) (T.mem_interior_of_mem_internalVertexSet_arm j hx))
  have hqq (i k : Fin 2) (j l : Fin 3) (hne : (i, j) ≠ (k, l)) :
      Disjoint (internalVertexSet (q i j)) (internalVertexSet (q k l)) :=
    Set.disjoint_left.mpr (fun _ hx hy =>
      hdisj (hlabel i j k l hne) (hloc i j hx) (hloc k l hy))
  refine ⟨Model.ofBipartitePaths b p ?_ ?_ ?_⟩
  · intro i j
    fin_cases i
    · exact T.arm_isPath j
    · exact hq 0 j
    · exact hq 1 j
  · intro i j x hx
    fin_cases i
    · exact hTa j hx
    · exact hqa 0 j hx
    · exact hqa 1 j hx
  · intro i j k l hne
    fin_cases i <;> fin_cases k
    · exact Set.disjoint_left.mpr (fun x hx hy => hx.2.1
        (T.common_eq_center j l (fun he => hne (by rw [he])) x hx.1 hy.1))
    · exact hTq j 0 l
    · exact hTq j 1 l
    · exact (hTq l 0 j).symm
    · exact hqq 0 0 j l (fun he => hne (congrArg
        (fun t : Fin 2 × Fin 3 => (t.1.succ, t.2)) he))
    · exact hqq 0 1 j l (by intro he; exact (by decide : (0 : Fin 2) ≠ 1) (Prod.mk.inj he).1)
    · exact (hTq l 1 j).symm
    · exact hqq 1 0 j l (by intro he; exact (by decide : (1 : Fin 2) ≠ 0) (Prod.mk.inj he).1)
    · exact hqq 1 1 j l (fun he => hne (congrArg
        (fun t : Fin 2 × Fin 3 => (t.1.succ, t.2)) he))

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- If the attachments shared by one bridge with the other two bridges
alternate around the carrier cycle, the four witnessing vertices all belong
to the first bridge while opposite pairs belong to the other two. The existing
four-attachment construction therefore gives a `K₅` or `K₃,₃` subdivision. -/
theorem hasTopologicalMinor_of_alternating_attachment_intersections
    (B : Fin 3 ↪ C.Bridge)
    (hCross : C.Alternates
      ((B 0).attachments ∩ (B 1).attachments)
      ((B 0).attachments ∩ (B 2).attachments)) :
    HasTopologicalMinor G K5 ∨ HasTopologicalMinor G K33 := by
  classical
  obtain ⟨i, j, k, l, hij, hjk, hkl, hCross | hCross⟩ := hCross
  · let w : Fin 4 → Fin C.walk.length := ![i, j, k, l]
    have hw : StrictMono w := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro t
      fin_cases t
      · exact hij
      · exact hjk
      · exact hkl
    let f : Fin 4 ↪o Fin C.walk.length := OrderEmbedding.ofStrictMono w hw
    apply C.hasTopologicalMinor_of_four_attachments f B
    · intro t
      fin_cases t
      · simpa [f, w] using hCross.1.1
      · simpa [f, w] using hCross.2.1.1
      · simpa [f, w] using hCross.2.2.1.1
      · simpa [f, w] using hCross.2.2.2.1
    · constructor
      · simpa [f, w] using hCross.1.2
      · simpa [f, w] using hCross.2.2.1.2
    · constructor
      · simpa [f, w] using hCross.2.1.2
      · simpa [f, w] using hCross.2.2.2.2
  · let w : Fin 4 → Fin C.walk.length := ![i, j, k, l]
    have hw : StrictMono w := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro t
      fin_cases t
      · exact hij
      · exact hjk
      · exact hkl
    let f : Fin 4 ↪o Fin C.walk.length := OrderEmbedding.ofStrictMono w hw
    let e : Fin 3 ↪ Fin 3 := ⟨![0, 2, 1], by decide⟩
    apply C.hasTopologicalMinor_of_four_attachments f (e.trans B)
    · intro t
      fin_cases t
      · simpa [f, w, e] using hCross.1.1
      · simpa [f, w, e] using hCross.2.1.1
      · simpa [f, w, e] using hCross.2.2.1.1
      · simpa [f, w, e] using hCross.2.2.2.1
    · constructor
      · simpa [f, w, e] using hCross.1.2
      · simpa [f, w, e] using hCross.2.2.1.2
    · constructor
      · simpa [f, w, e] using hCross.2.1.2
      · simpa [f, w, e] using hCross.2.2.2.2

/-- For three bridges, either some two families of common attachments interleave
and already yield a Kuratowski obstruction, or at every bridge its intersections
with the other two bridges are nonalternating. This is the normal form needed
for the remaining overlap analysis. -/
theorem obstruction_or_pairwise_intersections_non_alternating
    (B : Fin 3 ↪ C.Bridge) :
    (HasTopologicalMinor G K5 ∨ HasTopologicalMinor G K33) ∨
      (¬ C.Alternates
          ((B 0).attachments ∩ (B 1).attachments)
          ((B 0).attachments ∩ (B 2).attachments)) ∧
       ¬ C.Alternates
          ((B 1).attachments ∩ (B 0).attachments)
          ((B 1).attachments ∩ (B 2).attachments) ∧
       ¬ C.Alternates
          ((B 2).attachments ∩ (B 0).attachments)
          ((B 2).attachments ∩ (B 1).attachments) := by
  classical
  by_cases h0 : C.Alternates
      ((B 0).attachments ∩ (B 1).attachments)
      ((B 0).attachments ∩ (B 2).attachments)
  · exact Or.inl
      (C.hasTopologicalMinor_of_alternating_attachment_intersections B h0)
  by_cases h1 : C.Alternates
      ((B 1).attachments ∩ (B 0).attachments)
      ((B 1).attachments ∩ (B 2).attachments)
  · let e : Fin 3 ↪ Fin 3 := ⟨![1, 0, 2], by decide⟩
    have hObs :=
      C.hasTopologicalMinor_of_alternating_attachment_intersections
        (e.trans B) (by simpa [e] using h1)
    exact Or.inl hObs
  by_cases h2 : C.Alternates
      ((B 2).attachments ∩ (B 0).attachments)
      ((B 2).attachments ∩ (B 1).attachments)
  · let e : Fin 3 ↪ Fin 3 := ⟨![2, 0, 1], by decide⟩
    have hObs :=
      C.hasTopologicalMinor_of_alternating_attachment_intersections
        (e.trans B) (by simpa [e] using h2)
    exact Or.inl hObs
  exact Or.inr ⟨h0, h1, h2⟩

/-- A pairwise alternating triangle either gives a forbidden subdivision or has
overlapping attachment sets whose two intersections at each bridge do not
alternate. -/
theorem obstruction_or_noninterleaving_overlap_of_all_alternating_triangle
    (B : Fin 3 ↪ C.Bridge)
    (hAlt : ∀ i j, i ≠ j →
      C.Alternates (B i).attachments (B j).attachments) :
    (HasTopologicalMinor G K5 ∨ HasTopologicalMinor G K33) ∨
      ((¬ ∀ i j, i ≠ j →
          Disjoint (B i).attachments (B j).attachments) ∧
       ¬ C.Alternates
          ((B 0).attachments ∩ (B 1).attachments)
          ((B 0).attachments ∩ (B 2).attachments) ∧
       ¬ C.Alternates
          ((B 1).attachments ∩ (B 0).attachments)
          ((B 1).attachments ∩ (B 2).attachments) ∧
       ¬ C.Alternates
          ((B 2).attachments ∩ (B 0).attachments)
          ((B 2).attachments ∩ (B 1).attachments)) := by
  classical
  by_cases hd :
      ∀ i j, i ≠ j →
        Disjoint (B i).attachments (B j).attachments
  · exact Or.inl
      (Or.inr
        (C.hasTopologicalMinor_K33_of_disjoint_alternating_attachments
          B hd hAlt))
  rcases C.obstruction_or_pairwise_intersections_non_alternating B with
    hObs | hResidual
  · exact Or.inl hObs
  · exact Or.inr ⟨hd, hResidual⟩

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- Six cyclically ordered vertices with a tripod at positions 1, 3, 5,
a route from 0 to 2, and a route from 1 to 4 contain a subdivision of
`K₃,₃`. This is the first overlap configuration not covered by the
five-point tripod construction: one crossing route shares a tripod
attachment, while the other crosses the adjacent cycle gap. -/
theorem hasTopologicalMinor_K33_of_six_point_tripod_overlap
    (f : Fin 6 ↪o Fin C.walk.length) (B : Fin 3 ↪ C.Bridge)
    (hT : ∀ j : Fin 3,
      C.vertexAt (f (![1, 3, 5] j)) ∈ (B 0).attachments)
    (h02 : C.vertexAt (f 0) ∈ (B 1).attachments ∧
      C.vertexAt (f 2) ∈ (B 1).attachments)
    (h14 : C.vertexAt (f 1) ∈ (B 2).attachments ∧
      C.vertexAt (f 4) ∈ (B 2).attachments) :
    HasTopologicalMinor G K33 := by
  classical
  let a : Fin 6 ↪ V := f.toEmbedding.trans C.vertexAt
  let R : Fin 3 ↪ Fin 6 := ⟨![1, 3, 5], by decide⟩
  have ha (i : Fin 6) : a i ∈ C.vertices :=
    C.vertexAt_mem (f i)
  have hne (i j : Fin 6) (h : i ≠ j) : a i ≠ a j :=
    a.injective.ne h
  obtain ⟨T⟩ := (B 0).exists_tripod (R.trans a) hT
  let P := (B 1).route h02.1 h02.2 (hne 0 2 (by decide))
  let Q := (B 2).route h14.1 h14.2 (hne 1 4 (by decide))
  let A01 := C.forwardArc (f 0) (f 1) (f.monotone (by decide))
  let A23 := C.forwardArc (f 2) (f 3) (f.monotone (by decide))
  let A34 := C.forwardArc (f 3) (f 4) (f.monotone (by decide))
  let A45 := C.forwardArc (f 4) (f 5) (f.monotone (by decide))
  let A50 := C.wrapArc (f 5) (f 0)
  /- The route 0--2 and the cycle arc 2--3 meet only at position 2.
  Their concatenation is therefore a simple path from 0 to 3. -/
  have hPAmeet {x : V}
      (hxP : x ∈ P.walk.support) (hxA : x ∈ A23.support) :
      x = a 2 := by
    have hxC : x ∈ C.vertices := by
      change x ∈
        (C.forwardArc (f 2) (f 3)
          (f.monotone (by decide))).support at hxA
      obtain ⟨k, _, _, hk⟩ :=
        C.mem_forwardArc_support _ hxA
      exact hk ▸ C.vertexAt_mem k
    rcases (P.on_cycle_iff_endpoint hxP).mp hxC with h | h
    · subst x
      change a 0 ∈
        (C.forwardArc (f 2) (f 3)
          (f.monotone (by decide))).support at hxA
      obtain ⟨k, h2k, _, hk⟩ :=
        C.mem_forwardArc_support _ hxA
      have hk0 : k = f 0 := by
        apply C.vertexAt.injective
        simpa [a] using hk
      have h02' :=
        f.strictMono (show (0 : Fin 6) < 2 by decide)
      subst k
      exact (not_le_of_gt h02' h2k).elim
    · exact h
  have hPA : (P.walk.append A23).IsPath := by
    apply P.isPath.append_of_common_eq
      (C.forwardArc_isPath
        (f 2) (f 3) (f.monotone (by decide)))
    intro x hxP hxA
    exact hPAmeet hxP hxA
  /- The six non-tripod paths occupy five disjoint cycle gaps, the
  interiors of the two route bridges, and the single join vertex at
  position 2. -/
  let g : Fin 5 ↪ Fin 6 := ⟨![0, 2, 3, 4, 5], by decide⟩
  let region (t : Fin 8) (x : V) : Prop :=
    if ht : t.val < 5 then
      ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧ C.vertexAt k = x
    else if t.val = 5 then
      x ∈ (B 1).interior
    else if t.val = 6 then
      x ∈ (B 2).interior
    else
      x = a 2
  have gap_on_cycle {s : Fin 6} {x : V}
      (hx : ∃ k, C.Gap f s k ∧ C.vertexAt k = x) :
      x ∈ C.vertices := by
    obtain ⟨k, _, hk⟩ := hx
    exact hk ▸ C.vertexAt_mem k
  have gap_avoids_marked {s : Fin 6} {x : V}
      (hx : ∃ k, C.Gap f s k ∧ C.vertexAt k = x)
      (j : Fin 6) : x ≠ a j := by
    rintro rfl
    obtain ⟨k, hk, he⟩ := hx
    apply C.gap_avoids_marked f s j hk
    apply C.vertexAt.injective
    simpa [a] using he
  have h12B : B 1 ≠ B 2 :=
    fun h =>
      (show (1 : Fin 3) ≠ 2 by decide) (B.injective h)
  have h10B : B 1 ≠ B 0 :=
    fun h =>
      (show (1 : Fin 3) ≠ 0 by decide) (B.injective h)
  have h20B : B 2 ≠ B 0 :=
    fun h =>
      (show (2 : Fin 3) ≠ 0 by decide) (B.injective h)
  /- Distinct regions cannot meet. -/
  have hdisj {t u : Fin 8} (htu : t ≠ u) {x : V}
      (htx : region t x) (hux : region u x) : False := by
    by_cases ht : t.val < 5
    · have htx' :
          ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧
            C.vertexAt k = x := by
        simpa [region, ht] using htx
      by_cases hu : u.val < 5
      · have hux' :
            ∃ k, C.Gap f (g ⟨u.val, hu⟩) k ∧
              C.vertexAt k = x := by
          simpa [region, hu] using hux
        obtain ⟨k, hk, hkx⟩ := htx'
        obtain ⟨l, hl, hlx⟩ := hux'
        have hkl : k = l :=
          C.vertexAt.injective (hkx.trans hlx.symm)
        subst l
        have hgu :
            g ⟨t.val, ht⟩ ≠ g ⟨u.val, hu⟩ := by
          intro he
          have hidx :
              (⟨t.val, ht⟩ : Fin 5) =
                ⟨u.val, hu⟩ :=
            g.injective he
          have hval : t.val = u.val := by
            simpa using congrArg Fin.val hidx
          exact htu (Fin.ext hval)
        exact C.gap_disjoint f hgu hk hl
      · by_cases hu5 : u.val = 5
        · have huI : x ∈ (B 1).interior := by
            simpa [region, hu, hu5] using hux
          exact (B 1).interior_not_on_cycle huI
            (gap_on_cycle htx')
        · by_cases hu6 : u.val = 6
          · have huI : x ∈ (B 2).interior := by
              simpa [region, hu, hu5, hu6] using hux
            exact (B 2).interior_not_on_cycle huI
              (gap_on_cycle htx')
          · have hux' : x = a 2 := by
              simpa [region, hu, hu5, hu6] using hux
            exact (gap_avoids_marked htx' 2) hux'
    · by_cases hu : u.val < 5
      · have hux' :
            ∃ k, C.Gap f (g ⟨u.val, hu⟩) k ∧
              C.vertexAt k = x := by
          simpa [region, hu] using hux
        by_cases ht5 : t.val = 5
        · have htI : x ∈ (B 1).interior := by
            simpa [region, ht, ht5] using htx
          exact (B 1).interior_not_on_cycle htI
            (gap_on_cycle hux')
        · by_cases ht6 : t.val = 6
          · have htI : x ∈ (B 2).interior := by
              simpa [region, ht, ht5, ht6] using htx
            exact (B 2).interior_not_on_cycle htI
              (gap_on_cycle hux')
          · have htx' : x = a 2 := by
              simpa [region, ht, ht5, ht6] using htx
            exact (gap_avoids_marked hux' 2) htx'
      · by_cases ht5 : t.val = 5
        · have htI : x ∈ (B 1).interior := by
            simpa [region, ht, ht5] using htx
          by_cases hu5 : u.val = 5
          · exact htu (Fin.ext (ht5.trans hu5.symm))
          · by_cases hu6 : u.val = 6
            · have huI : x ∈ (B 2).interior := by
                simpa [region, hu, hu5, hu6] using hux
              exact Set.disjoint_left.mp
                (Bridge.interiors_disjoint h12B) htI huI
            · have hux' : x = a 2 := by
                simpa [region, hu, hu5, hu6] using hux
              exact (B 1).interior_not_on_cycle htI
                (hux'.symm ▸ ha 2)
        · by_cases ht6 : t.val = 6
          · have htI : x ∈ (B 2).interior := by
              simpa [region, ht, ht5, ht6] using htx
            by_cases hu5 : u.val = 5
            · have huI : x ∈ (B 1).interior := by
                simpa [region, hu, hu5] using hux
              exact Set.disjoint_left.mp
                (Bridge.interiors_disjoint h12B).symm
                htI huI
            · by_cases hu6 : u.val = 6
              · exact htu (Fin.ext (ht6.trans hu6.symm))
              · have hux' : x = a 2 := by
                  simpa [region, hu, hu5, hu6] using hux
                exact (B 2).interior_not_on_cycle htI
                  (hux'.symm ▸ ha 2)
          · have htx' : x = a 2 := by
              simpa [region, ht, ht5, ht6] using htx
            by_cases hu5 : u.val = 5
            · have huI : x ∈ (B 1).interior := by
                simpa [region, hu, hu5] using hux
              exact (B 1).interior_not_on_cycle huI
                (htx'.symm ▸ ha 2)
            · by_cases hu6 : u.val = 6
              · have huI : x ∈ (B 2).interior := by
                  simpa [region, hu, hu5, hu6] using hux
                exact (B 2).interior_not_on_cycle huI
                  (htx'.symm ▸ ha 2)
              · have ht7 : t.val = 7 := by
                  have := t.isLt
                  omega
                have hu7 : u.val = 7 := by
                  have := u.isLt
                  omega
                exact htu (Fin.ext (ht7.trans hu7.symm))
  /- No region used by the six auxiliary paths can enter the tripod
  bridge interior. -/
  have hout (t : Fin 8) {x : V} (hx : region t x) :
      x ∉ (B 0).interior := by
    intro hx0
    by_cases ht : t.val < 5
    · have hx' :
          ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧
            C.vertexAt k = x := by
        simpa [region, ht] using hx
      exact (B 0).interior_not_on_cycle hx0
        (gap_on_cycle hx')
    · by_cases ht5 : t.val = 5
      · have hx1 : x ∈ (B 1).interior := by
          simpa [region, ht, ht5] using hx
        exact Set.disjoint_left.mp
          (Bridge.interiors_disjoint h10B) hx1 hx0
      · by_cases ht6 : t.val = 6
        · have hx2 : x ∈ (B 2).interior := by
            simpa [region, ht, ht5, ht6] using hx
          exact Set.disjoint_left.mp
            (Bridge.interiors_disjoint h20B) hx2 hx0
        · have he : x = a 2 := by
            simpa [region, ht, ht5, ht6] using hx
          exact (B 0).interior_not_on_cycle hx0
            (he.symm ▸ ha 2)
  /-
  The explicit embedding of the two cycle branch vertices fixes the indices of
  the dependent path family.
  -/
  let L : Fin 2 ↪ Fin 6 := ⟨![0, 4], by decide⟩
  /- The six auxiliary paths join positions 0 and 4 to the three
  tripod attachments 1, 3 and 5. -/
  let q : ∀ i : Fin 2, ∀ j : Fin 3,
      G.Walk (a (L i)) (a (R j)) :=
    Fin.cases
      (Fin.cases A01
        (Fin.cases (P.walk.append A23)
          (Fin.cases A50.reverse
            (fun j => j.elim0))))
      (Fin.cases
        (Fin.cases Q.walk.reverse
          (Fin.cases A34.reverse
            (Fin.cases A45
              (fun j => j.elim0))))
        (fun i => i.elim0))
  let labels : Fin 2 → Fin 3 → Finset (Fin 8) :=
    ![![{0}, {1, 5, 7}, {4}],
      ![{6}, {2}, {3}]]
  have hlabels :
      ∀ i j k l, (i, j) ≠ (k, l) →
        Disjoint (labels i j) (labels k l) := by
    decide
  have hq (i : Fin 2) (j : Fin 3) :
      (q i j).IsPath := by
    fin_cases i <;> fin_cases j
    · exact C.forwardArc_isPath
        (f 0) (f 1) (f.monotone (by decide))
    · exact hPA
    · exact
        (C.wrapArc_isPath
          (f.strictMono
            (show (0 : Fin 6) < 5 by decide))).reverse
    · exact Q.isPath.reverse
    · exact
        (C.forwardArc_isPath
          (f 3) (f 4) (f.monotone (by decide))).reverse
    · exact C.forwardArc_isPath
        (f 4) (f 5) (f.monotone (by decide))
  /- Locate every internal vertex of an auxiliary path in one of its
  assigned disjoint regions. The concatenated 0--3 path has three
  possibilities: bridge-1 interior, the join vertex a₂, or gap 2--3. -/
  have hloc (i : Fin 2) (j : Fin 3) {x : V}
      (hx : x ∈ internalVertexSet (q i j)) :
      ∃ t ∈ labels i j, region t x := by
    fin_cases i <;> fin_cases j
    · change x ∈ internalVertexSet A01 at hx
      obtain ⟨k, hik, hkj, hk⟩ :=
        C.internal_forwardArc _ hx
      refine ⟨0, by simp [labels], ?_⟩
      have hgap :
          ∃ k, C.Gap f 0 k ∧ C.vertexAt k = x :=
        ⟨k, ⟨hik, hkj⟩, hk⟩
      simpa [region, g, Gap] using hgap
    · change x ∈
        internalVertexSet (P.walk.append A23) at hx
      rcases (Walk.mem_support_append_iff _ _).mp hx.1 with
        hxP | hxA
      · by_cases hx0 : x = a 0
        · exact (hx.2.1 hx0).elim
        by_cases hx2 : x = a 2
        · refine ⟨7, by simp [labels], ?_⟩
          simpa [region] using hx2
        · have hxI : x ∈ (B 1).interior :=
            P.internal_mem x hxP hx0 hx2
          refine ⟨5, by simp [labels], ?_⟩
          simpa [region] using hxI
      · by_cases hx2 : x = a 2
        · refine ⟨7, by simp [labels], ?_⟩
          simpa [region] using hx2
        by_cases hx3 : x = a 3
        · exact (hx.2.2 hx3).elim
        have hxA' : x ∈ internalVertexSet A23 :=
          ⟨hxA, hx2, hx3⟩
        obtain ⟨k, hik, hkj, hk⟩ :=
          C.internal_forwardArc _ hxA'
        refine ⟨1, by simp [labels], ?_⟩
        have hgap :
            ∃ k, C.Gap f 2 k ∧ C.vertexAt k = x :=
          ⟨k, ⟨hik, hkj⟩, hk⟩
        simpa [region, g, Gap] using hgap
    · change x ∈ internalVertexSet A50.reverse at hx
      rw [internalVertexSet_reverse] at hx
      obtain ⟨k, hk, he⟩ :=
        C.internal_wrapArc hx
      refine ⟨4, by simp [labels], ?_⟩
      have hgap :
          ∃ k, C.Gap f 5 k ∧ C.vertexAt k = x :=
        ⟨k, hk, he⟩
      simpa [region, g, Gap] using hgap
    · change x ∈ internalVertexSet Q.walk.reverse at hx
      rw [internalVertexSet_reverse] at hx
      have hxI : x ∈ (B 2).interior :=
        Q.internal_mem x hx.1 hx.2.1 hx.2.2
      refine ⟨6, by simp [labels], ?_⟩
      simpa [region] using hxI
    · change x ∈ internalVertexSet A34.reverse at hx
      rw [internalVertexSet_reverse] at hx
      obtain ⟨k, hik, hkj, hk⟩ :=
        C.internal_forwardArc _ hx
      refine ⟨2, by simp [labels], ?_⟩
      have hgap :
          ∃ k, C.Gap f 3 k ∧ C.vertexAt k = x :=
        ⟨k, ⟨hik, hkj⟩, hk⟩
      simpa [region, g, Gap] using hgap
    · change x ∈ internalVertexSet A45 at hx
      obtain ⟨k, hik, hkj, hk⟩ :=
        C.internal_forwardArc _ hx
      refine ⟨3, by simp [labels], ?_⟩
      have hgap :
          ∃ k, C.Gap f 4 k ∧ C.vertexAt k = x :=
        ⟨k, ⟨hik, hkj⟩, hk⟩
      simpa [region, g, Gap] using hgap
  have hcenter (i : Fin 6) : T.center ≠ a i :=
    fun he =>
      T.center_not_on_cycle (he.symm ▸ ha i)
  /- The left branch vertices are the tripod center and the cycle
  vertices at positions 0 and 4. The right branch vertices are the
  tripod attachments at positions 1, 3 and 5. -/
  let b : Fin 3 ⊕ Fin 3 ↪ V :=
    { toFun :=
        Sum.elim
          (Fin.cases T.center
            (Fin.cases (a 0)
              (Fin.cases (a 4)
                (fun i => i.elim0))))
          (fun j => a (R j))
      inj' := by
        rintro (i | i) (j | j) h <;>
          fin_cases i <;> fin_cases j <;>
          first
          | rfl
          | exact (hcenter _ h).elim
          | exact (hcenter _ h.symm).elim
          | exact (hne _ _ (by decide) h).elim }
  /- Every region avoids all six branch vertices of the intended
  `K₃,₃` model. -/
  have hav (t : Fin 8) {x : V}
      (hx : region t x) :
      x ∉ Set.range b := by
    rintro ⟨k | k, hk⟩
    · fin_cases k
      · change T.center = x at hk
        by_cases ht : t.val < 5
        · have hx' :
              ∃ r,
                C.Gap f (g ⟨t.val, ht⟩) r ∧
                  C.vertexAt r = x := by
            simpa [region, ht] using hx
          exact T.center_not_on_cycle
            (hk ▸ gap_on_cycle hx')
        · by_cases ht5 : t.val = 5
          · have hx1 : x ∈ (B 1).interior := by
              simpa [region, ht, ht5] using hx
            exact Set.disjoint_left.mp
              (Bridge.interiors_disjoint h10B)
              hx1 (hk ▸ T.center_mem)
          · by_cases ht6 : t.val = 6
            · have hx2 : x ∈ (B 2).interior := by
                simpa [region, ht, ht5, ht6] using hx
              exact Set.disjoint_left.mp
                (Bridge.interiors_disjoint h20B)
                hx2 (hk ▸ T.center_mem)
            · have he : x = a 2 := by
                simpa [region, ht, ht5, ht6] using hx
              exact hcenter 2 (hk.trans he)
      · change a 0 = x at hk
        by_cases ht : t.val < 5
        · have hx' :
              ∃ r,
                C.Gap f (g ⟨t.val, ht⟩) r ∧
                  C.vertexAt r = x := by
            simpa [region, ht] using hx
          exact (gap_avoids_marked hx' 0) hk.symm
        · by_cases ht5 : t.val = 5
          · have hx1 : x ∈ (B 1).interior := by
              simpa [region, ht, ht5] using hx
            exact (B 1).interior_not_on_cycle hx1
              (hk ▸ ha 0)
          · by_cases ht6 : t.val = 6
            · have hx2 : x ∈ (B 2).interior := by
                simpa [region, ht, ht5, ht6] using hx
              exact (B 2).interior_not_on_cycle hx2
                (hk ▸ ha 0)
            · have he : x = a 2 := by
                simpa [region, ht, ht5, ht6] using hx
              exact hne 0 2 (by decide) (hk.trans he)
      · change a 4 = x at hk
        by_cases ht : t.val < 5
        · have hx' :
              ∃ r,
                C.Gap f (g ⟨t.val, ht⟩) r ∧
                  C.vertexAt r = x := by
            simpa [region, ht] using hx
          exact (gap_avoids_marked hx' 4) hk.symm
        · by_cases ht5 : t.val = 5
          · have hx1 : x ∈ (B 1).interior := by
              simpa [region, ht, ht5] using hx
            exact (B 1).interior_not_on_cycle hx1
              (hk ▸ ha 4)
          · by_cases ht6 : t.val = 6
            · have hx2 : x ∈ (B 2).interior := by
                simpa [region, ht, ht5, ht6] using hx
              exact (B 2).interior_not_on_cycle hx2
                (hk ▸ ha 4)
            · have he : x = a 2 := by
                simpa [region, ht, ht5, ht6] using hx
              exact hne 4 2 (by decide) (hk.trans he)
    · change a (R k) = x at hk
      by_cases ht : t.val < 5
      · have hx' :
            ∃ r,
              C.Gap f (g ⟨t.val, ht⟩) r ∧
                C.vertexAt r = x := by
          simpa [region, ht] using hx
        exact
          (gap_avoids_marked hx' (R k)) hk.symm
      · by_cases ht5 : t.val = 5
        · have hx1 : x ∈ (B 1).interior := by
            simpa [region, ht, ht5] using hx
          exact (B 1).interior_not_on_cycle hx1
            (hk ▸ ha (R k))
        · by_cases ht6 : t.val = 6
          · have hx2 : x ∈ (B 2).interior := by
              simpa [region, ht, ht5, ht6] using hx
            exact (B 2).interior_not_on_cycle hx2
              (hk ▸ ha (R k))
          · have he : x = a 2 := by
              simpa [region, ht, ht5, ht6] using hx
            have hR2 : R k ≠ (2 : Fin 6) := by
              fin_cases k <;> decide
            exact hne (R k) 2 hR2 (hk.trans he)
  have hTa (j : Fin 3) {x : V}
      (hx : x ∈ internalVertexSet (T.arm j)) :
      x ∉ Set.range b := by
    have hxI :=
      T.mem_interior_of_mem_internalVertexSet_arm j hx
    rintro ⟨k | k, hk⟩
    · fin_cases k
      · exact hx.2.1 hk.symm
      · exact
          (B 0).interior_not_on_cycle hxI
            (hk ▸ ha 0)
      · exact
          (B 0).interior_not_on_cycle hxI
            (hk ▸ ha 4)
    · exact
        (B 0).interior_not_on_cycle hxI
          (hk ▸ ha (R k))
  have hqa (i : Fin 2) (j : Fin 3) {x : V}
      (hx : x ∈ internalVertexSet (q i j)) :
      x ∉ Set.range b := by
    obtain ⟨t, _, htx⟩ := hloc i j hx
    exact hav t htx
  have hTq (j : Fin 3) (i : Fin 2) (l : Fin 3) :
      Disjoint
        (internalVertexSet (T.arm j))
        (internalVertexSet (q i l)) := by
    apply Set.disjoint_left.mpr
    intro x hxT hxq
    obtain ⟨t, _, htx⟩ := hloc i l hxq
    exact hout t htx
      (T.support_mem j x hxT.1 hxT.2.2)
  have hqq (i k : Fin 2) (j l : Fin 3)
      (hne' : (i, j) ≠ (k, l)) :
      Disjoint
        (internalVertexSet (q i j))
        (internalVertexSet (q k l)) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨t, ht, htx⟩ := hloc i j hx
    obtain ⟨u, hu, hux⟩ := hloc k l hy
    have htu : t ≠ u := by
      intro he
      subst u
      exact Finset.disjoint_left.mp
        (hlabels i j k l hne') ht hu
    exact hdisj htu htx hux
  let p : ∀ i j : Fin 3,
      G.Walk (b (.inl i)) (b (.inr j)) :=
    Fin.cases T.arm
      (Fin.cases (q 0)
        (Fin.cases (q 1)
          (fun i => i.elim0)))
  refine ⟨Model.ofBipartitePaths b p ?_ ?_ ?_⟩
  · intro i j
    fin_cases i
    · exact T.arm_isPath j
    · exact hq 0 j
    · exact hq 1 j
  · intro i j x hx
    fin_cases i
    · exact hTa j hx
    · exact hqa 0 j hx
    · exact hqa 1 j hx
  · intro i j k l hne'
    fin_cases i <;> fin_cases k
    · exact Set.disjoint_left.mpr
        (fun x hx hy =>
          hx.2.1
            (T.common_eq_center j l
              (fun he => hne' (by rw [he]))
              x hx.1 hy.1))
    · exact hTq j 0 l
    · exact hTq j 1 l
    · exact (hTq l 0 j).symm
    · exact hqq 0 0 j l
        (fun he =>
          hne'
            (congrArg
              (fun t : Fin 2 × Fin 3 =>
                (t.1.succ, t.2))
              he))
    · exact hqq 0 1 j l
        (by
          intro he
          exact
            (show (0 : Fin 2) ≠ 1 by decide)
              (Prod.mk.inj he).1)
    · exact (hTq l 1 j).symm
    · exact hqq 1 0 j l
        (by
          intro he
          exact
            (show (1 : Fin 2) ≠ 0 by decide)
              (Prod.mk.inj he).1)
    · exact hqq 1 1 j l
        (fun he =>
          hne'
            (congrArg
              (fun t : Fin 2 × Fin 3 =>
                (t.1.succ, t.2))
              he))

end GraphFormalization.CycleBridge.Cycle


namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- Nonalternation of the two intersection families at one set is inherited
by smaller subsets. This lets the later overlap analysis discard irrelevant
attachments without losing the noninterleaving hypothesis. -/
lemma nonalternates_intersections_mono
    {A L R A' L' R' : Set V}
    (hA : A' ⊆ A) (hL : L' ⊆ L) (hR : R' ⊆ R)
    (hN : ¬ C.Alternates (A ∩ L) (A ∩ R)) :
    ¬ C.Alternates (A' ∩ L') (A' ∩ R') := by
  intro h
  have hAL : A' ∩ L' ⊆ A ∩ L := by
    intro x hx
    exact ⟨hA hx.1, hL hx.2⟩
  have hAR : A' ∩ R' ⊆ A ∩ R := by
    intro x hx
    exact ⟨hA hx.1, hR hx.2⟩
  exact hN (C.alternates_mono hAL hAR h)

/-- A pairwise alternating triple with an attachment overlap has a finite
normalized kernel. After cyclically relabelling the three sets, the first two
share a specified cycle vertex. Each set retains between two and five points,
all three alternating relations are preserved, and at most fourteen distinct
cycle vertices remain.

The common point is inserted only after choosing the alternating witnesses.
Thus it is retained even when the original overlap point does not participate
in any particular four-point witness for alternation. -/
theorem exists_small_normalized_overlap_kernel
    (B : Fin 3 ↪ C.Bridge)
    (hAlt : ∀ i j, i ≠ j →
      C.Alternates (B i).attachments (B j).attachments)
    (hOverlap : ¬ ∀ i j, i ≠ j →
      Disjoint (B i).attachments (B j).attachments) :
    ∃ e : Equiv.Perm (Fin 3),
      ∃ z : Fin C.walk.length,
        ∃ s : Fin 3 → Finset V,
          C.vertexAt z ∈ s 0 ∧
          C.vertexAt z ∈ s 1 ∧
          (∀ i, (s i : Set V) ⊆ (B (e i)).attachments) ∧
          (∀ i, 2 ≤ (s i).card ∧ (s i).card ≤ 5) ∧
          (∀ i j, i ≠ j → C.Alternates (s i) (s j)) ∧
          ((s 0 : Set V) ∪ (s 1 : Set V) ∪ (s 2 : Set V)).ncard ≤ 14 := by
  classical

  have meet (i j : Fin 3)
      (hnd : ¬ Disjoint (B i).attachments (B j).attachments) :
      ∃ x : V, x ∈ (B i).attachments ∧ x ∈ (B j).attachments := by
    by_contra h
    apply hnd
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    exact h ⟨x, hxi, hxj⟩

  have finish (e : Equiv.Perm (Fin 3))
      (hx : ∃ x : V,
        x ∈ (B (e 0)).attachments ∧
        x ∈ (B (e 1)).attachments) :
      ∃ z : Fin C.walk.length,
        ∃ s : Fin 3 → Finset V,
          C.vertexAt z ∈ s 0 ∧
          C.vertexAt z ∈ s 1 ∧
          (∀ i, (s i : Set V) ⊆ (B (e i)).attachments) ∧
          (∀ i, 2 ≤ (s i).card ∧ (s i).card ≤ 5) ∧
          (∀ i j, i ≠ j → C.Alternates (s i) (s j)) ∧
          ((s 0 : Set V) ∪ (s 1 : Set V) ∪ (s 2 : Set V)).ncard ≤ 14 := by
    obtain ⟨x, hx0, hx1⟩ := hx

    have hxC : x ∈ C.vertices :=
      (B (e 0)).attachments_subset hx0
    have hxRange : x ∈ Set.range C.vertexAt := by
      rw [C.range_vertexAt]
      exact hxC
    obtain ⟨z, hzx⟩ := hxRange
    subst x

    let A : Fin 3 → Set V :=
      fun i => (B (e i)).attachments

    have hA : ∀ i j, i ≠ j →
        C.Alternates (A i) (A j) := by
      intro i j hij
      exact hAlt (e i) (e j) (e.injective.ne hij)

    obtain ⟨t, htSub, htSize, htAlt, _⟩ :=
      C.exists_small_subsets_of_pairwise_alternates A hA

    /- Insert the shared attachment into the first two witness sets.
    The third set is unchanged. -/
    let s : Fin 3 → Finset V :=
      ![insert (C.vertexAt z) (t 0),
        insert (C.vertexAt z) (t 1),
        t 2]

    have hsSub (i : Fin 3) :
        (s i : Set V) ⊆ (B (e i)).attachments := by
      fin_cases i
      · intro y hy
        have hy' :
            y = C.vertexAt z ∨ y ∈ t 0 := by
          simpa [s] using hy
        rcases hy' with rfl | hy
        · exact hx0
        · exact htSub 0 hy

      · intro y hy
        have hy' :
            y = C.vertexAt z ∨ y ∈ t 1 := by
          simpa [s] using hy
        rcases hy' with rfl | hy
        · exact hx1
        · exact htSub 1 hy

      · intro y hy
        apply htSub 2
        simpa [s] using hy

    have hsize (i : Fin 3) :
        2 ≤ (s i).card ∧ (s i).card ≤ 5 := by
      fin_cases i
      · have ht := htSize 0
        by_cases hz : C.vertexAt z ∈ t 0
        · have h :
              2 ≤ (t 0).card ∧ (t 0).card ≤ 5 := by
            omega
          simpa [s, hz] using h
        · have h :
              2 ≤ (t 0).card + 1 ∧
                (t 0).card + 1 ≤ 5 := by
            omega
          simpa [s, hz] using h

      · have ht := htSize 1
        by_cases hz : C.vertexAt z ∈ t 1
        · have h :
              2 ≤ (t 1).card ∧ (t 1).card ≤ 5 := by
            omega
          simpa [s, hz] using h
        · have h :
              2 ≤ (t 1).card + 1 ∧
                (t 1).card + 1 ≤ 5 := by
            omega
          simpa [s, hz] using h

      · have ht := htSize 2
        change 2 ≤ (t 2).card ∧ (t 2).card ≤ 5
        omega

    have htMono (i : Fin 3) :
        (t i : Set V) ⊆ (s i : Set V) := by
      fin_cases i
      · intro x hx
        change x ∈ t 0 at hx
        change x ∈ insert (C.vertexAt z) (t 0)
        exact Finset.mem_insert_of_mem hx
      · intro x hx
        change x ∈ t 1 at hx
        change x ∈ insert (C.vertexAt z) (t 1)
        exact Finset.mem_insert_of_mem hx
      · intro x hx
        change x ∈ t 2 at hx
        change x ∈ t 2
        exact hx

    have hsAlt : ∀ i j, i ≠ j →
        C.Alternates (s i) (s j) := by
      intro i j hij
      exact C.alternates_mono
        (htMono i) (htMono j) (htAlt i j hij)

    have htotal :
        ((s 0 : Set V) ∪ (s 1 : Set V) ∪
          (s 2 : Set V)).ncard ≤ 14 := by
      simp only [← Finset.coe_union, Set.ncard_coe_finset]
      have h01 :=
        Finset.card_union_le (s 0) (s 1)
      have h012 :=
        Finset.card_union_le (s 0 ∪ s 1) (s 2)
      have h0 := (hsize 0).2
      have h1 := (hsize 1).2
      have h2 : (s 2).card ≤ 4 := by
        simpa [s] using (htSize 2).2
      omega

    refine ⟨z, s, ?_, ?_, hsSub, hsize, hsAlt, htotal⟩
    · simp [s]
    · simp [s]

  /- There are only three unordered pairs of bridges. Relabel so that
  an overlapping pair occupies positions 0 and 1. -/
  by_cases h01 :
      Disjoint (B 0).attachments (B 1).attachments
  · by_cases h02 :
        Disjoint (B 0).attachments (B 2).attachments
    · by_cases h12 :
          Disjoint (B 1).attachments (B 2).attachments
      · have hall :
            ∀ i j, i ≠ j →
              Disjoint (B i).attachments (B j).attachments := by
          intro i j hij
          fin_cases i <;> fin_cases j
          · exact (hij rfl).elim
          · exact h01
          · exact h02
          · exact h01.symm
          · exact (hij rfl).elim
          · exact h12
          · exact h02.symm
          · exact h12.symm
          · exact (hij rfl).elim
        exact (hOverlap hall).elim

      · let e : Equiv.Perm (Fin 3) :=
          finRotate 3
        have he0 : e 0 = 1 := by
          decide
        have he1 : e 1 = 2 := by
          decide
        refine ⟨e, ?_⟩
        apply finish e
        obtain ⟨x, hx1, hx2⟩ := meet 1 2 h12
        exact ⟨x, he0 ▸ hx1, he1 ▸ hx2⟩

    · let e : Equiv.Perm (Fin 3) :=
        Equiv.swap 1 2
      have he0 : e 0 = 0 := by
        decide
      have he1 : e 1 = 2 := by
        decide
      refine ⟨e, ?_⟩
      apply finish e
      obtain ⟨x, hx0, hx2⟩ := meet 0 2 h02
      exact ⟨x, he0 ▸ hx0, he1 ▸ hx2⟩

  · refine ⟨1, ?_⟩
    apply finish 1
    simpa using meet 0 1 h01

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- If two alternating sets share a cycle vertex, then one of the two sets
contains two further distinct cycle vertices besides the shared one.

Indeed, an alternation is witnessed by four strictly ordered cycle positions.
The common vertex can occupy at most one of those four positions. If it occurs
in the pair belonging to one set, the opposite pair belongs to the other set
and avoids the common vertex; otherwise the first pair itself avoids it. -/
lemma exists_two_other_attachments_of_common_alternates
    {A B : Set V} {z : Fin C.walk.length}
    (hzA : C.vertexAt z ∈ A)
    (hzB : C.vertexAt z ∈ B)
    (hAB : C.Alternates A B) :
    (∃ p q : Fin C.walk.length,
        p ≠ q ∧ p ≠ z ∧ q ≠ z ∧
        C.vertexAt z ∈ A ∧
        C.vertexAt p ∈ A ∧
        C.vertexAt q ∈ A) ∨
      ∃ p q : Fin C.walk.length,
        p ≠ q ∧ p ≠ z ∧ q ≠ z ∧
        C.vertexAt z ∈ B ∧
        C.vertexAt p ∈ B ∧
        C.vertexAt q ∈ B := by
  obtain ⟨i, j, k, l, hij, hjk, hkl, h | h⟩ := hAB

  · by_cases hz : z = i ∨ z = k
    · have hjz : j ≠ z := by
        rcases hz with hzi | hzk
        · subst z
          omega
        · subst z
          omega
      have hlz : l ≠ z := by
        rcases hz with hzi | hzk
        · subst z
          omega
        · subst z
          omega
      exact Or.inr
        ⟨j, l, by omega, hjz, hlz,
          hzB, h.2.1, h.2.2.2⟩

    · have hiz : i ≠ z := by
        intro he
        apply hz
        exact Or.inl he.symm
      have hkz : k ≠ z := by
        intro he
        apply hz
        exact Or.inr he.symm
      exact Or.inl
        ⟨i, k, by omega, hiz, hkz,
          hzA, h.1, h.2.2.1⟩

  · by_cases hz : z = j ∨ z = l
    · have hiz : i ≠ z := by
        rcases hz with hzj | hzl
        · subst z
          omega
        · subst z
          omega
      have hkz : k ≠ z := by
        rcases hz with hzj | hzl
        · subst z
          omega
        · subst z
          omega
      exact Or.inr
        ⟨i, k, by omega, hiz, hkz,
          hzB, h.1, h.2.2.1⟩

    · have hjz : j ≠ z := by
        intro he
        apply hz
        exact Or.inl he.symm
      have hlz : l ≠ z := by
        intro he
        apply hz
        exact Or.inr he.symm
      exact Or.inl
        ⟨j, l, by omega, hjz, hlz,
          hzA, h.2.1, h.2.2.2⟩

/-- An overlapping pair inside a pairwise alternating triangle can be
normalized so that bridge `0` contains three cyclically ordered attachments,
and one of these three attachments is also an attachment of bridge `1`.

The finite kernel is retained. Thus every bridge still has at most five
relevant attachments and all three alternating relations survive. The point
of the theorem is that the overlap now has a genuine tripod side rather than
merely a common attachment. This is the form used by the subsequent five-
and six-point obstruction analysis. -/
theorem exists_ordered_tripod_overlap_kernel
    (B : Fin 3 ↪ C.Bridge)
    (hAlt : ∀ i j, i ≠ j →
      C.Alternates (B i).attachments (B j).attachments)
    (hOverlap : ¬ ∀ i j, i ≠ j →
      Disjoint (B i).attachments (B j).attachments) :
    ∃ D : Fin 3 ↪ C.Bridge,
      ∃ s : Fin 3 → Finset V,
        ∃ f : Fin 3 ↪o Fin C.walk.length,
          ∃ r : Fin 3,
            (∀ i, (s i : Set V) ⊆ (D i).attachments) ∧
            (∀ i, 2 ≤ (s i).card ∧ (s i).card ≤ 5) ∧
            (∀ i j, i ≠ j →
              C.Alternates (s i) (s j)) ∧
            (∀ j, C.vertexAt (f j) ∈ s 0) ∧
            C.vertexAt (f r) ∈ s 1 := by
  classical

  obtain ⟨e, z, s, hz0, hz1, hsSub, hsize, hsAlt, _⟩ :=
    C.exists_small_normalized_overlap_kernel B hAlt hOverlap

  let D : Fin 3 ↪ C.Bridge :=
    e.toEmbedding.trans B

  have hsubD (i : Fin 3) :
      (s i : Set V) ⊆ (D i).attachments := by
    simpa [D] using hsSub i

  /- Order three distinct cycle positions consisting of a shared attachment
  and two further attachments of the same kernel set. The resulting ordered
  triple still contains the shared point, although its position in the
  ordered triple is not fixed in advance. -/
  have orderTripod
      (S : Fin 3 → Finset V)
      {z p q : Fin C.walk.length}
      (hpq : p ≠ q) (hpz : p ≠ z) (hqz : q ≠ z)
      (hzS0 : C.vertexAt z ∈ S 0)
      (hpS0 : C.vertexAt p ∈ S 0)
      (hqS0 : C.vertexAt q ∈ S 0)
      (hzS1 : C.vertexAt z ∈ S 1) :
      ∃ f : Fin 3 ↪o Fin C.walk.length,
        ∃ r : Fin 3,
          (∀ j, C.vertexAt (f j) ∈ S 0) ∧
          C.vertexAt (f r) ∈ S 1 := by
    have hzp :
        C.vertexAt z ≠ C.vertexAt p :=
      C.vertexAt.injective.ne (Ne.symm hpz)
    have hzq :
        C.vertexAt z ≠ C.vertexAt q :=
      C.vertexAt.injective.ne (Ne.symm hqz)
    have hpq' :
        C.vertexAt p ≠ C.vertexAt q :=
      C.vertexAt.injective.ne hpq

    obtain ⟨f, hf⟩ :=
      C.order_three_vertices hzp hzq hpq'
        (C.vertexAt_mem z)
        (C.vertexAt_mem p)
        (C.vertexAt_mem q)

    have hfS (j : Fin 3) :
        C.vertexAt (f j) ∈ S 0 := by
      have hj :
          C.vertexAt (f j) ∈
            ({C.vertexAt z,
              C.vertexAt p,
              C.vertexAt q} : Set V) :=
        hf ▸ Set.mem_range_self j
      rcases hj with hj | hj | hj
      · exact hj.symm ▸ hzS0
      · exact hj.symm ▸ hpS0
      · exact
          (Set.mem_singleton_iff.mp hj).symm ▸ hqS0

    have hzRange :
        C.vertexAt z ∈
          Set.range (f.toEmbedding.trans C.vertexAt) := by
      rw [hf]
      simp

    obtain ⟨r, hr⟩ := hzRange

    have hrz : f r = z := by
      apply C.vertexAt.injective
      simpa using hr

    refine ⟨f, r, hfS, ?_⟩
    simpa [hrz] using hzS1

  have h01 :
      C.Alternates (s 0) (s 1) :=
    hsAlt 0 1 (by decide)

  rcases
      C.exists_two_other_attachments_of_common_alternates
        (A := (s 0 : Set V))
        (B := (s 1 : Set V))
        (z := z) hz0 hz1 h01 with h0 | h1

  /- The first kernel set already supplies the tripod side. -/
  · obtain
      ⟨p, q, hpq, hpz, hqz, hzS0, hpS0, hqS0⟩ := h0

    obtain ⟨f, r, hfS, hfr⟩ :=
      orderTripod s hpq hpz hqz
        hzS0 hpS0 hqS0 hz1

    exact
      ⟨D, s, f, r,
        hsubD, hsize, hsAlt, hfS, hfr⟩

  /- Otherwise the second kernel set supplies the tripod side. Swap the
  first two bridge labels and the corresponding finite kernel sets. This
  preserves every alternating relation and places the tripod bridge at
  index zero, which is the convention used by the obstruction constructors. -/
  · obtain
      ⟨p, q, hpq, hpz, hqz, hzS1, hpS1, hqS1⟩ := h1

    let τ : Fin 3 ↪ Fin 3 :=
      ⟨![1, 0, 2], by decide⟩

    let E : Fin 3 ↪ C.Bridge :=
      τ.trans D

    let S : Fin 3 → Finset V :=
      fun i => s (τ i)

    have hsubE (i : Fin 3) :
        (S i : Set V) ⊆ (E i).attachments := by
      intro x hx
      change x ∈ (D (τ i)).attachments
      apply hsubD (τ i)
      simpa [S] using hx

    have hsizeS (i : Fin 3) :
        2 ≤ (S i).card ∧ (S i).card ≤ 5 := by
      simpa [S] using hsize (τ i)

    have hAltS :
        ∀ i j, i ≠ j →
          C.Alternates (S i) (S j) := by
      intro i j hij
      have hij' : τ i ≠ τ j :=
        τ.injective.ne hij
      simpa [S] using hsAlt (τ i) (τ j) hij'

    have hzS0' :
        C.vertexAt z ∈ S 0 := by
      simpa [S, τ] using hzS1

    have hpS0' :
        C.vertexAt p ∈ S 0 := by
      simpa [S, τ] using hpS1

    have hqS0' :
        C.vertexAt q ∈ S 0 := by
      simpa [S, τ] using hqS1

    have hzS1' :
        C.vertexAt z ∈ S 1 := by
      simpa [S, τ] using hz0

    obtain ⟨f, r, hfS, hfr⟩ :=
      orderTripod S hpq hpz hqz
        hzS0' hpS0' hqS0' hzS1'

    exact
      ⟨E, S, f, r,
        hsubE, hsizeS, hAltS, hfS, hfr⟩

end GraphFormalization.CycleBridge.Cycle


namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- If two alternating attachment sets share a cycle vertex, then after
possibly exchanging the two sets, one set contains the shared vertex and
two further attachments, while the other contains an alternating pair
crossing the latter two attachments.

Thus the first set already supplies the three leaves of a tripod, and the
second set supplies a genuine crossing route. The shared attachment is kept
separately; it need not itself occur among the four vertices witnessing the
alternation. -/
lemma exists_tripod_and_crossing_pair_of_common_alternates
    {A B : Set V} {z : Fin C.walk.length}
    (hzA : C.vertexAt z ∈ A)
    (hzB : C.vertexAt z ∈ B)
    (hAB : C.Alternates A B) :
    (∃ p q u v : Fin C.walk.length,
        p < q ∧ u < v ∧
        p ≠ z ∧ q ≠ z ∧
        C.vertexAt z ∈ A ∧
        C.vertexAt p ∈ A ∧
        C.vertexAt q ∈ A ∧
        C.vertexAt u ∈ B ∧
        C.vertexAt v ∈ B ∧
        C.Alternates
          {C.vertexAt p, C.vertexAt q}
          {C.vertexAt u, C.vertexAt v}) ∨
      ∃ p q u v : Fin C.walk.length,
        p < q ∧ u < v ∧
        p ≠ z ∧ q ≠ z ∧
        C.vertexAt z ∈ B ∧
        C.vertexAt p ∈ B ∧
        C.vertexAt q ∈ B ∧
        C.vertexAt u ∈ A ∧
        C.vertexAt v ∈ A ∧
        C.Alternates
          {C.vertexAt p, C.vertexAt q}
          {C.vertexAt u, C.vertexAt v} := by
  classical
  obtain ⟨i, j, k, l, hij, hjk, hkl, h | h⟩ := hAB

  · have hik : i < k := lt_trans hij hjk
    have hjl : j < l := lt_trans hjk hkl
    have hcross :
        C.Alternates
          {C.vertexAt i, C.vertexAt k}
          {C.vertexAt j, C.vertexAt l} := by
      apply
        (C.alternates_pairs_iff i k j l hik hjl).2
      exact Or.inl ⟨hij, hjk, hkl⟩

    by_cases hz : z = i ∨ z = k
    · have hjz : j ≠ z := by
        rcases hz with hzi | hzk
        · subst z
          omega
        · subst z
          omega
      have hlz : l ≠ z := by
        rcases hz with hzi | hzk
        · subst z
          omega
        · subst z
          omega
      exact Or.inr
        ⟨j, l, i, k,
          hjl, hik, hjz, hlz,
          hzB, h.2.1, h.2.2.2,
          h.1, h.2.2.1,
          C.alternates_symm hcross⟩

    · have hiz : i ≠ z := by
        intro he
        apply hz
        exact Or.inl he.symm
      have hkz : k ≠ z := by
        intro he
        apply hz
        exact Or.inr he.symm
      exact Or.inl
        ⟨i, k, j, l,
          hik, hjl, hiz, hkz,
          hzA, h.1, h.2.2.1,
          h.2.1, h.2.2.2,
          hcross⟩

  · have hik : i < k := lt_trans hij hjk
    have hjl : j < l := lt_trans hjk hkl
    have hcross :
        C.Alternates
          {C.vertexAt i, C.vertexAt k}
          {C.vertexAt j, C.vertexAt l} := by
      apply
        (C.alternates_pairs_iff i k j l hik hjl).2
      exact Or.inl ⟨hij, hjk, hkl⟩

    by_cases hz : z = j ∨ z = l
    · have hiz : i ≠ z := by
        rcases hz with hzj | hzl
        · subst z
          omega
        · subst z
          omega
      have hkz : k ≠ z := by
        rcases hz with hzj | hzl
        · subst z
          omega
        · subst z
          omega
      exact Or.inr
        ⟨i, k, j, l,
          hik, hjl, hiz, hkz,
          hzB, h.1, h.2.2.1,
          h.2.1, h.2.2.2,
          hcross⟩

    · have hjz : j ≠ z := by
        intro he
        apply hz
        exact Or.inl he.symm
      have hlz : l ≠ z := by
        intro he
        apply hz
        exact Or.inr he.symm
      exact Or.inl
        ⟨j, l, i, k,
          hjl, hik, hjz, hlz,
          hzA, h.2.1, h.2.2.2,
          h.1, h.2.2.1,
          C.alternates_symm hcross⟩

/-- A pairwise alternating triangle with overlapping attachments admits a
normalized finite kernel in which bridge `0` already contains a genuine
tripod base and bridge `1` contains a pair crossing two of its leaves.

More precisely, `z`, `p`, and `q` are three distinct attachments of bridge
`0`, while `u` and `v` are attachments of bridge `1` whose endpoint pair
alternates with `{p,q}`. The shared point `z` also belongs to bridge `1`.

All three finite attachment kernels remain pairwise alternating and retain
the size bounds from the overlap reduction. This is the local configuration
used in the subsequent five- and six-point obstruction split. -/
theorem exists_tripod_crossing_pair_overlap_kernel
    (B : Fin 3 ↪ C.Bridge)
    (hAlt : ∀ i j, i ≠ j →
      C.Alternates (B i).attachments (B j).attachments)
    (hOverlap : ¬ ∀ i j, i ≠ j →
      Disjoint (B i).attachments (B j).attachments) :
    ∃ D : Fin 3 ↪ C.Bridge,
      ∃ s : Fin 3 → Finset V,
        ∃ z p q u v : Fin C.walk.length,
          p < q ∧
          u < v ∧
          p ≠ z ∧
          q ≠ z ∧
          C.vertexAt z ∈ s 0 ∧
          C.vertexAt p ∈ s 0 ∧
          C.vertexAt q ∈ s 0 ∧
          C.vertexAt z ∈ s 1 ∧
          C.vertexAt u ∈ s 1 ∧
          C.vertexAt v ∈ s 1 ∧
          C.Alternates
            {C.vertexAt p, C.vertexAt q}
            {C.vertexAt u, C.vertexAt v} ∧
          (∀ i, (s i : Set V) ⊆ (D i).attachments) ∧
          (∀ i, 2 ≤ (s i).card ∧ (s i).card ≤ 5) ∧
          (∀ i j, i ≠ j →
            C.Alternates (s i) (s j)) := by
  classical

  obtain
      ⟨e, z, s, hz0, hz1, hsSub, hsize, hsAlt, _⟩ :=
    C.exists_small_normalized_overlap_kernel B hAlt hOverlap

  let D : Fin 3 ↪ C.Bridge :=
    e.toEmbedding.trans B

  have hsubD (i : Fin 3) :
      (s i : Set V) ⊆ (D i).attachments := by
    simpa [D] using hsSub i

  have h01 :
      C.Alternates (s 0) (s 1) :=
    hsAlt 0 1 (by decide)

  rcases
      C.exists_tripod_and_crossing_pair_of_common_alternates
        (A := (s 0 : Set V))
        (B := (s 1 : Set V))
        (z := z)
        hz0 hz1 h01 with h0 | h1

  · obtain
      ⟨p, q, u, v,
        hpq, huv, hpz, hqz,
        hz0', hp0, hq0,
        hu1, hv1, hcross⟩ := h0

    exact
      ⟨D, s, z, p, q, u, v,
        hpq, huv, hpz, hqz,
        hz0', hp0, hq0,
        hz1, hu1, hv1,
        hcross, hsubD, hsize, hsAlt⟩

  · obtain
      ⟨p, q, u, v,
        hpq, huv, hpz, hqz,
        hz1', hp1, hq1,
        hu0, hv0, hcross⟩ := h1

    /- The second kernel set supplied the tripod. Exchange the first two
    bridge labels and their finite kernels so that the tripod bridge is again
    bridge zero. -/
    let τ : Fin 3 ↪ Fin 3 :=
      ⟨![1, 0, 2], by decide⟩

    let E : Fin 3 ↪ C.Bridge :=
      τ.trans D

    let S : Fin 3 → Finset V :=
      fun i => s (τ i)

    have hsubE (i : Fin 3) :
        (S i : Set V) ⊆ (E i).attachments := by
      intro x hx
      change x ∈ (D (τ i)).attachments
      apply hsubD (τ i)
      simpa [S] using hx

    have hsizeS (i : Fin 3) :
        2 ≤ (S i).card ∧ (S i).card ≤ 5 := by
      simpa [S] using hsize (τ i)

    have hAltS :
        ∀ i j, i ≠ j →
          C.Alternates (S i) (S j) := by
      intro i j hij
      have hij' : τ i ≠ τ j :=
        τ.injective.ne hij
      simpa [S] using hsAlt (τ i) (τ j) hij'

    have hzS0 :
        C.vertexAt z ∈ S 0 := by
      simpa [S, τ] using hz1'

    have hpS0 :
        C.vertexAt p ∈ S 0 := by
      simpa [S, τ] using hp1

    have hqS0 :
        C.vertexAt q ∈ S 0 := by
      simpa [S, τ] using hq1

    have hzS1 :
        C.vertexAt z ∈ S 1 := by
      simpa [S, τ] using hz0

    have huS1 :
        C.vertexAt u ∈ S 1 := by
      simpa [S, τ] using hu0

    have hvS1 :
        C.vertexAt v ∈ S 1 := by
      simpa [S, τ] using hv0

    exact
      ⟨E, S, z, p, q, u, v,
        hpq, huv, hpz, hqz,
        hzS0, hpS0, hqS0,
        hzS1, huS1, hvS1,
        hcross, hsubE, hsizeS, hAltS⟩

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- Suppose a set `A` alternates with both `L` and `R`. Extract one
two-point witness in `A` for each alternating relation.

Either the same pair can be used for both relations, or the two witness
pairs are genuinely different. In the latter case their union contains
at least three distinct cycle positions. We retain both crossing witnesses
and explicitly choose a third position outside the first pair; this is the
three-attachment input needed to build a second tripod later. -/
lemma exists_common_crossing_pair_or_third_attachment
    {A L R : Set V}
    (hLA : C.Alternates L A)
    (hRA : C.Alternates R A) :
    (∃ a b : Fin C.walk.length,
        a < b ∧
        C.vertexAt a ∈ A ∧
        C.vertexAt b ∈ A ∧
        C.Alternates L
          {C.vertexAt a, C.vertexAt b} ∧
        C.Alternates R
          {C.vertexAt a, C.vertexAt b}) ∨
      ∃ a b c d r : Fin C.walk.length,
        a < b ∧
        c < d ∧
        C.vertexAt a ∈ A ∧
        C.vertexAt b ∈ A ∧
        C.vertexAt c ∈ A ∧
        C.vertexAt d ∈ A ∧
        C.Alternates L
          {C.vertexAt a, C.vertexAt b} ∧
        C.Alternates R
          {C.vertexAt c, C.vertexAt d} ∧
        C.vertexAt r ∈ A ∧
        r ≠ a ∧
        r ≠ b := by
  classical

  obtain ⟨a, b, hab, ha, hb, hL⟩ :=
    C.exists_pair_subset_alternates hLA
  obtain ⟨c, d, hcd, hc, hd, hR⟩ :=
    C.exists_pair_subset_alternates hRA

  by_cases he :
      ({C.vertexAt a, C.vertexAt b} : Set V) =
        {C.vertexAt c, C.vertexAt d}

  /- The two extracted pairs are the same set of cycle vertices.
  Since `vertexAt` is injective on the chosen cycle positions, the
  first ordered pair itself can be retained as the common witness. -/
  · have hR' :
        C.Alternates R
          {C.vertexAt a, C.vertexAt b} := by
      rw [he]
      exact hR

    exact Or.inl
      ⟨a, b, hab, ha, hb, hL, hR'⟩

  /-
  The second pair differs from `{a,b}`, so one of its endpoints gives a third
  position in `A`.
  -/
  · by_cases hca : c = a
    · subst c

      have hda : d ≠ a := by
        omega

      have hdb : d ≠ b := by
        intro hdb
        apply he
        subst d
        rfl

      exact Or.inr
        ⟨a, b, a, d, d,
          hab, hcd,
          ha, hb, ha, hd,
          hL, hR,
          hd, hda, hdb⟩

    · by_cases hcb : c = b
      · subst c

        have hda : d ≠ a := by
          omega
        have hdb : d ≠ b := by
          omega

        exact Or.inr
          ⟨a, b, b, d, d,
            hab, hcd,
            ha, hb, hb, hd,
            hL, hR,
            hd, hda, hdb⟩

      · exact Or.inr
          ⟨a, b, c, d, c,
            hab, hcd,
            ha, hb, hc, hd,
            hL, hR,
            hc, hca, hcb⟩

/-- For the tripod of bridge `0` and the crossing pair of bridge `1`, bridge `2`
either supplies a pair alternating with both sets or has three distinct
attachments witnessing the two alternations. -/
theorem exists_tripod_crossing_pair_with_third_split
    (B : Fin 3 ↪ C.Bridge)
    (hAlt : ∀ i j, i ≠ j →
      C.Alternates (B i).attachments (B j).attachments)
    (hOverlap : ¬ ∀ i j, i ≠ j →
      Disjoint (B i).attachments (B j).attachments) :
    ∃ D : Fin 3 ↪ C.Bridge,
      ∃ s : Fin 3 → Finset V,
        ∃ z p q u v : Fin C.walk.length,
          p < q ∧
          u < v ∧
          p ≠ z ∧
          q ≠ z ∧
          C.vertexAt z ∈ s 0 ∧
          C.vertexAt p ∈ s 0 ∧
          C.vertexAt q ∈ s 0 ∧
          C.vertexAt z ∈ s 1 ∧
          C.vertexAt u ∈ s 1 ∧
          C.vertexAt v ∈ s 1 ∧
          C.Alternates
            {C.vertexAt p, C.vertexAt q}
            {C.vertexAt u, C.vertexAt v} ∧
          (∀ i, (s i : Set V) ⊆
            (D i).attachments) ∧
          (∀ i, 2 ≤ (s i).card ∧
            (s i).card ≤ 5) ∧
          (∀ i j, i ≠ j →
            C.Alternates (s i) (s j)) ∧
          ((∃ a b : Fin C.walk.length,
              a < b ∧
              C.vertexAt a ∈ s 2 ∧
              C.vertexAt b ∈ s 2 ∧
              C.Alternates (s 0)
                {C.vertexAt a, C.vertexAt b} ∧
              C.Alternates (s 1)
                {C.vertexAt a, C.vertexAt b}) ∨
            ∃ a b c d r : Fin C.walk.length,
              a < b ∧
              c < d ∧
              C.vertexAt a ∈ s 2 ∧
              C.vertexAt b ∈ s 2 ∧
              C.vertexAt c ∈ s 2 ∧
              C.vertexAt d ∈ s 2 ∧
              C.Alternates (s 0)
                {C.vertexAt a, C.vertexAt b} ∧
              C.Alternates (s 1)
                {C.vertexAt c, C.vertexAt d} ∧
              C.vertexAt r ∈ s 2 ∧
              r ≠ a ∧
              r ≠ b) := by
  classical

  obtain
      ⟨D, s, z, p, q, u, v,
        hpq, huv, hpz, hqz,
        hz0, hp0, hq0,
        hz1, hu1, hv1,
        hcross, hsub, hsize, hsAlt⟩ :=
    C.exists_tripod_crossing_pair_overlap_kernel
      B hAlt hOverlap

  have h02 :
      C.Alternates (s 0) (s 2) :=
    hsAlt 0 2 (by decide)

  have h12 :
      C.Alternates (s 1) (s 2) :=
    hsAlt 1 2 (by decide)

  obtain hThird :=
    C.exists_common_crossing_pair_or_third_attachment
      (A := (s 2 : Set V))
      (L := (s 0 : Set V))
      (R := (s 1 : Set V))
      h02 h12

  exact
    ⟨D, s, z, p, q, u, v,
      hpq, huv, hpz, hqz,
      hz0, hp0, hq0,
      hz1, hu1, hv1,
      hcross, hsub, hsize, hsAlt,
      hThird⟩

/-- In the second branch of the preceding split, bridge `2` really has
three distinct attachments and therefore contains an actual tripod.
The construction is recorded explicitly here because the next obstruction
argument uses its arms, not merely the cardinality of the attachment set. -/
lemma exists_third_tripod_of_distinct_pair_witnesses
    {D : Fin 3 ↪ C.Bridge}
    {s : Fin 3 → Finset V}
    {a b r : Fin C.walk.length}
    (hsub : (s 2 : Set V) ⊆ (D 2).attachments)
    (ha : C.vertexAt a ∈ s 2)
    (hb : C.vertexAt b ∈ s 2)
    (hr : C.vertexAt r ∈ s 2)
    (hab : a ≠ b)
    (hra : r ≠ a)
    (hrb : r ≠ b) :
    ∃ t : Fin 3 ↪ V,
      (∀ i, t i ∈ (D 2).attachments) ∧
      Nonempty ((D 2).Tripod t) := by
  classical

  let t : Fin 3 ↪ V :=
    { toFun := ![
        C.vertexAt a,
        C.vertexAt b,
        C.vertexAt r]
      inj' := by
        intro i j hij
        fin_cases i <;> fin_cases j
        · rfl
        · exfalso
          exact hab
            (C.vertexAt.injective hij)
        · exfalso
          exact hra
            (C.vertexAt.injective hij).symm
        · exfalso
          exact hab
            (C.vertexAt.injective hij).symm
        · rfl
        · exfalso
          exact hrb
            (C.vertexAt.injective hij).symm
        · exfalso
          exact hra
            (C.vertexAt.injective hij)
        · exfalso
          exact hrb
            (C.vertexAt.injective hij)
        · rfl }

  have ht (i : Fin 3) :
      t i ∈ (D 2).attachments := by
    fin_cases i
    · exact hsub ha
    · exact hsub hb
    · exact hsub hr

  exact
    ⟨t, ht, (D 2).exists_tripod t ht⟩

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- A cyclic rotation of the five-point tripod obstruction.
The tripod uses positions 1, 2, 4, while the other bridges join
0--2 and 1--3. The resulting nine paths form a subdivision of `K₃,₃`. -/
theorem hasTopologicalMinor_K33_of_rotated_five_point_tripod
    (f : Fin 5 ↪o Fin C.walk.length) (B : Fin 3 ↪ C.Bridge)
    (hT : ∀ j : Fin 3,
      C.vertexAt (f (![1, 2, 4] j)) ∈ (B 0).attachments)
    (h02 : C.vertexAt (f 0) ∈ (B 1).attachments ∧
      C.vertexAt (f 2) ∈ (B 1).attachments)
    (h13 : C.vertexAt (f 1) ∈ (B 2).attachments ∧
      C.vertexAt (f 3) ∈ (B 2).attachments) :
    HasTopologicalMinor G K33 := by
  classical
  let a : Fin 5 ↪ V := f.toEmbedding.trans C.vertexAt
  have ha (i : Fin 5) : a i ∈ C.vertices := C.vertexAt_mem (f i)
  have hne (i j : Fin 5) (h : i ≠ j) : a i ≠ a j := a.injective.ne h

  let L : Fin 2 ↪ Fin 5 := ⟨![0, 3], by decide⟩
  let R : Fin 3 ↪ Fin 5 := ⟨![1, 2, 4], by decide⟩
  obtain ⟨T⟩ := (B 0).exists_tripod (R.trans a) hT
  let P := (B 1).route h02.1 h02.2 (hne 0 2 (by decide))
  let Q := (B 2).route h13.1 h13.2 (hne 1 3 (by decide))

  let A01 := C.forwardArc (f 0) (f 1) (f.monotone (by decide))
  let A23 := C.forwardArc (f 2) (f 3) (f.monotone (by decide))
  let A34 := C.forwardArc (f 3) (f 4) (f.monotone (by decide))
  let A40 := C.wrapArc (f 4) (f 0)

  /- Four cycle gaps and the interiors of the two route bridges are
  pairwise disjoint regions for all six non-tripod paths. -/
  let g : Fin 4 ↪ Fin 5 := ⟨![0, 2, 3, 4], by decide⟩
  let region (t : Fin 6) (x : V) : Prop :=
    if ht : t.val < 4 then
      ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧ C.vertexAt k = x
    else
      x ∈ (B ⟨t.val - 4 + 1, by have := t.isLt; omega⟩).interior

  have hav (t : Fin 6) {x : V} (hx : region t x) :
      x ∉ Set.range a := by
    rintro ⟨j, he⟩
    dsimp only [region] at hx
    split_ifs at hx with ht
    · obtain ⟨k, hk, hke⟩ := hx
      exact C.gap_avoids_marked f _ j hk
        (C.vertexAt.injective (hke.trans he.symm))
    · exact (B _).interior_not_on_cycle hx
        (he ▸ C.vertexAt_mem (f j))

  have hdisj {t u : Fin 6} (htu : t ≠ u) {x : V}
      (htx : region t x) (hux : region u x) : False := by
    dsimp only [region] at htx hux
    by_cases ht : t.val < 4 <;> by_cases hu : u.val < 4
    · simp [ht] at htx
      simp [hu] at hux
      obtain ⟨k, hk, hke⟩ := htx
      obtain ⟨l, hl, hle⟩ := hux
      have he : k = l :=
        C.vertexAt.injective (hke.trans hle.symm)
      subst l
      have hgu :
          g ⟨t.val, ht⟩ ≠ g ⟨u.val, hu⟩ := by
        intro h
        have hi :
            (⟨t.val, ht⟩ : Fin 4) =
              ⟨u.val, hu⟩ := g.injective h
        have hv : t.val = u.val := by
          simpa using congrArg Fin.val hi
        exact htu (Fin.ext hv)
      exact C.gap_disjoint f hgu hk hl

    · simp [ht] at htx
      simp [hu] at hux
      obtain ⟨k, _, hk⟩ := htx
      exact (B _).interior_not_on_cycle hux
        (hk ▸ C.vertexAt_mem k)

    · simp [ht] at htx
      simp [hu] at hux
      obtain ⟨k, _, hk⟩ := hux
      exact (B _).interior_not_on_cycle htx
        (hk ▸ C.vertexAt_mem k)

    · simp [ht] at htx
      simp [hu] at hux
      have hB :=
        B.injective (Bridge.eq_of_common_interior htx hux)
      have hv := congrArg Fin.val hB
      apply htu
      apply Fin.ext
      change t.val - 4 + 1 = u.val - 4 + 1 at hv
      omega

  have hout (t : Fin 6) {x : V} (hx : region t x) :
      x ∉ (B 0).interior := by
    intro hx0
    dsimp only [region] at hx
    split_ifs at hx with ht
    · obtain ⟨k, _, hk⟩ := hx
      exact (B 0).interior_not_on_cycle hx0
        (hk ▸ C.vertexAt_mem k)
    · have he :=
        congrArg Fin.val
          (B.injective (Bridge.eq_of_common_interior hx hx0))
      change t.val - 4 + 1 = 0 at he
      omega

  /- Left branch vertices are positions 0 and 3.
  The right side consists of the three tripod leaves 1, 2 and 4. -/
  let q : ∀ i : Fin 2, ∀ j : Fin 3,
      G.Walk (a (L i)) (a (R j)) :=
    Fin.cases
      (Fin.cases A01
        (Fin.cases P.walk
          (Fin.cases A40.reverse
            (fun j => j.elim0))))
      (Fin.cases
        (Fin.cases Q.walk.reverse
          (Fin.cases A23.reverse
            (Fin.cases A34
              (fun j => j.elim0))))
        (fun i => i.elim0))

  let label : Fin 2 → Fin 3 → Fin 6 :=
    ![![0, 4, 3], ![5, 1, 2]]

  have hlabel :
      ∀ i j k l, (i, j) ≠ (k, l) →
        label i j ≠ label k l := by
    decide

  have hq (i : Fin 2) (j : Fin 3) :
      (q i j).IsPath := by
    fin_cases i <;> fin_cases j
    · exact C.forwardArc_isPath
        (f 0) (f 1) (f.monotone (by decide))
    · exact P.isPath
    · exact
        (C.wrapArc_isPath
          (f.strictMono
            (show (0 : Fin 5) < 4 by decide))).reverse
    · exact Q.isPath.reverse
    · exact
        (C.forwardArc_isPath
          (f 2) (f 3) (f.monotone (by decide))).reverse
    · exact C.forwardArc_isPath
        (f 3) (f 4) (f.monotone (by decide))

  have hloc (i : Fin 2) (j : Fin 3) {x : V}
      (hx : x ∈ internalVertexSet (q i j)) :
      region (label i j) x := by
    fin_cases i <;> fin_cases j

    · change x ∈ internalVertexSet A01 at hx
      obtain ⟨k, h0k, hk1, hk⟩ :=
        C.internal_forwardArc _ hx
      change ∃ k,
        C.Gap f (g (0 : Fin 4)) k ∧
          C.vertexAt k = x
      exact ⟨k, by simpa [Gap, g] using And.intro h0k hk1, hk⟩

    · exact P.internal_mem x hx.1 hx.2.1 hx.2.2

    · change x ∈ internalVertexSet A40.reverse at hx
      rw [internalVertexSet_reverse] at hx
      obtain ⟨k, hk, he⟩ := C.internal_wrapArc hx
      change ∃ k,
        C.Gap f (g (3 : Fin 4)) k ∧
          C.vertexAt k = x
      exact ⟨k, by simpa [Gap, g] using hk, he⟩

    · change x ∈ internalVertexSet Q.walk.reverse at hx
      rw [internalVertexSet_reverse] at hx
      exact Q.internal_mem x hx.1 hx.2.1 hx.2.2

    · change x ∈ internalVertexSet A23.reverse at hx
      rw [internalVertexSet_reverse] at hx
      obtain ⟨k, h2k, hk3, hk⟩ :=
        C.internal_forwardArc _ hx
      change ∃ k,
        C.Gap f (g (1 : Fin 4)) k ∧
          C.vertexAt k = x
      exact ⟨k, by simpa [Gap, g] using And.intro h2k hk3, hk⟩

    · change x ∈ internalVertexSet A34 at hx
      obtain ⟨k, h3k, hk4, hk⟩ :=
        C.internal_forwardArc _ hx
      change ∃ k,
        C.Gap f (g (2 : Fin 4)) k ∧
          C.vertexAt k = x
      exact ⟨k, by simpa [Gap, g] using And.intro h3k hk4, hk⟩

  have hcenter (i : Fin 5) : T.center ≠ a i :=
    fun h => T.center_not_on_cycle (h.symm ▸ ha i)

  let b : Fin 3 ⊕ Fin 3 ↪ V :=
    { toFun :=
        Sum.elim
          (Fin.cases T.center
            (Fin.cases (a 0) (fun _ => a 3)))
          (fun j => a (R j))
      inj' := by
        rintro (i | i) (j | j) h <;>
          fin_cases i <;> fin_cases j <;>
          first
          | rfl
          | exact (hcenter _ h).elim
          | exact (hcenter _ h.symm).elim
          | exact (hne _ _ (by decide) h).elim }

  let p : ∀ i j : Fin 3,
      G.Walk (b (.inl i)) (b (.inr j)) :=
    Fin.cases T.arm
      (Fin.cases (q 0)
        (Fin.cases (q 1)
          (fun i => i.elim0)))

  have hTa (j : Fin 3) {x : V}
      (hx : x ∈ internalVertexSet (T.arm j)) :
      x ∉ Set.range b := by
    have hxI := T.mem_interior_of_mem_internalVertexSet_arm j hx
    rintro ⟨k | k, hk⟩
    · fin_cases k
      · exact hx.2.1 hk.symm
      · exact (B 0).interior_not_on_cycle hxI
          (hk ▸ ha 0)
      · exact (B 0).interior_not_on_cycle hxI
          (hk ▸ ha 3)
    · exact (B 0).interior_not_on_cycle hxI
        (hk ▸ ha (R k))

  have hqa (i : Fin 2) (j : Fin 3) {x : V}
      (hx : x ∈ internalVertexSet (q i j)) :
      x ∉ Set.range b := by
    have hl := hloc i j hx
    rintro ⟨k | k, hk⟩
    · fin_cases k
      · exact hout _ hl (hk ▸ T.center_mem)
      · exact hav _ hl ⟨0, hk⟩
      · exact hav _ hl ⟨3, hk⟩
    · exact hav _ hl ⟨R k, hk⟩

  have hTq (j : Fin 3) (i : Fin 2) (l : Fin 3) :
      Disjoint (internalVertexSet (T.arm j))
        (internalVertexSet (q i l)) :=
    Set.disjoint_left.mpr
      (fun x hx hy =>
        hout _ (hloc i l hy)
          (T.mem_interior_of_mem_internalVertexSet_arm j hx))

  have hqq (i k : Fin 2) (j l : Fin 3)
      (hne' : (i, j) ≠ (k, l)) :
      Disjoint (internalVertexSet (q i j))
        (internalVertexSet (q k l)) :=
    Set.disjoint_left.mpr
      (fun _ hx hy =>
        hdisj (hlabel i j k l hne')
          (hloc i j hx) (hloc k l hy))

  refine ⟨Model.ofBipartitePaths b p ?_ ?_ ?_⟩

  · intro i j
    fin_cases i
    · exact T.arm_isPath j
    · exact hq 0 j
    · exact hq 1 j

  · intro i j x hx
    fin_cases i
    · exact hTa j hx
    · exact hqa 0 j hx
    · exact hqa 1 j hx

  · intro i j k l hne'
    fin_cases i <;> fin_cases k
    · exact Set.disjoint_left.mpr
        (fun x hx hy =>
          hx.2.1
            (T.common_eq_center j l
              (fun h => hne' (by rw [h]))
              x hx.1 hy.1))
    · exact hTq j 0 l
    · exact hTq j 1 l
    · exact (hTq l 0 j).symm
    · exact hqq 0 0 j l
        (fun h =>
          hne'
            (congrArg
              (fun t : Fin 2 × Fin 3 =>
                (t.1.succ, t.2)) h))
    · exact hqq 0 1 j l
        (by
          intro h
          exact
            (show (0 : Fin 2) ≠ 1 by decide)
              (Prod.mk.inj h).1)
    · exact (hTq l 1 j).symm
    · exact hqq 1 0 j l
        (by
          intro h
          exact
            (show (1 : Fin 2) ≠ 0 by decide)
              (Prod.mk.inj h).1)
    · exact hqq 1 1 j l
        (fun h =>
          hne'
            (congrArg
              (fun t : Fin 2 × Fin 3 =>
                (t.1.succ, t.2)) h))

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle

universe u

open _root_.SimpleGraph
open TopologicalMinor

variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- If the four vertices of an alternating frame are not all contained in
`A`, then simultaneous alternation of `A` with the two crossing frame pairs
has a finite cyclic-order classification.

The first alternative is a two-point subset of `A` crossing both frame
pairs. Otherwise the remaining alternatives are exactly the four five-point
tripod sectors and the four six-point tripod sectors. -/
private lemma alternating_frame_sector_classification
    {A : Set V} {i j k l : Fin C.walk.length}
    (hij : i < j) (hjk : j < k) (hkl : k < l)
    (h0 : C.Alternates A {C.vertexAt i, C.vertexAt k})
    (h1 : C.Alternates A {C.vertexAt j, C.vertexAt l})
    (hfour : ¬ (C.vertexAt i ∈ A ∧ C.vertexAt j ∈ A ∧
      C.vertexAt k ∈ A ∧ C.vertexAt l ∈ A)) :
    (∃ a b : Fin C.walk.length,
        C.vertexAt a ∈ A ∧
        C.vertexAt b ∈ A ∧
        C.Alternates
          {C.vertexAt a, C.vertexAt b}
          {C.vertexAt i, C.vertexAt k} ∧
        C.Alternates
          {C.vertexAt a, C.vertexAt b}
          {C.vertexAt j, C.vertexAt l}) ∨
      ((∃ r : Fin C.walk.length,
          C.vertexAt r ∈ A ∧
          (r < i ∨ l < r) ∧
          C.vertexAt j ∈ A ∧
          C.vertexAt k ∈ A) ∨
       (∃ r : Fin C.walk.length,
          C.vertexAt r ∈ A ∧
          i < r ∧ r < j ∧
          C.vertexAt k ∈ A ∧
          C.vertexAt l ∈ A) ∨
       (∃ r : Fin C.walk.length,
          C.vertexAt r ∈ A ∧
          j < r ∧ r < k ∧
          C.vertexAt l ∈ A ∧
          C.vertexAt i ∈ A) ∨
       (∃ r : Fin C.walk.length,
          C.vertexAt r ∈ A ∧
          k < r ∧ r < l ∧
          C.vertexAt i ∈ A ∧
          C.vertexAt j ∈ A) ∨
       (∃ r s : Fin C.walk.length,
          C.vertexAt i ∈ A ∧
          C.vertexAt r ∈ A ∧
          j < r ∧ r < k ∧
          C.vertexAt s ∈ A ∧
          k < s ∧ s < l) ∨
       (∃ r s : Fin C.walk.length,
          C.vertexAt j ∈ A ∧
          C.vertexAt r ∈ A ∧
          k < r ∧ r < l ∧
          C.vertexAt s ∈ A ∧
          (s < i ∨ l < s)) ∨
       (∃ r s : Fin C.walk.length,
          C.vertexAt k ∈ A ∧
          C.vertexAt r ∈ A ∧
          (r < i ∨ l < r) ∧
          C.vertexAt s ∈ A ∧
          i < s ∧ s < j) ∨
       ∃ r s : Fin C.walk.length,
          C.vertexAt l ∈ A ∧
          C.vertexAt r ∈ A ∧
          i < r ∧ r < j ∧
          C.vertexAt s ∈ A ∧
          j < s ∧ s < k) := by
  classical

  have hik : i < k := lt_trans hij hjk
  have hjl : j < l := lt_trans hjk hkl

  let S0 : Prop :=
    ∃ r, C.vertexAt r ∈ A ∧ (r < i ∨ l < r)
  let S1 : Prop :=
    ∃ r, C.vertexAt r ∈ A ∧ i < r ∧ r < j
  let S2 : Prop :=
    ∃ r, C.vertexAt r ∈ A ∧ j < r ∧ r < k
  let S3 : Prop :=
    ∃ r, C.vertexAt r ∈ A ∧ k < r ∧ r < l

  let E0 : Prop := C.vertexAt i ∈ A
  let E1 : Prop := C.vertexAt j ∈ A
  let E2 : Prop := C.vertexAt k ∈ A
  let E3 : Prop := C.vertexAt l ∈ A

  obtain ⟨x, y, hxA, hyA, hix, hxk, hyout⟩ :=
    (C.alternates_pair_iff i k hik).mp h0

  have hI0 : S1 ∨ E1 ∨ S2 := by
    by_cases hxj : x < j
    · exact Or.inl ⟨x, hxA, hix, hxj⟩
    by_cases hjx : j < x
    · exact Or.inr (Or.inr ⟨x, hxA, hjx, hxk⟩)
    · have hx : x = j := by omega
      subst x
      exact Or.inr (Or.inl hxA)

  have hO0 : S3 ∨ E3 ∨ S0 := by
    rcases hyout with hyi | hky
    · exact Or.inr (Or.inr ⟨y, hyA, Or.inl hyi⟩)
    · by_cases hyl : y < l
      · exact Or.inl ⟨y, hyA, hky, hyl⟩
      by_cases hly : l < y
      · exact Or.inr (Or.inr ⟨y, hyA, Or.inr hly⟩)
      · have hy : y = l := by omega
        subst y
        exact Or.inr (Or.inl hyA)

  obtain ⟨u, v, huA, hvA, hju, hul, hvout⟩ :=
    (C.alternates_pair_iff j l hjl).mp h1

  have hI1 : S2 ∨ E2 ∨ S3 := by
    by_cases huk : u < k
    · exact Or.inl ⟨u, huA, hju, huk⟩
    by_cases hku : k < u
    · exact Or.inr (Or.inr ⟨u, huA, hku, hul⟩)
    · have hu : u = k := by omega
      subst u
      exact Or.inr (Or.inl huA)

  have hO1 : S0 ∨ E0 ∨ S1 := by
    rcases hvout with hvj | hlv
    · by_cases hvi : v < i
      · exact Or.inl ⟨v, hvA, Or.inl hvi⟩
      by_cases hiv : i < v
      · exact Or.inr (Or.inr ⟨v, hvA, hiv, hvj⟩)
      · have hv : v = i := by omega
        subst v
        exact Or.inr (Or.inl hvA)
    · exact Or.inl ⟨v, hvA, Or.inr hlv⟩

  /- Points in opposite open sectors themselves form a pair alternating
  with both crossing frame pairs. -/
  by_cases h02 : S0 ∧ S2
  · rcases h02 with
      ⟨⟨a, haA, hai | hla⟩, ⟨b, hbA, hjb, hbk⟩⟩

    · left
      refine ⟨a, b, haA, hbA, ?_, ?_⟩
      · exact
          ⟨a, i, b, k,
            hai, lt_trans hij hjb, hbk,
            Or.inl ⟨by simp, by simp, by simp, by simp⟩⟩
      · exact
          ⟨a, j, b, l,
            lt_trans hai hij, hjb, lt_trans hbk hkl,
            Or.inl ⟨by simp, by simp, by simp, by simp⟩⟩

    · left
      refine ⟨a, b, haA, hbA, ?_, ?_⟩
      · exact
          ⟨i, b, k, a,
            lt_trans hij hjb, hbk, lt_trans hkl hla,
            Or.inr ⟨by simp, by simp, by simp, by simp⟩⟩
      · exact
          ⟨j, b, l, a,
            hjb, lt_trans hbk hkl, hla,
            Or.inr ⟨by simp, by simp, by simp, by simp⟩⟩

  by_cases h13 : S1 ∧ S3
  · rcases h13 with
      ⟨⟨a, haA, hia, haj⟩,
        ⟨b, hbA, hkb, hbl⟩⟩

    left
    refine ⟨a, b, haA, hbA, ?_, ?_⟩
    · exact
        ⟨i, a, k, b,
          hia, lt_trans haj hjk, hkb,
          Or.inr ⟨by simp, by simp, by simp, by simp⟩⟩
    · exact
        ⟨a, j, b, l,
          haj, lt_trans hjk hkb, hbl,
          Or.inl ⟨by simp, by simp, by simp, by simp⟩⟩

  have hE : ¬ (E0 ∧ E1 ∧ E2 ∧ E3) := by
    simpa [E0, E1, E2, E3] using hfour

  /- With both opposite-sector pairs excluded, the four incidence
  conditions force exactly one of eight residual patterns. -/
  have hcases :
      (S0 ∧ E1 ∧ E2) ∨
      (S1 ∧ E2 ∧ E3) ∨
      (S2 ∧ E3 ∧ E0) ∨
      (S3 ∧ E0 ∧ E1) ∨
      (E0 ∧ S2 ∧ S3) ∨
      (E1 ∧ S3 ∧ S0) ∨
      (E2 ∧ S0 ∧ S1) ∨
      (E3 ∧ S1 ∧ S2) := by

    by_cases hs0 : S0

    · have hs2 : ¬ S2 := by
        intro hs2
        exact h02 ⟨hs0, hs2⟩

      by_cases hs1 : S1

      · have hs3 : ¬ S3 := by
          intro hs3
          exact h13 ⟨hs1, hs3⟩

        have he2 : E2 := by
          rcases hI1 with hs2' | he2 | hs3'
          · exact (hs2 hs2').elim
          · exact he2
          · exact (hs3 hs3').elim

        right
        right
        right
        right
        right
        right
        left
        exact ⟨he2, hs0, hs1⟩

      · have he1 : E1 := by
          rcases hI0 with hs1' | he1 | hs2'
          · exact (hs1 hs1').elim
          · exact he1
          · exact (hs2 hs2').elim

        by_cases hs3 : S3

        · right
          right
          right
          right
          right
          left
          exact ⟨he1, hs3, hs0⟩

        · have he2 : E2 := by
            rcases hI1 with hs2' | he2 | hs3'
            · exact (hs2 hs2').elim
            · exact he2
            · exact (hs3 hs3').elim

          left
          exact ⟨hs0, he1, he2⟩

    · by_cases hs2 : S2

      · by_cases hs1 : S1

        · have hs3 : ¬ S3 := by
            intro hs3
            exact h13 ⟨hs1, hs3⟩

          have he3 : E3 := by
            rcases hO0 with hs3' | he3 | hs0'
            · exact (hs3 hs3').elim
            · exact he3
            · exact (hs0 hs0').elim

          right
          right
          right
          right
          right
          right
          right
          exact ⟨he3, hs1, hs2⟩

        · have he0 : E0 := by
            rcases hO1 with hs0' | he0 | hs1'
            · exact (hs0 hs0').elim
            · exact he0
            · exact (hs1 hs1').elim

          by_cases hs3 : S3

          · right
            right
            right
            right
            left
            exact ⟨he0, hs2, hs3⟩

          · have he3 : E3 := by
              rcases hO0 with hs3' | he3 | hs0'
              · exact (hs3 hs3').elim
              · exact he3
              · exact (hs0 hs0').elim

            right
            right
            left
            exact ⟨hs2, he3, he0⟩

      · by_cases hs1 : S1

        · have hs3 : ¬ S3 := by
            intro hs3
            exact h13 ⟨hs1, hs3⟩

          have he2 : E2 := by
            rcases hI1 with hs2' | he2 | hs3'
            · exact (hs2 hs2').elim
            · exact he2
            · exact (hs3 hs3').elim

          have he3 : E3 := by
            rcases hO0 with hs3' | he3 | hs0'
            · exact (hs3 hs3').elim
            · exact he3
            · exact (hs0 hs0').elim

          right
          left
          exact ⟨hs1, he2, he3⟩

        · have he1 : E1 := by
            rcases hI0 with hs1' | he1 | hs2'
            · exact (hs1 hs1').elim
            · exact he1
            · exact (hs2 hs2').elim

          by_cases hs3 : S3

          · have he0 : E0 := by
              rcases hO1 with hs0' | he0 | hs1'
              · exact (hs0 hs0').elim
              · exact he0
              · exact (hs1 hs1').elim

            right
            right
            right
            left
            exact ⟨hs3, he0, he1⟩

          · have he2 : E2 := by
              rcases hI1 with hs2' | he2 | hs3'
              · exact (hs2 hs2').elim
              · exact he2
              · exact (hs3 hs3').elim

            have he3 : E3 := by
              rcases hO0 with hs3' | he3 | hs0'
              · exact (hs3 hs3').elim
              · exact he3
              · exact (hs0 hs0').elim

            have he0 : E0 := by
              rcases hO1 with hs0' | he0 | hs1'
              · exact (hs0 hs0').elim
              · exact he0
              · exact (hs1 hs1').elim

            exact (hE ⟨he0, he1, he2, he3⟩).elim

  right
  rcases hcases with h | h | h | h | h | h | h | h

  · rcases h with ⟨⟨r, hrA, hr⟩, hjA, hkA⟩
    left
    exact ⟨r, hrA, hr, hjA, hkA⟩

  · rcases h with
      ⟨⟨r, hrA, hir, hrj⟩, hkA, hlA⟩
    right
    left
    exact ⟨r, hrA, hir, hrj, hkA, hlA⟩

  · rcases h with
      ⟨⟨r, hrA, hjr, hrk⟩, hlA, hiA⟩
    right
    right
    left
    exact ⟨r, hrA, hjr, hrk, hlA, hiA⟩

  · rcases h with
      ⟨⟨r, hrA, hkr, hrl⟩, hiA, hjA⟩
    right
    right
    right
    left
    exact ⟨r, hrA, hkr, hrl, hiA, hjA⟩

  · rcases h with
      ⟨hiA,
        ⟨r, hrA, hjr, hrk⟩,
        ⟨s, hsA, hks, hsl⟩⟩
    right
    right
    right
    right
    left
    exact
      ⟨r, s, hiA,
        hrA, hjr, hrk,
        hsA, hks, hsl⟩

  · rcases h with
      ⟨hjA,
        ⟨r, hrA, hkr, hrl⟩,
        ⟨s, hsA, hs⟩⟩
    right
    right
    right
    right
    right
    left
    exact
      ⟨r, s, hjA,
        hrA, hkr, hrl,
        hsA, hs⟩

  · rcases h with
      ⟨hkA,
        ⟨r, hrA, hr⟩,
        ⟨s, hsA, his, hsj⟩⟩
    right
    right
    right
    right
    right
    right
    left
    exact
      ⟨r, s, hkA,
        hrA, hr,
        hsA, his, hsj⟩

  · rcases h with
      ⟨hlA,
        ⟨r, hrA, hir, hrj⟩,
        ⟨s, hsA, hjs, hsk⟩⟩
    right
    right
    right
    right
    right
    right
    right
    exact
      ⟨r, s, hlA,
        hrA, hir, hrj,
        hsA, hjs, hsk⟩

/-- The residual noninterleaving condition at a third attachment set rules
out the only four-frame degeneration: containing all four vertices of two
crossing endpoint pairs. -/
private lemma not_all_frame_vertices_of_noninterleaving
    {A L R : Set V} {i j k l : Fin C.walk.length}
    (hij : i < j) (hjk : j < k) (hkl : k < l)
    (hiL : C.vertexAt i ∈ L)
    (hkL : C.vertexAt k ∈ L)
    (hjR : C.vertexAt j ∈ R)
    (hlR : C.vertexAt l ∈ R)
    (hN : ¬ C.Alternates (A ∩ L) (A ∩ R)) :
    ¬ (C.vertexAt i ∈ A ∧ C.vertexAt j ∈ A ∧
      C.vertexAt k ∈ A ∧ C.vertexAt l ∈ A) := by
  rintro ⟨hiA, hjA, hkA, hlA⟩

  have hL :
      ({C.vertexAt i, C.vertexAt k} : Set V) ⊆ A ∩ L := by
    intro x hx
    rcases hx with hx | hx
    · subst x
      exact ⟨hiA, hiL⟩
    · have hx : x = C.vertexAt k :=
        Set.mem_singleton_iff.mp hx
      subst x
      exact ⟨hkA, hkL⟩

  have hR :
      ({C.vertexAt j, C.vertexAt l} : Set V) ⊆ A ∩ R := by
    intro x hx
    rcases hx with hx | hx
    · subst x
      exact ⟨hjA, hjR⟩
    · have hx : x = C.vertexAt l :=
        Set.mem_singleton_iff.mp hx
      subst x
      exact ⟨hlA, hlR⟩

  have hFrame :
      C.Alternates
        ({C.vertexAt i, C.vertexAt k} : Set V)
        ({C.vertexAt j, C.vertexAt l} : Set V) := by
    refine
      ⟨i, j, k, l, hij, hjk, hkl, Or.inl ?_⟩
    exact
      ⟨by simp, by simp, by simp, by simp⟩

  exact hN (C.alternates_mono hL hR hFrame)

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- Five cyclically ordered vertices with a tripod at positions 0, 2, 3,
a route from 1 to 3, and a route from 2 to 4 contain a subdivision of
`K₃,₃`.

This is the five-point orientation appearing when the extra tripod
attachment lies in the wrap sector before the first vertex of an
alternating four-point frame. -/
theorem hasTopologicalMinor_K33_of_five_point_tripod_023
    (f : Fin 5 ↪o Fin C.walk.length)
    (B : Fin 3 ↪ C.Bridge)
    (hT : ∀ j : Fin 3,
      C.vertexAt (f (![0, 2, 3] j)) ∈ (B 0).attachments)
    (h13 : C.vertexAt (f 1) ∈ (B 1).attachments ∧
      C.vertexAt (f 3) ∈ (B 1).attachments)
    (h24 : C.vertexAt (f 2) ∈ (B 2).attachments ∧
      C.vertexAt (f 4) ∈ (B 2).attachments) :
    HasTopologicalMinor G K33 := by
  classical

  let a : Fin 5 ↪ V := f.toEmbedding.trans C.vertexAt
  have ha (i : Fin 5) : a i ∈ C.vertices :=
    C.vertexAt_mem (f i)
  have hne (i j : Fin 5) (h : i ≠ j) :
      a i ≠ a j :=
    a.injective.ne h

  let L : Fin 2 ↪ Fin 5 := ⟨![1, 4], by decide⟩
  let R : Fin 3 ↪ Fin 5 := ⟨![0, 2, 3], by decide⟩

  obtain ⟨T⟩ :=
    (B 0).exists_tripod (R.trans a) hT

  let P :=
    (B 1).route h13.1 h13.2
      (hne 1 3 (by decide))

  let Q :=
    (B 2).route h24.1 h24.2
      (hne 2 4 (by decide))

  let A01 :=
    C.forwardArc (f 0) (f 1)
      (f.monotone (by decide))

  let A12 :=
    C.forwardArc (f 1) (f 2)
      (f.monotone (by decide))

  let A34 :=
    C.forwardArc (f 3) (f 4)
      (f.monotone (by decide))

  let A40 :=
    C.wrapArc (f 4) (f 0)

  /- The six non-tripod paths occupy four distinct cycle gaps and
  the interiors of the two route bridges. -/
  let g : Fin 4 ↪ Fin 5 :=
    ⟨![0, 1, 3, 4], by decide⟩

  let region (t : Fin 6) (x : V) : Prop :=
    if ht : t.val < 4 then
      ∃ k,
        C.Gap f (g ⟨t.val, ht⟩) k ∧
          C.vertexAt k = x
    else
      x ∈
        (B ⟨t.val - 4 + 1,
          by have := t.isLt; omega⟩).interior

  have hav (t : Fin 6) {x : V}
      (hx : region t x) :
      x ∉ Set.range a := by
    rintro ⟨j, he⟩
    dsimp only [region] at hx
    split_ifs at hx with ht
    · obtain ⟨k, hk, hke⟩ := hx
      exact
        C.gap_avoids_marked f _ j hk
          (C.vertexAt.injective
            (hke.trans he.symm))
    · exact
        (B _).interior_not_on_cycle hx
          (he ▸ C.vertexAt_mem (f j))

  have hdisj {t u : Fin 6}
      (htu : t ≠ u) {x : V}
      (htx : region t x)
      (hux : region u x) :
      False := by
    dsimp only [region] at htx hux
    by_cases ht : t.val < 4 <;>
      by_cases hu : u.val < 4

    · simp [ht] at htx
      simp [hu] at hux
      obtain ⟨k, hk, hke⟩ := htx
      obtain ⟨l, hl, hle⟩ := hux

      have he : k = l :=
        C.vertexAt.injective
          (hke.trans hle.symm)
      subst l

      have hgu :
          g ⟨t.val, ht⟩ ≠
            g ⟨u.val, hu⟩ := by
        intro h
        have hi :
            (⟨t.val, ht⟩ : Fin 4) =
              ⟨u.val, hu⟩ :=
          g.injective h
        have hv : t.val = u.val := by
          simpa using congrArg Fin.val hi
        exact htu (Fin.ext hv)

      exact C.gap_disjoint f hgu hk hl

    · simp [ht] at htx
      simp [hu] at hux
      obtain ⟨k, _, hk⟩ := htx
      exact
        (B _).interior_not_on_cycle hux
          (hk ▸ C.vertexAt_mem k)

    · simp [ht] at htx
      simp [hu] at hux
      obtain ⟨k, _, hk⟩ := hux
      exact
        (B _).interior_not_on_cycle htx
          (hk ▸ C.vertexAt_mem k)

    · simp [ht] at htx
      simp [hu] at hux
      have hB :=
        B.injective
          (Bridge.eq_of_common_interior
            htx hux)
      have hv := congrArg Fin.val hB
      apply htu
      apply Fin.ext
      change
        t.val - 4 + 1 =
          u.val - 4 + 1 at hv
      omega

  have hout (t : Fin 6) {x : V}
      (hx : region t x) :
      x ∉ (B 0).interior := by
    intro hx0
    dsimp only [region] at hx
    split_ifs at hx with ht
    · obtain ⟨k, _, hk⟩ := hx
      exact
        (B 0).interior_not_on_cycle hx0
          (hk ▸ C.vertexAt_mem k)
    · have he :=
        congrArg Fin.val
          (B.injective
            (Bridge.eq_of_common_interior
              hx hx0))
      change t.val - 4 + 1 = 0 at he
      omega

  /- The bipartition is
      {T.center, a₁, a₄} | {a₀, a₂, a₃}.

  The vertex a₁ reaches the three tripod leaves by
  A01⁻¹, A12, and P.
  The vertex a₄ reaches them by
  A40, Q⁻¹, and A34⁻¹. -/
  let q : ∀ i : Fin 2, ∀ j : Fin 3,
      G.Walk (a (L i)) (a (R j)) :=
    Fin.cases
      (Fin.cases
        A01.reverse
        (Fin.cases
          A12
          (Fin.cases
            P.walk
            (fun j => j.elim0))))
      (Fin.cases
        (Fin.cases
          A40
          (Fin.cases
            Q.walk.reverse
            (Fin.cases
              A34.reverse
              (fun j => j.elim0))))
        (fun i => i.elim0))

  let label : Fin 2 → Fin 3 → Fin 6 :=
    ![![0, 1, 4], ![3, 5, 2]]

  have hlabel :
      ∀ i j k l,
        (i, j) ≠ (k, l) →
          label i j ≠ label k l := by
    decide

  have hq (i : Fin 2) (j : Fin 3) :
      (q i j).IsPath := by
    fin_cases i <;> fin_cases j

    · exact
        (C.forwardArc_isPath
          (f 0) (f 1)
          (f.monotone (by decide))).reverse

    · exact
        C.forwardArc_isPath
          (f 1) (f 2)
          (f.monotone (by decide))

    · exact P.isPath

    · exact
        C.wrapArc_isPath
          (f.strictMono
            (show (0 : Fin 5) < 4 by decide))

    · exact Q.isPath.reverse

    · exact
        (C.forwardArc_isPath
          (f 3) (f 4)
          (f.monotone (by decide))).reverse

  have hloc (i : Fin 2) (j : Fin 3)
      {x : V}
      (hx : x ∈ internalVertexSet (q i j)) :
      region (label i j) x := by
    fin_cases i <;> fin_cases j

    · change x ∈
        internalVertexSet A01.reverse at hx
      rw [internalVertexSet_reverse] at hx
      obtain ⟨k, h0k, hk1, hk⟩ :=
        C.internal_forwardArc _ hx
      change
        ∃ k,
          C.Gap f (g (0 : Fin 4)) k ∧
            C.vertexAt k = x
      exact
        ⟨k,
          by
            simpa [Gap, g] using
              And.intro h0k hk1,
          hk⟩

    · change x ∈
        internalVertexSet A12 at hx
      obtain ⟨k, h1k, hk2, hk⟩ :=
        C.internal_forwardArc _ hx
      change
        ∃ k,
          C.Gap f (g (1 : Fin 4)) k ∧
            C.vertexAt k = x
      exact
        ⟨k,
          by
            simpa [Gap, g] using
              And.intro h1k hk2,
          hk⟩

    · exact
        P.internal_mem
          x hx.1 hx.2.1 hx.2.2

    · change x ∈
        internalVertexSet A40 at hx
      obtain ⟨k, hk, he⟩ :=
        C.internal_wrapArc hx
      change
        ∃ k,
          C.Gap f (g (3 : Fin 4)) k ∧
            C.vertexAt k = x
      exact
        ⟨k,
          by simpa [Gap, g] using hk,
          he⟩

    · change x ∈
        internalVertexSet Q.walk.reverse at hx
      rw [internalVertexSet_reverse] at hx
      exact
        Q.internal_mem
          x hx.1 hx.2.1 hx.2.2

    · change x ∈
        internalVertexSet A34.reverse at hx
      rw [internalVertexSet_reverse] at hx
      obtain ⟨k, h3k, hk4, hk⟩ :=
        C.internal_forwardArc _ hx
      change
        ∃ k,
          C.Gap f (g (2 : Fin 4)) k ∧
            C.vertexAt k = x
      exact
        ⟨k,
          by
            simpa [Gap, g] using
              And.intro h3k hk4,
          hk⟩

  have hcenter (i : Fin 5) :
      T.center ≠ a i :=
    fun h =>
      T.center_not_on_cycle
        (h.symm ▸ ha i)

  let b : Fin 3 ⊕ Fin 3 ↪ V :=
    {
      toFun :=
        Sum.elim
          (Fin.cases
            T.center
            (Fin.cases
              (a 1)
              (fun _ => a 4)))
          (fun j => a (R j))

      inj' := by
        rintro (i | i) (j | j) h <;>
          fin_cases i <;> fin_cases j <;>
          first
          | rfl
          | exact (hcenter _ h).elim
          | exact (hcenter _ h.symm).elim
          | exact
              (hne _ _ (by decide) h).elim
    }

  let p : ∀ i j : Fin 3,
      G.Walk
        (b (.inl i))
        (b (.inr j)) :=
    Fin.cases
      T.arm
      (Fin.cases
        (q 0)
        (Fin.cases
          (q 1)
          (fun i => i.elim0)))

  have hTa (j : Fin 3) {x : V}
      (hx : x ∈
        internalVertexSet (T.arm j)) :
      x ∉ Set.range b := by
    have hxI :=
      T.support_mem
        j x hx.1 hx.2.2

    rintro ⟨k | k, hk⟩

    · fin_cases k
      · exact hx.2.1 hk.symm
      · exact
          (B 0).interior_not_on_cycle
            hxI (hk ▸ ha 1)
      · exact
          (B 0).interior_not_on_cycle
            hxI (hk ▸ ha 4)

    · exact
        (B 0).interior_not_on_cycle
          hxI (hk ▸ ha (R k))

  have hqa (i : Fin 2) (j : Fin 3)
      {x : V}
      (hx : x ∈
        internalVertexSet (q i j)) :
      x ∉ Set.range b := by
    have hl := hloc i j hx
    rintro ⟨k | k, hk⟩

    · fin_cases k
      · exact
          hout _ hl
            (hk ▸ T.center_mem)
      · exact hav _ hl ⟨1, hk⟩
      · exact hav _ hl ⟨4, hk⟩

    · exact
        hav _ hl ⟨R k, hk⟩

  have hTq
      (j : Fin 3) (i : Fin 2) (l : Fin 3) :
      Disjoint
        (internalVertexSet (T.arm j))
        (internalVertexSet (q i l)) := by
    exact
      Set.disjoint_left.mpr
        (fun x hx hy =>
          hout _ (hloc i l hy)
            (T.support_mem
              j x hx.1 hx.2.2))

  have hqq
      (i k : Fin 2) (j l : Fin 3)
      (hne' : (i, j) ≠ (k, l)) :
      Disjoint
        (internalVertexSet (q i j))
        (internalVertexSet (q k l)) :=
    Set.disjoint_left.mpr
      (fun _ hx hy =>
        hdisj
          (hlabel i j k l hne')
          (hloc i j hx)
          (hloc k l hy))

  refine
    ⟨Model.ofBipartitePaths
      b p ?_ ?_ ?_⟩

  · intro i j
    fin_cases i
    · exact T.arm_isPath j
    · exact hq 0 j
    · exact hq 1 j

  · intro i j x hx
    fin_cases i
    · exact hTa j hx
    · exact hqa 0 j hx
    · exact hqa 1 j hx

  · intro i j k l hne'
    fin_cases i <;> fin_cases k

    · exact
        Set.disjoint_left.mpr
          (fun x hx hy =>
            hx.2.1
              (T.common_eq_center
                j l
                (fun h =>
                  hne' (by rw [h]))
                x hx.1 hy.1))

    · exact hTq j 0 l
    · exact hTq j 1 l
    · exact (hTq l 0 j).symm

    · exact
        hqq 0 0 j l
          (fun h =>
            hne'
              (congrArg
                (fun t : Fin 2 × Fin 3 =>
                  (t.1.succ, t.2))
                h))

    · exact
        hqq 0 1 j l
          (by
            intro h
            exact
              (show
                (0 : Fin 2) ≠ 1 by decide)
                (Prod.mk.inj h).1)

    · exact (hTq l 1 j).symm

    · exact
        hqq 1 0 j l
          (by
            intro h
            exact
              (show
                (1 : Fin 2) ≠ 0 by decide)
                (Prod.mk.inj h).1)

    · exact
        hqq 1 1 j l
          (fun h =>
            hne'
              (congrArg
                (fun t : Fin 2 × Fin 3 =>
                  (t.1.succ, t.2))
                h))

/-- The additional attachment lies before `i` or after `l` in the chosen linear
order. These cases give the five-point configurations `0,2,3` and `1,2,4`,
respectively. -/
theorem hasTopologicalMinor_K33_of_wrap_five_point_sector
    (B : Fin 3 ↪ C.Bridge)
    {i j k l r : Fin C.walk.length}
    (hij : i < j) (hjk : j < k) (hkl : k < l)
    (hi0 : C.vertexAt i ∈ (B 0).attachments)
    (hk0 : C.vertexAt k ∈ (B 0).attachments)
    (hj1 : C.vertexAt j ∈ (B 1).attachments)
    (hl1 : C.vertexAt l ∈ (B 1).attachments)
    (hr2 : C.vertexAt r ∈ (B 2).attachments)
    (hj2 : C.vertexAt j ∈ (B 2).attachments)
    (hk2 : C.vertexAt k ∈ (B 2).attachments)
    (hr : r < i ∨ l < r) :
    HasTopologicalMinor G K33 := by
  classical

  let e : Fin 3 ↪ Fin 3 :=
    ⟨![2, 0, 1], by decide⟩

  rcases hr with hri | hlr

  /- Linear order: r < i < j < k < l.
  The third bridge becomes the tripod bridge at positions 0,2,3. -/
  · let w : Fin 5 → Fin C.walk.length :=
      ![r, i, j, k, l]

    have hw : StrictMono w := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro t
      fin_cases t
      · exact hri
      · exact hij
      · exact hjk
      · exact hkl

    let f : Fin 5 ↪o Fin C.walk.length :=
      OrderEmbedding.ofStrictMono w hw

    apply
      C.hasTopologicalMinor_K33_of_five_point_tripod_023
        f (e.trans B)

    · intro t
      fin_cases t
      · simpa [f, w, e] using hr2
      · simpa [f, w, e] using hj2
      · simpa [f, w, e] using hk2

    · constructor
      · simpa [f, w, e] using hi0
      · simpa [f, w, e] using hk0

    · constructor
      · simpa [f, w, e] using hj1
      · simpa [f, w, e] using hl1

  /- In the order `i < j < k < l < r`, the tripod occupies positions `1,2,4`. -/
  · let w : Fin 5 → Fin C.walk.length :=
      ![i, j, k, l, r]

    have hw : StrictMono w := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro t
      fin_cases t
      · exact hij
      · exact hjk
      · exact hkl
      · exact hlr

    let f : Fin 5 ↪o Fin C.walk.length :=
      OrderEmbedding.ofStrictMono w hw

    apply
      C.hasTopologicalMinor_K33_of_rotated_five_point_tripod
        f (e.trans B)

    · intro t
      fin_cases t
      · simpa [f, w, e] using hj2
      · simpa [f, w, e] using hk2
      · simpa [f, w, e] using hr2

    · constructor
      · simpa [f, w, e] using hi0
      · simpa [f, w, e] using hk0

    · constructor
      · simpa [f, w, e] using hj1
      · simpa [f, w, e] using hl1

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- Five ordered vertices with a tripod at 0,1,3 and routes 0--2, 1--4
contain a subdivision of `K₃,₃`. -/
theorem hasTopologicalMinor_K33_of_five_point_tripod_013
    (f : Fin 5 ↪o Fin C.walk.length) (B : Fin 3 ↪ C.Bridge)
    (hT : ∀ j : Fin 3,
      C.vertexAt (f (![0, 1, 3] j)) ∈ (B 0).attachments)
    (h02 : C.vertexAt (f 0) ∈ (B 1).attachments ∧
      C.vertexAt (f 2) ∈ (B 1).attachments)
    (h14 : C.vertexAt (f 1) ∈ (B 2).attachments ∧
      C.vertexAt (f 4) ∈ (B 2).attachments) :
    HasTopologicalMinor G K33 := by
  classical
  let a : Fin 5 ↪ V := f.toEmbedding.trans C.vertexAt
  have ha (i : Fin 5) : a i ∈ C.vertices := C.vertexAt_mem (f i)
  have hne (i j : Fin 5) (h : i ≠ j) : a i ≠ a j := a.injective.ne h
  let L : Fin 2 ↪ Fin 5 := ⟨![2, 4], by decide⟩
  let R : Fin 3 ↪ Fin 5 := ⟨![0, 1, 3], by decide⟩
  obtain ⟨T⟩ := (B 0).exists_tripod (R.trans a) hT
  let P := (B 1).route h02.1 h02.2 (hne 0 2 (by decide))
  let Q := (B 2).route h14.1 h14.2 (hne 1 4 (by decide))
  let A12 := C.forwardArc (f 1) (f 2) (f.monotone (by decide))
  let A23 := C.forwardArc (f 2) (f 3) (f.monotone (by decide))
  let A34 := C.forwardArc (f 3) (f 4) (f.monotone (by decide))
  let A40 := C.wrapArc (f 4) (f 0)
  let g : Fin 4 ↪ Fin 5 := ⟨![1, 2, 3, 4], by decide⟩
  let region (t : Fin 6) (x : V) : Prop :=
    if ht : t.val < 4 then
      ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧ C.vertexAt k = x
    else x ∈ (B ⟨t.val - 4 + 1, by have := t.isLt; omega⟩).interior

  have hav (t : Fin 6) {x : V} (hx : region t x) : x ∉ Set.range a := by
    rintro ⟨j, he⟩
    dsimp only [region] at hx
    split_ifs at hx with ht
    · obtain ⟨k, hk, hke⟩ := hx
      exact C.gap_avoids_marked f _ j hk
        (C.vertexAt.injective (hke.trans he.symm))
    · exact (B _).interior_not_on_cycle hx (he ▸ C.vertexAt_mem (f j))

  have hdisj {t u : Fin 6} (htu : t ≠ u) {x : V}
      (htx : region t x) (hux : region u x) : False := by
    dsimp only [region] at htx hux
    by_cases ht : t.val < 4 <;> by_cases hu : u.val < 4
    · simp [ht] at htx
      simp [hu] at hux
      obtain ⟨k, hk, hke⟩ := htx
      obtain ⟨l, hl, hle⟩ := hux
      have he : k = l := C.vertexAt.injective (hke.trans hle.symm)
      subst l
      have hgu : g ⟨t.val, ht⟩ ≠ g ⟨u.val, hu⟩ := by
        intro h
        have hv : t.val = u.val := by
          simpa using congrArg Fin.val (g.injective h)
        exact htu (Fin.ext hv)
      exact C.gap_disjoint f hgu hk hl
    · simp [ht] at htx
      simp [hu] at hux
      obtain ⟨k, _, hk⟩ := htx
      exact (B _).interior_not_on_cycle hux (hk ▸ C.vertexAt_mem k)
    · simp [ht] at htx
      simp [hu] at hux
      obtain ⟨k, _, hk⟩ := hux
      exact (B _).interior_not_on_cycle htx (hk ▸ C.vertexAt_mem k)
    · simp [ht] at htx
      simp [hu] at hux
      have hB := B.injective (Bridge.eq_of_common_interior htx hux)
      have hv := congrArg Fin.val hB
      apply htu
      apply Fin.ext
      change t.val - 4 + 1 = u.val - 4 + 1 at hv
      omega

  have hout (t : Fin 6) {x : V} (hx : region t x) :
      x ∉ (B 0).interior := by
    intro h0
    dsimp only [region] at hx
    split_ifs at hx with ht
    · obtain ⟨k, _, hk⟩ := hx
      exact (B 0).interior_not_on_cycle h0 (hk ▸ C.vertexAt_mem k)
    · have he := congrArg Fin.val
        (B.injective (Bridge.eq_of_common_interior hx h0))
      change t.val - 4 + 1 = 0 at he
      omega

  /- Bipartition:
       {T.center, a₂, a₄} | {a₀, a₁, a₃}. -/
  let q : ∀ i : Fin 2, ∀ j : Fin 3, G.Walk (a (L i)) (a (R j)) :=
    Fin.cases
      (Fin.cases P.walk.reverse
        (Fin.cases A12.reverse (Fin.cases A23 (fun j => j.elim0))))
      (Fin.cases
        (Fin.cases A40
          (Fin.cases Q.walk.reverse
            (Fin.cases A34.reverse (fun j => j.elim0))))
        (fun i => i.elim0))
  let label : Fin 2 → Fin 3 → Fin 6 := ![![4, 0, 1], ![3, 5, 2]]
  have hlabel : ∀ i j k l, (i, j) ≠ (k, l) →
      label i j ≠ label k l := by decide

  have hq (i : Fin 2) (j : Fin 3) : (q i j).IsPath := by
    fin_cases i <;> fin_cases j
    · exact P.isPath.reverse
    · exact (C.forwardArc_isPath (f 1) (f 2)
        (f.monotone (by decide))).reverse
    · exact C.forwardArc_isPath (f 2) (f 3) (f.monotone (by decide))
    · exact C.wrapArc_isPath
        (f.strictMono (show (0 : Fin 5) < 4 by decide))
    · exact Q.isPath.reverse
    · exact (C.forwardArc_isPath (f 3) (f 4)
        (f.monotone (by decide))).reverse

  have hloc (i : Fin 2) (j : Fin 3) {x : V}
      (hx : x ∈ internalVertexSet (q i j)) : region (label i j) x := by
    fin_cases i <;> fin_cases j
    · change x ∈ internalVertexSet P.walk.reverse at hx
      rw [internalVertexSet_reverse] at hx
      exact P.internal_mem x hx.1 hx.2.1 hx.2.2
    · change x ∈ internalVertexSet A12.reverse at hx
      rw [internalVertexSet_reverse] at hx
      obtain ⟨k, h1k, hk2, hk⟩ := C.internal_forwardArc _ hx
      exact ⟨k, by simpa [Gap, g] using And.intro h1k hk2, hk⟩
    · change x ∈ internalVertexSet A23 at hx
      obtain ⟨k, h2k, hk3, hk⟩ := C.internal_forwardArc _ hx
      exact ⟨k, by simpa [Gap, g] using And.intro h2k hk3, hk⟩
    · change x ∈ internalVertexSet A40 at hx
      obtain ⟨k, hk, he⟩ := C.internal_wrapArc hx
      exact ⟨k, by simpa [Gap, g] using hk, he⟩
    · change x ∈ internalVertexSet Q.walk.reverse at hx
      rw [internalVertexSet_reverse] at hx
      exact Q.internal_mem x hx.1 hx.2.1 hx.2.2
    · change x ∈ internalVertexSet A34.reverse at hx
      rw [internalVertexSet_reverse] at hx
      obtain ⟨k, h3k, hk4, hk⟩ := C.internal_forwardArc _ hx
      exact ⟨k, by simpa [Gap, g] using And.intro h3k hk4, hk⟩

  have hc (i : Fin 5) : T.center ≠ a i :=
    fun h => T.center_not_on_cycle (h.symm ▸ ha i)
  let b : Fin 3 ⊕ Fin 3 ↪ V :=
    { toFun := Sum.elim
        (Fin.cases T.center (Fin.cases (a 2) (fun _ => a 4)))
        (fun j => a (R j))
      inj' := by
        rintro (i | i) (j | j) h <;> fin_cases i <;> fin_cases j <;>
          first | rfl | exact (hc _ h).elim | exact (hc _ h.symm).elim |
            exact (hne _ _ (by decide) h).elim }
  let p : ∀ i j : Fin 3, G.Walk (b (.inl i)) (b (.inr j)) :=
    Fin.cases T.arm (Fin.cases (q 0) (Fin.cases (q 1) (fun i => i.elim0)))

  have hTa (j : Fin 3) {x : V} (hx : x ∈ internalVertexSet (T.arm j)) :
      x ∉ Set.range b := by
    have hxI := T.mem_interior_of_mem_internalVertexSet_arm j hx
    rintro ⟨k | k, hk⟩
    · fin_cases k
      · exact hx.2.1 hk.symm
      · exact (B 0).interior_not_on_cycle hxI (hk ▸ ha 2)
      · exact (B 0).interior_not_on_cycle hxI (hk ▸ ha 4)
    · exact (B 0).interior_not_on_cycle hxI (hk ▸ ha (R k))

  have hqa (i : Fin 2) (j : Fin 3) {x : V}
      (hx : x ∈ internalVertexSet (q i j)) : x ∉ Set.range b := by
    have hl := hloc i j hx
    rintro ⟨k | k, hk⟩
    · fin_cases k
      · exact hout _ hl (hk ▸ T.center_mem)
      · exact hav _ hl ⟨2, hk⟩
      · exact hav _ hl ⟨4, hk⟩
    · exact hav _ hl ⟨R k, hk⟩

  have hTq (j : Fin 3) (i : Fin 2) (l : Fin 3) :
      Disjoint (internalVertexSet (T.arm j))
        (internalVertexSet (q i l)) :=
    Set.disjoint_left.mpr (fun x hx hy =>
      hout _ (hloc i l hy) (T.mem_interior_of_mem_internalVertexSet_arm j hx))
  have hqq (i k : Fin 2) (j l : Fin 3) (h : (i, j) ≠ (k, l)) :
      Disjoint (internalVertexSet (q i j)) (internalVertexSet (q k l)) :=
    Set.disjoint_left.mpr (fun _ hx hy =>
      hdisj (hlabel i j k l h) (hloc i j hx) (hloc k l hy))

  refine ⟨Model.ofBipartitePaths b p ?_ ?_ ?_⟩
  · intro i j
    fin_cases i
    · exact T.arm_isPath j
    · exact hq 0 j
    · exact hq 1 j
  · intro i j x hx
    fin_cases i
    · exact hTa j hx
    · exact hqa 0 j hx
    · exact hqa 1 j hx
  · intro i j k l h
    fin_cases i <;> fin_cases k
    · exact Set.disjoint_left.mpr (fun x hx hy => hx.2.1
        (T.common_eq_center j l (fun e => h (by rw [e])) x hx.1 hy.1))
    · exact hTq j 0 l
    · exact hTq j 1 l
    · exact (hTq l 0 j).symm
    · exact hqq 0 0 j l (fun e => h (congrArg
        (fun t : Fin 2 × Fin 3 => (t.1.succ, t.2)) e))
    · exact hqq 0 1 j l (by
        intro e; exact (show (0 : Fin 2) ≠ 1 by decide) (Prod.mk.inj e).1)
    · exact (hTq l 1 j).symm
    · exact hqq 1 0 j l (by
        intro e; exact (show (1 : Fin 2) ≠ 0 by decide) (Prod.mk.inj e).1)
    · exact hqq 1 1 j l (fun e => h (congrArg
        (fun t : Fin 2 × Fin 3 => (t.1.succ, t.2)) e))

/-- Five ordered vertices with a tripod at 1,3,4 and routes 0--3, 2--4
contain a subdivision of `K₃,₃`. -/
theorem hasTopologicalMinor_K33_of_five_point_tripod_134
    (f : Fin 5 ↪o Fin C.walk.length) (B : Fin 3 ↪ C.Bridge)
    (hT : ∀ j : Fin 3,
      C.vertexAt (f (![1, 3, 4] j)) ∈ (B 0).attachments)
    (h03 : C.vertexAt (f 0) ∈ (B 1).attachments ∧
      C.vertexAt (f 3) ∈ (B 1).attachments)
    (h24 : C.vertexAt (f 2) ∈ (B 2).attachments ∧
      C.vertexAt (f 4) ∈ (B 2).attachments) :
    HasTopologicalMinor G K33 := by
  classical
  let a : Fin 5 ↪ V := f.toEmbedding.trans C.vertexAt
  have ha (i : Fin 5) : a i ∈ C.vertices := C.vertexAt_mem (f i)
  have hne (i j : Fin 5) (h : i ≠ j) : a i ≠ a j := a.injective.ne h
  let L : Fin 2 ↪ Fin 5 := ⟨![0, 2], by decide⟩
  let R : Fin 3 ↪ Fin 5 := ⟨![1, 3, 4], by decide⟩
  obtain ⟨T⟩ := (B 0).exists_tripod (R.trans a) hT
  let P := (B 1).route h03.1 h03.2 (hne 0 3 (by decide))
  let Q := (B 2).route h24.1 h24.2 (hne 2 4 (by decide))
  let A01 := C.forwardArc (f 0) (f 1) (f.monotone (by decide))
  let A12 := C.forwardArc (f 1) (f 2) (f.monotone (by decide))
  let A23 := C.forwardArc (f 2) (f 3) (f.monotone (by decide))
  let A40 := C.wrapArc (f 4) (f 0)
  let g : Fin 4 ↪ Fin 5 := ⟨![0, 1, 2, 4], by decide⟩
  let region (t : Fin 6) (x : V) : Prop :=
    if ht : t.val < 4 then
      ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧ C.vertexAt k = x
    else x ∈ (B ⟨t.val - 4 + 1, by have := t.isLt; omega⟩).interior

  have hav (t : Fin 6) {x : V} (hx : region t x) : x ∉ Set.range a := by
    rintro ⟨j, he⟩
    dsimp only [region] at hx
    split_ifs at hx with ht
    · obtain ⟨k, hk, hke⟩ := hx
      exact C.gap_avoids_marked f _ j hk
        (C.vertexAt.injective (hke.trans he.symm))
    · exact (B _).interior_not_on_cycle hx (he ▸ C.vertexAt_mem (f j))

  have hdisj {t u : Fin 6} (htu : t ≠ u) {x : V}
      (htx : region t x) (hux : region u x) : False := by
    dsimp only [region] at htx hux
    by_cases ht : t.val < 4 <;> by_cases hu : u.val < 4
    · simp [ht] at htx
      simp [hu] at hux
      obtain ⟨k, hk, hke⟩ := htx
      obtain ⟨l, hl, hle⟩ := hux
      have he : k = l := C.vertexAt.injective (hke.trans hle.symm)
      subst l
      have hgu : g ⟨t.val, ht⟩ ≠ g ⟨u.val, hu⟩ := by
        intro e
        have hv : t.val = u.val := by
          simpa using congrArg Fin.val (g.injective e)
        exact htu (Fin.ext hv)
      exact C.gap_disjoint f hgu hk hl
    · simp [ht] at htx
      simp [hu] at hux
      obtain ⟨k, _, hk⟩ := htx
      exact (B _).interior_not_on_cycle hux (hk ▸ C.vertexAt_mem k)
    · simp [ht] at htx
      simp [hu] at hux
      obtain ⟨k, _, hk⟩ := hux
      exact (B _).interior_not_on_cycle htx (hk ▸ C.vertexAt_mem k)
    · simp [ht] at htx
      simp [hu] at hux
      have hB := B.injective (Bridge.eq_of_common_interior htx hux)
      have hv := congrArg Fin.val hB
      apply htu
      apply Fin.ext
      change t.val - 4 + 1 = u.val - 4 + 1 at hv
      omega

  have hout (t : Fin 6) {x : V} (hx : region t x) :
      x ∉ (B 0).interior := by
    intro h0
    dsimp only [region] at hx
    split_ifs at hx with ht
    · obtain ⟨k, _, hk⟩ := hx
      exact (B 0).interior_not_on_cycle h0 (hk ▸ C.vertexAt_mem k)
    · have he := congrArg Fin.val
        (B.injective (Bridge.eq_of_common_interior hx h0))
      change t.val - 4 + 1 = 0 at he
      omega

  /- Bipartition:
       {T.center, a₀, a₂} | {a₁, a₃, a₄}. -/
  let q : ∀ i : Fin 2, ∀ j : Fin 3, G.Walk (a (L i)) (a (R j)) :=
    Fin.cases
      (Fin.cases A01
        (Fin.cases P.walk (Fin.cases A40.reverse (fun j => j.elim0))))
      (Fin.cases
        (Fin.cases A12.reverse
          (Fin.cases A23 (Fin.cases Q.walk (fun j => j.elim0))))
        (fun i => i.elim0))
  let label : Fin 2 → Fin 3 → Fin 6 := ![![0, 4, 3], ![1, 2, 5]]
  have hlabel : ∀ i j k l, (i, j) ≠ (k, l) →
      label i j ≠ label k l := by decide

  have hq (i : Fin 2) (j : Fin 3) : (q i j).IsPath := by
    fin_cases i <;> fin_cases j
    · exact C.forwardArc_isPath (f 0) (f 1) (f.monotone (by decide))
    · exact P.isPath
    · exact (C.wrapArc_isPath
        (f.strictMono (show (0 : Fin 5) < 4 by decide))).reverse
    · exact (C.forwardArc_isPath (f 1) (f 2)
        (f.monotone (by decide))).reverse
    · exact C.forwardArc_isPath (f 2) (f 3) (f.monotone (by decide))
    · exact Q.isPath

  have hloc (i : Fin 2) (j : Fin 3) {x : V}
      (hx : x ∈ internalVertexSet (q i j)) : region (label i j) x := by
    fin_cases i <;> fin_cases j
    · change x ∈ internalVertexSet A01 at hx
      obtain ⟨k, h0k, hk1, hk⟩ := C.internal_forwardArc _ hx
      exact ⟨k, by simpa [Gap, g] using And.intro h0k hk1, hk⟩
    · exact P.internal_mem x hx.1 hx.2.1 hx.2.2
    · change x ∈ internalVertexSet A40.reverse at hx
      rw [internalVertexSet_reverse] at hx
      obtain ⟨k, hk, he⟩ := C.internal_wrapArc hx
      exact ⟨k, by simpa [Gap, g] using hk, he⟩
    · change x ∈ internalVertexSet A12.reverse at hx
      rw [internalVertexSet_reverse] at hx
      obtain ⟨k, h1k, hk2, hk⟩ := C.internal_forwardArc _ hx
      exact ⟨k, by simpa [Gap, g] using And.intro h1k hk2, hk⟩
    · change x ∈ internalVertexSet A23 at hx
      obtain ⟨k, h2k, hk3, hk⟩ := C.internal_forwardArc _ hx
      exact ⟨k, by simpa [Gap, g] using And.intro h2k hk3, hk⟩
    · exact Q.internal_mem x hx.1 hx.2.1 hx.2.2

  have hc (i : Fin 5) : T.center ≠ a i :=
    fun h => T.center_not_on_cycle (h.symm ▸ ha i)
  let b : Fin 3 ⊕ Fin 3 ↪ V :=
    { toFun := Sum.elim
        (Fin.cases T.center (Fin.cases (a 0) (fun _ => a 2)))
        (fun j => a (R j))
      inj' := by
        rintro (i | i) (j | j) h <;> fin_cases i <;> fin_cases j <;>
          first | rfl | exact (hc _ h).elim | exact (hc _ h.symm).elim |
            exact (hne _ _ (by decide) h).elim }
  let p : ∀ i j : Fin 3, G.Walk (b (.inl i)) (b (.inr j)) :=
    Fin.cases T.arm (Fin.cases (q 0) (Fin.cases (q 1) (fun i => i.elim0)))

  have hTa (j : Fin 3) {x : V} (hx : x ∈ internalVertexSet (T.arm j)) :
      x ∉ Set.range b := by
    have hxI := T.mem_interior_of_mem_internalVertexSet_arm j hx
    rintro ⟨k | k, hk⟩
    · fin_cases k
      · exact hx.2.1 hk.symm
      · exact (B 0).interior_not_on_cycle hxI (hk ▸ ha 0)
      · exact (B 0).interior_not_on_cycle hxI (hk ▸ ha 2)
    · exact (B 0).interior_not_on_cycle hxI (hk ▸ ha (R k))

  have hqa (i : Fin 2) (j : Fin 3) {x : V}
      (hx : x ∈ internalVertexSet (q i j)) : x ∉ Set.range b := by
    have hl := hloc i j hx
    rintro ⟨k | k, hk⟩
    · fin_cases k
      · exact hout _ hl (hk ▸ T.center_mem)
      · exact hav _ hl ⟨0, hk⟩
      · exact hav _ hl ⟨2, hk⟩
    · exact hav _ hl ⟨R k, hk⟩

  have hTq (j : Fin 3) (i : Fin 2) (l : Fin 3) :
      Disjoint (internalVertexSet (T.arm j))
        (internalVertexSet (q i l)) :=
    Set.disjoint_left.mpr (fun x hx hy =>
      hout _ (hloc i l hy) (T.mem_interior_of_mem_internalVertexSet_arm j hx))
  have hqq (i k : Fin 2) (j l : Fin 3) (h : (i, j) ≠ (k, l)) :
      Disjoint (internalVertexSet (q i j)) (internalVertexSet (q k l)) :=
    Set.disjoint_left.mpr (fun _ hx hy =>
      hdisj (hlabel i j k l h) (hloc i j hx) (hloc k l hy))

  refine ⟨Model.ofBipartitePaths b p ?_ ?_ ?_⟩
  · intro i j
    fin_cases i
    · exact T.arm_isPath j
    · exact hq 0 j
    · exact hq 1 j
  · intro i j x hx
    fin_cases i
    · exact hTa j hx
    · exact hqa 0 j hx
    · exact hqa 1 j hx
  · intro i j k l h
    fin_cases i <;> fin_cases k
    · exact Set.disjoint_left.mpr (fun x hx hy => hx.2.1
        (T.common_eq_center j l (fun e => h (by rw [e])) x hx.1 hy.1))
    · exact hTq j 0 l
    · exact hTq j 1 l
    · exact (hTq l 0 j).symm
    · exact hqq 0 0 j l (fun e => h (congrArg
        (fun t : Fin 2 × Fin 3 => (t.1.succ, t.2)) e))
    · exact hqq 0 1 j l (by
        intro e; exact (show (0 : Fin 2) ≠ 1 by decide) (Prod.mk.inj e).1)
    · exact (hTq l 1 j).symm
    · exact hqq 1 0 j l (by
        intro e; exact (show (1 : Fin 2) ≠ 0 by decide) (Prod.mk.inj e).1)
    · exact hqq 1 1 j l (fun e => h (congrArg
        (fun t : Fin 2 × Fin 3 => (t.1.succ, t.2)) e))

/-- The three non-wrap five-point sectors of an alternating frame all give
`K₃,₃`. Together with the wrap-sector theorem, this closes every five-point
outcome of `alternating_frame_sector_classification`. -/
theorem hasTopologicalMinor_K33_of_remaining_five_point_sectors
    (B : Fin 3 ↪ C.Bridge)
    {i j k l : Fin C.walk.length}
    (hij : i < j) (hjk : j < k) (hkl : k < l)
    (hi0 : C.vertexAt i ∈ (B 0).attachments)
    (hk0 : C.vertexAt k ∈ (B 0).attachments)
    (hj1 : C.vertexAt j ∈ (B 1).attachments)
    (hl1 : C.vertexAt l ∈ (B 1).attachments)
    (h :
      (∃ r, C.vertexAt r ∈ (B 2).attachments ∧
        i < r ∧ r < j ∧
        C.vertexAt k ∈ (B 2).attachments ∧
        C.vertexAt l ∈ (B 2).attachments) ∨
      (∃ r, C.vertexAt r ∈ (B 2).attachments ∧
        j < r ∧ r < k ∧
        C.vertexAt l ∈ (B 2).attachments ∧
        C.vertexAt i ∈ (B 2).attachments) ∨
      ∃ r, C.vertexAt r ∈ (B 2).attachments ∧
        k < r ∧ r < l ∧
        C.vertexAt i ∈ (B 2).attachments ∧
        C.vertexAt j ∈ (B 2).attachments) :
    HasTopologicalMinor G K33 := by
  classical
  let e : Fin 3 ↪ Fin 3 := ⟨![2, 0, 1], by decide⟩
  rcases h with h | h | h

  /- i < r < j < k < l:
     tripod 1,3,4; routes 0--3 and 2--4. -/
  · obtain ⟨r, hr2, hir, hrj, hk2, hl2⟩ := h
    let w : Fin 5 → Fin C.walk.length := ![i, r, j, k, l]
    have hw : StrictMono w := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro t
      fin_cases t
      · exact hir
      · exact hrj
      · exact hjk
      · exact hkl
    let f : Fin 5 ↪o Fin C.walk.length := OrderEmbedding.ofStrictMono w hw
    apply C.hasTopologicalMinor_K33_of_five_point_tripod_134 f (e.trans B)
    · intro t
      fin_cases t
      · simpa [f, w, e] using hr2
      · simpa [f, w, e] using hk2
      · simpa [f, w, e] using hl2
    · exact ⟨by simpa [f, w, e] using hi0,
        by simpa [f, w, e] using hk0⟩
    · exact ⟨by simpa [f, w, e] using hj1,
        by simpa [f, w, e] using hl1⟩

  /- i < j < r < k < l:
     tripod 0,2,4; this is the original five-point obstruction. -/
  · obtain ⟨r, hr2, hjr, hrk, hl2, hi2⟩ := h
    let w : Fin 5 → Fin C.walk.length := ![i, j, r, k, l]
    have hw : StrictMono w := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro t
      fin_cases t
      · exact hij
      · exact hjr
      · exact hrk
      · exact hkl
    let f : Fin 5 ↪o Fin C.walk.length := OrderEmbedding.ofStrictMono w hw
    apply C.hasTopologicalMinor_K33_of_tripod_and_two_crossing_routes f (e.trans B)
    · intro t
      fin_cases t
      · simpa [f, w, e] using hi2
      · simpa [f, w, e] using hr2
      · simpa [f, w, e] using hl2
    · exact ⟨by simpa [f, w, e] using hi0,
        by simpa [f, w, e] using hk0⟩
    · exact ⟨by simpa [f, w, e] using hj1,
        by simpa [f, w, e] using hl1⟩

  /- i < j < k < r < l:
     tripod 0,1,3; routes 0--2 and 1--4. -/
  · obtain ⟨r, hr2, hkr, hrl, hi2, hj2⟩ := h
    let w : Fin 5 → Fin C.walk.length := ![i, j, k, r, l]
    have hw : StrictMono w := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro t
      fin_cases t
      · exact hij
      · exact hjk
      · exact hkr
      · exact hrl
    let f : Fin 5 ↪o Fin C.walk.length := OrderEmbedding.ofStrictMono w hw
    apply C.hasTopologicalMinor_K33_of_five_point_tripod_013 f (e.trans B)
    · intro t
      fin_cases t
      · simpa [f, w, e] using hi2
      · simpa [f, w, e] using hj2
      · simpa [f, w, e] using hr2
    · exact ⟨by simpa [f, w, e] using hi0,
        by simpa [f, w, e] using hk0⟩
    · exact ⟨by simpa [f, w, e] using hj1,
        by simpa [f, w, e] using hl1⟩

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor

variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- The three residual noninterleaving hypotheses are invariant under any
relabeling of three distinct bridges. -/
lemma nonalternating_intersections_of_distinct
    (B : Fin 3 ↪ C.Bridge)
    (h0 : ¬ C.Alternates
      ((B 0).attachments ∩ (B 1).attachments)
      ((B 0).attachments ∩ (B 2).attachments))
    (h1 : ¬ C.Alternates
      ((B 1).attachments ∩ (B 0).attachments)
      ((B 1).attachments ∩ (B 2).attachments))
    (h2 : ¬ C.Alternates
      ((B 2).attachments ∩ (B 0).attachments)
      ((B 2).attachments ∩ (B 1).attachments))
    (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ¬ C.Alternates
      ((B i).attachments ∩ (B j).attachments)
      ((B i).attachments ∩ (B k).attachments) := by
  fin_cases i
  · have h :
        (j = 1 ∧ k = 2) ∨ (j = 2 ∧ k = 1) := by
      fin_cases j <;> fin_cases k <;> simp_all
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h0
    · exact fun h => h0 (C.alternates_symm h)
  · have h :
        (j = 0 ∧ k = 2) ∨ (j = 2 ∧ k = 0) := by
      fin_cases j <;> fin_cases k <;> simp_all
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h1
    · exact fun h => h1 (C.alternates_symm h)
  · have h :
        (j = 0 ∧ k = 1) ∨ (j = 1 ∧ k = 0) := by
      fin_cases j <;> fin_cases k <;> simp_all
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h2
    · exact fun h => h2 (C.alternates_symm h)

/-- The normalized overlap kernel can be chosen without losing any of the
residual noninterleaving information. In particular, after the arbitrary
bridge permutation used to expose an overlapping pair, every centered
intersection of the three finite kernels remains nonalternating. -/
theorem exists_small_noninterleaving_overlap_kernel
    (B : Fin 3 ↪ C.Bridge)
    (hAlt : ∀ i j, i ≠ j →
      C.Alternates (B i).attachments (B j).attachments)
    (hOverlap : ¬ ∀ i j, i ≠ j →
      Disjoint (B i).attachments (B j).attachments)
    (h0 : ¬ C.Alternates
      ((B 0).attachments ∩ (B 1).attachments)
      ((B 0).attachments ∩ (B 2).attachments))
    (h1 : ¬ C.Alternates
      ((B 1).attachments ∩ (B 0).attachments)
      ((B 1).attachments ∩ (B 2).attachments))
    (h2 : ¬ C.Alternates
      ((B 2).attachments ∩ (B 0).attachments)
      ((B 2).attachments ∩ (B 1).attachments)) :
    ∃ e : Equiv.Perm (Fin 3),
      ∃ z : Fin C.walk.length,
        ∃ s : Fin 3 → Finset V,
          C.vertexAt z ∈ s 0 ∧
          C.vertexAt z ∈ s 1 ∧
          (∀ i, (s i : Set V) ⊆ (B (e i)).attachments) ∧
          (∀ i, 2 ≤ (s i).card ∧ (s i).card ≤ 5) ∧
          (∀ i j, i ≠ j → C.Alternates (s i) (s j)) ∧
          ((s 0 : Set V) ∪ (s 1 : Set V) ∪
            (s 2 : Set V)).ncard ≤ 14 ∧
          ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
            ¬ C.Alternates
              ((s i : Set V) ∩ (s j : Set V))
              ((s i : Set V) ∩ (s k : Set V)) := by
  classical
  obtain ⟨e, z, s, hz0, hz1, hsub, hsize, hsAlt, hcard⟩ :=
    C.exists_small_normalized_overlap_kernel B hAlt hOverlap

  have hN :
      ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
        ¬ C.Alternates
          ((B i).attachments ∩ (B j).attachments)
          ((B i).attachments ∩ (B k).attachments) :=
    fun i j k hij hik hjk =>
      C.nonalternating_intersections_of_distinct
        B h0 h1 h2 i j k hij hik hjk

  refine ⟨e, z, s, hz0, hz1, hsub, hsize, hsAlt, hcard, ?_⟩
  intro i j k hij hik hjk

  have hN' :=
    hN (e i) (e j) (e k)
      (e.injective.ne hij)
      (e.injective.ne hik)
      (e.injective.ne hjk)

  exact C.nonalternates_intersections_mono
    (A := (B (e i)).attachments)
    (L := (B (e j)).attachments)
    (R := (B (e k)).attachments)
    (A' := (s i : Set V))
    (L' := (s j : Set V))
    (R' := (s k : Set V))
    (hsub i) (hsub j) (hsub k) hN'

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor

variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- Among three pairwise alternating sets, after relabeling the sets one can
choose an alternating endpoint pair from each of the first two sets such that
the third set alternates with both pairs. -/
theorem exists_permuted_sector_frame_of_pairwise_alternates
    (A : Fin 3 → Set V)
    (hAlt : ∀ i j, i ≠ j → C.Alternates (A i) (A j)) :
    ∃ e : Fin 3 ↪ Fin 3, ∃ x₀ y₀ x₁ y₁ : V,
      x₀ ∈ A (e 0) ∧ y₀ ∈ A (e 0) ∧ x₀ ≠ y₀ ∧
      x₁ ∈ A (e 1) ∧ y₁ ∈ A (e 1) ∧ x₁ ≠ y₁ ∧
      C.Alternates {x₀, y₀} {x₁, y₁} ∧
      C.Alternates (A (e 2)) {x₀, y₀} ∧
      C.Alternates (A (e 2)) {x₁, y₁} := by
  classical

  obtain ⟨i, j, hij, hi₁, hj₁, hL⟩ :=
    C.exists_pair_subset_alternates (hAlt 0 1 (by decide))
  obtain ⟨k, l, hkl, hk₂, hl₂, hR⟩ :=
    C.exists_pair_subset_alternates (hAlt 0 2 (by decide))

  let L : Set V := {C.vertexAt i, C.vertexAt j}
  let R : Set V := {C.vertexAt k, C.vertexAt l}

  have hL' : C.Alternates (A 0) L := by simpa [L] using hL
  have hR' : C.Alternates (A 0) R := by simpa [R] using hR
  have hLsub : L ⊆ A 1 := by
    simpa [L] using
      (Set.pair_subset hi₁ hj₁ :
        ({C.vertexAt i, C.vertexAt j} : Set V) ⊆ A 1)
  have hRsub : R ⊆ A 2 := by
    simpa [R] using
      (Set.pair_subset hk₂ hl₂ :
        ({C.vertexAt k, C.vertexAt l} : Set V) ⊆ A 2)

  /- If the two first witness pairs already cross, they form the frame and
  `A 0` is the third set. -/
  by_cases hLR : C.Alternates L R
  · let e : Fin 3 ↪ Fin 3 := ⟨![1, 2, 0], by decide⟩
    refine ⟨e, C.vertexAt i, C.vertexAt j,
      C.vertexAt k, C.vertexAt l, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [e] using hi₁
    · simpa [e] using hj₁
    · exact C.vertexAt.injective.ne hij.ne
    · simpa [e] using hk₂
    · simpa [e] using hl₂
    · exact C.vertexAt.injective.ne hkl.ne
    · simpa [L, R] using hLR
    · simpa [e, L] using hL'
    · simpa [e, R] using hR'

  /- Otherwise choose a pair in `A 0` crossing both witness pairs. -/
  obtain ⟨x₀, y₀, hx₀, hy₀, hxy₀, hPL, hPR⟩ :=
    C.exists_pair_alternating_both
      (A := A 0) (L := L) (R := R) hL' hR' hLR

  have hA₁P : C.Alternates (A 1) {x₀, y₀} := by
    apply C.alternates_symm
    exact C.alternates_mono Set.Subset.rfl hLsub hPL

  have hA₂P : C.Alternates (A 2) {x₀, y₀} := by
    apply C.alternates_symm
    exact C.alternates_mono Set.Subset.rfl hRsub hPR

  /- Choose a witness pair in `A 2` for the remaining relation `A 1 -- A 2`. -/
  obtain ⟨m, n, hmn, hm₂, hn₂, hQ⟩ :=
    C.exists_pair_subset_alternates (hAlt 1 2 (by decide))

  let Q : Set V := {C.vertexAt m, C.vertexAt n}
  have hQ' : C.Alternates (A 1) Q := by simpa [Q] using hQ
  have hQsub : Q ⊆ A 2 := by
    simpa [Q] using
      (Set.pair_subset hm₂ hn₂ :
        ({C.vertexAt m, C.vertexAt n} : Set V) ⊆ A 2)

  /- If `P` and `Q` cross, use them as the frame and `A 1` as the third set. -/
  by_cases hPQ : C.Alternates {x₀, y₀} Q
  · let e : Fin 3 ↪ Fin 3 := ⟨![0, 2, 1], by decide⟩
    refine ⟨e, x₀, y₀, C.vertexAt m, C.vertexAt n,
      ?_, ?_, hxy₀, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [e] using hx₀
    · simpa [e] using hy₀
    · simpa [e] using hm₂
    · simpa [e] using hn₂
    · exact C.vertexAt.injective.ne hmn.ne
    · simpa [Q] using hPQ
    · simpa [e] using hA₁P
    · simpa [e, Q] using hQ'

  /- In the final case `A 1` contains a pair crossing both `P` and `Q`.
  Then `A 2` alternates with that new pair because it contains `Q`. -/
  obtain ⟨x₁, y₁, hx₁, hy₁, hxy₁, h1P, h1Q⟩ :=
    C.exists_pair_alternating_both
      (A := A 1) (L := {x₀, y₀}) (R := Q)
      hA₁P hQ' hPQ

  have hA₂P₁ : C.Alternates (A 2) {x₁, y₁} := by
    apply C.alternates_symm
    exact C.alternates_mono Set.Subset.rfl hQsub h1Q

  let e : Fin 3 ↪ Fin 3 := ⟨![0, 1, 2], by decide⟩
  refine ⟨e, x₀, y₀, x₁, y₁,
    ?_, ?_, hxy₀, ?_, ?_, hxy₁, ?_, ?_, ?_⟩
  · simpa [e] using hx₀
  · simpa [e] using hy₀
  · simpa [e] using hx₁
  · simpa [e] using hy₁
  · exact C.alternates_symm h1P
  · simpa [e] using hA₂P
  · simpa [e] using hA₂P₁

/-- The preceding frame can be oriented by four increasing cycle positions.
Thus, after relabeling the three sets, the first two sets occupy opposite
vertices of an ordered alternating frame and the third set alternates with
both opposite pairs. -/
theorem exists_ordered_sector_frame_of_pairwise_alternates
    (A : Fin 3 → Set V)
    (hAlt : ∀ i j, i ≠ j → C.Alternates (A i) (A j)) :
    ∃ e : Fin 3 ↪ Fin 3,
      ∃ i j k l : Fin C.walk.length,
        i < j ∧ j < k ∧ k < l ∧
        C.vertexAt i ∈ A (e 0) ∧
        C.vertexAt k ∈ A (e 0) ∧
        C.vertexAt j ∈ A (e 1) ∧
        C.vertexAt l ∈ A (e 1) ∧
        C.Alternates (A (e 2))
          {C.vertexAt i, C.vertexAt k} ∧
        C.Alternates (A (e 2))
          {C.vertexAt j, C.vertexAt l} := by
  classical

  obtain ⟨e, x₀, y₀, x₁, y₁,
    hx₀, hy₀, hxy₀, hx₁, hy₁, hxy₁,
    h01, h20, h21⟩ :=
    C.exists_permuted_sector_frame_of_pairwise_alternates A hAlt

  have pair_eq {a b x y : V}
      (hab : a ≠ b)
      (hx : x ∈ ({a, b} : Set V))
      (hy : y ∈ ({a, b} : Set V))
      (hxy : x ≠ y) :
      ({x, y} : Set V) = {a, b} := by
    have hx' : x = a ∨ x = b := by simpa using hx
    have hy' : y = a ∨ y = b := by simpa using hy
    rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
    · exact (hxy rfl).elim
    · rfl
    · exact Set.pair_comm _ _
    · exact (hxy rfl).elim

  have hP₀ :
      ({x₀, y₀} : Set V) ⊆ A (e 0) :=
    Set.pair_subset hx₀ hy₀
  have hP₁ :
      ({x₁, y₁} : Set V) ⊆ A (e 1) :=
    Set.pair_subset hx₁ hy₁

  obtain ⟨i, j, k, l, hij, hjk, hkl, h | h⟩ := h01
  · have hik : i < k := lt_trans hij hjk
    have hjl : j < l := lt_trans hjk hkl
    have hIK : C.vertexAt i ≠ C.vertexAt k :=
      C.vertexAt.injective.ne hik.ne
    have hJL : C.vertexAt j ≠ C.vertexAt l :=
      C.vertexAt.injective.ne hjl.ne

    have hEq₀ :
        ({C.vertexAt i, C.vertexAt k} : Set V) = {x₀, y₀} :=
      pair_eq hxy₀ h.1 h.2.2.1 hIK
    have hEq₁ :
        ({C.vertexAt j, C.vertexAt l} : Set V) = {x₁, y₁} :=
      pair_eq hxy₁ h.2.1 h.2.2.2 hJL

    refine ⟨e, i, j, k, l, hij, hjk, hkl,
      hP₀ h.1, hP₀ h.2.2.1, hP₁ h.2.1, hP₁ h.2.2.2, ?_, ?_⟩
    · rw [hEq₀]
      exact h20
    · rw [hEq₁]
      exact h21

  · have hik : i < k := lt_trans hij hjk
    have hjl : j < l := lt_trans hjk hkl
    have hIK : C.vertexAt i ≠ C.vertexAt k :=
      C.vertexAt.injective.ne hik.ne
    have hJL : C.vertexAt j ≠ C.vertexAt l :=
      C.vertexAt.injective.ne hjl.ne

    have hEq₁ :
        ({C.vertexAt i, C.vertexAt k} : Set V) = {x₁, y₁} :=
      pair_eq hxy₁ h.1 h.2.2.1 hIK
    have hEq₀ :
        ({C.vertexAt j, C.vertexAt l} : Set V) = {x₀, y₀} :=
      pair_eq hxy₀ h.2.1 h.2.2.2 hJL

    let τ : Fin 3 ↪ Fin 3 := ⟨![1, 0, 2], by decide⟩
    let E : Fin 3 ↪ Fin 3 := τ.trans e

    refine ⟨E, i, j, k, l, hij, hjk, hkl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [E, τ] using hP₁ h.1
    · simpa [E, τ] using hP₁ h.2.2.1
    · simpa [E, τ] using hP₀ h.2.1
    · simpa [E, τ] using hP₀ h.2.2.2
    · have ht : C.Alternates (A (e 2))
          {C.vertexAt i, C.vertexAt k} := by
        rw [hEq₁]
        exact h21
      simpa [E, τ] using ht
    · have ht : C.Alternates (A (e 2))
          {C.vertexAt j, C.vertexAt l} := by
        rw [hEq₀]
        exact h20
      simpa [E, τ] using ht

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor

variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- In the residual overlapping all-alternating triangle, every configuration
already gives `K₃,₃` except for the four genuine six-point tripod sectors. -/
theorem hasTopologicalMinor_K33_or_six_point_sector_of_noninterleaving_overlap
    (B : Fin 3 ↪ C.Bridge)
    (hAlt : ∀ i j, i ≠ j →
      C.Alternates (B i).attachments (B j).attachments)
    (hOverlap : ¬ ∀ i j, i ≠ j →
      Disjoint (B i).attachments (B j).attachments)
    (h0 : ¬ C.Alternates
      ((B 0).attachments ∩ (B 1).attachments)
      ((B 0).attachments ∩ (B 2).attachments))
    (h1 : ¬ C.Alternates
      ((B 1).attachments ∩ (B 0).attachments)
      ((B 1).attachments ∩ (B 2).attachments))
    (h2 : ¬ C.Alternates
      ((B 2).attachments ∩ (B 0).attachments)
      ((B 2).attachments ∩ (B 1).attachments)) :
    HasTopologicalMinor G K33 ∨
      ∃ D : Fin 3 ↪ C.Bridge,
        ∃ i j k l : Fin C.walk.length,
          i < j ∧ j < k ∧ k < l ∧
          C.vertexAt i ∈ (D 0).attachments ∧
          C.vertexAt k ∈ (D 0).attachments ∧
          C.vertexAt j ∈ (D 1).attachments ∧
          C.vertexAt l ∈ (D 1).attachments ∧
          ((∃ r s : Fin C.walk.length,
              C.vertexAt i ∈ (D 2).attachments ∧
              C.vertexAt r ∈ (D 2).attachments ∧
              j < r ∧ r < k ∧
              C.vertexAt s ∈ (D 2).attachments ∧
              k < s ∧ s < l) ∨
           (∃ r s : Fin C.walk.length,
              C.vertexAt j ∈ (D 2).attachments ∧
              C.vertexAt r ∈ (D 2).attachments ∧
              k < r ∧ r < l ∧
              C.vertexAt s ∈ (D 2).attachments ∧
              (s < i ∨ l < s)) ∨
           (∃ r s : Fin C.walk.length,
              C.vertexAt k ∈ (D 2).attachments ∧
              C.vertexAt r ∈ (D 2).attachments ∧
              (r < i ∨ l < r) ∧
              C.vertexAt s ∈ (D 2).attachments ∧
              i < s ∧ s < j) ∨
           ∃ r s : Fin C.walk.length,
              C.vertexAt l ∈ (D 2).attachments ∧
              C.vertexAt r ∈ (D 2).attachments ∧
              i < r ∧ r < j ∧
              C.vertexAt s ∈ (D 2).attachments ∧
              j < s ∧ s < k) := by
  classical
  obtain ⟨ρ, z, s, hz0, hz1, hsub, hsize, hsAlt, hcard, hN⟩ :=
    C.exists_small_noninterleaving_overlap_kernel
      B hAlt hOverlap h0 h1 h2

  obtain ⟨τ, i, j, k, l, hij, hjk, hkl,
    hi0, hk0, hj1, hl1, h20, h21⟩ :=
    C.exists_ordered_sector_frame_of_pairwise_alternates
      (fun t => (s t : Set V))
      (by intro a b hab; simpa using hsAlt a b hab)

  let D₀ : Fin 3 ↪ C.Bridge := ρ.toEmbedding.trans B
  let D : Fin 3 ↪ C.Bridge := τ.trans D₀

  have hsubD (t : Fin 3) :
      (s (τ t) : Set V) ⊆ (D t).attachments := by
    intro x hx
    change x ∈ (B (ρ (τ t))).attachments
    exact hsub (τ t) hx

  have hiD := hsubD 0 hi0
  have hkD := hsubD 0 hk0
  have hjD := hsubD 1 hj1
  have hlD := hsubD 1 hl1

  have hN2 :
      ¬ C.Alternates
        ((s (τ 2) : Set V) ∩ (s (τ 0) : Set V))
        ((s (τ 2) : Set V) ∩ (s (τ 1) : Set V)) :=
    hN (τ 2) (τ 0) (τ 1)
      (τ.injective.ne (by decide))
      (τ.injective.ne (by decide))
      (τ.injective.ne (by decide))

  have hfour :
      ¬ (C.vertexAt i ∈ s (τ 2) ∧
         C.vertexAt j ∈ s (τ 2) ∧
         C.vertexAt k ∈ s (τ 2) ∧
         C.vertexAt l ∈ s (τ 2)) :=
    C.not_all_frame_vertices_of_noninterleaving
      (A := (s (τ 2) : Set V))
      (L := (s (τ 0) : Set V))
      (R := (s (τ 1) : Set V))
      hij hjk hkl hi0 hk0 hj1 hl1 hN2

  rcases C.alternating_frame_sector_classification
      (A := (s (τ 2) : Set V))
      hij hjk hkl h20 h21 hfour with hpair | hsector

  /- A third pair crossing both frame pairs gives three pairwise
  alternating bridge routes immediately. -/
  · obtain ⟨a, b, ha, hb, hA0, hA1⟩ := hpair
    let x : Fin 3 → V :=
      ![C.vertexAt i, C.vertexAt j, C.vertexAt a]
    let y : Fin 3 → V :=
      ![C.vertexAt k, C.vertexAt l, C.vertexAt b]

    have hik : i < k := lt_trans hij hjk
    have hjl : j < l := lt_trans hjk hkl
    have h01 :
        C.Alternates
          {C.vertexAt i, C.vertexAt k}
          {C.vertexAt j, C.vertexAt l} :=
      (C.alternates_pairs_iff i k j l hik hjl).2
        (Or.inl ⟨hij, hjk, hkl⟩)

    apply Or.inl
    apply C.hasTopologicalMinor_K33_of_pairwise_alternating_pairs D x y

    · intro t
      fin_cases t
      · exact hiD
      · exact hjD
      · exact hsubD 2 ha

    · intro t
      fin_cases t
      · exact hkD
      · exact hlD
      · exact hsubD 2 hb

    · intro p q hpq
      fin_cases p <;> fin_cases q
      · exact (hpq rfl).elim
      · simpa [x, y] using h01
      · simpa [x, y] using C.alternates_symm hA0
      · simpa [x, y] using C.alternates_symm h01
      · exact (hpq rfl).elim
      · simpa [x, y] using C.alternates_symm hA1
      · simpa [x, y] using hA0
      · simpa [x, y] using hA1
      · exact (hpq rfl).elim

  rcases hsector with
      h5₀ | h5₁ | h5₂ | h5₃ | h6₀ | h6₁ | h6₂ | h6₃

  /- All four five-point sectors are already closed. -/
  · obtain ⟨r, hr, hrange, hj2, hk2⟩ := h5₀
    exact Or.inl
      (C.hasTopologicalMinor_K33_of_wrap_five_point_sector
        D hij hjk hkl hiD hkD hjD hlD
        (hsubD 2 hr) (hsubD 2 hj2) (hsubD 2 hk2) hrange)

  · obtain ⟨r, hr, hir, hrj, hk2, hl2⟩ := h5₁
    apply Or.inl
    apply C.hasTopologicalMinor_K33_of_remaining_five_point_sectors
      D hij hjk hkl hiD hkD hjD hlD
    exact Or.inl
      ⟨r, hsubD 2 hr, hir, hrj, hsubD 2 hk2, hsubD 2 hl2⟩

  · obtain ⟨r, hr, hjr, hrk, hl2, hi2⟩ := h5₂
    apply Or.inl
    apply C.hasTopologicalMinor_K33_of_remaining_five_point_sectors
      D hij hjk hkl hiD hkD hjD hlD
    exact Or.inr (Or.inl
      ⟨r, hsubD 2 hr, hjr, hrk, hsubD 2 hl2, hsubD 2 hi2⟩)

  · obtain ⟨r, hr, hkr, hrl, hi2, hj2⟩ := h5₃
    apply Or.inl
    apply C.hasTopologicalMinor_K33_of_remaining_five_point_sectors
      D hij hjk hkl hiD hkD hjD hlD
    exact Or.inr (Or.inr
      ⟨r, hsubD 2 hr, hkr, hrl, hsubD 2 hi2, hsubD 2 hj2⟩)

  /- Only the four six-point sectors remain. -/
  · obtain ⟨r, t, hi2, hr2, hjr, hrk, ht2, hkt, htl⟩ := h6₀
    exact Or.inr
      ⟨D, i, j, k, l, hij, hjk, hkl, hiD, hkD, hjD, hlD,
        Or.inl
          ⟨r, t, hsubD 2 hi2, hsubD 2 hr2,
            hjr, hrk, hsubD 2 ht2, hkt, htl⟩⟩

  · obtain ⟨r, t, hj2, hr2, hkr, hrl, ht2, ht⟩ := h6₁
    exact Or.inr
      ⟨D, i, j, k, l, hij, hjk, hkl, hiD, hkD, hjD, hlD,
        Or.inr (Or.inl
          ⟨r, t, hsubD 2 hj2, hsubD 2 hr2,
            hkr, hrl, hsubD 2 ht2, ht⟩)⟩

  · obtain ⟨r, t, hk2, hr2, hrange, ht2, hit, htj⟩ := h6₂
    exact Or.inr
      ⟨D, i, j, k, l, hij, hjk, hkl, hiD, hkD, hjD, hlD,
        Or.inr (Or.inr (Or.inl
          ⟨r, t, hsubD 2 hk2, hsubD 2 hr2,
            hrange, hsubD 2 ht2, hit, htj⟩))⟩

  · obtain ⟨r, t, hl2, hr2, hir, hrj, ht2, hjt, htk⟩ := h6₃
    exact Or.inr
      ⟨D, i, j, k, l, hij, hjk, hkl, hiD, hkD, hjD, hlD,
        Or.inr (Or.inr (Or.inr
          ⟨r, t, hsubD 2 hl2, hsubD 2 hr2,
            hir, hrj, hsubD 2 ht2, hjt, htk⟩))⟩

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor

variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- Six ordered vertices with a tripod at 0,2,4 and routes 0--3, 1--5
contain a subdivision of `K₃,₃`. -/
theorem hasTopologicalMinor_K33_of_six_point_tripod_024
    (f : Fin 6 ↪o Fin C.walk.length) (B : Fin 3 ↪ C.Bridge)
    (hT : ∀ j : Fin 3,
      C.vertexAt (f (![0, 2, 4] j)) ∈ (B 0).attachments)
    (h03 : C.vertexAt (f 0) ∈ (B 1).attachments ∧
      C.vertexAt (f 3) ∈ (B 1).attachments)
    (h15 : C.vertexAt (f 1) ∈ (B 2).attachments ∧
      C.vertexAt (f 5) ∈ (B 2).attachments) :
    HasTopologicalMinor G K33 := by
  classical
  let a : Fin 6 ↪ V := f.toEmbedding.trans C.vertexAt
  let R : Fin 3 ↪ Fin 6 := ⟨![0, 2, 4], by decide⟩
  let L : Fin 2 ↪ Fin 6 := ⟨![3, 5], by decide⟩
  have ha (i : Fin 6) : a i ∈ C.vertices := C.vertexAt_mem (f i)
  have hne (i j : Fin 6) (h : i ≠ j) : a i ≠ a j := a.injective.ne h

  obtain ⟨T⟩ := (B 0).exists_tripod (R.trans a) hT
  let P := (B 1).route h03.1 h03.2 (hne 0 3 (by decide))
  let Q := (B 2).route h15.1 h15.2 (hne 1 5 (by decide))
  let A12 := C.forwardArc (f 1) (f 2) (f.monotone (by decide))
  let A23 := C.forwardArc (f 2) (f 3) (f.monotone (by decide))
  let A34 := C.forwardArc (f 3) (f 4) (f.monotone (by decide))
  let A45 := C.forwardArc (f 4) (f 5) (f.monotone (by decide))
  let A50 := C.wrapArc (f 5) (f 0)

  /- Q⁻¹ and the arc 1--2 meet only at position 1. -/
  have hQAmeet {x : V}
      (hxQ : x ∈ Q.walk.reverse.support) (hxA : x ∈ A12.support) :
      x = a 1 := by
    have hxQ' : x ∈ Q.walk.support := by
      simpa only [Walk.support_reverse, List.mem_reverse] using hxQ
    have hxC : x ∈ C.vertices := by
      obtain ⟨t, _, _, ht⟩ := C.mem_forwardArc_support _ hxA
      exact ht ▸ C.vertexAt_mem t
    rcases (Q.on_cycle_iff_endpoint hxQ').mp hxC with h | h
    · exact h
    · subst x
      obtain ⟨t, _, ht2, ht⟩ := C.mem_forwardArc_support _ hxA
      have ht5 : t = f 5 := by
        apply C.vertexAt.injective
        simpa [a] using ht
      subst t
      exact (not_le_of_gt
        (f.strictMono (show (2 : Fin 6) < 5 by decide)) ht2).elim

  have hQA : (Q.walk.reverse.append A12).IsPath := by
    apply Q.isPath.reverse.append_of_common_eq
      (C.forwardArc_isPath (f 1) (f 2) (f.monotone (by decide)))
    intro x hxQ hxA
    exact hQAmeet hxQ hxA

  /- Five cycle gaps, the two route interiors, and the join a₁ are
  pairwise separated regions. -/
  let g : Fin 5 ↪ Fin 6 := ⟨![1, 2, 3, 4, 5], by decide⟩
  let region (t : Fin 8) (x : V) : Prop :=
    if ht : t.val < 5 then
      ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧ C.vertexAt k = x
    else if t.val = 5 then x ∈ (B 1).interior
    else if t.val = 6 then x ∈ (B 2).interior
    else x = a 1

  have gap_on_cycle {s : Fin 6} {x : V}
      (hx : ∃ k, C.Gap f s k ∧ C.vertexAt k = x) :
      x ∈ C.vertices := by
    obtain ⟨k, _, rfl⟩ := hx
    exact C.vertexAt_mem k

  have gap_avoids {s : Fin 6} {x : V}
      (hx : ∃ k, C.Gap f s k ∧ C.vertexAt k = x)
      (j : Fin 6) : x ≠ a j := by
    rintro rfl
    obtain ⟨k, hk, he⟩ := hx
    apply C.gap_avoids_marked f s j hk
    apply C.vertexAt.injective
    simpa [a] using he

  have h12B : B 1 ≠ B 2 :=
    fun h => (show (1 : Fin 3) ≠ 2 by decide) (B.injective h)
  have h10B : B 1 ≠ B 0 :=
    fun h => (show (1 : Fin 3) ≠ 0 by decide) (B.injective h)
  have h20B : B 2 ≠ B 0 :=
    fun h => (show (2 : Fin 3) ≠ 0 by decide) (B.injective h)

  have hdisj {t u : Fin 8} (htu : t ≠ u) {x : V}
      (htx : region t x) (hux : region u x) : False := by
    by_cases ht : t.val < 5
    · have htx' :
          ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧ C.vertexAt k = x := by
        simpa [region, ht] using htx
      by_cases hu : u.val < 5
      · have hux' :
            ∃ k, C.Gap f (g ⟨u.val, hu⟩) k ∧ C.vertexAt k = x := by
          simpa [region, hu] using hux
        obtain ⟨k, hk, hkx⟩ := htx'
        obtain ⟨l, hl, hlx⟩ := hux'
        have hkl : k = l := C.vertexAt.injective (hkx.trans hlx.symm)
        subst l
        have hgu : g ⟨t.val, ht⟩ ≠ g ⟨u.val, hu⟩ := by
          intro he
          have hv : t.val = u.val := by
            simpa using congrArg Fin.val (g.injective he)
          exact htu (Fin.ext hv)
        exact C.gap_disjoint f hgu hk hl
      · by_cases hu5 : u.val = 5
        · have huI : x ∈ (B 1).interior := by
            simpa [region, hu, hu5] using hux
          exact (B 1).interior_not_on_cycle huI (gap_on_cycle htx')
        · by_cases hu6 : u.val = 6
          · have huI : x ∈ (B 2).interior := by
              simpa [region, hu, hu5, hu6] using hux
            exact (B 2).interior_not_on_cycle huI (gap_on_cycle htx')
          · have hux' : x = a 1 := by
              simpa [region, hu, hu5, hu6] using hux
            exact (gap_avoids htx' 1) hux'
    · by_cases hu : u.val < 5
      · have hux' :
            ∃ k, C.Gap f (g ⟨u.val, hu⟩) k ∧ C.vertexAt k = x := by
          simpa [region, hu] using hux
        by_cases ht5 : t.val = 5
        · have htI : x ∈ (B 1).interior := by
            simpa [region, ht, ht5] using htx
          exact (B 1).interior_not_on_cycle htI (gap_on_cycle hux')
        · by_cases ht6 : t.val = 6
          · have htI : x ∈ (B 2).interior := by
              simpa [region, ht, ht5, ht6] using htx
            exact (B 2).interior_not_on_cycle htI (gap_on_cycle hux')
          · have htx' : x = a 1 := by
              simpa [region, ht, ht5, ht6] using htx
            exact (gap_avoids hux' 1) htx'
      · by_cases ht5 : t.val = 5
        · have htI : x ∈ (B 1).interior := by
            simpa [region, ht, ht5] using htx
          by_cases hu5 : u.val = 5
          · exact htu (Fin.ext (ht5.trans hu5.symm))
          · by_cases hu6 : u.val = 6
            · have huI : x ∈ (B 2).interior := by
                simpa [region, hu, hu5, hu6] using hux
              exact Set.disjoint_left.mp
                (Bridge.interiors_disjoint h12B) htI huI
            · have hux' : x = a 1 := by
                simpa [region, hu, hu5, hu6] using hux
              exact (B 1).interior_not_on_cycle htI
                (hux'.symm ▸ ha 1)
        · by_cases ht6 : t.val = 6
          · have htI : x ∈ (B 2).interior := by
              simpa [region, ht, ht5, ht6] using htx
            by_cases hu5 : u.val = 5
            · have huI : x ∈ (B 1).interior := by
                simpa [region, hu, hu5] using hux
              exact Set.disjoint_left.mp
                (Bridge.interiors_disjoint h12B).symm htI huI
            · by_cases hu6 : u.val = 6
              · exact htu (Fin.ext (ht6.trans hu6.symm))
              · have hux' : x = a 1 := by
                  simpa [region, hu, hu5, hu6] using hux
                exact (B 2).interior_not_on_cycle htI
                  (hux'.symm ▸ ha 1)
          · have htx' : x = a 1 := by
              simpa [region, ht, ht5, ht6] using htx
            by_cases hu5 : u.val = 5
            · have huI : x ∈ (B 1).interior := by
                simpa [region, hu, hu5] using hux
              exact (B 1).interior_not_on_cycle huI
                (htx'.symm ▸ ha 1)
            · by_cases hu6 : u.val = 6
              · have huI : x ∈ (B 2).interior := by
                  simpa [region, hu, hu5, hu6] using hux
                exact (B 2).interior_not_on_cycle huI
                  (htx'.symm ▸ ha 1)
              · have ht7 : t.val = 7 := by
                  have := t.isLt
                  omega
                have hu7 : u.val = 7 := by
                  have := u.isLt
                  omega
                exact htu (Fin.ext (ht7.trans hu7.symm))

  have hout (t : Fin 8) {x : V} (hx : region t x) :
      x ∉ (B 0).interior := by
    intro hx0
    by_cases ht : t.val < 5
    · have hx' :
          ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧ C.vertexAt k = x := by
        simpa [region, ht] using hx
      exact (B 0).interior_not_on_cycle hx0 (gap_on_cycle hx')
    · by_cases ht5 : t.val = 5
      · have hx1 : x ∈ (B 1).interior := by
          simpa [region, ht, ht5] using hx
        exact Set.disjoint_left.mp
          (Bridge.interiors_disjoint h10B) hx1 hx0
      · by_cases ht6 : t.val = 6
        · have hx2 : x ∈ (B 2).interior := by
            simpa [region, ht, ht5, ht6] using hx
          exact Set.disjoint_left.mp
            (Bridge.interiors_disjoint h20B) hx2 hx0
        · have he : x = a 1 := by
            simpa [region, ht, ht5, ht6] using hx
          exact (B 0).interior_not_on_cycle hx0 (he.symm ▸ ha 1)

  /- The two cycle branch vertices are a₃ and a₅; the right side is
  the tripod leaves a₀,a₂,a₄. -/
  let q : ∀ i : Fin 2, ∀ j : Fin 3,
      G.Walk (a (L i)) (a (R j)) :=
    Fin.cases
      (Fin.cases P.walk.reverse
        (Fin.cases A23.reverse
          (Fin.cases A34 (fun j => j.elim0))))
      (Fin.cases
        (Fin.cases A50
          (Fin.cases (Q.walk.reverse.append A12)
            (Fin.cases A45.reverse (fun j => j.elim0))))
        (fun i => i.elim0))

  let labels : Fin 2 → Fin 3 → Finset (Fin 8) :=
    ![![{5}, {1}, {2}], ![{4}, {0, 6, 7}, {3}]]

  have hlabels : ∀ i j k l, (i, j) ≠ (k, l) →
      Disjoint (labels i j) (labels k l) := by decide

  have hq (i : Fin 2) (j : Fin 3) : (q i j).IsPath := by
    fin_cases i <;> fin_cases j
    · exact P.isPath.reverse
    · exact (C.forwardArc_isPath (f 2) (f 3)
        (f.monotone (by decide))).reverse
    · exact C.forwardArc_isPath (f 3) (f 4)
        (f.monotone (by decide))
    · exact C.wrapArc_isPath
        (f.strictMono (show (0 : Fin 6) < 5 by decide))
    · exact hQA
    · exact (C.forwardArc_isPath (f 4) (f 5)
        (f.monotone (by decide))).reverse

  have hloc (i : Fin 2) (j : Fin 3) {x : V}
      (hx : x ∈ internalVertexSet (q i j)) :
      ∃ t ∈ labels i j, region t x := by
    fin_cases i <;> fin_cases j
    · change x ∈ internalVertexSet P.walk.reverse at hx
      rw [internalVertexSet_reverse] at hx
      refine ⟨5, by simp [labels], ?_⟩
      simpa [region] using P.internal_mem x hx.1 hx.2.1 hx.2.2
    · change x ∈ internalVertexSet A23.reverse at hx
      rw [internalVertexSet_reverse] at hx
      obtain ⟨k, h2k, hk3, hk⟩ := C.internal_forwardArc _ hx
      refine ⟨1, by simp [labels], ?_⟩
      simpa [region, g, Gap] using
        (show ∃ t, C.Gap f 2 t ∧ C.vertexAt t = x from
          ⟨k, ⟨h2k, hk3⟩, hk⟩)
    · change x ∈ internalVertexSet A34 at hx
      obtain ⟨k, h3k, hk4, hk⟩ := C.internal_forwardArc _ hx
      refine ⟨2, by simp [labels], ?_⟩
      simpa [region, g, Gap] using
        (show ∃ t, C.Gap f 3 t ∧ C.vertexAt t = x from
          ⟨k, ⟨h3k, hk4⟩, hk⟩)
    · change x ∈ internalVertexSet A50 at hx
      obtain ⟨k, hk, he⟩ := C.internal_wrapArc hx
      refine ⟨4, by simp [labels], ?_⟩
      simpa [region, g, Gap] using
        (show ∃ t, C.Gap f 5 t ∧ C.vertexAt t = x from
          ⟨k, hk, he⟩)
    · change x ∈ internalVertexSet (Q.walk.reverse.append A12) at hx
      rcases (Walk.mem_support_append_iff _ _).mp hx.1 with hxQ | hxA
      · have hxQ' : x ∈ Q.walk.support := by
          simpa only [Walk.support_reverse, List.mem_reverse] using hxQ
        by_cases hx1 : x = a 1
        · exact ⟨7, by simp [labels], by simpa [region] using hx1⟩
        by_cases hx5 : x = a 5
        · exact (hx.2.1 hx5).elim
        refine ⟨6, by simp [labels], ?_⟩
        simpa [region] using Q.internal_mem x hxQ' hx1 hx5
      · by_cases hx1 : x = a 1
        · exact ⟨7, by simp [labels], by simpa [region] using hx1⟩
        by_cases hx2 : x = a 2
        · exact (hx.2.2 hx2).elim
        have hxA' : x ∈ internalVertexSet A12 := ⟨hxA, hx1, hx2⟩
        obtain ⟨k, h1k, hk2, hk⟩ := C.internal_forwardArc _ hxA'
        refine ⟨0, by simp [labels], ?_⟩
        simpa [region, g, Gap] using
          (show ∃ t, C.Gap f 1 t ∧ C.vertexAt t = x from
            ⟨k, ⟨h1k, hk2⟩, hk⟩)
    · change x ∈ internalVertexSet A45.reverse at hx
      rw [internalVertexSet_reverse] at hx
      obtain ⟨k, h4k, hk5, hk⟩ := C.internal_forwardArc _ hx
      refine ⟨3, by simp [labels], ?_⟩
      simpa [region, g, Gap] using
        (show ∃ t, C.Gap f 4 t ∧ C.vertexAt t = x from
          ⟨k, ⟨h4k, hk5⟩, hk⟩)

  have hmark (t : Fin 8) {x : V} (hx : region t x)
      (j : Fin 6) (hj : j ≠ 1) : x ≠ a j := by
    intro he
    subst x
    by_cases ht : t.val < 5
    · have hx' :
          ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧ C.vertexAt k = a j := by
        simpa [region, ht] using hx
      exact gap_avoids hx' j rfl
    · by_cases ht5 : t.val = 5
      · have hx1 : a j ∈ (B 1).interior := by
          simpa [region, ht, ht5] using hx
        exact (B 1).interior_not_on_cycle hx1 (ha j)
      · by_cases ht6 : t.val = 6
        · have hx2 : a j ∈ (B 2).interior := by
            simpa [region, ht, ht5, ht6] using hx
          exact (B 2).interior_not_on_cycle hx2 (ha j)
        · have he : a j = a 1 := by
            simpa [region, ht, ht5, ht6] using hx
          exact hj (a.injective he)

  have hcenterRegion (t : Fin 8) {x : V} (hx : region t x) :
      x ≠ T.center := by
    intro he
    subst x
    by_cases ht : t.val < 5
    · have hx' :
          ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧
            C.vertexAt k = T.center := by
        simpa [region, ht] using hx
      exact T.center_not_on_cycle (gap_on_cycle hx')
    · by_cases ht5 : t.val = 5
      · have hx1 : T.center ∈ (B 1).interior := by
          simpa [region, ht, ht5] using hx
        exact Set.disjoint_left.mp
          (Bridge.interiors_disjoint h10B) hx1 T.center_mem
      · by_cases ht6 : t.val = 6
        · have hx2 : T.center ∈ (B 2).interior := by
            simpa [region, ht, ht5, ht6] using hx
          exact Set.disjoint_left.mp
            (Bridge.interiors_disjoint h20B) hx2 T.center_mem
        · have he : T.center = a 1 := by
            simpa [region, ht, ht5, ht6] using hx
          exact T.center_not_on_cycle (he ▸ ha 1)

  have hc (i : Fin 6) : T.center ≠ a i := by
    intro h
    exact T.center_not_on_cycle (h.symm ▸ ha i)

  have h3R (j : Fin 3) : (3 : Fin 6) ≠ R j := by
    fin_cases j <;> decide
  have h5R (j : Fin 3) : (5 : Fin 6) ≠ R j := by
    fin_cases j <;> decide

  let b : Fin 3 ⊕ Fin 3 ↪ V :=
    { toFun := Sum.elim
        (Fin.cases T.center (Fin.cases (a 3) (fun _ => a 5)))
        (fun j => a (R j))
      inj' := by
        rintro (i | i) (j | j) h
        · fin_cases i <;> fin_cases j
          · rfl
          · change T.center = a 3 at h
            exact (hc 3 h).elim
          · change T.center = a 5 at h
            exact (hc 5 h).elim
          · change a 3 = T.center at h
            exact (hc 3 h.symm).elim
          · rfl
          · change a 3 = a 5 at h
            exact (hne 3 5 (by decide) h).elim
          · change a 5 = T.center at h
            exact (hc 5 h.symm).elim
          · change a 5 = a 3 at h
            exact (hne 5 3 (by decide) h).elim
          · rfl
        · fin_cases i
          · change T.center = a (R j) at h
            exact (hc (R j) h).elim
          · change a 3 = a (R j) at h
            exact (hne 3 (R j) (h3R j) h).elim
          · change a 5 = a (R j) at h
            exact (hne 5 (R j) (h5R j) h).elim
        · fin_cases j
          · change a (R i) = T.center at h
            exact (hc (R i) h.symm).elim
          · change a (R i) = a 3 at h
            exact (hne 3 (R i) (h3R i) h.symm).elim
          · change a (R i) = a 5 at h
            exact (hne 5 (R i) (h5R i) h.symm).elim
        · change a (R i) = a (R j) at h
          have hij : i = j := R.injective (a.injective h)
          subst j
          rfl }

  have hav (t : Fin 8) {x : V} (hx : region t x) :
      x ∉ Set.range b := by
    rintro ⟨k | k, hk⟩
    · fin_cases k
      · exact (hcenterRegion t hx) hk.symm
      · exact (hmark t hx 3 (by decide)) hk.symm
      · exact (hmark t hx 5 (by decide)) hk.symm
    · exact (hmark t hx (R k) (by fin_cases k <;> decide)) hk.symm

  have hTa (j : Fin 3) {x : V}
      (hx : x ∈ internalVertexSet (T.arm j)) :
      x ∉ Set.range b := by
    have hxI := T.mem_interior_of_mem_internalVertexSet_arm j hx
    rintro ⟨k | k, hk⟩
    · fin_cases k
      · exact hx.2.1 hk.symm
      · exact (B 0).interior_not_on_cycle hxI (hk ▸ ha 3)
      · exact (B 0).interior_not_on_cycle hxI (hk ▸ ha 5)
    · exact (B 0).interior_not_on_cycle hxI (hk ▸ ha (R k))

  have hqa (i : Fin 2) (j : Fin 3) {x : V}
      (hx : x ∈ internalVertexSet (q i j)) :
      x ∉ Set.range b := by
    obtain ⟨t, _, htx⟩ := hloc i j hx
    exact hav t htx

  have hTq (j : Fin 3) (i : Fin 2) (l : Fin 3) :
      Disjoint (internalVertexSet (T.arm j))
        (internalVertexSet (q i l)) := by
    apply Set.disjoint_left.mpr
    intro x hxT hxq
    obtain ⟨t, _, htx⟩ := hloc i l hxq
    exact hout t htx (T.support_mem j x hxT.1 hxT.2.2)

  have hqq (i k : Fin 2) (j l : Fin 3)
      (hne' : (i, j) ≠ (k, l)) :
      Disjoint (internalVertexSet (q i j))
        (internalVertexSet (q k l)) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨t, ht, htx⟩ := hloc i j hx
    obtain ⟨u, hu, hux⟩ := hloc k l hy
    have htu : t ≠ u := by
      intro he
      subst u
      exact Finset.disjoint_left.mp
        (hlabels i j k l hne') ht hu
    exact hdisj htu htx hux

  let p : ∀ i j : Fin 3,
      G.Walk (b (.inl i)) (b (.inr j)) :=
    Fin.cases T.arm
      (Fin.cases (q 0) (Fin.cases (q 1) (fun i => i.elim0)))

  refine ⟨Model.ofBipartitePaths b p ?_ ?_ ?_⟩
  · intro i j
    fin_cases i
    · exact T.arm_isPath j
    · exact hq 0 j
    · exact hq 1 j
  · intro i j x hx
    fin_cases i
    · exact hTa j hx
    · exact hqa 0 j hx
    · exact hqa 1 j hx
  · intro i j k l hne'
    fin_cases i <;> fin_cases k
    · exact Set.disjoint_left.mpr (fun x hx hy => hx.2.1
        (T.common_eq_center j l
          (fun h => hne' (by rw [h])) x hx.1 hy.1))
    · exact hTq j 0 l
    · exact hTq j 1 l
    · exact (hTq l 0 j).symm
    · exact hqq 0 0 j l (fun h => hne'
        (congrArg (fun t : Fin 2 × Fin 3 => (t.1.succ, t.2)) h))
    · exact hqq 0 1 j l (by
        intro h
        exact (show (0 : Fin 2) ≠ 1 by decide) (Prod.mk.inj h).1)
    · exact (hTq l 1 j).symm
    · exact hqq 1 0 j l (by
        intro h
        exact (show (1 : Fin 2) ≠ 0 by decide) (Prod.mk.inj h).1)
    · exact hqq 1 1 j l (fun h => hne'
        (congrArg (fun t : Fin 2 × Fin 3 => (t.1.succ, t.2)) h))

/-- The `E₀ S₂ S₃` residual six-point sector is therefore impossible
without a `K₃,₃` subdivision. -/
theorem hasTopologicalMinor_K33_of_six_point_sector_0
    (D : Fin 3 ↪ C.Bridge)
    {i j k l r s : Fin C.walk.length}
    (hij : i < j) (hjr : j < r) (hrk : r < k)
    (hks : k < s) (hsl : s < l)
    (hi0 : C.vertexAt i ∈ (D 0).attachments)
    (hk0 : C.vertexAt k ∈ (D 0).attachments)
    (hj1 : C.vertexAt j ∈ (D 1).attachments)
    (hl1 : C.vertexAt l ∈ (D 1).attachments)
    (hi2 : C.vertexAt i ∈ (D 2).attachments)
    (hr2 : C.vertexAt r ∈ (D 2).attachments)
    (hs2 : C.vertexAt s ∈ (D 2).attachments) :
    HasTopologicalMinor G K33 := by
  classical
  let w : Fin 6 → Fin C.walk.length := ![i, j, r, k, s, l]
  have hw : StrictMono w := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro t
    fin_cases t
    · exact hij
    · exact hjr
    · exact hrk
    · exact hks
    · exact hsl
  let f : Fin 6 ↪o Fin C.walk.length := OrderEmbedding.ofStrictMono w hw
  let e : Fin 3 ↪ Fin 3 := ⟨![2, 0, 1], by decide⟩
  apply C.hasTopologicalMinor_K33_of_six_point_tripod_024 f (e.trans D)
  · intro t
    fin_cases t
    · simpa [f, w, e] using hi2
    · simpa [f, w, e] using hr2
    · simpa [f, w, e] using hs2
  · exact ⟨by simpa [f, w, e] using hi0,
      by simpa [f, w, e] using hk0⟩
  · exact ⟨by simpa [f, w, e] using hj1,
      by simpa [f, w, e] using hl1⟩

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor

variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- Six ordered vertices with a tripod at 0,2,4 and routes 1--3, 2--5
contain a subdivision of `K₃,₃`. -/
theorem hasTopologicalMinor_K33_of_six_point_tripod_024_13_25
    (f : Fin 6 ↪o Fin C.walk.length) (B : Fin 3 ↪ C.Bridge)
    (hT : ∀ j : Fin 3,
      C.vertexAt (f (![0, 2, 4] j)) ∈ (B 0).attachments)
    (h13 : C.vertexAt (f 1) ∈ (B 1).attachments ∧
      C.vertexAt (f 3) ∈ (B 1).attachments)
    (h25 : C.vertexAt (f 2) ∈ (B 2).attachments ∧
      C.vertexAt (f 5) ∈ (B 2).attachments) :
    HasTopologicalMinor G K33 := by
  classical
  let a : Fin 6 ↪ V := f.toEmbedding.trans C.vertexAt
  let R : Fin 3 ↪ Fin 6 := ⟨![0, 2, 4], by decide⟩
  let L : Fin 2 ↪ Fin 6 := ⟨![1, 5], by decide⟩
  have ha (i : Fin 6) : a i ∈ C.vertices := C.vertexAt_mem (f i)
  have hne (i j : Fin 6) (h : i ≠ j) : a i ≠ a j := a.injective.ne h

  obtain ⟨T⟩ := (B 0).exists_tripod (R.trans a) hT
  let P := (B 1).route h13.1 h13.2 (hne 1 3 (by decide))
  let Q := (B 2).route h25.1 h25.2 (hne 2 5 (by decide))
  let A01 := C.forwardArc (f 0) (f 1) (f.monotone (by decide))
  let A12 := C.forwardArc (f 1) (f 2) (f.monotone (by decide))
  let A34 := C.forwardArc (f 3) (f 4) (f.monotone (by decide))
  let A45 := C.forwardArc (f 4) (f 5) (f.monotone (by decide))
  let A50 := C.wrapArc (f 5) (f 0)

  have hPAmeet {x : V}
      (hxP : x ∈ P.walk.support) (hxA : x ∈ A34.support) :
      x = a 3 := by
    have hxC : x ∈ C.vertices := by
      obtain ⟨t, _, _, ht⟩ := C.mem_forwardArc_support _ hxA
      exact ht ▸ C.vertexAt_mem t
    rcases (P.on_cycle_iff_endpoint hxP).mp hxC with h | h
    · subst x
      obtain ⟨t, h3t, _, ht⟩ := C.mem_forwardArc_support _ hxA
      have ht1 : t = f 1 := by
        apply C.vertexAt.injective
        simpa [a] using ht
      subst t
      exact (not_le_of_gt
        (f.strictMono (show (1 : Fin 6) < 3 by decide)) h3t).elim
    · exact h

  have hPA : (P.walk.append A34).IsPath := by
    apply P.isPath.append_of_common_eq
      (C.forwardArc_isPath (f 3) (f 4) (f.monotone (by decide)))
    intro x hxP hxA
    exact hPAmeet hxP hxA

  let g : Fin 5 ↪ Fin 6 := ⟨![0, 1, 3, 4, 5], by decide⟩
  let region (t : Fin 8) (x : V) : Prop :=
    if ht : t.val < 5 then
      ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧ C.vertexAt k = x
    else if t.val = 5 then x ∈ (B 1).interior
    else if t.val = 6 then x ∈ (B 2).interior
    else x = a 3

  have gap_on_cycle {s : Fin 6} {x : V}
      (hx : ∃ k, C.Gap f s k ∧ C.vertexAt k = x) :
      x ∈ C.vertices := by
    obtain ⟨k, _, rfl⟩ := hx
    exact C.vertexAt_mem k

  have gap_avoids {s : Fin 6} {x : V}
      (hx : ∃ k, C.Gap f s k ∧ C.vertexAt k = x)
      (j : Fin 6) : x ≠ a j := by
    rintro rfl
    obtain ⟨k, hk, he⟩ := hx
    apply C.gap_avoids_marked f s j hk
    apply C.vertexAt.injective
    simpa [a] using he

  have h12B : B 1 ≠ B 2 :=
    fun h => (show (1 : Fin 3) ≠ 2 by decide) (B.injective h)
  have h10B : B 1 ≠ B 0 :=
    fun h => (show (1 : Fin 3) ≠ 0 by decide) (B.injective h)
  have h20B : B 2 ≠ B 0 :=
    fun h => (show (2 : Fin 3) ≠ 0 by decide) (B.injective h)

  have hdisj {t u : Fin 8} (htu : t ≠ u) {x : V}
      (htx : region t x) (hux : region u x) : False := by
    by_cases ht : t.val < 5
    · have htx' :
          ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧ C.vertexAt k = x := by
        simpa [region, ht] using htx
      by_cases hu : u.val < 5
      · have hux' :
            ∃ k, C.Gap f (g ⟨u.val, hu⟩) k ∧ C.vertexAt k = x := by
          simpa [region, hu] using hux
        obtain ⟨k, hk, hkx⟩ := htx'
        obtain ⟨l, hl, hlx⟩ := hux'
        have hkl : k = l := C.vertexAt.injective (hkx.trans hlx.symm)
        subst l
        have hgu : g ⟨t.val, ht⟩ ≠ g ⟨u.val, hu⟩ := by
          intro he
          have hv : t.val = u.val := by
            simpa using congrArg Fin.val (g.injective he)
          exact htu (Fin.ext hv)
        exact C.gap_disjoint f hgu hk hl
      · by_cases hu5 : u.val = 5
        · have huI : x ∈ (B 1).interior := by
            simpa [region, hu, hu5] using hux
          exact (B 1).interior_not_on_cycle huI (gap_on_cycle htx')
        · by_cases hu6 : u.val = 6
          · have huI : x ∈ (B 2).interior := by
              simpa [region, hu, hu5, hu6] using hux
            exact (B 2).interior_not_on_cycle huI (gap_on_cycle htx')
          · have hux' : x = a 3 := by
              simpa [region, hu, hu5, hu6] using hux
            exact (gap_avoids htx' 3) hux'
    · by_cases hu : u.val < 5
      · have hux' :
            ∃ k, C.Gap f (g ⟨u.val, hu⟩) k ∧ C.vertexAt k = x := by
          simpa [region, hu] using hux
        by_cases ht5 : t.val = 5
        · have htI : x ∈ (B 1).interior := by
            simpa [region, ht, ht5] using htx
          exact (B 1).interior_not_on_cycle htI (gap_on_cycle hux')
        · by_cases ht6 : t.val = 6
          · have htI : x ∈ (B 2).interior := by
              simpa [region, ht, ht5, ht6] using htx
            exact (B 2).interior_not_on_cycle htI (gap_on_cycle hux')
          · have htx' : x = a 3 := by
              simpa [region, ht, ht5, ht6] using htx
            exact (gap_avoids hux' 3) htx'
      · by_cases ht5 : t.val = 5
        · have htI : x ∈ (B 1).interior := by
            simpa [region, ht, ht5] using htx
          by_cases hu5 : u.val = 5
          · exact htu (Fin.ext (ht5.trans hu5.symm))
          · by_cases hu6 : u.val = 6
            · have huI : x ∈ (B 2).interior := by
                simpa [region, hu, hu5, hu6] using hux
              exact Set.disjoint_left.mp
                (Bridge.interiors_disjoint h12B) htI huI
            · have hux' : x = a 3 := by
                simpa [region, hu, hu5, hu6] using hux
              exact (B 1).interior_not_on_cycle htI
                (hux'.symm ▸ ha 3)
        · by_cases ht6 : t.val = 6
          · have htI : x ∈ (B 2).interior := by
              simpa [region, ht, ht5, ht6] using htx
            by_cases hu5 : u.val = 5
            · have huI : x ∈ (B 1).interior := by
                simpa [region, hu, hu5] using hux
              exact Set.disjoint_left.mp
                (Bridge.interiors_disjoint h12B).symm htI huI
            · by_cases hu6 : u.val = 6
              · exact htu (Fin.ext (ht6.trans hu6.symm))
              · have hux' : x = a 3 := by
                  simpa [region, hu, hu5, hu6] using hux
                exact (B 2).interior_not_on_cycle htI
                  (hux'.symm ▸ ha 3)
          · have htx' : x = a 3 := by
              simpa [region, ht, ht5, ht6] using htx
            by_cases hu5 : u.val = 5
            · have huI : x ∈ (B 1).interior := by
                simpa [region, hu, hu5] using hux
              exact (B 1).interior_not_on_cycle huI
                (htx'.symm ▸ ha 3)
            · by_cases hu6 : u.val = 6
              · have huI : x ∈ (B 2).interior := by
                  simpa [region, hu, hu5, hu6] using hux
                exact (B 2).interior_not_on_cycle huI
                  (htx'.symm ▸ ha 3)
              · have ht7 : t.val = 7 := by
                  have := t.isLt
                  omega
                have hu7 : u.val = 7 := by
                  have := u.isLt
                  omega
                exact htu (Fin.ext (ht7.trans hu7.symm))

  have hout (t : Fin 8) {x : V} (hx : region t x) :
      x ∉ (B 0).interior := by
    intro hx0
    by_cases ht : t.val < 5
    · have hx' :
          ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧ C.vertexAt k = x := by
        simpa [region, ht] using hx
      exact (B 0).interior_not_on_cycle hx0 (gap_on_cycle hx')
    · by_cases ht5 : t.val = 5
      · have hx1 : x ∈ (B 1).interior := by
          simpa [region, ht, ht5] using hx
        exact Set.disjoint_left.mp
          (Bridge.interiors_disjoint h10B) hx1 hx0
      · by_cases ht6 : t.val = 6
        · have hx2 : x ∈ (B 2).interior := by
            simpa [region, ht, ht5, ht6] using hx
          exact Set.disjoint_left.mp
            (Bridge.interiors_disjoint h20B) hx2 hx0
        · have he : x = a 3 := by
            simpa [region, ht, ht5, ht6] using hx
          exact (B 0).interior_not_on_cycle hx0 (he.symm ▸ ha 3)

  let q : ∀ i : Fin 2, ∀ j : Fin 3,
      G.Walk (a (L i)) (a (R j)) :=
    Fin.cases
      (Fin.cases A01.reverse
        (Fin.cases A12
          (Fin.cases (P.walk.append A34) (fun j => j.elim0))))
      (Fin.cases
        (Fin.cases A50
          (Fin.cases Q.walk.reverse
            (Fin.cases A45.reverse (fun j => j.elim0))))
        (fun i => i.elim0))

  let labels : Fin 2 → Fin 3 → Finset (Fin 8) :=
    ![![{0}, {1}, {2, 5, 7}], ![{4}, {6}, {3}]]

  have hlabels : ∀ i j k l, (i, j) ≠ (k, l) →
      Disjoint (labels i j) (labels k l) := by decide

  have hq (i : Fin 2) (j : Fin 3) : (q i j).IsPath := by
    fin_cases i <;> fin_cases j
    · exact (C.forwardArc_isPath (f 0) (f 1)
        (f.monotone (by decide))).reverse
    · exact C.forwardArc_isPath (f 1) (f 2) (f.monotone (by decide))
    · exact hPA
    · exact C.wrapArc_isPath
        (f.strictMono (show (0 : Fin 6) < 5 by decide))
    · exact Q.isPath.reverse
    · exact (C.forwardArc_isPath (f 4) (f 5)
        (f.monotone (by decide))).reverse

  have hloc (i : Fin 2) (j : Fin 3) {x : V}
      (hx : x ∈ internalVertexSet (q i j)) :
      ∃ t ∈ labels i j, region t x := by
    fin_cases i <;> fin_cases j
    · change x ∈ internalVertexSet A01.reverse at hx
      rw [internalVertexSet_reverse] at hx
      obtain ⟨k, hik, hkj, hk⟩ := C.internal_forwardArc _ hx
      refine ⟨0, by simp [labels], ?_⟩
      simpa [region, g, Gap] using
        (show ∃ t, C.Gap f 0 t ∧ C.vertexAt t = x from
          ⟨k, ⟨hik, hkj⟩, hk⟩)
    · change x ∈ internalVertexSet A12 at hx
      obtain ⟨k, hik, hkj, hk⟩ := C.internal_forwardArc _ hx
      refine ⟨1, by simp [labels], ?_⟩
      simpa [region, g, Gap] using
        (show ∃ t, C.Gap f 1 t ∧ C.vertexAt t = x from
          ⟨k, ⟨hik, hkj⟩, hk⟩)
    · change x ∈ internalVertexSet (P.walk.append A34) at hx
      rcases (Walk.mem_support_append_iff _ _).mp hx.1 with hxP | hxA
      · by_cases hx1 : x = a 1
        · exact (hx.2.1 hx1).elim
        by_cases hx3 : x = a 3
        · exact ⟨7, by simp [labels], by simpa [region] using hx3⟩
        refine ⟨5, by simp [labels], ?_⟩
        simpa [region] using P.internal_mem x hxP hx1 hx3
      · by_cases hx3 : x = a 3
        · exact ⟨7, by simp [labels], by simpa [region] using hx3⟩
        by_cases hx4 : x = a 4
        · exact (hx.2.2 hx4).elim
        have hxA' : x ∈ internalVertexSet A34 := ⟨hxA, hx3, hx4⟩
        obtain ⟨k, hik, hkj, hk⟩ := C.internal_forwardArc _ hxA'
        refine ⟨2, by simp [labels], ?_⟩
        simpa [region, g, Gap] using
          (show ∃ t, C.Gap f 3 t ∧ C.vertexAt t = x from
            ⟨k, ⟨hik, hkj⟩, hk⟩)
    · change x ∈ internalVertexSet A50 at hx
      obtain ⟨k, hk, he⟩ := C.internal_wrapArc hx
      refine ⟨4, by simp [labels], ?_⟩
      simpa [region, g, Gap] using
        (show ∃ t, C.Gap f 5 t ∧ C.vertexAt t = x from
          ⟨k, hk, he⟩)
    · change x ∈ internalVertexSet Q.walk.reverse at hx
      rw [internalVertexSet_reverse] at hx
      refine ⟨6, by simp [labels], ?_⟩
      simpa [region] using Q.internal_mem x hx.1 hx.2.1 hx.2.2
    · change x ∈ internalVertexSet A45.reverse at hx
      rw [internalVertexSet_reverse] at hx
      obtain ⟨k, hik, hkj, hk⟩ := C.internal_forwardArc _ hx
      refine ⟨3, by simp [labels], ?_⟩
      simpa [region, g, Gap] using
        (show ∃ t, C.Gap f 4 t ∧ C.vertexAt t = x from
          ⟨k, ⟨hik, hkj⟩, hk⟩)

  have hmark (t : Fin 8) {x : V} (hx : region t x)
      (j : Fin 6) (hj : j ≠ 3) : x ≠ a j := by
    intro he
    subst x
    by_cases ht : t.val < 5
    · have hx' :
          ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧ C.vertexAt k = a j := by
        simpa [region, ht] using hx
      exact gap_avoids hx' j rfl
    · by_cases ht5 : t.val = 5
      · have hx1 : a j ∈ (B 1).interior := by
          simpa [region, ht, ht5] using hx
        exact (B 1).interior_not_on_cycle hx1 (ha j)
      · by_cases ht6 : t.val = 6
        · have hx2 : a j ∈ (B 2).interior := by
            simpa [region, ht, ht5, ht6] using hx
          exact (B 2).interior_not_on_cycle hx2 (ha j)
        · have he : a j = a 3 := by
            simpa [region, ht, ht5, ht6] using hx
          exact hj (a.injective he)

  have hcenterRegion (t : Fin 8) {x : V} (hx : region t x) :
      x ≠ T.center := by
    intro he
    subst x
    by_cases ht : t.val < 5
    · have hx' :
          ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧
            C.vertexAt k = T.center := by
        simpa [region, ht] using hx
      exact T.center_not_on_cycle (gap_on_cycle hx')
    · by_cases ht5 : t.val = 5
      · have hx1 : T.center ∈ (B 1).interior := by
          simpa [region, ht, ht5] using hx
        exact Set.disjoint_left.mp
          (Bridge.interiors_disjoint h10B) hx1 T.center_mem
      · by_cases ht6 : t.val = 6
        · have hx2 : T.center ∈ (B 2).interior := by
            simpa [region, ht, ht5, ht6] using hx
          exact Set.disjoint_left.mp
            (Bridge.interiors_disjoint h20B) hx2 T.center_mem
        · have he : T.center = a 3 := by
            simpa [region, ht, ht5, ht6] using hx
          exact T.center_not_on_cycle (he ▸ ha 3)

  have hc (i : Fin 6) : T.center ≠ a i := by
    intro h
    exact T.center_not_on_cycle (h.symm ▸ ha i)

  have h1R (j : Fin 3) : (1 : Fin 6) ≠ R j := by
    fin_cases j <;> decide
  have h5R (j : Fin 3) : (5 : Fin 6) ≠ R j := by
    fin_cases j <;> decide

  let b : Fin 3 ⊕ Fin 3 ↪ V :=
    { toFun := Sum.elim
        (Fin.cases T.center (Fin.cases (a 1) (fun _ => a 5)))
        (fun j => a (R j))
      inj' := by
        rintro (i | i) (j | j) h
        · fin_cases i <;> fin_cases j
          · rfl
          · change T.center = a 1 at h
            exact (hc 1 h).elim
          · change T.center = a 5 at h
            exact (hc 5 h).elim
          · change a 1 = T.center at h
            exact (hc 1 h.symm).elim
          · rfl
          · change a 1 = a 5 at h
            exact (hne 1 5 (by decide) h).elim
          · change a 5 = T.center at h
            exact (hc 5 h.symm).elim
          · change a 5 = a 1 at h
            exact (hne 5 1 (by decide) h).elim
          · rfl
        · fin_cases i
          · change T.center = a (R j) at h
            exact (hc (R j) h).elim
          · change a 1 = a (R j) at h
            exact (hne 1 (R j) (h1R j) h).elim
          · change a 5 = a (R j) at h
            exact (hne 5 (R j) (h5R j) h).elim
        · fin_cases j
          · change a (R i) = T.center at h
            exact (hc (R i) h.symm).elim
          · change a (R i) = a 1 at h
            exact (hne 1 (R i) (h1R i) h.symm).elim
          · change a (R i) = a 5 at h
            exact (hne 5 (R i) (h5R i) h.symm).elim
        · change a (R i) = a (R j) at h
          have hij : i = j := R.injective (a.injective h)
          subst j
          rfl }

  have hav (t : Fin 8) {x : V} (hx : region t x) :
      x ∉ Set.range b := by
    rintro ⟨k | k, hk⟩
    · fin_cases k
      · exact (hcenterRegion t hx) hk.symm
      · exact (hmark t hx 1 (by decide)) hk.symm
      · exact (hmark t hx 5 (by decide)) hk.symm
    · exact (hmark t hx (R k) (by fin_cases k <;> decide)) hk.symm

  have hTa (j : Fin 3) {x : V}
      (hx : x ∈ internalVertexSet (T.arm j)) :
      x ∉ Set.range b := by
    have hxI := T.mem_interior_of_mem_internalVertexSet_arm j hx
    rintro ⟨k | k, hk⟩
    · fin_cases k
      · exact hx.2.1 hk.symm
      · exact (B 0).interior_not_on_cycle hxI (hk ▸ ha 1)
      · exact (B 0).interior_not_on_cycle hxI (hk ▸ ha 5)
    · exact (B 0).interior_not_on_cycle hxI (hk ▸ ha (R k))

  have hqa (i : Fin 2) (j : Fin 3) {x : V}
      (hx : x ∈ internalVertexSet (q i j)) :
      x ∉ Set.range b := by
    obtain ⟨t, _, htx⟩ := hloc i j hx
    exact hav t htx

  have hTq (j : Fin 3) (i : Fin 2) (l : Fin 3) :
      Disjoint (internalVertexSet (T.arm j))
        (internalVertexSet (q i l)) := by
    apply Set.disjoint_left.mpr
    intro x hxT hxq
    obtain ⟨t, _, htx⟩ := hloc i l hxq
    exact hout t htx (T.support_mem j x hxT.1 hxT.2.2)

  have hqq (i k : Fin 2) (j l : Fin 3)
      (hne' : (i, j) ≠ (k, l)) :
      Disjoint (internalVertexSet (q i j))
        (internalVertexSet (q k l)) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨t, ht, htx⟩ := hloc i j hx
    obtain ⟨u, hu, hux⟩ := hloc k l hy
    have htu : t ≠ u := by
      intro he
      subst u
      exact Finset.disjoint_left.mp
        (hlabels i j k l hne') ht hu
    exact hdisj htu htx hux

  let p : ∀ i j : Fin 3,
      G.Walk (b (.inl i)) (b (.inr j)) :=
    Fin.cases T.arm
      (Fin.cases (q 0) (Fin.cases (q 1) (fun i => i.elim0)))

  refine ⟨Model.ofBipartitePaths b p ?_ ?_ ?_⟩
  · intro i j
    fin_cases i
    · exact T.arm_isPath j
    · exact hq 0 j
    · exact hq 1 j
  · intro i j x hx
    fin_cases i
    · exact hTa j hx
    · exact hqa 0 j hx
    · exact hqa 1 j hx
  · intro i j k l hne'
    fin_cases i <;> fin_cases k
    · exact Set.disjoint_left.mpr (fun x hx hy => hx.2.1
        (T.common_eq_center j l
          (fun h => hne' (by rw [h])) x hx.1 hy.1))
    · exact hTq j 0 l
    · exact hTq j 1 l
    · exact (hTq l 0 j).symm
    · exact hqq 0 0 j l (fun h => hne'
        (congrArg (fun t : Fin 2 × Fin 3 => (t.1.succ, t.2)) h))
    · exact hqq 0 1 j l (by
        intro h
        exact (show (0 : Fin 2) ≠ 1 by decide) (Prod.mk.inj h).1)
    · exact (hTq l 1 j).symm
    · exact hqq 1 0 j l (by
        intro h
        exact (show (1 : Fin 2) ≠ 0 by decide) (Prod.mk.inj h).1)
    · exact hqq 1 1 j l (fun h => hne'
        (congrArg (fun t : Fin 2 × Fin 3 => (t.1.succ, t.2)) h))

/-- The `E₁ S₃ S₀` residual sector always contains `K₃,₃`. -/
theorem hasTopologicalMinor_K33_of_six_point_sector_1
    (D : Fin 3 ↪ C.Bridge)
    {i j k l r s : Fin C.walk.length}
    (hij : i < j) (hjk : j < k) (hkr : k < r) (hrl : r < l)
    (hi0 : C.vertexAt i ∈ (D 0).attachments)
    (hk0 : C.vertexAt k ∈ (D 0).attachments)
    (hj1 : C.vertexAt j ∈ (D 1).attachments)
    (hl1 : C.vertexAt l ∈ (D 1).attachments)
    (hj2 : C.vertexAt j ∈ (D 2).attachments)
    (hr2 : C.vertexAt r ∈ (D 2).attachments)
    (hs2 : C.vertexAt s ∈ (D 2).attachments)
    (hs : s < i ∨ l < s) :
    HasTopologicalMinor G K33 := by
  classical
  let e : Fin 3 ↪ Fin 3 := ⟨![2, 0, 1], by decide⟩
  rcases hs with hsi | hls
  · let w : Fin 6 → Fin C.walk.length := ![s, i, j, k, r, l]
    have hw : StrictMono w := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro t
      fin_cases t
      · exact hsi
      · exact hij
      · exact hjk
      · exact hkr
      · exact hrl
    let f : Fin 6 ↪o Fin C.walk.length := OrderEmbedding.ofStrictMono w hw
    apply C.hasTopologicalMinor_K33_of_six_point_tripod_024_13_25
      f (e.trans D)
    · intro t
      fin_cases t
      · simpa [f, w, e] using hs2
      · simpa [f, w, e] using hj2
      · simpa [f, w, e] using hr2
    · exact ⟨by simpa [f, w, e] using hi0,
        by simpa [f, w, e] using hk0⟩
    · exact ⟨by simpa [f, w, e] using hj1,
        by simpa [f, w, e] using hl1⟩
  · let w : Fin 6 → Fin C.walk.length := ![i, j, k, r, l, s]
    have hw : StrictMono w := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro t
      fin_cases t
      · exact hij
      · exact hjk
      · exact hkr
      · exact hrl
      · exact hls
    let f : Fin 6 ↪o Fin C.walk.length := OrderEmbedding.ofStrictMono w hw
    apply C.hasTopologicalMinor_K33_of_six_point_tripod_overlap f (e.trans D)
    · intro t
      fin_cases t
      · simpa [f, w, e] using hj2
      · simpa [f, w, e] using hr2
      · simpa [f, w, e] using hs2
    · exact ⟨by simpa [f, w, e] using hi0,
        by simpa [f, w, e] using hk0⟩
    · exact ⟨by simpa [f, w, e] using hj1,
        by simpa [f, w, e] using hl1⟩

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor

variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- Tripod at 0,2,4 with routes 1--4 and 3--5. -/
theorem hasTopologicalMinor_K33_of_six_point_tripod_024_14_35
    (f : Fin 6 ↪o Fin C.walk.length) (B : Fin 3 ↪ C.Bridge)
    (hT : ∀ j : Fin 3,
      C.vertexAt (f (![0, 2, 4] j)) ∈ (B 0).attachments)
    (h14 : C.vertexAt (f 1) ∈ (B 1).attachments ∧
      C.vertexAt (f 4) ∈ (B 1).attachments)
    (h35 : C.vertexAt (f 3) ∈ (B 2).attachments ∧
      C.vertexAt (f 5) ∈ (B 2).attachments) :
    HasTopologicalMinor G K33 := by
  classical
  let a : Fin 6 ↪ V := f.toEmbedding.trans C.vertexAt
  let R : Fin 3 ↪ Fin 6 := ⟨![0, 2, 4], by decide⟩
  let L : Fin 2 ↪ Fin 6 := ⟨![1, 3], by decide⟩
  have ha (i : Fin 6) : a i ∈ C.vertices := C.vertexAt_mem (f i)
  have hne (i j : Fin 6) (h : i ≠ j) : a i ≠ a j := a.injective.ne h
  obtain ⟨T⟩ := (B 0).exists_tripod (R.trans a) hT
  let P := (B 1).route h14.1 h14.2 (hne 1 4 (by decide))
  let Q := (B 2).route h35.1 h35.2 (hne 3 5 (by decide))
  let A01 := C.forwardArc (f 0) (f 1) (f.monotone (by decide))
  let A12 := C.forwardArc (f 1) (f 2) (f.monotone (by decide))
  let A23 := C.forwardArc (f 2) (f 3) (f.monotone (by decide))
  let A34 := C.forwardArc (f 3) (f 4) (f.monotone (by decide))
  let A50 := C.wrapArc (f 5) (f 0)

  have hQAmeet {x : V}
      (hxQ : x ∈ Q.walk.support) (hxA : x ∈ A50.support) :
      x = a 5 := by
    have hxC : x ∈ C.vertices := by
      obtain ⟨t, _, ht⟩ := C.mem_wrapArc_support hxA
      exact ht ▸ C.vertexAt_mem t
    rcases (Q.on_cycle_iff_endpoint hxQ).mp hxC with h | h
    · subst x
      obtain ⟨t, ht, he⟩ := C.mem_wrapArc_support hxA
      have ht3 : t = f 3 := by
        apply C.vertexAt.injective
        simpa [a] using he
      subst t
      rcases ht with ht | ht
      · exact (not_le_of_gt
          (f.strictMono (show (3 : Fin 6) < 5 by decide)) ht).elim
      · exact (not_le_of_gt
          (f.strictMono (show (0 : Fin 6) < 3 by decide)) ht).elim
    · exact h

  have hQA : (Q.walk.append A50).IsPath := by
    apply Q.isPath.append_of_common_eq
      (C.wrapArc_isPath
        (f.strictMono (show (0 : Fin 6) < 5 by decide)))
    intro x hxQ hxA
    exact hQAmeet hxQ hxA

  let g : Fin 5 ↪ Fin 6 := ⟨![0, 1, 2, 3, 5], by decide⟩
  let region (t : Fin 8) (x : V) : Prop :=
    if ht : t.val < 5 then
      ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧ C.vertexAt k = x
    else if t.val = 5 then x ∈ (B 1).interior
    else if t.val = 6 then x ∈ (B 2).interior
    else x = a 5

  have gap_on_cycle {s : Fin 6} {x : V}
      (hx : ∃ k, C.Gap f s k ∧ C.vertexAt k = x) :
      x ∈ C.vertices := by
    obtain ⟨k, _, rfl⟩ := hx
    exact C.vertexAt_mem k

  have gap_avoids {s : Fin 6} {x : V}
      (hx : ∃ k, C.Gap f s k ∧ C.vertexAt k = x)
      (j : Fin 6) : x ≠ a j := by
    rintro rfl
    obtain ⟨k, hk, he⟩ := hx
    apply C.gap_avoids_marked f s j hk
    apply C.vertexAt.injective
    simpa [a] using he

  have h12B : B 1 ≠ B 2 :=
    fun h => (show (1 : Fin 3) ≠ 2 by decide) (B.injective h)
  have h10B : B 1 ≠ B 0 :=
    fun h => (show (1 : Fin 3) ≠ 0 by decide) (B.injective h)
  have h20B : B 2 ≠ B 0 :=
    fun h => (show (2 : Fin 3) ≠ 0 by decide) (B.injective h)

  have hdisj {t u : Fin 8} (htu : t ≠ u) {x : V}
      (htx : region t x) (hux : region u x) : False := by
    by_cases ht : t.val < 5
    · have htx' :
          ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧ C.vertexAt k = x := by
        simpa [region, ht] using htx
      by_cases hu : u.val < 5
      · have hux' :
            ∃ k, C.Gap f (g ⟨u.val, hu⟩) k ∧ C.vertexAt k = x := by
          simpa [region, hu] using hux
        obtain ⟨k, hk, hkx⟩ := htx'
        obtain ⟨l, hl, hlx⟩ := hux'
        have hkl : k = l := C.vertexAt.injective (hkx.trans hlx.symm)
        subst l
        have hgu : g ⟨t.val, ht⟩ ≠ g ⟨u.val, hu⟩ := by
          intro he
          have hv : t.val = u.val := by
            simpa using congrArg Fin.val (g.injective he)
          exact htu (Fin.ext hv)
        exact C.gap_disjoint f hgu hk hl
      · by_cases hu5 : u.val = 5
        · have huI : x ∈ (B 1).interior := by
            simpa [region, hu, hu5] using hux
          exact (B 1).interior_not_on_cycle huI (gap_on_cycle htx')
        · by_cases hu6 : u.val = 6
          · have huI : x ∈ (B 2).interior := by
              simpa [region, hu, hu5, hu6] using hux
            exact (B 2).interior_not_on_cycle huI (gap_on_cycle htx')
          · have hux' : x = a 5 := by
              simpa [region, hu, hu5, hu6] using hux
            exact (gap_avoids htx' 5) hux'
    · by_cases hu : u.val < 5
      · have hux' :
            ∃ k, C.Gap f (g ⟨u.val, hu⟩) k ∧ C.vertexAt k = x := by
          simpa [region, hu] using hux
        by_cases ht5 : t.val = 5
        · have htI : x ∈ (B 1).interior := by
            simpa [region, ht, ht5] using htx
          exact (B 1).interior_not_on_cycle htI (gap_on_cycle hux')
        · by_cases ht6 : t.val = 6
          · have htI : x ∈ (B 2).interior := by
              simpa [region, ht, ht5, ht6] using htx
            exact (B 2).interior_not_on_cycle htI (gap_on_cycle hux')
          · have htx' : x = a 5 := by
              simpa [region, ht, ht5, ht6] using htx
            exact (gap_avoids hux' 5) htx'
      · by_cases ht5 : t.val = 5
        · have htI : x ∈ (B 1).interior := by
            simpa [region, ht, ht5] using htx
          by_cases hu5 : u.val = 5
          · exact htu (Fin.ext (ht5.trans hu5.symm))
          · by_cases hu6 : u.val = 6
            · have huI : x ∈ (B 2).interior := by
                simpa [region, hu, hu5, hu6] using hux
              exact Set.disjoint_left.mp
                (Bridge.interiors_disjoint h12B) htI huI
            · have hux' : x = a 5 := by
                simpa [region, hu, hu5, hu6] using hux
              exact (B 1).interior_not_on_cycle htI
                (hux'.symm ▸ ha 5)
        · by_cases ht6 : t.val = 6
          · have htI : x ∈ (B 2).interior := by
              simpa [region, ht, ht5, ht6] using htx
            by_cases hu5 : u.val = 5
            · have huI : x ∈ (B 1).interior := by
                simpa [region, hu, hu5] using hux
              exact Set.disjoint_left.mp
                (Bridge.interiors_disjoint h12B).symm htI huI
            · by_cases hu6 : u.val = 6
              · exact htu (Fin.ext (ht6.trans hu6.symm))
              · have hux' : x = a 5 := by
                  simpa [region, hu, hu5, hu6] using hux
                exact (B 2).interior_not_on_cycle htI
                  (hux'.symm ▸ ha 5)
          · have htx' : x = a 5 := by
              simpa [region, ht, ht5, ht6] using htx
            by_cases hu5 : u.val = 5
            · have huI : x ∈ (B 1).interior := by
                simpa [region, hu, hu5] using hux
              exact (B 1).interior_not_on_cycle huI
                (htx'.symm ▸ ha 5)
            · by_cases hu6 : u.val = 6
              · have huI : x ∈ (B 2).interior := by
                  simpa [region, hu, hu5, hu6] using hux
                exact (B 2).interior_not_on_cycle huI
                  (htx'.symm ▸ ha 5)
              · have ht7 : t.val = 7 := by
                  have := t.isLt
                  omega
                have hu7 : u.val = 7 := by
                  have := u.isLt
                  omega
                exact htu (Fin.ext (ht7.trans hu7.symm))

  have hout (t : Fin 8) {x : V} (hx : region t x) :
      x ∉ (B 0).interior := by
    intro hx0
    by_cases ht : t.val < 5
    · have hx' :
          ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧ C.vertexAt k = x := by
        simpa [region, ht] using hx
      exact (B 0).interior_not_on_cycle hx0 (gap_on_cycle hx')
    · by_cases ht5 : t.val = 5
      · have hx1 : x ∈ (B 1).interior := by
          simpa [region, ht, ht5] using hx
        exact Set.disjoint_left.mp
          (Bridge.interiors_disjoint h10B) hx1 hx0
      · by_cases ht6 : t.val = 6
        · have hx2 : x ∈ (B 2).interior := by
            simpa [region, ht, ht5, ht6] using hx
          exact Set.disjoint_left.mp
            (Bridge.interiors_disjoint h20B) hx2 hx0
        · have he : x = a 5 := by
            simpa [region, ht, ht5, ht6] using hx
          exact (B 0).interior_not_on_cycle hx0 (he.symm ▸ ha 5)

  let q : ∀ i : Fin 2, ∀ j : Fin 3,
      G.Walk (a (L i)) (a (R j)) :=
    Fin.cases
      (Fin.cases A01.reverse
        (Fin.cases A12
          (Fin.cases P.walk (fun j => j.elim0))))
      (Fin.cases
        (Fin.cases (Q.walk.append A50)
          (Fin.cases A23.reverse
            (Fin.cases A34 (fun j => j.elim0))))
        (fun i => i.elim0))

  let labels : Fin 2 → Fin 3 → Finset (Fin 8) :=
    ![![{0}, {1}, {5}], ![{4, 6, 7}, {2}, {3}]]

  have hlabels : ∀ i j k l, (i, j) ≠ (k, l) →
      Disjoint (labels i j) (labels k l) := by decide

  have hq (i : Fin 2) (j : Fin 3) : (q i j).IsPath := by
    fin_cases i <;> fin_cases j
    · exact (C.forwardArc_isPath (f 0) (f 1)
        (f.monotone (by decide))).reverse
    · exact C.forwardArc_isPath (f 1) (f 2) (f.monotone (by decide))
    · exact P.isPath
    · exact hQA
    · exact (C.forwardArc_isPath (f 2) (f 3)
        (f.monotone (by decide))).reverse
    · exact C.forwardArc_isPath (f 3) (f 4) (f.monotone (by decide))

  have hloc (i : Fin 2) (j : Fin 3) {x : V}
      (hx : x ∈ internalVertexSet (q i j)) :
      ∃ t ∈ labels i j, region t x := by
    fin_cases i <;> fin_cases j
    · change x ∈ internalVertexSet A01.reverse at hx
      rw [internalVertexSet_reverse] at hx
      obtain ⟨k, h0k, hk1, hk⟩ := C.internal_forwardArc _ hx
      exact ⟨0, by simp [labels], by
        simpa [region, g, Gap] using
          (show ∃ t, C.Gap f 0 t ∧ C.vertexAt t = x from
            ⟨k, ⟨h0k, hk1⟩, hk⟩)⟩
    · change x ∈ internalVertexSet A12 at hx
      obtain ⟨k, h1k, hk2, hk⟩ := C.internal_forwardArc _ hx
      exact ⟨1, by simp [labels], by
        simpa [region, g, Gap] using
          (show ∃ t, C.Gap f 1 t ∧ C.vertexAt t = x from
            ⟨k, ⟨h1k, hk2⟩, hk⟩)⟩
    · change x ∈ internalVertexSet P.walk at hx
      exact ⟨5, by simp [labels], by
        simpa [region] using P.internal_mem x hx.1 hx.2.1 hx.2.2⟩
    · change x ∈ internalVertexSet (Q.walk.append A50) at hx
      rcases (Walk.mem_support_append_iff _ _).mp hx.1 with hxQ | hxA
      · by_cases hx3 : x = a 3
        · exact (hx.2.1 hx3).elim
        by_cases hx5 : x = a 5
        · exact ⟨7, by simp [labels], by simpa [region] using hx5⟩
        exact ⟨6, by simp [labels], by
          simpa [region] using Q.internal_mem x hxQ hx3 hx5⟩
      · by_cases hx5 : x = a 5
        · exact ⟨7, by simp [labels], by simpa [region] using hx5⟩
        by_cases hx0 : x = a 0
        · exact (hx.2.2 hx0).elim
        have hxA' : x ∈ internalVertexSet A50 := ⟨hxA, hx5, hx0⟩
        obtain ⟨k, hk, he⟩ := C.internal_wrapArc hxA'
        exact ⟨4, by simp [labels], by
          simpa [region, g, Gap] using
            (show ∃ t, C.Gap f 5 t ∧ C.vertexAt t = x from
              ⟨k, hk, he⟩)⟩
    · change x ∈ internalVertexSet A23.reverse at hx
      rw [internalVertexSet_reverse] at hx
      obtain ⟨k, h2k, hk3, hk⟩ := C.internal_forwardArc _ hx
      exact ⟨2, by simp [labels], by
        simpa [region, g, Gap] using
          (show ∃ t, C.Gap f 2 t ∧ C.vertexAt t = x from
            ⟨k, ⟨h2k, hk3⟩, hk⟩)⟩
    · change x ∈ internalVertexSet A34 at hx
      obtain ⟨k, h3k, hk4, hk⟩ := C.internal_forwardArc _ hx
      exact ⟨3, by simp [labels], by
        simpa [region, g, Gap] using
          (show ∃ t, C.Gap f 3 t ∧ C.vertexAt t = x from
            ⟨k, ⟨h3k, hk4⟩, hk⟩)⟩

  have hmark (t : Fin 8) {x : V} (hx : region t x)
      (j : Fin 6) (hj : j ≠ 5) : x ≠ a j := by
    intro he
    subst x
    by_cases ht : t.val < 5
    · have hx' :
          ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧ C.vertexAt k = a j := by
        simpa [region, ht] using hx
      exact gap_avoids hx' j rfl
    · by_cases ht5 : t.val = 5
      · have hx1 : a j ∈ (B 1).interior := by
          simpa [region, ht, ht5] using hx
        exact (B 1).interior_not_on_cycle hx1 (ha j)
      · by_cases ht6 : t.val = 6
        · have hx2 : a j ∈ (B 2).interior := by
            simpa [region, ht, ht5, ht6] using hx
          exact (B 2).interior_not_on_cycle hx2 (ha j)
        · have he : a j = a 5 := by
            simpa [region, ht, ht5, ht6] using hx
          exact hj (a.injective he)

  have hcenterRegion (t : Fin 8) {x : V} (hx : region t x) :
      x ≠ T.center := by
    intro he
    subst x
    by_cases ht : t.val < 5
    · have hx' :
          ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧
            C.vertexAt k = T.center := by
        simpa [region, ht] using hx
      exact T.center_not_on_cycle (gap_on_cycle hx')
    · by_cases ht5 : t.val = 5
      · have hx1 : T.center ∈ (B 1).interior := by
          simpa [region, ht, ht5] using hx
        exact Set.disjoint_left.mp
          (Bridge.interiors_disjoint h10B) hx1 T.center_mem
      · by_cases ht6 : t.val = 6
        · have hx2 : T.center ∈ (B 2).interior := by
            simpa [region, ht, ht5, ht6] using hx
          exact Set.disjoint_left.mp
            (Bridge.interiors_disjoint h20B) hx2 T.center_mem
        · have he : T.center = a 5 := by
            simpa [region, ht, ht5, ht6] using hx
          exact T.center_not_on_cycle (he ▸ ha 5)

  have hc (i : Fin 6) : T.center ≠ a i := by
    intro h
    exact T.center_not_on_cycle (h.symm ▸ ha i)
  have h1R (j : Fin 3) : (1 : Fin 6) ≠ R j := by
    fin_cases j <;> decide
  have h3R (j : Fin 3) : (3 : Fin 6) ≠ R j := by
    fin_cases j <;> decide

  let b : Fin 3 ⊕ Fin 3 ↪ V :=
    { toFun := Sum.elim
        (Fin.cases T.center (Fin.cases (a 1) (fun _ => a 3)))
        (fun j => a (R j))
      inj' := by
        rintro (i | i) (j | j) h
        · fin_cases i <;> fin_cases j
          · rfl
          · change T.center = a 1 at h; exact (hc 1 h).elim
          · change T.center = a 3 at h; exact (hc 3 h).elim
          · change a 1 = T.center at h; exact (hc 1 h.symm).elim
          · rfl
          · change a 1 = a 3 at h
            exact (hne 1 3 (by decide) h).elim
          · change a 3 = T.center at h; exact (hc 3 h.symm).elim
          · change a 3 = a 1 at h
            exact (hne 3 1 (by decide) h).elim
          · rfl
        · fin_cases i
          · change T.center = a (R j) at h
            exact (hc (R j) h).elim
          · change a 1 = a (R j) at h
            exact (hne 1 (R j) (h1R j) h).elim
          · change a 3 = a (R j) at h
            exact (hne 3 (R j) (h3R j) h).elim
        · fin_cases j
          · change a (R i) = T.center at h
            exact (hc (R i) h.symm).elim
          · change a (R i) = a 1 at h
            exact (hne 1 (R i) (h1R i) h.symm).elim
          · change a (R i) = a 3 at h
            exact (hne 3 (R i) (h3R i) h.symm).elim
        · change a (R i) = a (R j) at h
          have hij : i = j := R.injective (a.injective h)
          subst j
          rfl }

  have hav (t : Fin 8) {x : V} (hx : region t x) :
      x ∉ Set.range b := by
    rintro ⟨k | k, hk⟩
    · fin_cases k
      · exact (hcenterRegion t hx) hk.symm
      · exact (hmark t hx 1 (by decide)) hk.symm
      · exact (hmark t hx 3 (by decide)) hk.symm
    · exact (hmark t hx (R k) (by fin_cases k <;> decide)) hk.symm

  have hTa (j : Fin 3) {x : V}
      (hx : x ∈ internalVertexSet (T.arm j)) :
      x ∉ Set.range b := by
    have hxI := T.mem_interior_of_mem_internalVertexSet_arm j hx
    rintro ⟨k | k, hk⟩
    · fin_cases k
      · exact hx.2.1 hk.symm
      · exact (B 0).interior_not_on_cycle hxI (hk ▸ ha 1)
      · exact (B 0).interior_not_on_cycle hxI (hk ▸ ha 3)
    · exact (B 0).interior_not_on_cycle hxI (hk ▸ ha (R k))

  have hqa (i : Fin 2) (j : Fin 3) {x : V}
      (hx : x ∈ internalVertexSet (q i j)) :
      x ∉ Set.range b := by
    obtain ⟨t, _, htx⟩ := hloc i j hx
    exact hav t htx

  have hTq (j : Fin 3) (i : Fin 2) (l : Fin 3) :
      Disjoint (internalVertexSet (T.arm j))
        (internalVertexSet (q i l)) := by
    apply Set.disjoint_left.mpr
    intro x hxT hxq
    obtain ⟨t, _, htx⟩ := hloc i l hxq
    exact hout t htx (T.support_mem j x hxT.1 hxT.2.2)

  have hqq (i k : Fin 2) (j l : Fin 3)
      (hne' : (i, j) ≠ (k, l)) :
      Disjoint (internalVertexSet (q i j))
        (internalVertexSet (q k l)) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨t, ht, htx⟩ := hloc i j hx
    obtain ⟨u, hu, hux⟩ := hloc k l hy
    have htu : t ≠ u := by
      intro he
      subst u
      exact Finset.disjoint_left.mp (hlabels i j k l hne') ht hu
    exact hdisj htu htx hux

  let p : ∀ i j : Fin 3,
      G.Walk (b (.inl i)) (b (.inr j)) :=
    Fin.cases T.arm
      (Fin.cases (q 0) (Fin.cases (q 1) (fun i => i.elim0)))

  refine ⟨Model.ofBipartitePaths b p ?_ ?_ ?_⟩
  · intro i j
    fin_cases i
    · exact T.arm_isPath j
    · exact hq 0 j
    · exact hq 1 j
  · intro i j x hx
    fin_cases i
    · exact hTa j hx
    · exact hqa 0 j hx
    · exact hqa 1 j hx
  · intro i j k l hne'
    fin_cases i <;> fin_cases k
    · exact Set.disjoint_left.mpr (fun x hx hy => hx.2.1
        (T.common_eq_center j l
          (fun h => hne' (by rw [h])) x hx.1 hy.1))
    · exact hTq j 0 l
    · exact hTq j 1 l
    · exact (hTq l 0 j).symm
    · exact hqq 0 0 j l (fun h => hne'
        (congrArg (fun t : Fin 2 × Fin 3 => (t.1.succ, t.2)) h))
    · exact hqq 0 1 j l (by
        intro h
        exact (show (0 : Fin 2) ≠ 1 by decide) (Prod.mk.inj h).1)
    · exact (hTq l 1 j).symm
    · exact hqq 1 0 j l (by
        intro h
        exact (show (1 : Fin 2) ≠ 0 by decide) (Prod.mk.inj h).1)
    · exact hqq 1 1 j l (fun h => hne'
        (congrArg (fun t : Fin 2 × Fin 3 => (t.1.succ, t.2)) h))

/-- Tripod at 1,3,5 with routes 0--3 and 2--4. -/
theorem hasTopologicalMinor_K33_of_six_point_tripod_135_03_24
    (f : Fin 6 ↪o Fin C.walk.length) (B : Fin 3 ↪ C.Bridge)
    (hT : ∀ j : Fin 3,
      C.vertexAt (f (![1, 3, 5] j)) ∈ (B 0).attachments)
    (h03 : C.vertexAt (f 0) ∈ (B 1).attachments ∧
      C.vertexAt (f 3) ∈ (B 1).attachments)
    (h24 : C.vertexAt (f 2) ∈ (B 2).attachments ∧
      C.vertexAt (f 4) ∈ (B 2).attachments) :
    HasTopologicalMinor G K33 := by
  classical
  let a : Fin 6 ↪ V := f.toEmbedding.trans C.vertexAt
  let R : Fin 3 ↪ Fin 6 := ⟨![1, 3, 5], by decide⟩
  let L : Fin 2 ↪ Fin 6 := ⟨![0, 2], by decide⟩
  have ha (i : Fin 6) : a i ∈ C.vertices := C.vertexAt_mem (f i)
  have hne (i j : Fin 6) (h : i ≠ j) : a i ≠ a j := a.injective.ne h
  obtain ⟨T⟩ := (B 0).exists_tripod (R.trans a) hT
  let P := (B 1).route h03.1 h03.2 (hne 0 3 (by decide))
  let Q := (B 2).route h24.1 h24.2 (hne 2 4 (by decide))
  let A01 := C.forwardArc (f 0) (f 1) (f.monotone (by decide))
  let A12 := C.forwardArc (f 1) (f 2) (f.monotone (by decide))
  let A23 := C.forwardArc (f 2) (f 3) (f.monotone (by decide))
  let A45 := C.forwardArc (f 4) (f 5) (f.monotone (by decide))
  let A50 := C.wrapArc (f 5) (f 0)

  have hQAmeet {x : V}
      (hxQ : x ∈ Q.walk.support) (hxA : x ∈ A45.support) :
      x = a 4 := by
    have hxC : x ∈ C.vertices := by
      obtain ⟨t, _, _, ht⟩ := C.mem_forwardArc_support _ hxA
      exact ht ▸ C.vertexAt_mem t
    rcases (Q.on_cycle_iff_endpoint hxQ).mp hxC with h | h
    · subst x
      obtain ⟨t, h4t, _, ht⟩ := C.mem_forwardArc_support _ hxA
      have ht2 : t = f 2 := by
        apply C.vertexAt.injective
        simpa [a] using ht
      subst t
      exact (not_le_of_gt
        (f.strictMono (show (2 : Fin 6) < 4 by decide)) h4t).elim
    · exact h

  have hQA : (Q.walk.append A45).IsPath := by
    apply Q.isPath.append_of_common_eq
      (C.forwardArc_isPath (f 4) (f 5) (f.monotone (by decide)))
    intro x hxQ hxA
    exact hQAmeet hxQ hxA

  let g : Fin 5 ↪ Fin 6 := ⟨![0, 1, 2, 4, 5], by decide⟩
  let region (t : Fin 8) (x : V) : Prop :=
    if ht : t.val < 5 then
      ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧ C.vertexAt k = x
    else if t.val = 5 then x ∈ (B 1).interior
    else if t.val = 6 then x ∈ (B 2).interior
    else x = a 4

  have gap_on_cycle {s : Fin 6} {x : V}
      (hx : ∃ k, C.Gap f s k ∧ C.vertexAt k = x) :
      x ∈ C.vertices := by
    obtain ⟨k, _, rfl⟩ := hx
    exact C.vertexAt_mem k

  have gap_avoids {s : Fin 6} {x : V}
      (hx : ∃ k, C.Gap f s k ∧ C.vertexAt k = x)
      (j : Fin 6) : x ≠ a j := by
    rintro rfl
    obtain ⟨k, hk, he⟩ := hx
    apply C.gap_avoids_marked f s j hk
    apply C.vertexAt.injective
    simpa [a] using he

  have h12B : B 1 ≠ B 2 :=
    fun h => (show (1 : Fin 3) ≠ 2 by decide) (B.injective h)
  have h10B : B 1 ≠ B 0 :=
    fun h => (show (1 : Fin 3) ≠ 0 by decide) (B.injective h)
  have h20B : B 2 ≠ B 0 :=
    fun h => (show (2 : Fin 3) ≠ 0 by decide) (B.injective h)

  have hdisj {t u : Fin 8} (htu : t ≠ u) {x : V}
      (htx : region t x) (hux : region u x) : False := by
    by_cases ht : t.val < 5
    · have htx' :
          ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧ C.vertexAt k = x := by
        simpa [region, ht] using htx
      by_cases hu : u.val < 5
      · have hux' :
            ∃ k, C.Gap f (g ⟨u.val, hu⟩) k ∧ C.vertexAt k = x := by
          simpa [region, hu] using hux
        obtain ⟨k, hk, hkx⟩ := htx'
        obtain ⟨l, hl, hlx⟩ := hux'
        have hkl : k = l := C.vertexAt.injective (hkx.trans hlx.symm)
        subst l
        have hgu : g ⟨t.val, ht⟩ ≠ g ⟨u.val, hu⟩ := by
          intro he
          have hv : t.val = u.val := by
            simpa using congrArg Fin.val (g.injective he)
          exact htu (Fin.ext hv)
        exact C.gap_disjoint f hgu hk hl
      · by_cases hu5 : u.val = 5
        · have huI : x ∈ (B 1).interior := by
            simpa [region, hu, hu5] using hux
          exact (B 1).interior_not_on_cycle huI (gap_on_cycle htx')
        · by_cases hu6 : u.val = 6
          · have huI : x ∈ (B 2).interior := by
              simpa [region, hu, hu5, hu6] using hux
            exact (B 2).interior_not_on_cycle huI (gap_on_cycle htx')
          · have hux' : x = a 4 := by
              simpa [region, hu, hu5, hu6] using hux
            exact (gap_avoids htx' 4) hux'
    · by_cases hu : u.val < 5
      · have hux' :
            ∃ k, C.Gap f (g ⟨u.val, hu⟩) k ∧ C.vertexAt k = x := by
          simpa [region, hu] using hux
        by_cases ht5 : t.val = 5
        · have htI : x ∈ (B 1).interior := by
            simpa [region, ht, ht5] using htx
          exact (B 1).interior_not_on_cycle htI (gap_on_cycle hux')
        · by_cases ht6 : t.val = 6
          · have htI : x ∈ (B 2).interior := by
              simpa [region, ht, ht5, ht6] using htx
            exact (B 2).interior_not_on_cycle htI (gap_on_cycle hux')
          · have htx' : x = a 4 := by
              simpa [region, ht, ht5, ht6] using htx
            exact (gap_avoids hux' 4) htx'
      · by_cases ht5 : t.val = 5
        · have htI : x ∈ (B 1).interior := by
            simpa [region, ht, ht5] using htx
          by_cases hu5 : u.val = 5
          · exact htu (Fin.ext (ht5.trans hu5.symm))
          · by_cases hu6 : u.val = 6
            · have huI : x ∈ (B 2).interior := by
                simpa [region, hu, hu5, hu6] using hux
              exact Set.disjoint_left.mp
                (Bridge.interiors_disjoint h12B) htI huI
            · have hux' : x = a 4 := by
                simpa [region, hu, hu5, hu6] using hux
              exact (B 1).interior_not_on_cycle htI
                (hux'.symm ▸ ha 4)
        · by_cases ht6 : t.val = 6
          · have htI : x ∈ (B 2).interior := by
              simpa [region, ht, ht5, ht6] using htx
            by_cases hu5 : u.val = 5
            · have huI : x ∈ (B 1).interior := by
                simpa [region, hu, hu5] using hux
              exact Set.disjoint_left.mp
                (Bridge.interiors_disjoint h12B).symm htI huI
            · by_cases hu6 : u.val = 6
              · exact htu (Fin.ext (ht6.trans hu6.symm))
              · have hux' : x = a 4 := by
                  simpa [region, hu, hu5, hu6] using hux
                exact (B 2).interior_not_on_cycle htI
                  (hux'.symm ▸ ha 4)
          · have htx' : x = a 4 := by
              simpa [region, ht, ht5, ht6] using htx
            by_cases hu5 : u.val = 5
            · have huI : x ∈ (B 1).interior := by
                simpa [region, hu, hu5] using hux
              exact (B 1).interior_not_on_cycle huI
                (htx'.symm ▸ ha 4)
            · by_cases hu6 : u.val = 6
              · have huI : x ∈ (B 2).interior := by
                  simpa [region, hu, hu5, hu6] using hux
                exact (B 2).interior_not_on_cycle huI
                  (htx'.symm ▸ ha 4)
              · have ht7 : t.val = 7 := by
                  have := t.isLt
                  omega
                have hu7 : u.val = 7 := by
                  have := u.isLt
                  omega
                exact htu (Fin.ext (ht7.trans hu7.symm))

  have hout (t : Fin 8) {x : V} (hx : region t x) :
      x ∉ (B 0).interior := by
    intro hx0
    by_cases ht : t.val < 5
    · have hx' :
          ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧ C.vertexAt k = x := by
        simpa [region, ht] using hx
      exact (B 0).interior_not_on_cycle hx0 (gap_on_cycle hx')
    · by_cases ht5 : t.val = 5
      · have hx1 : x ∈ (B 1).interior := by
          simpa [region, ht, ht5] using hx
        exact Set.disjoint_left.mp
          (Bridge.interiors_disjoint h10B) hx1 hx0
      · by_cases ht6 : t.val = 6
        · have hx2 : x ∈ (B 2).interior := by
            simpa [region, ht, ht5, ht6] using hx
          exact Set.disjoint_left.mp
            (Bridge.interiors_disjoint h20B) hx2 hx0
        · have he : x = a 4 := by
            simpa [region, ht, ht5, ht6] using hx
          exact (B 0).interior_not_on_cycle hx0 (he.symm ▸ ha 4)

  let q : ∀ i : Fin 2, ∀ j : Fin 3,
      G.Walk (a (L i)) (a (R j)) :=
    Fin.cases
      (Fin.cases A01
        (Fin.cases P.walk
          (Fin.cases A50.reverse (fun j => j.elim0))))
      (Fin.cases
        (Fin.cases A12.reverse
          (Fin.cases A23
            (Fin.cases (Q.walk.append A45) (fun j => j.elim0))))
        (fun i => i.elim0))

  let labels : Fin 2 → Fin 3 → Finset (Fin 8) :=
    ![![{0}, {5}, {4}], ![{1}, {2}, {3, 6, 7}]]

  have hlabels : ∀ i j k l, (i, j) ≠ (k, l) →
      Disjoint (labels i j) (labels k l) := by decide

  have hq (i : Fin 2) (j : Fin 3) : (q i j).IsPath := by
    fin_cases i <;> fin_cases j
    · exact C.forwardArc_isPath (f 0) (f 1) (f.monotone (by decide))
    · exact P.isPath
    · exact (C.wrapArc_isPath
        (f.strictMono (show (0 : Fin 6) < 5 by decide))).reverse
    · exact (C.forwardArc_isPath (f 1) (f 2)
        (f.monotone (by decide))).reverse
    · exact C.forwardArc_isPath (f 2) (f 3) (f.monotone (by decide))
    · exact hQA

  have hloc (i : Fin 2) (j : Fin 3) {x : V}
      (hx : x ∈ internalVertexSet (q i j)) :
      ∃ t ∈ labels i j, region t x := by
    fin_cases i <;> fin_cases j
    · change x ∈ internalVertexSet A01 at hx
      obtain ⟨k, h0k, hk1, hk⟩ := C.internal_forwardArc _ hx
      exact ⟨0, by simp [labels], by
        simpa [region, g, Gap] using
          (show ∃ t, C.Gap f 0 t ∧ C.vertexAt t = x from
            ⟨k, ⟨h0k, hk1⟩, hk⟩)⟩
    · change x ∈ internalVertexSet P.walk at hx
      exact ⟨5, by simp [labels], by
        simpa [region] using P.internal_mem x hx.1 hx.2.1 hx.2.2⟩
    · change x ∈ internalVertexSet A50.reverse at hx
      rw [internalVertexSet_reverse] at hx
      obtain ⟨k, hk, he⟩ := C.internal_wrapArc hx
      exact ⟨4, by simp [labels], by
        simpa [region, g, Gap] using
          (show ∃ t, C.Gap f 5 t ∧ C.vertexAt t = x from
            ⟨k, hk, he⟩)⟩
    · change x ∈ internalVertexSet A12.reverse at hx
      rw [internalVertexSet_reverse] at hx
      obtain ⟨k, h1k, hk2, hk⟩ := C.internal_forwardArc _ hx
      exact ⟨1, by simp [labels], by
        simpa [region, g, Gap] using
          (show ∃ t, C.Gap f 1 t ∧ C.vertexAt t = x from
            ⟨k, ⟨h1k, hk2⟩, hk⟩)⟩
    · change x ∈ internalVertexSet A23 at hx
      obtain ⟨k, h2k, hk3, hk⟩ := C.internal_forwardArc _ hx
      exact ⟨2, by simp [labels], by
        simpa [region, g, Gap] using
          (show ∃ t, C.Gap f 2 t ∧ C.vertexAt t = x from
            ⟨k, ⟨h2k, hk3⟩, hk⟩)⟩
    · change x ∈ internalVertexSet (Q.walk.append A45) at hx
      rcases (Walk.mem_support_append_iff _ _).mp hx.1 with hxQ | hxA
      · by_cases hx2 : x = a 2
        · exact (hx.2.1 hx2).elim
        by_cases hx4 : x = a 4
        · exact ⟨7, by simp [labels], by simpa [region] using hx4⟩
        exact ⟨6, by simp [labels], by
          simpa [region] using Q.internal_mem x hxQ hx2 hx4⟩
      · by_cases hx4 : x = a 4
        · exact ⟨7, by simp [labels], by simpa [region] using hx4⟩
        by_cases hx5 : x = a 5
        · exact (hx.2.2 hx5).elim
        have hxA' : x ∈ internalVertexSet A45 := ⟨hxA, hx4, hx5⟩
        obtain ⟨k, h4k, hk5, hk⟩ := C.internal_forwardArc _ hxA'
        exact ⟨3, by simp [labels], by
          simpa [region, g, Gap] using
            (show ∃ t, C.Gap f 4 t ∧ C.vertexAt t = x from
              ⟨k, ⟨h4k, hk5⟩, hk⟩)⟩

  have hmark (t : Fin 8) {x : V} (hx : region t x)
      (j : Fin 6) (hj : j ≠ 4) : x ≠ a j := by
    intro he
    subst x
    by_cases ht : t.val < 5
    · have hx' :
          ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧ C.vertexAt k = a j := by
        simpa [region, ht] using hx
      exact gap_avoids hx' j rfl
    · by_cases ht5 : t.val = 5
      · have hx1 : a j ∈ (B 1).interior := by
          simpa [region, ht, ht5] using hx
        exact (B 1).interior_not_on_cycle hx1 (ha j)
      · by_cases ht6 : t.val = 6
        · have hx2 : a j ∈ (B 2).interior := by
            simpa [region, ht, ht5, ht6] using hx
          exact (B 2).interior_not_on_cycle hx2 (ha j)
        · have he : a j = a 4 := by
            simpa [region, ht, ht5, ht6] using hx
          exact hj (a.injective he)

  have hcenterRegion (t : Fin 8) {x : V} (hx : region t x) :
      x ≠ T.center := by
    intro he
    subst x
    by_cases ht : t.val < 5
    · have hx' :
          ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧
            C.vertexAt k = T.center := by
        simpa [region, ht] using hx
      exact T.center_not_on_cycle (gap_on_cycle hx')
    · by_cases ht5 : t.val = 5
      · have hx1 : T.center ∈ (B 1).interior := by
          simpa [region, ht, ht5] using hx
        exact Set.disjoint_left.mp
          (Bridge.interiors_disjoint h10B) hx1 T.center_mem
      · by_cases ht6 : t.val = 6
        · have hx2 : T.center ∈ (B 2).interior := by
            simpa [region, ht, ht5, ht6] using hx
          exact Set.disjoint_left.mp
            (Bridge.interiors_disjoint h20B) hx2 T.center_mem
        · have he : T.center = a 4 := by
            simpa [region, ht, ht5, ht6] using hx
          exact T.center_not_on_cycle (he ▸ ha 4)

  have hc (i : Fin 6) : T.center ≠ a i := by
    intro h
    exact T.center_not_on_cycle (h.symm ▸ ha i)
  have h0R (j : Fin 3) : (0 : Fin 6) ≠ R j := by
    fin_cases j <;> decide
  have h2R (j : Fin 3) : (2 : Fin 6) ≠ R j := by
    fin_cases j <;> decide

  let b : Fin 3 ⊕ Fin 3 ↪ V :=
    { toFun := Sum.elim
        (Fin.cases T.center (Fin.cases (a 0) (fun _ => a 2)))
        (fun j => a (R j))
      inj' := by
        rintro (i | i) (j | j) h
        · fin_cases i <;> fin_cases j
          · rfl
          · change T.center = a 0 at h; exact (hc 0 h).elim
          · change T.center = a 2 at h; exact (hc 2 h).elim
          · change a 0 = T.center at h; exact (hc 0 h.symm).elim
          · rfl
          · change a 0 = a 2 at h
            exact (hne 0 2 (by decide) h).elim
          · change a 2 = T.center at h; exact (hc 2 h.symm).elim
          · change a 2 = a 0 at h
            exact (hne 2 0 (by decide) h).elim
          · rfl
        · fin_cases i
          · change T.center = a (R j) at h
            exact (hc (R j) h).elim
          · change a 0 = a (R j) at h
            exact (hne 0 (R j) (h0R j) h).elim
          · change a 2 = a (R j) at h
            exact (hne 2 (R j) (h2R j) h).elim
        · fin_cases j
          · change a (R i) = T.center at h
            exact (hc (R i) h.symm).elim
          · change a (R i) = a 0 at h
            exact (hne 0 (R i) (h0R i) h.symm).elim
          · change a (R i) = a 2 at h
            exact (hne 2 (R i) (h2R i) h.symm).elim
        · change a (R i) = a (R j) at h
          have hij : i = j := R.injective (a.injective h)
          subst j
          rfl }

  have hav (t : Fin 8) {x : V} (hx : region t x) :
      x ∉ Set.range b := by
    rintro ⟨k | k, hk⟩
    · fin_cases k
      · exact (hcenterRegion t hx) hk.symm
      · exact (hmark t hx 0 (by decide)) hk.symm
      · exact (hmark t hx 2 (by decide)) hk.symm
    · exact (hmark t hx (R k) (by fin_cases k <;> decide)) hk.symm

  have hTa (j : Fin 3) {x : V}
      (hx : x ∈ internalVertexSet (T.arm j)) :
      x ∉ Set.range b := by
    have hxI := T.mem_interior_of_mem_internalVertexSet_arm j hx
    rintro ⟨k | k, hk⟩
    · fin_cases k
      · exact hx.2.1 hk.symm
      · exact (B 0).interior_not_on_cycle hxI (hk ▸ ha 0)
      · exact (B 0).interior_not_on_cycle hxI (hk ▸ ha 2)
    · exact (B 0).interior_not_on_cycle hxI (hk ▸ ha (R k))

  have hqa (i : Fin 2) (j : Fin 3) {x : V}
      (hx : x ∈ internalVertexSet (q i j)) :
      x ∉ Set.range b := by
    obtain ⟨t, _, htx⟩ := hloc i j hx
    exact hav t htx

  have hTq (j : Fin 3) (i : Fin 2) (l : Fin 3) :
      Disjoint (internalVertexSet (T.arm j))
        (internalVertexSet (q i l)) := by
    apply Set.disjoint_left.mpr
    intro x hxT hxq
    obtain ⟨t, _, htx⟩ := hloc i l hxq
    exact hout t htx (T.support_mem j x hxT.1 hxT.2.2)

  have hqq (i k : Fin 2) (j l : Fin 3)
      (hne' : (i, j) ≠ (k, l)) :
      Disjoint (internalVertexSet (q i j))
        (internalVertexSet (q k l)) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨t, ht, htx⟩ := hloc i j hx
    obtain ⟨u, hu, hux⟩ := hloc k l hy
    have htu : t ≠ u := by
      intro he
      subst u
      exact Finset.disjoint_left.mp (hlabels i j k l hne') ht hu
    exact hdisj htu htx hux

  let p : ∀ i j : Fin 3,
      G.Walk (b (.inl i)) (b (.inr j)) :=
    Fin.cases T.arm
      (Fin.cases (q 0) (Fin.cases (q 1) (fun i => i.elim0)))

  refine ⟨Model.ofBipartitePaths b p ?_ ?_ ?_⟩
  · intro i j
    fin_cases i
    · exact T.arm_isPath j
    · exact hq 0 j
    · exact hq 1 j
  · intro i j x hx
    fin_cases i
    · exact hTa j hx
    · exact hqa 0 j hx
    · exact hqa 1 j hx
  · intro i j k l hne'
    fin_cases i <;> fin_cases k
    · exact Set.disjoint_left.mpr (fun x hx hy => hx.2.1
        (T.common_eq_center j l
          (fun h => hne' (by rw [h])) x hx.1 hy.1))
    · exact hTq j 0 l
    · exact hTq j 1 l
    · exact (hTq l 0 j).symm
    · exact hqq 0 0 j l (fun h => hne'
        (congrArg (fun t : Fin 2 × Fin 3 => (t.1.succ, t.2)) h))
    · exact hqq 0 1 j l (by
        intro h
        exact (show (0 : Fin 2) ≠ 1 by decide) (Prod.mk.inj h).1)
    · exact (hTq l 1 j).symm
    · exact hqq 1 0 j l (by
        intro h
        exact (show (1 : Fin 2) ≠ 0 by decide) (Prod.mk.inj h).1)
    · exact hqq 1 1 j l (fun h => hne'
        (congrArg (fun t : Fin 2 × Fin 3 => (t.1.succ, t.2)) h))

/-- The `E₂ S₀ S₁` residual sector always contains `K₃,₃`. -/
@[deprecated_arg hij _hij (since := "2026-12-07")]
theorem hasTopologicalMinor_K33_of_six_point_sector_2
    (D : Fin 3 ↪ C.Bridge)
    {i j k l r s : Fin C.walk.length}
    (_hij : i < j) (hjk : j < k) (hkl : k < l)
    (hi0 : C.vertexAt i ∈ (D 0).attachments)
    (hk0 : C.vertexAt k ∈ (D 0).attachments)
    (hj1 : C.vertexAt j ∈ (D 1).attachments)
    (hl1 : C.vertexAt l ∈ (D 1).attachments)
    (hk2 : C.vertexAt k ∈ (D 2).attachments)
    (hr2 : C.vertexAt r ∈ (D 2).attachments)
    (hs2 : C.vertexAt s ∈ (D 2).attachments)
    (hr : r < i ∨ l < r)
    (his : i < s) (hsj : s < j) :
    HasTopologicalMinor G K33 := by
  classical
  let e : Fin 3 ↪ Fin 3 := ⟨![2, 0, 1], by decide⟩
  rcases hr with hri | hlr
  · let w : Fin 6 → Fin C.walk.length := ![r, i, s, j, k, l]
    have hw : StrictMono w := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro t
      fin_cases t
      · exact hri
      · exact his
      · exact hsj
      · exact hjk
      · exact hkl
    let f : Fin 6 ↪o Fin C.walk.length := OrderEmbedding.ofStrictMono w hw
    apply C.hasTopologicalMinor_K33_of_six_point_tripod_024_14_35
      f (e.trans D)
    · intro t
      fin_cases t
      · simpa [f, w, e] using hr2
      · simpa [f, w, e] using hs2
      · simpa [f, w, e] using hk2
    · exact ⟨by simpa [f, w, e] using hi0,
        by simpa [f, w, e] using hk0⟩
    · exact ⟨by simpa [f, w, e] using hj1,
        by simpa [f, w, e] using hl1⟩
  · let w : Fin 6 → Fin C.walk.length := ![i, s, j, k, l, r]
    have hw : StrictMono w := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro t
      fin_cases t
      · exact his
      · exact hsj
      · exact hjk
      · exact hkl
      · exact hlr
    let f : Fin 6 ↪o Fin C.walk.length := OrderEmbedding.ofStrictMono w hw
    apply C.hasTopologicalMinor_K33_of_six_point_tripod_135_03_24
      f (e.trans D)
    · intro t
      fin_cases t
      · simpa [f, w, e] using hs2
      · simpa [f, w, e] using hk2
      · simpa [f, w, e] using hr2
    · exact ⟨by simpa [f, w, e] using hi0,
        by simpa [f, w, e] using hk0⟩
    · exact ⟨by simpa [f, w, e] using hj1,
        by simpa [f, w, e] using hl1⟩

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor

variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- Six ordered vertices with a tripod at 1,3,5 and routes 0--4, 2--5
contain a subdivision of `K₃,₃`. -/
theorem hasTopologicalMinor_K33_of_six_point_tripod_135_04_25
    (f : Fin 6 ↪o Fin C.walk.length) (B : Fin 3 ↪ C.Bridge)
    (hT : ∀ j : Fin 3,
      C.vertexAt (f (![1, 3, 5] j)) ∈ (B 0).attachments)
    (h04 : C.vertexAt (f 0) ∈ (B 1).attachments ∧
      C.vertexAt (f 4) ∈ (B 1).attachments)
    (h25 : C.vertexAt (f 2) ∈ (B 2).attachments ∧
      C.vertexAt (f 5) ∈ (B 2).attachments) :
    HasTopologicalMinor G K33 := by
  classical
  let a : Fin 6 ↪ V := f.toEmbedding.trans C.vertexAt
  let R : Fin 3 ↪ Fin 6 := ⟨![1, 3, 5], by decide⟩
  let L : Fin 2 ↪ Fin 6 := ⟨![0, 2], by decide⟩
  have ha (i : Fin 6) : a i ∈ C.vertices := C.vertexAt_mem (f i)
  have hne (i j : Fin 6) (h : i ≠ j) : a i ≠ a j :=
    a.injective.ne h

  obtain ⟨T⟩ := (B 0).exists_tripod (R.trans a) hT
  let P := (B 1).route h04.1 h04.2 (hne 0 4 (by decide))
  let Q := (B 2).route h25.1 h25.2 (hne 2 5 (by decide))
  let A01 := C.forwardArc (f 0) (f 1) (f.monotone (by decide))
  let A12 := C.forwardArc (f 1) (f 2) (f.monotone (by decide))
  let A23 := C.forwardArc (f 2) (f 3) (f.monotone (by decide))
  let A34 := C.forwardArc (f 3) (f 4) (f.monotone (by decide))
  let A50 := C.wrapArc (f 5) (f 0)

  have hPAmeet {x : V}
      (hxP : x ∈ P.walk.support) (hxA : x ∈ A34.reverse.support) :
      x = a 4 := by
    have hxA' : x ∈ A34.support := by
      simpa only [Walk.support_reverse, List.mem_reverse] using hxA
    have hxC : x ∈ C.vertices := by
      obtain ⟨t, _, _, ht⟩ := C.mem_forwardArc_support _ hxA'
      exact ht ▸ C.vertexAt_mem t
    rcases (P.on_cycle_iff_endpoint hxP).mp hxC with h | h
    · subst x
      obtain ⟨t, h3t, _, ht⟩ := C.mem_forwardArc_support _ hxA'
      have ht0 : t = f 0 := by
        apply C.vertexAt.injective
        simpa [a] using ht
      subst t
      exact (not_le_of_gt
        (f.strictMono (show (0 : Fin 6) < 3 by decide)) h3t).elim
    · exact h

  have hPA : (P.walk.append A34.reverse).IsPath := by
    apply P.isPath.append_of_common_eq
      (C.forwardArc_isPath (f 3) (f 4)
        (f.monotone (by decide))).reverse
    intro x hxP hxA
    exact hPAmeet hxP hxA

  let g : Fin 5 ↪ Fin 6 := ⟨![0, 1, 2, 3, 5], by decide⟩
  let region (t : Fin 8) (x : V) : Prop :=
    if ht : t.val < 5 then
      ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧ C.vertexAt k = x
    else if t.val = 5 then x ∈ (B 1).interior
    else if t.val = 6 then x ∈ (B 2).interior
    else x = a 4

  have gap_on_cycle {s : Fin 6} {x : V}
      (hx : ∃ k, C.Gap f s k ∧ C.vertexAt k = x) :
      x ∈ C.vertices := by
    obtain ⟨k, _, rfl⟩ := hx
    exact C.vertexAt_mem k

  have gap_avoids {s : Fin 6} {x : V}
      (hx : ∃ k, C.Gap f s k ∧ C.vertexAt k = x)
      (j : Fin 6) : x ≠ a j := by
    rintro rfl
    obtain ⟨k, hk, he⟩ := hx
    apply C.gap_avoids_marked f s j hk
    apply C.vertexAt.injective
    simpa [a] using he

  have h12B : B 1 ≠ B 2 :=
    fun h => (show (1 : Fin 3) ≠ 2 by decide) (B.injective h)
  have h10B : B 1 ≠ B 0 :=
    fun h => (show (1 : Fin 3) ≠ 0 by decide) (B.injective h)
  have h20B : B 2 ≠ B 0 :=
    fun h => (show (2 : Fin 3) ≠ 0 by decide) (B.injective h)

  have hdisj {t u : Fin 8} (htu : t ≠ u) {x : V}
      (htx : region t x) (hux : region u x) : False := by
    by_cases ht : t.val < 5
    · have htx' :
          ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧ C.vertexAt k = x := by
        simpa [region, ht] using htx
      by_cases hu : u.val < 5
      · have hux' :
            ∃ k, C.Gap f (g ⟨u.val, hu⟩) k ∧ C.vertexAt k = x := by
          simpa [region, hu] using hux
        obtain ⟨k, hk, hkx⟩ := htx'
        obtain ⟨l, hl, hlx⟩ := hux'
        have hkl : k = l := C.vertexAt.injective (hkx.trans hlx.symm)
        subst l
        have hgu : g ⟨t.val, ht⟩ ≠ g ⟨u.val, hu⟩ := by
          intro he
          have hv : t.val = u.val := by
            simpa using congrArg Fin.val (g.injective he)
          exact htu (Fin.ext hv)
        exact C.gap_disjoint f hgu hk hl
      · by_cases hu5 : u.val = 5
        · have huI : x ∈ (B 1).interior := by
            simpa [region, hu, hu5] using hux
          exact (B 1).interior_not_on_cycle huI (gap_on_cycle htx')
        · by_cases hu6 : u.val = 6
          · have huI : x ∈ (B 2).interior := by
              simpa [region, hu, hu5, hu6] using hux
            exact (B 2).interior_not_on_cycle huI (gap_on_cycle htx')
          · have hux' : x = a 4 := by
              simpa [region, hu, hu5, hu6] using hux
            exact (gap_avoids htx' 4) hux'
    · by_cases hu : u.val < 5
      · have hux' :
            ∃ k, C.Gap f (g ⟨u.val, hu⟩) k ∧ C.vertexAt k = x := by
          simpa [region, hu] using hux
        by_cases ht5 : t.val = 5
        · have htI : x ∈ (B 1).interior := by
            simpa [region, ht, ht5] using htx
          exact (B 1).interior_not_on_cycle htI (gap_on_cycle hux')
        · by_cases ht6 : t.val = 6
          · have htI : x ∈ (B 2).interior := by
              simpa [region, ht, ht5, ht6] using htx
            exact (B 2).interior_not_on_cycle htI (gap_on_cycle hux')
          · have htx' : x = a 4 := by
              simpa [region, ht, ht5, ht6] using htx
            exact (gap_avoids hux' 4) htx'
      · by_cases ht5 : t.val = 5
        · have htI : x ∈ (B 1).interior := by
            simpa [region, ht, ht5] using htx
          by_cases hu5 : u.val = 5
          · exact htu (Fin.ext (ht5.trans hu5.symm))
          · by_cases hu6 : u.val = 6
            · have huI : x ∈ (B 2).interior := by
                simpa [region, hu, hu5, hu6] using hux
              exact Set.disjoint_left.mp
                (Bridge.interiors_disjoint h12B) htI huI
            · have hux' : x = a 4 := by
                simpa [region, hu, hu5, hu6] using hux
              exact (B 1).interior_not_on_cycle htI
                (hux'.symm ▸ ha 4)
        · by_cases ht6 : t.val = 6
          · have htI : x ∈ (B 2).interior := by
              simpa [region, ht, ht5, ht6] using htx
            by_cases hu5 : u.val = 5
            · have huI : x ∈ (B 1).interior := by
                simpa [region, hu, hu5] using hux
              exact Set.disjoint_left.mp
                (Bridge.interiors_disjoint h12B).symm htI huI
            · by_cases hu6 : u.val = 6
              · exact htu (Fin.ext (ht6.trans hu6.symm))
              · have hux' : x = a 4 := by
                  simpa [region, hu, hu5, hu6] using hux
                exact (B 2).interior_not_on_cycle htI
                  (hux'.symm ▸ ha 4)
          · have htx' : x = a 4 := by
              simpa [region, ht, ht5, ht6] using htx
            by_cases hu5 : u.val = 5
            · have huI : x ∈ (B 1).interior := by
                simpa [region, hu, hu5] using hux
              exact (B 1).interior_not_on_cycle huI
                (htx'.symm ▸ ha 4)
            · by_cases hu6 : u.val = 6
              · have huI : x ∈ (B 2).interior := by
                  simpa [region, hu, hu5, hu6] using hux
                exact (B 2).interior_not_on_cycle huI
                  (htx'.symm ▸ ha 4)
              · have ht7 : t.val = 7 := by
                  have := t.isLt
                  omega
                have hu7 : u.val = 7 := by
                  have := u.isLt
                  omega
                exact htu (Fin.ext (ht7.trans hu7.symm))

  have hout (t : Fin 8) {x : V} (hx : region t x) :
      x ∉ (B 0).interior := by
    intro hx0
    by_cases ht : t.val < 5
    · have hx' :
          ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧ C.vertexAt k = x := by
        simpa [region, ht] using hx
      exact (B 0).interior_not_on_cycle hx0 (gap_on_cycle hx')
    · by_cases ht5 : t.val = 5
      · have hx1 : x ∈ (B 1).interior := by
          simpa [region, ht, ht5] using hx
        exact Set.disjoint_left.mp
          (Bridge.interiors_disjoint h10B) hx1 hx0
      · by_cases ht6 : t.val = 6
        · have hx2 : x ∈ (B 2).interior := by
            simpa [region, ht, ht5, ht6] using hx
          exact Set.disjoint_left.mp
            (Bridge.interiors_disjoint h20B) hx2 hx0
        · have he : x = a 4 := by
            simpa [region, ht, ht5, ht6] using hx
          exact (B 0).interior_not_on_cycle hx0 (he.symm ▸ ha 4)

  /- The six non-tripod paths form the remaining two rows of K₃,₃. -/
  let q : ∀ i : Fin 2, ∀ j : Fin 3,
      G.Walk (a (L i)) (a (R j)) :=
    Fin.cases
      (Fin.cases A01
        (Fin.cases (P.walk.append A34.reverse)
          (Fin.cases A50.reverse (fun j => j.elim0))))
      (Fin.cases
        (Fin.cases A12.reverse
          (Fin.cases A23
            (Fin.cases Q.walk (fun j => j.elim0))))
        (fun i => i.elim0))

  let labels : Fin 2 → Fin 3 → Finset (Fin 8) :=
    ![![{0}, {3, 5, 7}, {4}], ![{1}, {2}, {6}]]

  have hlabels : ∀ i j k l, (i, j) ≠ (k, l) →
      Disjoint (labels i j) (labels k l) := by decide

  have hq (i : Fin 2) (j : Fin 3) : (q i j).IsPath := by
    fin_cases i <;> fin_cases j
    · exact C.forwardArc_isPath (f 0) (f 1)
        (f.monotone (by decide))
    · exact hPA
    · exact (C.wrapArc_isPath
        (f.strictMono (show (0 : Fin 6) < 5 by decide))).reverse
    · exact (C.forwardArc_isPath (f 1) (f 2)
        (f.monotone (by decide))).reverse
    · exact C.forwardArc_isPath (f 2) (f 3)
        (f.monotone (by decide))
    · exact Q.isPath

  have hloc (i : Fin 2) (j : Fin 3) {x : V}
      (hx : x ∈ internalVertexSet (q i j)) :
      ∃ t ∈ labels i j, region t x := by
    fin_cases i <;> fin_cases j

    · change x ∈ internalVertexSet A01 at hx
      obtain ⟨k, h0k, hk1, hk⟩ := C.internal_forwardArc _ hx
      refine ⟨0, by simp [labels], ?_⟩
      simpa [region, g, Gap] using
        (show ∃ t, C.Gap f 0 t ∧ C.vertexAt t = x from
          ⟨k, ⟨h0k, hk1⟩, hk⟩)

    · change x ∈ internalVertexSet (P.walk.append A34.reverse) at hx
      rcases (Walk.mem_support_append_iff _ _).mp hx.1 with hxP | hxA
      · by_cases hx0 : x = a 0
        · exact (hx.2.1 hx0).elim
        by_cases hx4 : x = a 4
        · exact ⟨7, by simp [labels], by simpa [region] using hx4⟩
        refine ⟨5, by simp [labels], ?_⟩
        simpa [region] using P.internal_mem x hxP hx0 hx4
      · by_cases hx4 : x = a 4
        · exact ⟨7, by simp [labels], by simpa [region] using hx4⟩
        by_cases hx3 : x = a 3
        · exact (hx.2.2 hx3).elim
        have hxA' : x ∈ A34.support := by
          simpa only [Walk.support_reverse, List.mem_reverse] using hxA
        have hxAI : x ∈ internalVertexSet A34 :=
          ⟨hxA', hx3, hx4⟩
        obtain ⟨k, h3k, hk4, hk⟩ := C.internal_forwardArc _ hxAI
        refine ⟨3, by simp [labels], ?_⟩
        simpa [region, g, Gap] using
          (show ∃ t, C.Gap f 3 t ∧ C.vertexAt t = x from
            ⟨k, ⟨h3k, hk4⟩, hk⟩)

    · change x ∈ internalVertexSet A50.reverse at hx
      rw [internalVertexSet_reverse] at hx
      obtain ⟨k, hk, he⟩ := C.internal_wrapArc hx
      refine ⟨4, by simp [labels], ?_⟩
      simpa [region, g, Gap] using
        (show ∃ t, C.Gap f 5 t ∧ C.vertexAt t = x from
          ⟨k, hk, he⟩)

    · change x ∈ internalVertexSet A12.reverse at hx
      rw [internalVertexSet_reverse] at hx
      obtain ⟨k, h1k, hk2, hk⟩ := C.internal_forwardArc _ hx
      refine ⟨1, by simp [labels], ?_⟩
      simpa [region, g, Gap] using
        (show ∃ t, C.Gap f 1 t ∧ C.vertexAt t = x from
          ⟨k, ⟨h1k, hk2⟩, hk⟩)

    · change x ∈ internalVertexSet A23 at hx
      obtain ⟨k, h2k, hk3, hk⟩ := C.internal_forwardArc _ hx
      refine ⟨2, by simp [labels], ?_⟩
      simpa [region, g, Gap] using
        (show ∃ t, C.Gap f 2 t ∧ C.vertexAt t = x from
          ⟨k, ⟨h2k, hk3⟩, hk⟩)

    · change x ∈ internalVertexSet Q.walk at hx
      refine ⟨6, by simp [labels], ?_⟩
      simpa [region] using Q.internal_mem x hx.1 hx.2.1 hx.2.2

  have hmark (t : Fin 8) {x : V} (hx : region t x)
      (j : Fin 6) (hj : j ≠ 4) : x ≠ a j := by
    intro he
    subst x
    by_cases ht : t.val < 5
    · have hx' :
          ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧ C.vertexAt k = a j := by
        simpa [region, ht] using hx
      exact gap_avoids hx' j rfl
    · by_cases ht5 : t.val = 5
      · have hx1 : a j ∈ (B 1).interior := by
          simpa [region, ht, ht5] using hx
        exact (B 1).interior_not_on_cycle hx1 (ha j)
      · by_cases ht6 : t.val = 6
        · have hx2 : a j ∈ (B 2).interior := by
            simpa [region, ht, ht5, ht6] using hx
          exact (B 2).interior_not_on_cycle hx2 (ha j)
        · have he : a j = a 4 := by
            simpa [region, ht, ht5, ht6] using hx
          exact hj (a.injective he)

  have hcenterRegion (t : Fin 8) {x : V} (hx : region t x) :
      x ≠ T.center := by
    intro he
    subst x
    by_cases ht : t.val < 5
    · have hx' :
          ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧
            C.vertexAt k = T.center := by
        simpa [region, ht] using hx
      exact T.center_not_on_cycle (gap_on_cycle hx')
    · by_cases ht5 : t.val = 5
      · have hx1 : T.center ∈ (B 1).interior := by
          simpa [region, ht, ht5] using hx
        exact Set.disjoint_left.mp
          (Bridge.interiors_disjoint h10B) hx1 T.center_mem
      · by_cases ht6 : t.val = 6
        · have hx2 : T.center ∈ (B 2).interior := by
            simpa [region, ht, ht5, ht6] using hx
          exact Set.disjoint_left.mp
            (Bridge.interiors_disjoint h20B) hx2 T.center_mem
        · have he : T.center = a 4 := by
            simpa [region, ht, ht5, ht6] using hx
          exact T.center_not_on_cycle (he ▸ ha 4)

  have hc (i : Fin 6) : T.center ≠ a i := by
    intro h
    exact T.center_not_on_cycle (h.symm ▸ ha i)

  have h0R (j : Fin 3) : (0 : Fin 6) ≠ R j := by
    fin_cases j <;> decide

  have h2R (j : Fin 3) : (2 : Fin 6) ≠ R j := by
    fin_cases j <;> decide

  let b : Fin 3 ⊕ Fin 3 ↪ V :=
    { toFun := Sum.elim
        (Fin.cases T.center (Fin.cases (a 0) (fun _ => a 2)))
        (fun j => a (R j))
      inj' := by
        rintro (i | i) (j | j) h
        · fin_cases i <;> fin_cases j
          · rfl
          · change T.center = a 0 at h
            exact (hc 0 h).elim
          · change T.center = a 2 at h
            exact (hc 2 h).elim
          · change a 0 = T.center at h
            exact (hc 0 h.symm).elim
          · rfl
          · change a 0 = a 2 at h
            exact (hne 0 2 (by decide) h).elim
          · change a 2 = T.center at h
            exact (hc 2 h.symm).elim
          · change a 2 = a 0 at h
            exact (hne 2 0 (by decide) h).elim
          · rfl
        · fin_cases i
          · change T.center = a (R j) at h
            exact (hc (R j) h).elim
          · change a 0 = a (R j) at h
            exact (hne 0 (R j) (h0R j) h).elim
          · change a 2 = a (R j) at h
            exact (hne 2 (R j) (h2R j) h).elim
        · fin_cases j
          · change a (R i) = T.center at h
            exact (hc (R i) h.symm).elim
          · change a (R i) = a 0 at h
            exact (hne 0 (R i) (h0R i) h.symm).elim
          · change a (R i) = a 2 at h
            exact (hne 2 (R i) (h2R i) h.symm).elim
        · change a (R i) = a (R j) at h
          have hij : i = j := R.injective (a.injective h)
          subst j
          rfl }

  have hav (t : Fin 8) {x : V} (hx : region t x) :
      x ∉ Set.range b := by
    rintro ⟨k | k, hk⟩
    · fin_cases k
      · exact (hcenterRegion t hx) hk.symm
      · exact (hmark t hx 0 (by decide)) hk.symm
      · exact (hmark t hx 2 (by decide)) hk.symm
    · exact (hmark t hx (R k) (by fin_cases k <;> decide)) hk.symm

  have hTa (j : Fin 3) {x : V}
      (hx : x ∈ internalVertexSet (T.arm j)) :
      x ∉ Set.range b := by
    have hxI := T.mem_interior_of_mem_internalVertexSet_arm j hx
    rintro ⟨k | k, hk⟩
    · fin_cases k
      · exact hx.2.1 hk.symm
      · exact (B 0).interior_not_on_cycle hxI (hk ▸ ha 0)
      · exact (B 0).interior_not_on_cycle hxI (hk ▸ ha 2)
    · exact (B 0).interior_not_on_cycle hxI (hk ▸ ha (R k))

  have hqa (i : Fin 2) (j : Fin 3) {x : V}
      (hx : x ∈ internalVertexSet (q i j)) :
      x ∉ Set.range b := by
    obtain ⟨t, _, htx⟩ := hloc i j hx
    exact hav t htx

  have hTq (j : Fin 3) (i : Fin 2) (l : Fin 3) :
      Disjoint (internalVertexSet (T.arm j))
        (internalVertexSet (q i l)) := by
    apply Set.disjoint_left.mpr
    intro x hxT hxq
    obtain ⟨t, _, htx⟩ := hloc i l hxq
    exact hout t htx (T.support_mem j x hxT.1 hxT.2.2)

  have hqq (i k : Fin 2) (j l : Fin 3)
      (hne' : (i, j) ≠ (k, l)) :
      Disjoint (internalVertexSet (q i j))
        (internalVertexSet (q k l)) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨t, ht, htx⟩ := hloc i j hx
    obtain ⟨u, hu, hux⟩ := hloc k l hy
    have htu : t ≠ u := by
      intro he
      subst u
      exact Finset.disjoint_left.mp
        (hlabels i j k l hne') ht hu
    exact hdisj htu htx hux

  let p : ∀ i j : Fin 3,
      G.Walk (b (.inl i)) (b (.inr j)) :=
    Fin.cases T.arm
      (Fin.cases (q 0) (Fin.cases (q 1) (fun i => i.elim0)))

  refine ⟨Model.ofBipartitePaths b p ?_ ?_ ?_⟩
  · intro i j
    fin_cases i
    · exact T.arm_isPath j
    · exact hq 0 j
    · exact hq 1 j

  · intro i j x hx
    fin_cases i
    · exact hTa j hx
    · exact hqa 0 j hx
    · exact hqa 1 j hx

  · intro i j k l hne'
    fin_cases i <;> fin_cases k
    · exact Set.disjoint_left.mpr (fun x hx hy => hx.2.1
        (T.common_eq_center j l
          (fun h => hne' (by rw [h])) x hx.1 hy.1))
    · exact hTq j 0 l
    · exact hTq j 1 l
    · exact (hTq l 0 j).symm
    · exact hqq 0 0 j l (fun h => hne'
        (congrArg (fun t : Fin 2 × Fin 3 => (t.1.succ, t.2)) h))
    · exact hqq 0 1 j l (by
        intro h
        exact (show (0 : Fin 2) ≠ 1 by decide) (Prod.mk.inj h).1)
    · exact (hTq l 1 j).symm
    · exact hqq 1 0 j l (by
        intro h
        exact (show (1 : Fin 2) ≠ 0 by decide) (Prod.mk.inj h).1)
    · exact hqq 1 1 j l (fun h => hne'
        (congrArg (fun t : Fin 2 × Fin 3 => (t.1.succ, t.2)) h))

/-- The final `E₃ S₁ S₂` residual sector contains `K₃,₃`. -/
theorem hasTopologicalMinor_K33_of_six_point_sector_3
    (D : Fin 3 ↪ C.Bridge)
    {i j k l r s : Fin C.walk.length}
    (hir : i < r) (hrj : r < j)
    (hjs : j < s) (hsk : s < k) (hkl : k < l)
    (hi0 : C.vertexAt i ∈ (D 0).attachments)
    (hk0 : C.vertexAt k ∈ (D 0).attachments)
    (hj1 : C.vertexAt j ∈ (D 1).attachments)
    (hl1 : C.vertexAt l ∈ (D 1).attachments)
    (hl2 : C.vertexAt l ∈ (D 2).attachments)
    (hr2 : C.vertexAt r ∈ (D 2).attachments)
    (hs2 : C.vertexAt s ∈ (D 2).attachments) :
    HasTopologicalMinor G K33 := by
  classical
  let w : Fin 6 → Fin C.walk.length := ![i, r, j, s, k, l]
  have hw : StrictMono w := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro t
    fin_cases t
    · exact hir
    · exact hrj
    · exact hjs
    · exact hsk
    · exact hkl
  let f : Fin 6 ↪o Fin C.walk.length :=
    OrderEmbedding.ofStrictMono w hw
  let e : Fin 3 ↪ Fin 3 := ⟨![2, 0, 1], by decide⟩

  apply C.hasTopologicalMinor_K33_of_six_point_tripod_135_04_25
    f (e.trans D)
  · intro t
    fin_cases t
    · simpa [f, w, e] using hr2
    · simpa [f, w, e] using hs2
    · simpa [f, w, e] using hl2
  · exact ⟨by simpa [f, w, e] using hi0,
      by simpa [f, w, e] using hk0⟩
  · exact ⟨by simpa [f, w, e] using hj1,
      by simpa [f, w, e] using hl1⟩

/-- Every triangle of pairwise alternating bridges contains a subdivision
of `K₅` or `K₃,₃`. This closes the overlapping case as well as the
pairwise-disjoint case. -/
theorem hasTopologicalMinor_K5_or_K33_of_all_alternating_triangle
    (B : Fin 3 ↪ C.Bridge)
    (hAlt : ∀ i j, i ≠ j →
      C.Alternates (B i).attachments (B j).attachments) :
    HasTopologicalMinor G K5 ∨ HasTopologicalMinor G K33 := by
  classical

  rcases
      C.obstruction_or_noninterleaving_overlap_of_all_alternating_triangle
        B hAlt with
    hObs | ⟨hOverlap, h0, h1, h2⟩
  · exact hObs

  rcases
      C.hasTopologicalMinor_K33_or_six_point_sector_of_noninterleaving_overlap
        B hAlt hOverlap h0 h1 h2 with
    hK33 |
      ⟨D, i, j, k, l, hij, hjk, hkl,
        hi0, hk0, hj1, hl1, hSector⟩
  · exact Or.inr hK33

  rcases hSector with hS0 | hS1 | hS2 | hS3

  · obtain ⟨r, s, hi2, hr2, hjr, hrk, hs2, hks, hsl⟩ := hS0
    exact Or.inr
      (C.hasTopologicalMinor_K33_of_six_point_sector_0
        D hij hjr hrk hks hsl
        hi0 hk0 hj1 hl1 hi2 hr2 hs2)

  · obtain ⟨r, s, hj2, hr2, hkr, hrl, hs2, hs⟩ := hS1
    exact Or.inr
      (C.hasTopologicalMinor_K33_of_six_point_sector_1
        D hij hjk hkr hrl
        hi0 hk0 hj1 hl1 hj2 hr2 hs2 hs)

  · obtain ⟨r, s, hk2, hr2, hrange, hs2, his, hsj⟩ := hS2
    exact Or.inr
      (C.hasTopologicalMinor_K33_of_six_point_sector_2
        D hij hjk hkl
        hi0 hk0 hj1 hl1 hk2 hr2 hs2 hrange his hsj)

  · obtain ⟨r, s, hl2, hr2, hir, hrj, hs2, hjs, hsk⟩ := hS3
    exact Or.inr
      (C.hasTopologicalMinor_K33_of_six_point_sector_3
        D hir hrj hjs hsk hkl
        hi0 hk0 hj1 hl1 hl2 hr2 hs2)

/-- Every conflict triangle contains a subdivision of `K₅` or `K₃,₃`. -/
theorem hasTopologicalMinor_K5_or_K33_of_conflict_triangle
    (B : Fin 3 ↪ C.Bridge)
    (hconf : ∀ i j, i ≠ j → (B i).Conflicts (B j)) :
    HasTopologicalMinor G K5 ∨ HasTopologicalMinor G K33 := by
  classical
  by_cases hAlt :
      ∀ i j, i ≠ j →
        C.Alternates (B i).attachments (B j).attachments
  · exact C.hasTopologicalMinor_K5_or_K33_of_all_alternating_triangle
      B hAlt
  · exact Or.inr
      (C.hasTopologicalMinor_K33_of_conflict_triangle_not_all_alternates
        B hconf hAlt)

end GraphFormalization.CycleBridge.Cycle


namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor

variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- The ten-distinct-endpoint realization of a five-cycle of crossing
bridge routes contains a subdivision of `K₃,₃`.

The cyclic endpoint word is

  0, 1, 4, 0, 3, 4, 2, 3, 1, 2,

so the five bridge routes are 0--3, 1--8, 6--9, 4--7, 2--5.
Their crossing graph is the five-cycle
0--1--2--3--4--0. -/
theorem hasTopologicalMinor_K33_of_ten_point_C5
    (f : Fin 10 ↪o Fin C.walk.length)
    (B : Fin 5 ↪ C.Bridge)
    (h03 : C.vertexAt (f 0) ∈ (B 0).attachments ∧
      C.vertexAt (f 3) ∈ (B 0).attachments)
    (h18 : C.vertexAt (f 1) ∈ (B 1).attachments ∧
      C.vertexAt (f 8) ∈ (B 1).attachments)
    (h69 : C.vertexAt (f 6) ∈ (B 2).attachments ∧
      C.vertexAt (f 9) ∈ (B 2).attachments)
    (h47 : C.vertexAt (f 4) ∈ (B 3).attachments ∧
      C.vertexAt (f 7) ∈ (B 3).attachments)
    (h25 : C.vertexAt (f 2) ∈ (B 4).attachments ∧
      C.vertexAt (f 5) ∈ (B 4).attachments) :
    HasTopologicalMinor G K33 := by
  classical

  let a : Fin 10 ↪ V := f.toEmbedding.trans C.vertexAt
  have ha (i : Fin 10) : a i ∈ C.vertices :=
    C.vertexAt_mem (f i)
  have hne (i j : Fin 10) (h : i ≠ j) : a i ≠ a j :=
    a.injective.ne h

  let P0 := (B 0).route h03.1 h03.2 (hne 0 3 (by decide))
  let P1 := (B 1).route h18.1 h18.2 (hne 1 8 (by decide))
  let P2 := (B 2).route h69.1 h69.2 (hne 6 9 (by decide))
  let P3 := (B 3).route h47.1 h47.2 (hne 4 7 (by decide))
  let P4 := (B 4).route h25.1 h25.2 (hne 2 5 (by decide))

  let A01 := C.forwardArc (f 0) (f 1) (f.monotone (by decide))
  let A12 := C.forwardArc (f 1) (f 2) (f.monotone (by decide))
  let A23 := C.forwardArc (f 2) (f 3) (f.monotone (by decide))
  let A34 := C.forwardArc (f 3) (f 4) (f.monotone (by decide))
  let A45 := C.forwardArc (f 4) (f 5) (f.monotone (by decide))
  let A56 := C.forwardArc (f 5) (f 6) (f.monotone (by decide))
  let A78 := C.forwardArc (f 7) (f 8) (f.monotone (by decide))
  let A90 := C.wrapArc (f 9) (f 0)

  /- The path through bridge 2 joins branch vertices 0 and 5:
       0 --cycle--> 9 --P₂--> 6 --cycle--> 5. -/
  have hA90P2 {x : V}
      (hxA : x ∈ A90.reverse.support)
      (hxP : x ∈ P2.walk.reverse.support) :
      x = a 9 := by
    have hxA' : x ∈ A90.support := by
      simpa only [Walk.support_reverse, List.mem_reverse] using hxA
    have hxP' : x ∈ P2.walk.support := by
      simpa only [Walk.support_reverse, List.mem_reverse] using hxP
    have hxC : x ∈ C.vertices := by
      obtain ⟨t, _, ht⟩ := C.mem_wrapArc_support hxA'
      exact ht ▸ C.vertexAt_mem t
    rcases (P2.on_cycle_iff_endpoint hxP').mp hxC with h6 | h9
    · subst x
      obtain ⟨t, ht, he⟩ := C.mem_wrapArc_support hxA'
      have ht6 : t = f 6 := by
        apply C.vertexAt.injective
        simpa [a] using he
      subst t
      rcases ht with ht | ht
      · exact (not_le_of_gt
          (f.strictMono (show (6 : Fin 10) < 9 by decide)) ht).elim
      · exact (not_le_of_gt
          (f.strictMono (show (0 : Fin 10) < 6 by decide)) ht).elim
    · exact h9

  let U1 := A90.reverse.append P2.walk.reverse

  have hU1 : U1.IsPath := by
    apply
      (C.wrapArc_isPath
        (f.strictMono (show (0 : Fin 10) < 9 by decide))).reverse
        |>.append_of_common_eq P2.isPath.reverse
    intro x hxA hxP
    exact hA90P2 hxA hxP

  have hU1A56 {x : V}
      (hxU : x ∈ U1.support)
      (hxA : x ∈ A56.reverse.support) :
      x = a 6 := by
    have hxA' : x ∈ A56.support := by
      simpa only [Walk.support_reverse, List.mem_reverse] using hxA
    rcases (Walk.mem_support_append_iff _ _).mp hxU with hx90 | hxP2
    · have hx90' : x ∈ A90.support := by
        simpa only [Walk.support_reverse, List.mem_reverse] using hx90
      obtain ⟨s, hs, hse⟩ := C.mem_wrapArc_support hx90'
      obtain ⟨t, h5t, ht6, hte⟩ :=
        C.mem_forwardArc_support _ hxA'
      have hst : s = t :=
        C.vertexAt.injective (hse.trans hte.symm)
      subst t
      rcases hs with hs | hs
      · exact (not_le_of_gt
          (lt_of_le_of_lt ht6
            (f.strictMono (show (6 : Fin 10) < 9 by decide))) hs).elim
      · exact (not_le_of_gt
          (lt_of_lt_of_le
            (f.strictMono (show (0 : Fin 10) < 5 by decide)) h5t) hs).elim
    · have hxP2' : x ∈ P2.walk.support := by
        simpa only [Walk.support_reverse, List.mem_reverse] using hxP2
      have hxC : x ∈ C.vertices := by
        obtain ⟨t, _, _, he⟩ := C.mem_forwardArc_support _ hxA'
        exact he ▸ C.vertexAt_mem t
      rcases (P2.on_cycle_iff_endpoint hxP2').mp hxC with h6 | h9
      · exact h6
      · subst x
        obtain ⟨t, _, ht6, he⟩ :=
          C.mem_forwardArc_support _ hxA'
        have ht9 : t = f 9 := by
          apply C.vertexAt.injective
          simpa [a] using he
        subst t
        exact (not_le_of_gt
          (f.strictMono (show (6 : Fin 10) < 9 by decide)) ht6).elim

  let U := U1.append A56.reverse

  have hU : U.IsPath := by
    apply hU1.append_of_common_eq
      (C.forwardArc_isPath (f 5) (f 6)
        (f.monotone (by decide))).reverse
    intro x hxU hxA
    exact hU1A56 hxU hxA

  /- The other long path joins branch vertices 1 and 4:
       1 --P₁--> 8 --cycle--> 7 --P₃--> 4. -/
  have hP1A78 {x : V}
      (hxP : x ∈ P1.walk.support)
      (hxA : x ∈ A78.reverse.support) :
      x = a 8 := by
    have hxA' : x ∈ A78.support := by
      simpa only [Walk.support_reverse, List.mem_reverse] using hxA
    have hxC : x ∈ C.vertices := by
      obtain ⟨t, _, _, he⟩ := C.mem_forwardArc_support _ hxA'
      exact he ▸ C.vertexAt_mem t
    rcases (P1.on_cycle_iff_endpoint hxP).mp hxC with h1 | h8
    · subst x
      obtain ⟨t, h7t, _, he⟩ :=
        C.mem_forwardArc_support _ hxA'
      have ht1 : t = f 1 := by
        apply C.vertexAt.injective
        simpa [a] using he
      subst t
      exact (not_le_of_gt
        (f.strictMono (show (1 : Fin 10) < 7 by decide)) h7t).elim
    · exact h8

  let V1 := P1.walk.append A78.reverse

  have hV1 : V1.IsPath := by
    apply P1.isPath.append_of_common_eq
      (C.forwardArc_isPath (f 7) (f 8)
        (f.monotone (by decide))).reverse
    intro x hxP hxA
    exact hP1A78 hxP hxA

  have h13B : B 1 ≠ B 3 :=
    fun h => (show (1 : Fin 5) ≠ 3 by decide) (B.injective h)

  have hP1P3 {x : V}
      (hx1 : x ∈ P1.walk.support)
      (hx3 : x ∈ P3.walk.support) :
      False := by
    by_cases hxC : x ∈ C.vertices
    · rcases (P1.on_cycle_iff_endpoint hx1).mp hxC with h1 | h8
      <;> rcases (P3.on_cycle_iff_endpoint hx3).mp hxC with h4 | h7
      · apply hne 1 4 (by decide)
        simpa [a] using h1.symm.trans h4
      · apply hne 1 7 (by decide)
        simpa [a] using h1.symm.trans h7
      · apply hne 8 4 (by decide)
        simpa [a] using h8.symm.trans h4
      · apply hne 8 7 (by decide)
        simpa [a] using h8.symm.trans h7
    · have hx1I : x ∈ (B 1).interior :=
        P1.internal_mem x hx1
          (fun h => hxC (h.symm ▸ ha 1))
          (fun h => hxC (h.symm ▸ ha 8))
      have hx3I : x ∈ (B 3).interior :=
        P3.internal_mem x hx3
          (fun h => hxC (h.symm ▸ ha 4))
          (fun h => hxC (h.symm ▸ ha 7))
      exact Set.disjoint_left.mp
        (Bridge.interiors_disjoint h13B) hx1I hx3I

  have hV1P3 {x : V}
      (hxV : x ∈ V1.support)
      (hxP : x ∈ P3.walk.reverse.support) :
      x = a 7 := by
    have hxP' : x ∈ P3.walk.support := by
      simpa only [Walk.support_reverse, List.mem_reverse] using hxP
    rcases (Walk.mem_support_append_iff _ _).mp hxV with hx1 | hx78
    · exact (hP1P3 hx1 hxP').elim
    · have hx78' : x ∈ A78.support := by
        simpa only [Walk.support_reverse, List.mem_reverse] using hx78
      have hxC : x ∈ C.vertices := by
        obtain ⟨t, _, _, he⟩ :=
          C.mem_forwardArc_support _ hx78'
        exact he ▸ C.vertexAt_mem t
      rcases (P3.on_cycle_iff_endpoint hxP').mp hxC with h4 | h7
      · subst x
        obtain ⟨t, h7t, _, he⟩ :=
          C.mem_forwardArc_support _ hx78'
        have ht4 : t = f 4 := by
          apply C.vertexAt.injective
          simpa [a] using he
        subst t
        exact (not_le_of_gt
          (f.strictMono (show (4 : Fin 10) < 7 by decide)) h7t).elim
      · exact h7

  let Vp := V1.append P3.walk.reverse

  have hV : Vp.IsPath := by
    apply hV1.append_of_common_eq P3.isPath.reverse
    intro x hxV hxP
    exact hV1P3 hxV hxP

  /- The nine K₃,₃ paths use eight cycle gaps, five bridge interiors,
  and the four joining vertices 9,6,8,7. -/
  let g : Fin 8 ↪ Fin 10 :=
    ⟨![0, 1, 2, 3, 4, 5, 7, 9], by decide⟩
  let jn : Fin 4 ↪ Fin 10 :=
    ⟨![9, 6, 8, 7], by decide⟩

  let region (t : Fin 17) (x : V) : Prop :=
    if ht : t.val < 8 then
      ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧ C.vertexAt k = x
    else if ht' : t.val < 13 then
      x ∈ (B ⟨t.val - 8, by omega⟩).interior
    else
      x = a (jn ⟨t.val - 13, by have := t.isLt; omega⟩)

  have gap_on_cycle {s : Fin 10} {x : V}
      (hx : ∃ k, C.Gap f s k ∧ C.vertexAt k = x) :
      x ∈ C.vertices := by
    obtain ⟨k, _, rfl⟩ := hx
    exact C.vertexAt_mem k

  have gap_avoids {s : Fin 10} {x : V}
      (hx : ∃ k, C.Gap f s k ∧ C.vertexAt k = x)
      (r : Fin 10) :
      x ≠ a r := by
    rintro rfl
    obtain ⟨k, hk, he⟩ := hx
    apply C.gap_avoids_marked f s r hk
    apply C.vertexAt.injective
    simpa [a] using he

  have hdisj {t u : Fin 17} (htu : t ≠ u) {x : V}
      (htx : region t x) (hux : region u x) :
      False := by
    by_cases ht8 : t.val < 8
    · have htxG :
          ∃ k, C.Gap f (g ⟨t.val, ht8⟩) k ∧
            C.vertexAt k = x := by
        simpa [region, ht8] using htx
      by_cases hu8 : u.val < 8
      · have huxG :
            ∃ k, C.Gap f (g ⟨u.val, hu8⟩) k ∧
              C.vertexAt k = x := by
          simpa [region, hu8] using hux
        obtain ⟨k, hk, hkx⟩ := htxG
        obtain ⟨l, hl, hlx⟩ := huxG
        have hkl : k = l :=
          C.vertexAt.injective (hkx.trans hlx.symm)
        subst l
        have hgu :
            g ⟨t.val, ht8⟩ ≠ g ⟨u.val, hu8⟩ := by
          intro he
          have hv : t.val = u.val := by
            simpa using congrArg Fin.val (g.injective he)
          exact htu (Fin.ext hv)
        exact C.gap_disjoint f hgu hk hl
      · by_cases hu13 : u.val < 13
        · have huxI :
              x ∈ (B ⟨u.val - 8, by omega⟩).interior := by
            simpa [region, hu8, hu13] using hux
          exact
            (B _).interior_not_on_cycle huxI
              (gap_on_cycle htxG)
        · have huxJ :
              x = a (jn ⟨u.val - 13,
                by have := u.isLt; omega⟩) := by
            simpa [region, hu8, hu13] using hux
          exact (gap_avoids htxG _) huxJ

    · by_cases ht13 : t.val < 13
      · have htxI :
            x ∈ (B ⟨t.val - 8, by omega⟩).interior := by
          simpa [region, ht8, ht13] using htx
        by_cases hu8 : u.val < 8
        · have huxG :
              ∃ k, C.Gap f (g ⟨u.val, hu8⟩) k ∧
                C.vertexAt k = x := by
            simpa [region, hu8] using hux
          exact
            (B _).interior_not_on_cycle htxI
              (gap_on_cycle huxG)
        · by_cases hu13 : u.val < 13
          · have huxI :
                x ∈ (B ⟨u.val - 8, by omega⟩).interior := by
              simpa [region, hu8, hu13] using hux
            have hB :=
              B.injective
                (Bridge.eq_of_common_interior htxI huxI)
            have hv := congrArg Fin.val hB
            apply htu
            apply Fin.ext
            change t.val = u.val
            change t.val - 8 = u.val - 8 at hv
            omega
          · have huxJ :
                x = a (jn ⟨u.val - 13,
                  by have := u.isLt; omega⟩) := by
              simpa [region, hu8, hu13] using hux
            exact
              (B _).interior_not_on_cycle htxI
                (huxJ ▸ ha _)

      · have htxJ :
            x = a (jn ⟨t.val - 13,
              by have := t.isLt; omega⟩) := by
          simpa [region, ht8, ht13] using htx
        by_cases hu8 : u.val < 8
        · have huxG :
              ∃ k, C.Gap f (g ⟨u.val, hu8⟩) k ∧
                C.vertexAt k = x := by
            simpa [region, hu8] using hux
          exact (gap_avoids huxG _) htxJ
        · by_cases hu13 : u.val < 13
          · have huxI :
                x ∈ (B ⟨u.val - 8, by omega⟩).interior := by
              simpa [region, hu8, hu13] using hux
            exact
              (B _).interior_not_on_cycle huxI
                (htxJ ▸ ha _)
          · have huxJ :
                x = a (jn ⟨u.val - 13,
                  by have := u.isLt; omega⟩) := by
              simpa [region, hu8, hu13] using hux
            have hj :
                (⟨t.val - 13,
                    by have := t.isLt; omega⟩ : Fin 4) =
                  ⟨u.val - 13,
                    by have := u.isLt; omega⟩ := by
              apply jn.injective
              apply a.injective
              exact htxJ.symm.trans huxJ
            have hv := congrArg Fin.val hj
            apply htu
            apply Fin.ext
            change t.val = u.val
            change t.val - 13 = u.val - 13 at hv
            omega

  let ix : Fin 3 ⊕ Fin 3 ↪ Fin 10 :=
    { toFun := Sum.elim ![0, 2, 4] ![1, 3, 5]
      inj' := by decide }

  let b : Fin 3 ⊕ Fin 3 ↪ V := ix.trans a

  have hix_lt_six (z : Fin 3 ⊕ Fin 3) : (ix z).val < 6 := by
    rcases z with z | z
    · fin_cases z <;> decide
    · fin_cases z <;> decide

  have hjn_ge_six (r : Fin 4) : 6 ≤ (jn r).val := by
    fin_cases r <;> decide

  have hav (t : Fin 17) {x : V}
      (hx : region t x) :
      x ∉ Set.range b := by
    rintro ⟨z, hz⟩
    change a (ix z) = x at hz
    by_cases ht8 : t.val < 8
    · have hxG :
          ∃ k, C.Gap f (g ⟨t.val, ht8⟩) k ∧
            C.vertexAt k = x := by
        simpa [region, ht8] using hx
      exact (gap_avoids hxG (ix z)) hz.symm
    · by_cases ht13 : t.val < 13
      · have hxI :
            x ∈ (B ⟨t.val - 8, by omega⟩).interior := by
          simpa [region, ht8, ht13] using hx
        exact
          (B _).interior_not_on_cycle hxI
            (hz ▸ ha (ix z))
      · let r : Fin 4 :=
          ⟨t.val - 13, by
            have ht := t.isLt
            omega⟩
        have hxJ : x = a (jn r) := by
          simpa [region, ht8, ht13, r] using hx
        have he : ix z = jn r := by
          apply a.injective
          exact hz.trans hxJ
        have hv : (ix z).val = (jn r).val :=
          congrArg Fin.val he
        have hlt : (ix z).val < 6 := hix_lt_six z
        have hge : 6 ≤ (jn r).val := hjn_ge_six r
        omega

  have hA01 {x : V} (hx : x ∈ internalVertexSet A01) :
      region 0 x := by
    obtain ⟨k, hik, hkj, hk⟩ := C.internal_forwardArc _ hx
    simpa [region, g, Gap] using
      (show ∃ t, C.Gap f 0 t ∧ C.vertexAt t = x from
        ⟨k, ⟨hik, hkj⟩, hk⟩)

  have hA12 {x : V} (hx : x ∈ internalVertexSet A12) :
      region 1 x := by
    obtain ⟨k, hik, hkj, hk⟩ := C.internal_forwardArc _ hx
    simpa [region, g, Gap] using
      (show ∃ t, C.Gap f 1 t ∧ C.vertexAt t = x from
        ⟨k, ⟨hik, hkj⟩, hk⟩)

  have hA23 {x : V} (hx : x ∈ internalVertexSet A23) :
      region 2 x := by
    obtain ⟨k, hik, hkj, hk⟩ := C.internal_forwardArc _ hx
    simpa [region, g, Gap] using
      (show ∃ t, C.Gap f 2 t ∧ C.vertexAt t = x from
        ⟨k, ⟨hik, hkj⟩, hk⟩)

  have hA34 {x : V} (hx : x ∈ internalVertexSet A34) :
      region 3 x := by
    obtain ⟨k, hik, hkj, hk⟩ := C.internal_forwardArc _ hx
    simpa [region, g, Gap] using
      (show ∃ t, C.Gap f 3 t ∧ C.vertexAt t = x from
        ⟨k, ⟨hik, hkj⟩, hk⟩)

  have hA45 {x : V} (hx : x ∈ internalVertexSet A45) :
      region 4 x := by
    obtain ⟨k, hik, hkj, hk⟩ := C.internal_forwardArc _ hx
    simpa [region, g, Gap] using
      (show ∃ t, C.Gap f 4 t ∧ C.vertexAt t = x from
        ⟨k, ⟨hik, hkj⟩, hk⟩)

  have hA56 {x : V} (hx : x ∈ internalVertexSet A56) :
      region 5 x := by
    obtain ⟨k, hik, hkj, hk⟩ := C.internal_forwardArc _ hx
    simpa [region, g, Gap] using
      (show ∃ t, C.Gap f 5 t ∧ C.vertexAt t = x from
        ⟨k, ⟨hik, hkj⟩, hk⟩)

  have hA78 {x : V} (hx : x ∈ internalVertexSet A78) :
      region 6 x := by
    obtain ⟨k, hik, hkj, hk⟩ := C.internal_forwardArc _ hx
    simpa [region, g, Gap] using
      (show ∃ t, C.Gap f 7 t ∧ C.vertexAt t = x from
        ⟨k, ⟨hik, hkj⟩, hk⟩)

  have hA90 {x : V} (hx : x ∈ internalVertexSet A90) :
      region 7 x := by
    obtain ⟨k, hk, he⟩ := C.internal_wrapArc hx
    simpa [region, g, Gap] using
      (show ∃ t, C.Gap f 9 t ∧ C.vertexAt t = x from
        ⟨k, hk, he⟩)

  have hP0 {x : V} (hx : x ∈ internalVertexSet P0.walk) :
      region 8 x := by
    simpa [region] using
      P0.internal_mem x hx.1 hx.2.1 hx.2.2

  have hP1 {x : V} (hx : x ∈ internalVertexSet P1.walk) :
      region 9 x := by
    simpa [region] using
      P1.internal_mem x hx.1 hx.2.1 hx.2.2

  have hP2 {x : V} (hx : x ∈ internalVertexSet P2.walk) :
      region 10 x := by
    simpa [region] using
      P2.internal_mem x hx.1 hx.2.1 hx.2.2

  have hP3 {x : V} (hx : x ∈ internalVertexSet P3.walk) :
      region 11 x := by
    simpa [region] using
      P3.internal_mem x hx.1 hx.2.1 hx.2.2

  have hP4 {x : V} (hx : x ∈ internalVertexSet P4.walk) :
      region 12 x := by
    simpa [region] using
      P4.internal_mem x hx.1 hx.2.1 hx.2.2

  have hJ9 : region 13 (a 9) := by
    simp [region, jn]
  have hJ6 : region 14 (a 6) := by
    simp [region, jn]
  have hJ8 : region 15 (a 8) := by
    simp [region, jn]
  have hJ7 : region 16 (a 7) := by
    simp [region, jn]

  have hUloc {x : V} (hx : x ∈ internalVertexSet U) :
      ∃ t ∈ ({5, 7, 10, 13, 14} : Finset (Fin 17)),
        region t x := by
    change x ∈ internalVertexSet (U1.append A56.reverse) at hx
    rcases (Walk.mem_support_append_iff _ _).mp hx.1 with hxU1 | hx56
    · rcases (Walk.mem_support_append_iff _ _).mp hxU1 with hx90 | hx2
      · have hx90' : x ∈ A90.support := by
          simpa only [Walk.support_reverse, List.mem_reverse] using hx90
        by_cases h9 : x = a 9
        · exact ⟨13, by simp, h9.symm ▸ hJ9⟩
        have h0 : x ≠ a 0 := hx.2.1
        have hxI : x ∈ internalVertexSet A90 :=
          ⟨hx90', h9, h0⟩
        exact ⟨7, by simp, hA90 hxI⟩
      · have hx2' : x ∈ P2.walk.support := by
          simpa only [Walk.support_reverse, List.mem_reverse] using hx2
        by_cases h9 : x = a 9
        · exact ⟨13, by simp, h9.symm ▸ hJ9⟩
        by_cases h6 : x = a 6
        · exact ⟨14, by simp, h6.symm ▸ hJ6⟩
        have hxI : x ∈ internalVertexSet P2.walk :=
          ⟨hx2', h6, h9⟩
        exact ⟨10, by simp, hP2 hxI⟩
    · have hx56' : x ∈ A56.support := by
        simpa only [Walk.support_reverse, List.mem_reverse] using hx56
      by_cases h6 : x = a 6
      · exact ⟨14, by simp, h6.symm ▸ hJ6⟩
      have h5 : x ≠ a 5 := hx.2.2
      have hxI : x ∈ internalVertexSet A56 :=
        ⟨hx56', h5, h6⟩
      exact ⟨5, by simp, hA56 hxI⟩

  have hVloc {x : V} (hx : x ∈ internalVertexSet Vp) :
      ∃ t ∈ ({6, 9, 11, 15, 16} : Finset (Fin 17)),
        region t x := by
    change x ∈ internalVertexSet (V1.append P3.walk.reverse) at hx
    rcases (Walk.mem_support_append_iff _ _).mp hx.1 with hxV1 | hx3
    · rcases (Walk.mem_support_append_iff _ _).mp hxV1 with hx1 | hx78
      · by_cases h8 : x = a 8
        · exact ⟨15, by simp, h8.symm ▸ hJ8⟩
        have h1 : x ≠ a 1 := hx.2.1
        have hxI : x ∈ internalVertexSet P1.walk :=
          ⟨hx1, h1, h8⟩
        exact ⟨9, by simp, hP1 hxI⟩
      · have hx78' : x ∈ A78.support := by
          simpa only [Walk.support_reverse, List.mem_reverse] using hx78
        by_cases h8 : x = a 8
        · exact ⟨15, by simp, h8.symm ▸ hJ8⟩
        by_cases h7 : x = a 7
        · exact ⟨16, by simp, h7.symm ▸ hJ7⟩
        have hxI : x ∈ internalVertexSet A78 :=
          ⟨hx78', h7, h8⟩
        exact ⟨6, by simp, hA78 hxI⟩
    · have hx3' : x ∈ P3.walk.support := by
        simpa only [Walk.support_reverse, List.mem_reverse] using hx3
      by_cases h7 : x = a 7
      · exact ⟨16, by simp, h7.symm ▸ hJ7⟩
      have h4 : x ≠ a 4 := hx.2.2
      have hxI : x ∈ internalVertexSet P3.walk :=
        ⟨hx3', h4, h7⟩
      exact ⟨11, by simp, hP3 hxI⟩

  let q : ∀ i j : Fin 3,
      G.Walk (b (.inl i)) (b (.inr j)) :=
    Fin.cases
      (Fin.cases A01
        (Fin.cases P0.walk
          (Fin.cases U (fun j => j.elim0))))
      (Fin.cases
        (Fin.cases A12.reverse
          (Fin.cases A23
            (Fin.cases P4.walk (fun j => j.elim0))))
        (Fin.cases
          (Fin.cases Vp.reverse
            (Fin.cases A34.reverse
              (Fin.cases A45 (fun j => j.elim0))))
          (fun i => i.elim0)))

  let labels : Fin 3 → Fin 3 → Finset (Fin 17) :=
    ![
      ![{0}, {8}, {5, 7, 10, 13, 14}],
      ![{1}, {2}, {12}],
      ![{6, 9, 11, 15, 16}, {3}, {4}]
    ]

  have hlabels :
      ∀ i j k l, (i, j) ≠ (k, l) →
        Disjoint (labels i j) (labels k l) := by
    decide

  have hq (i j : Fin 3) : (q i j).IsPath := by
    fin_cases i <;> fin_cases j
    · exact C.forwardArc_isPath (f 0) (f 1)
        (f.monotone (by decide))
    · exact P0.isPath
    · exact hU
    · exact (C.forwardArc_isPath (f 1) (f 2)
        (f.monotone (by decide))).reverse
    · exact C.forwardArc_isPath (f 2) (f 3)
        (f.monotone (by decide))
    · exact P4.isPath
    · exact hV.reverse
    · exact (C.forwardArc_isPath (f 3) (f 4)
        (f.monotone (by decide))).reverse
    · exact C.forwardArc_isPath (f 4) (f 5)
        (f.monotone (by decide))

  have hloc (i j : Fin 3) {x : V}
      (hx : x ∈ internalVertexSet (q i j)) :
      ∃ t ∈ labels i j, region t x := by
    fin_cases i <;> fin_cases j
    · exact ⟨0, by simp [labels], hA01 hx⟩
    · exact ⟨8, by simp [labels], hP0 hx⟩
    · exact hUloc hx
    · change x ∈ internalVertexSet A12.reverse at hx
      rw [internalVertexSet_reverse] at hx
      exact ⟨1, by simp [labels], hA12 hx⟩
    · exact ⟨2, by simp [labels], hA23 hx⟩
    · exact ⟨12, by simp [labels], hP4 hx⟩
    · change x ∈ internalVertexSet Vp.reverse at hx
      rw [internalVertexSet_reverse] at hx
      exact hVloc hx
    · change x ∈ internalVertexSet A34.reverse at hx
      rw [internalVertexSet_reverse] at hx
      exact ⟨3, by simp [labels], hA34 hx⟩
    · exact ⟨4, by simp [labels], hA45 hx⟩

  have havoid (i j : Fin 3) {x : V}
      (hx : x ∈ internalVertexSet (q i j)) :
      x ∉ Set.range b := by
    obtain ⟨t, _, htx⟩ := hloc i j hx
    exact hav t htx

  have hpaths_disjoint
      (i j k l : Fin 3)
      (hne' : (i, j) ≠ (k, l)) :
      Disjoint (internalVertexSet (q i j))
        (internalVertexSet (q k l)) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨t, ht, htx⟩ := hloc i j hx
    obtain ⟨u, hu, hux⟩ := hloc k l hy
    have htu : t ≠ u := by
      intro he
      subst u
      exact Finset.disjoint_left.mp
        (hlabels i j k l hne') ht hu
    exact hdisj htu htx hux

  exact ⟨Model.ofBipartitePaths b q hq
    (fun i j _ hx => havoid i j hx)
    hpaths_disjoint⟩

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor

variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- A ten-distinct-endpoint realization of `C₅` has one of four
linear endpoint orders once pair `0` starts first. -/
theorem five_pair_C5_order_of_minimal
    (l r : Fin 5 → Fin C.walk.length)
    (hlr : ∀ i, l i < r i)
    (hmin : ∀ i, l 0 ≤ l i)
    (hsep : ∀ i j, i ≠ j →
      l i ≠ l j ∧ l i ≠ r j ∧ r i ≠ l j ∧ r i ≠ r j)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates
          {C.vertexAt (l i), C.vertexAt (r i)}
          {C.vertexAt (l j), C.vertexAt (r j)} ↔
        finRotate 5 i = j ∨ finRotate 5 j = i)) :
    (l 0 < l 1 ∧ l 1 < l 4 ∧ l 4 < r 0 ∧ r 0 < l 3 ∧
      l 3 < r 4 ∧ r 4 < l 2 ∧ l 2 < r 3 ∧ r 3 < r 1 ∧ r 1 < r 2) ∨
    (l 0 < l 2 ∧ l 2 < l 1 ∧ l 1 < l 3 ∧ l 3 < r 2 ∧
      r 2 < l 4 ∧ l 4 < r 3 ∧ r 3 < r 0 ∧ r 0 < r 4 ∧ r 4 < r 1) ∨
    (l 0 < l 3 ∧ l 3 < l 4 ∧ l 4 < l 2 ∧ l 2 < r 3 ∧
      r 3 < l 1 ∧ l 1 < r 2 ∧ r 2 < r 0 ∧ r 0 < r 1 ∧ r 1 < r 4) ∨
    (l 0 < l 4 ∧ l 4 < l 1 ∧ l 1 < r 0 ∧ r 0 < l 2 ∧
      l 2 < r 1 ∧ r 1 < l 3 ∧ l 3 < r 2 ∧ r 2 < r 4 ∧ r 4 < r 3) := by
  classical
  have cross (i j : Fin 5) (hij : i ≠ j)
      (hc : finRotate 5 i = j ∨ finRotate 5 j = i) :
      (l i < l j ∧ l j < r i ∧ r i < r j) ∨
      (l j < l i ∧ l i < r j ∧ r j < r i) :=
    (C.alternates_pairs_iff
      (l i) (r i) (l j) (r j) (hlr i) (hlr j)).1
        ((hAlt i j hij).2 hc)

  have noncross (i j : Fin 5) (hij : i ≠ j)
      (hc : ¬(finRotate 5 i = j ∨ finRotate 5 j = i)) :
      ¬((l i < l j ∧ l j < r i ∧ r i < r j) ∨
        (l j < l i ∧ l i < r j ∧ r j < r i)) := by
    intro h
    exact hc ((hAlt i j hij).1
      ((C.alternates_pairs_iff
        (l i) (r i) (l j) (r j) (hlr i) (hlr j)).2 h))

  have c01 := cross 0 1 (by decide) (by decide)
  have c12 := cross 1 2 (by decide) (by decide)
  have c23 := cross 2 3 (by decide) (by decide)
  have c34 := cross 3 4 (by decide) (by decide)
  have c04 := cross 0 4 (by decide) (by decide)

  have nc02 := noncross 0 2 (by decide) (by decide)
  have nc03 := noncross 0 3 (by decide) (by decide)
  have nc13 := noncross 1 3 (by decide) (by decide)
  have nc14 := noncross 1 4 (by decide) (by decide)
  have nc24 := noncross 2 4 (by decide) (by decide)

  have hs02 := hsep 0 2 (by decide)
  have hs03 := hsep 0 3 (by decide)
  have hs13 := hsep 1 3 (by decide)
  have hs14 := hsep 1 4 (by decide)
  have hs24 := hsep 2 4 (by decide)

  have hm1 := hmin 1
  have hm2 := hmin 2
  have hm3 := hmin 3
  have hm4 := hmin 4

  rcases c01 with c01 | c01 <;>
    rcases c12 with c12 | c12 <;>
    rcases c23 with c23 | c23 <;>
    rcases c34 with c34 | c34 <;>
    rcases c04 with c04 | c04

  all_goals
    first
    | exact Or.inl (by omega)
    | exact Or.inr (Or.inl (by omega))
    | exact Or.inr (Or.inr (Or.inl (by omega)))
    | exact Or.inr (Or.inr (Or.inr (by omega)))


/-- The shifted ten-endpoint `C₅` word

  0 2 1 3 2 4 3 0 4 1

contains a subdivision of `K₃,₃`. -/
theorem hasTopologicalMinor_K33_of_shifted_ten_point_C5
    (f : Fin 10 ↪o Fin C.walk.length)
    (B : Fin 5 ↪ C.Bridge)
    (h07 : C.vertexAt (f 0) ∈ (B 0).attachments ∧
      C.vertexAt (f 7) ∈ (B 0).attachments)
    (h29 : C.vertexAt (f 2) ∈ (B 1).attachments ∧
      C.vertexAt (f 9) ∈ (B 1).attachments)
    (h14 : C.vertexAt (f 1) ∈ (B 2).attachments ∧
      C.vertexAt (f 4) ∈ (B 2).attachments)
    (h36 : C.vertexAt (f 3) ∈ (B 3).attachments ∧
      C.vertexAt (f 6) ∈ (B 3).attachments)
    (h58 : C.vertexAt (f 5) ∈ (B 4).attachments ∧
      C.vertexAt (f 8) ∈ (B 4).attachments) :
    HasTopologicalMinor G K33 := by
  classical
  let a : Fin 10 ↪ V := f.toEmbedding.trans C.vertexAt
  have ha (i : Fin 10) : a i ∈ C.vertices := C.vertexAt_mem (f i)
  have hne (i j : Fin 10) (h : i ≠ j) : a i ≠ a j := a.injective.ne h
  let P0 := (B 0).route h07.1 h07.2 (hne 0 7 (by decide))
  let P1 := (B 1).route h29.1 h29.2 (hne 2 9 (by decide))
  let P2 := (B 2).route h14.1 h14.2 (hne 1 4 (by decide))
  let P3 := (B 3).route h36.1 h36.2 (hne 3 6 (by decide))
  let P4 := (B 4).route h58.1 h58.2 (hne 5 8 (by decide))
  let A01 := C.forwardArc (f 0) (f 1) (f.monotone (by decide))
  let A23 := C.forwardArc (f 2) (f 3) (f.monotone (by decide))
  let A34 := C.forwardArc (f 3) (f 4) (f.monotone (by decide))
  let A45 := C.forwardArc (f 4) (f 5) (f.monotone (by decide))
  let A56 := C.forwardArc (f 5) (f 6) (f.monotone (by decide))
  let A67 := C.forwardArc (f 6) (f 7) (f.monotone (by decide))
  let A78 := C.forwardArc (f 7) (f 8) (f.monotone (by decide))
  let A89 := C.forwardArc (f 8) (f 9) (f.monotone (by decide))

  /- 4 --B₂--> 1 --C--> 0 --B₀--> 7. -/
  let Lraw : G.Walk (a 4) (a 7) :=
    P2.walk.reverse.append (A01.reverse.append P0.walk)
  let L : G.Walk (a 4) (a 7) := Lraw.toPath.val
  have hL : L.IsPath := Lraw.toPath.property

  /- 3 --C--> 2 --B₁--> 9 --C--> 8. -/
  let Mraw : G.Walk (a 3) (a 8) :=
    A23.reverse.append (P1.walk.append A89.reverse)
  let M : G.Walk (a 3) (a 8) := Mraw.toPath.val
  have hM : M.IsPath := Mraw.toPath.property

  let g : Fin 8 ↪ Fin 10 := ⟨![0, 2, 3, 4, 5, 6, 7, 8], by decide⟩
  let jn : Fin 4 ↪ Fin 10 := ⟨![1, 0, 2, 9], by decide⟩
  let region (t : Fin 17) (x : V) : Prop :=
    if ht : t.val < 8 then
      ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧ C.vertexAt k = x
    else if ht' : t.val < 13 then
      x ∈ (B ⟨t.val - 8, by omega⟩).interior
    else
      x = a (jn ⟨t.val - 13, by have := t.isLt; omega⟩)

  have gap_on_cycle {s : Fin 10} {x : V}
      (hx : ∃ k, C.Gap f s k ∧ C.vertexAt k = x) :
      x ∈ C.vertices := by
    obtain ⟨k, _, rfl⟩ := hx
    exact C.vertexAt_mem k

  have gap_avoids {s : Fin 10} {x : V}
      (hx : ∃ k, C.Gap f s k ∧ C.vertexAt k = x)
      (r : Fin 10) :
      x ≠ a r := by
    rintro rfl
    obtain ⟨k, hk, he⟩ := hx
    apply C.gap_avoids_marked f s r hk
    apply C.vertexAt.injective
    simpa [a] using he

  have hdisj {t u : Fin 17} (htu : t ≠ u) {x : V}
      (htx : region t x) (hux : region u x) :
      False := by
    by_cases ht8 : t.val < 8
    · have htxG :
          ∃ k, C.Gap f (g ⟨t.val, ht8⟩) k ∧ C.vertexAt k = x := by
        simpa [region, ht8] using htx
      by_cases hu8 : u.val < 8
      · have huxG :
            ∃ k, C.Gap f (g ⟨u.val, hu8⟩) k ∧ C.vertexAt k = x := by
          simpa [region, hu8] using hux
        obtain ⟨k, hk, hkx⟩ := htxG
        obtain ⟨l, hl, hlx⟩ := huxG
        have hkl : k = l :=
          C.vertexAt.injective (hkx.trans hlx.symm)
        subst l
        have hgu :
            g ⟨t.val, ht8⟩ ≠ g ⟨u.val, hu8⟩ := by
          intro he
          have hv : t.val = u.val := by
            simpa using congrArg Fin.val (g.injective he)
          exact htu (Fin.ext hv)
        exact C.gap_disjoint f hgu hk hl
      · by_cases hu13 : u.val < 13
        · have huxI :
              x ∈ (B ⟨u.val - 8, by omega⟩).interior := by
            simpa [region, hu8, hu13] using hux
          exact
            (B _).interior_not_on_cycle huxI
              (gap_on_cycle htxG)
        · have huxJ :
              x = a (jn ⟨u.val - 13,
                by have := u.isLt; omega⟩) := by
            simpa [region, hu8, hu13] using hux
          exact (gap_avoids htxG _) huxJ
    · by_cases ht13 : t.val < 13
      · have htxI :
            x ∈ (B ⟨t.val - 8, by omega⟩).interior := by
          simpa [region, ht8, ht13] using htx
        by_cases hu8 : u.val < 8
        · have huxG :
              ∃ k, C.Gap f (g ⟨u.val, hu8⟩) k ∧ C.vertexAt k = x := by
            simpa [region, hu8] using hux
          exact
            (B _).interior_not_on_cycle htxI
              (gap_on_cycle huxG)
        · by_cases hu13 : u.val < 13
          · have huxI :
                x ∈ (B ⟨u.val - 8, by omega⟩).interior := by
              simpa [region, hu8, hu13] using hux
            have hB :=
              B.injective
                (Bridge.eq_of_common_interior htxI huxI)
            have hv := congrArg Fin.val hB
            apply htu
            apply Fin.ext
            change t.val = u.val
            change t.val - 8 = u.val - 8 at hv
            omega
          · have huxJ :
                x = a (jn ⟨u.val - 13,
                  by have := u.isLt; omega⟩) := by
              simpa [region, hu8, hu13] using hux
            exact
              (B _).interior_not_on_cycle htxI
                (huxJ ▸ ha _)
      · have htxJ :
            x = a (jn ⟨t.val - 13,
              by have := t.isLt; omega⟩) := by
          simpa [region, ht8, ht13] using htx
        by_cases hu8 : u.val < 8
        · have huxG :
              ∃ k, C.Gap f (g ⟨u.val, hu8⟩) k ∧ C.vertexAt k = x := by
            simpa [region, hu8] using hux
          exact (gap_avoids huxG _) htxJ
        · by_cases hu13 : u.val < 13
          · have huxI :
                x ∈ (B ⟨u.val - 8, by omega⟩).interior := by
              simpa [region, hu8, hu13] using hux
            exact
              (B _).interior_not_on_cycle huxI
                (htxJ ▸ ha _)
          · have huxJ :
                x = a (jn ⟨u.val - 13,
                  by have := u.isLt; omega⟩) := by
              simpa [region, hu8, hu13] using hux
            have hj :
                (⟨t.val - 13,
                    by have := t.isLt; omega⟩ : Fin 4) =
                  ⟨u.val - 13,
                    by have := u.isLt; omega⟩ := by
              apply jn.injective
              apply a.injective
              exact htxJ.symm.trans huxJ
            have hv := congrArg Fin.val hj
            apply htu
            apply Fin.ext
            change t.val = u.val
            change t.val - 13 = u.val - 13 at hv
            omega

  let ix : Fin 3 ⊕ Fin 3 ↪ Fin 10 :=
    { toFun := Sum.elim ![4, 6, 8] ![3, 5, 7]
      inj' := by decide }
  let b : Fin 3 ⊕ Fin 3 ↪ V := ix.trans a

  have hix_mid (z : Fin 3 ⊕ Fin 3) :
      3 ≤ (ix z).val ∧ (ix z).val ≤ 8 := by
    rcases z with z | z <;> fin_cases z <;> decide

  have hjn_out (r : Fin 4) :
      (jn r).val < 3 ∨ 8 < (jn r).val := by
    fin_cases r <;> decide

  have hav (t : Fin 17) {x : V}
      (hx : region t x) :
      x ∉ Set.range b := by
    rintro ⟨z, hz⟩
    change a (ix z) = x at hz
    by_cases ht8 : t.val < 8
    · have hxG :
          ∃ k, C.Gap f (g ⟨t.val, ht8⟩) k ∧
            C.vertexAt k = x := by
        simpa [region, ht8] using hx
      exact (gap_avoids hxG (ix z)) hz.symm
    · by_cases ht13 : t.val < 13
      · have hxI :
            x ∈ (B ⟨t.val - 8, by omega⟩).interior := by
          simpa [region, ht8, ht13] using hx
        exact
          (B _).interior_not_on_cycle hxI
            (hz ▸ ha (ix z))
      · let r : Fin 4 :=
          ⟨t.val - 13, by
            have ht := t.isLt
            omega⟩
        have hxJ : x = a (jn r) := by
          simpa [region, ht8, ht13, r] using hx
        have he : ix z = jn r := by
          apply a.injective
          exact hz.trans hxJ
        have hv : (ix z).val = (jn r).val :=
          congrArg Fin.val he
        have hm := hix_mid z
        rcases hjn_out r with h | h <;> omega

  have hA01 {x : V}
      (hx : x ∈ internalVertexSet A01) :
      region 0 x := by
    obtain ⟨k, h0k, hk1, hk⟩ := C.internal_forwardArc _ hx
    simpa [region, g, Gap] using
      (show ∃ q, C.Gap f 0 q ∧ C.vertexAt q = x from
        ⟨k, ⟨h0k, hk1⟩, hk⟩)

  have hA23 {x : V}
      (hx : x ∈ internalVertexSet A23) :
      region 1 x := by
    obtain ⟨k, h2k, hk3, hk⟩ := C.internal_forwardArc _ hx
    simpa [region, g, Gap] using
      (show ∃ q, C.Gap f 2 q ∧ C.vertexAt q = x from
        ⟨k, ⟨h2k, hk3⟩, hk⟩)

  have hA34 {x : V}
      (hx : x ∈ internalVertexSet A34) :
      region 2 x := by
    obtain ⟨k, h3k, hk4, hk⟩ := C.internal_forwardArc _ hx
    simpa [region, g, Gap] using
      (show ∃ q, C.Gap f 3 q ∧ C.vertexAt q = x from
        ⟨k, ⟨h3k, hk4⟩, hk⟩)

  have hA45 {x : V}
      (hx : x ∈ internalVertexSet A45) :
      region 3 x := by
    obtain ⟨k, h4k, hk5, hk⟩ := C.internal_forwardArc _ hx
    simpa [region, g, Gap] using
      (show ∃ q, C.Gap f 4 q ∧ C.vertexAt q = x from
        ⟨k, ⟨h4k, hk5⟩, hk⟩)

  have hA56 {x : V}
      (hx : x ∈ internalVertexSet A56) :
      region 4 x := by
    obtain ⟨k, h5k, hk6, hk⟩ := C.internal_forwardArc _ hx
    simpa [region, g, Gap] using
      (show ∃ q, C.Gap f 5 q ∧ C.vertexAt q = x from
        ⟨k, ⟨h5k, hk6⟩, hk⟩)

  have hA67 {x : V}
      (hx : x ∈ internalVertexSet A67) :
      region 5 x := by
    obtain ⟨k, h6k, hk7, hk⟩ := C.internal_forwardArc _ hx
    simpa [region, g, Gap] using
      (show ∃ q, C.Gap f 6 q ∧ C.vertexAt q = x from
        ⟨k, ⟨h6k, hk7⟩, hk⟩)

  have hA78 {x : V}
      (hx : x ∈ internalVertexSet A78) :
      region 6 x := by
    obtain ⟨k, h7k, hk8, hk⟩ := C.internal_forwardArc _ hx
    simpa [region, g, Gap] using
      (show ∃ q, C.Gap f 7 q ∧ C.vertexAt q = x from
        ⟨k, ⟨h7k, hk8⟩, hk⟩)

  have hA89 {x : V}
      (hx : x ∈ internalVertexSet A89) :
      region 7 x := by
    obtain ⟨k, h8k, hk9, hk⟩ := C.internal_forwardArc _ hx
    simpa [region, g, Gap] using
      (show ∃ q, C.Gap f 8 q ∧ C.vertexAt q = x from
        ⟨k, ⟨h8k, hk9⟩, hk⟩)

  have hP0 {x : V}
      (hx : x ∈ internalVertexSet P0.walk) :
      region 8 x := by
    simpa [region] using
      P0.internal_mem x hx.1 hx.2.1 hx.2.2

  have hP1 {x : V}
      (hx : x ∈ internalVertexSet P1.walk) :
      region 9 x := by
    simpa [region] using
      P1.internal_mem x hx.1 hx.2.1 hx.2.2

  have hP2 {x : V}
      (hx : x ∈ internalVertexSet P2.walk) :
      region 10 x := by
    simpa [region] using
      P2.internal_mem x hx.1 hx.2.1 hx.2.2

  have hP3 {x : V}
      (hx : x ∈ internalVertexSet P3.walk) :
      region 11 x := by
    simpa [region] using
      P3.internal_mem x hx.1 hx.2.1 hx.2.2

  have hP4 {x : V}
      (hx : x ∈ internalVertexSet P4.walk) :
      region 12 x := by
    simpa [region] using
      P4.internal_mem x hx.1 hx.2.1 hx.2.2

  have hJ1 : region 13 (a 1) := by simp [region, jn]
  have hJ0 : region 14 (a 0) := by simp [region, jn]
  have hJ2 : region 15 (a 2) := by simp [region, jn]
  have hJ9 : region 16 (a 9) := by simp [region, jn]

  have hLloc {x : V}
      (hx : x ∈ internalVertexSet L) :
      ∃ t ∈ ({0, 8, 10, 13, 14} : Finset (Fin 17)),
        region t x := by
    have hx' : x ∈ Lraw.support := by
      apply Walk.support_toPath_subset Lraw
      simpa [L] using hx.1
    rcases (Walk.mem_support_append_iff _ _).mp hx' with hx2 | hx'
    · change x ∈ P2.walk.reverse.support at hx2
      have hx2' : x ∈ P2.walk.support := by
        simpa only [Walk.support_reverse, List.mem_reverse] using hx2
      by_cases h1 : x = a 1
      · exact ⟨13, by simp, h1.symm ▸ hJ1⟩
      have h4 : x ≠ a 4 := hx.2.1
      exact ⟨10, by simp, hP2 ⟨hx2', h1, h4⟩⟩
    · rcases (Walk.mem_support_append_iff _ _).mp hx' with hx01 | hx0
      · change x ∈ A01.reverse.support at hx01
        have hx01' : x ∈ A01.support := by
          simpa only [Walk.support_reverse, List.mem_reverse] using hx01
        by_cases h1 : x = a 1
        · exact ⟨13, by simp, h1.symm ▸ hJ1⟩
        by_cases h0 : x = a 0
        · exact ⟨14, by simp, h0.symm ▸ hJ0⟩
        exact ⟨0, by simp, hA01 ⟨hx01', h0, h1⟩⟩
      · change x ∈ P0.walk.support at hx0
        by_cases h0 : x = a 0
        · exact ⟨14, by simp, h0.symm ▸ hJ0⟩
        have h7 : x ≠ a 7 := hx.2.2
        exact ⟨8, by simp, hP0 ⟨hx0, h0, h7⟩⟩

  have hMloc {x : V}
      (hx : x ∈ internalVertexSet M) :
      ∃ t ∈ ({1, 7, 9, 15, 16} : Finset (Fin 17)),
        region t x := by
    have hx' : x ∈ Mraw.support := by
      apply Walk.support_toPath_subset Mraw
      simpa [M] using hx.1
    rcases (Walk.mem_support_append_iff _ _).mp hx' with hx23 | hx'
    · change x ∈ A23.reverse.support at hx23
      have hx23' : x ∈ A23.support := by
        simpa only [Walk.support_reverse, List.mem_reverse] using hx23
      by_cases h2 : x = a 2
      · exact ⟨15, by simp, h2.symm ▸ hJ2⟩
      have h3 : x ≠ a 3 := hx.2.1
      exact ⟨1, by simp, hA23 ⟨hx23', h2, h3⟩⟩
    · rcases (Walk.mem_support_append_iff _ _).mp hx' with hx1 | hx89
      · change x ∈ P1.walk.support at hx1
        by_cases h2 : x = a 2
        · exact ⟨15, by simp, h2.symm ▸ hJ2⟩
        by_cases h9 : x = a 9
        · exact ⟨16, by simp, h9.symm ▸ hJ9⟩
        exact ⟨9, by simp, hP1 ⟨hx1, h2, h9⟩⟩
      · change x ∈ A89.reverse.support at hx89
        have hx89' : x ∈ A89.support := by
          simpa only [Walk.support_reverse, List.mem_reverse] using hx89
        by_cases h9 : x = a 9
        · exact ⟨16, by simp, h9.symm ▸ hJ9⟩
        have h8 : x ≠ a 8 := hx.2.2
        exact ⟨7, by simp, hA89 ⟨hx89', h8, h9⟩⟩

  let q : ∀ i j : Fin 3,
      G.Walk (b (.inl i)) (b (.inr j)) :=
    Fin.cases
      (Fin.cases A34.reverse
        (Fin.cases A45
          (Fin.cases L (fun j => j.elim0))))
      (Fin.cases
        (Fin.cases P3.walk.reverse
          (Fin.cases A56.reverse
            (Fin.cases A67 (fun j => j.elim0))))
        (Fin.cases
          (Fin.cases M.reverse
            (Fin.cases P4.walk.reverse
              (Fin.cases A78.reverse (fun j => j.elim0))))
          (fun i => i.elim0)))

  let labels : Fin 3 → Fin 3 → Finset (Fin 17) :=
    ![
      ![{2}, {3}, {0, 8, 10, 13, 14}],
      ![{11}, {4}, {5}],
      ![{1, 7, 9, 15, 16}, {12}, {6}]
    ]

  have hlabels :
      ∀ i j k l, (i, j) ≠ (k, l) →
        Disjoint (labels i j) (labels k l) := by
    decide

  have hq (i j : Fin 3) :
      (q i j).IsPath := by
    fin_cases i <;> fin_cases j
    · exact
        (C.forwardArc_isPath
          (f 3) (f 4) (f.monotone (by decide))).reverse
    · exact
        C.forwardArc_isPath
          (f 4) (f 5) (f.monotone (by decide))
    · exact hL
    · exact P3.isPath.reverse
    · exact
        (C.forwardArc_isPath
          (f 5) (f 6) (f.monotone (by decide))).reverse
    · exact
        C.forwardArc_isPath
          (f 6) (f 7) (f.monotone (by decide))
    · exact hM.reverse
    · exact P4.isPath.reverse
    · exact
        (C.forwardArc_isPath
          (f 7) (f 8) (f.monotone (by decide))).reverse

  have hloc (i j : Fin 3) {x : V}
      (hx : x ∈ internalVertexSet (q i j)) :
      ∃ t ∈ labels i j, region t x := by
    fin_cases i <;> fin_cases j
    · change x ∈ internalVertexSet A34.reverse at hx
      rw [internalVertexSet_reverse] at hx
      exact ⟨2, by simp [labels], hA34 hx⟩
    · exact ⟨3, by simp [labels], hA45 hx⟩
    · exact hLloc hx
    · change x ∈ internalVertexSet P3.walk.reverse at hx
      rw [internalVertexSet_reverse] at hx
      exact ⟨11, by simp [labels], hP3 hx⟩
    · change x ∈ internalVertexSet A56.reverse at hx
      rw [internalVertexSet_reverse] at hx
      exact ⟨4, by simp [labels], hA56 hx⟩
    · exact ⟨5, by simp [labels], hA67 hx⟩
    · change x ∈ internalVertexSet M.reverse at hx
      rw [internalVertexSet_reverse] at hx
      exact hMloc hx
    · change x ∈ internalVertexSet P4.walk.reverse at hx
      rw [internalVertexSet_reverse] at hx
      exact ⟨12, by simp [labels], hP4 hx⟩
    · change x ∈ internalVertexSet A78.reverse at hx
      rw [internalVertexSet_reverse] at hx
      exact ⟨6, by simp [labels], hA78 hx⟩

  have havoid (i j : Fin 3) {x : V}
      (hx : x ∈ internalVertexSet (q i j)) :
      x ∉ Set.range b := by
    obtain ⟨t, _, ht⟩ := hloc i j hx
    exact hav t ht

  have hd (i j k l : Fin 3)
      (hne' : (i, j) ≠ (k, l)) :
      Disjoint
        (internalVertexSet (q i j))
        (internalVertexSet (q k l)) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨t, ht, htx⟩ := hloc i j hx
    obtain ⟨u, hu, hux⟩ := hloc k l hy
    have htu : t ≠ u := by
      intro he
      subst u
      exact
        Finset.disjoint_left.mp
          (hlabels i j k l hne') ht hu
    exact hdisj htu htx hux

  exact ⟨Model.ofBipartitePaths b q hq
    (fun i j _ hx => havoid i j hx) hd⟩

/-- Five disjoint endpoint pairs with crossing graph `C₅` contain `K₃,₃`
once pair `0` has the first left endpoint. -/
theorem hasTopologicalMinor_K33_of_five_pair_C5_minimal
    (B : Fin 5 ↪ C.Bridge)
    (l r : Fin 5 → Fin C.walk.length)
    (hlr : ∀ i, l i < r i)
    (hmin : ∀ i, l 0 ≤ l i)
    (hsep : ∀ i j, i ≠ j →
      l i ≠ l j ∧ l i ≠ r j ∧ r i ≠ l j ∧ r i ≠ r j)
    (hl : ∀ i, C.vertexAt (l i) ∈ (B i).attachments)
    (hr : ∀ i, C.vertexAt (r i) ∈ (B i).attachments)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates
          {C.vertexAt (l i), C.vertexAt (r i)}
          {C.vertexAt (l j), C.vertexAt (r j)} ↔
        finRotate 5 i = j ∨ finRotate 5 j = i)) :
    HasTopologicalMinor G K33 := by
  classical
  rcases C.five_pair_C5_order_of_minimal
    l r hlr hmin hsep hAlt with hA | hB | hC | hD

  · rcases hA with
      ⟨h01, h14, h40, h03, h34, h42, h23, h31, h12⟩
    let w : Fin 10 → Fin C.walk.length :=
      ![l 0, l 1, l 4, r 0, l 3, r 4, l 2, r 3, r 1, r 2]
    have hw : StrictMono w := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      fin_cases i <;> assumption
    let f : Fin 10 ↪o Fin C.walk.length :=
      OrderEmbedding.ofStrictMono w hw
    apply C.hasTopologicalMinor_K33_of_ten_point_C5 f B
    · exact ⟨by simpa [f, w] using hl 0,
        by simpa [f, w] using hr 0⟩
    · exact ⟨by simpa [f, w] using hl 1,
        by simpa [f, w] using hr 1⟩
    · exact ⟨by simpa [f, w] using hl 2,
        by simpa [f, w] using hr 2⟩
    · exact ⟨by simpa [f, w] using hl 3,
        by simpa [f, w] using hr 3⟩
    · exact ⟨by simpa [f, w] using hl 4,
        by simpa [f, w] using hr 4⟩

  · rcases hB with
      ⟨h02, h21, h13, h32, h24, h43, h30, h04, h41⟩
    let w : Fin 10 → Fin C.walk.length :=
      ![l 0, l 2, l 1, l 3, r 2, l 4, r 3, r 0, r 4, r 1]
    have hw : StrictMono w := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      fin_cases i <;> assumption
    let f : Fin 10 ↪o Fin C.walk.length :=
      OrderEmbedding.ofStrictMono w hw
    apply C.hasTopologicalMinor_K33_of_shifted_ten_point_C5 f B
    · exact ⟨by simpa [f, w] using hl 0,
        by simpa [f, w] using hr 0⟩
    · exact ⟨by simpa [f, w] using hl 1,
        by simpa [f, w] using hr 1⟩
    · exact ⟨by simpa [f, w] using hl 2,
        by simpa [f, w] using hr 2⟩
    · exact ⟨by simpa [f, w] using hl 3,
        by simpa [f, w] using hr 3⟩
    · exact ⟨by simpa [f, w] using hl 4,
        by simpa [f, w] using hr 4⟩

  · rcases hC with
      ⟨h03, h34, h42, h23, h31, h12, h20, h01, h14⟩
    let w : Fin 10 → Fin C.walk.length :=
      ![l 0, l 3, l 4, l 2, r 3, l 1, r 2, r 0, r 1, r 4]
    have hw : StrictMono w := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      fin_cases i <;> assumption
    let f : Fin 10 ↪o Fin C.walk.length :=
      OrderEmbedding.ofStrictMono w hw
    let e : Fin 5 ↪ Fin 5 := ⟨![0, 4, 3, 2, 1], by decide⟩
    apply
      C.hasTopologicalMinor_K33_of_shifted_ten_point_C5
        f (e.trans B)
    · exact ⟨by simpa [f, w, e] using hl 0,
        by simpa [f, w, e] using hr 0⟩
    · exact ⟨by simpa [f, w, e] using hl 4,
        by simpa [f, w, e] using hr 4⟩
    · exact ⟨by simpa [f, w, e] using hl 3,
        by simpa [f, w, e] using hr 3⟩
    · exact ⟨by simpa [f, w, e] using hl 2,
        by simpa [f, w, e] using hr 2⟩
    · exact ⟨by simpa [f, w, e] using hl 1,
        by simpa [f, w, e] using hr 1⟩

  · rcases hD with
      ⟨h04, h41, h10, h02, h21, h13, h32, h24, h43⟩
    let w : Fin 10 → Fin C.walk.length :=
      ![l 0, l 4, l 1, r 0, l 2, r 1, l 3, r 2, r 4, r 3]
    have hw : StrictMono w := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      fin_cases i <;> assumption
    let f : Fin 10 ↪o Fin C.walk.length :=
      OrderEmbedding.ofStrictMono w hw
    let e : Fin 5 ↪ Fin 5 := ⟨![0, 4, 3, 2, 1], by decide⟩
    apply C.hasTopologicalMinor_K33_of_ten_point_C5 f (e.trans B)
    · exact ⟨by simpa [f, w, e] using hl 0,
        by simpa [f, w, e] using hr 0⟩
    · exact ⟨by simpa [f, w, e] using hl 4,
        by simpa [f, w, e] using hr 4⟩
    · exact ⟨by simpa [f, w, e] using hl 3,
        by simpa [f, w, e] using hr 3⟩
    · exact ⟨by simpa [f, w, e] using hl 2,
        by simpa [f, w, e] using hr 2⟩
    · exact ⟨by simpa [f, w, e] using hl 1,
        by simpa [f, w, e] using hr 1⟩

end GraphFormalization.CycleBridge.Cycle


namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor

variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- Five pairwise-disjoint endpoint pairs whose crossing graph is `C₅`
contain a `K₃,₃` subdivision. No pair is required in advance to contain
the first endpoint in the chosen linearization of the cycle. -/
theorem hasTopologicalMinor_K33_of_five_pair_C5
    (B : Fin 5 ↪ C.Bridge)
    (l r : Fin 5 → Fin C.walk.length)
    (hlr : ∀ i, l i < r i)
    (hsep : ∀ i j, i ≠ j →
      l i ≠ l j ∧ l i ≠ r j ∧ r i ≠ l j ∧ r i ≠ r j)
    (hl : ∀ i, C.vertexAt (l i) ∈ (B i).attachments)
    (hr : ∀ i, C.vertexAt (r i) ∈ (B i).attachments)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates
          {C.vertexAt (l i), C.vertexAt (r i)}
          {C.vertexAt (l j), C.vertexAt (r j)} ↔
        finRotate 5 i = j ∨ finRotate 5 j = i)) :
    HasTopologicalMinor G K33 := by
  classical

  /- Compute an index whose left endpoint is minimal. -/
  let k01 : Fin 5 := if l 0 ≤ l 1 then 0 else 1
  let k012 : Fin 5 := if l k01 ≤ l 2 then k01 else 2
  let k0123 : Fin 5 := if l k012 ≤ l 3 then k012 else 3
  let k : Fin 5 := if l k0123 ≤ l 4 then k0123 else 4

  have hk01 : l k01 ≤ l 0 ∧ l k01 ≤ l 1 := by
    dsimp [k01]
    split_ifs with h
    · exact ⟨le_rfl, h⟩
    · constructor <;> omega

  have hk012 :
      l k012 ≤ l 0 ∧ l k012 ≤ l 1 ∧ l k012 ≤ l 2 := by
    dsimp [k012]
    split_ifs with h
    · exact ⟨hk01.1, hk01.2, h⟩
    · have h2 : l 2 ≤ l k01 := by omega
      exact ⟨h2.trans hk01.1, h2.trans hk01.2, le_rfl⟩

  have hk0123 :
      l k0123 ≤ l 0 ∧ l k0123 ≤ l 1 ∧
        l k0123 ≤ l 2 ∧ l k0123 ≤ l 3 := by
    dsimp [k0123]
    split_ifs with h
    · exact ⟨hk012.1, hk012.2.1, hk012.2.2, h⟩
    · have h3 : l 3 ≤ l k012 := by omega
      exact ⟨h3.trans hk012.1, h3.trans hk012.2.1,
        h3.trans hk012.2.2, le_rfl⟩

  have hkall :
      l k ≤ l 0 ∧ l k ≤ l 1 ∧ l k ≤ l 2 ∧
        l k ≤ l 3 ∧ l k ≤ l 4 := by
    dsimp [k]
    split_ifs with h
    · exact ⟨hk0123.1, hk0123.2.1, hk0123.2.2.1,
        hk0123.2.2.2, h⟩
    · have h4 : l 4 ≤ l k0123 := by omega
      exact ⟨h4.trans hk0123.1, h4.trans hk0123.2.1,
        h4.trans hk0123.2.2.1, h4.trans hk0123.2.2.2, le_rfl⟩

  have hminK (i : Fin 5) : l k ≤ l i := by
    fin_cases i
    · exact hkall.1
    · exact hkall.2.1
    · exact hkall.2.2.1
    · exact hkall.2.2.2.1
    · exact hkall.2.2.2.2

  /- Cyclic relabelling preserves the `C₅` crossing relation. -/
  have relabel
      (e : Fin 5 ↪ Fin 5)
      (he0 : e 0 = k)
      (hrot : ∀ i, e (finRotate 5 i) = finRotate 5 (e i)) :
      HasTopologicalMinor G K33 := by
    let B' : Fin 5 ↪ C.Bridge := e.trans B
    let l' : Fin 5 → Fin C.walk.length := fun i => l (e i)
    let r' : Fin 5 → Fin C.walk.length := fun i => r (e i)

    have hlr' (i : Fin 5) : l' i < r' i := by
      change l (e i) < r (e i)
      exact hlr (e i)

    have hmin' (i : Fin 5) : l' 0 ≤ l' i := by
      change l (e 0) ≤ l (e i)
      rw [he0]
      exact hminK (e i)

    have hsep' :
        ∀ i j, i ≠ j →
          l' i ≠ l' j ∧ l' i ≠ r' j ∧
            r' i ≠ l' j ∧ r' i ≠ r' j := by
      intro i j hij
      change l (e i) ≠ l (e j) ∧ l (e i) ≠ r (e j) ∧
        r (e i) ≠ l (e j) ∧ r (e i) ≠ r (e j)
      exact hsep (e i) (e j) (fun h => hij (e.injective h))

    have hl' (i : Fin 5) :
        C.vertexAt (l' i) ∈ (B' i).attachments := by
      change C.vertexAt (l (e i)) ∈ (B (e i)).attachments
      exact hl (e i)

    have hr' (i : Fin 5) :
        C.vertexAt (r' i) ∈ (B' i).attachments := by
      change C.vertexAt (r (e i)) ∈ (B (e i)).attachments
      exact hr (e i)

    have hAlt' :
        ∀ i j, i ≠ j →
          (C.Alternates
              {C.vertexAt (l' i), C.vertexAt (r' i)}
              {C.vertexAt (l' j), C.vertexAt (r' j)} ↔
            finRotate 5 i = j ∨ finRotate 5 j = i) := by
      intro i j hij
      change
        (C.Alternates
            {C.vertexAt (l (e i)), C.vertexAt (r (e i))}
            {C.vertexAt (l (e j)), C.vertexAt (r (e j))} ↔
          finRotate 5 i = j ∨ finRotate 5 j = i)
      have hij' : e i ≠ e j := fun h => hij (e.injective h)
      constructor
      · intro h
        rcases (hAlt (e i) (e j) hij').1 h with h | h
        · left
          apply e.injective
          rw [hrot i]
          exact h
        · right
          apply e.injective
          rw [hrot j]
          exact h
      · rintro (h | h)
        · apply (hAlt (e i) (e j) hij').2
          left
          exact (hrot i).symm.trans (congrArg e h)
        · apply (hAlt (e i) (e j) hij').2
          right
          exact (hrot j).symm.trans (congrArg e h)

    exact C.hasTopologicalMinor_K33_of_five_pair_C5_minimal
      B' l' r' hlr' hmin' hsep' hl' hr' hAlt'

  have hkval :
      k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨
        k.val = 3 ∨ k.val = 4 := by
    have hklt := k.isLt
    omega

  rcases hkval with hk | hk | hk | hk | hk
  · let e : Fin 5 ↪ Fin 5 := ⟨![0, 1, 2, 3, 4], by decide⟩
    have he0 : e 0 = k := by
      apply Fin.ext
      simpa [e] using hk.symm
    have hrot (i : Fin 5) :
        e (finRotate 5 i) = finRotate 5 (e i) := by
      fin_cases i <;> decide
    exact relabel e he0 hrot

  · let e : Fin 5 ↪ Fin 5 := ⟨![1, 2, 3, 4, 0], by decide⟩
    have he0 : e 0 = k := by
      apply Fin.ext
      simpa [e] using hk.symm
    have hrot (i : Fin 5) :
        e (finRotate 5 i) = finRotate 5 (e i) := by
      fin_cases i <;> decide
    exact relabel e he0 hrot

  · let e : Fin 5 ↪ Fin 5 := ⟨![2, 3, 4, 0, 1], by decide⟩
    have he0 : e 0 = k := by
      apply Fin.ext
      simpa [e] using hk.symm
    have hrot (i : Fin 5) :
        e (finRotate 5 i) = finRotate 5 (e i) := by
      fin_cases i <;> decide
    exact relabel e he0 hrot

  · let e : Fin 5 ↪ Fin 5 := ⟨![3, 4, 0, 1, 2], by decide⟩
    have he0 : e 0 = k := by
      apply Fin.ext
      simpa [e] using hk.symm
    have hrot (i : Fin 5) :
        e (finRotate 5 i) = finRotate 5 (e i) := by
      fin_cases i <;> decide
    exact relabel e he0 hrot

  · let e : Fin 5 ↪ Fin 5 := ⟨![4, 0, 1, 2, 3], by decide⟩
    have he0 : e 0 = k := by
      apply Fin.ext
      simpa [e] using hk.symm
    have hrot (i : Fin 5) :
        e (finRotate 5 i) = finRotate 5 (e i) := by
      fin_cases i <;> decide
    exact relabel e he0 hrot

/-- A `C₅` family of five bridge endpoint pairs with ten distinct actual
cycle vertices contains a `K₃,₃` subdivision. The endpoint indices and
their orientation are constructed internally. -/
theorem hasTopologicalMinor_K33_of_five_endpoint_C5
    (B : Fin 5 ↪ C.Bridge)
    (x y : Fin 5 → V)
    (hx : ∀ i, x i ∈ (B i).attachments)
    (hy : ∀ i, y i ∈ (B i).attachments)
    (hxy : ∀ i, x i ≠ y i)
    (hsep : ∀ i j, i ≠ j →
      x i ≠ x j ∧ x i ≠ y j ∧ y i ≠ x j ∧ y i ≠ y j)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates {x i, y i} {x j, y j} ↔
        finRotate 5 i = j ∨ finRotate 5 j = i)) :
    HasTopologicalMinor G K33 := by
  classical

  have hxC (i : Fin 5) : x i ∈ C.vertices :=
    (B i).attachments_subset (hx i)
  have hyC (i : Fin 5) : y i ∈ C.vertices :=
    (B i).attachments_subset (hy i)

  have exu : ∀ i : Fin 5, ∃ k : Fin C.walk.length,
      C.vertexAt k = x i := by
    intro i
    rw [← C.range_vertexAt] at hxC
    exact hxC i

  have exv : ∀ i : Fin 5, ∃ k : Fin C.walk.length,
      C.vertexAt k = y i := by
    intro i
    rw [← C.range_vertexAt] at hyC
    exact hyC i

  choose u hu using exu
  choose v hv using exv

  have huv_ne (i : Fin 5) : u i ≠ v i := by
    intro h
    apply hxy i
    rw [← hu i, ← hv i, h]

  let l : Fin 5 → Fin C.walk.length :=
    fun i => if u i < v i then u i else v i
  let r : Fin 5 → Fin C.walk.length :=
    fun i => if u i < v i then v i else u i

  have hlr (i : Fin 5) : l i < r i := by
    by_cases h : u i < v i
    · simp [l, r, h]
    · have h' : v i < u i := by
        have hn := huv_ne i
        omega
      simpa [l, r, h] using h'

  have hl (i : Fin 5) :
      C.vertexAt (l i) ∈ (B i).attachments := by
    by_cases h : u i < v i
    · simpa [l, h, hu i] using hx i
    · simpa [l, h, hv i] using hy i

  have hr (i : Fin 5) :
      C.vertexAt (r i) ∈ (B i).attachments := by
    by_cases h : u i < v i
    · simpa [r, h, hv i] using hy i
    · simpa [r, h, hu i] using hx i

  have hpair (i : Fin 5) :
      ({C.vertexAt (l i), C.vertexAt (r i)} : Set V) =
        ({x i, y i} : Set V) := by
    by_cases h : u i < v i
    · simp [l, r, h, hu i, hv i]
    · ext z
      simp [l, r, h, hu i, hv i, or_comm]

  have hsep' :
      ∀ i j, i ≠ j →
        l i ≠ l j ∧ l i ≠ r j ∧
          r i ≠ l j ∧ r i ≠ r j := by
    intro i j hij
    obtain ⟨hxx, hxy', hyx, hyy⟩ := hsep i j hij

    have huu : u i ≠ u j := by
      intro h
      apply hxx
      rw [← hu i, ← hu j, h]

    have huv : u i ≠ v j := by
      intro h
      apply hxy'
      rw [← hu i, ← hv j, h]

    have hvu : v i ≠ u j := by
      intro h
      apply hyx
      rw [← hv i, ← hu j, h]

    have hvv : v i ≠ v j := by
      intro h
      apply hyy
      rw [← hv i, ← hv j, h]

    by_cases hi : u i < v i
    · by_cases hj : u j < v j
      · simpa [l, r, hi, hj] using
          (show u i ≠ u j ∧ u i ≠ v j ∧
              v i ≠ u j ∧ v i ≠ v j from
            ⟨huu, huv, hvu, hvv⟩)
      · simpa [l, r, hi, hj] using
          (show u i ≠ v j ∧ u i ≠ u j ∧
              v i ≠ v j ∧ v i ≠ u j from
            ⟨huv, huu, hvv, hvu⟩)
    · by_cases hj : u j < v j
      · simpa [l, r, hi, hj] using
          (show v i ≠ u j ∧ v i ≠ v j ∧
              u i ≠ u j ∧ u i ≠ v j from
            ⟨hvu, hvv, huu, huv⟩)
      · simpa [l, r, hi, hj] using
          (show v i ≠ v j ∧ v i ≠ u j ∧
              u i ≠ v j ∧ u i ≠ u j from
            ⟨hvv, hvu, huv, huu⟩)

  have hAlt' :
      ∀ i j, i ≠ j →
        (C.Alternates
            {C.vertexAt (l i), C.vertexAt (r i)}
            {C.vertexAt (l j), C.vertexAt (r j)} ↔
          finRotate 5 i = j ∨ finRotate 5 j = i) := by
    intro i j hij
    rw [hpair i, hpair j]
    exact hAlt i j hij

  exact C.hasTopologicalMinor_K33_of_five_pair_C5
    B l r hlr hsep' hl hr hAlt'

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor

variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- Interleaving ordered endpoint pairs have no common cycle index. -/
lemma pair_indices_ne_of_alternates
    {i j k l : Fin C.walk.length}
    (hij : i < j) (hkl : k < l)
    (hAlt :
      C.Alternates
        ({C.vertexAt i, C.vertexAt j} : Set V)
        ({C.vertexAt k, C.vertexAt l} : Set V)) :
    i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l := by
  rcases
      (C.alternates_pairs_iff i j k l hij hkl).1 hAlt with h | h
  · omega
  · omega

/-- Two two-element subsets of the cycle that alternate are disjoint.

This is stronger than endpoint distinctness inside each pair: alternation
forces all four endpoints to occur at four distinct cycle positions. -/
lemma disjoint_of_alternates_pairs_on_cycle
    {a b c d : V}
    (ha : a ∈ C.vertices) (hb : b ∈ C.vertices)
    (hc : c ∈ C.vertices) (hd : d ∈ C.vertices)
    (hAlt :
      C.Alternates
        ({a, b} : Set V) ({c, d} : Set V)) :
    Disjoint ({a, b} : Set V) ({c, d} : Set V) := by
  classical
  have hab : a ≠ b :=
    C.left_ne_of_alternates_pair hAlt
  have hcd : c ≠ d :=
    C.left_ne_of_alternates_pair (C.alternates_symm hAlt)

  have ha' := ha
  have hb' := hb
  have hc' := hc
  have hd' := hd
  rw [← C.range_vertexAt] at ha' hb' hc' hd'
  obtain ⟨ia, hia⟩ := ha'
  obtain ⟨ib, hib⟩ := hb'
  obtain ⟨ic, hic⟩ := hc'
  obtain ⟨id, hid⟩ := hd'

  have hiab : ia ≠ ib := by
    intro h
    apply hab
    exact hia.symm.trans ((congrArg C.vertexAt h).trans hib)

  have hicd : ic ≠ id := by
    intro h
    apply hcd
    exact hic.symm.trans ((congrArg C.vertexAt h).trans hid)

  let p₀ : Fin C.walk.length :=
    if ia < ib then ia else ib
  let p₁ : Fin C.walk.length :=
    if ia < ib then ib else ia
  let q₀ : Fin C.walk.length :=
    if ic < id then ic else id
  let q₁ : Fin C.walk.length :=
    if ic < id then id else ic

  have hp : p₀ < p₁ := by
    by_cases h : ia < ib
    · simp [p₀, p₁, h]
    · have hle : ib ≤ ia := le_of_not_gt h
      have hlt : ib < ia :=
        lt_of_le_of_ne hle (Ne.symm hiab)
      simpa [p₀, p₁, h] using hlt

  have hq : q₀ < q₁ := by
    by_cases h : ic < id
    · simp [q₀, q₁, h]
    · have hle : id ≤ ic := le_of_not_gt h
      have hlt : id < ic :=
        lt_of_le_of_ne hle (Ne.symm hicd)
      simpa [q₀, q₁, h] using hlt

  have hpSet :
      ({C.vertexAt p₀, C.vertexAt p₁} : Set V) =
        ({a, b} : Set V) := by
    by_cases h : ia < ib
    · simp [p₀, p₁, h, hia, hib]
    · ext z
      simp [p₀, p₁, h, hia, hib, or_comm]

  have hqSet :
      ({C.vertexAt q₀, C.vertexAt q₁} : Set V) =
        ({c, d} : Set V) := by
    by_cases h : ic < id
    · simp [q₀, q₁, h, hic, hid]
    · ext z
      simp [q₀, q₁, h, hic, hid, or_comm]

  have hAlt' :
      C.Alternates
        ({C.vertexAt p₀, C.vertexAt p₁} : Set V)
        ({C.vertexAt q₀, C.vertexAt q₁} : Set V) := by
    rw [hpSet, hqSet]
    exact hAlt

  have hne :=
    C.pair_indices_ne_of_alternates hp hq hAlt'

  apply Set.disjoint_left.mpr
  intro z hzP hzQ
  rw [← hpSet] at hzP
  rw [← hqSet] at hzQ
  have hzP' :
      z = C.vertexAt p₀ ∨ z = C.vertexAt p₁ := by
    simpa using hzP
  have hzQ' :
      z = C.vertexAt q₀ ∨ z = C.vertexAt q₁ := by
    simpa using hzQ
  rcases hzP' with hp0 | hp1 <;>
    rcases hzQ' with hq0 | hq1
  · exact hne.1
      (C.vertexAt.injective (hp0.symm.trans hq0))
  · exact hne.2.1
      (C.vertexAt.injective (hp0.symm.trans hq1))
  · exact hne.2.2.1
      (C.vertexAt.injective (hp1.symm.trans hq0))
  · exact hne.2.2.2
      (C.vertexAt.injective (hp1.symm.trans hq1))

/-- Consecutive endpoint pairs in a `C₅` crossing family are disjoint. -/
theorem consecutive_endpoint_pairs_disjoint_of_C5
    (B : Fin 5 ↪ C.Bridge)
    (x y : Fin 5 → V)
    (hx : ∀ i, x i ∈ (B i).attachments)
    (hy : ∀ i, y i ∈ (B i).attachments)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates
          ({x i, y i} : Set V)
          ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i)) :
    ∀ i j, i ≠ j →
      (finRotate 5 i = j ∨ finRotate 5 j = i) →
      Disjoint
        ({x i, y i} : Set V)
        ({x j, y j} : Set V) := by
  intro i j hij hcon
  exact C.disjoint_of_alternates_pairs_on_cycle
    ((B i).attachments_subset (hx i))
    ((B i).attachments_subset (hy i))
    ((B j).attachments_subset (hx j))
    ((B j).attachments_subset (hy j))
    ((hAlt i j hij).2 hcon)

/-- An overlap between two distinct endpoint pairs in a `C₅` crossing
family can occur only between nonconsecutive indices. -/
theorem overlap_only_nonconsecutive_of_five_endpoint_C5
    (B : Fin 5 ↪ C.Bridge)
    (x y : Fin 5 → V)
    (hx : ∀ i, x i ∈ (B i).attachments)
    (hy : ∀ i, y i ∈ (B i).attachments)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates
          ({x i, y i} : Set V)
          ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i))
    {i j : Fin 5} (hij : i ≠ j)
    (hov :
      ¬ Disjoint
        ({x i, y i} : Set V)
        ({x j, y j} : Set V)) :
    finRotate 5 i ≠ j ∧ finRotate 5 j ≠ i := by
  constructor
  · intro h
    apply hov
    exact C.consecutive_endpoint_pairs_disjoint_of_C5
      B x y hx hy hAlt i j hij (Or.inl h)
  · intro h
    apply hov
    exact C.consecutive_endpoint_pairs_disjoint_of_C5
      B x y hx hy hAlt i j hij (Or.inr h)

/-- A five-pair `C₅` endpoint family is either globally ten-distinct,
or some nonconsecutive pair of bridges shares a selected endpoint.

Thus all remaining endpoint-overlap analysis is confined to the five
distance-two pairs of the conflict cycle. -/
theorem five_endpoint_C5_distinct_or_nonconsecutive_overlap
    (B : Fin 5 ↪ C.Bridge)
    (x y : Fin 5 → V)
    (hx : ∀ i, x i ∈ (B i).attachments)
    (hy : ∀ i, y i ∈ (B i).attachments)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates
          ({x i, y i} : Set V)
          ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i)) :
    (∀ i j, i ≠ j →
      x i ≠ x j ∧ x i ≠ y j ∧
        y i ≠ x j ∧ y i ≠ y j) ∨
    ∃ i j : Fin 5,
      i ≠ j ∧
      finRotate 5 i ≠ j ∧
      finRotate 5 j ≠ i ∧
      ¬ Disjoint
        ({x i, y i} : Set V)
        ({x j, y j} : Set V) := by
  classical

  by_cases hs :
      ∀ i j, i ≠ j →
        x i ≠ x j ∧ x i ≠ y j ∧
          y i ≠ x j ∧ y i ≠ y j
  · exact Or.inl hs

  · right
    push Not at hs
    obtain ⟨i, j, hij, hbad⟩ := hs

    have hov :
        ¬ Disjoint
          ({x i, y i} : Set V)
          ({x j, y j} : Set V) := by
      intro hd
      have H := Set.disjoint_left.mp hd

      have hxx : x i ≠ x j := by
        intro h
        exact H
          (show x i ∈ ({x i, y i} : Set V) by simp)
          (show x i ∈ ({x j, y j} : Set V) by
            simp [h])

      have hxy : x i ≠ y j := by
        intro h
        exact H
          (show x i ∈ ({x i, y i} : Set V) by simp)
          (show x i ∈ ({x j, y j} : Set V) by
            simp [h])

      have hyx : y i ≠ x j := by
        intro h
        exact H
          (show y i ∈ ({x i, y i} : Set V) by simp)
          (show y i ∈ ({x j, y j} : Set V) by
            simp [h])

      have hyy : y i ≠ y j := by
        intro h
        exact H
          (show y i ∈ ({x i, y i} : Set V) by simp)
          (show y i ∈ ({x j, y j} : Set V) by
            simp [h])

      exact hyy (hbad hxx hxy hyx)

    have hn :=
      C.overlap_only_nonconsecutive_of_five_endpoint_C5
        B x y hx hy hAlt hij hov

    exact ⟨i, j, hij, hn.1, hn.2, hov⟩

/-- For five pairs, distinguish ten distinct endpoints from an overlap of
nonconsecutive pairs. -/
theorem hasTopologicalMinor_K33_or_nonconsecutive_overlap_of_five_endpoint_C5
    (B : Fin 5 ↪ C.Bridge)
    (x y : Fin 5 → V)
    (hx : ∀ i, x i ∈ (B i).attachments)
    (hy : ∀ i, y i ∈ (B i).attachments)
    (hxy : ∀ i, x i ≠ y i)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates
          ({x i, y i} : Set V)
          ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i)) :
    HasTopologicalMinor G K33 ∨
    ∃ i j : Fin 5,
      i ≠ j ∧
      finRotate 5 i ≠ j ∧
      finRotate 5 j ≠ i ∧
      ¬ Disjoint
        ({x i, y i} : Set V)
        ({x j, y j} : Set V) := by
  rcases
      C.five_endpoint_C5_distinct_or_nonconsecutive_overlap
        B x y hx hy hAlt with hsep | hov
  · exact Or.inl
      (C.hasTopologicalMinor_K33_of_five_endpoint_C5
        B x y hx hy hxy hsep hAlt)
  · exact Or.inr hov

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor

variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- Distinct vertices of `C₅` have different cyclic neighborhoods. -/
private lemma exists_C5_separating_neighbor
    (i j : Fin 5) (hij : i ≠ j) :
    ∃ k : Fin 5,
      k ≠ i ∧ k ≠ j ∧
      (((finRotate 5 i = k ∨ finRotate 5 k = i) ∧
          ¬ (finRotate 5 j = k ∨ finRotate 5 k = j)) ∨
        ((finRotate 5 j = k ∨ finRotate 5 k = j) ∧
          ¬ (finRotate 5 i = k ∨ finRotate 5 k = i))) := by
  fin_cases i <;> fin_cases j <;>
    simp_all [finRotate_apply] <;> decide

theorem five_endpoint_pair_sets_injective_of_C5
    (x y : Fin 5 → V)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates ({x i, y i} : Set V) ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i)) :
    Function.Injective (fun i : Fin 5 => ({x i, y i} : Set V)) := by
  intro i j heq
  change ({x i, y i} : Set V) = ({x j, y j} : Set V) at heq
  by_contra hij
  obtain ⟨k, hki, hkj, hsep⟩ :=
    exists_C5_separating_neighbor i j hij
  rcases hsep with ⟨hik, hjk⟩ | ⟨hjk, hik⟩
  · have hi :=
      (hAlt i k hki.symm).2 hik
    have hj : C.Alternates ({x j, y j} : Set V)
        ({x k, y k} : Set V) := by
      simpa only [← heq] using hi
    exact hjk ((hAlt j k hkj.symm).1 hj)
  · have hj :=
      (hAlt j k hkj.symm).2 hjk
    have hi : C.Alternates ({x i, y i} : Set V)
        ({x k, y k} : Set V) := by
      simpa only [heq] using hj
    exact hik ((hAlt i k hki.symm).1 hi)

/-- Every selected pair in an exact `C₅` crossing family has two distinct
endpoints. This follows already from alternation with its successor. -/
theorem five_endpoint_pair_ne_of_C5
    (x y : Fin 5 → V)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates
          ({x i, y i} : Set V)
          ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i)) :
    ∀ i, x i ≠ y i := by
  intro i

  have hs :
      i ≠ finRotate 5 i := by
    fin_cases i <;> decide

  have h :
      C.Alternates
        ({x i, y i} : Set V)
        ({x (finRotate 5 i), y (finRotate 5 i)} : Set V) :=
    (hAlt i (finRotate 5 i) hs).2 (Or.inl rfl)

  exact C.left_ne_of_alternates_pair h

/-- Two different labels in a `C₅` endpoint family cannot identify both
selected endpoints, either with the same orientation or with reversed
orientation. -/
theorem no_double_endpoint_overlap_of_C5
    (x y : Fin 5 → V)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates
          ({x i, y i} : Set V)
          ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i))
    {i j : Fin 5} (hij : i ≠ j) :
    ¬ ((x i = x j ∧ y i = y j) ∨
       (x i = y j ∧ y i = x j)) := by
  intro h

  have hset :
      ({x i, y i} : Set V) =
        ({x j, y j} : Set V) := by
    rcases h with ⟨hxx, hyy⟩ | ⟨hxy, hyx⟩
    · ext z
      simp [hxx, hyy]
    · ext z
      simp [hxy, hyx, or_comm]

  exact hij
    (C.five_endpoint_pair_sets_injective_of_C5
      x y hAlt hset)

/-- If two different selected pairs share one endpoint, they cannot share
the other endpoint as well. Thus every genuine overlap of selected pairs
in an exact `C₅` family is a single-endpoint overlap. -/
theorem second_endpoint_ne_of_common_first_C5
    (x y : Fin 5 → V)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates
          ({x i, y i} : Set V)
          ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i))
    {i j : Fin 5} (hij : i ≠ j)
    (hxx : x i = x j) :
    y i ≠ y j := by
  intro hyy
  exact C.no_double_endpoint_overlap_of_C5
    x y hAlt hij (Or.inl ⟨hxx, hyy⟩)

/-- The same single-overlap conclusion for the crossed orientation. -/
theorem second_endpoint_ne_of_crossed_common_C5
    (x y : Fin 5 → V)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates
          ({x i, y i} : Set V)
          ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i))
    {i j : Fin 5} (hij : i ≠ j)
    (hxy : x i = y j) :
    y i ≠ x j := by
  intro hyx
  exact C.no_double_endpoint_overlap_of_C5
    x y hAlt hij (Or.inr ⟨hxy, hyx⟩)

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle.Bridge.Route

universe u
open _root_.SimpleGraph
open TopologicalMinor

variable {V : Type u} {G : SimpleGraph V} {C : Cycle G}
variable {B D : C.Bridge} {a z b : V}

/-- Routes in distinct bridges sharing exactly one endpoint concatenate
to a simple path when their other endpoints are distinct. -/
theorem append_isPath_of_common_endpoint
    (P : B.Route a z) (Q : D.Route z b)
    (hBD : B ≠ D) (hab : a ≠ b) :
    (P.walk.append Q.walk).IsPath := by
  apply P.isPath.append_of_common_eq Q.isPath
  intro x hxP hxQ
  rcases P.common_vertex_is_endpoint Q hBD hxP hxQ with ⟨hP, hQ⟩
  rcases hP with rfl | rfl
  · rcases hQ with h | h
    · exact (P.endpoints_ne h).elim
    · exact (hab h).elim
  · rcases hQ with h | h
    · rfl
    · exact (Q.endpoints_ne h).elim

/-- The concatenated route meets the cycle only at its two outer endpoints
and at the common endpoint. -/
lemma mem_cycle_append_iff
    (P : B.Route a z) (Q : D.Route z b) {x : V}
    (hx : x ∈ (P.walk.append Q.walk).support) :
    x ∈ C.vertices ↔ x = a ∨ x = z ∨ x = b := by
  constructor
  · intro hc
    rcases (Walk.mem_support_append_iff P.walk Q.walk).mp hx with hp | hq
    · rcases (P.on_cycle_iff_endpoint hp).mp hc with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases (Q.on_cycle_iff_endpoint hq).mp hc with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  · rintro (rfl | rfl | rfl)
    · exact B.attachments_subset P.left_attachment
    · exact B.attachments_subset P.right_attachment
    · exact D.attachments_subset Q.right_attachment

/-- The common endpoint is the only cycle vertex that can be internal
to the concatenated path. -/
lemma internal_cycle_eq_common
    (P : B.Route a z) (Q : D.Route z b) {x : V}
    (hx : x ∈ internalVertexSet (P.walk.append Q.walk))
    (hc : x ∈ C.vertices) : x = z := by
  rcases (P.mem_cycle_append_iff Q hx.1).mp hc with h | h | h
  · exact (hx.2.1 h).elim
  · exact h
  · exact (hx.2.2 h).elim

end GraphFormalization.CycleBridge.Cycle.Bridge.Route

namespace GraphFormalization.CycleBridge.Cycle

universe u
open _root_.SimpleGraph
open TopologicalMinor

variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- If two distinct `C₅` endpoint pairs share their first endpoint, their
two bridge routes splice to a simple path between the remaining endpoints.
The shared endpoint is its unique internal cycle vertex. -/
theorem exists_spliced_path_of_common_first_C5
    (B : Fin 5 ↪ C.Bridge)
    (x y : Fin 5 → V)
    (hx : ∀ i, x i ∈ (B i).attachments)
    (hy : ∀ i, y i ∈ (B i).attachments)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates ({x i, y i} : Set V) ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i))
    {i j : Fin 5} (hij : i ≠ j) (hxx : x i = x j) :
    ∃ p : G.Walk (y i) (y j),
      p.IsPath ∧
      x i ∈ internalVertexSet p ∧
      ∀ z, z ∈ internalVertexSet p →
        z ∈ C.vertices → z = x i := by
  have hpair := C.five_endpoint_pair_ne_of_C5 x y hAlt
  have hBD : B i ≠ B j := fun h => hij (B.injective h)
  have hyij : y i ≠ y j :=
    C.second_endpoint_ne_of_common_first_C5 x y hAlt hij hxx

  let P := (B i).route (hy i) (hx i) (hpair i).symm
  let Q : (B j).Route (x i) (y j) := by
    rw [hxx]
    exact (B j).route (hx j) (hy j) (hpair j)

  let p := P.walk.append Q.walk
  have hp : p.IsPath :=
    P.append_isPath_of_common_endpoint Q hBD hyij

  have hright : x i ≠ y j := by
    intro h
    exact hpair j (hxx.symm.trans h)

  have hz :
      x i ∈ internalVertexSet p := by
    refine ⟨?_, hpair i, hright⟩
    exact (Walk.mem_support_append_iff P.walk Q.walk).2
      (Or.inl P.walk.end_mem_support)

  refine ⟨p, hp, hz, ?_⟩
  intro z hz' hzC
  exact P.internal_cycle_eq_common Q hz' hzC

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle

universe u
open _root_.SimpleGraph
open TopologicalMinor

variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- The standard nine-point single-overlap `C₅` word
`(0/2),1,4,0,3,4,2,3,1` contains a subdivision of `K₃,₃`. -/
theorem hasTopologicalMinor_K33_of_nine_point_C5_overlap_02
    (f : Fin 9 ↪o Fin C.walk.length) (B : Fin 5 ↪ C.Bridge)
    (h03 : C.vertexAt (f 0) ∈ (B 0).attachments ∧ C.vertexAt (f 3) ∈ (B 0).attachments)
    (h18 : C.vertexAt (f 1) ∈ (B 1).attachments ∧ C.vertexAt (f 8) ∈ (B 1).attachments)
    (h60 : C.vertexAt (f 6) ∈ (B 2).attachments ∧ C.vertexAt (f 0) ∈ (B 2).attachments)
    (h47 : C.vertexAt (f 4) ∈ (B 3).attachments ∧ C.vertexAt (f 7) ∈ (B 3).attachments)
    (h25 : C.vertexAt (f 2) ∈ (B 4).attachments ∧ C.vertexAt (f 5) ∈ (B 4).attachments) :
    HasTopologicalMinor G K33 := by
  classical

  let a : Fin 9 ↪ V := f.toEmbedding.trans C.vertexAt
  have ha (i : Fin 9) : a i ∈ C.vertices := C.vertexAt_mem (f i)
  have hne (i j : Fin 9) (h : i ≠ j) : a i ≠ a j := a.injective.ne h

  let P0 := (B 0).route h03.1 h03.2 (hne 0 3 (by decide))
  let P1 := (B 1).route h18.1 h18.2 (hne 1 8 (by decide))
  let P2 := (B 2).route h60.1 h60.2 (hne 6 0 (by decide))
  let P3 := (B 3).route h47.1 h47.2 (hne 4 7 (by decide))
  let P4 := (B 4).route h25.1 h25.2 (hne 2 5 (by decide))

  let A01 := C.forwardArc (f 0) (f 1) (f.monotone (by decide))
  let A12 := C.forwardArc (f 1) (f 2) (f.monotone (by decide))
  let A23 := C.forwardArc (f 2) (f 3) (f.monotone (by decide))
  let A34 := C.forwardArc (f 3) (f 4) (f.monotone (by decide))
  let A45 := C.forwardArc (f 4) (f 5) (f.monotone (by decide))
  let A56 := C.forwardArc (f 5) (f 6) (f.monotone (by decide))
  let A78 := C.forwardArc (f 7) (f 8) (f.monotone (by decide))

  have hP2A56 {x : V} (hxP : x ∈ P2.walk.reverse.support)
      (hxA : x ∈ A56.reverse.support) : x = a 6 := by
    have hxP' : x ∈ P2.walk.support := by
      simpa only [Walk.support_reverse, List.mem_reverse] using hxP
    have hxA' : x ∈ A56.support := by
      simpa only [Walk.support_reverse, List.mem_reverse] using hxA
    have hxC : x ∈ C.vertices := by
      obtain ⟨t, _, _, he⟩ := C.mem_forwardArc_support _ hxA'
      exact he ▸ C.vertexAt_mem t
    rcases (P2.on_cycle_iff_endpoint hxP').mp hxC with h6 | h0
    · exact h6
    · subst x
      obtain ⟨t, h5t, _, he⟩ := C.mem_forwardArc_support _ hxA'
      have ht0 : t = f 0 := by
        apply C.vertexAt.injective
        simpa [a] using he
      subst t
      exact (not_le_of_gt (f.strictMono (show (0 : Fin 9) < 5 by decide)) h5t).elim

  let U := P2.walk.reverse.append A56.reverse
  have hU : U.IsPath := by
    apply P2.isPath.reverse.append_of_common_eq
      (C.forwardArc_isPath (f 5) (f 6) (f.monotone (by decide))).reverse
    intro x hxP hxA
    exact hP2A56 hxP hxA

  have hP1A78 {x : V} (hxP : x ∈ P1.walk.support)
      (hxA : x ∈ A78.reverse.support) : x = a 8 := by
    have hxA' : x ∈ A78.support := by
      simpa only [Walk.support_reverse, List.mem_reverse] using hxA
    have hxC : x ∈ C.vertices := by
      obtain ⟨t, _, _, he⟩ := C.mem_forwardArc_support _ hxA'
      exact he ▸ C.vertexAt_mem t
    rcases (P1.on_cycle_iff_endpoint hxP).mp hxC with h1 | h8
    · subst x
      obtain ⟨t, h7t, _, he⟩ := C.mem_forwardArc_support _ hxA'
      have ht1 : t = f 1 := by
        apply C.vertexAt.injective
        simpa [a] using he
      subst t
      exact (not_le_of_gt (f.strictMono (show (1 : Fin 9) < 7 by decide)) h7t).elim
    · exact h8

  let V1 := P1.walk.append A78.reverse
  have hV1 : V1.IsPath := by
    apply P1.isPath.append_of_common_eq
      (C.forwardArc_isPath (f 7) (f 8) (f.monotone (by decide))).reverse
    intro x hxP hxA
    exact hP1A78 hxP hxA

  have h13B : B 1 ≠ B 3 :=
    fun h => (show (1 : Fin 5) ≠ 3 by decide) (B.injective h)

  have hP1P3 {x : V} (hx1 : x ∈ P1.walk.support)
      (hx3 : x ∈ P3.walk.support) : False := by
    by_cases hxC : x ∈ C.vertices
    · rcases (P1.on_cycle_iff_endpoint hx1).mp hxC with h1 | h8 <;>
        rcases (P3.on_cycle_iff_endpoint hx3).mp hxC with h4 | h7
      · apply hne 1 4 (by decide); simpa [a] using h1.symm.trans h4
      · apply hne 1 7 (by decide); simpa [a] using h1.symm.trans h7
      · apply hne 8 4 (by decide); simpa [a] using h8.symm.trans h4
      · apply hne 8 7 (by decide); simpa [a] using h8.symm.trans h7
    · have hx1I : x ∈ (B 1).interior :=
        P1.internal_mem x hx1
          (fun h => hxC (h.symm ▸ ha 1)) (fun h => hxC (h.symm ▸ ha 8))
      have hx3I : x ∈ (B 3).interior :=
        P3.internal_mem x hx3
          (fun h => hxC (h.symm ▸ ha 4)) (fun h => hxC (h.symm ▸ ha 7))
      exact Set.disjoint_left.mp (Bridge.interiors_disjoint h13B) hx1I hx3I

  have hV1P3 {x : V} (hxV : x ∈ V1.support)
      (hxP : x ∈ P3.walk.reverse.support) : x = a 7 := by
    have hxP' : x ∈ P3.walk.support := by
      simpa only [Walk.support_reverse, List.mem_reverse] using hxP
    rcases (Walk.mem_support_append_iff _ _).mp hxV with hx1 | hx78
    · exact (hP1P3 hx1 hxP').elim
    · have hx78' : x ∈ A78.support := by
        simpa only [Walk.support_reverse, List.mem_reverse] using hx78
      have hxC : x ∈ C.vertices := by
        obtain ⟨t, _, _, he⟩ := C.mem_forwardArc_support _ hx78'
        exact he ▸ C.vertexAt_mem t
      rcases (P3.on_cycle_iff_endpoint hxP').mp hxC with h4 | h7
      · subst x
        obtain ⟨t, h7t, _, he⟩ := C.mem_forwardArc_support _ hx78'
        have ht4 : t = f 4 := by
          apply C.vertexAt.injective
          simpa [a] using he
        subst t
        exact (not_le_of_gt (f.strictMono (show (4 : Fin 9) < 7 by decide)) h7t).elim
      · exact h7

  let Vp := V1.append P3.walk.reverse
  have hV : Vp.IsPath := by
    apply hV1.append_of_common_eq P3.isPath.reverse
    intro x hxV hxP
    exact hV1P3 hxV hxP

  let g : Fin 7 ↪ Fin 9 := ⟨![0, 1, 2, 3, 4, 5, 7], by decide⟩
  let jn : Fin 3 ↪ Fin 9 := ⟨![6, 8, 7], by decide⟩
  let region (t : Fin 15) (x : V) : Prop :=
    if ht : t.val < 7 then
      ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧ C.vertexAt k = x
    else if _ : t.val < 12 then
      x ∈ (B ⟨t.val - 7, by omega⟩).interior
    else
      x = a (jn ⟨t.val - 12, by have := t.isLt; omega⟩)

  have gap_on_cycle {s : Fin 9} {x : V}
      (hx : ∃ k, C.Gap f s k ∧ C.vertexAt k = x) : x ∈ C.vertices := by
    obtain ⟨k, _, rfl⟩ := hx
    exact C.vertexAt_mem k

  have gap_avoids {s : Fin 9} {x : V}
      (hx : ∃ k, C.Gap f s k ∧ C.vertexAt k = x) (r : Fin 9) :
      x ≠ a r := by
    rintro rfl
    obtain ⟨k, hk, he⟩ := hx
    apply C.gap_avoids_marked f s r hk
    apply C.vertexAt.injective
    simpa [a] using he

  have hdisj {t u : Fin 15} (htu : t ≠ u) {x : V}
      (htx : region t x) (hux : region u x) : False := by
    by_cases ht7 : t.val < 7
    · have htxG : ∃ k, C.Gap f (g ⟨t.val, ht7⟩) k ∧ C.vertexAt k = x := by
        simpa [region, ht7] using htx
      by_cases hu7 : u.val < 7
      · have huxG : ∃ k, C.Gap f (g ⟨u.val, hu7⟩) k ∧ C.vertexAt k = x := by
          simpa [region, hu7] using hux
        obtain ⟨k, hk, hkx⟩ := htxG
        obtain ⟨l, hl, hlx⟩ := huxG
        have hkl : k = l := C.vertexAt.injective (hkx.trans hlx.symm)
        subst l
        have hgu : g ⟨t.val, ht7⟩ ≠ g ⟨u.val, hu7⟩ := by
          intro he
          have hv : t.val = u.val := by
            simpa using congrArg Fin.val (g.injective he)
          exact htu (Fin.ext hv)
        exact C.gap_disjoint f hgu hk hl
      · by_cases hu12 : u.val < 12
        · have huxI : x ∈ (B ⟨u.val - 7, by omega⟩).interior := by
            simpa [region, hu7, hu12] using hux
          exact (B _).interior_not_on_cycle huxI (gap_on_cycle htxG)
        · have huxJ :
              x = a (jn ⟨u.val - 12, by have := u.isLt; omega⟩) := by
            simpa [region, hu7, hu12] using hux
          exact (gap_avoids htxG _) huxJ
    · by_cases ht12 : t.val < 12
      · have htxI : x ∈ (B ⟨t.val - 7, by omega⟩).interior := by
          simpa [region, ht7, ht12] using htx
        by_cases hu7 : u.val < 7
        · have huxG : ∃ k, C.Gap f (g ⟨u.val, hu7⟩) k ∧ C.vertexAt k = x := by
            simpa [region, hu7] using hux
          exact (B _).interior_not_on_cycle htxI (gap_on_cycle huxG)
        · by_cases hu12 : u.val < 12
          · have huxI : x ∈ (B ⟨u.val - 7, by omega⟩).interior := by
              simpa [region, hu7, hu12] using hux
            have hB := B.injective (Bridge.eq_of_common_interior htxI huxI)
            have hv := congrArg Fin.val hB
            apply htu
            apply Fin.ext
            change t.val = u.val
            change t.val - 7 = u.val - 7 at hv
            omega
          · have huxJ :
                x = a (jn ⟨u.val - 12, by have := u.isLt; omega⟩) := by
              simpa [region, hu7, hu12] using hux
            exact (B _).interior_not_on_cycle htxI (huxJ ▸ ha _)
      · have htxJ :
            x = a (jn ⟨t.val - 12, by have := t.isLt; omega⟩) := by
          simpa [region, ht7, ht12] using htx
        by_cases hu7 : u.val < 7
        · have huxG : ∃ k, C.Gap f (g ⟨u.val, hu7⟩) k ∧ C.vertexAt k = x := by
            simpa [region, hu7] using hux
          exact (gap_avoids huxG _) htxJ
        · by_cases hu12 : u.val < 12
          · have huxI : x ∈ (B ⟨u.val - 7, by omega⟩).interior := by
              simpa [region, hu7, hu12] using hux
            exact (B _).interior_not_on_cycle huxI (htxJ ▸ ha _)
          · have huxJ :
                x = a (jn ⟨u.val - 12, by have := u.isLt; omega⟩) := by
              simpa [region, hu7, hu12] using hux
            have hj :
                (⟨t.val - 12, by have := t.isLt; omega⟩ : Fin 3) =
                ⟨u.val - 12, by have := u.isLt; omega⟩ := by
              apply jn.injective
              apply a.injective
              exact htxJ.symm.trans huxJ
            have hv := congrArg Fin.val hj
            apply htu
            apply Fin.ext
            change t.val = u.val
            change t.val - 12 = u.val - 12 at hv
            omega

  let ix : Fin 3 ⊕ Fin 3 ↪ Fin 9 :=
    { toFun := Sum.elim ![0, 2, 4] ![1, 3, 5], inj' := by decide }
  let b : Fin 3 ⊕ Fin 3 ↪ V := ix.trans a

  have hix_lt_six (z : Fin 3 ⊕ Fin 3) : (ix z).val < 6 := by
    rcases z with z | z <;> fin_cases z <;> decide
  have hjn_ge_six (r : Fin 3) : 6 ≤ (jn r).val := by
    fin_cases r <;> decide

  have hav (t : Fin 15) {x : V} (hx : region t x) : x ∉ Set.range b := by
    rintro ⟨z, hz⟩
    change a (ix z) = x at hz
    by_cases ht7 : t.val < 7
    · have hxG : ∃ k, C.Gap f (g ⟨t.val, ht7⟩) k ∧ C.vertexAt k = x := by
        simpa [region, ht7] using hx
      exact (gap_avoids hxG (ix z)) hz.symm
    · by_cases ht12 : t.val < 12
      · have hxI : x ∈ (B ⟨t.val - 7, by omega⟩).interior := by
          simpa [region, ht7, ht12] using hx
        exact (B _).interior_not_on_cycle hxI (hz ▸ ha (ix z))
      · let r : Fin 3 := ⟨t.val - 12, by have := t.isLt; omega⟩
        have hxJ : x = a (jn r) := by
          simpa [region, ht7, ht12, r] using hx
        have he : ix z = jn r := by
          apply a.injective
          exact hz.trans hxJ
        have hv := congrArg Fin.val he
        have hlt := hix_lt_six z
        have hge := hjn_ge_six r
        omega

  have hA01 {x : V} (hx : x ∈ internalVertexSet A01) : region 0 x := by
    obtain ⟨k, hik, hkj, hk⟩ := C.internal_forwardArc _ hx
    simpa [region, g, Gap] using
      (show ∃ t, C.Gap f 0 t ∧ C.vertexAt t = x from ⟨k, ⟨hik, hkj⟩, hk⟩)
  have hA12 {x : V} (hx : x ∈ internalVertexSet A12) : region 1 x := by
    obtain ⟨k, hik, hkj, hk⟩ := C.internal_forwardArc _ hx
    simpa [region, g, Gap] using
      (show ∃ t, C.Gap f 1 t ∧ C.vertexAt t = x from ⟨k, ⟨hik, hkj⟩, hk⟩)
  have hA23 {x : V} (hx : x ∈ internalVertexSet A23) : region 2 x := by
    obtain ⟨k, hik, hkj, hk⟩ := C.internal_forwardArc _ hx
    simpa [region, g, Gap] using
      (show ∃ t, C.Gap f 2 t ∧ C.vertexAt t = x from ⟨k, ⟨hik, hkj⟩, hk⟩)
  have hA34 {x : V} (hx : x ∈ internalVertexSet A34) : region 3 x := by
    obtain ⟨k, hik, hkj, hk⟩ := C.internal_forwardArc _ hx
    simpa [region, g, Gap] using
      (show ∃ t, C.Gap f 3 t ∧ C.vertexAt t = x from ⟨k, ⟨hik, hkj⟩, hk⟩)
  have hA45 {x : V} (hx : x ∈ internalVertexSet A45) : region 4 x := by
    obtain ⟨k, hik, hkj, hk⟩ := C.internal_forwardArc _ hx
    simpa [region, g, Gap] using
      (show ∃ t, C.Gap f 4 t ∧ C.vertexAt t = x from ⟨k, ⟨hik, hkj⟩, hk⟩)
  have hA56 {x : V} (hx : x ∈ internalVertexSet A56) : region 5 x := by
    obtain ⟨k, hik, hkj, hk⟩ := C.internal_forwardArc _ hx
    simpa [region, g, Gap] using
      (show ∃ t, C.Gap f 5 t ∧ C.vertexAt t = x from ⟨k, ⟨hik, hkj⟩, hk⟩)
  have hA78 {x : V} (hx : x ∈ internalVertexSet A78) : region 6 x := by
    obtain ⟨k, hik, hkj, hk⟩ := C.internal_forwardArc _ hx
    simpa [region, g, Gap] using
      (show ∃ t, C.Gap f 7 t ∧ C.vertexAt t = x from ⟨k, ⟨hik, hkj⟩, hk⟩)

  have hP0 {x : V} (hx : x ∈ internalVertexSet P0.walk) : region 7 x := by
    simpa [region] using P0.internal_mem x hx.1 hx.2.1 hx.2.2
  have hP1 {x : V} (hx : x ∈ internalVertexSet P1.walk) : region 8 x := by
    simpa [region] using P1.internal_mem x hx.1 hx.2.1 hx.2.2
  have hP2 {x : V} (hx : x ∈ internalVertexSet P2.walk) : region 9 x := by
    simpa [region] using P2.internal_mem x hx.1 hx.2.1 hx.2.2
  have hP3 {x : V} (hx : x ∈ internalVertexSet P3.walk) : region 10 x := by
    simpa [region] using P3.internal_mem x hx.1 hx.2.1 hx.2.2
  have hP4 {x : V} (hx : x ∈ internalVertexSet P4.walk) : region 11 x := by
    simpa [region] using P4.internal_mem x hx.1 hx.2.1 hx.2.2

  have hJ6 : region 12 (a 6) := by simp [region, jn]
  have hJ8 : region 13 (a 8) := by simp [region, jn]
  have hJ7 : region 14 (a 7) := by simp [region, jn]

  have hUloc {x : V} (hx : x ∈ internalVertexSet U) :
      ∃ t ∈ ({5, 9, 12} : Finset (Fin 15)), region t x := by
    change x ∈ internalVertexSet (P2.walk.reverse.append A56.reverse) at hx
    rcases (Walk.mem_support_append_iff _ _).mp hx.1 with hx2 | hx56
    · have hx2' : x ∈ P2.walk.support := by
        simpa only [Walk.support_reverse, List.mem_reverse] using hx2
      by_cases h6 : x = a 6
      · exact ⟨12, by simp, h6.symm ▸ hJ6⟩
      have h0 : x ≠ a 0 := hx.2.1
      exact ⟨9, by simp, hP2 ⟨hx2', h6, h0⟩⟩
    · have hx56' : x ∈ A56.support := by
        simpa only [Walk.support_reverse, List.mem_reverse] using hx56
      by_cases h6 : x = a 6
      · exact ⟨12, by simp, h6.symm ▸ hJ6⟩
      have h5 : x ≠ a 5 := hx.2.2
      exact ⟨5, by simp, hA56 ⟨hx56', h5, h6⟩⟩

  have hVloc {x : V} (hx : x ∈ internalVertexSet Vp) :
      ∃ t ∈ ({6, 8, 10, 13, 14} : Finset (Fin 15)), region t x := by
    change x ∈ internalVertexSet (V1.append P3.walk.reverse) at hx
    rcases (Walk.mem_support_append_iff _ _).mp hx.1 with hxV1 | hx3
    · rcases (Walk.mem_support_append_iff _ _).mp hxV1 with hx1 | hx78
      · by_cases h8 : x = a 8
        · exact ⟨13, by simp, h8.symm ▸ hJ8⟩
        exact ⟨8, by simp, hP1 ⟨hx1, hx.2.1, h8⟩⟩
      · have hx78' : x ∈ A78.support := by
          simpa only [Walk.support_reverse, List.mem_reverse] using hx78
        by_cases h8 : x = a 8
        · exact ⟨13, by simp, h8.symm ▸ hJ8⟩
        by_cases h7 : x = a 7
        · exact ⟨14, by simp, h7.symm ▸ hJ7⟩
        exact ⟨6, by simp, hA78 ⟨hx78', h7, h8⟩⟩
    · have hx3' : x ∈ P3.walk.support := by
        simpa only [Walk.support_reverse, List.mem_reverse] using hx3
      by_cases h7 : x = a 7
      · exact ⟨14, by simp, h7.symm ▸ hJ7⟩
      exact ⟨10, by simp, hP3 ⟨hx3', hx.2.2, h7⟩⟩

  let q : ∀ i j : Fin 3, G.Walk (b (.inl i)) (b (.inr j)) :=
    Fin.cases
      (Fin.cases A01 (Fin.cases P0.walk (Fin.cases U (fun j => j.elim0))))
      (Fin.cases
        (Fin.cases A12.reverse (Fin.cases A23 (Fin.cases P4.walk (fun j => j.elim0))))
        (Fin.cases
          (Fin.cases Vp.reverse
            (Fin.cases A34.reverse (Fin.cases A45 (fun j => j.elim0))))
          (fun i => i.elim0)))

  let labels : Fin 3 → Fin 3 → Finset (Fin 15) :=
    ![
      ![{0}, {7}, {5, 9, 12}],
      ![{1}, {2}, {11}],
      ![{6, 8, 10, 13, 14}, {3}, {4}]
    ]

  have hlabels : ∀ i j k l, (i, j) ≠ (k, l) →
      Disjoint (labels i j) (labels k l) := by decide

  have hq (i j : Fin 3) : (q i j).IsPath := by
    fin_cases i <;> fin_cases j
    · exact C.forwardArc_isPath (f 0) (f 1) (f.monotone (by decide))
    · exact P0.isPath
    · exact hU
    · exact (C.forwardArc_isPath (f 1) (f 2) (f.monotone (by decide))).reverse
    · exact C.forwardArc_isPath (f 2) (f 3) (f.monotone (by decide))
    · exact P4.isPath
    · exact hV.reverse
    · exact (C.forwardArc_isPath (f 3) (f 4) (f.monotone (by decide))).reverse
    · exact C.forwardArc_isPath (f 4) (f 5) (f.monotone (by decide))

  have hloc (i j : Fin 3) {x : V} (hx : x ∈ internalVertexSet (q i j)) :
      ∃ t ∈ labels i j, region t x := by
    fin_cases i <;> fin_cases j
    · exact ⟨0, by simp [labels], hA01 hx⟩
    · exact ⟨7, by simp [labels], hP0 hx⟩
    · exact hUloc hx
    · change x ∈ internalVertexSet A12.reverse at hx
      rw [internalVertexSet_reverse] at hx
      exact ⟨1, by simp [labels], hA12 hx⟩
    · exact ⟨2, by simp [labels], hA23 hx⟩
    · exact ⟨11, by simp [labels], hP4 hx⟩
    · change x ∈ internalVertexSet Vp.reverse at hx
      rw [internalVertexSet_reverse] at hx
      exact hVloc hx
    · change x ∈ internalVertexSet A34.reverse at hx
      rw [internalVertexSet_reverse] at hx
      exact ⟨3, by simp [labels], hA34 hx⟩
    · exact ⟨4, by simp [labels], hA45 hx⟩

  have havoid (i j : Fin 3) {x : V} (hx : x ∈ internalVertexSet (q i j)) :
      x ∉ Set.range b := by
    obtain ⟨t, _, htx⟩ := hloc i j hx
    exact hav t htx

  have hd (i j k l : Fin 3) (hne' : (i, j) ≠ (k, l)) :
      Disjoint (internalVertexSet (q i j)) (internalVertexSet (q k l)) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨t, ht, htx⟩ := hloc i j hx
    obtain ⟨u, hu, hux⟩ := hloc k l hy
    have htu : t ≠ u := by
      intro he
      subst u
      exact Finset.disjoint_left.mp (hlabels i j k l hne') ht hu
    exact hdisj htu htx hux

  exact ⟨Model.ofBipartitePaths b q hq (fun i j _ hx => havoid i j hx) hd⟩

/-- The other nine-point order is the dihedral relabelling
`0 ↔ 2`, `3 ↔ 4`, with `1` fixed. -/
theorem hasTopologicalMinor_K33_of_alternate_nine_point_C5_overlap_02
    (f : Fin 9 ↪o Fin C.walk.length) (B : Fin 5 ↪ C.Bridge)
    (h06 : C.vertexAt (f 0) ∈ (B 0).attachments ∧ C.vertexAt (f 6) ∈ (B 0).attachments)
    (h18 : C.vertexAt (f 1) ∈ (B 1).attachments ∧ C.vertexAt (f 8) ∈ (B 1).attachments)
    (h30 : C.vertexAt (f 3) ∈ (B 2).attachments ∧ C.vertexAt (f 0) ∈ (B 2).attachments)
    (h25 : C.vertexAt (f 2) ∈ (B 3).attachments ∧ C.vertexAt (f 5) ∈ (B 3).attachments)
    (h47 : C.vertexAt (f 4) ∈ (B 4).attachments ∧ C.vertexAt (f 7) ∈ (B 4).attachments) :
    HasTopologicalMinor G K33 := by
  let e : Fin 5 ↪ Fin 5 := ⟨![2, 1, 0, 4, 3], by decide⟩
  apply C.hasTopologicalMinor_K33_of_nine_point_C5_overlap_02 f (e.trans B)
  · exact ⟨by simpa [e] using h30.2, by simpa [e] using h30.1⟩
  · exact ⟨by simpa [e] using h18.1, by simpa [e] using h18.2⟩
  · exact ⟨by simpa [e] using h06.2, by simpa [e] using h06.1⟩
  · exact ⟨by simpa [e] using h47.1, by simpa [e] using h47.2⟩
  · exact ⟨by simpa [e] using h25.1, by simpa [e] using h25.2⟩

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle

universe u
open _root_.SimpleGraph
open TopologicalMinor

variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- Two adjacent endpoint identifications in the complementary `C₅`
still leave a `K₃,₃` subdivision.  The cyclic word is
`(0/2),1,4,(0/3),4,2,3,1`. -/
theorem hasTopologicalMinor_K33_of_eight_point_C5_adjacent_overlaps
    (f : Fin 8 ↪o Fin C.walk.length) (B : Fin 5 ↪ C.Bridge)
    (h03 : C.vertexAt (f 0) ∈ (B 0).attachments ∧
      C.vertexAt (f 3) ∈ (B 0).attachments)
    (h17 : C.vertexAt (f 1) ∈ (B 1).attachments ∧
      C.vertexAt (f 7) ∈ (B 1).attachments)
    (h50 : C.vertexAt (f 5) ∈ (B 2).attachments ∧
      C.vertexAt (f 0) ∈ (B 2).attachments)
    (h36 : C.vertexAt (f 3) ∈ (B 3).attachments ∧
      C.vertexAt (f 6) ∈ (B 3).attachments)
    (h24 : C.vertexAt (f 2) ∈ (B 4).attachments ∧
      C.vertexAt (f 4) ∈ (B 4).attachments) :
    HasTopologicalMinor G K33 := by
  classical
  let a : Fin 8 ↪ V := f.toEmbedding.trans C.vertexAt
  have ha (i : Fin 8) : a i ∈ C.vertices := C.vertexAt_mem (f i)
  have hne (i j : Fin 8) (h : i ≠ j) : a i ≠ a j := a.injective.ne h

  let P0 := (B 0).route h03.1 h03.2 (hne 0 3 (by decide))
  let P1 := (B 1).route h17.1 h17.2 (hne 1 7 (by decide))
  let P2 := (B 2).route h50.1 h50.2 (hne 5 0 (by decide))
  let P3 := (B 3).route h36.1 h36.2 (hne 3 6 (by decide))
  let P4 := (B 4).route h24.1 h24.2 (hne 2 4 (by decide))

  let A01 := C.forwardArc (f 0) (f 1) (f.monotone (by decide))
  let A12 := C.forwardArc (f 1) (f 2) (f.monotone (by decide))
  let A23 := C.forwardArc (f 2) (f 3) (f.monotone (by decide))
  let A45 := C.forwardArc (f 4) (f 5) (f.monotone (by decide))
  let A56 := C.forwardArc (f 5) (f 6) (f.monotone (by decide))
  let A67 := C.forwardArc (f 6) (f 7) (f.monotone (by decide))

  have hP4A45 {x : V} (hp : x ∈ P4.walk.support)
      (hc : x ∈ A45.support) : x = a 4 := by
    have hxC : x ∈ C.vertices := by
      obtain ⟨t, _, _, he⟩ := C.mem_forwardArc_support _ hc
      exact he ▸ C.vertexAt_mem t
    rcases (P4.on_cycle_iff_endpoint hp).mp hxC with h2 | h4
    · subst x
      obtain ⟨t, h4t, _, he⟩ := C.mem_forwardArc_support _ hc
      have ht : t = f 2 := by
        apply C.vertexAt.injective
        simpa [a] using he
      subst t
      exact (not_le_of_gt (f.strictMono (show (2 : Fin 8) < 4 by decide)) h4t).elim
    · exact h4

  let U := P4.walk.append A45
  have hU : U.IsPath := by
    apply P4.isPath.append_of_common_eq
      (C.forwardArc_isPath (f 4) (f 5) (f.monotone (by decide)))
    intro x hp hc
    exact hP4A45 hp hc

  have hA67P1 {x : V} (hc : x ∈ A67.support)
      (hp : x ∈ P1.walk.reverse.support) : x = a 7 := by
    have hp' : x ∈ P1.walk.support := by
      simpa only [Walk.support_reverse, List.mem_reverse] using hp
    have hxC : x ∈ C.vertices := by
      obtain ⟨t, _, _, he⟩ := C.mem_forwardArc_support _ hc
      exact he ▸ C.vertexAt_mem t
    rcases (P1.on_cycle_iff_endpoint hp').mp hxC with h1 | h7
    · subst x
      obtain ⟨t, h6t, _, he⟩ := C.mem_forwardArc_support _ hc
      have ht : t = f 1 := by
        apply C.vertexAt.injective
        simpa [a] using he
      subst t
      exact (not_le_of_gt (f.strictMono (show (1 : Fin 8) < 6 by decide)) h6t).elim
    · exact h7

  let W := A67.append P1.walk.reverse
  have hW : W.IsPath := by
    apply (C.forwardArc_isPath (f 6) (f 7) (f.monotone (by decide))).append_of_common_eq
      P1.isPath.reverse
    intro x hc hp
    exact hA67P1 hc hp

  let g : Fin 6 ↪ Fin 8 := ⟨![0, 1, 2, 4, 5, 6], by decide⟩
  let jn : Fin 2 ↪ Fin 8 := ⟨![4, 7], by decide⟩
  let region (t : Fin 13) (x : V) : Prop :=
    if ht : t.val < 6 then
      ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧ C.vertexAt k = x
    else if _ : t.val < 11 then x ∈ (B ⟨t.val - 6, by omega⟩).interior
    else x = a (jn ⟨t.val - 11, by have := t.isLt; omega⟩)

  have gapC {s : Fin 8} {x : V}
      (hx : ∃ k, C.Gap f s k ∧ C.vertexAt k = x) : x ∈ C.vertices := by
    obtain ⟨k, _, rfl⟩ := hx
    exact C.vertexAt_mem k
  have gapN {s : Fin 8} {x : V}
      (hx : ∃ k, C.Gap f s k ∧ C.vertexAt k = x) (r : Fin 8) : x ≠ a r := by
    rintro rfl
    obtain ⟨k, hk, he⟩ := hx
    apply C.gap_avoids_marked f s r hk
    apply C.vertexAt.injective
    simpa [a] using he

  have hdisj {t u : Fin 13} (htu : t ≠ u) {x : V}
      (ht : region t x) (hu : region u x) : False := by
    by_cases ht6 : t.val < 6
    · have htG : ∃ k, C.Gap f (g ⟨t.val, ht6⟩) k ∧ C.vertexAt k = x := by
        simpa [region, ht6] using ht
      by_cases hu6 : u.val < 6
      · have huG : ∃ k, C.Gap f (g ⟨u.val, hu6⟩) k ∧ C.vertexAt k = x := by
          simpa [region, hu6] using hu
        obtain ⟨k, hk, hkx⟩ := htG
        obtain ⟨l, hl, hlx⟩ := huG
        have hkl : k = l := C.vertexAt.injective (hkx.trans hlx.symm)
        subst l
        have hgu : g ⟨t.val, ht6⟩ ≠ g ⟨u.val, hu6⟩ := by
          intro h
          have hv : t.val = u.val := by simpa using congrArg Fin.val (g.injective h)
          exact htu (Fin.ext hv)
        exact C.gap_disjoint f hgu hk hl
      · by_cases hu11 : u.val < 11
        · have huI : x ∈ (B ⟨u.val - 6, by omega⟩).interior := by
            simpa [region, hu6, hu11] using hu
          exact (B _).interior_not_on_cycle huI (gapC htG)
        · have huJ : x = a (jn ⟨u.val - 11, by have := u.isLt; omega⟩) := by
            simpa [region, hu6, hu11] using hu
          exact (gapN htG _) huJ
    · by_cases ht11 : t.val < 11
      · have htI : x ∈ (B ⟨t.val - 6, by omega⟩).interior := by
          simpa [region, ht6, ht11] using ht
        by_cases hu6 : u.val < 6
        · have huG : ∃ k, C.Gap f (g ⟨u.val, hu6⟩) k ∧ C.vertexAt k = x := by
            simpa [region, hu6] using hu
          exact (B _).interior_not_on_cycle htI (gapC huG)
        · by_cases hu11 : u.val < 11
          · have huI : x ∈ (B ⟨u.val - 6, by omega⟩).interior := by
              simpa [region, hu6, hu11] using hu
            have hB := B.injective (Bridge.eq_of_common_interior htI huI)
            have hv := congrArg Fin.val hB
            apply htu
            apply Fin.ext
            change t.val = u.val
            change t.val - 6 = u.val - 6 at hv
            omega
          · have huJ : x = a (jn ⟨u.val - 11, by have := u.isLt; omega⟩) := by
              simpa [region, hu6, hu11] using hu
            exact (B _).interior_not_on_cycle htI (huJ ▸ ha _)
      · have htJ : x = a (jn ⟨t.val - 11, by have := t.isLt; omega⟩) := by
          simpa [region, ht6, ht11] using ht
        by_cases hu6 : u.val < 6
        · have huG : ∃ k, C.Gap f (g ⟨u.val, hu6⟩) k ∧ C.vertexAt k = x := by
            simpa [region, hu6] using hu
          exact (gapN huG _) htJ
        · by_cases hu11 : u.val < 11
          · have huI : x ∈ (B ⟨u.val - 6, by omega⟩).interior := by
              simpa [region, hu6, hu11] using hu
            exact (B _).interior_not_on_cycle huI (htJ ▸ ha _)
          · have huJ : x = a (jn ⟨u.val - 11, by have := u.isLt; omega⟩) := by
              simpa [region, hu6, hu11] using hu
            have he :
                (⟨t.val - 11, by have := t.isLt; omega⟩ : Fin 2) =
                ⟨u.val - 11, by have := u.isLt; omega⟩ := by
              apply jn.injective
              apply a.injective
              exact htJ.symm.trans huJ
            have hv := congrArg Fin.val he
            apply htu
            apply Fin.ext
            change t.val = u.val
            change t.val - 11 = u.val - 11 at hv
            omega

  let ix : Fin 3 ⊕ Fin 3 ↪ Fin 8 :=
    { toFun := Sum.elim ![0, 6, 2] ![5, 1, 3], inj' := by decide }
  let b : Fin 3 ⊕ Fin 3 ↪ V := ix.trans a
  have hixjn (z : Fin 3 ⊕ Fin 3) (r : Fin 2) : ix z ≠ jn r := by
    rcases z with z | z <;> fin_cases z <;> fin_cases r <;> decide

  have hav (t : Fin 13) {x : V} (hx : region t x) : x ∉ Set.range b := by
    rintro ⟨z, hz⟩
    change a (ix z) = x at hz
    by_cases ht6 : t.val < 6
    · have hxG : ∃ k, C.Gap f (g ⟨t.val, ht6⟩) k ∧ C.vertexAt k = x := by
        simpa [region, ht6] using hx
      exact (gapN hxG (ix z)) hz.symm
    · by_cases ht11 : t.val < 11
      · have hxI : x ∈ (B ⟨t.val - 6, by omega⟩).interior := by
          simpa [region, ht6, ht11] using hx
        exact (B _).interior_not_on_cycle hxI (hz ▸ ha _)
      · let r : Fin 2 := ⟨t.val - 11, by have := t.isLt; omega⟩
        have hxJ : x = a (jn r) := by simpa [region, ht6, ht11, r] using hx
        exact hixjn z r (a.injective (hz.trans hxJ))

  have hA01 {x : V} (h : x ∈ internalVertexSet A01) : region 0 x := by
    obtain ⟨k, h0, h1, hk⟩ := C.internal_forwardArc _ h
    exact ⟨k, by simpa [g, Gap] using (show C.Gap f 0 k from ⟨h0, h1⟩), hk⟩
  have hA12 {x : V} (h : x ∈ internalVertexSet A12) : region 1 x := by
    obtain ⟨k, h1, h2, hk⟩ := C.internal_forwardArc _ h
    exact ⟨k, by simpa [g, Gap] using (show C.Gap f 1 k from ⟨h1, h2⟩), hk⟩
  have hA23 {x : V} (h : x ∈ internalVertexSet A23) : region 2 x := by
    obtain ⟨k, h2, h3, hk⟩ := C.internal_forwardArc _ h
    exact ⟨k, by simpa [g, Gap] using (show C.Gap f 2 k from ⟨h2, h3⟩), hk⟩
  have hA45 {x : V} (h : x ∈ internalVertexSet A45) : region 3 x := by
    obtain ⟨k, h4, h5, hk⟩ := C.internal_forwardArc _ h
    exact ⟨k, by simpa [g, Gap] using (show C.Gap f 4 k from ⟨h4, h5⟩), hk⟩
  have hA56 {x : V} (h : x ∈ internalVertexSet A56) : region 4 x := by
    obtain ⟨k, h5, h6, hk⟩ := C.internal_forwardArc _ h
    exact ⟨k, by simpa [g, Gap] using (show C.Gap f 5 k from ⟨h5, h6⟩), hk⟩
  have hA67 {x : V} (h : x ∈ internalVertexSet A67) : region 5 x := by
    obtain ⟨k, h6, h7, hk⟩ := C.internal_forwardArc _ h
    exact ⟨k, by simpa [g, Gap] using (show C.Gap f 6 k from ⟨h6, h7⟩), hk⟩

  have hP0 {x : V} (h : x ∈ internalVertexSet P0.walk) : region 6 x := by
    simpa [region] using P0.internal_mem x h.1 h.2.1 h.2.2
  have hP1 {x : V} (h : x ∈ internalVertexSet P1.walk) : region 7 x := by
    simpa [region] using P1.internal_mem x h.1 h.2.1 h.2.2
  have hP2 {x : V} (h : x ∈ internalVertexSet P2.walk) : region 8 x := by
    simpa [region] using P2.internal_mem x h.1 h.2.1 h.2.2
  have hP3 {x : V} (h : x ∈ internalVertexSet P3.walk) : region 9 x := by
    simpa [region] using P3.internal_mem x h.1 h.2.1 h.2.2
  have hP4 {x : V} (h : x ∈ internalVertexSet P4.walk) : region 10 x := by
    simpa [region] using P4.internal_mem x h.1 h.2.1 h.2.2
  have hJ4 : region 11 (a 4) := by simp [region, jn]
  have hJ7 : region 12 (a 7) := by simp [region, jn]

  have hUloc {x : V} (h : x ∈ internalVertexSet U) :
      ∃ t ∈ ({3, 10, 11} : Finset (Fin 13)), region t x := by
    change x ∈ internalVertexSet (P4.walk.append A45) at h
    rcases (Walk.mem_support_append_iff _ _).mp h.1 with hp | hc
    · by_cases h4 : x = a 4
      · exact ⟨11, by simp, h4.symm ▸ hJ4⟩
      · exact ⟨10, by simp, hP4 ⟨hp, h.2.1, h4⟩⟩
    · by_cases h4 : x = a 4
      · exact ⟨11, by simp, h4.symm ▸ hJ4⟩
      · exact ⟨3, by simp, hA45 ⟨hc, h4, h.2.2⟩⟩

  have hWloc {x : V} (h : x ∈ internalVertexSet W) :
      ∃ t ∈ ({5, 7, 12} : Finset (Fin 13)), region t x := by
    change x ∈ internalVertexSet (A67.append P1.walk.reverse) at h
    rcases (Walk.mem_support_append_iff _ _).mp h.1 with hc | hp
    · by_cases h7 : x = a 7
      · exact ⟨12, by simp, h7.symm ▸ hJ7⟩
      · exact ⟨5, by simp, hA67 ⟨hc, h.2.1, h7⟩⟩
    · have hp' : x ∈ P1.walk.support := by
        simpa only [Walk.support_reverse, List.mem_reverse] using hp
      by_cases h7 : x = a 7
      · exact ⟨12, by simp, h7.symm ▸ hJ7⟩
      · exact ⟨7, by simp, hP1 ⟨hp', h.2.2, h7⟩⟩

  let q : ∀ i j : Fin 3, G.Walk (b (.inl i)) (b (.inr j)) :=
    Fin.cases
      (Fin.cases P2.walk.reverse (Fin.cases A01 (Fin.cases P0.walk (fun j => j.elim0))))
      (Fin.cases
        (Fin.cases A56.reverse (Fin.cases W (Fin.cases P3.walk.reverse (fun j => j.elim0))))
        (Fin.cases
          (Fin.cases U (Fin.cases A12.reverse (Fin.cases A23 (fun j => j.elim0))))
          (fun i => i.elim0)))

  let labels : Fin 3 → Fin 3 → Finset (Fin 13) :=
    ![
      ![{8}, {0}, {6}],
      ![{4}, {5, 7, 12}, {9}],
      ![{3, 10, 11}, {1}, {2}]
    ]
  have hlabels : ∀ i j k l, (i, j) ≠ (k, l) →
      Disjoint (labels i j) (labels k l) := by decide

  have hq (i j : Fin 3) : (q i j).IsPath := by
    fin_cases i <;> fin_cases j
    · exact P2.isPath.reverse
    · exact C.forwardArc_isPath (f 0) (f 1) (f.monotone (by decide))
    · exact P0.isPath
    · exact (C.forwardArc_isPath (f 5) (f 6) (f.monotone (by decide))).reverse
    · exact hW
    · exact P3.isPath.reverse
    · exact hU
    · exact (C.forwardArc_isPath (f 1) (f 2) (f.monotone (by decide))).reverse
    · exact C.forwardArc_isPath (f 2) (f 3) (f.monotone (by decide))

  have hloc (i j : Fin 3) {x : V} (h : x ∈ internalVertexSet (q i j)) :
      ∃ t ∈ labels i j, region t x := by
    fin_cases i <;> fin_cases j
    · change x ∈ internalVertexSet P2.walk.reverse at h
      rw [internalVertexSet_reverse] at h
      exact ⟨8, by simp [labels], hP2 h⟩
    · exact ⟨0, by simp [labels], hA01 h⟩
    · exact ⟨6, by simp [labels], hP0 h⟩
    · change x ∈ internalVertexSet A56.reverse at h
      rw [internalVertexSet_reverse] at h
      exact ⟨4, by simp [labels], hA56 h⟩
    · exact hWloc h
    · change x ∈ internalVertexSet P3.walk.reverse at h
      rw [internalVertexSet_reverse] at h
      exact ⟨9, by simp [labels], hP3 h⟩
    · exact hUloc h
    · change x ∈ internalVertexSet A12.reverse at h
      rw [internalVertexSet_reverse] at h
      exact ⟨1, by simp [labels], hA12 h⟩
    · exact ⟨2, by simp [labels], hA23 h⟩

  have havoid (i j : Fin 3) {x : V} (h : x ∈ internalVertexSet (q i j)) :
      x ∉ Set.range b := by
    obtain ⟨t, _, ht⟩ := hloc i j h
    exact hav t ht

  have hd (i j k l : Fin 3) (hne' : (i, j) ≠ (k, l)) :
      Disjoint (internalVertexSet (q i j)) (internalVertexSet (q k l)) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨t, ht, htx⟩ := hloc i j hx
    obtain ⟨u, hu, hux⟩ := hloc k l hy
    have htu : t ≠ u := by
      intro he
      subst u
      exact Finset.disjoint_left.mp (hlabels i j k l hne') ht hu
    exact hdisj htu htx hux

  exact ⟨Model.ofBipartitePaths b q hq (fun i j _ h => havoid i j h) hd⟩

/-- Two nonadjacent identifications in the complementary `C₅` also leave a
`K₃,₃` subdivision.  The cyclic word is
`(0/2),1,4,0,3,4,2,(3/1)`. -/
theorem hasTopologicalMinor_K33_of_eight_point_C5_nonadjacent_overlaps
    (f : Fin 8 ↪o Fin C.walk.length) (B : Fin 5 ↪ C.Bridge)
    (h03 : C.vertexAt (f 0) ∈ (B 0).attachments ∧
      C.vertexAt (f 3) ∈ (B 0).attachments)
    (h17 : C.vertexAt (f 1) ∈ (B 1).attachments ∧
      C.vertexAt (f 7) ∈ (B 1).attachments)
    (h60 : C.vertexAt (f 6) ∈ (B 2).attachments ∧
      C.vertexAt (f 0) ∈ (B 2).attachments)
    (h47 : C.vertexAt (f 4) ∈ (B 3).attachments ∧
      C.vertexAt (f 7) ∈ (B 3).attachments)
    (h25 : C.vertexAt (f 2) ∈ (B 4).attachments ∧
      C.vertexAt (f 5) ∈ (B 4).attachments) :
    HasTopologicalMinor G K33 := by
  classical
  let a : Fin 8 ↪ V := f.toEmbedding.trans C.vertexAt
  have ha (i : Fin 8) : a i ∈ C.vertices := C.vertexAt_mem (f i)
  have hne (i j : Fin 8) (h : i ≠ j) : a i ≠ a j := a.injective.ne h

  let P0 := (B 0).route h03.1 h03.2 (hne 0 3 (by decide))
  let P1 := (B 1).route h17.1 h17.2 (hne 1 7 (by decide))
  let P2 := (B 2).route h60.1 h60.2 (hne 6 0 (by decide))
  let P3 := (B 3).route h47.1 h47.2 (hne 4 7 (by decide))
  let P4 := (B 4).route h25.1 h25.2 (hne 2 5 (by decide))
  let Q1 := (B 1).route h17.2 h17.1 (hne 7 1 (by decide))

  let A01 := C.forwardArc (f 0) (f 1) (f.monotone (by decide))
  let A12 := C.forwardArc (f 1) (f 2) (f.monotone (by decide))
  let A23 := C.forwardArc (f 2) (f 3) (f.monotone (by decide))
  let A34 := C.forwardArc (f 3) (f 4) (f.monotone (by decide))
  let A45 := C.forwardArc (f 4) (f 5) (f.monotone (by decide))
  let A56 := C.forwardArc (f 5) (f 6) (f.monotone (by decide))

  have hP2A56 {x : V} (hp : x ∈ P2.walk.reverse.support)
      (hc : x ∈ A56.reverse.support) : x = a 6 := by
    have hp' : x ∈ P2.walk.support := by
      simpa only [Walk.support_reverse, List.mem_reverse] using hp
    have hc' : x ∈ A56.support := by
      simpa only [Walk.support_reverse, List.mem_reverse] using hc
    have hxC : x ∈ C.vertices := by
      obtain ⟨t, _, _, he⟩ := C.mem_forwardArc_support _ hc'
      exact he ▸ C.vertexAt_mem t
    rcases (P2.on_cycle_iff_endpoint hp').mp hxC with h6 | h0
    · exact h6
    · subst x
      obtain ⟨t, h5t, _, he⟩ := C.mem_forwardArc_support _ hc'
      have ht : t = f 0 := by
        apply C.vertexAt.injective
        simpa [a] using he
      subst t
      exact (not_le_of_gt (f.strictMono (show (0 : Fin 8) < 5 by decide)) h5t).elim

  let U := P2.walk.reverse.append A56.reverse
  have hU : U.IsPath := by
    apply P2.isPath.reverse.append_of_common_eq
      (C.forwardArc_isPath (f 5) (f 6) (f.monotone (by decide))).reverse
    intro x hp hc
    exact hP2A56 hp hc

  have h31 : B 3 ≠ B 1 :=
    fun h => (show (3 : Fin 5) ≠ 1 by decide) (B.injective h)
  let W := P3.walk.append Q1.walk
  have hW : W.IsPath :=
    P3.append_isPath_of_common_endpoint Q1 h31 (hne 4 1 (by decide))

  let g : Fin 6 ↪ Fin 8 := ⟨![0, 1, 2, 3, 4, 5], by decide⟩
  let jn : Fin 2 ↪ Fin 8 := ⟨![6, 7], by decide⟩
  let region (t : Fin 13) (x : V) : Prop :=
    if ht : t.val < 6 then
      ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧ C.vertexAt k = x
    else if _ : t.val < 11 then x ∈ (B ⟨t.val - 6, by omega⟩).interior
    else x = a (jn ⟨t.val - 11, by have := t.isLt; omega⟩)

  have gapC {s : Fin 8} {x : V}
      (h : ∃ k, C.Gap f s k ∧ C.vertexAt k = x) : x ∈ C.vertices := by
    obtain ⟨k, _, rfl⟩ := h
    exact C.vertexAt_mem k
  have gapN {s : Fin 8} {x : V}
      (h : ∃ k, C.Gap f s k ∧ C.vertexAt k = x) (r : Fin 8) : x ≠ a r := by
    rintro rfl
    obtain ⟨k, hk, he⟩ := h
    apply C.gap_avoids_marked f s r hk
    apply C.vertexAt.injective
    simpa [a] using he

  have hdisj {t u : Fin 13} (htu : t ≠ u) {x : V}
      (ht : region t x) (hu : region u x) : False := by
    by_cases ht6 : t.val < 6
    · have htG : ∃ k, C.Gap f (g ⟨t.val, ht6⟩) k ∧ C.vertexAt k = x := by
        simpa [region, ht6] using ht
      by_cases hu6 : u.val < 6
      · have huG : ∃ k, C.Gap f (g ⟨u.val, hu6⟩) k ∧ C.vertexAt k = x := by
          simpa [region, hu6] using hu
        obtain ⟨k, hk, hkx⟩ := htG
        obtain ⟨l, hl, hlx⟩ := huG
        have hkl : k = l := C.vertexAt.injective (hkx.trans hlx.symm)
        subst l
        have hgu : g ⟨t.val, ht6⟩ ≠ g ⟨u.val, hu6⟩ := by
          intro h
          have hv : t.val = u.val := by simpa using congrArg Fin.val (g.injective h)
          exact htu (Fin.ext hv)
        exact C.gap_disjoint f hgu hk hl
      · by_cases hu11 : u.val < 11
        · have huI : x ∈ (B ⟨u.val - 6, by omega⟩).interior := by
            simpa [region, hu6, hu11] using hu
          exact (B _).interior_not_on_cycle huI (gapC htG)
        · have huJ : x = a (jn ⟨u.val - 11, by have := u.isLt; omega⟩) := by
            simpa [region, hu6, hu11] using hu
          exact (gapN htG _) huJ
    · by_cases ht11 : t.val < 11
      · have htI : x ∈ (B ⟨t.val - 6, by omega⟩).interior := by
          simpa [region, ht6, ht11] using ht
        by_cases hu6 : u.val < 6
        · have huG : ∃ k, C.Gap f (g ⟨u.val, hu6⟩) k ∧ C.vertexAt k = x := by
            simpa [region, hu6] using hu
          exact (B _).interior_not_on_cycle htI (gapC huG)
        · by_cases hu11 : u.val < 11
          · have huI : x ∈ (B ⟨u.val - 6, by omega⟩).interior := by
              simpa [region, hu6, hu11] using hu
            have hB := B.injective (Bridge.eq_of_common_interior htI huI)
            have hv := congrArg Fin.val hB
            apply htu
            apply Fin.ext
            change t.val = u.val
            change t.val - 6 = u.val - 6 at hv
            omega
          · have huJ : x = a (jn ⟨u.val - 11, by have := u.isLt; omega⟩) := by
              simpa [region, hu6, hu11] using hu
            exact (B _).interior_not_on_cycle htI (huJ ▸ ha _)
      · have htJ : x = a (jn ⟨t.val - 11, by have := t.isLt; omega⟩) := by
          simpa [region, ht6, ht11] using ht
        by_cases hu6 : u.val < 6
        · have huG : ∃ k, C.Gap f (g ⟨u.val, hu6⟩) k ∧ C.vertexAt k = x := by
            simpa [region, hu6] using hu
          exact (gapN huG _) htJ
        · by_cases hu11 : u.val < 11
          · have huI : x ∈ (B ⟨u.val - 6, by omega⟩).interior := by
              simpa [region, hu6, hu11] using hu
            exact (B _).interior_not_on_cycle huI (htJ ▸ ha _)
          · have huJ : x = a (jn ⟨u.val - 11, by have := u.isLt; omega⟩) := by
              simpa [region, hu6, hu11] using hu
            have he :
                (⟨t.val - 11, by have := t.isLt; omega⟩ : Fin 2) =
                ⟨u.val - 11, by have := u.isLt; omega⟩ := by
              apply jn.injective
              apply a.injective
              exact htJ.symm.trans huJ
            have hv := congrArg Fin.val he
            apply htu
            apply Fin.ext
            change t.val = u.val
            change t.val - 11 = u.val - 11 at hv
            omega

  let ix : Fin 3 ⊕ Fin 3 ↪ Fin 8 :=
    { toFun := Sum.elim ![2, 0, 4] ![1, 3, 5], inj' := by decide }
  let b : Fin 3 ⊕ Fin 3 ↪ V := ix.trans a
  have hix (z : Fin 3 ⊕ Fin 3) : (ix z).val < 6 := by
    rcases z with z | z <;> fin_cases z <;> decide
  have hjn (r : Fin 2) : 6 ≤ (jn r).val := by fin_cases r <;> decide

  have hav (t : Fin 13) {x : V} (hx : region t x) : x ∉ Set.range b := by
    rintro ⟨z, hz⟩
    change a (ix z) = x at hz
    by_cases ht6 : t.val < 6
    · have hxG : ∃ k, C.Gap f (g ⟨t.val, ht6⟩) k ∧ C.vertexAt k = x := by
        simpa [region, ht6] using hx
      exact (gapN hxG (ix z)) hz.symm
    · by_cases ht11 : t.val < 11
      · have hxI : x ∈ (B ⟨t.val - 6, by omega⟩).interior := by
          simpa [region, ht6, ht11] using hx
        exact (B _).interior_not_on_cycle hxI (hz ▸ ha _)
      · let r : Fin 2 := ⟨t.val - 11, by have := t.isLt; omega⟩
        have hxJ : x = a (jn r) := by simpa [region, ht6, ht11, r] using hx
        have he : ix z = jn r := a.injective (hz.trans hxJ)
        have hv := congrArg Fin.val he
        have h1 := hix z
        have h2 := hjn r
        omega

  have hA01 {x : V} (h : x ∈ internalVertexSet A01) : region 0 x := by
    obtain ⟨k, h0, h1, hk⟩ := C.internal_forwardArc _ h
    simpa [region, g, Gap] using
      (show ∃ t, C.Gap f 0 t ∧ C.vertexAt t = x from ⟨k, ⟨h0, h1⟩, hk⟩)
  have hA12 {x : V} (h : x ∈ internalVertexSet A12) : region 1 x := by
    obtain ⟨k, h1, h2, hk⟩ := C.internal_forwardArc _ h
    simpa [region, g, Gap] using
      (show ∃ t, C.Gap f 1 t ∧ C.vertexAt t = x from ⟨k, ⟨h1, h2⟩, hk⟩)
  have hA23 {x : V} (h : x ∈ internalVertexSet A23) : region 2 x := by
    obtain ⟨k, h2, h3, hk⟩ := C.internal_forwardArc _ h
    simpa [region, g, Gap] using
      (show ∃ t, C.Gap f 2 t ∧ C.vertexAt t = x from ⟨k, ⟨h2, h3⟩, hk⟩)
  have hA34 {x : V} (h : x ∈ internalVertexSet A34) : region 3 x := by
    obtain ⟨k, h3, h4, hk⟩ := C.internal_forwardArc _ h
    simpa [region, g, Gap] using
      (show ∃ t, C.Gap f 3 t ∧ C.vertexAt t = x from ⟨k, ⟨h3, h4⟩, hk⟩)
  have hA45 {x : V} (h : x ∈ internalVertexSet A45) : region 4 x := by
    obtain ⟨k, h4, h5, hk⟩ := C.internal_forwardArc _ h
    simpa [region, g, Gap] using
      (show ∃ t, C.Gap f 4 t ∧ C.vertexAt t = x from ⟨k, ⟨h4, h5⟩, hk⟩)
  have hA56 {x : V} (h : x ∈ internalVertexSet A56) : region 5 x := by
    obtain ⟨k, h5, h6, hk⟩ := C.internal_forwardArc _ h
    simpa [region, g, Gap] using
      (show ∃ t, C.Gap f 5 t ∧ C.vertexAt t = x from ⟨k, ⟨h5, h6⟩, hk⟩)

  have hP0 {x : V} (h : x ∈ internalVertexSet P0.walk) : region 6 x := by
    simpa [region] using P0.internal_mem x h.1 h.2.1 h.2.2
  have hQ1 {x : V} (h : x ∈ internalVertexSet Q1.walk) : region 7 x := by
    simpa [region] using Q1.internal_mem x h.1 h.2.1 h.2.2
  have hP2 {x : V} (h : x ∈ internalVertexSet P2.walk) : region 8 x := by
    simpa [region] using P2.internal_mem x h.1 h.2.1 h.2.2
  have hP3 {x : V} (h : x ∈ internalVertexSet P3.walk) : region 9 x := by
    simpa [region] using P3.internal_mem x h.1 h.2.1 h.2.2
  have hP4 {x : V} (h : x ∈ internalVertexSet P4.walk) : region 10 x := by
    simpa [region] using P4.internal_mem x h.1 h.2.1 h.2.2
  have hJ6 : region 11 (a 6) := by simp [region, jn]
  have hJ7 : region 12 (a 7) := by simp [region, jn]

  have hUloc {x : V} (h : x ∈ internalVertexSet U) :
      ∃ t ∈ ({5, 8, 11} : Finset (Fin 13)), region t x := by
    change x ∈ internalVertexSet (P2.walk.reverse.append A56.reverse) at h
    rcases (Walk.mem_support_append_iff _ _).mp h.1 with hp | hc
    · have hp' : x ∈ P2.walk.support := by
        simpa only [Walk.support_reverse, List.mem_reverse] using hp
      by_cases h6 : x = a 6
      · exact ⟨11, by simp, h6.symm ▸ hJ6⟩
      · exact ⟨8, by simp, hP2 ⟨hp', h6, h.2.1⟩⟩
    · have hc' : x ∈ A56.support := by
        simpa only [Walk.support_reverse, List.mem_reverse] using hc
      by_cases h6 : x = a 6
      · exact ⟨11, by simp, h6.symm ▸ hJ6⟩
      · exact ⟨5, by simp, hA56 ⟨hc', h.2.2, h6⟩⟩

  have hWloc {x : V} (h : x ∈ internalVertexSet W) :
      ∃ t ∈ ({7, 9, 12} : Finset (Fin 13)), region t x := by
    change x ∈ internalVertexSet (P3.walk.append Q1.walk) at h
    rcases (Walk.mem_support_append_iff _ _).mp h.1 with h3 | h1
    · by_cases h7 : x = a 7
      · exact ⟨12, by simp, h7.symm ▸ hJ7⟩
      · exact ⟨9, by simp, hP3 ⟨h3, h.2.1, h7⟩⟩
    · by_cases h7 : x = a 7
      · exact ⟨12, by simp, h7.symm ▸ hJ7⟩
      · exact ⟨7, by simp, hQ1 ⟨h1, h7, h.2.2⟩⟩

  let q : ∀ i j : Fin 3, G.Walk (b (.inl i)) (b (.inr j)) :=
    Fin.cases
      (Fin.cases A12.reverse (Fin.cases A23 (Fin.cases P4.walk (fun j => j.elim0))))
      (Fin.cases
        (Fin.cases A01 (Fin.cases P0.walk (Fin.cases U (fun j => j.elim0))))
        (Fin.cases
          (Fin.cases W (Fin.cases A34.reverse (Fin.cases A45 (fun j => j.elim0))))
          (fun i => i.elim0)))

  let labels : Fin 3 → Fin 3 → Finset (Fin 13) :=
    ![
      ![{1}, {2}, {10}],
      ![{0}, {6}, {5, 8, 11}],
      ![{7, 9, 12}, {3}, {4}]
    ]
  have hlabels : ∀ i j k l, (i, j) ≠ (k, l) →
      Disjoint (labels i j) (labels k l) := by decide

  have hq (i j : Fin 3) : (q i j).IsPath := by
    fin_cases i <;> fin_cases j
    · exact (C.forwardArc_isPath (f 1) (f 2) (f.monotone (by decide))).reverse
    · exact C.forwardArc_isPath (f 2) (f 3) (f.monotone (by decide))
    · exact P4.isPath
    · exact C.forwardArc_isPath (f 0) (f 1) (f.monotone (by decide))
    · exact P0.isPath
    · exact hU
    · exact hW
    · exact (C.forwardArc_isPath (f 3) (f 4) (f.monotone (by decide))).reverse
    · exact C.forwardArc_isPath (f 4) (f 5) (f.monotone (by decide))

  have hloc (i j : Fin 3) {x : V} (h : x ∈ internalVertexSet (q i j)) :
      ∃ t ∈ labels i j, region t x := by
    fin_cases i <;> fin_cases j
    · change x ∈ internalVertexSet A12.reverse at h
      rw [internalVertexSet_reverse] at h
      exact ⟨1, by simp [labels], hA12 h⟩
    · exact ⟨2, by simp [labels], hA23 h⟩
    · exact ⟨10, by simp [labels], hP4 h⟩
    · exact ⟨0, by simp [labels], hA01 h⟩
    · exact ⟨6, by simp [labels], hP0 h⟩
    · exact hUloc h
    · exact hWloc h
    · change x ∈ internalVertexSet A34.reverse at h
      rw [internalVertexSet_reverse] at h
      exact ⟨3, by simp [labels], hA34 h⟩
    · exact ⟨4, by simp [labels], hA45 h⟩

  have havoid (i j : Fin 3) {x : V} (h : x ∈ internalVertexSet (q i j)) :
      x ∉ Set.range b := by
    obtain ⟨t, _, ht⟩ := hloc i j h
    exact hav t ht

  have hd (i j k l : Fin 3) (hne' : (i, j) ≠ (k, l)) :
      Disjoint (internalVertexSet (q i j)) (internalVertexSet (q k l)) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨t, ht, htx⟩ := hloc i j hx
    obtain ⟨u, hu, hux⟩ := hloc k l hy
    have htu : t ≠ u := by
      intro he
      subst u
      exact Finset.disjoint_left.mp (hlabels i j k l hne') ht hu
    exact hdisj htu htx hux

  exact ⟨Model.ofBipartitePaths b q hq (fun i j _ h => havoid i j h) hd⟩

end GraphFormalization.CycleBridge.Cycle

end
