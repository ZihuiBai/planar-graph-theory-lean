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

end
