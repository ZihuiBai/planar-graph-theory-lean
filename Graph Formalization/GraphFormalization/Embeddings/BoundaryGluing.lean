import GraphFormalization.Embeddings.KuratowskiReduction
import GraphFormalization.Topology.TuttePeripheral

/-!
# Kuratowski's theorem

Construct a facial boundary for a single bridge, insert compatible bridges on each
side and glue the two sides to exclude a minimal counterexample.
-/

/-! ## Boundary embeddings of single bridges -/

section

namespace GraphFormalization.CycleBridge.Cycle
open _root_.SimpleGraph
open GraphFormalization.Whitney.FaceOrbit

universe u
variable {V : Type u} {G : SimpleGraph V}

private theorem facial_of_forward_face_dart (C : Cycle G) (R : RotationSystem G)
    (f : R.Face) (hcycle : ∀ d : G.Dart, R.faceOfDart d = f → d.edge ∈ C.edges)
    (a : G.Dart) (ha : a ∈ C.walk.darts) (haf : R.faceOfDart a = f) : C.IsFacial R := by
  classical
  have step (d : G.Dart) (hd : d ∈ C.walk.darts) (hf : R.faceOfDart d = f) :
      R.facePerm d = C.boundaryPerm d := by
    have hout := (C.boundaryPerm_mem_iff d).mpr hd
    have hfst := C.boundaryPerm_fst hd
    rcases C.darts_cover_cycle_edges (hcycle _ ((R.faceOfDart_facePerm d).trans hf)) with h | h
    · exact C.dart_eq_of_fst_eq h hout ((R.facePerm_fst d).trans hfst.symm)
    · have hback : (R.facePerm d).symm = d := C.dart_eq_of_snd_eq h hd (R.facePerm_fst d)
      have hfix : R.rotation d.symm = d.symm := by
        simpa only [Dart.symm_symm, RotationSystem.facePerm_apply] using congrArg Dart.symm hback
      have hs := (R.sameCycle_iff_fst_eq d.symm (C.boundaryPerm d)).mpr hfst.symm
      exact (C.symm_not_mem_darts hd ((hs.eq_of_left hfix).symm ▸ hout)).elim
  have orbit (n : ℕ) : R.faceOfDart ((C.boundaryPerm ^ n) a) = f := by
    induction n with
    | zero => simpa using haf
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ← step _ (C.boundaryPerm_isCycleOn.1.mapsTo.perm_pow n ha) ih,
        R.faceOfDart_facePerm]
      exact ih
  intro d hd
  obtain ⟨n, hn⟩ := C.boundaryPerm_isCycleOn.exists_pow_eq' C.walk.darts.finite_toSet ha hd
  exact step d hd (hn ▸ orbit n)

/-- A face supported on the prescribed simple cycle determines its oriented
boundary. Reflection handles the opposite orientation. -/
private theorem boundary_of_face [Fintype V] [Nontrivial V] (C : Cycle G)
    (R : RotationSystem G) (K : R.TreeCotreeCertificate) (f : R.Face)
    (hcycle : ∀ d : G.Dart, R.faceOfDart d = f → d.edge ∈ C.edges) :
    Nonempty C.BoundaryEmbedding := by
  classical
  obtain ⟨a, ha⟩ := Quotient.exists_rep f
  rcases C.darts_cover_cycle_edges (hcycle a ha) with h | h
  · exact ⟨⟨R, K, facial_of_forward_face_dart C R f hcycle a h ha⟩⟩
  · have hr : C.reverse.IsFacial R :=
      facial_of_forward_face_dart C.reverse R f
        (fun d hd => C.reverse_edges ▸ hcycle d hd) a (Walk.mem_darts_reverse.mpr h) ha
    have hh : C.reverse.reverse = C := by cases C; simp [reverse]
    exact ⟨hh ▸ (BoundaryEmbedding.mirror C.reverse ⟨R, K, hr⟩)⟩

variable (C : Cycle G) (B : C.Bridge)
private theorem single_adj (x y : C.pieceComponent {B}) :
    (C.pieceComponent {B}).toSimpleGraph.Adj x y ↔
      s(x.val, y.val) ∈ C.edges ∨ s(x.val, y.val) ∈ B.edges := by
  change s(x.val, y.val) ∈ (C.pieceGraph {B}).edgeSet ↔ _
  rw [C.edgeSet_pieceGraph, C.mem_pieceEdges]
  simp

private theorem single_vertex (x : C.pieceComponent {B}) :
    x ∈ (C.componentCycle {B}).vertices ↔ x.val ∈ C.vertices := by
  rw [← C.componentCycle_vertices {B}]
  constructor
  · exact fun h => ⟨x, h, rfl⟩
  · rintro ⟨y, hy, he⟩
    exact (Subtype.ext he : y = x) ▸ hy

private theorem card_ge_three [Fintype V] (D : Cycle G) : 3 ≤ Fintype.card V := by
  have h := Fintype.card_le_of_injective _ D.vertexAt.injective
  rw [Fintype.card_fin] at h
  exact D.isCycle.three_le_length.trans h

private theorem chord_boundary [Fintype V] (b : C.Chord)
    (R : RotationSystem (C.pieceComponent {Sum.inl b}).toSimpleGraph)
    (cert : R.TreeCotreeCertificate) : Nonempty (C.componentCycle {Sum.inl b}).BoundaryEmbedding := by
  classical
  let B : C.Bridge := .inl b
  let P := C.pieceComponent {B}
  let D := C.componentCycle {B}
  letI : Fintype P := Fintype.ofFinite _
  have hsize : 3 ≤ Fintype.card P := card_ge_three (V := P) D
  letI : Nontrivial P := Fintype.one_lt_card_iff_nontrivial.mp (lt_of_lt_of_le (by decide : 1 < 3) hsize)
  let q := SimpleGraph.dartOfEdge G ⟨b.val, b.property.1⟩
  have hqe : q.edge = b.val := SimpleGraph.dartOfEdge_edge _ _
  have hqends (x : V) (hx : x ∈ q.edge) : x ∈ C.vertices :=
    b.property.2.2 x (hqe ▸ hx)
  let a : P := ⟨q.fst, C.mem_pieceComponent_of_on_cycle _ (hqends _ (Sym2.mem_mk_left _ _))⟩
  let z : P := ⟨q.snd, C.mem_pieceComponent_of_on_cycle _ (hqends _ (Sym2.mem_mk_right _ _))⟩
  let t : P.toSimpleGraph.Dart := ⟨(a,z), (C.single_adj B a z).mpr (Or.inr hqe)⟩
  have ht : Sym2.map Subtype.val t.edge = b.val := hqe
  have classify (d : P.toSimpleGraph.Dart) : d.edge ∈ D.edges ∨ d.edge = t.edge := by
    rcases (C.single_adj B d.fst d.snd).mp d.adj with h | h
    · exact Or.inl ((C.mem_componentCycle_edges_iff {B} d.edge).mpr h)
    · exact Or.inr (Sym2.map.injective Subtype.val_injective (h.trans ht.symm))
  have hspan : D.vertices = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    have hx : x ∈ P.toSimpleGraph.support := by rw [P.connected_toSimpleGraph.preconnected.support_eq_univ]; trivial
    obtain ⟨y, hy⟩ := hx
    apply (C.single_vertex B x).mpr
    rcases (C.single_adj B x y).mp hy with h | h
    · exact C.vertex_mem_of_mem_edge h (Sym2.mem_mk_left _ _)
    · exact b.property.2.2 _ (h ▸ Sym2.mem_mk_left x.val y.val)
  have hlt : D.walk.edges.toFinset ⊂ P.toSimpleGraph.edgeFinset := by
    apply (Finset.ssubset_iff_of_subset (by
      intro e he
      exact SimpleGraph.mem_edgeFinset.mpr (D.edges_subset (List.mem_toFinset.mp he)))).mpr
    refine ⟨t.edge, SimpleGraph.mem_edgeFinset.mpr t.edge_mem, ?_⟩
    intro h
    exact b.property.2.1 (ht ▸ (C.mem_componentCycle_edges_iff {B} t.edge).mp (List.mem_toFinset.mp h))
  have hm := Finset.card_lt_card hlt
  rw [List.toFinset_card_of_nodup D.isCycle.isTrail.edges_nodup, Walk.length_edges] at hm
  have he : P.toSimpleGraph.edgeFinset.card + 2 = Fintype.card P + R.faceCard :=
    cert.euler_nat (V := P) (G := P.toSimpleGraph)
  have hv : Fintype.card P = D.walk.length := D.card_vertices_eq_length (V := P) hspan
  have hfaces : 2 < Fintype.card R.Face := by change 2 < R.faceCard; omega
  obtain ⟨f, hf⟩ : ∃ f : R.Face, f ∉ ({R.faceOfDart t, R.faceOfDart t.symm} : Finset _) := by
    by_contra! hn
    have hsub : (Finset.univ : Finset R.Face) ⊆ {R.faceOfDart t, R.faceOfDart t.symm} :=
      fun f _ => hn f
    have hc := Finset.card_le_card hsub
    have hu := Finset.card_insert_le (R.faceOfDart t) ({R.faceOfDart t.symm} : Finset R.Face)
    simp only [Finset.card_univ, Finset.card_singleton] at hc hu
    omega
  apply boundary_of_face D R cert f
  intro d hd
  rcases classify d with h | h
  · exact h
  · rcases (dart_edge_eq_iff d t).mp h with rfl | rfl <;> exact (hf (by simp [← hd])).elim

private theorem component_boundary [Fintype V] (hc : G.Preconnected)
    (c : C.outsideGraph.ConnectedComponent)
    (R : RotationSystem (C.pieceComponent {Sum.inr c}).toSimpleGraph)
    (cert : R.TreeCotreeCertificate) : Nonempty (C.componentCycle {Sum.inr c}).BoundaryEmbedding := by
  classical
  let B : C.Bridge := .inr c
  let P := C.pieceComponent {B}
  let D := C.componentCycle {B}
  letI : Fintype P := Fintype.ofFinite _
  have hsize : 3 ≤ Fintype.card P := card_ge_three (V := P) D
  letI : Nontrivial P := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let O := P.toSimpleGraph.induce {x : P | x ∉ D.vertices}
  have hull (z : c) : z.val.val ∈ B.interior := ⟨z.val, z.property, rfl⟩
  let lift (z : c) : {x : P // x ∉ D.vertices} :=
    let h := C.reachable_base_of_interior hc (S := {B}) (B := B) (by simp) (hull z)
    let v : P := ⟨z.val.val, (P.mem_supp_iff _).mpr (ConnectedComponent.sound h)⟩
    ⟨v, fun hv => z.val.property ((C.single_vertex B v).mp hv)⟩
  let φ : c.toSimpleGraph →g O :=
    ⟨lift, fun {u v} huv => (C.single_adj B _ _).mpr
      (Or.inr ⟨huv, u.val.val, Sym2.mem_mk_left _ _, hull u⟩)⟩
  have hsurj : Function.Surjective φ := by
    intro x
    have hx : x.val ∈ P.toSimpleGraph.support := by rw [P.connected_toSimpleGraph.preconnected.support_eq_univ]; trivial
    obtain ⟨y, hy⟩ := hx
    have hxo : x.val.val ∉ C.vertices := fun h => x.property ((C.single_vertex B _).mpr h)
    rcases (C.single_adj B _ _).mp hy with h | h
    · exact (hxo (C.vertex_mem_of_mem_edge h (Sym2.mem_mk_left _ _))).elim
    · have hi := B.interior_of_endpoint_not_on_cycle h (Sym2.mem_mk_left _ _) hxo
      obtain ⟨hz, hmem⟩ := (Bridge.mem_interior_component c).mp hi
      exact ⟨⟨⟨x.val.val, hz⟩, hmem⟩, rfl⟩
  have hp : GraphFormalization.Whitney.IsPeripheralWalk P.toSimpleGraph D.walk := by
    refine ⟨⟨D.isCycle, ?_⟩, ?_⟩
    · intro x y hx hy hxy
      apply (C.mem_componentCycle_edges_iff {B} s(x,y)).mpr
      rcases (C.single_adj B _ _).mp hxy with h | ⟨_, z, hz, hI⟩
      · exact h
      · rcases Sym2.mem_iff.mp hz with rfl | rfl
        · exact (B.interior_not_on_cycle hI ((C.single_vertex B _).mp hx)).elim
        · exact (B.interior_not_on_cycle hI ((C.single_vertex B _).mp hy)).elim
    · intro x y
      obtain ⟨a, rfl⟩ := hsurj x
      obtain ⟨b, rfl⟩ := hsurj y
      exact (c.connected_toSimpleGraph a b).map φ
  obtain ⟨x, hx⟩ := B.attachments_nonempty hc
  obtain ⟨hxC, y, hy, hxy⟩ := hx
  let a : P := ⟨x, C.mem_pieceComponent_of_on_cycle {B} hxC⟩
  have hyr := C.reachable_base_of_interior hc (S := {B}) (B := B) (by simp) hy
  let w : P := ⟨y, (P.mem_supp_iff _).mpr (ConnectedComponent.sound hyr)⟩
  have haw : P.toSimpleGraph.Adj a w :=
    (C.single_adj B _ _).mpr (Or.inr ⟨hxy, y, Sym2.mem_mk_right _ _, hy⟩)
  have ha : a ∈ Set.range D.vertexAt := D.range_vertexAt.symm ▸ (C.single_vertex B a).mpr hxC
  obtain ⟨i, hi⟩ := ha
  let S := cert.toSphericalRotationSystem P.connected_toSimpleGraph.preconnected.support_eq_univ hsize
  obtain ⟨f, hf⟩ := exists_face_of_peripheral_attachment S D.walk hp i
    (y := w) (by change P.toSimpleGraph.Adj (D.vertexAt i) w; rwa [hi])
    (fun hw => B.interior_not_on_cycle hy ((C.single_vertex B w).mp hw))
  apply boundary_of_face D R cert f
  intro d hd
  change d.edge ∈ D.walk.edgeSet
  rw [← hf]
  exact edge_mem_boundaryEdges R f ⟨d, hd⟩

/-- In a connected graph, a planar single-bridge piece admits a certified
embedding with its original oriented cycle as a face. -/
theorem single_bridge_boundary_of_isPlanar [Fintype V] (hc : G.Preconnected)
    (hp : IsPlanar (C.pieceGraph {B})) :
    Nonempty ((C.componentCycle {B}).BoundaryEmbedding) := by
  classical
  let P := C.pieceComponent {B}
  letI : Fintype P := Fintype.ofFinite _
  obtain ⟨E⟩ := hp P
  cases E with
  | isolated eqv _ =>
    let D := C.componentCycle {B}
    obtain ⟨x, _, hx⟩ := D.exists_vertex_ne D.base
    exact (hx (eqv.injective (Subsingleton.elim _ _))).elim
  | cellular R cert =>
    cases B with
    | inl b => exact C.chord_boundary b R cert
    | inr c => exact C.component_boundary hc c R cert

theorem single_bridge_boundary_of_minimal [Fintype V] [Nontrivial C.Bridge]
    (hmin : Kuratowski.EdgeMinimalNonplanar G) (hc : G.Preconnected) :
    Nonempty ((C.componentCycle {B}).BoundaryEmbedding) :=
  C.single_bridge_boundary_of_isPlanar B hc (C.all_single_bridge_pieces_planar hmin hc B)

end GraphFormalization.CycleBridge.Cycle

end

/-! ## Inserting compatible chords and isolating a failing family -/

section

namespace GraphFormalization.CycleBridge.Cycle

open _root_.SimpleGraph

universe u
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- Omitting exactly a chord bridge deletes exactly its edge. -/
theorem pieceGraph_compl_chord (b : C.Chord) :
    C.pieceGraph ({Sum.inl b}ᶜ : Set C.Bridge) = G.deleteEdges {b.val} := by
  apply SimpleGraph.edgeSet_injective
  ext e
  rw [edgeSet_deleteEdges]
  have hb : b.val ∈ Bridge.edges (C := C) (.inl b) := rfl
  constructor
  · intro he
    refine ⟨edgeSet_mono (C.pieceGraph_le _) he, ?_⟩
    rintro rfl
    exact ((C.bridge_edge_mem_pieceGraph_iff hb).mp he) rfl
  · rintro ⟨he, hne⟩
    by_cases hC : e ∈ C.edges
    · exact C.cycle_edges_mem_pieceGraph _ hC
    obtain ⟨B, hB, _⟩ := C.existsUnique_bridge_of_edge he hC
    apply (C.bridge_edge_mem_pieceGraph_iff hB).mpr
    rintro rfl
    exact hne hB

/-- Keep the same oriented cycle when extending its graph. -/
def mapLe {H : SimpleGraph V} (h : G ≤ H) : Cycle H :=
  ⟨C.base, C.walk.mapLe h, C.isCycle.mapLe h⟩

private theorem mapLe_pieceCycle (S : Set C.Bridge) (h : C.pieceGraph S ≤ G) :
    (C.pieceCycle S).mapLe h = C := by
  cases C with
  | mk v p hp =>
    unfold mapLe pieceCycle
    congr 1
    change (p.transfer _ _).map (.ofLE h) = p
    rw [← Walk.transfer_eq_map_ofLE, Walk.transfer_transfer, Walk.transfer_self]
    exact fun e he => edgeSet_mono h ((p.transfer _ _).edges_subset_edgeSet he)

private theorem deleted_chord_boundary [Fintype V] (b : C.Chord) (hc : G.Preconnected)
    (P : (C.componentCycle ({Sum.inl b}ᶜ : Set C.Bridge)).BoundaryEmbedding) :
    ∃ D : Cycle (G.deleteEdges {b.val}), Nonempty D.BoundaryEmbedding ∧
      D.mapLe (G.deleteEdges_le _) = C := by
  classical
  let S : Set C.Bridge := {Sum.inl b}ᶜ
  let K := C.pieceComponent S
  have hx (x : V) : (C.pieceGraph S).Reachable x C.base := by
    by_cases h : x ∈ C.vertices
    · exact C.reachable_base_of_on_cycle S h
    let c := C.outsideGraph.connectedComponentMk ⟨x, h⟩
    exact C.reachable_base_of_interior hc (B := .inr c) (by simp [S])
      ⟨⟨x, h⟩, ConnectedComponent.connectedComponentMk_mem, rfl⟩
  have hconn : (C.pieceGraph S).Connected :=
    { preconnected := fun x y => (hx x).trans (hx y).symm, nonempty := ⟨C.base⟩ }
  let F := connectedComponentIso hconn K
  let E := SimpleGraph.Iso.dartEquiv F
  let T := C.pieceCycle S
  have hlist : T.walk.darts = (C.componentCycle S).walk.darts.map E := by
    simpa only [Walk.darts_map] using (congrArg Walk.darts (C.map_componentCycle_walk S)).symm
  have hboundary : Nonempty T.BoundaryEmbedding := by
    refine ⟨⟨P.rotation.mapIso F, P.certificate.mapIso F, ?_⟩⟩
    intro d hd
    change d ∈ T.walk.darts at hd
    rw [hlist] at hd
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hd
    have hm : E a ∈ T.walk.darts := hlist ▸ List.mem_map_of_mem ha
    have hnext : (P.rotation.mapIso F).facePerm (E a) ∈ T.walk.darts := by
      rw [hlist, P.rotation.mapIso_facePerm_apply, P.facial a ha]
      exact List.mem_map_of_mem (((C.componentCycle S).boundaryPerm_mem_iff a).mpr ha)
    exact T.dart_eq_of_fst_eq hnext ((T.boundaryPerm_mem_iff _).mpr hm)
      (((P.rotation.mapIso F).facePerm_fst _).trans (T.boundaryPerm_fst hm).symm)
  have h : ∃ D : Cycle (C.pieceGraph S), Nonempty D.BoundaryEmbedding ∧
      ∀ hle : C.pieceGraph S ≤ G, D.mapLe hle = C :=
    ⟨T, hboundary, C.mapLe_pieceCycle S⟩
  rw [C.pieceGraph_compl_chord b] at h
  obtain ⟨D, hP, hD⟩ := h
  exact ⟨D, hP, hD _⟩

/-- A chord can be placed on the boundary face of all remaining bridges. -/
theorem isPlanar_of_compl_chord_boundary [Fintype V] (b : C.Chord) (hc : G.Preconnected)
    (P : (C.componentCycle ({Sum.inl b}ᶜ : Set C.Bridge)).BoundaryEmbedding) : IsPlanar G := by
  obtain ⟨D, ⟨Q⟩, hD⟩ := C.deleted_chord_boundary b hc P
  let e : G.edgeSet := ⟨b.val, b.property.1⟩
  let d := SimpleGraph.dartOfEdge G e
  have hv : D.vertices = C.vertices := by
    simpa only [vertices, mapLe, Walk.support_mapLe_eq_support] using congrArg vertices hD
  have ends (x : V) (hx : x ∈ d.edge) : x ∈ D.vertices :=
    hv.symm ▸ b.property.2.2 x ((SimpleGraph.dartOfEdge_edge G e) ▸ hx)
  exact Kuratowski.isPlanar_of_facial_cycle_deletion e D Q
    (ends _ (Sym2.mem_mk_left _ _)) (ends _ (Sym2.mem_mk_right _ _))

private theorem compl_chord_eq_singleton (b : C.Chord) (B : C.Bridge)
    (hne : B ≠ Sum.inl b) (hcover : ∀ D : C.Bridge, D = Sum.inl b ∨ D = B) :
    ({Sum.inl b}ᶜ : Set C.Bridge) = {B} := by
  ext D
  exact ⟨fun hd => (hcover D).resolve_left hd, fun h => (h : D = B) ▸ hne⟩

/-- If the only bridges are a chord and one other bridge, it suffices for
the single remaining piece to be planar. The bridges may conflict. -/
theorem isPlanar_of_chord_and_one_bridge [Fintype V] (b : C.Chord) (B : C.Bridge)
    (hne : B ≠ Sum.inl b) (hcover : ∀ D : C.Bridge, D = Sum.inl b ∨ D = B)
    (hc : G.Preconnected) (hp : IsPlanar (C.pieceGraph {B})) : IsPlanar G := by
  apply C.isPlanar_of_compl_chord_boundary b hc
  rw [C.compl_chord_eq_singleton b B hne hcover]
  exact Classical.choice (C.single_bridge_boundary_of_isPlanar B hc hp)

/-- A chord and one other bridge cannot exhaust the bridges of a connected
edge-minimal nonplanar graph. -/
theorem exists_third_bridge_of_chord [Fintype V] (b : C.Chord) (B : C.Bridge)
    (hne : B ≠ Sum.inl b) (hmin : Kuratowski.EdgeMinimalNonplanar G) (hc : G.Preconnected) :
    ∃ D : C.Bridge, D ≠ Sum.inl b ∧ D ≠ B := by
  classical
  by_contra! hall
  apply hmin.1
  apply C.isPlanar_of_chord_and_one_bridge b B hne (fun D => or_iff_not_imp_left.mpr (hall D)) hc
  exact C.isPlanar_single_bridge_piece hmin hc B (.inl b) hne.symm

variable {C}

private theorem reverse_step_of_cycle_edges {R : RotationSystem G} (hf : C.IsFacial R)
    {a : G.Dart} (ha : a ∈ C.walk.darts)
    (hclear : ∀ q : G.Dart, q.fst = a.snd → q.edge ∈ C.edges) :
    R.facePerm (C.boundaryPerm a).symm = a.symm := by
  let b := C.boundaryPerm a
  let q := R.facePerm b.symm
  have hb : b ∈ C.walk.darts := (C.boundaryPerm_mem_iff a).mpr ha
  have hsrc : q.fst = b.fst := R.facePerm_fst b.symm
  have hqa : q.fst = a.snd := hsrc.trans (C.boundaryPerm_fst ha)
  rcases C.darts_cover_cycle_edges (hclear q hqa) with h | h
  · have hqb : q = b := C.dart_eq_of_fst_eq h hb hsrc
    have hrot : R.rotation b = R.rotation a.symm := by
      simpa only [RotationSystem.facePerm_apply, Dart.symm_symm] using hqb.trans (hf a ha).symm
    exact (C.symm_not_mem_darts ha (R.rotation.injective hrot ▸ hb)).elim
  · have hrev := C.dart_eq_of_snd_eq h ha hqa
    simpa only [Dart.symm_symm] using congrArg Dart.symm hrev

variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- Inserting into a face distinct from the designated boundary preserves
every successor of the old oriented cycle. -/
private theorem boundary_insert_away (e : G.edgeSet)
    (D : Cycle (G.deleteEdges {(e : Sym2 V)})) (P : D.BoundaryEmbedding)
    (r s : (G.deleteEdges {(e : Sym2 V)}).Dart)
    (hr : r.fst = (SimpleGraph.dartOfEdge G e).fst)
    (hs : s.fst = (SimpleGraph.dartOfEdge G e).snd)
    (hface : P.rotation.facePerm.SameCycle r.symm s.symm)
    (hout : r.symm ∉ D.walk.darts) :
    Nonempty (D.mapLe (G.deleteEdges_le _)).BoundaryEmbedding := by
  classical
  let h := G.deleteEdges_le ({(e : Sym2 V)} : Set _)
  let T := D.mapLe h
  let R := EdgeInsertion.restoreRotation G e P.rotation r s hr hs
  refine ⟨⟨R, EdgeInsertion.restoreTreeCotreeCertificate G e P.rotation r s hr hs P.certificate hface,
    ?_⟩⟩
  have hlist : T.walk.darts = D.walk.darts.map (SimpleGraph.Dart.ofLE h) :=
    Walk.darts_map (Hom.ofLE h) D.walk
  intro d hd
  change d ∈ T.walk.darts at hd
  rw [hlist] at hd
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hd
  have hcut {z : (G.deleteEdges {(e : Sym2 V)}).Dart} (hz : z.symm ∉ D.walk.darts) :
      a.symm ≠ z := fun he => hz (by simpa only [← he, Dart.symm_symm] using ha)
  have hsout : s.symm ∉ D.walk.darts := fun hh =>
    hout ((P.facial.sameCycle_iff_mem hh).mp hface.symm)
  have hstep : R.facePerm (SimpleGraph.Dart.ofLE h a) =
      SimpleGraph.Dart.ofLE h (P.rotation.facePerm a) := by
    have t := EdgeInsertion.restoreRotation_facePerm G e P.rotation r s hr hs (some (some a))
    change _ = EdgeInsertion.restoreDartEquiv G e
      (EdgeInsertion.insertTwo P.rotation.rotation r s (some (some a.symm))) at t
    rw [EdgeInsertion.insertTwo_old _ _ _ _ (hcut hout) (hcut hsout)] at t
    exact t
  have ha' : SimpleGraph.Dart.ofLE h a ∈ T.walk.darts := hlist ▸ List.mem_map_of_mem ha
  have hnext : R.facePerm (SimpleGraph.Dart.ofLE h a) ∈ T.walk.darts := by
    rw [hstep, hlist, P.facial a ha]
    exact List.mem_map_of_mem ((D.boundaryPerm_mem_iff a).mpr ha)
  exact T.dart_eq_of_fst_eq hnext ((T.boundaryPerm_mem_iff _).mpr ha')
    ((R.facePerm_fst _).trans (T.boundaryPerm_fst ha').symm)

/-- Insert a chord on the occupied side while keeping the original facial
cycle. All interior vertices of one boundary arc must have only cycle edges.
The ends may have arbitrary other incident edges. -/
theorem boundary_insert_chord_of_clear_arc (e : G.edgeSet)
    (D : Cycle (G.deleteEdges {(e : Sym2 V)})) (P : D.BoundaryEmbedding)
    (a : (G.deleteEdges {(e : Sym2 V)}).Dart) (ha : a ∈ D.walk.darts) (n : ℕ)
    (hends : s(a.fst, ((D.boundaryPerm ^ n) a).snd) = (e : Sym2 V))
    (hclear : ∀ i < n, ∀ q : (G.deleteEdges {(e : Sym2 V)}).Dart,
      q.fst = ((D.boundaryPerm ^ i) a).snd → q.edge ∈ D.edges) :
    Nonempty (D.mapLe (G.deleteEdges_le _)).BoundaryEmbedding := by
  classical
  let t (i : ℕ) := (D.boundaryPerm ^ i) a
  have hmem (i : ℕ) : t i ∈ D.walk.darts := D.boundaryPerm_isCycleOn.1.mapsTo.perm_pow i ha
  have horbit (i : ℕ) (hi : i ≤ n) : P.rotation.facePerm.SameCycle a.symm (t i).symm := by
    induction i with
    | zero => exact Equiv.Perm.SameCycle.refl _ _
    | succ i ih =>
      have hstep : P.rotation.facePerm (t (i + 1)).symm = (t i).symm := by
        simpa only [t, pow_succ', Equiv.Perm.mul_apply] using
          reverse_step_of_cycle_edges P.facial (hmem i) (hclear i (by omega))
      exact Equiv.Perm.sameCycle_apply_right.mp (hstep ▸ ih (by omega))
  let s' := (P.rotation.facePerm.symm (t n).symm).symm
  have hlast : s'.fst = (t n).snd := by
    have hm := P.rotation.facePerm_fst (P.rotation.facePerm.symm (t n).symm)
    simpa only [Equiv.apply_symm_apply] using hm.symm
  have hf : P.rotation.facePerm.SameCycle a.symm s'.symm := by
    simpa only [s', Dart.symm_symm, Equiv.Perm.sameCycle_symm_apply_right] using horbit n le_rfl
  have haout := D.symm_not_mem_darts ha
  let v := SimpleGraph.dartOfEdge G e
  have he : s(a.fst, (t n).snd) = s(v.fst,v.snd) := hends.trans (SimpleGraph.dartOfEdge_edge G e).symm
  rcases Sym2.eq_iff.mp he with h | h
  · exact boundary_insert_away e D P a s' h.1 (hlast.trans h.2) hf haout
  · exact boundary_insert_away e D P s' a (hlast.trans h.2) h.1 hf.symm
      (fun hs => haout ((P.facial.sameCycle_iff_mem hs).mp hf.symm))

/-- For a chord and a set of attachments, non-alternation leaves one of the
two open arcs free of attachments. Both endpoints themselves may be shared. -/
private theorem gap_of_not_alternates {T : Type u} {H : SimpleGraph T} (D : Cycle H)
    (e : Sym2 T) (A : Set T) {l r : Fin D.walk.length}
    (he : s(D.vertexAt l, D.vertexAt r) = e)
    (hn : ¬ D.Alternates {x | x ∈ e} A) :
    (∀ k, l < k → k < r → D.vertexAt k ∉ A) ∨
    (∀ k, k < l ∨ r < k → D.vertexAt k ∉ A) := by
  classical
  by_cases h : ∀ k, l < k → k < r → D.vertexAt k ∉ A
  · exact Or.inl h
  push Not at h
  obtain ⟨k, hlk, hkr, hk⟩ := h
  have hl : D.vertexAt l ∈ e := he ▸ Sym2.mem_mk_left _ _
  have hr : D.vertexAt r ∈ e := he ▸ Sym2.mem_mk_right _ _
  refine Or.inr (fun j hj hA => hn ?_)
  rcases hj with hj | hj
  · exact ⟨j, l, k, r, hj, hlk, hkr, Or.inr ⟨hA, hl, hk, hr⟩⟩
  · exact ⟨l, k, r, j, hlk, hkr, hj, Or.inl ⟨hl, hk, hr, hA⟩⟩

private theorem ordered_ends {T : Type u} {H K : SimpleGraph T} (D : Cycle H) (q : K.Dart)
    (hends : ∀ x ∈ q.edge, x ∈ D.vertices) :
    ∃ l r : Fin D.walk.length, l < r ∧ s(D.vertexAt l, D.vertexAt r) = q.edge := by
  have hpos (x : T) (hx : x ∈ q.edge) : x ∈ Set.range D.vertexAt :=
    D.range_vertexAt.symm ▸ hends x hx
  obtain ⟨i, hi⟩ := hpos q.fst (Sym2.mem_mk_left _ _)
  obtain ⟨j, hj⟩ := hpos q.snd (Sym2.mem_mk_right _ _)
  have hij : i ≠ j := fun h => q.fst_ne_snd (hi.symm.trans ((congrArg D.vertexAt h).trans hj))
  have hq : s(D.vertexAt i, D.vertexAt j) = q.edge := by rw [hi, hj]; rfl
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨i, j, h, hq⟩
  · exact ⟨j, i, h, (Sym2.eq_swap ..).trans hq⟩

/-- A chord can be added while retaining the specified facial cycle when
its two ends do not alternate with the old off-cycle attachments. -/
theorem boundary_insert_chord_of_not_alternates (e : G.edgeSet)
    (D : Cycle (G.deleteEdges {(e : Sym2 V)})) (P : D.BoundaryEmbedding) (A : Set V)
    (hends : ∀ x ∈ (e : Sym2 V), x ∈ D.vertices)
    (hattach : ∀ q : (G.deleteEdges {(e : Sym2 V)}).Dart,
      q.fst ∈ D.vertices → q.edge ∉ D.edges → q.fst ∈ A)
    (hn : ¬ D.Alternates {x | x ∈ (e : Sym2 V)} A) :
    Nonempty (D.mapLe (G.deleteEdges_le _)).BoundaryEmbedding := by
  classical
  let L := D.walk.length
  have hL : 0 < L := lt_of_lt_of_le (by decide : 0 < 3) D.isCycle.three_le_length
  let idx (j : ℕ) : Fin L := ⟨j % L, Nat.mod_lt j hL⟩
  let dart (j : ℕ) := D.walk.darts[j % L]'(by rw [Walk.length_darts]; exact (idx j).isLt)
  have hmem (j : ℕ) : dart j ∈ D.walk.darts := List.getElem_mem _
  have hfst (j : ℕ) : (dart j).fst = D.vertexAt (idx j) := by
    simp only [dart, Walk.darts_getElem_eq_getVert]; rfl
  have hstep (j : ℕ) : D.boundaryPerm (dart j) = dart (j + 1) := by
    dsimp only [boundaryPerm, dart]
    rw [List.formPerm_apply_getElem _ D.darts_nodup]
    simp only [Walk.length_darts, L, Nat.mod_add_mod]
  have hsnd (j : ℕ) : (dart j).snd = D.vertexAt (idx (j + 1)) :=
    (D.boundaryPerm_fst (hmem j)).symm.trans ((congrArg (fun d : (G.deleteEdges {(e : Sym2 V)}).Dart => d.fst) (hstep j)).trans (hfst _))
  have hpow (i j : ℕ) : (D.boundaryPerm ^ i) (dart j) = dart (j + i) := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hstep, Nat.add_assoc]
  obtain ⟨l, r, hlr, he⟩ := ordered_ends D (SimpleGraph.dartOfEdge G e)
    (by simpa only [SimpleGraph.dartOfEdge_edge] using hends)
  rw [SimpleGraph.dartOfEdge_edge] at he
  have arc (u v : ℕ) (huv : u < v) (hend : s(D.vertexAt (idx u), D.vertexAt (idx v)) = (e : Sym2 V))
      (hgap : ∀ k, u < k → k < v → D.vertexAt (idx k) ∉ A) :
      Nonempty (D.mapLe (G.deleteEdges_le _)).BoundaryEmbedding := by
    let n := v - u - 1
    have hlast : u + n + 1 = v := by dsimp [n]; omega
    apply boundary_insert_chord_of_clear_arc e D P (dart u) (hmem u) n
    · rw [hpow, hfst, hsnd, hlast]; exact hend
    · intro k hk z hz
      by_contra hbad
      rw [hpow, hsnd] at hz
      exact hgap _ (by omega) (by omega) (hz ▸ hattach z (hz ▸ D.vertexAt_mem _) hbad)
  have idx_val (k : Fin L) : idx k.val = k :=
    Fin.ext (Nat.mod_eq_of_lt k.isLt)
  rcases gap_of_not_alternates D _ A he hn with hg | hg
  · apply arc l r hlr (by simpa only [idx_val] using he)
    intro k hlk hkr
    have hk : k < L := Nat.lt_trans hkr r.isLt
    have hi : idx k = ⟨k,hk⟩ := Fin.ext (Nat.mod_eq_of_lt hk)
    rw [hi]
    exact hg ⟨k,hk⟩ hlk hkr
  · have hiL : idx (L + l.val) = l := Fin.ext (by change (L + l.val) % L = l.val; rw [Nat.add_mod_left, Nat.mod_eq_of_lt l.isLt])
    apply arc r (L + l.val) (by have := r.isLt; omega)
      (by rw [idx_val, hiL, Sym2.eq_swap]; exact he)
    intro k hrk hkl
    apply hg
    by_cases hk : k < L
    · exact Or.inr (by change r.val < k % L; rwa [Nat.mod_eq_of_lt hk])
    · left
      change k % L < l.val
      rw [Nat.mod_eq_sub_mod (by omega : L ≤ k), Nat.mod_eq_of_lt (by have := l.isLt; omega)]
      omega

omit [Fintype V] in
private theorem alternates_mapLe {H : SimpleGraph V} (D : Cycle H) (h : H ≤ G)
    (A B : Set V) : (D.mapLe h).Alternates A B ↔ D.Alternates A B := by
  let F : Fin D.walk.length ≃ Fin (D.mapLe h).walk.length := finCongr (Walk.length_map _ _).symm
  have he (i : Fin D.walk.length) : (D.mapLe h).vertexAt (F i) = D.vertexAt i :=
    Walk.getVert_map (Hom.ofLE h) D.walk i.val
  have he' (i : Fin (D.mapLe h).walk.length) : D.vertexAt (F.symm i) = (D.mapLe h).vertexAt i := by
    simpa only [Equiv.apply_symm_apply] using (he (F.symm i)).symm
  constructor
  · rintro ⟨i,j,k,l,hi,hj,hk,hm⟩
    exact ⟨F.symm i,F.symm j,F.symm k,F.symm l,hi,hj,hk,by simpa only [he'] using hm⟩
  · rintro ⟨i,j,k,l,hi,hj,hk,hm⟩
    exact ⟨F i,F j,F k,F l,hi,hj,hk,by simpa only [he] using hm⟩

/-- Place the chord on the side already occupied by the other bridges when
their combined attachments do not alternate with its endpoints. -/
theorem boundary_of_compl_chord_of_not_alternates (C : Cycle G) (b : C.Chord)
    (hc : G.Preconnected)
    (P : (C.componentCycle ({Sum.inl b}ᶜ : Set C.Bridge)).BoundaryEmbedding)
    (A : Set V) (hA : ∀ B : C.Bridge, B ≠ Sum.inl b → B.attachments ⊆ A)
    (hn : ¬ C.Alternates {x | x ∈ b.val} A) : Nonempty C.BoundaryEmbedding := by
  obtain ⟨D, ⟨Q⟩, hD⟩ := C.deleted_chord_boundary b hc P
  let e : G.edgeSet := ⟨b.val, b.property.1⟩
  have hv : D.vertices = C.vertices := by
    simpa only [vertices, mapLe, Walk.support_mapLe_eq_support] using congrArg vertices hD
  have he : D.edges = C.edges := by
    simpa only [edges, mapLe, Walk.edges_mapLe_eq_edges] using congrArg edges hD
  have hends (x : V) (hx : x ∈ (e : Sym2 V)) : x ∈ D.vertices := hv.symm ▸ b.property.2.2 x hx
  have hattach (q : (G.deleteEdges {b.val}).Dart) (hx : q.fst ∈ D.vertices)
      (ho : q.edge ∉ D.edges) : q.fst ∈ A := by
    have hq := q.edge_mem
    rw [edgeSet_deleteEdges] at hq
    obtain ⟨B, hB, _⟩ := C.existsUnique_bridge_of_edge hq.1 (he ▸ ho)
    have hne : B ≠ Sum.inl b := by rintro rfl; exact hq.2 hB
    apply hA B hne
    rcases B.endpoint_mem hB (Sym2.mem_mk_left _ _) with hint | ha
    · exact (B.interior_not_on_cycle hint (hv ▸ hx)).elim
    · exact ha
  have hnal : ¬ D.Alternates {x | x ∈ b.val} A := fun ha =>
    hn ((congrArg (fun T : Cycle G => T.Alternates {x | x ∈ b.val} A) hD).mp
      ((alternates_mapLe D (G.deleteEdges_le _) _ _).mpr ha))
  exact hD ▸ boundary_insert_chord_of_not_alternates e D Q A hends hattach hnal

/-- Two compatible bridges, one a chord, can be placed on the same side
of the prescribed cycle as soon as the other single-bridge piece is planar. -/
theorem boundary_of_compatible_chord_and_one_bridge (C : Cycle G) (b : C.Chord) (B : C.Bridge)
    (hne : B ≠ Sum.inl b) (hcover : ∀ D : C.Bridge, D = Sum.inl b ∨ D = B)
    (hc : G.Preconnected) (hp : IsPlanar (C.pieceGraph {B}))
    (hcomp : ¬ Bridge.Conflicts (C := C) (.inl b) B) : Nonempty C.BoundaryEmbedding := by
  refine C.boundary_of_compl_chord_of_not_alternates b hc ?_ B.attachments ?_ ?_
  · rw [C.compl_chord_eq_singleton b B hne hcover]
    exact Classical.choice (C.single_bridge_boundary_of_isPlanar B hc hp)
  · intro D hd
    exact ((hcover D).resolve_left hd) ▸ Set.Subset.rfl
  · exact fun h => hcomp (Or.inl h)

section

variable (C : Cycle G)

/-- Strictly between the two positions in the positive cyclic direction. -/
private def inOpenArc {n : ℕ} (a b k : Fin n) : Prop :=
  (a < k ∧ k < b) ∨ (k < b ∧ b < a) ∨ (b < a ∧ a < k)

omit [Fintype V] in
private theorem alternates_of_opposite_arcs {A B : Set V} {a b k z : Fin C.walk.length}
    (hk : inOpenArc a b k) (hz : inOpenArc b a z)
    (ha : C.vertexAt a ∈ A) (hb : C.vertexAt b ∈ A)
    (h₁ : C.vertexAt k ∈ B) (h₂ : C.vertexAt z ∈ B) : C.Alternates A B := by
  have hor : (a < k ∧ k < b ∧ b < z) ∨ (k < b ∧ b < z ∧ z < a) ∨
      (b < z ∧ z < a ∧ a < k) ∨ (z < a ∧ a < k ∧ k < b) := by
    unfold inOpenArc at hk hz
    omega
  rcases hor with ⟨h,i,j⟩ | ⟨h,i,j⟩ | ⟨h,i,j⟩ | ⟨h,i,j⟩
  · exact ⟨a,k,b,z,h,i,j,Or.inl ⟨ha,h₁,hb,h₂⟩⟩
  · exact ⟨k,b,z,a,h,i,j,Or.inr ⟨h₁,hb,h₂,ha⟩⟩
  · exact ⟨b,z,a,k,h,i,j,Or.inl ⟨hb,h₂,ha,h₁⟩⟩
  · exact ⟨z,a,k,b,h,i,j,Or.inr ⟨h₂,ha,h₁,hb⟩⟩

omit [Fintype V] in
private theorem not_alternates_of_empty_arc {a b : Fin C.walk.length} {e : Sym2 V} {A : Set V}
    (he : s(C.vertexAt a, C.vertexAt b) = e)
    (hempty : ∀ k, inOpenArc a b k → C.vertexAt k ∉ A) : ¬ C.Alternates {x | x ∈ e} A := by
  have ends {i : Fin C.walk.length} (h : C.vertexAt i ∈ e) : i = a ∨ i = b := by
    rw [← he, Sym2.mem_iff] at h
    exact h.imp (fun hh => C.vertexAt.injective hh) (fun hh => C.vertexAt.injective hh)
  have cross {i j k l : Fin C.walk.length} (hij : i < j) (hjk : j < k) (hkl : k < l)
      (h₁ : i = a ∨ i = b) (h₂ : k = a ∨ k = b) :
      inOpenArc a b j ∨ inOpenArc a b l := by unfold inOpenArc; omega
  have cross' {i j k l : Fin C.walk.length} (hij : i < j) (hjk : j < k) (hkl : k < l)
      (h₁ : j = a ∨ j = b) (h₂ : l = a ∨ l = b) :
      inOpenArc a b i ∨ inOpenArc a b k := by unfold inOpenArc; omega
  rintro ⟨i,j,k,l,hij,hjk,hkl,h | h⟩
  · rcases cross hij hjk hkl (ends h.1) (ends h.2.2.1) with hj | hl
    · exact hempty j hj h.2.1
    · exact hempty l hl h.2.2.2
  · rcases cross' hij hjk hkl (ends h.2.1) (ends h.2.2.2) with hi | hk
    · exact hempty i hi h.1
    · exact hempty k hk h.2.2.1

omit [Fintype V] in
/-- Choose a chord whose open arc is free of the distinguished attachments
and of every other remaining chord end. Endpoints of the arc may be shared. -/
private theorem exists_free_chord_relative (t : Finset C.Chord) (ht : t.Nonempty)
    (A : Set V)
    (hA : ∀ b ∈ t, ¬ C.Alternates {x | x ∈ b.val} A)
    (hpair : ∀ b ∈ t, ∀ d ∈ t, b ≠ d → ¬ C.Alternates {x | x ∈ b.val} {x | x ∈ d.val}) :
    ∃ b ∈ t, ¬ C.Alternates {x | x ∈ b.val} (A ∪ {x | ∃ d ∈ t, d ≠ b ∧ x ∈ d.val}) := by
  classical
  let I := Fin C.walk.length
  have positions (b : C.Chord) : ∃ l r : I, l < r ∧ s(C.vertexAt l, C.vertexAt r) = b.val := by
    let e : G.edgeSet := ⟨b.val,b.property.1⟩
    simpa only [SimpleGraph.dartOfEdge_edge] using ordered_ends C (SimpleGraph.dartOfEdge G e)
      (by simpa only [SimpleGraph.dartOfEdge_edge] using b.property.2.2)
  let arc (l r : I) := Finset.univ.filter (inOpenArc l r)
  have memarc {k l r : I} : k ∈ arc l r ↔ inOpenArc l r k := by simp [arc]
  let ok (p : I × I) := (∃ b ∈ t, s(C.vertexAt p.1, C.vertexAt p.2) = b.val) ∧
    ∀ k ∈ arc p.1 p.2, C.vertexAt k ∉ A
  let candidates := Finset.univ.filter ok
  have ok_iff (p : I × I) : p ∈ candidates ↔ ok p := by simp [candidates]
  have hcan : candidates.Nonempty := by
    obtain ⟨b,hb⟩ := ht
    obtain ⟨l,r,hlr,he⟩ := positions b
    rcases gap_of_not_alternates C _ A he (hA b hb) with h | h
    · refine ⟨(l,r), (ok_iff _).mpr ⟨⟨b,hb,he⟩,?_⟩⟩
      intro k hk
      have hh : inOpenArc l r k := memarc.mp hk
      unfold inOpenArc at hh
      rcases hh with ⟨h₁,h₂⟩ | ⟨_,h₂⟩ | ⟨h₂,_⟩
      · exact h k h₁ h₂
      · exact (lt_asymm hlr h₂).elim
      · exact (lt_asymm hlr h₂).elim
    · refine ⟨(r,l), (ok_iff _).mpr ⟨⟨b,hb,(Sym2.eq_swap ..).trans he⟩,?_⟩⟩
      intro k hk
      have hh : inOpenArc r l k := memarc.mp hk
      unfold inOpenArc at hh
      exact h k (by omega)
  obtain ⟨⟨l,r⟩,hcan,hmin⟩ := Finset.exists_min_image candidates (fun p => (arc p.1 p.2).card) hcan
  obtain ⟨⟨b,hb,he⟩,havoid⟩ := (ok_iff _).mp hcan
  have hends : C.vertexAt l ∈ b.val ∧ C.vertexAt r ∈ b.val :=
    ⟨he ▸ Sym2.mem_mk_left _ _, he ▸ Sym2.mem_mk_right _ _⟩
  refine ⟨b,hb,C.not_alternates_of_empty_arc he ?_⟩
  intro k hk hbad
  change inOpenArc l r k at hk
  rcases hbad with h | ⟨d,hd,hne,hkD⟩
  · exact havoid k (memarc.mpr hk) h
  obtain ⟨v,w,hvw,hed⟩ := positions d
  have hkw : k = v ∨ k = w := by
    rw [← hed, Sym2.mem_iff] at hkD
    exact hkD.imp (fun h => C.vertexAt.injective h) (fun h => C.vertexAt.injective h)
  obtain ⟨z, hkz, hdz⟩ : ∃ z : I, k ≠ z ∧ s(C.vertexAt k,C.vertexAt z) = d.val := by
    rcases hkw with rfl | rfl
    · exact ⟨w,hvw.ne,hed⟩
    · exact ⟨v,hvw.ne.symm,(Sym2.eq_swap ..).trans hed⟩
  have hz : ¬ inOpenArc r l z := fun ho => hpair b hb d hd hne.symm
    (C.alternates_of_opposite_arcs hk ho hends.1 hends.2 hkD (hdz ▸ Sym2.mem_mk_right _ _))
  have shorter (v w : I) (hedge : s(C.vertexAt v,C.vertexAt w) = d.val)
      (hsub : ∀ j, inOpenArc v w j → inOpenArc l r j) (hnot : ¬ inOpenArc v w k) : False := by
    have hle : arc v w ⊆ arc l r := fun j hj => memarc.mpr (hsub j (memarc.mp hj))
    have hlt := Finset.card_lt_card ((Finset.ssubset_iff_of_subset hle).mpr
      ⟨k,memarc.mpr hk,fun h => hnot (memarc.mp h)⟩)
    have hq : (v,w) ∈ candidates := (ok_iff _).mpr
      ⟨⟨d,hd,hedge⟩, fun j hj => havoid j (hle hj)⟩
    exact (Nat.not_lt_of_ge (hmin _ hq)) hlt
  by_cases horder : inOpenArc l z k
  · apply shorter k z hdz
    · intro j hj; unfold inOpenArc at *; omega
    · unfold inOpenArc; omega
  · apply shorter z k ((Sym2.eq_swap ..).trans hdz)
    · intro j hj; unfold inOpenArc at *; omega
    · unfold inOpenArc; omega

end

/-- With no distinguished attachments, a finite noncrossing chord family
has a chord that can be inserted last. -/
private theorem exists_chord_with_free_arc (C : Cycle G) (hex : Nonempty C.Chord)
    (hcomp : ∀ b d : C.Chord, b ≠ d → ¬ C.Alternates {x | x ∈ b.val} {x | x ∈ d.val}) :
    ∃ b : C.Chord, ¬ C.Alternates {x | x ∈ b.val}
      {x | ∃ d : C.Chord, d ≠ b ∧ x ∈ d.val} := by
  classical
  obtain ⟨b, _, h⟩ := C.exists_free_chord_relative Finset.univ (Finset.univ_nonempty_iff.mpr hex) ∅
    (fun _ _ => by simp [Alternates]) (fun d _ e _ => hcomp d e)
  exact ⟨b, by simpa using h⟩

/-- All pairwise compatible chords of a spanning cycle can be placed on
one side simultaneously, with the original oriented cycle as a face. -/
theorem boundary_of_noncrossing_chords (C : Cycle G) (hspan : C.vertices = Set.univ)
    (hcomp : ∀ b d : C.Chord, b ≠ d → ¬ C.Alternates {x | x ∈ b.val} {x | x ∈ d.val}) :
    Nonempty C.BoundaryEmbedding := by
  classical
  generalize hn : G.edgeFinset.card = n
  induction n using Nat.strong_induction_on generalizing G with
  | h n ih =>
    by_cases hex : Nonempty C.Chord
    · obtain ⟨b, hfree⟩ := C.exists_chord_with_free_arc hex hcomp
      let e : G.edgeSet := ⟨b.val, b.property.1⟩
      let H := G.deleteEdges {(e : Sym2 V)}
      let D : Cycle H := ⟨C.base, C.walk.toDeleteEdge b.val b.property.2.1, C.isCycle.transfer _⟩
      have hD : D.mapLe (G.deleteEdges_le _) = C := by
        cases C with
        | mk v p hp =>
          unfold D mapLe
          congr 1
          exact Walk.map_toDeleteEdges_eq _ (fun z hz heq => b.property.2.1 ((heq : z = b.val) ▸ hz))
      have hv : D.vertices = C.vertices := by
        simpa only [vertices, mapLe, Walk.support_mapLe_eq_support] using congrArg vertices hD
      have hedges : D.edges = C.edges := by
        simpa only [edges, mapLe, Walk.edges_mapLe_eq_edges] using congrArg edges hD
      have alt (A B : Set V) : D.Alternates A B ↔ C.Alternates A B :=
        (alternates_mapLe D (G.deleteEdges_le _) A B).symm.trans
          (iff_of_eq (congrArg (fun Z : Cycle G => Z.Alternates A B) hD))
      let lift (z : D.Chord) : C.Chord :=
        ⟨z.val, edgeSet_mono (G.deleteEdges_le _) z.property.1, hedges ▸ z.property.2.1,
          hv ▸ z.property.2.2⟩
      have hlt : H.edgeFinset.card < n := by
        have hh := SimpleGraph.card_edgeFinset_deleteEdge_add_one G e
        change H.edgeFinset.card + 1 = G.edgeFinset.card at hh
        omega
      obtain ⟨P⟩ := ih H.edgeFinset.card hlt D (hv.trans hspan) (fun z w hne ha =>
        hcomp (lift z) (lift w) (fun eq => hne (Subtype.ext (congrArg (fun b : C.Chord => b.val) eq))) ((alt _ _).mp ha)) (by
          apply congrArg Finset.card; ext z; simp only [SimpleGraph.mem_edgeFinset])
      apply hD ▸ boundary_insert_chord_of_not_alternates e D P {x | ∃ d : C.Chord, d ≠ b ∧ x ∈ d.val}
        (fun x hx => hv.symm ▸ b.property.2.2 x hx) ?_ (fun ha => hfree ((alt _ _).mp ha))
      intro q _ hq
      have hmem := q.edge_mem
      change q.edge ∈ (G.deleteEdges {b.val}).edgeSet at hmem
      rw [edgeSet_deleteEdges] at hmem
      let z : C.Chord := ⟨q.edge, hmem.1, hedges ▸ hq, fun x _ => hspan.symm ▸ Set.mem_univ x⟩
      exact ⟨z, fun heq => hmem.2 (congrArg Subtype.val heq), Sym2.mem_mk_left _ _⟩
    · have hedge : G.edgeSet = C.edges := by
        apply Set.Subset.antisymm _ C.edges_subset
        intro z hz
        by_contra ho
        exact hex ⟨⟨z,hz,ho,fun x _ => hspan.symm ▸ Set.mem_univ x⟩⟩
      have hx (x : V) : G.Reachable x C.base := by
        have hm : x ∈ C.vertices := hspan.symm ▸ Set.mem_univ x
        exact (C.walk.takeUntil x hm).reachable.symm
      exact ⟨C.boundaryEmbeddingOfEdgeSetEq
        { preconnected := fun x y => (hx x).trans (hx y).symm, nonempty := ⟨C.base⟩ } hedge⟩

omit [Fintype V] in
private theorem component_vertexAt_val (C : Cycle G) (S : Set C.Bridge)
    (i : Fin (C.componentCycle S).walk.length) :
    ((C.componentCycle S).vertexAt i).val = C.vertexAt (finCongr (C.componentCycle_length S) i) := by
  let D := C.componentCycle S
  change (D.walk.getVert i.val).val = C.walk.getVert i.val
  calc
    _ = (C.pieceCycle S).walk.getVert i.val :=
      (Walk.getVert_map (Embedding.induce (C.pieceComponent S).supp).toHom D.walk i.val).symm.trans
        (congrArg (fun p => p.getVert i.val) (C.map_componentCycle_walk S))
    _ = C.walk.getVert i.val :=
      (Walk.getVert_map (Hom.ofLE (C.pieceGraph_le S)) (C.pieceCycle S).walk i.val).symm.trans
        (congrArg (fun Z : Cycle G => Z.walk.getVert i.val) (C.mapLe_pieceCycle S _))

/-- Assemble an arbitrary chosen family of compatible chord bridges in the
original graph. Unselected bridges may include off-cycle components. -/
theorem boundary_of_compatible_chord_piece (C : Cycle G) (S : Set C.Bridge)
    (hch : ∀ B ∈ S, ∃ b : C.Chord, B = Sum.inl b)
    (hcomp : ∀ B ∈ S, ∀ E ∈ S, B ≠ E → ¬ B.Conflicts E) :
    Nonempty ((C.componentCycle S).BoundaryEmbedding) := by
  classical
  let K := C.pieceComponent S
  let D := C.componentCycle S
  letI : Fintype K := Fintype.ofFinite _
  have mem_edges (z : Sym2 K) :
      z ∈ K.toSimpleGraph.edgeSet ↔ Sym2.map Subtype.val z ∈ (C.pieceGraph S).edgeSet := by
    induction z using Sym2.inductionOn with | hf x y => rfl
  have hspan : D.vertices = Set.univ := by
    obtain ⟨y, _, hy⟩ := D.exists_vertex_ne D.base
    letI : Nontrivial K := ⟨⟨y, D.base, hy⟩⟩
    apply Set.eq_univ_of_forall
    intro x
    have hxs : x ∈ K.toSimpleGraph.support := by
      rw [K.connected_toSimpleGraph.preconnected.support_eq_univ]; trivial
    obtain ⟨w, hw⟩ := hxs
    have hmem := (mem_edges s(x,w)).mp hw
    rw [C.edgeSet_pieceGraph, C.mem_pieceEdges] at hmem
    have hx : x.val ∈ C.vertices := by
      rcases hmem with h | ⟨B, hB, h⟩
      · exact C.vertex_mem_of_mem_edge h (Sym2.mem_mk_left _ _)
      · obtain ⟨b, rfl⟩ := hch B hB
        exact b.property.2.2 _ ((h : s(x.val,w.val) = b.val) ▸ Sym2.mem_mk_left _ _)
    rw [← C.componentCycle_vertices S] at hx
    obtain ⟨v,hv,he⟩ := hx
    exact (Subtype.ext he : v = x) ▸ hv
  let lift (b : D.Chord) : C.Chord :=
    ⟨Sym2.map Subtype.val b.val, edgeSet_mono (C.pieceGraph_le S) ((mem_edges _).mp b.property.1),
      fun hh => b.property.2.1 ((C.mem_componentCycle_edges_iff S _).mpr hh), by
        intro x hx
        obtain ⟨v,hv,rfl⟩ := Sym2.mem_map.mp hx
        rw [← C.componentCycle_vertices S]
        exact ⟨v,b.property.2.2 _ hv,rfl⟩⟩
  have selected (b : D.Chord) : (Sum.inl (lift b) : C.Bridge) ∈ S :=
    (C.bridge_edge_mem_pieceGraph_iff (B := .inl (lift b)) rfl).mp ((mem_edges _).mp b.property.1)
  let I : Fin D.walk.length ≃ Fin C.walk.length := finCongr (C.componentCycle_length S)
  have member {i : Fin D.walk.length} {b : D.Chord} (h : D.vertexAt i ∈ b.val) :
      C.vertexAt (I i) ∈ (lift b).val := Sym2.mem_map.mpr ⟨_, h, C.component_vertexAt_val S i⟩
  apply D.boundary_of_noncrossing_chords hspan
  intro b d hne ha
  have hBD : (Sum.inl (lift b) : C.Bridge) ≠ Sum.inl (lift d) := by
    intro h
    have eq := congrArg (fun q : C.Chord => q.val) (Sum.inl.inj h)
    exact hne (Subtype.ext (Sym2.map.injective Subtype.val_injective eq))
  apply hcomp _ (selected b) _ (selected d) hBD
  left
  obtain ⟨i,j,k,l,hij,hjk,hkl,h | h⟩ := ha
  · exact ⟨I i,I j,I k,I l,hij,hjk,hkl,Or.inl
      ⟨member h.1, member h.2.1, member h.2.2.1, member h.2.2.2⟩⟩
  · exact ⟨I i,I j,I k,I l,hij,hjk,hkl,Or.inr
      ⟨member h.1, member h.2.1, member h.2.2.1, member h.2.2.2⟩⟩

/-- A routing side that consists entirely of chord bridges has a certified
boundary embedding, independently of the bridges on the opposite side. -/
theorem boundary_of_chord_side (C : Cycle G) (s : C.SideAssignment) (i : Fin 2)
    (hch : ∀ B ∈ C.sideBridges s i, ∃ b : C.Chord, B = Sum.inl b) :
    Nonempty ((C.componentCycle (C.sideBridges s i)).BoundaryEmbedding) :=
  C.boundary_of_compatible_chord_piece _ hch
    (fun _ hB _ hD hne hf => s.ne_of_conflicts hne hf (hB.trans hD.symm))

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle

open _root_.SimpleGraph
universe u
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

private theorem piece_insert_chord_adj (S : Set C.Bridge) (b : C.Chord) (x y : V) :
    (C.pieceGraph (insert (.inl b) S)).Adj x y ↔
      (C.pieceGraph S).Adj x y ∨ s(x,y) = b.val := by
  change s(x,y) ∈ (C.pieceGraph _).edgeSet ↔ s(x,y) ∈ (C.pieceGraph S).edgeSet ∨ _
  simp only [edgeSet_pieceGraph, mem_pieceEdges, Set.mem_insert_iff]
  constructor
  · rintro (h | ⟨B, rfl | hB, h⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr ⟨B,hB,h⟩)
  · rintro ((h | ⟨B,hB,h⟩) | h)
    · exact Or.inl h
    · exact Or.inr ⟨B, Or.inr hB, h⟩
    · exact Or.inr ⟨.inl b, Or.inl rfl, h⟩

private theorem piece_insert_chord_carrier (S : Set C.Bridge) (b : C.Chord) :
    (C.pieceComponent S).supp = (C.pieceComponent (insert (.inl b) S)).supp := by
  let T := insert (.inl b) S
  have back {x y : V} (p : (C.pieceGraph T).Walk x y) : (C.pieceGraph S).Reachable x y := by
    induction p with
    | nil => exact Reachable.refl _
    | @cons x v y h p ih =>
      apply Reachable.trans _ ih
      rcases (C.piece_insert_chord_adj S b _ _).mp h with he | he
      · exact he.reachable
      · have ends := b.property.2.2
        rw [← he] at ends
        exact (C.reachable_base_of_on_cycle S (ends x (Sym2.mem_mk_left _ _))).trans
          (C.reachable_base_of_on_cycle S (ends v (Sym2.mem_mk_right _ _))).symm
  ext x
  change (C.pieceGraph S).connectedComponentMk x = (C.pieceGraph S).connectedComponentMk C.base ↔
    (C.pieceGraph T).connectedComponentMk x = (C.pieceGraph T).connectedComponentMk C.base
  rw [ConnectedComponent.eq, ConnectedComponent.eq]
  exact ⟨fun h => h.mono (C.pieceGraph_mono (Set.subset_insert _ _)), fun ⟨p⟩ => back p⟩

private theorem component_support_values (S : Set C.Bridge) :
    (C.componentCycle S).walk.support.map Subtype.val = C.walk.support := by
  have hw := congrArg Walk.support (C.map_componentCycle_walk S)
  rw [Walk.support_map] at hw
  exact hw.trans (Walk.support_transfer C.walk _)

private theorem component_vertex_iff (S : Set C.Bridge) (x : C.pieceComponent S) :
    x ∈ (C.componentCycle S).vertices ↔ x.val ∈ C.vertices := by
  rw [← C.componentCycle_vertices S]
  exact ⟨fun h => ⟨x,h,rfl⟩, fun ⟨v,hv,he⟩ => (Subtype.ext he : v = x) ▸ hv⟩

private theorem alternates_from_component (S : Set C.Bridge) {A B : Set V}
    (h : (C.componentCycle S).Alternates (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B)) :
    C.Alternates A B := by
  let D := C.componentCycle S
  let I := finCongr (C.componentCycle_length S)
  obtain ⟨i,j,k,l,hij,hjk,hkl,hm⟩ := h
  exact ⟨I i,I j,I k,I l,hij,hjk,hkl, by simpa only [Set.mem_preimage, C.component_vertexAt_val] using hm⟩

/-- Insert a chord into an actual selected piece, including when the ambient
graph contains other components outside the piece. -/
theorem boundary_insert_chord_piece [Fintype V] (S : Set C.Bridge) (b : C.Chord)
    (hb : (Sum.inl b : C.Bridge) ∉ S) (P : (C.componentCycle S).BoundaryEmbedding)
    (hn : ¬ C.Alternates {x | x ∈ b.val} {x | ∃ B ∈ S, x ∈ B.attachments}) :
    Nonempty (C.componentCycle (insert (.inl b) S)).BoundaryEmbedding := by
  classical
  let T := insert (.inl b) S
  let K := C.pieceComponent S
  let L := C.pieceComponent T
  let D := C.componentCycle T
  letI : Fintype L := Fintype.ofFinite _
  have hKL : K.supp = L.supp := C.piece_insert_chord_carrier S b
  let d := SimpleGraph.dartOfEdge G ⟨b.val,b.property.1⟩
  have hd : d.edge = b.val := SimpleGraph.dartOfEdge_edge _ _
  have ends (x : V) (h : x ∈ d.edge) := b.property.2.2 x (hd ▸ h)
  let x : L := ⟨d.fst, C.mem_pieceComponent_of_on_cycle T (ends _ (Sym2.mem_mk_left _ _))⟩
  let y : L := ⟨d.snd, C.mem_pieceComponent_of_on_cycle T (ends _ (Sym2.mem_mk_right _ _))⟩
  let e : L.toSimpleGraph.edgeSet := ⟨s(x,y), (C.piece_insert_chord_adj S b _ _).mpr (Or.inr hd)⟩
  have he : Sym2.map Subtype.val e.val = b.val := hd
  let H := L.toSimpleGraph.deleteEdges {e.val}
  have adj (v w : L) : H.Adj v w ↔ (C.pieceGraph S).Adj v.val w.val := by
    rw [deleteEdges_adj]
    change ((C.pieceGraph T).Adj v.val w.val ∧ s(v,w) ∉ ({e.val} : Set _)) ↔ _
    rw [C.piece_insert_chord_adj S b]
    have eq : s(v,w) = e.val ↔ s(v.val,w.val) = b.val := by
      rw [← he]
      exact (Sym2.map.injective Subtype.val_injective).eq_iff.symm
    constructor
    · rintro ⟨h | h, hne⟩
      · exact h
      · exact (hne (eq.mpr h)).elim
    · intro h
      refine ⟨Or.inl h, ?_⟩
      intro hh
      have hbad : b.val ∈ (C.pieceGraph S).edgeSet := (eq.mp hh) ▸ h
      exact hb ((C.bridge_edge_mem_pieceGraph_iff (S := S) (B := .inl b) rfl).mp hbad)
  let F : K.toSimpleGraph ≃g H :=
    { toEquiv := { toFun := fun v => ⟨v.val,(Set.ext_iff.mp hKL v.val).mp v.property⟩
                   invFun := fun v => ⟨v.val,(Set.ext_iff.mp hKL v.val).mpr v.property⟩
                   left_inv := fun _ => rfl
                   right_inv := fun _ => rfl }
      map_rel_iff' := by intro v w; exact adj _ _ }
  have hnot : e.val ∉ D.edges := fun h => b.property.2.1 (he ▸ (C.mem_componentCycle_edges_iff T _).mp h)
  let Q : Cycle H := ⟨D.base, D.walk.toDeleteEdge e.val hnot, D.isCycle.transfer _⟩
  have hQ : Q.mapLe (L.toSimpleGraph.deleteEdges_le _) = D := by
    have aux {W : Type u} {J : SimpleGraph W} (Z : Cycle J) (z : Sym2 W) (hz : z ∉ Z.edges) :
        (Cycle.mk Z.base (Z.walk.toDeleteEdge z hz) (Z.isCycle.transfer _)).mapLe
          (J.deleteEdges_le _) = Z := by
      cases Z with
      | mk v p hp =>
        unfold mapLe
        congr 1
        exact Walk.map_toDeleteEdges_eq _ (fun f hf heq => hz ((heq : f = z) ▸ hf))
    exact aux D e.val hnot
  have hwalk : (C.componentCycle S).walk.map F.toHom = Q.walk := by
    apply Walk.ext_support
    apply Subtype.val_injective.list_map
    simp only [Walk.support_map, List.map_map]
    change (C.componentCycle S).walk.support.map Subtype.val =
      (D.walk.toDeleteEdge e.val hnot).support.map Subtype.val
    rw [Walk.support_transfer]
    exact (C.component_support_values S).trans (C.component_support_values T).symm
  let E := SimpleGraph.Iso.dartEquiv F
  have hlist : Q.walk.darts = (C.componentCycle S).walk.darts.map E := by
    simpa only [Walk.darts_map] using (congrArg Walk.darts hwalk).symm
  let R := P.rotation.mapIso F
  have hf : Q.IsFacial R := by
    intro z hz
    rw [hlist] at hz
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
    have hm : E a ∈ Q.walk.darts := hlist ▸ List.mem_map_of_mem ha
    have hnext : R.facePerm (E a) ∈ Q.walk.darts := by
      rw [hlist, P.rotation.mapIso_facePerm_apply, P.facial a ha]
      exact List.mem_map_of_mem (((C.componentCycle S).boundaryPerm_mem_iff a).mpr ha)
    exact Q.dart_eq_of_fst_eq hnext ((Q.boundaryPerm_mem_iff _).mpr hm)
      ((R.facePerm_fst _).trans (Q.boundaryPerm_fst hm).symm)
  let A : Set V := {v | ∃ B ∈ S, v ∈ B.attachments}
  have hv : Q.vertices = D.vertices := by
    simpa only [vertices, mapLe, Walk.support_mapLe_eq_support] using congrArg vertices hQ
  have hed : Q.edges = D.edges := by
    simpa only [edges, mapLe, Walk.edges_mapLe_eq_edges] using congrArg edges hQ
  have heb (w : L) : w ∈ e.val ↔ w.val ∈ b.val := by
    rw [← he, Sym2.mem_map]
    exact ⟨fun h => ⟨w,h,rfl⟩, fun ⟨z,hz,eq⟩ => (Subtype.ext eq : z = w) ▸ hz⟩
  apply hQ ▸ boundary_insert_chord_of_not_alternates e Q ⟨R,P.certificate.mapIso F,hf⟩
    (Subtype.val ⁻¹' A) (fun w hw => hv.symm ▸ (C.component_vertex_iff T w).mpr
      (b.property.2.2 _ ((heb w).mp hw))) ?_ ?_
  · intro q hq hnq
    have h := (adj _ _).mp q.adj
    change s(q.fst.val,q.snd.val) ∈ (C.pieceGraph S).edgeSet at h
    rw [edgeSet_pieceGraph, mem_pieceEdges] at h
    rcases h with h | ⟨B,hB,heB⟩
    · exact (hnq (hed.symm ▸ (C.mem_componentCycle_edges_iff T q.edge).mpr h)).elim
    · refine ⟨B,hB,?_⟩
      rcases B.endpoint_mem heB (Sym2.mem_mk_left _ _) with hi | ha
      · exact (B.interior_not_on_cycle hi ((C.component_vertex_iff T _).mp (hv ▸ hq))).elim
      · exact ha
  · intro ha
    have hset : {w : L | w ∈ e.val} = Subtype.val ⁻¹' {v | v ∈ b.val} := Set.ext heb
    rw [hset] at ha
    apply hn
    apply C.alternates_from_component T
    exact (congrArg (fun Z : Cycle L.toSimpleGraph =>
      Z.Alternates (Subtype.val ⁻¹' {v | v ∈ b.val}) (Subtype.val ⁻¹' A)) hQ).mp
      ((alternates_mapLe Q _ _ _).mpr ha)


private theorem alternates_mono_right {A S T : Set V} (hST : S ⊆ T)
    (h : C.Alternates A S) : C.Alternates A T := by
  obtain ⟨i,j,k,l,hij,hjk,hkl,h | h⟩ := h
  · exact ⟨i,j,k,l,hij,hjk,hkl,Or.inl ⟨h.1,hST h.2.1,h.2.2.1,hST h.2.2.2⟩⟩
  · exact ⟨i,j,k,l,hij,hjk,hkl,Or.inr ⟨hST h.1,h.2.1,hST h.2.2.1,h.2.2.2⟩⟩

/-- Add any finite family of compatible chord bridges to one embedded bridge. -/
theorem boundary_of_one_bridge_and_chords [Fintype V] (S : Set C.Bridge) (B : C.Bridge)
    (hB : B ∈ S) (hrest : ∀ E ∈ S, E ≠ B → ∃ b : C.Chord, E = Sum.inl b)
    (hcomp : ∀ E ∈ S, ∀ F ∈ S, E ≠ F → ¬ E.Conflicts F)
    (hbase : Nonempty (C.componentCycle {B}).BoundaryEmbedding) :
    Nonempty (C.componentCycle S).BoundaryEmbedding := by
  classical
  let all := Finset.univ.filter (fun b : C.Chord => (Sum.inl b : C.Bridge) ∈ S ∧ Sum.inl b ≠ B)
  let piece (t : Finset C.Chord) : Set C.Bridge := insert B (Sum.inl '' (↑t : Set C.Chord))
  have memAll (b : C.Chord) : b ∈ all ↔ (Sum.inl b : C.Bridge) ∈ S ∧ Sum.inl b ≠ B := by
    simp [all]
  have assembly (t : Finset C.Chord) : t ⊆ all → Nonempty (C.componentCycle (piece t)).BoundaryEmbedding := by
    refine Finset.strongInductionOn t ?_
    intro t ih ht
    by_cases he : t.Nonempty
    · have sel (d : C.Chord) (hd : d ∈ t) := (memAll d).mp (ht hd)
      obtain ⟨b,hbt,hn⟩ := C.exists_free_chord_relative t he B.attachments
        (fun d hd h => hcomp _ (sel d hd).1 B hB (sel d hd).2 (Or.inl h))
        (fun d hd e ee hne h => hcomp _ (sel d hd).1 _ (sel e ee).1
          (fun eq => hne (Sum.inl.inj eq)) (Or.inl h))
      obtain ⟨P⟩ := ih (t.erase b) (Finset.erase_ssubset hbt) ((Finset.erase_subset b t).trans ht)
      have hnb : (Sum.inl b : C.Bridge) ∉ piece (t.erase b) := by
        rintro (h | ⟨d,hd,eq⟩)
        · exact (sel b hbt).2 h
        · exact (Finset.mem_erase.mp hd).1 (Sum.inl.inj eq)
      have hattach : {x | ∃ E ∈ piece (t.erase b), x ∈ E.attachments} ⊆
          B.attachments ∪ {x | ∃ d ∈ t, d ≠ b ∧ x ∈ d.val} := by
        rintro x ⟨E,hE,hx⟩
        rcases hE with rfl | ⟨d,hd,rfl⟩
        · exact Or.inl hx
        · exact Or.inr ⟨d,(Finset.mem_erase.mp hd).2,(Finset.mem_erase.mp hd).1,hx⟩
      have heq : piece t = insert (Sum.inl b) (piece (t.erase b)) := by
        have ht₁ : (↑t : Set C.Chord) = insert b (↑(t.erase b) : Set C.Chord) := by
          rw [← Finset.coe_insert, Finset.insert_erase hbt]
        calc
          piece t = insert B (Sum.inl '' (insert b (↑(t.erase b) : Set C.Chord))) :=
            congrArg (fun X : Set C.Chord => insert B (Sum.inl '' X)) ht₁
          _ = _ := by rw [Set.image_insert_eq]; exact Set.insert_comm ..
      rw [heq]
      exact C.boundary_insert_chord_piece _ b hnb P (fun h => hn (C.alternates_mono_right hattach h))
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp he
      have hzero : piece ∅ = {B} := by
        ext E
        change (E = B ∨ ∃ d : C.Chord, d ∈ (∅ : Finset C.Chord) ∧ Sum.inl d = E) ↔ E = B
        simp
      exact hzero.symm ▸ hbase
  have cover : piece all = S := by
    ext E
    constructor
    · rintro (rfl | ⟨b,hb,rfl⟩)
      · exact hB
      · exact ((memAll b).mp hb).1
    · intro hE
      by_cases h : E = B
      · exact Or.inl h
      · obtain ⟨b,rfl⟩ := hrest E hE h
        exact Or.inr ⟨b,(memAll b).mpr ⟨hE,h⟩,rfl⟩
  exact cover ▸ assembly all (by rfl)

private theorem boundary_of_at_most_one_component_side_aux [Fintype V]
    (s : C.SideAssignment) (i : Fin 2)
    (hone : Set.Subsingleton {c : C.outsideGraph.ConnectedComponent | Sum.inr c ∈ C.sideBridges s i})
    (hbase : ∀ c : C.outsideGraph.ConnectedComponent, Sum.inr c ∈ C.sideBridges s i →
      Nonempty (C.componentCycle {Sum.inr c}).BoundaryEmbedding) :
    Nonempty (C.componentCycle (C.sideBridges s i)).BoundaryEmbedding := by
  classical
  by_cases hex : ∃ c : C.outsideGraph.ConnectedComponent, Sum.inr c ∈ C.sideBridges s i
  · obtain ⟨c,hcS⟩ := hex
    apply C.boundary_of_one_bridge_and_chords _ (.inr c) hcS ?_
      (fun _ hD _ hE hne hf => s.ne_of_conflicts hne hf (hD.trans hE.symm))
      (hbase c hcS)
    intro E hE hne
    cases E with
    | inl b => exact ⟨b,rfl⟩
    | inr d => exact (hne (congrArg Sum.inr (hone hE hcS))).elim
  · apply C.boundary_of_chord_side s i
    intro E hE
    cases E with
    | inl b => exact ⟨b,rfl⟩
    | inr d => exact (hex ⟨d,hE⟩).elim

/-- A side with at most one outside-component bridge has a facial embedding
of its prescribed cycle in the edge-minimal counterexample setting. -/
theorem boundary_of_at_most_one_component_side [Fintype V] [Nontrivial C.Bridge]
    (s : C.SideAssignment) (i : Fin 2)
    (hone : Set.Subsingleton {c : C.outsideGraph.ConnectedComponent | Sum.inr c ∈ C.sideBridges s i})
    (hmin : Kuratowski.EdgeMinimalNonplanar G) (hc : G.Preconnected) :
    Nonempty (C.componentCycle (C.sideBridges s i)).BoundaryEmbedding :=
  C.boundary_of_at_most_one_component_side_aux s i hone
    (fun c _ => C.single_bridge_boundary_of_minimal (.inr c) hmin hc)

/-- If one side of a connected edge-minimal counterexample is a single
chord, deleting the cycle must leave at least two components. -/
theorem exists_two_outside_components_of_singleton_chord_side [Fintype V]
    (s : C.SideAssignment) (i : Fin 2) (b : C.Chord)
    (hs : C.sideBridges s i = {Sum.inl b})
    (hmin : Kuratowski.EdgeMinimalNonplanar G) (hc : G.Preconnected) :
    ∃ c d : C.outsideGraph.ConnectedComponent, c ≠ d := by
  classical
  let j : Fin 2 := if i = 0 then 1 else 0
  have hij : i ≠ j := by fin_cases i <;> decide
  have hother : C.sideBridges s j = ({Sum.inl b}ᶜ : Set C.Bridge) := by
    rw [← hs]
    ext E
    change s E = j ↔ s E ≠ i
    omega
  by_contra! h
  have hone : Set.Subsingleton {c : C.outsideGraph.ConnectedComponent | Sum.inr c ∈ C.sideBridges s j} :=
    fun c _ d _ => h c d
  obtain ⟨P⟩ := C.boundary_of_at_most_one_component_side_aux s j hone (fun c _ =>
    C.single_bridge_boundary_of_isPlanar (.inr c) hc
      (C.isPlanar_single_bridge_piece hmin hc (.inr c) (.inl b) (by simp)))
  exact hmin.1 (C.isPlanar_of_compl_chord_boundary b hc (hother ▸ P))

end GraphFormalization.CycleBridge.Cycle


namespace GraphFormalization.CycleBridge.Cycle

open _root_.SimpleGraph
universe u
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- The chosen bridge attaches in the closed interval. Other selected bridges
may attach at its ends, but none attaches strictly between them. -/
structure SeparatingBridgeInterval (S : Set C.Bridge) where
  bridge : C.Bridge
  selected : bridge ∈ S
  first : Fin C.walk.length
  last : Fin C.walk.length
  first_mem : C.vertexAt first ∈ bridge.attachments
  last_mem : C.vertexAt last ∈ bridge.attachments
  covers : ∀ k, C.vertexAt k ∈ bridge.attachments → first ≤ k ∧ k ≤ last
  clear : ∀ D ∈ S, D ≠ bridge → ∀ k, first < k → k < last → C.vertexAt k ∉ D.attachments

/-- Every nonempty compatible family has a bridge that can be separated
along a single interval of the original cycle. -/
theorem exists_separating_bridge_interval [Finite V] (S : Set C.Bridge) (hne : S.Nonempty)
    (hc : G.Preconnected) (hcompat : ∀ B ∈ S, ∀ D ∈ S, B ≠ D → ¬ B.Conflicts D) :
    Nonempty (C.SeparatingBridgeInterval S) := by
  classical
  let idx (B : C.Bridge) := Finset.univ.filter (fun k => C.vertexAt k ∈ B.attachments)
  have mem (B : C.Bridge) (k) : k ∈ idx B ↔ C.vertexAt k ∈ B.attachments := by simp [idx]
  have inhabited (B : C.Bridge) : (idx B).Nonempty := by
    obtain ⟨v,hv⟩ := B.attachments_nonempty hc
    obtain ⟨k,rfl⟩ := (C.range_vertexAt.symm ▸ B.attachments_subset hv : v ∈ Set.range C.vertexAt)
    exact ⟨k,(mem _ _).mpr hv⟩
  let lo (B : C.Bridge) := (idx B).min' (inhabited B)
  let hi (B : C.Bridge) := (idx B).max' (inhabited B)
  have leftMem (B : C.Bridge) := (mem B (lo B)).mp ((idx B).min'_mem _)
  have rightMem (B : C.Bridge) := (mem B (hi B)).mp ((idx B).max'_mem _)
  have bounds (B : C.Bridge) (k) (hk : C.vertexAt k ∈ B.attachments) : lo B ≤ k ∧ k ≤ hi B :=
    ⟨Finset.min'_le _ _ ((mem B k).mpr hk),Finset.le_max' _ _ ((mem B k).mpr hk)⟩
  let inner (B : C.Bridge) := ∃ k, lo B < k ∧ k < hi B ∧ C.vertexAt k ∈ B.attachments
  -- For equal spans, prefer a bridge with an interior attachment.
  let rank (B : C.Bridge) := 2 * ((hi B).val - (lo B).val) + if inner B then 0 else 1
  let t := S.toFinite.toFinset
  have ht (B : C.Bridge) : B ∈ t ↔ B ∈ S := Set.Finite.mem_toFinset _
  obtain ⟨B,hB,hmin⟩ := t.exists_min_image rank (by
    obtain ⟨D,hD⟩ := hne
    exact ⟨D,(ht D).mpr hD⟩)
  refine ⟨⟨B,(ht B).mp hB,lo B,hi B,leftMem B,rightMem B,bounds B,?_⟩⟩
  intro D hD hDB k hlk hkr hk
  have nc := hcompat B ((ht B).mp hB) D hD hDB.symm
  have leftBound : lo B ≤ lo D := by
    by_contra! h
    exact nc (Or.inl ⟨lo D,lo B,k,hi B,h,hlk,hkr,
      Or.inr ⟨leftMem D,leftMem B,hk,rightMem B⟩⟩)
  have rightBound : hi D ≤ hi B := by
    by_contra! h
    exact nc (Or.inl ⟨lo B,k,hi B,hi D,hlk,hkr,h,
      Or.inl ⟨leftMem B,hk,rightMem B,rightMem D⟩⟩)
  have score := hmin D ((ht D).mpr hD)
  have nonneg := (bounds D _ (leftMem D)).2
  have span : (hi B).val - (lo B).val ≤ (hi D).val - (lo D).val := by
    unfold rank at score
    split at score <;> split at score <;> omega
  have same : lo B = lo D ∧ hi B = hi D := by
    simp only [Fin.le_def] at leftBound rightBound nonneg
    constructor <;> apply Fin.ext <;> omega
  have din : inner D := ⟨k,same.1 ▸ hlk,same.2 ▸ hkr,hk⟩
  have bin : inner B := by
    by_contra hb
    simp only [rank,if_neg hb,if_pos din,Nat.add_zero,same.1,same.2] at score
    omega
  obtain ⟨j,hlj,hjr,hj⟩ := bin
  have dl : C.vertexAt (lo B) ∈ D.attachments := same.1.symm ▸ leftMem D
  have dr : C.vertexAt (hi B) ∈ D.attachments := same.2.symm ▸ rightMem D
  rcases lt_trichotomy j k with hjk | rfl | hkj
  · exact nc (Or.inl ⟨lo B,j,k,hi B,hlj,hjk,hkr,Or.inr ⟨dl,hj,hk,rightMem B⟩⟩)
  · exact nc (Or.inr ⟨_,_,_,C.vertexAt.injective.ne hlj.ne,C.vertexAt.injective.ne (hlj.trans hjr).ne,
      C.vertexAt.injective.ne hjr.ne,⟨leftMem B,dl⟩,⟨hj,hk⟩,⟨rightMem B,dr⟩⟩)
  · exact nc (Or.inl ⟨lo B,k,j,hi B,hlk,hkj,hjr,Or.inl ⟨leftMem B,hk,hj,dr⟩⟩)


variable {C}

/-- Cyclically indexed forward darts of the selected piece. -/
def pieceDartAt (S : Set C.Bridge) (i : Fin C.walk.length) :
    (C.pieceComponent S).toSimpleGraph.Dart :=
  (C.componentCycle S).walk.darts[i.val]'(by
    rw [Walk.length_darts,C.componentCycle_length]; exact i.isLt)

private theorem pieceDartAt_mem (S : Set C.Bridge) (i : Fin C.walk.length) :
    pieceDartAt (C := C) S i ∈ (C.componentCycle S).walk.darts := List.getElem_mem _

private theorem pieceDartAt_fst (S : Set C.Bridge) (i : Fin C.walk.length) :
    (pieceDartAt (C := C) S i).fst.val = C.vertexAt i := by
  let j := (finCongr (C.componentCycle_length S)).symm i
  change (((C.componentCycle S).walk.darts[i.val]'_).fst).val = _
  rw [Walk.darts_getElem_eq_getVert]
  exact C.component_vertexAt_val S j

private theorem pieceDartAt_next (S : Set C.Bridge) {i j : Fin C.walk.length}
    (h : i.val + 1 = j.val) :
    (C.componentCycle S).boundaryPerm (pieceDartAt S i) = pieceDartAt S j := by
  classical
  letI : DecidableEq (C.pieceComponent S) := Classical.decEq _
  unfold boundaryPerm pieceDartAt
  rw [List.formPerm_apply_getElem _ (C.componentCycle S).darts_nodup]
  congr 1
  rw [Walk.length_darts,C.componentCycle_length,h,Nat.mod_eq_of_lt j.isLt]

/-- On the open interval, deleting the distinguished bridge leaves only
cycle edges incident at a cycle vertex. -/
private theorem clear_after_omitting {S : Set C.Bridge} (I : C.SeparatingBridgeInterval S)
    {k : Fin C.walk.length} (hl : I.first < k) (hr : k < I.last)
    (q : (C.pieceComponent (S \ {I.bridge})).toSimpleGraph.Dart)
    (hfst : q.fst.val = C.vertexAt k) :
    q.edge ∈ (C.componentCycle (S \ {I.bridge})).edges := by
  let T := S \ {I.bridge}
  have h : s(q.fst.val,q.snd.val) ∈ (C.pieceGraph T).edgeSet := q.adj
  rw [C.edgeSet_pieceGraph,C.mem_pieceEdges] at h
  rcases h with h | ⟨D,hD,he⟩
  · exact (C.mem_componentCycle_edges_iff T q.edge).mpr h
  · rcases D.endpoint_mem he (Sym2.mem_mk_left ..) with hx | hx
    · exact (D.interior_not_on_cycle hx (hfst.symm ▸ C.vertexAt_mem k)).elim
    · exact (I.clear D hD.1 hD.2 k hl hr (hfst ▸ hx)).elim

/-- Consecutive reversed darts follow the face permutation at every
interior vertex of the interval. This records their actual order. -/
theorem SeparatingBridgeInterval.reverse_face_step {S : Set C.Bridge}
    (I : C.SeparatingBridgeInterval S)
    (P : (C.componentCycle (S \ {I.bridge})).BoundaryEmbedding)
    {i j : Fin C.walk.length} (hij : i.val + 1 = j.val) (hl : I.first < j) (hr : j < I.last) :
    P.rotation.facePerm (pieceDartAt (S \ {I.bridge}) j).symm = (pieceDartAt (S \ {I.bridge}) i).symm := by
  let T := S \ {I.bridge}
  let D := C.componentCycle T
  let a := pieceDartAt (C := C) T
  have hn := pieceDartAt_next (C := C) T hij
  have hs : (a i).snd.val = C.vertexAt j := by
    have eq := D.boundaryPerm_fst (pieceDartAt_mem T i)
    rw [hn] at eq
    exact (congrArg Subtype.val eq).symm.trans (pieceDartAt_fst T j)
  change P.rotation.facePerm (pieceDartAt T j).symm = _
  rw [← hn]
  exact reverse_step_of_cycle_edges P.facial (pieceDartAt_mem T i)
    (fun q hq => clear_after_omitting I hl hr q ((congrArg Subtype.val hq).trans hs))

/-- In a boundary embedding of the remaining piece, all attachments of
the omitted bridge have corners on one face distinct from the prescribed
cycle face, including attachments at either end of the interval. -/
theorem SeparatingBridgeInterval.exists_attachment_face {S : Set C.Bridge}
    (I : C.SeparatingBridgeInterval S)
    (P : (C.componentCycle (S \ {I.bridge})).BoundaryEmbedding) :
    ∃ f : P.rotation.Face,
      (∀ d ∈ (C.componentCycle (S \ {I.bridge})).walk.darts, P.rotation.faceOfDart d ≠ f) ∧
      ∀ v ∈ I.bridge.attachments, ∃ q : (C.pieceComponent (S \ {I.bridge})).toSimpleGraph.Dart,
        q.fst.val = v ∧ P.rotation.faceOfDart q.symm = f := by
  classical
  let T := S \ {I.bridge}
  let D := C.componentCycle T
  let R := P.rotation
  let a := pieceDartAt (C := C) T
  let f := R.faceOfDart (a I.first).symm
  have faceRun (k : Fin C.walk.length) (hl : I.first ≤ k) (hr : k < I.last) :
      R.faceOfDart (a k).symm = f := by
    induction n : k.val - I.first.val using Nat.strong_induction_on generalizing k with
    | h n ih =>
      by_cases heq : k = I.first
      · subst k; rfl
      have hlt : I.first < k := lt_of_le_of_ne hl (Ne.symm heq)
      let j : Fin C.walk.length := ⟨k.val-1,by have := k.isLt; omega⟩
      have hj : j.val+1 = k.val := by dsimp [j]; change I.first.val < k.val at hlt; omega
      have hprev : I.first ≤ j := by change I.first.val ≤ j.val; change I.first.val < k.val at hlt; omega
      have hstep := I.reverse_face_step P hj hlt hr
      have hface := R.faceOfDart_facePerm (a k).symm
      rw [hstep] at hface
      exact hface.symm.trans (ih (j.val-I.first.val) (by change I.first.val < k.val at hlt; omega)
        j hprev (by change j.val < I.last.val; change k.val < I.last.val at hr; omega) rfl)
  refine ⟨f,?_,?_⟩
  · intro d hd heq
    have hm := (P.facial.faceOfDart_eq_iff_mem hd).mp heq.symm
    exact D.symm_not_mem_darts (pieceDartAt_mem T I.first) hm
  · intro v hv
    obtain ⟨k,rfl⟩ := (C.range_vertexAt.symm ▸ I.bridge.attachments_subset hv : v ∈ Set.range C.vertexAt)
    obtain ⟨hl,hr⟩ := I.covers k hv
    by_cases hfirst : k = I.first
    · subst k
      exact ⟨a I.first, pieceDartAt_fst T _,rfl⟩
    by_cases hlast : k < I.last
    · exact ⟨a k,pieceDartAt_fst T _,faceRun k hl hlast⟩
    have hlt : I.first < k := lt_of_le_of_ne hl (Ne.symm hfirst)
    let j : Fin C.walk.length := ⟨k.val-1,by have := k.isLt; omega⟩
    have hj : j.val+1 = k.val := by dsimp [j]; change I.first.val < k.val at hlt; omega
    have hprev : I.first ≤ j := by change I.first.val ≤ j.val; change I.first.val < k.val at hlt; omega
    have hjr : j < I.last := by change j.val < I.last.val; change k.val ≤ I.last.val at hr; omega
    let b := R.facePerm.symm (a j).symm
    have hb : R.facePerm b = (a j).symm := R.facePerm.apply_symm_apply _
    have hs := D.boundaryPerm_fst (pieceDartAt_mem T j)
    rw [pieceDartAt_next T hj] at hs
    have host := R.facePerm_fst b
    rw [hb] at host
    refine ⟨b.symm,(congrArg Subtype.val (host.symm.trans hs.symm)).trans (pieceDartAt_fst T k),?_⟩
    have eq := R.faceOfDart_facePerm b
    rw [hb] at eq
    exact eq.symm.trans (faceRun j hprev hjr)

private theorem separating_chord_can_be_restored [Fintype V] {S : Set C.Bridge}
    (I : C.SeparatingBridgeInterval S) (b : C.Chord) (hb : I.bridge = .inl b)
    (P : (C.componentCycle (S \ {I.bridge})).BoundaryEmbedding) :
    Nonempty (C.componentCycle S).BoundaryEmbedding := by
  let T := S \ {I.bridge}
  have miss : (Sum.inl b : C.Bridge) ∉ T := fun h => h.2 hb.symm
  have restore : insert (Sum.inl b) T = S := by
    rw [← hb]
    ext D
    change (D = I.bridge ∨ D ∈ S ∧ D ∉ ({I.bridge} : Set C.Bridge)) ↔ D ∈ S
    by_cases h : D = I.bridge <;> simp [h,I.selected]
  have ends {k : Fin C.walk.length} (hk : C.vertexAt k ∈ b.val) :
      I.first ≤ k ∧ k ≤ I.last := I.covers k (hb.symm ▸ hk)
  let e : G.edgeSet := ⟨b.val,b.property.1⟩
  obtain ⟨l,r,hlr,he⟩ := ordered_ends C (SimpleGraph.dartOfEdge G e)
    (by simpa only [SimpleGraph.dartOfEdge_edge] using b.property.2.2)
  rw [SimpleGraph.dartOfEdge_edge] at he
  have hl := ends (k := l) (he ▸ Sym2.mem_mk_left _ _)
  have hr := ends (k := r) (he ▸ Sym2.mem_mk_right _ _)
  have hlt : I.first < I.last := lt_of_le_of_lt hl.1 (lt_of_lt_of_le hlr hr.2)
  have hpair : s(C.vertexAt I.first,C.vertexAt I.last) = b.val :=
    ((Sym2.mem_and_mem_iff (C.vertexAt.injective.ne hlt.ne)).mp
      ⟨by simpa only [hb] using I.first_mem,by simpa only [hb] using I.last_mem⟩).symm
  rw [← restore]
  apply C.boundary_insert_chord_piece T b miss P
  apply C.not_alternates_of_empty_arc hpair
  rintro k hk ⟨D,hD,hkD⟩
  rcases hk with h | h | h
  · exact I.clear D hD.1 hD.2 k h.1 h.2 hkD
  · exact (hlt.asymm h.2).elim
  · exact (hlt.asymm h.1).elim

/-- On a side without a boundary embedding, choose a smallest failing
subfamily. Its separated bridge is an outside component; the singleton
and the remaining family already have boundary embeddings. -/
theorem exists_failed_component_insertion_on_side [Fintype V] [Nontrivial C.Bridge]
    (s : C.SideAssignment) (i : Fin 2) (hmin : Kuratowski.EdgeMinimalNonplanar G)
    (hc : G.Preconnected) (bad : ¬ Nonempty (C.componentCycle (C.sideBridges s i)).BoundaryEmbedding) :
    ∃ (T : Set C.Bridge) (I : C.SeparatingBridgeInterval T),
      T ⊆ C.sideBridges s i ∧ (∃ c, I.bridge = Sum.inr c) ∧
      Nonempty (C.componentCycle {I.bridge}).BoundaryEmbedding ∧
      Nonempty (C.componentCycle (T \ {I.bridge})).BoundaryEmbedding ∧
      ¬ Nonempty (C.componentCycle T).BoundaryEmbedding := by
  classical
  let fails (n : ℕ) := ∃ T ⊆ C.sideBridges s i, T.ncard = n ∧ ¬ Nonempty (C.componentCycle T).BoundaryEmbedding
  have hex : ∃ n, fails n := ⟨_,C.sideBridges s i,Set.Subset.rfl,rfl,bad⟩
  obtain ⟨T,hTS,hcard,hbad⟩ := Nat.find_spec hex
  have hT : T.Nonempty := by
    by_contra h
    have hzero : T = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    exact hbad (hzero.symm ▸ ⟨C.emptyPieceBoundaryEmbedding⟩)
  obtain ⟨I⟩ := C.exists_separating_bridge_interval T hT hc
    (fun B hB D hD hne h => s.ne_of_conflicts hne h ((hTS hB).trans (hTS hD).symm))
  have hlt : (T \ {I.bridge}).ncard < Nat.find hex := by
    rw [← hcard]
    apply Set.ncard_lt_ncard _ T.toFinite
    exact (Set.ssubset_iff_of_subset Set.diff_subset).mpr ⟨I.bridge,I.selected,fun h => h.2 rfl⟩
  have rest : Nonempty (C.componentCycle (T \ {I.bridge})).BoundaryEmbedding := by
    by_contra h
    exact Nat.find_min hex hlt ⟨_,Set.diff_subset.trans hTS,rfl,h⟩
  have comp : ∃ c, I.bridge = Sum.inr c := by
    cases heq : I.bridge with
    | inr c => exact ⟨c,rfl⟩
    | inl b => exact (hbad (separating_chord_can_be_restored I b heq (Classical.choice rest))).elim
  exact ⟨T,I,hTS,comp,C.single_bridge_boundary_of_minimal I.bridge hmin hc,rest,hbad⟩

end GraphFormalization.CycleBridge.Cycle

end

/-! ## Gluing along a face and excluding a minimal counterexample -/

section

/-!
Reflect one embedding and discard one boundary face from each side. Each host
dart belongs to exactly one surviving face. Joining the cut vertex rotations
gives the glued rotation, and Euler's formula recovers its tree–cotree
certificate.
-/
namespace GraphFormalization.CycleBridge.Cycle

open _root_.SimpleGraph
universe u
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

private abbrev Piece (S : Set C.Bridge) := (C.pieceComponent S).toSimpleGraph

private def inc (S : Set C.Bridge) (d : (Piece C S).Dart) : G.Dart :=
  ⟨⟨d.fst.val,d.snd.val⟩, C.pieceGraph_le S d.adj⟩

private theorem inc_inj (S : Set C.Bridge) : Function.Injective (inc C S) := by
  intro a b h
  exact Dart.ext _ _ (Prod.ext (Subtype.ext (congrArg (fun q : G.Dart => q.fst) h))
    (Subtype.ext (congrArg (fun q : G.Dart => q.snd) h)))

private theorem lift_dart (S : Set C.Bridge) (hc : G.Preconnected) (d : G.Dart)
    (h : d.edge ∈ (C.pieceGraph S).edgeSet) : ∃ a, inc C S a = d := by
  have hf := C.mem_pieceComponent_of_mem_support hc S (show d.fst ∈ _ from ⟨d.snd,h⟩)
  have hs := C.mem_pieceComponent_of_mem_support hc S (show d.snd ∈ _ from ⟨d.fst,(show (C.pieceGraph S).Adj d.fst d.snd from h).symm⟩)
  exact ⟨⟨⟨⟨_,hf⟩,⟨_,hs⟩⟩,h⟩, Dart.ext _ _ rfl⟩

private theorem boundary_mem (S : Set C.Bridge) (d : (Piece C S).Dart) :
    d ∈ (C.componentCycle S).walk.darts ↔ inc C S d ∈ C.walk.darts := by
  have h₁ := congrArg Walk.darts (C.map_componentCycle_walk S)
  have hw : (C.pieceCycle S).walk.map (Hom.ofLE (C.pieceGraph_le S)) = C.walk := by
    unfold pieceCycle
    rw [← Walk.transfer_eq_map_ofLE, Walk.transfer_transfer, Walk.transfer_self]
    exact fun e he => edgeSet_mono (C.pieceGraph_le S) ((C.walk.transfer _ _).edges_subset_edgeSet he)
  have h₂ := congrArg Walk.darts hw
  simp only [Walk.darts_map] at h₁ h₂
  have hlist : (C.componentCycle S).walk.darts.map (inc C S) = C.walk.darts := by
    refine Eq.trans ?_ h₂
    refine Eq.trans ?_ (congrArg (List.map (Hom.ofLE (C.pieceGraph_le S)).mapDart) h₁)
    rw [List.map_map]
    rfl
  rw [← hlist, List.mem_map]
  exact ⟨fun h => ⟨d,h,rfl⟩,fun ⟨a,ha,he⟩ => inc_inj C S he ▸ ha⟩

private theorem both_edges (S : Set C.Bridge) {d : G.Dart}
    (h : d.edge ∈ (C.pieceGraph S).edgeSet) (k : d.edge ∈ (C.pieceGraph Sᶜ).edgeSet) :
    d.edge ∈ C.edges := by
  have hh : d.edge ∈ (C.pieceGraph S ⊓ C.pieceGraph Sᶜ).edgeSet := ⟨h,k⟩
  rw [C.pieceGraph_inf_compl, C.edgeSet_pieceGraph, C.mem_pieceEdges] at hh
  exact hh.elim id (fun ⟨_,hB,_⟩ => hB.elim)

private theorem carrier_iff (hc : G.Preconnected) (S : Set C.Bridge) (x : V) :
    x ∈ (C.pieceComponent S).supp ↔ x ∈ C.vertices ∨ ∃ B ∈ S, x ∈ B.interior := by
  constructor
  · intro hx
    by_cases h : x ∈ C.vertices
    · exact Or.inl h
    have hxy : (C.pieceGraph S).Reachable x C.base := ConnectedComponent.exact hx
    obtain ⟨y, hxy⟩ := SimpleGraph.mem_support_of_reachable (show x ≠ C.base from fun he => h (he.symm ▸ C.base_mem)) hxy
    change s(x,y) ∈ (C.pieceGraph S).edgeSet at hxy
    rw [C.edgeSet_pieceGraph,C.mem_pieceEdges] at hxy
    rcases hxy with hC | ⟨B,hB,he⟩
    · exact (h (C.vertex_mem_of_mem_edge hC (Sym2.mem_mk_left ..))).elim
    · exact Or.inr ⟨B,hB,B.interior_of_endpoint_not_on_cycle he (Sym2.mem_mk_left ..) h⟩
  · rintro (h | ⟨B,hB,h⟩)
    · exact C.mem_pieceComponent_of_on_cycle S h
    · exact ConnectedComponent.sound (C.reachable_base_of_interior hc hB h)

private theorem both_vertices (hc : G.Preconnected) (S : Set C.Bridge) {x : V}
    (h : x ∈ (C.pieceComponent S).supp) (k : x ∈ (C.pieceComponent Sᶜ).supp) : x ∈ C.vertices := by
  rcases (carrier_iff C hc S x).mp h with h | ⟨B,hB,hx⟩
  · exact h
  rcases (carrier_iff C hc Sᶜ x).mp k with k | ⟨D,hD,hy⟩
  · exact k
  exact (hD (Bridge.eq_of_common_interior hx hy ▸ hB)).elim

private abbrev Kept {W : Type u} {H : SimpleGraph W} (D : Cycle H) :=
  {d : H.Dart // d ∉ D.walk.darts}

private def keepMap (S : Set C.Bridge) :
    Kept (C.componentCycle S) ⊕ Kept (C.componentCycle Sᶜ).reverse → G.Dart :=
  Sum.elim (fun d => inc C S d.val) (fun d => inc C Sᶜ d.val)

private noncomputable def keepEquiv (S : Set C.Bridge) (hc : G.Preconnected) :
    Kept (C.componentCycle S) ⊕ Kept (C.componentCycle Sᶜ).reverse ≃ G.Dart := by
  classical
  apply Equiv.ofBijective (keepMap C S)
  have disj (a : Kept (C.componentCycle S)) (b : Kept (C.componentCycle Sᶜ).reverse) :
      inc C S a.val ≠ inc C Sᶜ b.val := by
    intro he
    have hb : (inc C S a.val).edge ∈ (C.pieceGraph Sᶜ).edgeSet := he ▸ b.val.adj
    rcases C.darts_cover_cycle_edges (both_edges C S (d := inc C S a.val) a.val.adj hb) with h | h
    · exact a.property ((boundary_mem C S _).mpr h)
    · apply b.property
      apply Walk.mem_darts_reverse.mpr
      apply (boundary_mem C Sᶜ _).mpr
      rwa [he] at h
  constructor
  · rintro (a|b) (q|r) h
    · exact congrArg Sum.inl (Subtype.ext (inc_inj C S h))
    · exact (disj a r h).elim
    · exact (disj q b h.symm).elim
    · exact congrArg Sum.inr (Subtype.ext (inc_inj C Sᶜ h))
  · intro d
    have liftLeft (h : d.edge ∈ (C.pieceGraph S).edgeSet) (hn : d ∉ C.walk.darts) :
        ∃ q, keepMap C S q = d := by
      obtain ⟨a,rfl⟩ := lift_dart C S hc d h
      exact ⟨.inl ⟨a,fun ha => hn ((boundary_mem C S _).mp ha)⟩,rfl⟩
    have liftRight (h : d.edge ∈ (C.pieceGraph Sᶜ).edgeSet) (hn : d.symm ∉ C.walk.darts) :
        ∃ q, keepMap C S q = d := by
      obtain ⟨b,rfl⟩ := lift_dart C Sᶜ hc d h
      exact ⟨.inr ⟨b,fun hb => hn ((boundary_mem C Sᶜ _).mp (Walk.mem_darts_reverse.mp hb))⟩,rfl⟩
    by_cases hd : d.edge ∈ C.edges
    · by_cases h : d ∈ C.walk.darts
      · exact liftRight (C.cycle_edges_mem_pieceGraph _ hd) (C.symm_not_mem_darts h)
      · exact liftLeft (C.cycle_edges_mem_pieceGraph _ hd) h
    · have hh : d.edge ∈ (C.pieceGraph S ⊔ C.pieceGraph Sᶜ).edgeSet :=
        (C.pieceGraph_sup_compl S).symm ▸ d.edge_mem
      rcases hh with h | h
      · exact liftLeft h (fun h => hd (List.mem_map_of_mem (f := Dart.edge) h))
      · exact liftRight h (fun h => hd ((d.edge_symm) ▸ (show d.symm.edge ∈ C.edges from List.mem_map_of_mem (f := Dart.edge) h)))

private def keptFace {W : Type u} {H : SimpleGraph W} {D : Cycle H} (P : D.BoundaryEmbedding) :
    Equiv.Perm (Kept D) :=
  P.rotation.facePerm.subtypePerm (fun _ => not_congr P.facial.isCycleOn.apply_mem_iff)

/-- At a vertex, removing the single rotation step through the designated
face leaves a path through all the incident darts. -/
private theorem same_source_in_piece {W : Type u} [Finite W] {H : SimpleGraph W}
    (D : Cycle H) (R : RotationSystem H) (f : H.Dart → G.Dart) (ρ : Equiv.Perm G.Dart)
    (hstep : ∀ d : H.Dart, d.symm ∉ D.walk.darts → ρ.SameCycle (f d) (f (R.rotation d)))
    {a b : H.Dart} (hab : a.fst = b.fst) : ρ.SameCycle (f a) (f b) := by
  classical
  have from_anchor (v : H.Dart)
      (hreset : ∀ d : H.Dart, d.fst = v.fst → d.symm ∈ D.walk.darts → R.rotation d = v)
      (w : H.Dart) (hw : v.fst = w.fst) : ρ.SameCycle (f v) (f w) := by
    obtain ⟨n,hn⟩ := ((R.sameCycle_iff_fst_eq _ _).mpr hw).exists_nat_pow_eq
    have reach (n : ℕ) : ρ.SameCycle (f v) (f ((R.rotation ^ n) v)) := by
      induction n with
      | zero => exact Equiv.Perm.SameCycle.refl _ _
      | succ n ih =>
        let d := (R.rotation ^ n) v
        have hf : d.fst = v.fst := (R.sameCycle_iff_fst_eq _ _).mp
          ((Equiv.Perm.SameCycle.refl R.rotation v).pow_left (n := n))
        rw [pow_succ',Equiv.Perm.mul_apply]
        by_cases hm : d.symm ∈ D.walk.darts
        · exact (hreset d hf hm).symm ▸ Equiv.Perm.SameCycle.refl ρ (f v)
        · exact ih.trans (hstep d hm)
    exact hn ▸ reach n
  by_cases hex : ∃ q : H.Dart, q.fst = a.fst ∧ q.symm ∈ D.walk.darts
  · obtain ⟨q,hq,hmem⟩ := hex
    let v := R.rotation q
    have hv : v.fst = a.fst := (R.rotation_fst q).trans hq
    have reset (d : H.Dart) (hd : d.fst = v.fst) (hm : d.symm ∈ D.walk.darts) : R.rotation d = v := by
      have he := D.dart_eq_of_snd_eq hm hmem (hd.trans (R.rotation_fst q))
      exact congrArg R.rotation (congrArg Dart.symm he)
    exact (from_anchor v reset a hv).symm.trans (from_anchor v reset b (hv.trans hab))
  · exact from_anchor a (fun d hd hm => (hex ⟨d,hd,hm⟩).elim) b hab

private theorem rotation_glue [Fintype V] (hc : G.Preconnected) (S : Set C.Bridge)
    (P : (C.componentCycle S).BoundaryEmbedding) (Q : (C.componentCycle Sᶜ).reverse.BoundaryEmbedding) :
    ∃ R : RotationSystem G, R.facePerm =
      (keepEquiv C S hc).permCongr (Equiv.sumCongr (keptFace P) (keptFace Q)) := by
  classical
  let E := keepEquiv C S hc
  let F := E.permCongr (Equiv.sumCongr (keptFace P) (keptFace Q))
  let ρ := F * RotationSystem.reversePerm G
  have left (d : Kept (C.componentCycle S)) :
      F (inc C S d.val) = inc C S (P.rotation.facePerm d.val) := by
    change F (E (.inl d)) = _
    simp only [F,Equiv.permCongr_apply,Equiv.symm_apply_apply]
    rfl
  have right (d : Kept (C.componentCycle Sᶜ).reverse) :
      F (inc C Sᶜ d.val) = inc C Sᶜ (Q.rotation.facePerm d.val) := by
    change F (E (.inr d)) = _
    simp only [F,Equiv.permCongr_apply,Equiv.symm_apply_apply]
    rfl
  have hF (q : G.Dart) : (F q).fst = q.snd := by
    obtain ⟨d|d,rfl⟩ := E.surjective q
    · change (F (inc C S d.val)).fst = _
      rw [left]
      exact congrArg Subtype.val (P.rotation.facePerm_fst d.val)
    · change (F (inc C Sᶜ d.val)).fst = _
      rw [right]
      exact congrArg Subtype.val (Q.rotation.facePerm_fst d.val)
  have L {a b : (Piece C S).Dart} (h : a.fst = b.fst) : ρ.SameCycle (inc C S a) (inc C S b) := by
    apply same_source_in_piece (C.componentCycle S) P.rotation _ ρ _ h
    intro d hd
    have he : ρ (inc C S d) = inc C S (P.rotation.rotation d) := left ⟨d.symm,hd⟩
    exact he ▸ (Equiv.Perm.SameCycle.refl ρ (inc C S d)).apply_right
  have K {a b : (Piece C Sᶜ).Dart} (h : a.fst = b.fst) : ρ.SameCycle (inc C Sᶜ a) (inc C Sᶜ b) := by
    apply same_source_in_piece (C.componentCycle Sᶜ).reverse Q.rotation _ ρ _ h
    intro d hd
    have he : ρ (inc C Sᶜ d) = inc C Sᶜ (Q.rotation.rotation d) := right ⟨d.symm,hd⟩
    exact he ▸ (Equiv.Perm.SameCycle.refl ρ (inc C Sᶜ d)).apply_right
  have cross (a : (Piece C S).Dart) (b : (Piece C Sᶜ).Dart) (h : a.fst.val = b.fst.val) :
      ρ.SameCycle (inc C S a) (inc C Sᶜ b) := by
    have hx := both_vertices C hc S a.fst.property (h.symm ▸ b.fst.property)
    obtain ⟨d,hd,hfst⟩ := C.exists_dart_fst hx
    have he : d.edge ∈ C.edges := List.mem_map_of_mem (f := Dart.edge) hd
    obtain ⟨i,hi⟩ := lift_dart C S hc d (C.cycle_edges_mem_pieceGraph _ he)
    obtain ⟨j,hj⟩ := lift_dart C Sᶜ hc d (C.cycle_edges_mem_pieceGraph _ he)
    have eqi : i.fst.val = d.fst := congrArg (fun z : G.Dart => z.fst) hi
    have eqj : j.fst.val = d.fst := congrArg (fun z : G.Dart => z.fst) hj
    have ha := L (a := a) (b := i) (Subtype.ext (eqi.trans hfst).symm)
    have hb := K (a := j) (b := b) (Subtype.ext (eqj.trans (hfst.trans h)))
    rw [hi] at ha
    rw [hj] at hb
    exact ha.trans hb
  have orbit (a b : G.Dart) : ρ.SameCycle a b ↔ a.fst = b.fst := by
    constructor
    · intro h
      obtain ⟨n,rfl⟩ := h.exists_nat_pow_eq
      clear h
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ',Equiv.Perm.mul_apply]; exact ih.trans (hF (((ρ ^ n) a).symm)).symm
    · obtain ⟨l|r,rfl⟩ := E.surjective a
      all_goals obtain ⟨l'|r',rfl⟩ := E.surjective b
      · exact fun h => L (Subtype.ext h)
      · exact cross _ _
      · exact fun h => (cross _ _ h.symm).symm
      · exact fun h => K (Subtype.ext h)
  refine ⟨⟨ρ,orbit⟩,Equiv.ext (fun d => ?_)⟩
  change F d.symm.symm = F d
  rw [Dart.symm_symm]

private abbrev Orbits {α : Type*} (p : Equiv.Perm α) := Quotient (Equiv.Perm.SameCycle.setoid p)

private theorem map_pow {α β : Type*} (p : Equiv.Perm α) (q : Equiv.Perm β) (f : α → β)
    (step : ∀ a, f (p a) = q (f a)) (a : α) (n : ℕ) : f ((p ^ n) a) = (q ^ n) (f a) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ',pow_succ' q,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,step,ih]

private theorem map_orbit {α β : Type*} [Finite α] (p : Equiv.Perm α) (q : Equiv.Perm β)
    (f : α → β) (step : ∀ a, f (p a) = q (f a)) {a b : α} (h : p.SameCycle a b) :
    q.SameCycle (f a) (f b) := by
  obtain ⟨n,rfl⟩ := h.exists_nat_pow_eq
  rw [map_pow p q f step]
  exact (Equiv.Perm.SameCycle.refl q _).pow_right

private noncomputable def orbitLabels {α β : Type*} [Finite α] (p : Equiv.Perm α) (f : α → β)
    (onto : Function.Surjective f) (step : ∀ a, f (p a) = f a)
    (complete : ∀ a b, f a = f b → p.SameCycle a b) : Orbits p ≃ β := by
  have sound {a b : α} (h : p.SameCycle a b) : f a = f b := by
    obtain ⟨n,rfl⟩ := h.exists_nat_pow_eq
    clear h
    simpa using (map_pow p 1 f step a n).symm
  apply Equiv.ofBijective (Quotient.lift f (fun _ _ h => sound h))
  constructor
  · intro x y
    induction x using Quotient.inductionOn with | _ a =>
      induction y using Quotient.inductionOn with | _ b =>
        exact fun eq => Quotient.sound (complete a b eq)
  · intro y
    obtain ⟨a,rfl⟩ := onto y
    exact ⟨Quotient.mk _ a,rfl⟩

private theorem sum_orbit_card {α β : Type*} [Finite α] [Finite β] (p : Equiv.Perm α) (q : Equiv.Perm β) :
    Nat.card (Orbits (Equiv.sumCongr p q)) = Nat.card (Orbits p) + Nat.card (Orbits q) := by
  let f : α ⊕ β → Orbits p ⊕ Orbits q := Sum.elim
    (fun a => Sum.inl (Quotient.mk _ a)) (fun b => Sum.inr (Quotient.mk _ b))
  have onto : Function.Surjective f := by
    rintro (x|y)
    · induction x using Quotient.inductionOn with | _ a => exact ⟨.inl a,rfl⟩
    · induction y using Quotient.inductionOn with | _ b => exact ⟨.inr b,rfl⟩
  have step (a) : f (Equiv.sumCongr p q a) = f a := by
    cases a with
    | inl a => exact congrArg Sum.inl (Quotient.sound (Equiv.Perm.SameCycle.refl p a).apply_left)
    | inr b => exact congrArg Sum.inr (Quotient.sound (Equiv.Perm.SameCycle.refl q b).apply_left)
  rw [← Nat.card_sum]
  apply Nat.card_congr (orbitLabels _ f onto step ?_)
  rintro (a|a) (b|b) h
  · exact map_orbit p _ Sum.inl (fun _ => rfl) (Quotient.exact (Sum.inl.inj h))
  · contradiction
  · contradiction
  · exact map_orbit q _ Sum.inr (fun _ => rfl) (Quotient.exact (Sum.inr.inj h))

/-- Discarding the darts of a facial walk removes exactly one orbit. -/
private theorem kept_orbit_card {W : Type u} [Fintype W] {H : SimpleGraph W} (D : Cycle H)
    (P : D.BoundaryEmbedding) : Nat.card (Orbits (keptFace P)) + 1 = Nat.card P.rotation.Face := by
  classical
  obtain ⟨d,hd,_⟩ := D.exists_dart_fst D.base_mem
  let b := P.rotation.faceOfDart d
  let f (a : Kept D) : {z : P.rotation.Face // z ≠ b} :=
    ⟨P.rotation.faceOfDart a.val, fun h => a.property ((P.facial.faceOfDart_eq_iff_mem hd).mp h)⟩
  have onto : Function.Surjective f := by
    rintro ⟨z,hz⟩
    obtain ⟨a,rfl⟩ := Quotient.exists_rep z
    exact ⟨⟨a,fun h => hz ((P.facial.faceOfDart_eq_iff_mem hd).mpr h)⟩,rfl⟩
  have e := orbitLabels (keptFace P) f onto
    (fun a => Subtype.ext (P.rotation.faceOfDart_facePerm a.val)) (by
      intro a c h
      have same : P.rotation.facePerm.SameCycle a.val c.val := Quotient.exact (congrArg Subtype.val h)
      obtain ⟨n,hn⟩ := same.exists_nat_pow_eq
      have he : ((keptFace P ^ n) a).val = (P.rotation.facePerm ^ n) a.val :=
        map_pow _ _ Subtype.val (fun _ => rfl) _ n
      exact ⟨(n : ℤ),by simpa using (Subtype.ext (he.trans hn) : (keptFace P ^ n) a = c)⟩)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  rw [Fintype.card_subtype_compl (fun z : P.rotation.Face => z = b)]
  have one : Fintype.card {z : P.rotation.Face // z = b} = 1 := by simp
  have pos : 0 < Fintype.card P.rotation.Face := Fintype.card_pos_iff.mpr ⟨b⟩
  omega

private theorem glued_face_card [Fintype V] (S : Set C.Bridge) (hc : G.Preconnected)
    (P : (C.componentCycle S).BoundaryEmbedding) (Q : (C.componentCycle Sᶜ).reverse.BoundaryEmbedding)
    (R : RotationSystem G)
    (hR : R.facePerm = (keepEquiv C S hc).permCongr (Equiv.sumCongr (keptFace P) (keptFace Q))) :
    Nat.card R.Face + 2 = Nat.card P.rotation.Face + Nat.card Q.rotation.Face := by
  classical
  letI : Fintype (C.pieceComponent S) := Fintype.ofFinite _
  letI : Fintype (C.pieceComponent Sᶜ) := Fintype.ofFinite _
  let E := keepEquiv C S hc
  let t := Equiv.sumCongr (keptFace P) (keptFace Q)
  have eqv : Orbits t ≃ R.Face := Quotient.congr E (fun a b =>
    Equiv.Perm.sameCycle_equiv_iff E t R.facePerm (fun x => by
      rw [hR]; simp only [Equiv.permCongr_apply]; change E (t x) = E (t (E.symm (E x))); rw [E.symm_apply_apply]) a b)
  have h := Nat.card_congr eqv
  have sum := sum_orbit_card (keptFace P) (keptFace Q)
  have hp := kept_orbit_card _ P
  have hq := kept_orbit_card _ Q
  change Nat.card (Orbits t) = _ at sum
  omega

private theorem vertex_count [Fintype V] (hc : G.Preconnected) (S : Set C.Bridge) :
    Nat.card (C.pieceComponent S) + Nat.card (C.pieceComponent Sᶜ) = Nat.card V + C.walk.length := by
  classical
  let A := (C.pieceComponent S).supp
  let B := (C.pieceComponent Sᶜ).supp
  have hu : A ∪ B = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    by_cases hx : x ∈ C.vertices
    · exact Or.inl (C.mem_pieceComponent_of_on_cycle S hx)
    let c := C.outsideGraph.connectedComponentMk ⟨x,hx⟩
    have hi : x ∈ Bridge.interior (C := C) (.inr c) :=
      ⟨⟨x,hx⟩,ConnectedComponent.connectedComponentMk_mem,rfl⟩
    by_cases hs : Sum.inr c ∈ S
    · exact Or.inl ((carrier_iff C hc S x).mpr (Or.inr ⟨_,hs,hi⟩))
    · exact Or.inr ((carrier_iff C hc Sᶜ x).mpr (Or.inr ⟨_,hs,hi⟩))
  have hi : A ∩ B = C.vertices := Set.ext fun x =>
    ⟨fun ⟨h,k⟩ => both_vertices C hc S h k,fun h => ⟨C.mem_pieceComponent_of_on_cycle _ h,
      C.mem_pieceComponent_of_on_cycle _ h⟩⟩
  change A.ncard + B.ncard = _
  rw [← Set.ncard_union_add_ncard_inter,hu,hi,Set.ncard_univ,← C.range_vertexAt,
      Set.ncard_range_of_injective C.vertexAt.injective, Nat.card_fin]

private theorem piece_edges_count [Fintype V] (hc : G.Preconnected) (S : Set C.Bridge) :
    Nat.card (Piece C S).edgeSet = (C.pieceGraph S).edgeSet.ncard := by
  classical
  have image : Sym2.map (Subtype.val : C.pieceComponent S → V) '' (Piece C S).edgeSet =
      (C.pieceGraph S).edgeSet := by
    ext e
    constructor
    · rintro ⟨a,ha,rfl⟩
      induction a using Sym2.inductionOn with | hf x y => exact ha
    · intro he
      let d := SimpleGraph.dartOfEdge (C.pieceGraph S) ⟨e,he⟩
      have h₁ : d.edge = e := SimpleGraph.dartOfEdge_edge _ _
      let q := SimpleGraph.Dart.ofLE (C.pieceGraph_le S) d
      obtain ⟨a,ha⟩ := lift_dart C S hc q d.adj
      exact ⟨a.edge,a.edge_mem,(congrArg Dart.edge ha).trans h₁⟩
  rw [← image,Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
  rfl

private theorem edge_count [Fintype V] (hc : G.Preconnected) (S : Set C.Bridge) :
    Nat.card (Piece C S).edgeSet + Nat.card (Piece C Sᶜ).edgeSet = Nat.card G.edgeSet + C.walk.length := by
  classical
  have hempty : (C.pieceGraph ∅).edgeSet = C.edges := by
    ext e
    simp [edgeSet_pieceGraph,mem_pieceEdges]
  have hl : C.edges.ncard = C.walk.length := by
    have he : C.edges = (C.walk.edges.toFinset : Set (Sym2 V)) := by ext e; simp [edges]
    rw [he]
    rw [Set.ncard_coe_finset,List.toFinset_card_of_nodup C.isCycle.isTrail.edges_nodup,Walk.length_edges]
  rw [piece_edges_count C hc, piece_edges_count C hc, ← Set.ncard_union_add_ncard_inter,
    ← edgeSet_sup, ← edgeSet_inf, C.pieceGraph_sup_compl, C.pieceGraph_inf_compl, hempty, hl]
  rfl

private theorem cycle_nontrivial {W : Type u} {H : SimpleGraph W} (D : Cycle H) : Nontrivial W := by
  obtain ⟨y,_,hy⟩ := D.exists_vertex_ne D.base
  exact ⟨⟨y,D.base,hy⟩⟩

private theorem glue_with_left_steps [Fintype V] (hc : G.Preconnected) (S : Set C.Bridge)
    (P : (C.componentCycle S).BoundaryEmbedding) (Q : (C.componentCycle Sᶜ).BoundaryEmbedding) :
    ∃ R : RotationSystem G, Nonempty R.TreeCotreeCertificate ∧
      ∀ d : (Piece C S).Dart, d ∉ (C.componentCycle S).walk.darts →
        R.facePerm (inc C S d) = inc C S (P.rotation.facePerm d) := by
  classical
  letI := cycle_nontrivial C
  letI : Fintype (C.pieceComponent S) := Fintype.ofFinite _
  letI : Fintype (C.pieceComponent Sᶜ) := Fintype.ofFinite _
  letI := cycle_nontrivial (C.componentCycle Sᶜ)
  let T := Q.mirror
  obtain ⟨R,hr⟩ := rotation_glue C hc S P T
  have faces := glued_face_card C S hc P T R hr
  have verts := vertex_count C hc S
  have edges := edge_count C hc S
  have euler {W : Type u} [Fintype W] {H : SimpleGraph W} {Z : RotationSystem H}
      (cert : Z.TreeCotreeCertificate) :
      Nat.card H.edgeSet + 2 = Nat.card W + Nat.card Z.Face := by
    simpa only [Nat.card_eq_fintype_card,SimpleGraph.edgeFinset_card, RotationSystem.faceCard] using cert.euler_nat
  have hp := euler P.certificate
  have hq := euler T.certificate
  unfold Piece at edges
  have eq : Nat.card G.edgeSet + 2 = Nat.card V + Nat.card R.Face := by omega
  have hconn : G.Connected := { preconnected := hc, nonempty := ⟨C.base⟩ }
  obtain ⟨cert⟩ := R.nonempty_treeCotreeCertificate_of_euler hconn (by
    simpa only [SimpleGraph.edgeFinset_card,Nat.card_eq_fintype_card,RotationSystem.faceCard] using eq)
  refine ⟨R, ⟨cert⟩, ?_⟩
  intro d hd
  let a : Kept (C.componentCycle S) := ⟨d, hd⟩
  change R.facePerm (keepEquiv C S hc (Sum.inl a)) = _
  rw [hr, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

/-- Two embeddings of complementary bridge pieces glue to a planar embedding
of the host when the specified cycle is a face in each piece. -/
theorem isPlanar_of_complementary_boundaries [Fintype V] (hc : G.Preconnected) (S : Set C.Bridge)
    (P : (C.componentCycle S).BoundaryEmbedding) (Q : (C.componentCycle Sᶜ).BoundaryEmbedding) :
    IsPlanar G := by
  obtain ⟨R, ⟨cert⟩, _⟩ := C.glue_with_left_steps hc S P Q
  exact (ConnectedPlaneEmbedding.cellular R cert).isPlanar

/-- The inclusion of a bridge piece into the host sends an oriented cycle
to the same cycle on the host vertex type. -/
private def includePieceCycle (S : Set C.Bridge) (Z : Cycle (Piece C S)) : Cycle G :=
  let f := (Hom.ofLE (C.pieceGraph_le S)).comp
    (Embedding.induce (C.pieceComponent S).supp).toHom
  ⟨_, Z.walk.map f, Z.isCycle.map Subtype.val_injective⟩

private theorem omitted_component_carrier (hc : G.Preconnected) (c : C.outsideGraph.ConnectedComponent)
    (x : V) : x ∈ (C.pieceComponent ({Sum.inr c}ᶜ : Set C.Bridge)).supp ↔
        x ∉ Bridge.interior (C := C) (.inr c) := by
  rw [carrier_iff C hc]
  constructor
  · rintro (h | ⟨B,hB,hx⟩) hx'
    · exact Bridge.interior_not_on_cycle _ hx' h
    · exact hB (Bridge.eq_of_common_interior hx hx')
  · intro hn
    by_cases h : x ∈ C.vertices
    · exact Or.inl h
    let j := C.outsideGraph.connectedComponentMk ⟨x,h⟩
    have hx : x ∈ Bridge.interior (C := C) (.inr j) :=
      ⟨⟨x,h⟩,ConnectedComponent.connectedComponentMk_mem,rfl⟩
    exact Or.inr ⟨.inr j,fun he => hn ((show (Sum.inr j : C.Bridge) = .inr c from he) ▸ hx),hx⟩

private theorem omitted_component_adj (c : C.outsideGraph.ConnectedComponent) (x y : V)
    (hx : x ∉ Bridge.interior (C := C) (.inr c)) (hy : y ∉ Bridge.interior (C := C) (.inr c)) :
    (C.pieceGraph ({Sum.inr c}ᶜ : Set C.Bridge)).Adj x y ↔ G.Adj x y := by
  refine ⟨fun h => C.pieceGraph_le _ h, fun h => ?_⟩
  by_cases hC : s(x,y) ∈ C.edges
  · exact C.cycle_edges_mem_pieceGraph _ hC
  obtain ⟨B,hB,_⟩ := C.existsUnique_bridge_of_edge h hC
  apply (C.bridge_edge_mem_pieceGraph_iff hB).mpr
  intro he
  change B = .inr c at he
  subst B
  obtain ⟨_,z,hz,hz'⟩ := hB
  rcases Sym2.mem_iff.mp hz with rfl | rfl
  · exact hx hz'
  · exact hy hz'

/-- If deleting any one vertex leaves the remaining piece connected, the
attachment face supplied by the interval has a simple oriented boundary. -/
private theorem SeparatingBridgeInterval.exists_simple_attachment_face {C : Cycle G} [Fintype V] {S : Set C.Bridge}
    (I : C.SeparatingBridgeInterval S)
    (P : (C.componentCycle (S \ {I.bridge})).BoundaryEmbedding)
    (hdel : ∀ v : C.pieceComponent (S \ {I.bridge}),
      ((Piece C (S \ {I.bridge})).induce ({v} : Set _)ᶜ).Preconnected) :
    ∃ D : Cycle (Piece C (S \ {I.bridge})), D.IsFacial P.rotation ∧
      (∃ a ∈ (C.componentCycle (S \ {I.bridge})).walk.darts, a ∉ D.walk.darts) ∧
      I.bridge.attachments ⊆ (C.includePieceCycle _ D).vertices := by
  classical
  let T := S \ {I.bridge}
  let U := C.pieceComponent T
  let Z := C.componentCycle T
  letI : Fintype U := Fintype.ofFinite _
  letI := cycle_nontrivial Z
  have size : 3 ≤ Fintype.card U := Z.isCycle.three_le_length.trans
    (by have := Fintype.card_le_of_injective _ Z.vertexAt.injective; simpa using this)
  let sphere := P.certificate.toSphericalRotationSystem U.connected_toSimpleGraph.preconnected.support_eq_univ size
  obtain ⟨f,haway,hcorner⟩ := I.exists_attachment_face P
  obtain ⟨r,hr⟩ := Quotient.exists_rep f
  let d : P.rotation.BoundaryDart f := ⟨r,hr⟩
  let w := Whitney.FaceOrbit.faceBoundaryWalk P.rotation f d
  have simple : w.IsCycle := by
    apply Whitney.FaceOrbit.faceBoundaryWalk_isCycle_of_delete_singleton_connected sphere _ f d
    intro v
    obtain ⟨y,_,hne⟩ := Z.exists_vertex_ne v
    have hs : {x : U | x ∉ ({v} : Finset U)} = ({v} : Set U)ᶜ := by ext x; simp
    apply (congrArg (fun t : Set U => ((Piece C T).induce t).Connected) hs).mpr
    exact { preconnected := hdel v, nonempty := ⟨⟨y,hne⟩⟩ }
  let D : Cycle (Piece C T) := ⟨_,w,simple⟩
  have mem (q : (Piece C T).Dart) : q ∈ D.walk.darts ↔ P.rotation.faceOfDart q = f :=
    Whitney.FaceOrbit.mem_faceBoundaryWalk_darts_iff P.rotation f d q
  refine ⟨D, ?_, ?_, ?_⟩
  · intro a ha
    exact D.dart_eq_of_fst_eq ((mem _).mpr ((P.rotation.faceOfDart_facePerm a).trans ((mem a).mp ha)))
      ((D.boundaryPerm_mem_iff _).mpr ha) ((P.rotation.facePerm_fst a).trans (D.boundaryPerm_fst ha).symm)
  · obtain ⟨a,ha,_⟩ := Z.exists_dart_fst Z.base_mem
    exact ⟨a,ha,fun hm => haway a ha ((mem a).mp hm)⟩
  · intro x hx
    obtain ⟨q,hq,hf⟩ := hcorner x hx
    have hv : q.symm.snd ∈ D.walk.support := D.vertex_mem_of_mem_edge
      (List.mem_map_of_mem (f := Dart.edge) ((mem _).mpr hf)) (Sym2.mem_mk_right ..)
    change x ∈ (D.walk.map _).support
    rw [Walk.support_map]
    exact List.mem_map.mpr ⟨q.fst,hv,hq⟩

private theorem planar_of_planar_map {A : Type u} [Fintype A] [Fintype V]
    (H : SimpleGraph A) (e : A ↪ V) (hp : IsPlanar (H.map e)) : IsPlanar H := by
  classical
  intro c
  obtain ⟨x,hx⟩ := c.nonempty_supp
  letI : Nonempty A := ⟨x⟩
  let d := (H.map e).connectedComponentMk (e x)
  let f := (Embedding.map e H).toHom
  let g : H.map e →g H := ⟨Function.invFun e, by
    intro a b hab
    obtain ⟨i,j,hij,rfl,rfl⟩ := (SimpleGraph.map_adj e H a b).mp hab
    simpa only [Function.leftInverse_invFun e.injective i, Function.leftInverse_invFun e.injective j] using hij⟩
  have inside (a : A) (ha : a ∈ c.supp) : e a ∈ d.supp :=
    ConnectedComponent.sound ((c.reachable_of_mem_supp ha hx).map f)
  have range' (v : d) : ∃ a, e a = v.val := by
    by_cases h : v.val = e x
    · exact ⟨x,h.symm⟩
    have hm := SimpleGraph.mem_support_of_reachable h (ConnectedComponent.exact v.property : (H.map e).Reachable v.val (e x))
    rw [SimpleGraph.support_map] at hm
    obtain ⟨a,_,ha⟩ := hm
    exact ⟨a,ha⟩
  let lift (a : c) : d := ⟨e a.val,inside _ a.property⟩
  have onto : Function.Surjective lift := by
    intro v
    obtain ⟨a,ha⟩ := range' v
    have h : (H.map e).Reachable (e a) (e x) := ha.symm ▸ ConnectedComponent.exact v.property
    have h' : H.Reachable a x := by
      have hh := h.map g
      change H.Reachable (Function.invFun e (e a)) (Function.invFun e (e x)) at hh
      simpa only [Function.leftInverse_invFun e.injective a,Function.leftInverse_invFun e.injective x] using hh
    exact ⟨⟨a,(ConnectedComponent.sound h').trans hx⟩,Subtype.ext ha⟩
  let E : c.toSimpleGraph ≃g d.toSimpleGraph :=
    { Equiv.ofBijective lift ⟨fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h)),onto⟩ with
      map_rel_iff' := SimpleGraph.map_adj_apply }
  obtain ⟨P⟩ := hp d
  exact ⟨P.mapIso E.symm⟩

/-- At most two different outgoing darts of a simple cycle can leave a vertex. -/
private theorem no_three_rim_edges (K : Cycle G) (p q r : G.Dart)
    (hpq : p.fst = q.fst) (hpr : p.fst = r.fst)
    (npq : p ≠ q) (npr : p ≠ r) (nqr : q ≠ r)
    (hp : p.edge ∈ K.edges) (hq : q.edge ∈ K.edges) (hr : r.edge ∈ K.edges) : False := by
  have same {a b : G.Dart} (h : a.fst = b.fst) (ha : a.symm ∈ K.walk.darts)
      (hb : b.symm ∈ K.walk.darts) : a = b := by
    simpa only [Dart.symm_symm] using congrArg Dart.symm (K.dart_eq_of_snd_eq ha hb h)
  rcases K.darts_cover_cycle_edges hp with hp | hp <;>
    rcases K.darts_cover_cycle_edges hq with hq | hq <;>
    rcases K.darts_cover_cycle_edges hr with hr | hr
  all_goals first
    | exact npq (K.dart_eq_of_fst_eq hp hq hpq)
    | exact npr (K.dart_eq_of_fst_eq hp hr hpr)
    | exact nqr (K.dart_eq_of_fst_eq hq hr (hpq.symm.trans hpr))
    | exact npq (same hpq hp hq)
    | exact npr (same hpr hp hr)
    | exact nqr (same (hpq.symm.trans hpr) hq hr)

/-- If a second bridge exists, a single rim plus the first bridge omits
a host edge. At an attachment of the second bridge there are three incident
edges that the rim alone would have to carry. -/
private theorem rim_bridge_patch_lt [Nontrivial C.Bridge] (hc : G.Preconnected)
    (B : C.Bridge) (K : Cycle G) {M : SimpleGraph V} (hle : M ≤ G)
    (cover : M.edgeSet ⊆ K.edges ∪ B.edges) : M < G := by
  apply lt_of_le_of_ne hle
  rintro rfl
  obtain ⟨D,hDB⟩ := exists_ne B
  have incident : ∃ d : M.Dart, d.fst ∈ C.vertices ∧ d.edge ∈ D.edges := by
    cases D with
    | inl e =>
      let d := SimpleGraph.dartOfEdge M ⟨e.val,e.property.1⟩
      have hd : d.edge = e.val := SimpleGraph.dartOfEdge_edge ..
      exact ⟨d,e.property.2.2 _ (hd ▸ Sym2.mem_mk_left ..),hd⟩
    | inr j =>
      obtain ⟨x,hx,y,hy,hxy⟩ := Bridge.attachments_nonempty (C := C) (.inr j) hc
      exact ⟨⟨⟨x,y⟩,hxy⟩,hx,hxy,y,Sym2.mem_mk_right ..,hy⟩
  obtain ⟨r,hx,hr⟩ := incident
  obtain ⟨p,hp,hpf⟩ := C.exists_dart_fst hx
  obtain ⟨q,hq,hqs⟩ := C.exists_dart_snd hx
  have old {d : M.Dart} (hm : d ∈ C.walk.darts) : d.edge ∈ K.edges := by
    have he : d.edge ∈ C.edges := List.mem_map_of_mem (f := Dart.edge) hm
    exact (cover d.edge_mem).resolve_right (fun hb => B.edge_not_on_cycle hb he)
  have hrK := (cover r.edge_mem).resolve_right (fun hb => hDB (Bridge.eq_of_common_edge hr hb))
  apply no_three_rim_edges K p q.symm r (hpf.trans hqs.symm) hpf _ _ _ (old hp) (by simpa using old hq) hrK
  · intro he
    exact C.symm_not_mem_darts hq (he ▸ hp)
  · rintro rfl
    exact D.edge_not_on_cycle hr (List.mem_map_of_mem (f := Dart.edge) hp)
  · rintro rfl
    exact D.edge_not_on_cycle hr (by simpa only [Dart.edge_symm] using (show q.edge ∈ C.edges from List.mem_map_of_mem (f := Dart.edge) hq))

private theorem reachable_on_cycle_avoiding (v : V) (x y : ↥(({v} : Set V)ᶜ))
    (hx : x.val ∈ C.vertices) (hy : y.val ∈ C.vertices) :
    (G.induce ({v} : Set V)ᶜ).Reachable x y := by
  classical
  have follow {a b : V} (w : G.Walk a b) (avoids : ∀ z ∈ w.support, z ∈ ({v} : Set V)ᶜ)
      (xm : x.val ∈ w.support) (ym : y.val ∈ w.support) :
      (G.induce ({v} : Set V)ᶜ).Reachable x y := by
    let p := w.induce _ avoids
    have liftMem (z : ↥(({v} : Set V)ᶜ)) (hz : z.val ∈ w.support) : z ∈ p.support := by
      simpa only [p,Walk.support_induce,List.mem_attachWith] using hz
    exact (p.takeUntil x (liftMem x xm)).reachable.symm.trans (p.takeUntil y (liftMem y ym)).reachable
  by_cases hv : v ∈ C.vertices
  · let p := C.walk.rotate v hv
    have hp : p.IsCycle := C.isCycle.rotate hv
    have n : ¬ p.tail.Nil := by
      have h₁ := hp.three_le_length
      have h₂ := p.length_tail_add_one hp.not_nil
      rw [Walk.not_nil_iff_lt_length]; omega
    have eq₁ := p.cons_support_tail hp.not_nil
    have eq₂ := Walk.support_dropLast_concat n
    have nd := hp.isPath_tail.support_nodup
    rw [← eq₂] at nd
    have mem (z : ↥(({v} : Set V)ᶜ)) (hz : z.val ∈ C.vertices) : z.val ∈ p.tail.dropLast.support := by
      have hz' := (C.walk.mem_support_rotate_iff v hv).mpr hz
      change z.val ∈ p.support at hz'
      rw [← eq₁,List.mem_cons] at hz'
      have ht := hz'.resolve_left z.property
      rw [← eq₂,List.mem_append,List.mem_singleton] at ht
      exact ht.resolve_right z.property
    apply follow p.tail.dropLast _ (mem x hx) (mem y hy)
    intro z hz he
    exact (List.nodup_append.mp nd).2.2 z hz v (by simp) he
  · exact follow C.walk (fun z hz he => hv ((show z = v from he) ▸ hz)) hx hy

/-- Swapping the incoming links of two disjoint cyclic orders joins their
marked points, even when one order consists of a single point. -/
private theorem splice_heads {A B : Type*} [Finite A] [Finite B] [DecidableEq (A ⊕ B)]
    (p : Equiv.Perm A) (q : Equiv.Perm B) (a : A) (b : B) :
    (Equiv.swap (Sum.inl a) (Sum.inr b) * Equiv.sumCongr p q).SameCycle (.inl a) (.inr b) := by
  let t := Equiv.swap (Sum.inl a) (Sum.inr b) * Equiv.sumCongr p q
  have run (n : ℕ) : t.SameCycle (.inl a) (.inl ((p ^ n) a)) := by
    induction n with
    | zero => exact Equiv.Perm.SameCycle.refl _ _
    | succ n ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      by_cases h : p ((p ^ n) a) = a
      · rw [h]
      · have step : t (.inl ((p ^ n) a)) = .inl (p ((p ^ n) a)) :=
          Equiv.swap_apply_of_ne_of_ne (fun he => h (Sum.inl.inj he)) (by simp)
        exact step ▸ ih.apply_right
  obtain ⟨n,hn⟩ := (Equiv.Perm.sameCycle_symm_apply_right.mpr (Equiv.Perm.SameCycle.refl p a)).exists_nat_pow_eq
  have h := (run n).apply_right
  rw [hn] at h
  simpa [t,Equiv.Perm.mul_apply] using h

private theorem cellular_at_cut [Fintype V] (hc : G.Connected) (A B : Set V) (v : V)
    (cover : A ∪ B = Set.univ) (inter : A ∩ B = {v})
    (edges : ∀ d : G.Dart, (d.fst ∈ A ∧ d.snd ∈ A) ∨ (d.fst ∈ B ∧ d.snd ∈ B))
    (R₁ : RotationSystem (G.induce A)) (R₂ : RotationSystem (G.induce B))
    (t₁ : R₁.TreeCotreeCertificate) (t₂ : R₂.TreeCotreeCertificate)
    (a : (G.induce A).Dart) (b : (G.induce B).Dart)
    (ha : a.fst.val = v) (hb : b.fst.val = v) :
    ∃ R : RotationSystem G, Nonempty R.TreeCotreeCertificate ∧
      R.facePerm.SameCycle ((Embedding.induce A).toHom.mapDart a) ((Embedding.induce B).toHom.mapDart b) := by
  classical
  letI : Fintype A := Fintype.ofFinite _
  letI : Fintype B := Fintype.ofFinite _
  let f := (Embedding.induce (G := G) A).toHom.mapDart
  let g := (Embedding.induce (G := G) B).toHom.mapDart
  let k := Sum.elim f g
  have shared {x : V} (hx : x ∈ A) (hy : x ∈ B) : x = v :=
    show x ∈ ({v} : Set V) from inter ▸ (show x ∈ A ∩ B from ⟨hx,hy⟩)
  have apart (l : (G.induce A).Dart) (r : (G.induce B).Dart) : f l ≠ g r := by
    intro h
    have first : l.fst.val = r.fst.val := congrArg (fun d : G.Dart => d.fst) h
    have last : l.snd.val = r.snd.val := congrArg (fun d : G.Dart => d.snd) h
    exact l.adj.ne (Subtype.ext ((shared l.fst.property (first.symm ▸ r.fst.property)).trans
      (shared l.snd.property (last.symm ▸ r.snd.property)).symm))
  let E : (G.induce A).Dart ⊕ (G.induce B).Dart ≃ G.Dart := Equiv.ofBijective k (by
    constructor
    · rintro (a|b) (c|d) h
      · exact congrArg Sum.inl (Dart.ext _ _ (Prod.ext (Subtype.ext (congrArg (fun d : G.Dart => d.fst) h)) (Subtype.ext (congrArg (fun d : G.Dart => d.snd) h))))
      · exact (apart _ _ h).elim
      · exact (apart _ _ h.symm).elim
      · exact congrArg Sum.inr (Dart.ext _ _ (Prod.ext (Subtype.ext (congrArg (fun d : G.Dart => d.fst) h)) (Subtype.ext (congrArg (fun d : G.Dart => d.snd) h))))
    · intro d
      rcases edges d with ⟨hf,hs⟩ | ⟨hf,hs⟩
      · exact ⟨.inl ⟨⟨⟨_,hf⟩,⟨_,hs⟩⟩,d.adj⟩,Dart.ext _ _ rfl⟩
      · exact ⟨.inr ⟨⟨⟨_,hf⟩,⟨_,hs⟩⟩,d.adj⟩,Dart.ext _ _ rfl⟩)
  let s := Equiv.swap (Sum.inl a) (Sum.inr b)
  let p := Equiv.sumCongr R₁.rotation R₂.rotation
  let t := s * p
  let ρ := E.permCongr t
  have step (z) : E (t z) = ρ (E z) := by simp [ρ,Equiv.permCongr_apply]
  have orbit := Equiv.Perm.sameCycle_equiv_iff E t ρ step
  have join := splice_heads R₁.rotation R₂.rotation a b
  have left {x y : (G.induce A).Dart} (h : x.fst = y.fst) : t.SameCycle (.inl x) (.inl y) :=
    Whitney.FaceOrbit.swap_preserves_cycle p join (map_orbit R₁.rotation p Sum.inl (fun _ => rfl) ((R₁.sameCycle_iff_fst_eq _ _).mpr h))
  have right {x y : (G.induce B).Dart} (h : x.fst = y.fst) : t.SameCycle (.inr x) (.inr y) :=
    Whitney.FaceOrbit.swap_preserves_cycle p join (map_orbit R₂.rotation p Sum.inr (fun _ => rfl) ((R₂.sameCycle_iff_fst_eq _ _).mpr h))
  have cross (x : (G.induce A).Dart) (y : (G.induce B).Dart) (h : x.fst.val = y.fst.val) :
      t.SameCycle (.inl x) (.inr y) := by
    have hx := shared x.fst.property (h.symm ▸ y.fst.property)
    exact (left (Subtype.ext (hx.trans ha.symm))).trans (join.trans (right (Subtype.ext (hb.trans (h.symm.trans hx).symm))))
  have src (z) : (E (s z)).fst = (E z).fst := by
    by_cases hl : z = .inl a
    · subst z; simp only [s,Equiv.swap_apply_left]; exact hb.trans ha.symm
    by_cases hr : z = .inr b
    · subst z; simp only [s,Equiv.swap_apply_right]; exact ha.trans hb.symm
    · rw [show s z = z from Equiv.swap_apply_of_ne_of_ne hl hr]
  have fst (d : G.Dart) : (ρ d).fst = d.fst := by
    obtain ⟨x,rfl⟩ := E.surjective d
    rw [← step]
    apply (src (p x)).trans
    cases x with
    | inl x => exact congrArg Subtype.val (R₁.rotation_fst x)
    | inr x => exact congrArg Subtype.val (R₂.rotation_fst x)
  let R : RotationSystem G := ⟨ρ,by
    intro x y
    constructor
    · intro h
      exact (map_orbit ρ (1 : Equiv.Perm V) (fun d : G.Dart => d.fst) (fun d => fst d) h).eq_of_left rfl
    · obtain ⟨x,rfl⟩ := E.surjective x
      obtain ⟨y,rfl⟩ := E.surjective y
      intro h
      apply (orbit x y).mp
      rcases x with x|x <;> rcases y with y|y
      · exact left (Subtype.ext h)
      · exact cross _ _ h
      · exact (cross _ _ h.symm).symm
      · exact right (Subtype.ext h)⟩
  let F : Equiv.Perm ((G.induce A).Dart ⊕ (G.induce B).Dart) := Equiv.sumCongr R₁.facePerm R₂.facePerm
  have face (z) : E ((s * F) z) = R.facePerm (E z) := by
    cases z with
    | inl x => exact step (.inl x.symm)
    | inr x => exact step (.inr x.symm)
  have nfix (z) : F z ≠ z := by
    rcases z with x|y
    · exact fun h => R₁.facePerm_apply_ne_self x (Sum.inl.inj h)
    · exact fun h => R₂.facePerm_apply_ne_self y (Sum.inr.inj h)
  have nfix' (z) : (s * F) z ≠ z := fun h => R.facePerm_apply_ne_self (E z) ((face z).symm.trans (congrArg E h))
  have sep : ¬ F.SameCycle (.inl a) (.inr b) := by
    intro h
    obtain ⟨n,hn⟩ := h.exists_nat_pow_eq
    rw [← map_pow R₁.facePerm F Sum.inl (fun _ => rfl)] at hn
    contradiction
  have cut := Equiv.Perm.card_cycleFactors_swap_mul_add_one F (nfix (.inl a)) (nfix (.inr b)) sep
  have eqv : Orbits (s * F) ≃ R.Face := Quotient.congr E (Equiv.Perm.sameCycle_equiv_iff E _ _ face)
  have faces : Nat.card R.Face + 1 = Nat.card R₁.Face + Nat.card R₂.Face := by
    rw [← Nat.card_congr eqv,← sum_orbit_card R₁.facePerm R₂.facePerm]
    change Nat.card (Orbits (s * F)) + 1 = Nat.card (Orbits F)
    rw [Equiv.Perm.card_sameCycleQuotient_eq_cycleFactors _ nfix',Equiv.Perm.card_sameCycleQuotient_eq_cycleFactors _ nfix]
    exact cut
  have verts : Fintype.card A + Fintype.card B = Fintype.card V + 1 := by
    have h := Set.ncard_union_add_ncard_inter A B
    rw [cover,inter,Set.ncard_univ,Set.ncard_singleton] at h
    simpa only [Fintype.card_eq_nat_card,Nat.card_coe_set_eq] using h.symm
  have edgeCount := Fintype.card_congr E
  rw [Fintype.card_sum,(G.induce A).dart_card_eq_twice_card_edges,(G.induce B).dart_card_eq_twice_card_edges,
    G.dart_card_eq_twice_card_edges] at edgeCount
  have first := t₁.euler_nat
  have second := t₂.euler_nat
  simp only [Nat.card_eq_fintype_card] at faces
  change R.faceCard + 1 = R₁.faceCard + R₂.faceCard at faces
  letI : Nontrivial V := ⟨⟨a.fst.val,a.snd.val,fun h => a.adj.ne (Subtype.ext h)⟩⟩
  obtain ⟨cert⟩ := R.nonempty_treeCotreeCertificate_of_euler hc (by omega)
  exact ⟨R,⟨cert⟩,(Equiv.Perm.sameCycle_equiv_iff E _ _ face (.inl a) (.inr b)).mp
    (splice_heads R₁.facePerm R₂.facePerm a b)⟩

/-- Edge minimality rules out a cut vertex. The two induced pieces are
proper planar subgraphs, and their rotations splice at the cut vertex. -/
private theorem delete_preconnected_of_minimal [Fintype V] (hc : G.Connected)
    (hmin : Kuratowski.EdgeMinimalNonplanar G) (v : V) :
    (G.induce ({v} : Set V)ᶜ).Preconnected := by
  classical
  let H := G.induce ({v} : Set V)ᶜ
  by_contra hn
  obtain ⟨x,y,hxy⟩ : ∃ x y, ¬ H.Reachable x y := by simpa only [SimpleGraph.Preconnected,not_forall] using hn
  let c := H.connectedComponentMk x
  let A : Set V := fun z => z = v ∨ ∃ z' : ↥(({v} : Set V)ᶜ), z'.val = z ∧ z' ∈ c.supp
  let B : Set V := fun z => z = v ∨ ∃ z' : ↥(({v} : Set V)ᶜ), z'.val = z ∧ z' ∉ c.supp
  have av : v ∈ A := Or.inl rfl
  have bv : v ∈ B := Or.inl rfl
  have ax : x.val ∈ A := Or.inr ⟨x,rfl,ConnectedComponent.connectedComponentMk_mem⟩
  have by' : y.val ∈ B := Or.inr ⟨y,rfl,fun h => hxy (ConnectedComponent.exact h).symm⟩
  have cover : A ∪ B = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    by_cases hz : z = v
    · exact .inl (.inl hz)
    let z' : ↥(({v} : Set V)ᶜ) := ⟨z,hz⟩
    by_cases hm : z' ∈ c.supp
    · exact .inl (.inr ⟨z',rfl,hm⟩)
    · exact .inr (.inr ⟨z',rfl,hm⟩)
  have inter : A ∩ B = {v} := by
    ext z
    constructor
    · rintro ⟨h,k⟩
      rcases h with h | ⟨s,hs,hm⟩
      · exact h
      rcases k with he | ⟨t,ht,hn⟩
      · exact he
      exact (hn ((Subtype.ext (hs.trans ht.symm) : s = t) ▸ hm)).elim
    · rintro rfl; exact ⟨av,bv⟩
  have edges (d : G.Dart) : (d.fst ∈ A ∧ d.snd ∈ A) ∨ (d.fst ∈ B ∧ d.snd ∈ B) := by
    by_cases hf : d.fst = v
    · rcases (cover.symm ▸ Set.mem_univ d.snd : d.snd ∈ A ∪ B) with h|h
      · exact .inl ⟨.inl hf,h⟩
      · exact .inr ⟨.inl hf,h⟩
    by_cases hs : d.snd = v
    · rcases (cover.symm ▸ Set.mem_univ d.fst : d.fst ∈ A ∪ B) with h|h
      · exact .inl ⟨h,.inl hs⟩
      · exact .inr ⟨h,.inl hs⟩
    let a : ↥(({v} : Set V)ᶜ) := ⟨d.fst,hf⟩
    let b : ↥(({v} : Set V)ᶜ) := ⟨d.snd,hs⟩
    have same := c.mem_supp_congr_adj (show H.Adj a b from d.adj)
    by_cases h : a ∈ c.supp
    · exact .inl ⟨.inr ⟨a,rfl,h⟩,.inr ⟨b,rfl,same.mp h⟩⟩
    · exact .inr ⟨.inr ⟨a,rfl,h⟩,.inr ⟨b,rfl,fun k => h (same.mpr k)⟩⟩
  have disk (L : Set V) (hv : v ∈ L) {w z : V} (hw : w ∈ L) (hne : w ≠ v) (hz : z ∉ L)
      (closed : ∀ {i j : V}, i ∈ L → i ≠ v → G.Adj i j → j ∈ L) :
      ∃ (R : RotationSystem (G.induce L)), Nonempty R.TreeCotreeCertificate ∧
        ∃ a : (G.induce L).Dart, a.fst.val = v := by
    let root : L := ⟨v,hv⟩
    have reach {i j : V} (p : G.Walk i j) (hj : j = v) (hi : i ∈ L) :
        (G.induce L).Reachable ⟨i,hi⟩ root := by
      induction p with
      | nil => subst_vars; exact SimpleGraph.Reachable.rfl
      | @cons i j m hij p ih =>
        by_cases h : i = v
        · subst i; exact SimpleGraph.Reachable.rfl
        have hL := closed hi h hij
        exact (show (G.induce L).Adj ⟨i,hi⟩ ⟨j,hL⟩ from hij).reachable.trans (ih hj hL)
    have toRoot (i : L) : (G.induce L).Reachable i root := by
      obtain ⟨p⟩ := hc i.val v
      exact reach p rfl i.property
    have conn : (G.induce L).Connected := { preconnected := fun i j => (toRoot i).trans (toRoot j).symm, nonempty := ⟨root⟩ }
    let e := Function.Embedding.subtype L
    have le' : (G.induce L).map e ≤ G := by
      intro i j h
      obtain ⟨i',j',ha,rfl,rfl⟩ := (SimpleGraph.map_adj e _ i j).mp h
      exact ha
    have lt' := lt_of_le_of_ne le' (by
      intro eq
      have zv : z ≠ v := fun h => hz (h.symm ▸ hv)
      obtain ⟨u,hu⟩ := SimpleGraph.mem_support_of_reachable zv (hc z v)
      have hh : ((G.induce L).map e).Adj z u := eq.symm ▸ hu
      obtain ⟨i,_,_,hi,_⟩ := (SimpleGraph.map_adj e _ z u).mp hh
      exact hz (hi ▸ i.property))
    letI : Fintype L := Fintype.ofFinite _
    have planar := planar_of_planar_map (G.induce L) e (hmin.2 _ lt')
    let cc := (G.induce L).connectedComponentMk root
    obtain ⟨P⟩ := planar cc
    obtain ⟨u,hu⟩ := SimpleGraph.mem_support_of_reachable (u := root) (v := ⟨w,hw⟩)
      (fun h => hne (congrArg Subtype.val h).symm) (conn _ _)
    let a : (G.induce L).Dart := ⟨⟨root,u⟩,hu⟩
    cases P.mapIso (connectedComponentIso conn cc) with
    | isolated eq _ => exact (a.adj.ne (eq.injective (Subsingleton.elim ..))).elim
    | cellular R cert => exact ⟨R,⟨cert⟩,a,rfl⟩
  have together {z : V} (h : z ∈ A) (k : z ∈ B) : z = v :=
    show z ∈ ({v} : Set V) from inter ▸ (show z ∈ A ∩ B from ⟨h,k⟩)
  obtain ⟨R,⟨r⟩,a,ha⟩ := disk A av ax x.property (fun h => y.property (together h by')) (by
    intro i j hi hn hij
    exact ((edges ⟨⟨i,j⟩,hij⟩).resolve_right (fun h => hn (together hi h.1))).2)
  obtain ⟨P,⟨p⟩,b,hb⟩ := disk B bv by' y.property (fun h => x.property (together ax h)) (by
    intro i j hi hn hij
    exact ((edges ⟨⟨i,j⟩,hij⟩).resolve_left (fun h => hn (together h.1 hi))).2)
  obtain ⟨T,⟨cert⟩,_⟩ := cellular_at_cut hc A B v cover inter edges R P r p a b ha hb
  exact hmin.1 (ConnectedPlaneEmbedding.cellular T cert).isPlanar

/-- A bridge piece inherits connectivity after deletion of one vertex.
Until a walk first reaches the cycle, every edge remains in its starting
bridge. On the cycle one can go around the deleted vertex. -/
private theorem piece_delete_preconnected (S : Set C.Bridge) (hc : G.Preconnected)
    (hdel : ∀ v : V, (G.induce ({v} : Set V)ᶜ).Preconnected) (v : C.pieceComponent S) :
    ((Piece C S).induce ({v} : Set _)ᶜ).Preconnected := by
  classical
  let U := C.pieceComponent S
  let Z := C.componentCycle S
  let H := (Piece C S).induce ({v} : Set U)ᶜ
  have on (x : U) : x ∈ Z.vertices ↔ x.val ∈ C.vertices := by
    rw [← C.componentCycle_vertices S]
    exact ⟨fun h => ⟨x,h,rfl⟩,fun ⟨z,hz,he⟩ => (Subtype.ext he : z = x) ▸ hz⟩
  obtain ⟨y,hy,hyv⟩ := Z.exists_vertex_ne v
  let root : ↥(({v} : Set U)ᶜ) := ⟨y,hyv⟩
  let roots : ↥(({v.val} : Set V)ᶜ) := ⟨y.val,fun h => hyv (Subtype.ext h)⟩
  have reach (x z : ↥(({v.val} : Set V)ᶜ)) (p : (G.induce ({v.val} : Set V)ᶜ).Walk x z) (hz : z = roots)
      (hm : x.val ∈ U.supp) : H.Reachable ⟨⟨x.val,hm⟩,fun h => x.property (congrArg Subtype.val h)⟩ root := by
    induction p with
    | nil => subst_vars; exact SimpleGraph.Reachable.rfl
    | @cons a b _ hab q ih =>
      let ax : U := ⟨a.val,hm⟩
      by_cases ha : a.val ∈ C.vertices
      · exact Z.reachable_on_cycle_avoiding v _ root ((on ax).mpr ha) hy
      obtain h | ⟨B,hB,hi⟩ := (carrier_iff C hc S a.val).mp hm
      · exact (ha h).elim
      have he : s(a.val,b.val) ∈ B.edges := by
        cases B with
        | inl ch => exact hi.elim
        | inr c => exact ⟨hab,a.val,Sym2.mem_mk_left ..,hi⟩
      have hpiece : (C.pieceGraph S).Adj a.val b.val := (C.bridge_edge_mem_pieceGraph_iff he).mpr hB
      have hb := C.mem_pieceComponent_of_mem_support hc S (show b.val ∈ _ from ⟨a.val,hpiece.symm⟩)
      exact (SimpleGraph.Adj.reachable (G := H) (u := ⟨ax,fun h => a.property (congrArg Subtype.val h)⟩)
        (v := ⟨⟨b.val,hb⟩,fun h => b.property (congrArg Subtype.val h)⟩) hpiece).trans (ih hz hb)
  have all (x : ↥(({v} : Set U)ᶜ)) : H.Reachable x root := by
    let x' : ↥(({v.val} : Set V)ᶜ) := ⟨x.val.val,fun h => x.property (Subtype.ext h)⟩
    obtain ⟨p⟩ := hdel v.val x' roots
    exact reach x' roots p rfl x.val.property
  exact fun x y => (all x).trans (all y).symm

/-- Insert a separated outside component into the designated side. -/
theorem SeparatingBridgeInterval.boundary_insert_component {C : Cycle G} [Fintype V] [Nontrivial C.Bridge] {S : Set C.Bridge}
    (I : C.SeparatingBridgeInterval S) (c : C.outsideGraph.ConnectedComponent)
    (hcB : I.bridge = .inr c) (hc : G.Preconnected) (hmin : Kuratowski.EdgeMinimalNonplanar G)
    (P : (C.componentCycle (S \ {I.bridge})).BoundaryEmbedding) :
    Nonempty (C.componentCycle S).BoundaryEmbedding := by
  classical
  let B := I.bridge
  have hB : B = Sum.inr c := hcB
  let T := S \ {B}
  let U := C.pieceComponent S
  let A := C.pieceComponent T
  let Z := C.componentCycle S
  letI : Fintype U := Fintype.ofFinite _
  have hcU := U.connected_toSimpleGraph.preconnected
  have inU {x : V} (h : x ∈ B.interior) : x ∈ U.supp :=
    (carrier_iff C hc S x).mpr (.inr ⟨B,I.selected,h⟩)
  have inA (x : V) : x ∈ A.supp ↔ x ∈ U.supp ∧ x ∉ B.interior := by
    rw [carrier_iff C hc T,carrier_iff C hc S]
    constructor
    · rintro (h | ⟨D,hD,hd⟩)
      · exact ⟨.inl h,fun hi => B.interior_not_on_cycle hi h⟩
      · exact ⟨.inr ⟨D,hD.1,hd⟩,fun hi => hD.2 (Bridge.eq_of_common_interior hd hi)⟩
    · rintro ⟨h,hn⟩
      rcases h with h | ⟨D,hD,hd⟩
      · exact .inl h
      · exact .inr ⟨D,⟨hD,fun he => hn ((show D = B from he) ▸ hd)⟩,hd⟩
  let k : (Piece C T) →g (Piece C S) :=
    ⟨fun x => ⟨x.val,((inA _).mp x.property).1⟩,fun h => C.pieceGraph_mono Set.diff_subset h⟩
  have adj {x y : A} (h : (Piece C S).Adj (k x) (k y)) : (Piece C T).Adj x y := by
    change s(x.val,y.val) ∈ (C.pieceGraph S).edgeSet at h
    rw [C.edgeSet_pieceGraph,C.mem_pieceEdges] at h
    rcases h with h | ⟨D,hD,hd⟩
    · exact C.cycle_edges_mem_pieceGraph T h
    · apply (C.bridge_edge_mem_pieceGraph_iff hd).mpr
      refine ⟨hD,fun he => ?_⟩
      have e : s(x.val,y.val) ∈ Bridge.edges (C := C) (.inr c) := (show D = B from he).trans hB ▸ hd
      obtain ⟨_,v,hv,hv'⟩ := e
      have hi : v ∈ B.interior := hB.symm ▸ hv'
      rcases Sym2.mem_iff.mp hv with h | h
      · exact ((inA _).mp x.property).2 (h ▸ hi)
      · exact ((inA _).mp y.property).2 (h ▸ hi)
  have hconn : G.Connected := { preconnected := hc, nonempty := ⟨C.base⟩ }
  obtain ⟨D,hD,⟨a,ha,haD⟩,hits⟩ := I.exists_simple_attachment_face P
    (C.piece_delete_preconnected T hc (delete_preconnected_of_minimal hconn hmin))
  let K : Cycle (Piece C S) := ⟨_,D.walk.map k,D.isCycle.map (fun _ _ h => Subtype.ext (congrArg (fun z : U => z.val) h))⟩
  have rim (x : U) : x ∈ K.vertices ↔ x.val ∈ (C.includePieceCycle T D).vertices := by
    change x ∈ (D.walk.map k).support ↔ x.val ∈ (D.walk.map _).support
    rw [Walk.support_map,Walk.support_map,List.mem_map,List.mem_map]
    exact ⟨fun ⟨v,hv,he⟩ => ⟨v,hv,congrArg Subtype.val he⟩,fun ⟨v,hv,he⟩ => ⟨v,hv,Subtype.ext he⟩⟩
  have avoids (x : U) (hx : x.val ∈ B.interior) : x ∉ K.vertices := by
    intro h
    change x ∈ (D.walk.map k).support at h
    rw [Walk.support_map] at h
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
    exact ((inA _).mp v.property).2 hx
  have cb (v : c) : v.val.val ∈ B.interior := hB.symm ▸ (show v.val.val ∈ Bridge.interior (C := C) (.inr c) from ⟨v.val,v.property,rfl⟩)
  let u (v : c) : U := ⟨v.val.val,inU (cb v)⟩
  let lift : c.toSimpleGraph →g K.outsideGraph :=
    ⟨fun v => ⟨u v,avoids _ (cb v)⟩,by
      intro v w h
      have he : s(v.val.val,w.val.val) ∈ Bridge.edges (C := C) (.inr c) :=
        ⟨h,v.val.val,Sym2.mem_mk_left ..,hB ▸ cb v⟩
      exact (C.bridge_edge_mem_pieceGraph_iff (S := S) (B := B) (hB.symm ▸ he)).mpr I.selected⟩
  obtain ⟨v,hv⟩ := c.nonempty_supp
  let v₀ : c := ⟨v,hv⟩
  let j := K.outsideGraph.connectedComponentMk (lift v₀)
  let J : K.Bridge := .inr j
  let L : Set K.Bridge := {J}ᶜ
  have interior (x : U) : x ∈ J.interior ↔ x.val ∈ B.interior := by
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨p⟩ := j.reachable_of_mem_supp (show lift v₀ ∈ j.supp from ConnectedComponent.connectedComponentMk_mem) hy
      let f : K.outsideGraph →g G := ⟨fun z => z.val.val,fun h => C.pieceGraph_le S h⟩
      apply B.walk_stays_in_interior (p.map f) (cb v₀) _ _ (p.map f).end_mem_support
      intro z hz hattach
      rw [Walk.support_map] at hz
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      exact w.property ((rim w.val).mpr (hits hattach))
    · intro h
      obtain ⟨y,hy,he⟩ := (show x.val ∈ Bridge.interior (C := C) (.inr c) from hB ▸ h)
      let z : c := ⟨y,hy⟩
      exact ⟨lift z,ConnectedComponent.sound ((c.connected_toSimpleGraph z v₀).map lift),Subtype.ext he⟩
  have carrier (x : U) : x ∈ (K.pieceComponent L).supp ↔ x.val ∈ A.supp := by
    rw [K.omitted_component_carrier hcU j,interior,inA]
    simp
  let F : Piece C T ≃g Piece K L :=
    { toFun := fun x => ⟨k x,(carrier (k x)).mpr x.property⟩
      invFun := fun x => ⟨x.val.val,(carrier _).mp x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := by
        intro x y
        have nx := (interior (k x)).not.mpr ((inA _).mp x.property).2
        have ny := (interior (k y)).not.mpr ((inA _).mp y.property).2
        exact (K.omitted_component_adj j _ _ nx ny).trans ⟨adj,k.map_rel⟩ }
  let E := SimpleGraph.Iso.dartEquiv F
  have comm (d : (Piece C T).Dart) : inc K L (E d) = k.mapDart d := rfl
  have mem (d : (Piece C T).Dart) : E d ∈ (K.componentCycle L).walk.darts ↔ d ∈ D.walk.darts := by
    rw [boundary_mem,comm]
    change k.mapDart d ∈ (D.walk.map k).darts ↔ _
    rw [Walk.darts_map]
    apply List.mem_map_of_injective
    intro x y he
    exact inc_inj C T (congrArg (inc C S) he)
  let disk : (K.componentCycle L).BoundaryEmbedding :=
    ⟨P.rotation.mapIso F,P.certificate.mapIso F,by
      intro z hz
      obtain ⟨q,rfl⟩ := E.surjective z
      have hnext := (mem _).mpr ((D.boundaryPerm_mem_iff _).mpr ((mem q).mp hz))
      rw [← hD q ((mem q).mp hz)] at hnext
      apply (K.componentCycle L).dart_eq_of_fst_eq _ (((K.componentCycle L).boundaryPerm_mem_iff _).mpr hz)
        (((P.rotation.mapIso F).facePerm_fst _).trans ((K.componentCycle L).boundaryPerm_fst hz).symm)
      rw [P.rotation.mapIso_facePerm_apply]; exact hnext⟩
  let M := K.pieceGraph {J}
  let e : (C.pieceComponent S) ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  have leM : M.map e ≤ C.pieceGraph S := by
    intro x y h
    obtain ⟨x',y',hxy,rfl,rfl⟩ := (SimpleGraph.map_adj e M x y).mp h
    exact K.pieceGraph_le _ hxy
  have cover : (M.map e).edgeSet ⊆ (C.includePieceCycle S K).edges ∪ B.edges := by
    intro z hz
    rw [SimpleGraph.edgeSet_map] at hz
    obtain ⟨t,ht,rfl⟩ := hz
    change t ∈ (K.pieceGraph {J}).edgeSet at ht
    rw [K.edgeSet_pieceGraph] at ht
    have ht := (K.mem_pieceEdges (S := {J}) (e := t)).mp ht
    rcases ht with ht | ⟨j',hj',hj⟩
    · left
      change _ ∈ (K.walk.map _).edges
      rw [Walk.edges_map]
      exact List.mem_map_of_mem (f := Sym2.map (fun x : U => x.val)) ht
    · have he : j' = J := hj'
      subst j'
      obtain ⟨hG,x,hx,hxI⟩ := hj
      have htM : t ∈ M.edgeSet := (K.bridge_edge_mem_pieceGraph_iff (S := {J}) (B := J) ⟨hG,x,hx,hxI⟩).mpr rfl
      right
      rw [hB]
      exact ⟨edgeSet_mono (leM.trans (C.pieceGraph_le S)) ((SimpleGraph.edgeSet_map e M).symm ▸ ⟨t,htM,rfl⟩),
        x.val,Sym2.mem_map.mpr ⟨x,hx,rfl⟩,hB ▸ (interior x).mp hxI⟩
  have strict := C.rim_bridge_patch_lt hc B _ (leM.trans (C.pieceGraph_le S)) cover
  have hp := planar_of_planar_map M e (hmin.2 _ strict)
  obtain ⟨Q⟩ := K.single_bridge_boundary_of_isPlanar J hcU hp
  obtain ⟨R,⟨cert⟩,step⟩ := K.glue_with_left_steps hcU L disk (by change (K.componentCycle {J}ᶜᶜ).BoundaryEmbedding; rwa [compl_compl])
  refine ⟨⟨R,cert,?_⟩⟩
  intro d hd
  apply Z.dart_eq_of_fst_eq _ ((Z.boundaryPerm_mem_iff _).mpr hd)
    ((R.facePerm_fst _).trans (Z.boundaryPerm_fst hd).symm)
  have hdG := (boundary_mem C S d).mp hd
  obtain ⟨q,hq⟩ := lift_dart C T hc (inc C S d) (C.cycle_edges_mem_pieceGraph _ (List.mem_map_of_mem (f := Dart.edge) hdG))
  have he : k.mapDart q = d := inc_inj C S hq
  have hm := (boundary_mem C T q).mpr (hq.symm ▸ hdG)
  have away : E q ∉ (K.componentCycle L).walk.darts := by
    intro hh
    exact haD ((hD.sameCycle_iff_mem ((mem q).mp hh)).mp ((P.facial.sameCycle_iff_mem hm).mpr ha))
  have eq := step (E q) away
  change R.facePerm (inc K L (E q)) = inc K L ((P.rotation.mapIso F).facePerm (E q)) at eq
  rw [P.rotation.mapIso_facePerm_apply,comm,comm,he,P.facial q hm] at eq
  rw [eq]
  exact (boundary_mem C S _).mpr ((boundary_mem C T _).mp (((C.componentCycle T).boundaryPerm_mem_iff _).mpr hm))

/-- Apply facial gluing to the two colors of a bridge assignment. -/
theorem isPlanar_of_side_boundaries [Fintype V] (hc : G.Preconnected) (s : C.SideAssignment)
    (P : (C.componentCycle (C.sideBridges s 0)).BoundaryEmbedding)
    (Q : (C.componentCycle (C.sideBridges s 1)).BoundaryEmbedding) : IsPlanar G :=
  C.isPlanar_of_complementary_boundaries hc _ P ((C.sideBridges_compl s).symm ▸ Q)

/-- Each color class in an edge-minimal counterexample has a disk embedding
with the original oriented cycle as its boundary. -/
theorem side_boundary_of_minimal [Fintype V] [Nontrivial C.Bridge]
    (hc : G.Preconnected) (hmin : Kuratowski.EdgeMinimalNonplanar G)
    (s : C.SideAssignment) (i : Fin 2) :
    Nonempty (C.componentCycle (C.sideBridges s i)).BoundaryEmbedding := by
  classical
  by_contra bad
  obtain ⟨_,I,_,⟨c,hcB⟩,_,⟨P⟩,fail⟩ := C.exists_failed_component_insertion_on_side s i hmin hc bad
  exact fail (I.boundary_insert_component c hcB hc hmin P)

/-- A compatible assignment on a cycle with two distinct bridges excludes
a connected edge-minimal nonplanar graph. -/
theorem false_of_sideAssignment_of_minimal [Fintype V] [Nontrivial C.Bridge]
    (hc : G.Preconnected) (hmin : Kuratowski.EdgeMinimalNonplanar G)
    (s : C.SideAssignment) : False := by
  obtain ⟨P⟩ := C.side_boundary_of_minimal hc hmin s 0
  obtain ⟨Q⟩ := C.side_boundary_of_minimal hc hmin s 1
  exact hmin.1 (C.isPlanar_of_side_boundaries hc s P Q)

/-- In an edge-minimal counterexample, every two-side assignment has a side
with two distinct outside-component bridges, provided there are at least two bridges. -/
theorem exists_side_with_two_component_bridges [Fintype V] [Nontrivial C.Bridge]
    (hmin : Kuratowski.EdgeMinimalNonplanar G) (hc : G.Preconnected) (s : C.SideAssignment) :
    ∃ i : Fin 2, ∃ c d : C.outsideGraph.ConnectedComponent,
      c ≠ d ∧ Sum.inr c ∈ C.sideBridges s i ∧ Sum.inr d ∈ C.sideBridges s i := by
  classical
  by_contra h
  have side (i : Fin 2) : Nonempty (C.componentCycle (C.sideBridges s i)).BoundaryEmbedding := by
    apply C.boundary_of_at_most_one_component_side s i _ hmin hc
    intro c hc' d hd
    exact Classical.byContradiction (fun hne => h ⟨i,c,d,hne,hc',hd⟩)
  obtain ⟨P⟩ := side 0
  obtain ⟨Q⟩ := side 1
  exact hmin.1 (C.isPlanar_of_side_boundaries hc s P Q)

/-- A spanning cycle with a proper two-side assignment of its chords
gives a planar embedding of the whole graph. -/
theorem isPlanar_of_spanning_cycle_sideAssignment [Fintype V] (hspan : C.vertices = Set.univ)
    (s : C.SideAssignment) : IsPlanar G := by
  classical
  have onCycle (x : V) : x ∈ C.vertices := hspan.symm ▸ Set.mem_univ x
  have toBase (x : V) := (C.reachable_base_of_on_cycle Set.univ (onCycle x)).mono (C.pieceGraph_le _)
  have hc : G.Preconnected := fun x y => (toBase x).trans (toBase y).symm
  have side (i : Fin 2) : Nonempty (C.componentCycle (C.sideBridges s i)).BoundaryEmbedding := by
    apply C.boundary_of_chord_side s i
    rintro (b|c) _
    · exact ⟨b,rfl⟩
    · obtain ⟨x,hx⟩ := Bridge.component_interior_nonempty (C := C) c
      exact (Bridge.interior_not_on_cycle _ hx (onCycle x)).elim
  obtain ⟨P⟩ := side 0
  obtain ⟨Q⟩ := side 1
  exact C.isPlanar_of_side_boundaries hc s P Q

/-- Place a new vertex beside the edge ab. The marked corners of the
two pieces give the face in which the second incident edge is restored. -/
private theorem planar_triangle_extension [Fintype V] {v a b : V}
    (hva : G.Adj v a) (hvb : G.Adj v b) (hab : G.Adj a b)
    (neighbors : ∀ x, G.Adj v x → x = a ∨ x = b)
    (hc : (G.induce ({v} : Set V)ᶜ).Preconnected)
    (hp : IsPlanar (G.induce ({v} : Set V)ᶜ)) : IsPlanar G := by
  classical
  let A : Set V := {v}ᶜ
  let B : Set V := {a,v}
  let e : G.edgeSet := ⟨s(v,b),hvb⟩
  let K := G.deleteEdges {(e : Sym2 V)}
  have kept {x y : V} : K.Adj x y ↔ G.Adj x y ∧ s(x,y) ≠ s(v,b) := by
    rw [show K = G.deleteEdges {(e : Sym2 V)} from rfl,deleteEdges_adj]
    rfl
  have avoid {x y : V} (hx : x ≠ v) (hy : y ≠ v) : s(x,y) ≠ s(v,b) := by
    intro h; rcases Sym2.eq_iff.mp h with h | h <;> tauto
  have kv : K.Adj a v := by
    apply kept.mpr
    refine ⟨hva.symm,fun h => ?_⟩
    rcases Sym2.eq_iff.mp h with h | h
    · exact hva.ne h.1.symm
    · exact hab.ne h.1
  have same : K.induce A = G.induce A := by
    ext x y
    exact ⟨fun h => (G.deleteEdges_le _) h,fun h => kept.mpr ⟨h,avoid x.property y.property⟩⟩
  let a₀ : A := ⟨a,hva.ne.symm⟩
  let b₀ : A := ⟨b,hvb.ne.symm⟩
  let p : (K.induce A).Dart := ⟨⟨a₀,b₀⟩,kept.mpr ⟨hab,avoid a₀.property b₀.property⟩⟩
  let q : (K.induce B).Dart := ⟨⟨⟨a,Or.inl rfl⟩,⟨v,Or.inr rfl⟩⟩,kv⟩
  have hA : (K.induce A).Connected := { preconnected := same.symm ▸ hc, nonempty := ⟨a₀⟩ }
  have left (x : V) (hx : x ≠ v) : K.Reachable x a :=
    (hA ⟨x,hx⟩ a₀).map (Embedding.induce A).toHom
  have reach (x : V) : K.Reachable x a := by
    by_cases hx : x = v
    · exact hx ▸ kv.symm.reachable
    · exact left x hx
  have hK : K.Connected := { preconnected := fun x y => (reach x).trans (reach y).symm, nonempty := ⟨a⟩ }
  have cover : A ∪ B = Set.univ := by ext x; by_cases h : x = v <;> simp [A,B,h]
  have inter : A ∩ B = {a} := by ext x; simp [A,B]; have := hva.ne; grind
  have only (x : V) (h : K.Adj v x) : x = a := by
    rcases neighbors x ((G.deleteEdges_le _) h) with hxa | rfl
    · exact hxa
    · exact ((kept.mp h).2 rfl).elim
  have edges (d : K.Dart) : (d.fst ∈ A ∧ d.snd ∈ A) ∨ (d.fst ∈ B ∧ d.snd ∈ B) := by
    by_cases h : d.fst = v
    · exact .inr ⟨.inr h,.inl (only _ (h ▸ d.adj))⟩
    by_cases h' : d.snd = v
    · exact .inr ⟨.inl (only _ (h' ▸ d.adj.symm)),.inr h'⟩
    · exact .inl ⟨h,h'⟩
  let c := (K.induce A).connectedComponentMk a₀
  obtain ⟨P⟩ := (show IsPlanar (K.induce A) from same.symm ▸ hp) c
  cases P.mapIso (connectedComponentIso hA c) with
  | isolated eq _ => exact (p.adj.ne (eq.injective (Subsingleton.elim ..))).elim
  | cellular R cert =>
    letI : Fintype B := Fintype.ofFinite _
    letI : Nontrivial B := ⟨⟨q.fst,q.snd,q.adj.ne⟩⟩
    have to_a (x : B) : (K.induce B).Reachable x q.fst := by
      rcases x.property with h | h
      · exact (show x = q.fst from Subtype.ext h) ▸ SimpleGraph.Reachable.rfl
      · exact (show x = q.snd from Subtype.ext h) ▸ q.adj.symm.reachable
    have tree : (K.induce B).IsTree := by
      refine ⟨{ preconnected := fun x y => (to_a x).trans (to_a y).symm, nonempty := ⟨q.fst⟩ },
        SimpleGraph.IsAcyclic.of_card_le_two ?_⟩
      rw [ENat.card_eq_coe_fintype_card]
      exact_mod_cast (show Fintype.card B ≤ 2 by
        simpa only [Fintype.card_eq_nat_card,Nat.card_coe_set_eq] using (Set.ncard_pair hva.ne.symm).le)
    obtain ⟨T⟩ := RotationSystem.exists_rotationSystem (K.induce B)
    obtain ⟨Z,⟨certZ⟩,corner⟩ := cellular_at_cut hK A B a cover inter edges R T cert
      (T.treeCotreeOfIsTree tree) p q rfl rfl
    let r := ((Embedding.induce (G := K) A).toHom.mapDart p).symm
    let s := ((Embedding.induce (G := K) B).toHom.mapDart q).symm
    have hface : Z.facePerm.SameCycle r.symm s.symm := by simpa only [r,s,Dart.symm_symm] using corner
    let d := SimpleGraph.dartOfEdge G e
    have he : s(d.fst,d.snd) = s(v,b) := SimpleGraph.dartOfEdge_edge G e
    rcases Sym2.eq_iff.mp he with h | h
    · exact (EdgeInsertion.restoreConnectedPlaneEmbedding G e Z s r h.1.symm h.2.symm certZ hface.symm).isPlanar
    · exact (EdgeInsertion.restoreConnectedPlaneEmbedding G e Z r s h.1.symm h.2.symm certZ hface).isPlanar

/-- The extra edge joining the two neighbors of v is represented by the
two-edge walk through v. All other model edges have empty interior. -/
private theorem bypass_model {v a b : V} (hva : G.Adj v a) (hvb : G.Adj v b) :
    TopologicalMinor.HasTopologicalMinor G ((G ⊔ SimpleGraph.edge a b).induce ({v} : Set V)ᶜ) := by
  classical
  let A : Set V := {v}ᶜ
  let H := (G ⊔ SimpleGraph.edge a b).induce A
  have ends (d : H.Dart) (h : ¬ G.Adj d.fst.val d.snd.val) :
      (d.fst.val = a ∧ d.snd.val = b) ∨ (d.fst.val = b ∧ d.snd.val = a) :=
    ((SimpleGraph.edge_adj ..).mp (d.adj.resolve_left h)).1
  have two (d : H.Dart) (h : ¬ G.Adj d.fst.val d.snd.val) :
      G.Adj d.fst.val v ∧ G.Adj v d.snd.val := by
    rcases ends d h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact ⟨h₁ ▸ hva.symm,h₂ ▸ hvb⟩
    · exact ⟨h₁ ▸ hvb.symm,h₂ ▸ hva⟩
  let path (d : H.Dart) : G.Walk d.fst.val d.snd.val :=
    if h : G.Adj d.fst.val d.snd.val then h.toWalk else .cons (two d h).1 (two d h).2.toWalk
  have internal (d : H.Dart) {x : V} (hx : x ∈ TopologicalMinor.internalVertexSet (path d)) :
      ¬ G.Adj d.fst.val d.snd.val ∧ x = v := by
    by_cases h : G.Adj d.fst.val d.snd.val
    · simp only [path,dif_pos h,TopologicalMinor.internalVertexSet_toWalk,Set.mem_empty_iff_false] at hx
    · have hm := hx.1
      simp only [path,dif_neg h,Adj.toWalk,Walk.support_cons,Walk.support_nil,List.mem_cons,List.not_mem_nil,or_false] at hm
      exact ⟨h,(hm.resolve_left hx.2.1).resolve_right hx.2.2⟩
  refine ⟨⟨Function.Embedding.subtype A,path,?_,?_,?_,?_⟩⟩
  · intro d
    by_cases h : G.Adj d.fst.val d.snd.val
    · simpa only [path,dif_pos h] using Walk.IsPath.of_adj h
    · simp only [path,dif_neg h,Walk.isPath_def]
      change [d.fst.val, v, d.snd.val].Nodup
      have hf : d.fst.val ≠ v := d.fst.property
      have hs : v ≠ d.snd.val := Ne.symm d.snd.property
      have he : d.fst.val ≠ d.snd.val := fun e => d.adj.ne (Subtype.ext e)
      simp [hf,hs,he]
  · intro d
    by_cases h : G.Adj d.fst.val d.snd.val
    · simp only [path,show d.symm.fst = d.snd from rfl,show d.symm.snd = d.fst from rfl,dif_pos h,dif_pos h.symm]; rfl
    · have hh : ¬ G.Adj d.snd.val d.fst.val := fun z => h z.symm
      simp only [path,show d.symm.fst = d.snd from rfl,show d.symm.snd = d.fst from rfl,dif_neg h,dif_neg hh]
      rfl
  · intro d x hx
    rintro ⟨y,hy⟩
    exact y.property (hy.trans (internal d hx).2)
  · intro d e hde
    apply Set.disjoint_left.mpr
    intro x hx hy
    have single (t : H.Dart) (ht : ¬ G.Adj t.fst.val t.snd.val) :
        Sym2.map Subtype.val t.edge = s(a,b) := by
      change s(t.fst.val,t.snd.val) = _
      exact Sym2.eq_iff.mpr (ends t ht)
    exact hde (Sym2.map.injective Subtype.val_injective ((single d (internal d hx).1).trans (single e (internal e hy).1).symm))

/-- Vertex minimality excludes degree two by shortening the corresponding
path. Edge minimality has already excluded cut vertices. -/
private theorem three_le_degree_of_minimal {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (C : Cycle G) (hc : G.Connected)
    (hmin : Kuratowski.EdgeMinimalNonplanar G) (hfree : Kuratowski.ObstructionFree G)
    (hsmall : ∀ m < n, ∀ H : SimpleGraph (Fin m), Kuratowski.ObstructionFree H → IsPlanar H)
    (v : Fin n) : 3 ≤ G.degree v := by
  classical
  by_contra! low
  have hn : 2 < n := by
    have h := Fintype.card_le_of_injective _ C.vertexAt.injective
    simp only [Fintype.card_fin] at h
    exact C.isCycle.three_le_length.trans h
  obtain ⟨w,hw,_⟩ := Fin.exists_ne_and_ne_of_two_lt v v hn
  obtain ⟨a,(hva : G.Adj v a)⟩ := (hc v w).nonempty_neighborSet_left hw.symm
  obtain ⟨z,hzv,hza⟩ := Fin.exists_ne_and_ne_of_two_lt v a hn
  let A : Set (Fin n) := {v}ᶜ
  let v' : ↥(({a} : Set (Fin n))ᶜ) := ⟨v,hva.ne⟩
  let z' : ↥(({a} : Set (Fin n))ᶜ) := ⟨z,hza⟩
  have hdel := delete_preconnected_of_minimal hc hmin
  obtain ⟨b',hb'⟩ := (hdel a v' z').nonempty_neighborSet_left (fun h => hzv (congrArg Subtype.val h).symm)
  let b := b'.val
  have hvb : G.Adj v b := hb'
  have hab : a ≠ b := fun h => b'.property h.symm
  have eq : ({a,b} : Finset _) = G.neighborFinset v := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_insert.mp hx with h | h
      · exact h.symm ▸ (G.mem_neighborFinset v a).mpr hva
      · exact (Finset.mem_singleton.mp h).symm ▸ (G.mem_neighborFinset v b).mpr hvb
    · rw [G.card_neighborFinset_eq_degree,Finset.card_pair hab]; omega
  have neighbors (x) (hx : G.Adj v x) : x = a ∨ x = b := by
    have hm := (G.mem_neighborFinset v x).mpr hx
    rwa [← eq,Finset.mem_insert,Finset.mem_singleton] at hm
  let F := G ⊔ SimpleGraph.edge a b
  have hle : G ≤ F := le_sup_left
  have card : Fintype.card A < n := by
    simpa only [Fintype.card_fin] using Fintype.card_subtype_lt (p := fun x => x ∈ A) (x := v) (by simp [A])
  have hp := Kuratowski.isPlanar_of_smaller_topologicalMinor hfree hsmall (bypass_model hva hvb) card
  have conn : (F.induce A).Preconnected :=
    (hdel v).mono (show G.induce A ≤ F.induce A from fun _ _ h => hle h)
  have kab : F.Adj a b := Or.inr ((SimpleGraph.edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,hab⟩)
  have noExtra (x) (hx : F.Adj v x) : x = a ∨ x = b := by
    rcases hx with hx | hx
    · exact neighbors x hx
    · rcases ((SimpleGraph.edge_adj ..).mp hx).1 with h | h
      · exact (hva.ne h.1).elim
      · exact (hvb.ne h.1).elim
  exact hmin.1 ((planar_triangle_extension (hle hva) (hle hvb) kab noExtra conn hp).mono hle)

/-- Select a cycle with two distinct bridges in the minimal counterexample. -/
theorem exists_cycle_with_two_bridges_of_minimal {n : ℕ} {G : SimpleGraph (Fin n)}
    (hfree : Kuratowski.ObstructionFree G) (hc : G.Connected)
    (hmin : Kuratowski.EdgeMinimalNonplanar G)
    (hsmall : ∀ m < n, ∀ H : SimpleGraph (Fin m), Kuratowski.ObstructionFree H → IsPlanar H) :
    ∃ C : Cycle G, ∃ B D : C.Bridge, B ≠ D := by
  classical
  obtain ⟨C,hC⟩ := exists_longest (Kuratowski.exists_cycle_of_not_isPlanar hmin.1)
  exact ⟨C,hC.exists_distinct_bridges_of_min_degree (three_le_degree_of_minimal C hc hmin hfree hsmall)⟩

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization
universe u

/-- Kuratowski's theorem for finite simple graphs, stated in terms of
subdivisions of the two forbidden graphs. -/
theorem kuratowski_characterization : KuratowskiStatement.{u} := by
  apply kuratowski_of_no_minimal_counterexample
  intro n G hfree hc hmin hsmall
  obtain ⟨C,B,D,hBD⟩ := CycleBridge.Cycle.exists_cycle_with_two_bridges_of_minimal hfree hc hmin hsmall
  letI : Nontrivial C.Bridge := ⟨⟨B,D,hBD⟩⟩
  obtain ⟨s⟩ := hfree.sideAssignment C
  exact C.false_of_sideAssignment_of_minimal hc.preconnected hmin s

/-- Kuratowski's characterization stated using the named proposition
`KuratowskiStatement`. -/
theorem kuratowski_iff_no_K5_no_K33_topologicalMinor :
    KuratowskiStatement.{u} :=
  kuratowski_characterization

/-- Kuratowski's characterization using the project's topological-minor predicate.
Use this name for the equivalence between planarity and the exclusion
of both forbidden subdivisions. -/
theorem isPlanar_iff_no_K5_no_K33_topologicalMinor :
    KuratowskiStatement.{u} :=
  kuratowski_characterization

end GraphFormalization

end
