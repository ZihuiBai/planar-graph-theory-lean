import GraphFormalization.Topology.TuttePeripheral
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.LocallyFinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Connected.PathConnected
import GraphFormalization.Embeddings.RotationDeletion
import GraphFormalization.Embeddings.BoundaryGluing
import GraphFormalization.Coloring.FiveColor.PortPlacement
import GraphFormalization.Topology.PolygonalArcs
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic

/-!
# Whitney's uniqueness theorems

For a finite three-vertex-connected graph, matching peripheral cycles determines the
rotation up to global reversal. For any finite graph, a sphere embedding excludes
both Kuratowski subdivisions and hence implies componentwise planarity and
five-colorability. For a three-vertex-connected graph, peripheral cycles bound
precisely the complementary regions, and a sphere homeomorphism carries either
of two given embeddings to the other pointwise on the graph.
-/

/-! ## Uniqueness of the spherical rotation -/

section

namespace GraphFormalization.Whitney.FaceOrbit
open _root_.SimpleGraph
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A simple facial cycle with just one attachment is facial in every rotation. -/
private theorem face_matching_with_one_attachment
    (hG : ThreeVertexConnected G) (S : SphericalRotationSystem G)
    (f : S.rotation.Face) (a : S.rotation.BoundaryDart f)
    {H : SimpleGraph V} (hHG : H ≤ G)
    (hkeep : ∀ p : S.rotation.BoundaryDart f, H.Adj p.1.fst p.1.snd)
    (e : H.Dart) (he : e.fst = a.1.fst)
    (hlocal : ∀ t : H.Dart, t.fst ∈ boundaryVertices S.rotation f →
      t.edge ∈ boundaryEdges S.rotation f ∨ t = e)
    (R : RotationSystem H) :
    ∃ g : R.Face, boundaryEdges R g = boundaryEdges S.rotation f := by
  classical
  letI := boundaryDart_nonempty S.rotation f
  let δ := boundaryNext S.rotation f
  let I : S.rotation.BoundaryDart f → H.Dart := fun p => ⟨p.1.toProd, hkeep p⟩
  have hprev : ∀ p, (I (δ⁻¹ p)).snd = (I p).fst := by
    intro p
    have hh := boundaryNext_fst S.rotation f (δ⁻¹ p)
    change (I (δ (δ⁻¹ p))).fst = (I (δ⁻¹ p)).snd at hh
    simpa using hh.symm
  have hne : ∀ p, I p ≠ (I (δ⁻¹ p)).symm := by
    intro p hh
    have heq : p.1 = (δ⁻¹ p).1.symm := congrArg (SimpleGraph.Dart.ofLE hHG) hh
    exact faceOfDart_ne_symm_of_threeVertexConnected hG S (δ⁻¹ p).1
      ((δ⁻¹ p).2.trans ((congrArg S.rotation.faceOfDart heq).symm.trans p.2).symm)
  have hclass : ∀ p (t : H.Dart), t.fst = (I p).fst →
      t = I p ∨ t = (I (δ⁻¹ p)).symm ∨ (p = a ∧ t = e) := by
    intro p t ht
    rcases hlocal t (ht ▸ fst_mem_boundaryVertices S.rotation f p) with hb | hb
    · let tG := SimpleGraph.Dart.ofLE hHG t
      have hb' : tG.edge ∈ boundaryEdges S.rotation f := hb
      rcases (edge_mem_boundaryEdges_iff_faceOfDart S.rotation f tG).1 hb' with hb' | hb'
      · have hh : (⟨tG, hb'⟩ : S.rotation.BoundaryDart f) = p :=
          firstEndpoint_injective_of_threeVertexConnected hG S f ht
        left
        apply Dart.ext
        exact congrArg (fun z : S.rotation.BoundaryDart f => z.1.toProd) hh
      · have hh : (⟨tG.symm, hb'⟩ : S.rotation.BoundaryDart f) = δ⁻¹ p :=
          lastEndpoint_injective_of_threeVertexConnected hG S f (ht.trans (hprev p).symm)
        right; left
        apply Dart.ext
        have hv := congrArg (fun z : S.rotation.BoundaryDart f => z.1.symm.toProd) hh
        simpa [tG] using hv
    · right; right
      refine ⟨?_, hb⟩
      apply firstEndpoint_injective_of_threeVertexConnected hG S f
      exact ht.symm.trans ((congrArg (fun t : H.Dart => t.fst) hb).trans he)
  have hnofix : ∀ p, R.rotation (I p) ≠ I p ∧
      R.rotation ((I (δ⁻¹ p)).symm) ≠ (I (δ⁻¹ p)).symm := by
    intro p
    have hs := (R.sameCycle_iff_fst_eq (I p) (I (δ⁻¹ p)).symm).2 (hprev p).symm
    exact ⟨fun h => hne p (hs.eq_of_left h), fun h => hne p (hs.eq_of_right h)⟩
  have hposneg : ∀ p, R.rotation ((I (δ⁻¹ p)).symm) = I p ∨
      R.rotation (I p) = (I (δ⁻¹ p)).symm := by
    intro p
    rcases hclass p (R.rotation ((I (δ⁻¹ p)).symm))
      ((R.rotation_fst _).trans (hprev p)) with h | h | h
    · exact Or.inl h
    · exact ((hnofix p).2 h).elim
    · rcases hclass p (R.rotation (I p)) (R.rotation_fst _) with h' | h' | h'
      · exact ((hnofix p).1 h').elim
      · exact Or.inr h'
      · exact (hne p (R.rotation.injective (h'.2.trans h.2.symm))).elim
  have haway : ∀ p, p ≠ a →
      R.rotation ((I (δ⁻¹ p)).symm) = I p ∧
      R.rotation (I p) = (I (δ⁻¹ p)).symm := by
    intro p hp
    constructor
    · rcases hclass p (R.rotation ((I (δ⁻¹ p)).symm))
        ((R.rotation_fst _).trans (hprev p)) with h | h | h
      · exact h
      · exact ((hnofix p).2 h).elim
      · exact (hp h.1).elim
    · rcases hclass p (R.rotation (I p)) (R.rotation_fst _) with h | h | h
      · exact ((hnofix p).1 h).elim
      · exact h
      · exact (hp h.1).elim
  have hedge : Set.range (fun p => (I p).edge) = boundaryEdges S.rotation f := rfl
  rcases hposneg a with hpos | hneg
  · have hall : ∀ p, R.rotation ((I (δ⁻¹ p)).symm) = I p := by
      intro p
      by_cases hp : p = a
      · simpa [hp] using hpos
      · exact (haway p hp).1
    obtain ⟨g, hg⟩ := exists_face_of_cyclic_map R δ (boundaryNext_sameCycle S.rotation f) I (by
      intro p
      have hh := hall (δ p)
      simpa [RotationSystem.facePerm_apply] using hh)
    exact ⟨g, hg.trans hedge⟩
  · have hall : ∀ p, R.rotation (I p) = (I (δ⁻¹ p)).symm := by
      intro p
      by_cases hp : p = a
      · simpa [hp] using hneg
      · exact (haway p hp).2
    obtain ⟨g, hg⟩ := exists_face_of_cyclic_map R δ⁻¹
      (fun p q => Equiv.Perm.sameCycle_inv.mpr (boundaryNext_sameCycle S.rotation f p q))
      (fun p => (I p).symm) (by
        intro p
        simpa only [RotationSystem.facePerm_apply, Dart.symm_symm] using hall p)
    exact ⟨g, hg.trans (by simpa only [Dart.edge_symm] using hedge)⟩

/-- Facial edge sets agree between any two spherical rotations. -/
theorem exists_matching_face
    (hG : ThreeVertexConnected G) (S T : SphericalRotationSystem G)
    (f : S.rotation.Face) :
    ∃ g : T.rotation.Face, boundaryEdges T.rotation g = boundaryEdges S.rotation f := by
  classical
  obtain ⟨a⟩ := boundaryDart_nonempty S.rotation f
  let B := boundaryVertices S.rotation f
  let z := S.rotation.rotation a.1
  have hzfst : z.fst = a.1.fst := S.rotation.rotation_fst a.1
  have hzout : z.snd ∉ B := rotation_snd_not_mem_boundaryVertices hG S f a
  let H : SimpleGraph V := {
    Adj := fun x y => G.Adj x y ∧ ((x ∈ B ↔ y ∈ B) ∨ s(x,y) = z.edge)
    symm := by

      intro x y h
      refine ⟨h.1.symm, ?_⟩
      rcases h.2 with h | h
      · exact Or.inl h.symm
      · exact Or.inr (by simpa only [Sym2.eq_swap] using h)
    loopless := ⟨fun x h => G.irrefl h.1⟩ }
  have hHG : H ≤ G := fun _ _ h => h.1
  have hkeep : ∀ p : S.rotation.BoundaryDart f, H.Adj p.1.fst p.1.snd := by
    intro p
    exact ⟨p.1.adj, Or.inl ⟨fun _ => snd_mem_boundaryVertices S.rotation f p,
      fun _ => fst_mem_boundaryVertices S.rotation f p⟩⟩
  let e : H.Dart := ⟨z.toProd, z.adj, Or.inr rfl⟩
  have hlocal : ∀ t : H.Dart, t.fst ∈ B →
      t.edge ∈ boundaryEdges S.rotation f ∨ t = e := by
    intro t ht
    rcases t.adj.2 with hh | hh
    · left
      by_contra hn
      exact not_isFacialChord_of_threeVertexConnected hG S f
        (SimpleGraph.Dart.ofLE hHG t) ⟨ht, hh.mp ht, hn⟩
    · have heq : t.edge = e.edge := hh
      rcases (SimpleGraph.dart_edge_eq_iff t e).1 heq with h | h
      · exact Or.inr h
      · have hfst : t.fst = z.snd := congrArg (fun t : H.Dart => t.fst) h
        exact (hzout (hfst ▸ ht)).elim
  have hboundary : ∀ p : S.rotation.BoundaryDart f, H.Reachable a.1.fst p.1.fst := by
    intro p
    let δ := boundaryNext S.rotation f
    obtain ⟨n, hn⟩ := boundaryNext_exists_nat_pow_eq S.rotation f a p
    have hp : ∀ n : ℕ, H.Reachable a.1.fst ((δ ^ n) a).1.fst := by
      intro n
      induction n with
      | zero => exact Reachable.refl _
      | succ n ih =>
          have hedge := (hkeep ((δ ^ n) a)).reachable
          have hh := boundaryNext_fst S.rotation f ((δ ^ n) a)
          rw [pow_succ', Equiv.Perm.mul_apply]
          rw [hh]
          exact ih.trans hedge
    have hh := hp n
    change (δ ^ n) a = p at hn
    rwa [hn] at hh
  have hroot : ∀ x : V, H.Reachable a.1.fst x := by
    intro x
    by_cases hx : x ∈ B
    · obtain ⟨p, hp⟩ := hx
      exact hp ▸ hboundary p
    · let φ : (G.induce {x | x ∉ B}) →g H :=
        ⟨Subtype.val, fun {v w} h => ⟨h, Or.inl ⟨fun hv => (v.2 hv).elim, fun hw => (w.2 hw).elim⟩⟩⟩
      have hp := (boundaryVertices_compl_preconnected hG S f
        ⟨z.snd, hzout⟩ ⟨x, hx⟩).map φ
      have he : H.Adj a.1.fst z.snd := hzfst ▸ e.adj
      exact he.reachable.trans hp
  have hconn : H.Preconnected := fun x y => (hroot x).symm.trans (hroot y)
  have hsH : H.support = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    by_cases hx : x = a.1.fst
    · subst x
      exact ⟨z.snd, hzfst ▸ e.adj⟩
    · obtain ⟨y, hy⟩ := Reachable.nonempty_neighborSet_left hx ((hroot x).symm)
      exact ⟨y, hy⟩
  have hsupp : H.support = G.support := by
    apply Set.Subset.antisymm (SimpleGraph.support_mono hHG)
    rw [hsH]
    exact Set.subset_univ _
  have hcard : 3 ≤ H.support.ncard := by
    rw [hsH, Set.ncard_univ, Nat.card_eq_fintype_card]
    have hh := hG.card_ge_four
    omega
  apply exists_boundaryEdges_eq_of_spanning_subgraph T H hHG
    (preconnectedOnSupport_of_preconnected hconn) hsupp hcard B (boundaryEdges S.rotation f)
  · intro x y hxy
    obtain ⟨p, hp⟩ := hxy
    have hm : x ∈ p.1.edge ∧ y ∈ p.1.edge := by rw [hp]; simp
    constructor
    · rcases (Sym2.mem_iff.mp hm.1) with hx | hx
      · exact hx ▸ fst_mem_boundaryVertices S.rotation f p
      · exact hx ▸ snd_mem_boundaryVertices S.rotation f p
    · rcases (Sym2.mem_iff.mp hm.2) with hy | hy
      · exact hy ▸ fst_mem_boundaryVertices S.rotation f p
      · exact hy ▸ snd_mem_boundaryVertices S.rotation f p
  · intro x y hxy hx hy
    exact ⟨hxy, Or.inl ⟨fun _ => hy, fun _ => hx⟩⟩
  · intro R
    exact face_matching_with_one_attachment hG S f a hHG hkeep e hzfst hlocal R.rotation

/-- Spherical rotations of a three-vertex-connected graph agree up to global
reversal. -/
theorem whitney_unique
    (hG : ThreeVertexConnected G) (S T : SphericalRotationSystem G) :
    T.rotation.rotation = S.rotation.rotation ∨
      T.rotation.rotation = S.rotation.rotation⁻¹ := by
  apply whitney_unique_of_boundary_matching hG S T
  intro f
  obtain ⟨g, hg⟩ := exists_matching_face hG S T f
  exact ⟨g, hg.symm⟩

/-- The rotations of two spherical embeddings of a three-connected graph
agree globally, up to simultaneous reversal. -/
theorem rotation_eq_or_eq_inv_of_three_vertex_connected
    (hG : ThreeVertexConnected G) (S T : SphericalRotationSystem G) :
    T.rotation.rotation = S.rotation.rotation ∨
      T.rotation.rotation = S.rotation.rotation⁻¹ :=
  whitney_unique hG S T

end GraphFormalization.Whitney.FaceOrbit

end

/-! ## Realization of a rotation system -/

section

/-!
Each incident vertex, edge and face spans a closed triangle. Relabeling the faces
gives a homeomorphism of incidence realizations that fixes the vertex and edge
coordinates.
-/

namespace GraphFormalization.Whitney.FaceOrbit
open _root_.SimpleGraph
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The vertices of the barycentric incidence realization. -/
def IncidenceCell (R : RotationSystem G) := V ⊕ G.edgeSet ⊕ R.Face

/-- A point of the triangle spanned by a vertex, an edge midpoint and a face center. -/
noncomputable def flagPoint (R : RotationSystem G) (v : V) (e : G.edgeSet)
    (f : R.Face) (a b c : ℝ) : IncidenceCell R → ℝ := by
  classical
  exact fun k => match k with
    | Sum.inl x => if x = v then a else 0
    | Sum.inr (Sum.inl h) => if h = e then b else 0
    | Sum.inr (Sum.inr g) => if g = f then c else 0

/-- The union of the closed triangles of all incident vertex-edge-face triples. -/
def incidenceRealizationSet (R : RotationSystem G) : Set (IncidenceCell R → ℝ) :=
  {x | ∃ (v : V) (e : G.edgeSet) (f : R.Face) (a b c : ℝ),
    v ∈ e.1 ∧ e.1 ∈ boundaryEdges R f ∧
    0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧ x = flagPoint R v e f a b c}

/-- The incidence realization carries the subspace topology of a finite real coordinate space. -/
abbrev IncidenceRealization (R : RotationSystem G) := ↥(incidenceRealizationSet R)

/-- Relabeling faces fixes the cells corresponding to original vertices and edges. -/
def incidenceCellEquiv {R T : RotationSystem G} (E : R.Face ≃ T.Face) :
    IncidenceCell R ≃ IncidenceCell T :=
  Equiv.sumCongr (Equiv.refl V) (Equiv.sumCongr (Equiv.refl G.edgeSet) E)

/-- Relabeling coordinates is a homeomorphism of the ambient real spaces. -/
def incidenceCoordinateHomeomorph {R T : RotationSystem G} (E : R.Face ≃ T.Face) :
    (IncidenceCell R → ℝ) ≃ₜ (IncidenceCell T → ℝ) where
  toFun x k := x ((incidenceCellEquiv E).symm k)
  invFun y k := y (incidenceCellEquiv E k)
  left_inv x := by funext k; simp
  right_inv y := by funext k; simp
  continuous_toFun := continuous_pi fun k => continuous_apply _
  continuous_invFun := continuous_pi fun k => continuous_apply _

@[simp] theorem incidenceCoordinateHomeomorph_flagPoint
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {R T : RotationSystem G} (E : R.Face ≃ T.Face)
    (v : V) (e : G.edgeSet) (f : R.Face) (a b c : ℝ) :
    incidenceCoordinateHomeomorph E (flagPoint R v e f a b c) =
      flagPoint T v e (E f) a b c := by
  classical
  funext k
  change flagPoint R v e f a b c ((incidenceCellEquiv E).symm k) =
    flagPoint T v e (E f) a b c k
  rcases k with x | h | g
  · rfl
  · rfl
  · change (if E.symm g = f then c else 0) = (if g = E f then c else 0)
    simp only [E.symm_apply_eq]

/-- Face incidence is sufficient to transport the entire triangular realization. -/
def incidenceRealizationHomeomorph {R T : RotationSystem G} (E : R.Face ≃ T.Face)
    (hE : ∀ f, boundaryEdges T (E f) = boundaryEdges R f) :
    IncidenceRealization R ≃ₜ IncidenceRealization T :=
  (incidenceCoordinateHomeomorph E).subtype (by
    intro x
    constructor
    · rintro ⟨v, e, f, a, b, c, hv, he, ha, hb, hc, hs, rfl⟩
      exact ⟨v, e, E f, a, b, c, hv, by rwa [hE], ha, hb, hc, hs,
        incidenceCoordinateHomeomorph_flagPoint E v e f a b c⟩
    · rintro ⟨v, e, f, a, b, c, hv, he, ha, hb, hc, hs, hx⟩
      refine ⟨v, e, E.symm f, a, b, c, hv, ?_, ha, hb, hc, hs, ?_⟩
      · rw [← hE, E.apply_symm_apply]
        exact he
      · apply (incidenceCoordinateHomeomorph E).injective
        simpa using hx)

/-- The unique face correspondence between two three-connected spherical rotations. -/
noncomputable def matchingFaceEquiv (hG : ThreeVertexConnected G)
    (S T : SphericalRotationSystem G) : S.rotation.Face ≃ T.rotation.Face := by
  classical
  let F := fun f => Classical.choose (exists_matching_face hG S T f)
  have hF : ∀ f, boundaryEdges T.rotation (F f) = boundaryEdges S.rotation f :=
    fun f => Classical.choose_spec (exists_matching_face hG S T f)
  apply Equiv.ofBijective F
  constructor
  · intro f g h
    apply boundaryEdges_injective_of_threeVertexConnected hG S
    rw [← hF f, ← hF g, h]
  · intro g
    obtain ⟨f, hf⟩ := exists_matching_face hG T S g
    exact ⟨f, boundaryEdges_injective_of_threeVertexConnected hG T ((hF f).trans hf)⟩

@[simp] theorem matchingFaceEquiv_boundaryEdges (hG : ThreeVertexConnected G)
    (S T : SphericalRotationSystem G) (f : S.rotation.Face) :
    boundaryEdges T.rotation (matchingFaceEquiv hG S T f) = boundaryEdges S.rotation f :=
      Classical.choose_spec (exists_matching_face hG S T f)

/-- Whitney's face correspondence extends to a homeomorphism of incidence realizations. -/
noncomputable def whitney_incidenceRealizationHomeomorph
    (hG : ThreeVertexConnected G) (S T : SphericalRotationSystem G) :
    IncidenceRealization S.rotation ≃ₜ IncidenceRealization T.rotation :=
  incidenceRealizationHomeomorph (matchingFaceEquiv hG S T)
    (matchingFaceEquiv_boundaryEdges hG S T)

/-- The half of an original edge from its initial vertex to its midpoint. -/
noncomputable def halfEdgePoint (R : RotationSystem G) (d : G.Dart)
    (t : Set.Icc (0 : ℝ) 1) : IncidenceRealization R :=
  ⟨flagPoint R d.fst ⟨d.edge, d.edge_mem⟩ (R.faceOfDart d) (1 - t.1) t.1 0,
    d.fst, ⟨d.edge, d.edge_mem⟩, R.faceOfDart d, 1 - t.1, t.1, 0,
    by simp [Dart.edge], ⟨⟨d, rfl⟩, rfl⟩,
    sub_nonneg.mpr t.2.2, t.2.1, le_rfl, by ring, rfl⟩

/-- Each half-edge is parametrized continuously. -/
theorem continuous_halfEdgePoint
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (R : RotationSystem G) (d : G.Dart) :
    Continuous (halfEdgePoint R d) := by
  classical
  apply Continuous.subtype_mk
  apply continuous_pi
  intro k
  rcases k with x | e | f <;>
    simp only [flagPoint] <;> split_ifs <;> fun_prop

/-- The parametrization of a half-edge does not identify distinct points. -/
theorem halfEdgePoint_injective
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (R : RotationSystem G) (d : G.Dart) :
    Function.Injective (halfEdgePoint R d) := by
  intro t u h
  apply Subtype.ext
  have hh := congrArg (fun x : IncidenceRealization R =>
    x.1 (Sum.inr (Sum.inl ⟨d.edge, d.edge_mem⟩))) h
  simpa [halfEdgePoint, flagPoint] using hh

/-- The realization homeomorphism preserves every labeled half-edge point. -/
theorem incidenceRealizationHomeomorph_halfEdgePoint
    {R T : RotationSystem G} (E : R.Face ≃ T.Face)
    (hE : ∀ f, boundaryEdges T (E f) = boundaryEdges R f)
    (d : G.Dart) (t : Set.Icc (0 : ℝ) 1) :
    incidenceRealizationHomeomorph E hE (halfEdgePoint R d t) = halfEdgePoint T d t := by
  apply Subtype.ext
  change incidenceCoordinateHomeomorph E
    (flagPoint R d.fst ⟨d.edge, d.edge_mem⟩ (R.faceOfDart d) (1 - t.1) t.1 0) = _
  rw [incidenceCoordinateHomeomorph_flagPoint]
  funext k
  rcases k with x | e | f
  · rfl
  · rfl
  · simp [halfEdgePoint, flagPoint]

/-- The induced Whitney homeomorphism is the identity on the labeled graph. -/
theorem whitney_incidenceRealizationHomeomorph_halfEdgePoint
    (hG : ThreeVertexConnected G) (S T : SphericalRotationSystem G)
    (d : G.Dart) (t : Set.Icc (0 : ℝ) 1) :
    whitney_incidenceRealizationHomeomorph hG S T (halfEdgePoint S.rotation d t) =
      halfEdgePoint T.rotation d t :=
  incidenceRealizationHomeomorph_halfEdgePoint _ _ d t

end GraphFormalization.Whitney.FaceOrbit

end

/-! ## Realization of the graph and its faces -/

section

/-!
The graph realization contains the vertex points and both halves of every edge,
independently of the rotation. Its inclusion in the incidence realization sets
every face coordinate to zero. Each closed face is a cone on its boundary. The
sphere construction below matches these cones to disks along the embedded graph.
-/
namespace GraphFormalization.Whitney.FaceOrbit
open _root_.SimpleGraph
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

def GraphCell (G : SimpleGraph V) := V ⊕ G.edgeSet

noncomputable def graphVertex (v : V) : GraphCell G → ℝ := by
  classical
  exact fun k => match k with
    | .inl w => if w = v then 1 else 0
    | .inr _ => 0

noncomputable def graphSegment (v : V) (e : G.edgeSet) (a b : ℝ) : GraphCell G → ℝ := by
  classical
  exact fun k => match k with
    | .inl w => if w = v then a else 0
    | .inr h => if h = e then b else 0

def graphRealizationSet (G : SimpleGraph V) : Set (GraphCell G → ℝ) :=
  {x | (∃ v, x = graphVertex v) ∨
    ∃ (v : V) (e : G.edgeSet) (a b : ℝ),
      v ∈ e.1 ∧ 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ x = graphSegment v e a b}

abbrev GraphRealization (G : SimpleGraph V) := ↥(graphRealizationSet G)

/-- Add zero face coordinates to a graph point. -/
def extendGraphCoordinates (R : RotationSystem G) (x : GraphCell G → ℝ) :
    IncidenceCell R → ℝ
  | .inl v => x (.inl v)
  | .inr (.inl e) => x (.inr e)
  | .inr (.inr _) => 0

/-- Forget all face coordinates. -/
def restrictGraphCoordinates (R : RotationSystem G) (x : IncidenceCell R → ℝ) :
    GraphCell G → ℝ
  | .inl v => x (.inl v)
  | .inr e => x (.inr (.inl e))

theorem continuous_extendGraphCoordinates
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (R : RotationSystem G) :
    Continuous (extendGraphCoordinates R) := by
  apply continuous_pi
  intro k
  rcases k with v | e | f <;>
    simp only [extendGraphCoordinates] <;>
    fun_prop

theorem continuous_restrictGraphCoordinates
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (R : RotationSystem G) :
    Continuous (restrictGraphCoordinates R) := by
  apply continuous_pi
  intro k
  rcases k with v | e <;>
  simp only [restrictGraphCoordinates] <;>
  fun_prop

@[simp] theorem restrict_extendGraphCoordinates
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (R : RotationSystem G)
    (x : GraphCell G → ℝ) :
    restrictGraphCoordinates R (extendGraphCoordinates R x) = x := by
  funext k
  cases k <;> rfl

theorem isEmbedding_extendGraphCoordinates (R : RotationSystem G) :
    Topology.IsEmbedding (extendGraphCoordinates R) :=
  Function.LeftInverse.isEmbedding (restrict_extendGraphCoordinates R)
    (continuous_restrictGraphCoordinates R) (continuous_extendGraphCoordinates R)

private theorem exists_dart_fst (hG : ThreeVertexConnected G) (v : V) :
    ∃ d : G.Dart, d.fst = v := by
  haveI : Nontrivial V := ⟨Fintype.one_lt_card_iff.mp (show 1 < Fintype.card V by
    have h := hG.card_ge_four
    omega)⟩
  obtain ⟨w, hw⟩ := exists_ne v
  obtain ⟨y, hy, _, _⟩ := exists_adj_avoiding_pair_of_threeVertexConnected
    hG v w w hw.symm hw.symm
  exact ⟨⟨⟨v, y⟩, hy⟩, rfl⟩

private theorem extend_graphSegment
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (R : RotationSystem G) (v : V) (e : G.edgeSet)
    (f : R.Face) (a b : ℝ) :
    extendGraphCoordinates R (graphSegment v e a b) = flagPoint R v e f a b 0 := by
  funext k
  rcases k with w | h | g
  · rfl
  · rfl
  · simp [extendGraphCoordinates, flagPoint]

private theorem extend_mem_incidence (hG : ThreeVertexConnected G)
    (R : RotationSystem G) (x : GraphRealization G) :
    extendGraphCoordinates R x.1 ∈ incidenceRealizationSet R := by
  classical
  rcases x.2 with ⟨v, hv⟩ | ⟨v, e, a, b, hve, ha, hb, hab, hx⟩
  · obtain ⟨d, hd⟩ := exists_dart_fst hG v
    refine ⟨v, ⟨d.edge, d.edge_mem⟩, R.faceOfDart d, 1, 0, 0,
      ?_, ⟨⟨d, rfl⟩, rfl⟩, by norm_num, le_rfl, le_rfl, by norm_num, ?_⟩
    · rw [← hd]; simp [Dart.edge]
    · rw [hv]
      funext k
      rcases k with w | e | f <;> simp [extendGraphCoordinates, graphVertex, flagPoint]
  · let d := GraphFormalization.SimpleGraph.dartOfEdge G e
    have hd : d.edge = e.1 := GraphFormalization.SimpleGraph.dartOfEdge_edge G e
    refine ⟨v, e, R.faceOfDart d, a, b, 0, hve,
      ⟨⟨d, rfl⟩, hd⟩, ha, hb, le_rfl, by simpa using hab, ?_⟩
    rw [hx]
    exact extend_graphSegment R v e _ a b

/-- The natural inclusion of the graph into its incidence realization. -/
def graphInclusion (hG : ThreeVertexConnected G) (R : RotationSystem G) :
    GraphRealization G → IncidenceRealization R :=
  fun x => ⟨extendGraphCoordinates R x.1, extend_mem_incidence hG R x⟩

theorem isEmbedding_graphInclusion (hG : ThreeVertexConnected G) (R : RotationSystem G) :
    Topology.IsEmbedding (graphInclusion hG R) := by
  apply Topology.IsEmbedding.of_comp
    (f := graphInclusion hG R) (g := Subtype.val)
  · exact ((continuous_extendGraphCoordinates R).comp continuous_subtype_val).subtype_mk _
  · exact continuous_subtype_val
  · exact (isEmbedding_extendGraphCoordinates R).comp Topology.IsEmbedding.subtypeVal

/-- Whitney's realization homeomorphism commutes with the entire graph inclusion. -/
theorem whitney_homeomorph_graphInclusion (hG : ThreeVertexConnected G)
    (S T : SphericalRotationSystem G) (x : GraphRealization G) :
    whitney_incidenceRealizationHomeomorph hG S T (graphInclusion hG S.rotation x) =
      graphInclusion hG T.rotation x := by
  apply Subtype.ext
  funext k
  rcases k with v | e | f <;> rfl

/-- The embedded graph is exactly the locus with all face coordinates zero. -/
theorem range_graphInclusion (hG : ThreeVertexConnected G) (R : RotationSystem G) :
    Set.range (graphInclusion hG R) =
      {x : IncidenceRealization R | ∀ f, x.1 (.inr (.inr f)) = 0} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩ f
    rfl
  · intro hz
    obtain ⟨v, e, f, a, b, c, hv, he, ha, hb, hc, hs, hx⟩ := x.2
    have hc0 : c = 0 := by
      have h := hz f
      rw [hx] at h
      simpa [flagPoint] using h
    have hab : a + b = 1 := by simpa [hc0] using hs
    let y : GraphRealization G :=
      ⟨graphSegment v e a b, Or.inr ⟨v, e, a, b, hv, ha, hb, hab, rfl⟩⟩
    refine ⟨y, ?_⟩
    apply Subtype.ext
    change extendGraphCoordinates R (graphSegment v e a b) = x.1
    rw [hx, hc0]
    exact extend_graphSegment R v e f a b

namespace FaceRealization

/-- Parameters of one closed flag triangle. The face weight is the remaining mass. -/
abbrev FlagWeights :=
  {p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 // (p.1 : ℝ) + (p.2 : ℝ) ≤ 1}

private theorem compactSpace_flagWeights : CompactSpace FlagWeights := by
  apply isCompact_iff_compactSpace.mp
  apply IsClosed.isCompact
  exact isClosed_le ((continuous_subtype_val.comp continuous_fst).add
    (continuous_subtype_val.comp continuous_snd)) continuous_const

/-- An endpoint and a boundary edge of the given face incident with that endpoint. -/
abbrev FaceFlag (R : RotationSystem G) (f : R.Face) :=
  {p : V × G.edgeSet // p.1 ∈ p.2.1 ∧ p.2.1 ∈ boundaryEdges R f}

private noncomputable def flagMap (R : RotationSystem G) (f : R.Face)
    (p : FaceFlag R f) (w : FlagWeights) : IncidenceRealization R :=
  let a : ℝ := w.1.1
  let b : ℝ := w.1.2
  ⟨flagPoint R p.1.1 p.1.2 f a b (1 - (a + b)),
    p.1.1, p.1.2, f, a, b, 1 - (a + b), p.2.1, p.2.2,
    w.1.1.2.1, w.1.2.2.1, sub_nonneg.mpr w.2, by ring, rfl⟩

private theorem continuous_flagMap
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (R : RotationSystem G) (f : R.Face)
    (p : FaceFlag R f) : Continuous (flagMap R f p) := by
  classical
  apply Continuous.subtype_mk
  apply continuous_pi
  intro k
  rcases k with v | e | g <;>
    simp only [flagPoint] <;> split_ifs <;> fun_prop

/-- The closed face in the source, including precisely its incident flag triangles. -/
def closedFace (R : RotationSystem G) (f : R.Face) : Set (IncidenceRealization R) :=
  ⋃ p : FaceFlag R f, Set.range (flagMap R f p)

theorem mem_closedFace_iff
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (R : RotationSystem G) (f : R.Face) (x : IncidenceRealization R) :
    x ∈ closedFace R f ↔
      ∃ (v : V) (e : G.edgeSet) (a b c : ℝ), v ∈ e.1 ∧ e.1 ∈ boundaryEdges R f ∧
        0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧ x.1 = flagPoint R v e f a b c := by
  constructor
  · intro hx
    obtain ⟨p, w, rfl⟩ := Set.mem_iUnion.mp hx
    exact ⟨p.1.1, p.1.2, w.1.1, w.1.2, 1 - ((w.1.1 : ℝ) + (w.1.2 : ℝ)), p.2.1, p.2.2, w.1.1.2.1, w.1.2.2.1,
      sub_nonneg.mpr w.2, by ring, rfl⟩
  · rintro ⟨v, e, a, b, c, hv, he, ha, hb, hc, hs, hx⟩
    let w : FlagWeights := ⟨(⟨a, ha, by linarith⟩, ⟨b, hb, by linarith⟩),
      show a + b ≤ 1 by linarith⟩
    refine Set.mem_iUnion.mpr ⟨⟨(v, e), hv, he⟩, w, Subtype.ext ?_⟩
    change flagPoint R v e f a b (1 - (a + b)) = x.1
    rw [hx, show 1 - (a + b) = c by linarith]

theorem isCompact_closedFace (R : RotationSystem G) (f : R.Face) :
    IsCompact (closedFace R f) := by
  classical
  letI : CompactSpace FlagWeights := compactSpace_flagWeights
  unfold closedFace
  exact isCompact_iUnion fun p => isCompact_range (continuous_flagMap R f p)

theorem exists_mem_closedFace (R : RotationSystem G) (x : IncidenceRealization R) :
    ∃ f, x ∈ closedFace R f := by
  obtain ⟨v, e, f, a, b, c, hv, he, ha, hb, hc, hs, hx⟩ := x.2
  exact ⟨f, (mem_closedFace_iff R f x).mpr ⟨v, e, a, b, c, hv, he, ha, hb, hc, hs, hx⟩⟩

theorem iUnion_closedFace (R : RotationSystem G) : (⋃ f, closedFace R f) = Set.univ :=
  Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr (exists_mem_closedFace R x)

theorem compactSpace_realization (R : RotationSystem G) : CompactSpace (IncidenceRealization R) := by
  classical
  constructor
  rw [← iUnion_closedFace R]
  exact isCompact_iUnion (isCompact_closedFace R)

private theorem other_face_coord (R : RotationSystem G) {f g : R.Face} (hgf : g ≠ f)
    {x : IncidenceRealization R} (hx : x ∈ closedFace R f) : x.1 (.inr (.inr g)) = 0 := by
  obtain ⟨v, e, a, b, c, _, _, _, _, _, _, heq⟩ := (mem_closedFace_iff R f x).mp hx
  simp [heq, flagPoint, hgf]

theorem inter_closedFace_subset_graph (hG : ThreeVertexConnected G) (R : RotationSystem G)
    {f g : R.Face} (hfg : f ≠ g) :
    closedFace R f ∩ closedFace R g ⊆ Set.range (graphInclusion hG R) := by
  rintro x ⟨hf, hg⟩
  rw [range_graphInclusion]
  intro k
  by_cases hk : k = f
  · subst k
    exact other_face_coord R hfg hg
  · exact other_face_coord R hk hf

/-- On the graph, membership in a closed face is exactly membership in a labeled
half-edge of its boundary, including its endpoints. -/
theorem graphInclusion_mem_closedFace_iff (hG : ThreeVertexConnected G)
    (R : RotationSystem G) (f : R.Face) (z : GraphRealization G) :
    graphInclusion hG R z ∈ closedFace R f ↔
      ∃ (v : V) (e : G.edgeSet) (a b : ℝ), v ∈ e.1 ∧ e.1 ∈ boundaryEdges R f ∧
        0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ z.1 = graphSegment v e a b := by
  rw [mem_closedFace_iff]
  constructor
  · rintro ⟨v, e, a, b, c, hv, he, ha, hb, hc, hs, hx⟩
    have hc0 : c = 0 := by
      have h := congrFun hx (.inr (.inr f))
      simpa [graphInclusion, extendGraphCoordinates, flagPoint] using h.symm
    subst c
    refine ⟨v, e, a, b, hv, he, ha, hb, by simpa using hs, ?_⟩
    funext k
    rcases k with w | q
    · exact congrFun hx (.inl w)
    · exact congrFun hx (.inr (.inl q))
  · rintro ⟨v, e, a, b, hv, he, ha, hb, hs, hx⟩
    refine ⟨v, e, a, b, 0, hv, he, ha, hb, le_rfl, by simpa using hs, ?_⟩
    change extendGraphCoordinates R z.1 = _
    rw [hx]
    exact extend_graphSegment R v e f a b

/-- The boundary part of a single closed face in incidence coordinates. -/
abbrev FaceBoundary (R : RotationSystem G) (f : R.Face) :=
  {x : IncidenceRealization R // x ∈ closedFace R f ∧ x.1 (.inr (.inr f)) = 0}

theorem closedFace_zero_iff_graph (hG : ThreeVertexConnected G) (R : RotationSystem G)
    {f : R.Face} {x : IncidenceRealization R} (hx : x ∈ closedFace R f) :
    x.1 (.inr (.inr f)) = 0 ↔ x ∈ Set.range (graphInclusion hG R) := by
  rw [range_graphInclusion]
  constructor
  · intro hz g
    by_cases hg : g = f
    · simpa only [hg] using hz
    · exact other_face_coord R hg hx
  · exact fun h => h f

private noncomputable def radialCoordinates (R : RotationSystem G) (f : R.Face)
    (x : IncidenceCell R → ℝ) (r : ℝ) : IncidenceCell R → ℝ := by
  classical
  exact fun k => match k with
    | .inl v => r * x (.inl v)
    | .inr (.inl e) => r * x (.inr (.inl e))
    | .inr (.inr g) => if g = f then 1 - r else 0

private theorem radialCoordinates_flag
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (R : RotationSystem G) (f : R.Face)
    (v : V) (e : G.edgeSet) (a b r : ℝ) :
    radialCoordinates R f (flagPoint R v e f a b 0) r =
      flagPoint R v e f (r * a) (r * b) (1 - r) := by
  classical
  funext k
  rcases k with w | q | g
  · by_cases hw : w = v <;> simp [radialCoordinates, flagPoint, hw]
  · by_cases hq : q = e <;> simp [radialCoordinates, flagPoint, hq]
  · rfl

private theorem radial_mem (R : RotationSystem G) (f : R.Face)
    (z : FaceBoundary R f) (r : Set.Icc (0 : ℝ) 1) :
    ∃ (v : V) (e : G.edgeSet) (a b c : ℝ), v ∈ e.1 ∧ e.1 ∈ boundaryEdges R f ∧
      0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
      radialCoordinates R f z.1.1 r = flagPoint R v e f a b c := by
  obtain ⟨v, e, a, b, c, hv, he, ha, hb, hc, hs, hx⟩ := (mem_closedFace_iff R f z.1).mp z.2.1
  have hc0 := z.2.2
  rw [hx] at hc0
  have hzero : c = 0 := by simpa [flagPoint] using hc0
  subst c
  have hab : a + b = 1 := by simpa using hs
  refine ⟨v, e, r.1 * a, r.1 * b, 1 - r.1, hv, he, mul_nonneg r.2.1 ha,
    mul_nonneg r.2.1 hb, sub_nonneg.mpr r.2.2, ?_, ?_⟩
  · rw [← mul_add, hab, mul_one]
    ring
  · rw [hx, radialCoordinates_flag]

/-- Radius zero gives the face center. Radius one gives the specified boundary point. -/
noncomputable def faceConePoint (R : RotationSystem G) (f : R.Face)
    (p : FaceBoundary R f × Set.Icc (0 : ℝ) 1) : ↥(closedFace R f) := by
  let x := radialCoordinates R f p.1.1.1 p.2
  have h := radial_mem R f p.1 p.2
  have hx : x ∈ incidenceRealizationSet R := by
    obtain ⟨v, e, a, b, c, hv, he, ha, hb, hc, hs, hh⟩ := h
    exact ⟨v, e, f, a, b, c, hv, he, ha, hb, hc, hs, hh⟩
  exact ⟨⟨x, hx⟩, (mem_closedFace_iff R f ⟨x, hx⟩).mpr h⟩

theorem continuous_faceConePoint (R : RotationSystem G) (f : R.Face) :
    Continuous (faceConePoint R f) := by
  classical
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply continuous_pi
  intro k
  rcases k with v | e | g
  · change Continuous (fun p : FaceBoundary R f × Set.Icc (0 : ℝ) 1 =>
      p.2.1 * p.1.1.1 (.inl v))
    exact (continuous_subtype_val.comp continuous_snd).mul
      ((continuous_apply _).comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)))
  · change Continuous (fun p : FaceBoundary R f × Set.Icc (0 : ℝ) 1 =>
      p.2.1 * p.1.1.1 (.inr (.inl e)))
    exact (continuous_subtype_val.comp continuous_snd).mul
      ((continuous_apply _).comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)))
  · change Continuous (fun p : FaceBoundary R f × Set.Icc (0 : ℝ) 1 =>
      if g = f then 1 - p.2.1 else 0)
    split_ifs <;> fun_prop

private theorem normalized_weights (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t = 1 ∧ (a+b)*s = a ∧ (a+b)*t = b := by
  by_cases h : a + b = 0
  · exact ⟨1, 0, zero_le_one, le_rfl, by ring, by linarith, by simpa only [mul_zero] using (show 0 = b by linarith)⟩
  · refine ⟨a / (a+b), b / (a+b), div_nonneg ha (add_nonneg ha hb),
      div_nonneg hb (add_nonneg ha hb), ?_, ?_, ?_⟩
    · rw [← add_div, div_self h]
    · field_simp [h]
    · field_simp [h]

theorem surjective_faceConePoint (R : RotationSystem G) (f : R.Face) :
    Function.Surjective (faceConePoint R f) := by
  intro x
  obtain ⟨v, e, a, b, c, hv, he, ha, hb, hc, hs, hx⟩ := (mem_closedFace_iff R f x.1).mp x.2
  obtain ⟨s, t, hs0, ht0, hst, ha', hb'⟩ := normalized_weights a b ha hb
  let u : IncidenceRealization R := ⟨flagPoint R v e f s t 0, v, e, f, s, t, 0,
    hv, he, hs0, ht0, le_rfl, by simpa using hst, rfl⟩
  have hu : u ∈ closedFace R f := (mem_closedFace_iff R f u).mpr
    ⟨v, e, s, t, 0, hv, he, hs0, ht0, le_rfl, by simpa using hst, rfl⟩
  let z : FaceBoundary R f := ⟨u, hu, by simp [u, flagPoint]⟩
  let r : Set.Icc (0 : ℝ) 1 := ⟨a+b, add_nonneg ha hb, by linarith⟩
  refine ⟨(z, r), Subtype.ext (Subtype.ext ?_)⟩
  change radialCoordinates R f (flagPoint R v e f s t 0) (a+b) = x.1.1
  rw [radialCoordinates_flag, ha', hb', hx, show 1 - (a+b) = c by linarith]

private theorem boundary_face_coords (R : RotationSystem G) (f : R.Face)
    (z : FaceBoundary R f) (g : R.Face) : z.1.1 (.inr (.inr g)) = 0 := by
  by_cases h : g = f
  · subst g
    exact z.2.2
  · exact other_face_coord R h z.2.1

theorem faceConePoint_at_one (R : RotationSystem G) (f : R.Face) (z : FaceBoundary R f) :
    (faceConePoint R f (z, ⟨1, zero_le_one, le_rfl⟩)).1 = z.1 := by
  classical
  apply Subtype.ext
  funext k
  rcases k with v | e | g
  · exact one_mul _
  · exact one_mul _
  · change (if g = f then (1 : ℝ) - 1 else 0) = _
    simp [boundary_face_coords]

/-- Exact fibers of the cone parametrization, including the collapsed center. -/
theorem faceConePoint_eq_iff (R : RotationSystem G) (f : R.Face)
    (p q : FaceBoundary R f × Set.Icc (0 : ℝ) 1) :
    faceConePoint R f p = faceConePoint R f q ↔
      p.2 = q.2 ∧ (p.2.1 = 0 ∨ p.1 = q.1) := by
  classical
  constructor
  · intro h
    have hh := congrArg (fun x : ↥(closedFace R f) => x.1.1 (.inr (.inr f))) h
    change (if f = f then 1 - p.2.1 else 0) = (if f = f then 1 - q.2.1 else 0) at hh
    simp only at hh
    have hr : p.2.1 = q.2.1 := by
      have hcoord : (1 : ℝ) - p.2.1 = 1 - q.2.1 := by
        simpa only [if_true] using hh
      calc
        p.2.1 = 1 - (1 - p.2.1) := by ring
        _ = 1 - (1 - q.2.1) := congrArg (fun x : ℝ => 1 - x) hcoord
        _ = q.2.1 := by ring

    refine ⟨Subtype.ext hr, ?_⟩
    by_cases h0 : p.2.1 = 0
    · exact Or.inl h0
    · right
      apply Subtype.ext
      apply Subtype.ext
      funext k
      rcases k with v | e | g
      · have hv := congrArg (fun x : ↥(closedFace R f) => x.1.1 (.inl v)) h
        change p.2.1 * _ = q.2.1 * _ at hv
        rw [← hr] at hv
        exact mul_left_cancel₀ h0 hv
      · have he := congrArg (fun x : ↥(closedFace R f) => x.1.1 (.inr (.inl e))) h
        change p.2.1 * _ = q.2.1 * _ at he
        rw [← hr] at he
        exact mul_left_cancel₀ h0 he
      · rw [boundary_face_coords, boundary_face_coords]
  · rintro ⟨hr, hz | hz⟩
    · have hq : q.2.1 = 0 := (congrArg Subtype.val hr).symm.trans hz
      apply Subtype.ext
      apply Subtype.ext
      funext k
      change radialCoordinates R f p.1.1.1 p.2.1 k = radialCoordinates R f q.1.1.1 q.2.1 k
      rcases k with v | e | g <;> simp [radialCoordinates, hz, hq]
    · exact congrArg (faceConePoint R f) (Prod.ext hz hr)

/-- The closed face has the quotient topology of the cone on its actual graph boundary. -/
theorem isQuotientMap_faceConePoint (R : RotationSystem G) (f : R.Face) :
    Topology.IsQuotientMap (faceConePoint R f) := by
  letI : CompactSpace (FaceBoundary R f) := isCompact_iff_compactSpace.mp
    ((isCompact_closedFace R f).inter_right (isClosed_eq
      ((continuous_apply (.inr (.inr f) : IncidenceCell R)).comp continuous_subtype_val) continuous_const))
  have hc := continuous_faceConePoint R f
  have hclosed : IsClosedMap (faceConePoint R f) := fun _ hs => (hs.isCompact.image hc).isClosed
  exact hclosed.isQuotientMap hc (surjective_faceConePoint R f)

/-- Unit circle and closed disk in the complex plane, in norm coordinates. -/
abbrev BoundaryCircle := {z : ℂ // ‖z‖ = 1}
abbrev ClosedDisk := {z : ℂ // ‖z‖ ≤ 1}

theorem norm_radial (r : Set.Icc (0 : ℝ) 1) (u : BoundaryCircle) :
    ‖r.1 • u.1‖ = r.1 := by
    rw [Complex.real_smul, Complex.norm_mul, Complex.norm_of_nonneg r.2.1, u.2, mul_one]

noncomputable def diskPoint {R : RotationSystem G} {f : R.Face}
    (b : FaceBoundary R f ≃ₜ BoundaryCircle) (p : FaceBoundary R f × Set.Icc (0 : ℝ) 1) :
    ClosedDisk := ⟨p.2.1 • (b p.1).1, (norm_radial p.2 (b p.1)).le.trans p.2.property.2⟩

theorem diskPoint_eq_iff {R : RotationSystem G} {f : R.Face}
    (b : FaceBoundary R f ≃ₜ BoundaryCircle) (p q : FaceBoundary R f × Set.Icc (0 : ℝ) 1) :
    diskPoint b p = diskPoint b q ↔ faceConePoint R f p = faceConePoint R f q := by
  rw [faceConePoint_eq_iff]
  constructor
  · intro h
    have he : p.2.1 • (b p.1).1 = q.2.1 • (b q.1).1 := congrArg Subtype.val h
    have hr : p.2.1 = q.2.1 := (norm_radial p.2 (b p.1)).symm.trans
      ((congrArg (fun z : ℂ => ‖z‖) he).trans (norm_radial q.2 (b q.1)))
    refine ⟨Subtype.ext hr, ?_⟩
    by_cases h0 : p.2.1 = 0
    · exact Or.inl h0
    · right
      rw [← hr] at he
      apply b.injective
      apply Subtype.ext
      simp only [Complex.real_smul] at he
      have hp : (↑(p.2.1) : ℂ) ≠ 0 := by exact_mod_cast h0
      exact mul_left_cancel₀ hp he
  · rintro ⟨hr, hz | hz⟩
    · have hq : q.2.1 = 0 := (congrArg Subtype.val hr).symm.trans hz
      apply Subtype.ext
      change p.2.1 • (b p.1).1 = q.2.1 • (b q.1).1
      simp [hz, hq]
    · exact congrArg (diskPoint b) (Prod.ext hz hr)

theorem surjective_diskPoint
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {R : RotationSystem G} {f : R.Face}
    (b : FaceBoundary R f ≃ₜ BoundaryCircle) : Function.Surjective (diskPoint b) := by
  intro y
  let r : Set.Icc (0 : ℝ) 1 := ⟨‖y.1‖, norm_nonneg _, y.2⟩
  by_cases h0 : y.1 = 0
  · let u : BoundaryCircle := ⟨1, norm_one⟩
    refine ⟨(b.symm u, r), Subtype.ext ?_⟩
    change ‖y.1‖ • (b (b.symm u)).1 = y.1
    simp [h0]
  · have hn : ‖y.1‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    let u : BoundaryCircle := ⟨‖y.1‖⁻¹ • y.1, by
      rw [Complex.real_smul, Complex.norm_mul, Complex.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ hn]⟩
    refine ⟨(b.symm u, r), Subtype.ext ?_⟩
    change ‖y.1‖ • (b (b.symm u)).1 = y.1
    rw [b.apply_symm_apply]
    change ‖y.1‖ • (‖y.1‖⁻¹ • y.1) = y.1
    simp only [Complex.real_smul]
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hn,
      Complex.ofReal_one, one_mul]

/-- A chosen parametrization of the boundary by the circle extends to
a parametrization of the whole closed face by the disk, with the same boundary values. -/
theorem exists_disk_chart_of_boundaryCircle (R : RotationSystem G) (f : R.Face)
    (b : FaceBoundary R f ≃ₜ BoundaryCircle) :
    ∃ e : ↥(closedFace R f) ≃ₜ ClosedDisk, ∀ z : FaceBoundary R f,
      (e ⟨z.1, z.2.1⟩).1 = (b z).1 := by
  classical
  let q := faceConePoint R f
  have hq : Function.Surjective q := surjective_faceConePoint R f
  let d : ↥(closedFace R f) → ClosedDisk := fun x => diskPoint b (Classical.choose (hq x))
  have hd : ∀ p, d (q p) = diskPoint b p := fun p =>
    (diskPoint_eq_iff b _ p).mpr (Classical.choose_spec (hq (q p)))
  have hc : Continuous d := by
    apply (isQuotientMap_faceConePoint R f).continuous_iff.mpr
    change Continuous (fun p => d (q p))
    have heq : (fun p => d (q p)) = diskPoint b := funext hd
    rw [heq]
    apply Continuous.subtype_mk
    change Continuous (fun p : FaceBoundary R f × Set.Icc (0 : ℝ) 1 =>
      p.2.1 • (b p.1).1)
    simp only [Complex.real_smul]
    exact
      (Complex.continuous_ofReal.comp
        (continuous_subtype_val.comp continuous_snd)).mul
      (continuous_subtype_val.comp (b.continuous.comp continuous_fst))
  have hi : Function.Injective d := by
    intro x y he
    obtain ⟨p, rfl⟩ := hq x
    obtain ⟨t, rfl⟩ := hq y
    exact (diskPoint_eq_iff b p t).mp ((hd p).symm.trans (he.trans (hd t)))
  have hs : Function.Surjective d := by
    intro y
    obtain ⟨p, hp⟩ := surjective_diskPoint b y
    exact ⟨q p, (hd p).trans hp⟩
  letI : CompactSpace ↥(closedFace R f) := isCompact_iff_compactSpace.mp (isCompact_closedFace R f)
  let e := Equiv.ofBijective d ⟨hi, hs⟩
  refine ⟨(show Continuous (⇑e) from hc).homeoOfEquivCompactToT2, ?_⟩
  intro z
  let p : FaceBoundary R f × Set.Icc (0 : ℝ) 1 := (z, ⟨1, zero_le_one, le_rfl⟩)
  have hp : q p = ⟨z.1, z.2.1⟩ := Subtype.ext (faceConePoint_at_one R f z)
  change (d ⟨z.1, z.2.1⟩).1 = _
  rw [← hp, hd]
  exact one_smul ℝ (b z).1

universe w
variable {X : Type w} [TopologicalSpace X]

def circleInDisk (u : BoundaryCircle) : ClosedDisk := ⟨u.1, u.2.le⟩

/-- The image of the rim under a given parametrization of a target disk. -/
def diskRim {U : Set X} (d : ClosedDisk ≃ₜ ↥U) : Set X :=
  Set.range fun u : BoundaryCircle => (d (circleInDisk u)).1

theorem relative_chart_of_disk (hG : ThreeVertexConnected G) (R : RotationSystem G)
    (f : R.Face) {i : GraphRealization G → X} (hi : Topology.IsEmbedding i)
    {U : Set X} (d : ClosedDisk ≃ₜ ↥U)
    (hrim : i '' {z | graphInclusion hG R z ∈ closedFace R f} = diskRim d) :
    ∃ E : ↥(closedFace R f) ≃ₜ ↥U, ∀ z (hz : graphInclusion hG R z ∈ closedFace R f),
      (E ⟨graphInclusion hG R z, hz⟩).1 = i z := by
  let B := {z : GraphRealization G | graphInclusion hG R z ∈ closedFace R f}
  let a : ↥B → FaceBoundary R f := fun z => ⟨graphInclusion hG R z.1, z.2, rfl⟩
  have ha : Topology.IsEmbedding a := by
    apply Topology.IsEmbedding.of_comp (f := a) (g := Subtype.val)
    · exact ((isEmbedding_graphInclusion hG R).continuous.comp continuous_subtype_val).subtype_mk _
    · exact continuous_subtype_val
    · exact (isEmbedding_graphInclusion hG R).comp Topology.IsEmbedding.subtypeVal
  have has : Function.Surjective a := by
    intro x
    obtain ⟨z, hz⟩ := (closedFace_zero_iff_graph hG R x.2.1).mp x.2.2
    have hzB : z ∈ B := by
      change graphInclusion hG R z ∈ closedFace R f
      rw [hz]
      exact x.2.1
    exact ⟨⟨z, hzB⟩, Subtype.ext hz⟩
  let A := ha.toHomeomorphOfSurjective has
  let s : ↥B → X := fun z => i z.1
  let t : BoundaryCircle → X := fun u => (d (circleInDisk u)).1
  have hs : Topology.IsEmbedding s := hi.comp Topology.IsEmbedding.subtypeVal
  have hcircle : Topology.IsEmbedding circleInDisk := by
    apply Topology.IsEmbedding.of_comp (f := circleInDisk) (g := Subtype.val)
    · exact continuous_subtype_val.subtype_mk _
    · exact continuous_subtype_val
    · exact Topology.IsEmbedding.subtypeVal
  have ht : Topology.IsEmbedding t := Topology.IsEmbedding.subtypeVal.comp (d.isEmbedding.comp hcircle)
  have hrange : Set.range s = Set.range t := by
    calc
      Set.range s = i '' B := by
        ext y
        constructor
        · rintro ⟨z, rfl⟩
          exact ⟨z.1, z.2, rfl⟩
        · rintro ⟨z, hz, rfl⟩
          exact ⟨⟨z, hz⟩, rfl⟩
      _ = Set.range t := hrim
  let matchRim := hs.toHomeomorph.trans ((Homeomorph.setCongr hrange).trans ht.toHomeomorph.symm)
  have hmatch (z : ↥B) : t (matchRim z) = s z := congrArg Subtype.val (ht.toHomeomorph.apply_symm_apply
      (Homeomorph.setCongr hrange (hs.toHomeomorph z)))
  let b := A.symm.trans matchRim
  obtain ⟨e, he⟩ := exists_disk_chart_of_boundaryCircle R f b
  refine ⟨e.trans d, ?_⟩
  intro z hz
  let p : ↥B := ⟨z, hz⟩
  have hb : b (a p) = matchRim p := congrArg matchRim (A.symm_apply_apply p)
  have hval : e ⟨graphInclusion hG R z, hz⟩ = circleInDisk (matchRim p) :=
    Subtype.ext ((he (a p)).trans (congrArg Subtype.val hb))
  change (d (e ⟨graphInclusion hG R z, hz⟩)).1 = i z
  rw [hval]
  exact hmatch p

/-- Local data for realizing the faces around a prescribed map of the graph.
The overlap witness specifies the same labeled graph point on both boundaries. -/
structure FaceCharts (hG : ThreeVertexConnected G) (R : RotationSystem G)
    (i : GraphRealization G → X) where
  region : R.Face → Set X
  cover : ∀ y : X, ∃ f, y ∈ region f
  chart : ∀ f, ↥(closedFace R f) ≃ₜ ↥(region f)
  onGraph : ∀ f (z : GraphRealization G) (hz : graphInclusion hG R z ∈ closedFace R f),
    (chart f ⟨graphInclusion hG R z, hz⟩).1 = i z
  overlap : ∀ {f g : R.Face}, f ≠ g → ∀ y ∈ region f, y ∈ region g →
    ∃ z : GraphRealization G, graphInclusion hG R z ∈ closedFace R f ∧
      graphInclusion hG R z ∈ closedFace R g ∧ i z = y

namespace FaceCharts

variable {hG : ThreeVertexConnected G} {R : RotationSystem G} {i : GraphRealization G → X}
variable (D : FaceCharts hG R i)

private theorem chart_agrees {x : IncidenceRealization R} {f g : R.Face}
    (hf : x ∈ closedFace R f) (hg : x ∈ closedFace R g) :
    (D.chart f ⟨x, hf⟩).1 = (D.chart g ⟨x, hg⟩).1 := by
  classical
  by_cases hfg : f = g
  · subst g
    rfl
  · obtain ⟨z, rfl⟩ := inter_closedFace_subset_graph hG R hfg (show x ∈ closedFace R f ∩ closedFace R g from ⟨hf, hg⟩)
    exact (D.onGraph f z hf).trans (D.onGraph g z hg).symm

private noncomputable def assemble (x : IncidenceRealization R) : X :=
  let h := exists_mem_closedFace R x
  (D.chart (Classical.choose h) ⟨x, Classical.choose_spec h⟩).1

private theorem assemble_on_face {x : IncidenceRealization R} {f : R.Face}
    (hx : x ∈ closedFace R f) : D.assemble x = (D.chart f ⟨x, hx⟩).1 :=
  D.chart_agrees (Classical.choose_spec (exists_mem_closedFace R x)) hx

private theorem assemble_on_graph (z : GraphRealization G) :
    D.assemble (graphInclusion hG R z) = i z := by
  obtain ⟨f, hf⟩ := exists_mem_closedFace R (graphInclusion hG R z)
  exact (D.assemble_on_face hf).trans (D.onGraph f z hf)

private theorem continuous_assemble : Continuous D.assemble := by
  classical
  apply (locallyFinite_of_finite (closedFace R)).continuous (iUnion_closedFace R)
    (fun f => (isCompact_closedFace R f).isClosed)
  intro f
  apply continuousOn_iff_continuous_restrict.mpr
  change Continuous (fun p : closedFace R f => D.assemble p.1)
  have heq : (fun p : closedFace R f => D.assemble p.1) =
      fun p : closedFace R f => (D.chart f p).1 := funext fun p => D.assemble_on_face p.2
  rw [heq]
  exact continuous_subtype_val.comp (D.chart f).continuous

private theorem eq_on_one_face {f : R.Face} {x x' : IncidenceRealization R}
    (hx : x ∈ closedFace R f) (hx' : x' ∈ closedFace R f) (he : D.assemble x = D.assemble x') :
    x = x' := by
  have hh : D.chart f ⟨x, hx⟩ = D.chart f ⟨x', hx'⟩ :=
    Subtype.ext ((D.assemble_on_face hx).symm.trans (he.trans (D.assemble_on_face hx')))
  exact congrArg Subtype.val ((D.chart f).injective hh)

private theorem injective_assemble : Function.Injective D.assemble := by
  classical
  intro x x' he
  obtain ⟨f, hf⟩ := exists_mem_closedFace R x
  obtain ⟨g, hg⟩ := exists_mem_closedFace R x'
  by_cases hfg : f = g
  · subst g
    exact D.eq_on_one_face hf hg he
  · have h₁ : D.assemble x ∈ D.region f := by
      rw [D.assemble_on_face hf]
      exact (D.chart f ⟨x, hf⟩).2
    have h₂ : D.assemble x ∈ D.region g := by
      rw [he, D.assemble_on_face hg]
      exact (D.chart g ⟨x', hg⟩).2
    obtain ⟨z, hzf, hzg, hz⟩ := D.overlap hfg _ h₁ h₂
    have hzx : D.assemble (graphInclusion hG R z) = D.assemble x := (D.assemble_on_graph z).trans hz
    exact (D.eq_on_one_face hf hzf hzx.symm).trans (D.eq_on_one_face hzg hg (hzx.trans he))

private theorem surjective_assemble : Function.Surjective D.assemble := by
  intro y
  obtain ⟨f, hy⟩ := D.cover y
  let p := (D.chart f).symm ⟨y, hy⟩
  exact ⟨p.1, (D.assemble_on_face p.2).trans (congrArg Subtype.val
    ((D.chart f).apply_symm_apply ⟨y, hy⟩))⟩

/-- The relative realization map Φ, obtained by pasting the specified face charts. -/
noncomputable def realizationHomeomorph [T2Space X] : IncidenceRealization R ≃ₜ X := by
  letI := compactSpace_realization R
  let e := Equiv.ofBijective D.assemble ⟨D.injective_assemble, D.surjective_assemble⟩
  exact (show Continuous (⇑e) from D.continuous_assemble).homeoOfEquivCompactToT2

theorem realizationHomeomorph_on_face [T2Space X] {f : R.Face} {x : IncidenceRealization R}
    (hx : x ∈ closedFace R f) : D.realizationHomeomorph x = (D.chart f ⟨x, hx⟩).1 :=
  D.assemble_on_face hx

@[simp] theorem realizationHomeomorph_graphInclusion [T2Space X] (z : GraphRealization G) :
    D.realizationHomeomorph (graphInclusion hG R z) = i z :=
  D.assemble_on_graph z

end FaceCharts

/-- The unit sphere in real three-dimensional Euclidean space. -/
abbrev StandardSphere := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- Realize one prescribed sphere embedding from a decomposition by target disks.
Only equality of the labeled boundary sets is required for each disk chart.
Relative parametrizations of the source faces are constructed in the proof. -/
theorem exists_sphere_realization_of_faceDisks (hG : ThreeVertexConnected G)
    (S : SphericalRotationSystem G) (i : GraphRealization G → StandardSphere)
    (hi : Topology.IsEmbedding i) (U : S.rotation.Face → Set StandardSphere)
    (disk : ∀ f, ClosedDisk ≃ₜ ↥(U f))
    (rim : ∀ f, i '' {z | graphInclusion hG S.rotation z ∈ closedFace S.rotation f} =
      diskRim (disk f))
    (cover : ∀ y, ∃ f, y ∈ U f)
    (overlap : ∀ {f g}, f ≠ g → ∀ y ∈ U f, y ∈ U g →
      y ∈ diskRim (disk f) ∧ y ∈ diskRim (disk g)) :
    ∃ Φ : IncidenceRealization S.rotation ≃ₜ StandardSphere,
      ∀ z, Φ (graphInclusion hG S.rotation z) = i z := by
  classical
  have hlocal := fun f => relative_chart_of_disk hG S.rotation f hi (disk f) (rim f)
  let D : FaceCharts hG S.rotation i := {
    region := U
    cover := cover
    chart := fun f => Classical.choose (hlocal f)
    onGraph := fun f => Classical.choose_spec (hlocal f)
    overlap := by
      intro f g hfg y hf hg
      obtain ⟨hyf, hyg⟩ := overlap hfg y hf hg
      rw [← rim f] at hyf
      rw [← rim g] at hyg
      obtain ⟨z, hzf, hz⟩ := hyf
      obtain ⟨w, hwg, hw⟩ := hyg
      have hzw : z = w := hi.injective (hz.trans hw.symm)
      exact ⟨z, hzf, hzw.symm ▸ hwg, hz⟩ }
  exact ⟨D.realizationHomeomorph, D.realizationHomeomorph_graphInclusion⟩

/-- Two charted sphere embeddings are equivalent by a homeomorphism taking
each labeled point of the first embedded graph to its counterpart. -/
theorem sphere_whitney_of_faceCharts (hG : ThreeVertexConnected G) (S T : SphericalRotationSystem G)
    {i j : GraphRealization G → StandardSphere}
    (Di : FaceCharts hG S.rotation i) (Dj : FaceCharts hG T.rotation j) :
    ∃ H : StandardSphere ≃ₜ StandardSphere, ∀ z, H (i z) = j z := by
  let W := whitney_incidenceRealizationHomeomorph hG S T
  let H := (Di.realizationHomeomorph.symm.trans W).trans Dj.realizationHomeomorph
  refine ⟨H, fun z => ?_⟩
  calc
    H (i z) = H (Di.realizationHomeomorph (graphInclusion hG S.rotation z)) :=
      congrArg H (Di.realizationHomeomorph_graphInclusion z).symm
    _ = Dj.realizationHomeomorph (W (graphInclusion hG S.rotation z)) :=
      congrArg (fun p => Dj.realizationHomeomorph (W p))
        (Di.realizationHomeomorph.symm_apply_apply (graphInclusion hG S.rotation z))
    _ = Dj.realizationHomeomorph (graphInclusion hG T.rotation z) :=
      congrArg (fun p => Dj.realizationHomeomorph p) (whitney_homeomorph_graphInclusion hG S T z)
    _ = j z := Dj.realizationHomeomorph_graphInclusion z

/-! ## Peripheral cycles in an arbitrary sphere embedding -/

/-- The part of the labeled graph incident with a given face. -/
def faceTrace (hG : ThreeVertexConnected G) (R : RotationSystem G) (f : R.Face) :
    Set (GraphRealization G) := (graphInclusion hG R) ⁻¹' closedFace R f

private noncomputable def vPoint (v : V) : GraphRealization G :=
  ⟨graphVertex v, Or.inl ⟨v, rfl⟩⟩

private noncomputable def half (v : V) (e : G.edgeSet) (hv : v ∈ e.1)
    (t : unitInterval) : GraphRealization G :=
  ⟨graphSegment v e (1-t.1) t.1, Or.inr ⟨v, e, 1-t.1, t.1, hv,
    sub_nonneg.mpr t.2.2, t.2.1, by ring, rfl⟩⟩

private theorem continuous_half
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (v : V) (e : G.edgeSet) (hv : v ∈ e.1) :
    Continuous (half v e hv) := by
  classical
  apply Continuous.subtype_mk
  apply continuous_pi
  intro k
  cases k <;> simp only [graphSegment] <;> split_ifs <;> fun_prop

private theorem half_zero
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (v : V) (e : G.edgeSet) (hv : v ∈ e.1) :
    half v e hv 0 = vPoint (G := G) v := by
  classical
  apply Subtype.ext
  funext k
  rcases k with w | q <;> simp [half, vPoint, graphSegment, graphVertex]

private theorem same_midpoint
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {v w : V} (e : G.edgeSet) (hv : v ∈ e.1) (hw : w ∈ e.1) :
    half v e hv 1 = half w e hw 1 := by
  classical
  apply Subtype.ext
  funext k
  rcases k with z | q <;> simp [half, graphSegment]

private theorem boundary_endpoint
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (R : RotationSystem G) (f : R.Face) {v : V}
    {e : G.edgeSet} (hv : v ∈ e.1) (he : e.1 ∈ boundaryEdges R f) :
    v ∈ boundaryVertices R f := by
  obtain ⟨d, _, hd, hs, ht⟩ := boundaryEdges_endpoints R f he
  rw [← hd] at hv
  change v ∈ s(d.fst, d.snd) at hv
  rcases Sym2.mem_iff.mp hv with h | h
  · simpa only [h] using hs
  · simpa only [h] using ht

private theorem half_mem_of_boundary_edge (hG : ThreeVertexConnected G)
    (R : RotationSystem G) (f : R.Face) {v : V} {e : G.edgeSet} (hv : v ∈ e.1)
    (he : e.1 ∈ boundaryEdges R f) (t : unitInterval) :
    half v e hv t ∈ faceTrace hG R f :=
  (graphInclusion_mem_closedFace_iff hG R f _).mpr
    ⟨v, e, 1-t.1, t.1, hv, he, sub_nonneg.mpr t.2.2, t.2.1, by ring, rfl⟩

private theorem vPoint_mem_trace_iff (hG : ThreeVertexConnected G)
    (R : RotationSystem G) (f : R.Face) (v : V) :
    vPoint (G := G) v ∈ faceTrace hG R f ↔ v ∈ boundaryVertices R f := by
  classical
  constructor
  · intro h
    obtain ⟨w, e, a, b, hw, he, _, _, _, hx⟩ :=
      (graphInclusion_mem_closedFace_iff hG R f _).mp h
    have hvw : v = w := by
      by_contra hne
      have hh := congrFun hx (.inl v)
      simp [vPoint, graphVertex, graphSegment, hne] at hh
    exact hvw.symm ▸ boundary_endpoint R f hw he
  · rintro ⟨d, rfl⟩
    let e : G.edgeSet := ⟨d.1.edge, d.1.edge_mem⟩
    have hv : d.1.fst ∈ e.1 := by simp [e, Dart.edge]
    rw [← half_zero d.1.fst e hv]
    exact half_mem_of_boundary_edge hG R f hv (edge_mem_boundaryEdges R f d) 0

/-- At positive edge weight the edge coordinate determines the undirected edge,
including at its midpoint. -/
private theorem edge_mem_of_half_mem (hG : ThreeVertexConnected G) (R : RotationSystem G)
    (f : R.Face) {v : V} {e : G.edgeSet} (hv : v ∈ e.1) {t : unitInterval}
    (ht : t.1 ≠ 0) (hx : half v e hv t ∈ faceTrace hG R f) :
    e.1 ∈ boundaryEdges R f := by
  classical
  obtain ⟨w, q, a, b, _, hq, _, _, _, h⟩ := (graphInclusion_mem_closedFace_iff hG R f _).mp hx
  by_cases he : e = q
  · exact he.symm ▸ hq
  · have hh := congrFun h (.inr e)
    exact (ht (by simpa [half, graphSegment, he] using hh)).elim

private def towardMid (t s : unitInterval) : unitInterval :=
  ⟨t.1 + (1-t.1)*s.1,
    add_nonneg t.2.1 (mul_nonneg (sub_nonneg.mpr t.2.2) s.2.1),
    by nlinarith [mul_nonneg (sub_nonneg.mpr t.2.2) (sub_nonneg.mpr s.2.2)]⟩

private theorem half_joined_mid (hG : ThreeVertexConnected G) (R : RotationSystem G)
    (f : R.Face) {v : V} {e : G.edgeSet} (hv : v ∈ e.1) (t : unitInterval)
    (hx : half v e hv t ∉ faceTrace hG R f) :
    JoinedIn (faceTrace hG R f)ᶜ (half v e hv t) (half v e hv 1) := by
  have he : e.1 ∉ boundaryEdges R f := fun h => hx (half_mem_of_boundary_edge hG R f hv h t)
  let γ : Path (half v e hv t) (half v e hv 1) := {
    toFun := fun s => half v e hv (towardMid t s)
    continuous_toFun := (continuous_half v e hv).comp
      (by apply Continuous.subtype_mk; change Continuous (fun s : unitInterval => t.1 + (1-t.1)*s.1); fun_prop)
    source' := congrArg (half v e hv) (Subtype.ext (by simp [towardMid]))
    target' := congrArg (half v e hv) (Subtype.ext (by simp [towardMid])) }
  refine ⟨γ, fun s h => ?_⟩
  change half v e hv (towardMid t s) ∈ faceTrace hG R f at h
  by_cases h0 : (towardMid t s).1 = 0
  · have hle : t.1 ≤ (towardMid t s).1 :=
      le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr t.2.2) s.2.1)
    have ht : t.1 = 0 := le_antisymm (hle.trans h0.le) t.2.1
    have ht' : towardMid t s = t := Subtype.ext (h0.trans ht.symm)
    exact hx (ht' ▸ h)
  · exact he (edge_mem_of_half_mem hG R f hv h0 h)

private theorem outside_endpoint (hG : ThreeVertexConnected G) (S : SphericalRotationSystem G)
    (f : S.rotation.Face) (e : G.edgeSet) (he : e.1 ∉ boundaryEdges S.rotation f) :
    ∃ w ∈ e.1, w ∉ boundaryVertices S.rotation f := by
  classical
  let d := GraphFormalization.SimpleGraph.dartOfEdge G e
  have hd : d.edge = e.1 := GraphFormalization.SimpleGraph.dartOfEdge_edge G e
  have h₁ : d.fst ∈ e.1 := by rw [← hd]; simp [Dart.edge]
  have h₂ : d.snd ∈ e.1 := by rw [← hd]; simp [Dart.edge]
  by_cases hf : d.fst ∈ boundaryVertices S.rotation f
  · refine ⟨d.snd, h₂, fun hs => ?_⟩
    exact not_isFacialChord_of_threeVertexConnected hG S f d ⟨hf, hs, fun h => he (hd ▸ h)⟩
  · exact ⟨d.fst, h₁, hf⟩

private theorem outside_adj_joined (hG : ThreeVertexConnected G) (S : SphericalRotationSystem G)
    (f : S.rotation.Face) {v w : V} (hv : v ∉ boundaryVertices S.rotation f)
    (hw : w ∉ boundaryVertices S.rotation f) (hvw : G.Adj v w) :
    JoinedIn (faceTrace hG S.rotation f)ᶜ (vPoint v) (vPoint w) := by
  let e : G.edgeSet := ⟨s(v,w), hvw⟩
  have hva : v ∈ e.1 := by simp [e]
  have hwa : w ∈ e.1 := by simp [e]
  have left := half_joined_mid hG S.rotation f hva 0
    (by rw [half_zero]; exact fun h => hv ((vPoint_mem_trace_iff hG S.rotation f v).mp h))
  have right := half_joined_mid hG S.rotation f hwa 0
    (by rw [half_zero]; exact fun h => hw ((vPoint_mem_trace_iff hG S.rotation f w).mp h))
  rw [half_zero, same_midpoint e hva hwa] at left
  rw [half_zero] at right
  exact left.trans right.symm

private theorem outside_vertices_joined (hG : ThreeVertexConnected G)
    (S : SphericalRotationSystem G) (f : S.rotation.Face)
    (v w : {z // z ∉ boundaryVertices S.rotation f}) :
    JoinedIn (faceTrace hG S.rotation f)ᶜ (vPoint v.1) (vPoint w.1) := by
  let H := G.induce {z | z ∉ boundaryVertices S.rotation f}
  have h : Relation.ReflTransGen H.Adj v w :=
    (H.reachable_iff_reflTransGen v w).mp (boundaryVertices_compl_preconnected hG S f v w)
  induction h with
  | refl => exact JoinedIn.refl (fun hx => v.2 ((vPoint_mem_trace_iff hG S.rotation f v.1).mp hx))
  | @tail b c _ hbc ih => exact ih.trans (outside_adj_joined hG S f b.2 c.2 hbc)

private theorem point_joined_to_outside_vertex (hG : ThreeVertexConnected G)
    (S : SphericalRotationSystem G) (f : S.rotation.Face) (x : GraphRealization G)
    (hx : x ∉ faceTrace hG S.rotation f) :
    ∃ w : {z // z ∉ boundaryVertices S.rotation f},
      JoinedIn (faceTrace hG S.rotation f)ᶜ x (vPoint w.1) := by
  classical
  rcases x.2 with ⟨v, hv⟩ | ⟨v, e, a, b, hv, ha, hb, hab, hcoord⟩
  · have h : x = vPoint (G := G) v := Subtype.ext hv
    subst x
    exact ⟨⟨v, fun h => hx ((vPoint_mem_trace_iff hG S.rotation f v).mpr h)⟩, JoinedIn.refl hx⟩
  · let t : unitInterval := ⟨b, hb, by linarith⟩
    have h : x = half v e hv t := by
      apply Subtype.ext
      change x.1 = graphSegment v e (1-b) b
      rw [hcoord, show 1-b = a by linarith]
    have hhalf : half v e hv t ∉ faceTrace hG S.rotation f := fun h' => hx (h.symm ▸ h')
    have he : e.1 ∉ boundaryEdges S.rotation f :=
      fun he => hhalf (half_mem_of_boundary_edge hG S.rotation f hv he t)
    obtain ⟨w, hw, hout⟩ := outside_endpoint hG S f e he
    have hzero : half w e hw 0 ∉ faceTrace hG S.rotation f := by
      rw [half_zero]
      exact fun h' => hout ((vPoint_mem_trace_iff hG S.rotation f w).mp h')
    have hback := (half_joined_mid hG S.rotation f hw 0 hzero).symm
    rw [half_zero] at hback
    rw [h]
    exact ⟨⟨w, hout⟩, (half_joined_mid hG S.rotation f hv t hhalf).trans
      ((same_midpoint e hv hw).symm ▸ hback)⟩

/-- Removing the entire facial cycle, including its edges, leaves a path-connected
subspace of the geometric graph. Points on an attachment edge are included. -/
theorem isPathConnected_compl_faceTrace (hG : ThreeVertexConnected G)
    (S : SphericalRotationSystem G) (f : S.rotation.Face) :
    IsPathConnected (faceTrace hG S.rotation f)ᶜ := by
  obtain ⟨a⟩ := boundaryDart_nonempty S.rotation f
  let w : {v // v ∉ boundaryVertices S.rotation f} :=
    ⟨(S.rotation.rotation a.1).snd, rotation_snd_not_mem_boundaryVertices hG S f a⟩
  refine ⟨vPoint w.1, fun h => w.2 ((vPoint_mem_trace_iff hG S.rotation f w.1).mp h), ?_⟩
  intro x hx
  obtain ⟨v, hv⟩ := point_joined_to_outside_vertex hG S f x hx
  exact (outside_vertices_joined hG S f w v).trans hv.symm

/-- A Jordan curve presented by a finite cyclic list of arcs. Its corners
are distinct, and different arcs may meet only at endpoints. -/
def IsArcPolygon {Y : Type*} [TopologicalSpace Y] (K : Set Y) : Prop :=
  ∃ n : ℕ, 3 ≤ n ∧ ∃ (corner : Fin n → Y) (arc : Fin n → unitInterval → Y),
    Function.Injective corner ∧
    (∀ j, Continuous (arc j) ∧ Function.Injective (arc j) ∧
      arc j 0 = corner j ∧ arc j 1 = corner (finRotate n j)) ∧
    (∀ j k, j ≠ k → ∀ t u, arc j t = arc k u →
      (t = 0 ∨ t = 1) ∧ (u = 0 ∨ u = 1)) ∧ K = ⋃ j, Set.range (arc j)

private abbrev dEdge (d : G.Dart) : G.edgeSet := ⟨d.edge, d.edge_mem⟩

/-- Linear hat functions centered at the two vertices and the edge midpoint. -/
private noncomputable def edgeCoords (d : G.Dart) (t : ℝ) : GraphCell G → ℝ := by
  classical
  exact fun k => match k with
    | .inl v => (if v = d.fst then max (1-2*t) 0 else 0) +
        (if v = d.snd then max (2*t-1) 0 else 0)
    | .inr e => if e = dEdge d then min (2*t) (2*(1-t)) else 0

private theorem edgeCoords_left
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (d : G.Dart) {t : ℝ} (ht : t ≤ 1/2) :
    edgeCoords d t = graphSegment d.fst (dEdge d) (1-2*t) (2*t) := by
  classical
  funext k
  rcases k with v | e <;> simp [edgeCoords, graphSegment,
    max_eq_left (show 0 ≤ 1-2*t by linarith), max_eq_right (show 2*t-1 ≤ 0 by linarith),
    min_eq_left (show 2*t ≤ 2*(1-t) by linarith)]

private theorem edgeCoords_right
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (d : G.Dart) {t : ℝ} (ht : 1/2 ≤ t) :
    edgeCoords d t = graphSegment d.snd (dEdge d) (2*t-1) (2*(1-t)) := by
  classical
  funext k
  rcases k with v | e <;> simp [edgeCoords, graphSegment,
    max_eq_right (show 1-2*t ≤ 0 by linarith), max_eq_left (show 0 ≤ 2*t-1 by linarith),
    min_eq_right (show 2*(1-t) ≤ 2*t by linarith)]

private noncomputable def edgeArc (d : G.Dart) (t : unitInterval) : GraphRealization G := by
  refine ⟨edgeCoords d t.1, Or.inr ?_⟩
  rcases le_total t.1 (1/2) with ht | ht
  · exact ⟨d.fst, dEdge d, 1-2*t.1, 2*t.1, by simp [Dart.edge],
      by linarith, by linarith [t.2.1], by ring, edgeCoords_left d ht⟩
  · exact ⟨d.snd, dEdge d, 2*t.1-1, 2*(1-t.1), by simp [Dart.edge],
      by linarith, by linarith [t.2.2], by ring, edgeCoords_right d ht⟩

private theorem continuous_edgeArc (d : G.Dart) : Continuous (edgeArc d) := by
  classical
  apply Continuous.subtype_mk
  apply continuous_pi
  intro k
  rcases k with v | e <;> simp only [edgeCoords] <;> split_ifs <;> fun_prop

private theorem edgeArc_ends (d : G.Dart) :
    edgeArc d 0 = vPoint d.fst ∧ edgeArc d 1 = vPoint d.snd := by
  classical
  constructor <;> apply Subtype.ext <;> funext k <;> rcases k with v | e <;>
    norm_num [edgeArc, edgeCoords, vPoint, graphVertex]

private theorem edgeArc_injective (d : G.Dart) : Function.Injective (edgeArc d) := by
  classical
  have readParam (t : unitInterval) :
      (edgeArc d t).1 (.inl d.fst) - (edgeArc d t).1 (.inl d.snd) = 1-2*t.1 := by
    rcases le_total t.1 (1/2) with ht | ht
    · simp [edgeArc, edgeCoords, d.fst_ne_snd, d.snd_ne_fst,
        max_eq_left (show 0 ≤ 1-2*t.1 by linarith), max_eq_right (show 2*t.1-1 ≤ 0 by linarith)]
    · simp [edgeArc, edgeCoords, d.fst_ne_snd, d.snd_ne_fst,
        max_eq_right (show 1-2*t.1 ≤ 0 by linarith), max_eq_left (show 0 ≤ 2*t.1-1 by linarith)]
  intro t u h
  have hh := congrArg (fun z : GraphRealization G => z.1 (.inl d.fst) - z.1 (.inl d.snd)) h
  change (edgeArc d t).1 (.inl d.fst) - (edgeArc d t).1 (.inl d.snd) =
    (edgeArc d u).1 (.inl d.fst) - (edgeArc d u).1 (.inl d.snd) at hh
  rw [readParam, readParam] at hh
  exact Subtype.ext (by linarith)

private theorem endpoint_of_different_edge {d e : G.Dart} (hne : d.edge ≠ e.edge)
    {t u : unitInterval} (heq : edgeArc d t = edgeArc e u) : t = 0 ∨ t = 1 := by
  classical
  have hde : dEdge d ≠ dEdge e := fun h => hne (congrArg Subtype.val h)
  have h := congrArg (fun z : GraphRealization G => z.1 (.inr (dEdge d))) heq
  have hz : min (2*t.1) (2*(1-t.1)) = 0 := by simpa [edgeArc, edgeCoords, hde] using h
  rcases le_total (2*t.1) (2*(1-t.1)) with hh | hh
  · rw [min_eq_left hh] at hz
    exact Or.inl (Subtype.ext (show t.1 = 0 by linarith))
  · rw [min_eq_right hh] at hz
    exact Or.inr (Subtype.ext (show t.1 = 1 by linarith))

/-- Recover the parametrized half of an edge from a flag of a boundary face. -/
private theorem mem_range_edgeArc {d : G.Dart} {v : V} {a b : ℝ}
    {x : GraphRealization G} (hv : v ∈ d.edge) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (hx : x.1 = graphSegment v (dEdge d) a b) : x ∈ Set.range (edgeArc d) := by
  change v ∈ s(d.fst, d.snd) at hv
  rcases Sym2.mem_iff.mp hv with hf | hs
  · let t : unitInterval := ⟨b/2, by linarith, by linarith⟩
    refine ⟨t, Subtype.ext ?_⟩
    change edgeCoords d (b/2) = x.1
    rw [edgeCoords_left d (show b/2 ≤ 1/2 by linarith), hx, hf,
      show 1-2*(b/2)=a by linarith, show 2*(b/2)=b by ring]
  · let t : unitInterval := ⟨1-b/2, by linarith, by linarith⟩
    refine ⟨t, Subtype.ext ?_⟩
    change edgeCoords d (1-b/2) = x.1
    rw [edgeCoords_right d (show 1/2 ≤ 1-b/2 by linarith), hx, hs,
      show 2*(1-b/2)-1=a by linarith, show 2*(1-(1-b/2))=b by ring]

private theorem vPoint_injective
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] : Function.Injective (vPoint (G := G)) := by
  classical
  intro v w h
  by_contra hn
  have hh := congrArg (fun z : GraphRealization G => z.1 (.inl v)) h
  simp [vPoint, graphVertex, hn] at hh

/-- Every embedded facial trace is a simple closed curve in the finite cyclic
arc presentation, for an arbitrary topological embedding of the labeled graph. -/
theorem isArcPolygon_faceTrace {Y : Type*} [TopologicalSpace Y] (hG : ThreeVertexConnected G)
    (S : SphericalRotationSystem G) (i : GraphRealization G → Y) (hi : Topology.IsEmbedding i)
    (f : S.rotation.Face) : IsArcPolygon (i '' faceTrace hG S.rotation f) := by
  classical
  obtain ⟨a⟩ := boundaryDart_nonempty S.rotation f
  let p := faceBoundaryWalk S.rotation f a
  have hp : p.IsCycle := faceBoundaryWalk_isCycle_of_threeVertexConnected hG S f a
  let D := cycleDart p
  have hrange : Set.range (fun j => (D j).edge) = boundaryEdges S.rotation f :=
    (cycleDart_edge_range p).trans (faceBoundaryWalk_edgeSet_eq S.rotation f a)
  have horbit (j : Fin p.length) : S.rotation.faceOfDart (D j) = f := by
    apply (mem_faceBoundaryWalk_darts_iff S.rotation f a (D j)).mp
    have hindex : j.val < p.darts.length := by simp
    have hj : p.darts[j.val]'hindex = D j := p.darts_getElem_eq_getVert j.val (by simp)
    rw [← hj]
    exact List.getElem_mem _
  have hd : Function.Injective (fun j => (D j).edge) := by
    intro j k h
    have he : (⟨D j, horbit j⟩ : S.rotation.BoundaryDart f) = ⟨D k, horbit k⟩ :=
      boundaryDart_edge_injective_of_threeVertexConnected hG S f h
    exact cycleDart_fst_injective hp (congrArg (fun q : S.rotation.BoundaryDart f => q.1.fst) he)
  refine ⟨p.length, hp.three_le_length, fun j => i (vPoint (D j).fst),
    fun j t => i (edgeArc (D j) t), hi.injective.comp (vPoint_injective.comp (cycleDart_fst_injective hp)),
    ?_, ?_, ?_⟩
  · intro j
    refine ⟨hi.continuous.comp (continuous_edgeArc _), hi.injective.comp (edgeArc_injective _),
      congrArg i (edgeArc_ends _).1, ?_⟩
    change i (edgeArc (D j) 1) = i (vPoint (D (finRotate p.length j)).fst)
    rw [(edgeArc_ends (D j)).2]
    exact congrArg (fun v => i (vPoint v)) (cycleDart_next hp j).symm
  · intro j k hjk t u he
    have hne : (D j).edge ≠ (D k).edge := fun hh => hjk (hd hh)
    exact ⟨endpoint_of_different_edge hne (hi.injective he),
      endpoint_of_different_edge hne.symm (hi.injective he).symm⟩
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨v, e, b, c, hv, he, hb, hc, hbc, hx'⟩ := (graphInclusion_mem_closedFace_iff hG S.rotation f x).mp hx
      have he' : e.1 ∈ Set.range (fun j => (D j).edge) := by rwa [hrange]
      obtain ⟨j, hj⟩ := he'
      have heq : e = dEdge (D j) := Subtype.ext hj.symm
      have hxmem := mem_range_edgeArc (d := D j) (x := x) (hj.symm ▸ hv) hb hc hbc (heq ▸ hx')
      obtain ⟨t, hxt⟩ := hxmem
      exact Set.mem_iUnion.mpr ⟨j, t, congrArg i hxt⟩
    · intro h
      obtain ⟨j, t, rfl⟩ := Set.mem_iUnion.mp h
      refine ⟨edgeArc (D j) t, ?_, rfl⟩
      have he : (D j).edge ∈ boundaryEdges S.rotation f := hrange ▸
        (show (D j).edge ∈ Set.range (fun k => (D k).edge) from ⟨j, rfl⟩)
      apply (graphInclusion_mem_closedFace_iff hG S.rotation f _).mpr
      rcases le_total t.1 (1/2) with ht | ht
      · exact ⟨(D j).fst, dEdge (D j), 1-2*t.1, 2*t.1, by simp [Dart.edge],
          he, by linarith, by linarith [t.2.1], by ring, edgeCoords_left _ ht⟩
      · exact ⟨(D j).snd, dEdge (D j), 2*t.1-1, 2*(1-t.1), by simp [Dart.edge],
          he, by linarith, by linarith [t.2.2], by ring, edgeCoords_right _ ht⟩

/-- A genuine nonempty component of the complement, as a subset of the sphere. -/
def ComplementRegion (A : Set StandardSphere) :=
  {U : Set StandardSphere // ∃ y ∈ Aᶜ, U = connectedComponentIn Aᶜ y}

/-- One of the two open disks in the sphere form of Jordan–Schönflies. -/
structure JordanDiskSide (K : Set StandardSphere) where
  inside : Set StandardSphere
  isOpen_inside : IsOpen inside
  connected_inside : IsConnected inside
  closure_inside : closure inside = inside ∪ K
  disk : ClosedDisk ≃ₜ ↥(closure inside)
  rim : diskRim disk = K

/-- Unlabeled sides of a single Jordan curve. The data refer only to the curve,
with no choice of a face of the graph or of an empty side. -/
structure JordanDiskPair (K : Set StandardSphere) where
  side₁ : JordanDiskSide K
  side₂ : JordanDiskSide K
  disjoint : Disjoint side₁.inside side₂.inside
  complementary : side₁.inside ∪ side₂.inside = Kᶜ

private theorem empty_side_is_component {K A : Set StandardSphere} (d : JordanDiskSide K)
    (hKA : K ⊆ A) (havoid : Disjoint d.inside A) :
    ∃ y ∈ Aᶜ, d.inside = connectedComponentIn Aᶜ y := by
  classical
  obtain ⟨y, hy⟩ := d.connected_inside.nonempty
  have hsub : d.inside ⊆ Aᶜ := fun _ h => fun ha => Set.disjoint_left.mp havoid h ha
  have hc : connectedComponentIn Aᶜ y ⊆ Aᶜ := connectedComponentIn_subset _ _
  have hcover : connectedComponentIn Aᶜ y ⊆ d.inside ∪ (closure d.inside)ᶜ := by
    intro x hx
    by_cases h : x ∈ d.inside
    · exact Or.inl h
    · right
      intro hcl
      rw [d.closure_inside] at hcl
      rcases hcl with hu | hk
      · exact h hu
      · exact hc hx (hKA hk)
  have hdis : Disjoint d.inside (closure d.inside)ᶜ :=
    Set.disjoint_left.mpr fun _ hx hn => hn (subset_closure hx)
  have hh := IsPreconnected.subset_or_subset d.isOpen_inside isClosed_closure.isOpen_compl
    hdis hcover (isPreconnected_connectedComponentIn : IsPreconnected (connectedComponentIn Aᶜ y))
  refine ⟨y, hsub hy, Set.Subset.antisymm
    (d.connected_inside.isPreconnected.subset_connectedComponentIn hy hsub) ?_⟩
  rcases hh with h | h
  · exact h
  · exact (h (mem_connectedComponentIn (hsub hy)) (subset_closure hy)).elim

/-- For any embedding, all graph points off a facial trace are on one side of
its Jordan curve. The other side is a component of the full graph complement. -/
theorem exists_empty_face_side (hG : ThreeVertexConnected G) (S : SphericalRotationSystem G)
    (i : GraphRealization G → StandardSphere) (hi : Topology.IsEmbedding i)
    (f : S.rotation.Face) (J : JordanDiskPair (i '' faceTrace hG S.rotation f)) :
    ∃ d : JordanDiskSide (i '' faceTrace hG S.rotation f),
      (d = J.side₁ ∨ d = J.side₂) ∧ Disjoint d.inside (Set.range i) ∧
      ∃ y ∈ (Set.range i)ᶜ, d.inside = connectedComponentIn (Set.range i)ᶜ y := by
  let B := faceTrace hG S.rotation f
  have hrest : IsPreconnected (i '' Bᶜ) :=
    ((isPathConnected_compl_faceTrace hG S f).image hi.continuous).isConnected.isPreconnected
  have hcover : i '' Bᶜ ⊆ J.side₁.inside ∪ J.side₂.inside := by
    rw [J.complementary]
    rintro y ⟨z, hz, rfl⟩ ⟨w, hw, he⟩
    exact hz (hi.injective he ▸ hw)
  have hK : i '' B ⊆ Set.range i := by
    rintro y ⟨z, _, rfl⟩
    exact ⟨z, rfl⟩
  have hchoose : ∀ {d o : JordanDiskSide (i '' B)}, Disjoint d.inside o.inside →
      d.inside ⊆ (i '' B)ᶜ → i '' Bᶜ ⊆ o.inside → Disjoint d.inside (Set.range i) := by
    intro d o hdo hd ho
    apply Set.disjoint_left.mpr
    rintro _ hy ⟨z, rfl⟩
    by_cases hz : z ∈ B
    · exact hd hy ⟨z, hz, rfl⟩
    · exact Set.disjoint_left.mp hdo hy (ho ⟨z, hz, rfl⟩)
  have t₁ : J.side₁.inside ⊆ (i '' B)ᶜ := fun x hx => J.complementary ▸
    (show x ∈ J.side₁.inside ∪ J.side₂.inside from Or.inl hx)
  have t₂ : J.side₂.inside ⊆ (i '' B)ᶜ := fun x hx => J.complementary ▸
    (show x ∈ J.side₁.inside ∪ J.side₂.inside from Or.inr hx)
  rcases IsPreconnected.subset_or_subset J.side₁.isOpen_inside J.side₂.isOpen_inside
      J.disjoint hcover hrest with h | h
  · have ha := hchoose (d := J.side₂) (o := J.side₁) J.disjoint.symm t₂ h
    exact ⟨J.side₂, Or.inr rfl, ha, empty_side_is_component J.side₂ hK ha⟩
  · have ha := hchoose (d := J.side₁) (o := J.side₂) J.disjoint t₁ h
    exact ⟨J.side₁, Or.inl rfl, ha, empty_side_is_component J.side₁ hK ha⟩

private theorem faceTrace_injective (hG : ThreeVertexConnected G) (S : SphericalRotationSystem G) :
    Function.Injective (faceTrace hG S.rotation) := by
  intro f g hfg
  apply boundaryEdges_injective_of_threeVertexConnected hG S
  have hsub : ∀ {f g : S.rotation.Face}, faceTrace hG S.rotation f ⊆ faceTrace hG S.rotation g →
      boundaryEdges S.rotation f ⊆ boundaryEdges S.rotation g := by
    rintro f g hf edge ⟨d, rfl⟩
    let e : G.edgeSet := ⟨d.1.edge, d.1.edge_mem⟩
    have hv : d.1.fst ∈ e.1 := by simp [e, Dart.edge]
    exact edge_mem_of_half_mem hG S.rotation g hv (t := 1) (by norm_num)
      (hf (half_mem_of_boundary_edge hG S.rotation f hv (edge_mem_boundaryEdges S.rotation f d) 1))
  exact Set.Subset.antisymm (hsub hfg.le) (hsub hfg.ge)

private theorem region_eq_of_mem {A : Set StandardSphere} {P Q : ComplementRegion A}
    {y : StandardSphere} (hp : y ∈ P.1) (hq : y ∈ Q.1) : P = Q := by
  obtain ⟨p, _, hp'⟩ := P.2
  obtain ⟨q, _, hq'⟩ := Q.2
  rw [hp'] at hp
  rw [hq'] at hq
  exact Subtype.ext (hp'.trans ((connectedComponentIn_eq hp).trans
    ((connectedComponentIn_eq hq).symm.trans hq'.symm)))

/-- A numerical input about an actual embedded graph. The count refers to
topological components of its complement. Finiteness is explicit because
Nat.card assigns zero to infinite types. -/
def SatisfiesRegionEulerBound (i : GraphRealization G → StandardSphere) : Prop :=
  Finite (ComplementRegion (Set.range i)) ∧
    G.support.ncard + Nat.card (ComplementRegion (Set.range i)) ≤ Nat.card G.edgeSet + 2

/-- The faces of one spherical rotation are in bijection with the actual
complementary regions. Each assigned disk has the labeled trace as its rim. -/
theorem exists_face_region_equiv (hG : ThreeVertexConnected G)
    (S : SphericalRotationSystem G) (i : GraphRealization G → StandardSphere)
    (hi : Topology.IsEmbedding i) (hJ : ∀ f, Nonempty (JordanDiskPair (i '' faceTrace hG S.rotation f)))
    (hEuler : SatisfiesRegionEulerBound i) :
    ∃ (C : S.rotation.Face ≃ ComplementRegion (Set.range i))
      (d : ∀ f, JordanDiskSide (i '' faceTrace hG S.rotation f)), ∀ f,
        (C f).1 = (d f).inside ∧
        closure (d f).inside ∩ Set.range i = i '' faceTrace hG S.rotation f := by
  classical
  let K := fun f => i '' faceTrace hG S.rotation f
  let J := fun f => Classical.choice (hJ f)
  have hside := fun f => exists_empty_face_side hG S i hi f (J f)
  let d : ∀ f, JordanDiskSide (K f) := fun f => Classical.choose (hside f)
  have ha (f) : Disjoint (d f).inside (Set.range i) := (Classical.choose_spec (hside f)).2.1
  let C : S.rotation.Face → ComplementRegion (Set.range i) := fun f =>
    ⟨(d f).inside, (Classical.choose_spec (hside f)).2.2⟩
  have hk (f) : K f ⊆ Set.range i := by
    rintro _ ⟨z, _, hz⟩
    exact ⟨z, hz⟩
  have hrecover (f) : closure (d f).inside ∩ Set.range i = K f := by
    rw [(d f).closure_inside]
    ext y
    constructor
    · rintro ⟨hy | hy, hyi⟩
      · exact (Set.disjoint_left.mp (ha f) hy hyi).elim
      · exact hy
    · exact fun hy => ⟨Or.inr hy, hk f hy⟩
  have hinj : Function.Injective C := by
    intro f g hh
    have hinside : (d f).inside = (d g).inside := congrArg Subtype.val hh
    have hK : K f = K g := (hrecover f).symm.trans
      ((congrArg (fun s : Set StandardSphere => closure s ∩ Set.range i) hinside).trans (hrecover g))
    apply faceTrace_injective hG S
    ext z
    have hmem : i z ∈ K f ↔ i z ∈ K g := Set.ext_iff.mp hK (i z)
    constructor
    · intro hz
      obtain ⟨w, hw, he⟩ := hmem.mp ⟨z, hz, rfl⟩
      exact hi.injective he ▸ hw
    · intro hz
      obtain ⟨w, hw, he⟩ := hmem.mpr ⟨z, hz, rfl⟩
      exact hi.injective he ▸ hw
  letI : Finite (ComplementRegion (Set.range i)) := hEuler.1
  letI := Fintype.ofFinite (ComplementRegion (Set.range i))
  have hsurj : Function.Surjective C := by
    by_contra hn
    have hlt := Fintype.card_lt_of_injective_not_surjective C hinj hn
    simp only [Fintype.card_eq_nat_card] at hlt
    have hcomb : Nat.card G.edgeSet + 2 = G.support.ncard + Nat.card S.rotation.Face := by
      simpa only [SimpleGraph.edgeFinset_card, Fintype.card_eq_nat_card, RotationSystem.faceCard]
        using S.euler_edgeFinset
    have hbound := hEuler.2
    omega
  exact ⟨Equiv.ofBijective C ⟨hinj, hsurj⟩, d, fun f => ⟨rfl, hrecover f⟩⟩

/-- The empty-side construction and the geometric Euler upper bound imply the
full face cover and all boundary overlaps required by the relative realization. -/
theorem exists_sphere_realization_of_jordan_euler (hG : ThreeVertexConnected G)
    (S : SphericalRotationSystem G) (i : GraphRealization G → StandardSphere)
    (hi : Topology.IsEmbedding i) (hJ : ∀ f, Nonempty (JordanDiskPair (i '' faceTrace hG S.rotation f)))
    (hEuler : SatisfiesRegionEulerBound i) :
    ∃ Φ : IncidenceRealization S.rotation ≃ₜ StandardSphere,
      ∀ z, Φ (graphInclusion hG S.rotation z) = i z := by
  classical
  obtain ⟨C, d, hside⟩ := exists_face_region_equiv hG S i hi hJ hEuler
  apply exists_sphere_realization_of_faceDisks hG S i hi
    (fun f => closure (d f).inside) (fun f => (d f).disk) (fun f => (d f).rim.symm)
  · intro y
    by_cases hy : y ∈ Set.range i
    · obtain ⟨z, rfl⟩ := hy
      obtain ⟨f, hf⟩ := exists_mem_closedFace S.rotation (graphInclusion hG S.rotation z)
      refine ⟨f, ?_⟩
      rw [(d f).closure_inside]
      exact Or.inr ⟨z, hf, rfl⟩
    · let P : ComplementRegion (Set.range i) :=
        ⟨connectedComponentIn (Set.range i)ᶜ y, y, hy, rfl⟩
      obtain ⟨f, hf⟩ := C.surjective P
      have hym : y ∈ P.1 := mem_connectedComponentIn hy
      have hyf : y ∈ (C f).1 := hf.symm ▸ hym
      have hiSide : y ∈ (d f).inside := by rwa [← (hside f).1]
      exact ⟨f, subset_closure hiSide⟩
  · intro f g hfg y hf hg
    have hy : y ∈ Set.range i := by
      by_contra hn
      have hpart (t) (ht : y ∈ closure (d t).inside) : y ∈ (C t).1 := by
        rw [(d t).closure_inside] at ht
        rw [(hside t).1]
        rcases ht with hi | ⟨z, _, hz⟩
        · exact hi
        · exact (hn ⟨z, hz⟩).elim
      exact hfg (C.injective (region_eq_of_mem (hpart f hf) (hpart g hg)))
    rw [(d f).rim, (d g).rim]
    rw [← (hside f).2, ← (hside g).2]
    exact ⟨⟨hf, hy⟩, ⟨hg, hy⟩⟩

/-- A common combinatorial spherical rotation suffices for both embeddings. -/
theorem whitney_sphere_of_jordan_euler (hG : ThreeVertexConnected G) (S : SphericalRotationSystem G)
    (i j : GraphRealization G → StandardSphere) (hi : Topology.IsEmbedding i) (hj : Topology.IsEmbedding j)
    (Ji : ∀ f, Nonempty (JordanDiskPair (i '' faceTrace hG S.rotation f)))
    (Jj : ∀ f, Nonempty (JordanDiskPair (j '' faceTrace hG S.rotation f)))
    (Ei : SatisfiesRegionEulerBound i) (Ej : SatisfiesRegionEulerBound j) :
    ∃ H : StandardSphere ≃ₜ StandardSphere, ∀ z, H (i z) = j z := by
  obtain ⟨Pi, hPi⟩ := exists_sphere_realization_of_jordan_euler hG S i hi Ji Ei
  obtain ⟨Pj, hPj⟩ := exists_sphere_realization_of_jordan_euler hG S j hj Jj Ej
  refine ⟨Pi.symm.trans Pj, fun z => ?_⟩
  change Pj (Pi.symm (i z)) = j z
  rw [← hPi z, Pi.symm_apply_apply, hPj z]

/-- This conditional form uses disk pairs for arc polygons and an Euler bound for
complementary regions. The later gluing argument avoids the region bound. -/
theorem whitney_sphere_of_schoenflies_euler (hG : ThreeVertexConnected G) (S : SphericalRotationSystem G)
    (sch : ∀ K : Set StandardSphere, IsArcPolygon K → Nonempty (JordanDiskPair K))
    (euler : ∀ k : GraphRealization G → StandardSphere,
      Topology.IsEmbedding k → SatisfiesRegionEulerBound k)
    (i j : GraphRealization G → StandardSphere) (hi : Topology.IsEmbedding i)
    (hj : Topology.IsEmbedding j) :
    ∃ H : StandardSphere ≃ₜ StandardSphere, ∀ z, H (i z) = j z :=
  whitney_sphere_of_jordan_euler hG S i j hi hj
    (fun f => sch _ (isArcPolygon_faceTrace hG S i hi f))
    (fun f => sch _ (isArcPolygon_faceTrace hG S j hj f)) (euler i hi) (euler j hj)

/-- The geometric trace of a set of undirected edges, including their endpoints. -/
def edgeTrace (E : Set (Sym2 V)) : Set (GraphRealization G) :=
  {z | ∃ (v : V) (e : G.edgeSet) (a b : ℝ), v ∈ e.1 ∧ e.1 ∈ E ∧
    0 ≤ a ∧ 0 ≤ b ∧ a+b=1 ∧ z.1 = graphSegment v e a b}

theorem faceTrace_eq_edgeTrace (hG : ThreeVertexConnected G) (R : RotationSystem G)
    (f : R.Face) : faceTrace hG R f = edgeTrace (boundaryEdges R f) := by
  ext z
  exact graphInclusion_mem_closedFace_iff hG R f z

/-- The forward topological Tutte implication uses no geometric Euler count.
The closure of the certified complement region meets the graph exactly in the cycle. -/
theorem exists_region_of_peripheralWalk (hG : ThreeVertexConnected G) (S : SphericalRotationSystem G)
    {v : V} (p : G.Walk v v) (hp : IsPeripheralWalk G p)
    (i : GraphRealization G → StandardSphere) (hi : Topology.IsEmbedding i)
    (sch : ∀ K : Set StandardSphere, IsArcPolygon K → Nonempty (JordanDiskPair K)) :
    ∃ U : ComplementRegion (Set.range i),
      IsOpen U.1 ∧ closure U.1 ∩ Set.range i = i '' edgeTrace (G := G) p.edgeSet ∧
      ∃ e : ClosedDisk ≃ₜ ↥(closure U.1), diskRim e = i '' edgeTrace (G := G) p.edgeSet := by
  obtain ⟨f, hf⟩ := exists_face_of_isPeripheralWalk hG S p hp
  have htrace : faceTrace hG S.rotation f = edgeTrace (G := G) p.edgeSet := by
    rw [faceTrace_eq_edgeTrace, hf]
  obtain ⟨J⟩ := sch _ (isArcPolygon_faceTrace hG S i hi f)
  obtain ⟨d, _, hdis, hc⟩ := exists_empty_face_side hG S i hi f J
  refine ⟨⟨d.inside, hc⟩, d.isOpen_inside, ?_, ⟨d.disk, d.rim.trans (congrArg (Set.image i) htrace)⟩⟩
  change closure d.inside ∩ Set.range i = _
  rw [← htrace, d.closure_inside]
  ext x
  constructor
  · rintro ⟨h | h, hr⟩
    · exact (Set.disjoint_left.mp hdis h hr).elim
    · exact h
  · rintro ⟨z, hz, rfl⟩
    exact ⟨Or.inr ⟨z, hz, rfl⟩, ⟨z, rfl⟩⟩

private theorem edgeTrace_injOn
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] :
    Set.InjOn (edgeTrace (G := G)) {E | E ⊆ G.edgeSet} := by
  classical
  have sub {A B : Set (Sym2 V)} (hA : A ⊆ G.edgeSet)
      (h : edgeTrace (G := G) A ⊆ edgeTrace B) : A ⊆ B := by
    intro q hq
    let e : G.edgeSet := ⟨q, hA hq⟩
    let d := GraphFormalization.SimpleGraph.dartOfEdge G e
    have hd : d.edge = e.1 := GraphFormalization.SimpleGraph.dartOfEdge_edge G e
    have hv : d.fst ∈ e.1 := by rw [← hd]; simp [Dart.edge]
    have hm : half d.fst e hv 1 ∈ edgeTrace A :=
      ⟨d.fst, e, 0, 1, hv, hq, le_rfl, zero_le_one, by norm_num, by
        change graphSegment d.fst e (1-(1 : ℝ)) 1 = _
        rw [sub_self]⟩
    obtain ⟨w, e', a, b, _, hB, _, _, _, hh⟩ := h hm
    have he : e = e' := by
      by_contra hn
      have heq := congrFun hh (.inr e)
      norm_num [half, graphSegment, hn] at heq
    change e.1 ∈ B
    rw [he]
    exact hB
  intro A hA B hB heq
  exact Set.Subset.antisymm (sub hA heq.le) (sub hB heq.ge)

end FaceRealization

end GraphFormalization.Whitney.FaceOrbit

namespace GraphFormalization.Whitney.FaceOrbit.FaceRealization

open _root_.SimpleGraph

/-- Each entry lies in the complement and is connected. Entries cover the complement. -/
structure RegionCover (A : Set StandardSphere) (L : List (Set StandardSphere)) : Prop where
  piece : ∀ U ∈ L, IsConnected U ∧ U ⊆ Aᶜ
  covers : ∀ x ∈ Aᶜ, ∃ U ∈ L, x ∈ U

namespace RegionCover

/-- The initial cycle supplies a two-entry cover. -/
theorem ofJordan {K : Set StandardSphere} (J : JordanDiskPair K) :
    RegionCover K [J.side₁.inside, J.side₂.inside] := by
  constructor
  · intro U hU
    rw [← J.complementary]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
    rcases hU with rfl | rfl
    · exact ⟨J.side₁.connected_inside, fun _ hx => Or.inl hx⟩
    · exact ⟨J.side₂.connected_inside, fun _ hx => Or.inr hx⟩
  · intro x hx
    rw [← J.complementary] at hx
    rcases hx with hx | hx
    · exact ⟨J.side₁.inside, by simp, hx⟩
    · exact ⟨J.side₂.inside, by simp, hx⟩

/-- Add a trace E. Only the entry U is cut, and its remainder is covered
by the two connected pieces P and Q. E may include endpoints already in A. -/
theorem split {A E U P Q : Set StandardSphere} {before after : List (Set StandardSphere)}
    (C : RegionCover A (before ++ (U :: after)))
    (avoid : ∀ W ∈ before ++ after, Disjoint W E)
    (parts : P ∪ Q = U \ E) (hp : IsConnected P) (hq : IsConnected Q) :
    RegionCover (A ∪ E) (before ++ (P :: Q :: after)) := by
  have hold : U ⊆ Aᶜ := (C.piece U (by simp)).2
  have hnew : P ∪ Q ⊆ (A ∪ E)ᶜ := by
    intro x hx
    rw [parts] at hx
    exact fun h => Or.elim h (hold hx.1) hx.2
  have hkeep (W : Set StandardSphere) (hw : W ∈ before ++ after) :
      IsConnected W ∧ W ⊆ (A ∪ E)ᶜ := by
    have hw' : W ∈ before ++ (U :: after) := by
      rcases List.mem_append.mp hw with h | h <;> simp [h]
    obtain ⟨hc, hs⟩ := C.piece W hw'
    exact ⟨hc, fun _ hx h => Or.elim h (hs hx) (Set.disjoint_left.mp (avoid W hw) hx)⟩
  constructor
  · intro W hw
    simp only [List.mem_append, List.mem_cons] at hw
    rcases hw with h | rfl | rfl | h
    · exact hkeep W (List.mem_append.mpr (Or.inl h))
    · exact ⟨hp, fun _ hx => hnew (Or.inl hx)⟩
    · exact ⟨hq, fun _ hx => hnew (Or.inr hx)⟩
    · exact hkeep W (List.mem_append.mpr (Or.inr h))
  · intro x hx
    obtain ⟨W, hw, hxW⟩ := C.covers x (fun ha => hx (Or.inl ha))
    simp only [List.mem_append, List.mem_cons] at hw
    rcases hw with h | rfl | h
    · exact ⟨W, by simp [h], hxW⟩
    · have hx' : x ∈ P ∪ Q := by
        rw [parts]
        exact ⟨hxW, fun he => hx (Or.inr he)⟩
      rcases hx' with h | h
      · exact ⟨P, by simp, h⟩
      · exact ⟨Q, by simp, h⟩
    · exact ⟨W, by simp [h], hxW⟩

/-- A finite connected cover bounds the number of actual complement components. -/
theorem regionCount {A : Set StandardSphere} {L : List (Set StandardSphere)}
    (C : RegionCover A L) :
    Finite (ComplementRegion A) ∧ Nat.card (ComplementRegion A) ≤ L.length := by
  classical
  have good (k : Fin L.length) := C.piece (L.get k) (List.get_mem L k)
  let point (k : Fin L.length) := Classical.choose (good k).1.nonempty
  have hpoint (k : Fin L.length) : point k ∈ L.get k :=
    Classical.choose_spec (good k).1.nonempty
  let region (k : Fin L.length) : ComplementRegion A :=
    ⟨connectedComponentIn Aᶜ (point k), point k, (good k).2 (hpoint k), rfl⟩
  have surj : Function.Surjective region := by
    intro R
    obtain ⟨x, hx, hR⟩ := R.2
    obtain ⟨U, hU, hmem⟩ := C.covers x hx
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hU
    have hk : x ∈ connectedComponentIn Aᶜ (point k) :=
      (good k).1.isPreconnected.subset_connectedComponentIn (hpoint k) (good k).2 hmem
    exact ⟨k, Subtype.ext ((connectedComponentIn_eq hk).trans hR.symm)⟩
  letI : Finite (ComplementRegion A) := Finite.of_surjective region surj
  letI := Fintype.ofFinite (ComplementRegion A)
  exact ⟨inferInstance, by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using
      (Fintype.card_le_of_surjective region surj)⟩

end RegionCover

/-- A record of geometric cuts starting from a single Jordan curve. -/
inductive JordanCutSequence : Set StandardSphere → List (Set StandardSphere) → ℕ → Prop where
  | start {K} (J : JordanDiskPair K) :
      JordanCutSequence K [J.side₁.inside, J.side₂.inside] 0
  | cut {A E U P Q before after n}
      (prev : JordanCutSequence A (before ++ (U :: after)) n)
      (avoid : ∀ W ∈ before ++ after, Disjoint W E)
      (parts : P ∪ Q = U \ E) (hp : IsConnected P) (hq : IsConnected Q) :
      JordanCutSequence (A ∪ E) (before ++ (P :: Q :: after)) (n + 1)

theorem JordanCutSequence.cover_length {A L n} (s : JordanCutSequence A L n) :
    RegionCover A L ∧ L.length = n + 2 := by
  induction s with
  | start J => exact ⟨RegionCover.ofJordan J, rfl⟩
  | cut prev avoid parts hp hq ih =>
    refine ⟨ih.1.split avoid parts hp hq, ?_⟩
    have h := ih.2
    simp only [List.length_append, List.length_cons] at h ⊢
    omega

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The last equality concerns only graph sizes and the number of cuts. -/
def HasEulerCutSequence (i : GraphRealization G → StandardSphere) : Prop :=
  ∃ L n, JordanCutSequence (Set.range i) L n ∧ G.support.ncard + n = Nat.card G.edgeSet

theorem HasEulerCutSequence.eulerBound
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {i : GraphRealization G → StandardSphere}
    (h : HasEulerCutSequence i) : SatisfiesRegionEulerBound i := by
  obtain ⟨L, n, s, he⟩ := h
  obtain ⟨C, hl⟩ := s.cover_length
  obtain ⟨hf, hc⟩ := C.regionCount
  exact ⟨hf, by omega⟩

theorem whitney_sphere_of_schoenflies_cuts (hG : ThreeVertexConnected G)
    (S : SphericalRotationSystem G)
    (sch : ∀ K : Set StandardSphere, IsArcPolygon K → Nonempty (JordanDiskPair K))
    (i j : GraphRealization G → StandardSphere) (hi : Topology.IsEmbedding i)
    (hj : Topology.IsEmbedding j) (ci : HasEulerCutSequence i) (cj : HasEulerCutSequence j) :
    ∃ H : StandardSphere ≃ₜ StandardSphere, ∀ z, H (i z) = j z :=
  whitney_sphere_of_jordan_euler hG S i j hi hj
    (fun f => sch _ (isArcPolygon_faceTrace hG S i hi f))
    (fun f => sch _ (isArcPolygon_faceTrace hG S j hj f))
    ci.eulerBound cj.eulerBound

end GraphFormalization.Whitney.FaceOrbit.FaceRealization

namespace GraphFormalization.Whitney.FaceOrbit.FaceRealization
open _root_.SimpleGraph

private theorem diskCap_preconnected (c : ClosedDisk) (r : ℝ) :
    IsPreconnected {z : ClosedDisk | dist z c < r ∧ ‖z.val‖ < 1} := by
  apply (Topology.IsEmbedding.subtypeVal.isInducing.isPreconnected_image).mp
  have he : Subtype.val '' {z : ClosedDisk | dist z c < r ∧ ‖z.val‖ < 1} =
      Metric.ball c.val r ∩ Metric.ball (0 : ℂ) 1 := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨hw.1, by simpa [Metric.mem_ball] using hw.2⟩
    · intro hz
      have hn : ‖z‖ < 1 := by simpa [Metric.mem_ball] using hz.2
      exact ⟨⟨z, hn.le⟩, ⟨hz.1, hn⟩, rfl⟩
  rw [he]
  exact ((convex_ball c.val r).inter (convex_ball (0 : ℂ) 1)).isPreconnected

/-- In a closed Jordan disk, every boundary point has arbitrarily small ambient
neighborhoods whose intersection with the open side is preconnected. -/
private theorem jordanCap {K : Set StandardSphere} (o : JordanDiskSide K)
    (avoid : Disjoint o.inside K) {x : StandardSphere} (hx : x ∈ closure o.inside)
    {O : Set StandardSphere} (hO : IsOpen O) (hxo : x ∈ O) :
    ∃ W : Set StandardSphere, IsOpen W ∧ x ∈ W ∧ W ⊆ O ∧ IsPreconnected (W ∩ o.inside) := by
  let g : ClosedDisk → StandardSphere := fun z => (o.disk z).val
  have hg : Topology.IsEmbedding g := Topology.IsEmbedding.subtypeVal.comp o.disk.isEmbedding
  let c := o.disk.symm ⟨x, hx⟩
  have hgc : g c = x := congrArg Subtype.val (o.disk.apply_symm_apply ⟨x, hx⟩)
  have hi (z : ClosedDisk) : g z ∈ o.inside ↔ ‖z.val‖ < 1 := by
    constructor
    · intro hz
      apply lt_of_le_of_ne z.property
      intro hn
      apply Set.disjoint_left.mp avoid hz
      rw [← o.rim]
      exact ⟨⟨z.val, hn⟩, rfl⟩
    · intro hn
      have hm : g z ∈ closure o.inside := (o.disk z).property
      rw [o.closure_inside] at hm
      rcases hm with h | h
      · exact h
      · rw [← o.rim] at h
        obtain ⟨u, hu⟩ := h
        have he : circleInDisk u = z := hg.injective hu
        rw [← he] at hn
        exact ((ne_of_lt hn) u.property).elim
  have hc : c ∈ g ⁻¹' O := by
    change g c ∈ O
    rwa [hgc]
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hO.preimage hg.continuous) c hc
  obtain ⟨T, hT, ht⟩ := hg.isInducing.isOpen_iff.mp (show IsOpen (Metric.ball c r) from Metric.isOpen_ball)
  have hmem (z : ClosedDisk) : g z ∈ T ↔ dist z c < r :=
    Set.ext_iff.mp ht z
  refine ⟨T ∩ O, hT.inter hO, ⟨?_, hxo⟩, fun _ h => h.2, ?_⟩
  · rw [← hgc]
    exact (hmem c).2 (by simpa using hr)
  · have himg : g '' {z : ClosedDisk | dist z c < r ∧ ‖z.val‖ < 1} =
        (T ∩ O) ∩ o.inside := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨⟨(hmem z).2 hz.1, hball hz.1⟩, (hi z).2 hz.2⟩
      · rintro ⟨⟨hy, _⟩, hin⟩
        let z := o.disk.symm ⟨y, subset_closure hin⟩
        have he : g z = y := congrArg Subtype.val (o.disk.apply_symm_apply ⟨y, subset_closure hin⟩)
        exact ⟨z, ⟨(hmem z).1 (he.symm ▸ hy), (hi z).1 (he.symm ▸ hin)⟩, he⟩
    rw [← himg]
    exact (diskCap_preconnected c r).image g hg.continuous.continuousOn

/-- Opposite the first empty face, a second empty face fills the whole
local side whenever its rim locally avoids the open opposite disk. -/
private theorem twoSides_neighborhood {K L : Set StandardSphere}
    (o : JordanDiskSide K) (b : JordanDiskSide L) (ho : Disjoint o.inside K)
    (hb : b.inside ⊆ o.inside) {x : StandardSphere} (hx : x ∈ closure b.inside)
    {O : Set StandardSphere} (hO : IsOpen O) (hxo : x ∈ O)
    (havoid : Disjoint (O ∩ o.inside) L) :
    x ∈ interior (o.insideᶜ ∪ closure b.inside) := by
  obtain ⟨W, hw, hxw, hwo, hconn⟩ := jordanCap o ho (closure_mono hb hx) hO hxo
  have cover : W ∩ o.inside ⊆ b.inside ∪ (closure b.inside)ᶜ := by
    intro z hz
    by_cases h : z ∈ b.inside
    · exact Or.inl h
    · right
      rw [b.closure_inside]
      exact fun h' => Or.elim h' h (Set.disjoint_left.mp havoid ⟨hwo hz.1, hz.2⟩)
  have dis : Disjoint b.inside (closure b.inside)ᶜ :=
    Set.disjoint_left.mpr fun _ h hc => hc (subset_closure h)
  have hmeet : (W ∩ b.inside).Nonempty := by
    by_contra hn
    have hsub : b.inside ⊆ Wᶜ := fun z hz hzw => hn ⟨z, hzw, hz⟩
    exact closure_minimal hsub hw.isClosed_compl hx hxw
  obtain ⟨z, hzW, hzb⟩ := hmeet
  have hsub : W ∩ o.inside ⊆ b.inside := by
    rcases IsPreconnected.subset_or_subset b.isOpen_inside isClosed_closure.isOpen_compl
        dis cover hconn with h | h
    · exact h
    · exact (h ⟨hzW, hb hzb⟩ (subset_closure hzb)).elim
  refine interior_maximal ?_ hw hxw
  intro y hy
  by_cases h : y ∈ o.inside
  · exact Or.inr (subset_closure (hsub ⟨hy, h⟩))
  · exact Or.inl h

/-- A Jordan curve whose removal leaves a preconnected remainder of A
has an open side disjoint from A. The other side is recorded as well. -/
private theorem choose_empty_jordan_side {A K : Set StandardSphere}
    (J : JordanDiskPair K) (hrest : IsPreconnected (A \ K)) :
    ∃ d o : JordanDiskSide K, d.inside ∪ o.inside = Kᶜ ∧ Disjoint d.inside A := by
  have cover : A \ K ⊆ J.side₁.inside ∪ J.side₂.inside := by
    rw [J.complementary]
    exact fun _ h => h.2
  have avoid (d o : JordanDiskSide K) (hd : Disjoint d.inside o.inside)
      (hu : d.inside ∪ o.inside = Kᶜ) (h : A \ K ⊆ o.inside) :
      Disjoint d.inside A := by
    apply Set.disjoint_left.mpr
    intro y hy hA
    have hyK : y ∈ Kᶜ := by rw [← hu]; exact Or.inl hy
    exact Set.disjoint_left.mp hd hy (h ⟨hA, hyK⟩)
  rcases IsPreconnected.subset_or_subset J.side₁.isOpen_inside J.side₂.isOpen_inside
      J.disjoint cover hrest with h | h
  · have hu : J.side₂.inside ∪ J.side₁.inside = Kᶜ :=
      (Set.union_comm _ _).trans J.complementary
    exact ⟨J.side₂, J.side₁, hu, avoid J.side₂ J.side₁ J.disjoint.symm hu h⟩
  · exact ⟨J.side₁, J.side₂, J.complementary, avoid J.side₁ J.side₂ J.disjoint J.complementary h⟩

private theorem distinct_rims_disjoint_inside {A K L : Set StandardSphere}
    (a : JordanDiskSide K) (b : JordanDiskSide L) (hK : K ⊆ A) (hL : L ⊆ A)
    (ha : Disjoint a.inside A) (hb : Disjoint b.inside A) (hne : K ≠ L) :
    Disjoint a.inside b.inside := by
  have recover {T : Set StandardSphere} (d : JordanDiskSide T)
      (hT : T ⊆ A) (hd : Disjoint d.inside A) : closure d.inside ∩ A = T := by
    rw [d.closure_inside]
    ext y
    constructor
    · rintro ⟨hy | hy, hA⟩
      · exact (Set.disjoint_left.mp hd hy hA).elim
      · exact hy
    · exact fun h => ⟨Or.inr h, hT h⟩
  apply Set.disjoint_left.mpr
  intro y hya hyb
  let P : ComplementRegion A := ⟨a.inside, empty_side_is_component a hK ha⟩
  let Q : ComplementRegion A := ⟨b.inside, empty_side_is_component b hL hb⟩
  have he : P = Q := region_eq_of_mem (P := P) (Q := Q) (y := y) hya hyb
  have hes : a.inside = b.inside := congrArg Subtype.val he
  exact hne ((recover a hK ha).symm.trans
    ((congrArg (fun T : Set StandardSphere => closure T ∩ A) hes).trans (recover b hL hb)))

/-- Three distinct Jordan curves in A cannot all pass through a point
where A locally lies in the first curve, if each curve leaves a
preconnected remainder. This statement uses no rotation system. -/
theorem no_three_jordan_curves_at_local_arc {A K L M : Set StandardSphere}
    (JK : JordanDiskPair K) (JL : JordanDiskPair L) (JM : JordanDiskPair M)
    (hK : K ⊆ A) (hL : L ⊆ A) (hM : M ⊆ A)
    (hKL : K ≠ L) (hKM : K ≠ M) (hLM : L ≠ M)
    (rK : IsPreconnected (A \ K)) (rL : IsPreconnected (A \ L))
    (rM : IsPreconnected (A \ M)) {x : StandardSphere} (hxL : x ∈ L) (hxM : x ∈ M)
    {N : Set StandardSphere} (hN : IsOpen N) (hxN : x ∈ N) (hloc : N ∩ A ⊆ K) :
    False := by
  obtain ⟨a, o, hu, ha⟩ := choose_empty_jordan_side JK rK
  obtain ⟨b, _, _, hb⟩ := choose_empty_jordan_side JL rL
  obtain ⟨c, _, _, hc⟩ := choose_empty_jordan_side JM rM
  have hab := distinct_rims_disjoint_inside a b hK hL ha hb hKL
  have hac := distinct_rims_disjoint_inside a c hK hM ha hc hKM
  have hbc := distinct_rims_disjoint_inside b c hL hM hb hc hLM
  have ho : Disjoint o.inside K := by
    apply Set.disjoint_left.mpr
    intro y hy
    have h : y ∈ Kᶜ := by rw [← hu]; exact Or.inr hy
    exact h
  have opposite {U : Set StandardSphere} (hU : Disjoint U A) (hsep : Disjoint a.inside U) :
      U ⊆ o.inside := by
    intro y hy
    have h : y ∈ Kᶜ := fun h => Set.disjoint_left.mp hU hy (hK h)
    rw [← hu] at h
    exact h.resolve_left (fun ha' => Set.disjoint_left.mp hsep ha' hy)
  have havoid : Disjoint (N ∩ o.inside) L := by
    apply Set.disjoint_left.mpr
    rintro y ⟨hyN, hyo⟩ hyL
    exact Set.disjoint_left.mp ho hyo (hloc ⟨hyN, hL hyL⟩)
  have hxb : x ∈ closure b.inside := by rw [b.closure_inside]; exact Or.inr hxL
  have hxc : x ∈ closure c.inside := by rw [c.closure_inside]; exact Or.inr hxM
  have hn := twoSides_neighborhood o b ho (opposite hb hab) hxb hN hxN havoid
  obtain ⟨y, hy, hyc⟩ := mem_closure_iff.mp hxc _ isOpen_interior hn
  have hcl : y ∈ closure b.inside :=
    (show y ∈ o.insideᶜ ∪ closure b.inside from interior_subset hy).resolve_left
      (fun h => h (opposite hc hac hyc))
  rw [b.closure_inside] at hcl
  exact hcl.elim (fun hyb => Set.disjoint_left.mp hbc hyb hyc)
    (fun hyL => Set.disjoint_left.mp hc hyc (hL hyL))

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

private theorem puncturedSphere_connected {F : Set StandardSphere}
    (hF : F.Finite) {p : StandardSphere} (hp : p ∈ F) : IsConnected Fᶜ := by
  let e := stereographic' 2 p
  let A := e '' (F \ {p})
  have hsmall : (F \ {p}).Finite := hF.subset (fun _ h => h.1)
  have ha : A.Finite := hsmall.image _
  have hr : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank' ℝ (EuclideanSpace ℝ (Fin 2))]
    norm_num
  have hc := ha.countable.isConnected_compl_of_one_lt_rank hr
  have ht (y : EuclideanSpace ℝ (Fin 2)) : y ∈ e.target := by simp [e]
  have hs (x : StandardSphere) : x ∈ e.source ↔ x ≠ p := by simp [e]
  have himg : e.symm '' Aᶜ = Fᶜ := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩ hf
      apply hy
      exact ⟨e.symm y, ⟨hf, (hs _).1 (e.map_target (ht y))⟩, e.right_inv (ht y)⟩
    · intro hx
      have hxp : x ≠ p := fun he => hx (he.symm ▸ hp)
      have hxs := (hs x).2 hxp
      refine ⟨e x, ?_, e.left_inv hxs⟩
      rintro ⟨w, hw, he⟩
      have heq : w = x := e.injOn ((hs w).2 hw.2) hxs he
      exact hx (heq ▸ hw.1)
  rw [← himg]
  exact hc.image _ (e.continuousOn_symm.mono fun y _ => ht y)

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem edge_face_neighborhood (hG : ThreeVertexConnected G) (S : SphericalRotationSystem G)
    {i : GraphRealization G → StandardSphere} (hi : Topology.IsEmbedding i)
    (z : GraphRealization G) (hn : ∀ v, z ≠ vPoint v) :
    ∃ f g : S.rotation.Face, f ≠ g ∧ ∃ O : Set StandardSphere,
      IsOpen O ∧ i z ∈ O ∧ ∀ w, i w ∈ O →
        w ∈ faceTrace hG S.rotation f ∧ w ∈ faceTrace hG S.rotation g := by
  classical
  rcases z.property with ⟨v, hv⟩ | ⟨v, e, a, b, hv, ha, hb, hab, hz⟩
  · exact (hn v (Subtype.ext hv)).elim
  have hpos : 0 < b := by
    apply lt_of_le_of_ne hb
    intro he
    have h1 : a = 1 := by linarith
    apply hn v
    apply Subtype.ext
    change z.val = graphVertex v
    rw [hz]
    funext k
    rcases k with w | q <;> simp [graphSegment, graphVertex, h1, ← he]
  let d := SimpleGraph.dartOfEdge G e
  let f := S.rotation.faceOfDart d
  let g := S.rotation.faceOfDart d.symm
  have hfg : f ≠ g := by
    intro he
    let t : S.rotation.BoundaryDart f := ⟨d, rfl⟩
    let s : S.rotation.BoundaryDart f := ⟨d.symm, he.symm⟩
    have eq : t = s := boundaryDart_edge_injective_of_threeVertexConnected hG S f
      (by simp [t, s])
    exact d.fst_ne_snd (congrArg (fun k : S.rotation.BoundaryDart f => k.val.fst) eq)
  have hef : e.val ∈ boundaryEdges S.rotation f := by
    simpa [d, SimpleGraph.dartOfEdge_edge] using
      (edge_mem_boundaryEdges S.rotation f (⟨d, rfl⟩ : S.rotation.BoundaryDart f))
  have heg : e.val ∈ boundaryEdges S.rotation g := by
    simpa [d, SimpleGraph.dartOfEdge_edge] using
      (edge_mem_boundaryEdges S.rotation g (⟨d.symm, rfl⟩ : S.rotation.BoundaryDart g))
  let B := {w : GraphRealization G | 0 < w.val (.inr e)}
  have hopen : IsOpen B := isOpen_lt continuous_const
    ((continuous_apply (Sum.inr e : GraphCell G)).comp continuous_subtype_val)
  obtain ⟨O, hO, hpre⟩ := hi.isInducing.isOpen_iff.mp hopen
  have mem (w : GraphRealization G) : i w ∈ O ↔ 0 < w.val (.inr e) :=
    Set.ext_iff.mp hpre w
  refine ⟨f, g, hfg, O, hO, (mem z).2 (by simpa [hz, graphSegment] using hpos), ?_⟩
  intro w hw
  have hwpos := (mem w).1 hw
  rcases w.property with ⟨v', he⟩ | ⟨v', q, a', b', hv', ha', hb', hs', he⟩
  · simp [he, graphVertex] at hwpos
  · have heq : e = q := by
      by_contra h
      simp [he, graphSegment, h] at hwpos
    subst q
    exact ⟨(graphInclusion_mem_closedFace_iff hG S.rotation f w).2
      ⟨v', e, a', b', hv', hef, ha', hb', hs', he⟩,
      (graphInclusion_mem_closedFace_iff hG S.rotation g w).2
      ⟨v', e, a', b', hv', heg, ha', hb', hs', he⟩⟩

/-- The empty sides are complementary regions. Their closures cover the sphere
and recover the facial traces on the embedded graph. -/
private theorem exists_covering_face_sides (hG : ThreeVertexConnected G)
    (S : SphericalRotationSystem G) (i : GraphRealization G → StandardSphere)
    (hi : Topology.IsEmbedding i)
    (hJ : ∀ f, Nonempty (JordanDiskPair (i '' faceTrace hG S.rotation f))) :
    ∃ d : ∀ f, JordanDiskSide (i '' faceTrace hG S.rotation f),
      (∀ f, ∃ y ∈ (Set.range i)ᶜ, (d f).inside = connectedComponentIn (Set.range i)ᶜ y) ∧
      (∀ f, closure (d f).inside ∩ Set.range i = i '' faceTrace hG S.rotation f) ∧
      (∀ {f g}, f ≠ g → Disjoint (d f).inside (d g).inside) ∧
      ∀ y, ∃ f, y ∈ closure (d f).inside := by
  classical
  let K := fun f => i '' faceTrace hG S.rotation f
  let J := fun f => Classical.choice (hJ f)
  let d := fun f => Classical.choose (exists_empty_face_side hG S i hi f (J f))
  have spec := fun f => Classical.choose_spec (exists_empty_face_side hG S i hi f (J f))
  have avoid (f) : Disjoint (d f).inside (Set.range i) := (spec f).2.1
  have ksub (f) : K f ⊆ Set.range i := by rintro _ ⟨z, _, rfl⟩; exact ⟨z, rfl⟩
  have recover (f) : closure (d f).inside ∩ Set.range i = K f := by
    rw [(d f).closure_inside]
    ext y
    constructor
    · rintro ⟨h | h, hr⟩
      · exact (Set.disjoint_left.mp (avoid f) h hr).elim
      · exact h
    · exact fun h => ⟨Or.inr h, ksub f h⟩
  have separate {f g} (hne : f ≠ g) : Disjoint (d f).inside (d g).inside := by
    apply Set.disjoint_left.mpr
    intro y hy hz
    let P (t) : ComplementRegion (Set.range i) := ⟨(d t).inside, (spec t).2.2⟩
    have he : P f = P g := region_eq_of_mem (P := P f) (Q := P g) hy hz
    have he' : (d f).inside = (d g).inside := congrArg Subtype.val he
    have hk : K f = K g := (recover f).symm.trans
      ((congrArg (fun s : Set StandardSphere => closure s ∩ Set.range i) he').trans (recover g))
    apply hne
    apply faceTrace_injective hG S
    ext z
    have hm := Set.ext_iff.mp hk (i z)
    constructor
    · intro hz
      obtain ⟨w, hw, he⟩ := hm.mp ⟨z, hz, rfl⟩
      exact hi.injective he ▸ hw
    · intro hz
      obtain ⟨w, hw, he⟩ := hm.mpr ⟨z, hz, rfl⟩
      exact hi.injective he ▸ hw
  let A := ⋃ f, closure (d f).inside
  have hclosed : IsClosed A := isClosed_iUnion_of_finite fun _ => isClosed_closure
  have incl (f) : closure (d f).inside ⊆ A := Set.subset_iUnion (fun g : S.rotation.Face => closure (d g).inside) f
  have kcl (f) : K f ⊆ closure (d f).inside := by
    rw [(d f).closure_inside]
    exact fun _ h => Or.inr h
  have graph (z : GraphRealization G) : i z ∈ A := by
    obtain ⟨f, hf⟩ := exists_mem_closedFace S.rotation (graphInclusion hG S.rotation z)
    exact incl f (kcl f ⟨z, hf, rfl⟩)
  let F := Set.range (fun v : V => i (vPoint v))
  have localEdge (z : GraphRealization G) (hx : i z ∉ F) : i z ∈ interior A := by
    obtain ⟨f, g, hfg, O, hO, hzo, hloc⟩ := edge_face_neighborhood hG S hi z
      (fun v he => hx ⟨v, congrArg i he.symm⟩)
    have hkx : i z ∈ K g := ⟨z, (hloc z hzo).2, rfl⟩
    have work (o : JordanDiskSide (K f))
        (hu : (d f).inside ∪ o.inside = (K f)ᶜ)
        (hd : Disjoint (d f).inside o.inside) : i z ∈ interior A := by
      have ho : Disjoint o.inside (K f) := Set.disjoint_left.mpr fun y hy =>
        (show y ∈ (K f)ᶜ from hu ▸ (show y ∈ (d f).inside ∪ o.inside from Or.inr hy))
      have hgo : (d g).inside ⊆ o.inside := by
        intro y hy
        have h : y ∈ (K f)ᶜ := fun h => Set.disjoint_left.mp (avoid g) hy (ksub f h)
        rw [← hu] at h
        exact h.resolve_left (fun hf => Set.disjoint_left.mp (separate hfg) hf hy)
      have hno : Disjoint (O ∩ o.inside) (K g) := by
        apply Set.disjoint_left.mpr
        rintro _ ⟨hy, ho'⟩ ⟨w, _, rfl⟩
        exact Set.disjoint_left.mp ho ho' ⟨w, (hloc w hy).1, rfl⟩
      have hneigh := twoSides_neighborhood o (d g) ho hgo (kcl g hkx) hO hzo hno
      refine interior_mono (s := o.insideᶜ ∪ closure (d g).inside) ?_ hneigh
      rintro y (hy | hy)
      · by_cases h : y ∈ K f
        · exact incl f (kcl f h)
        · have hmem : y ∈ (d f).inside ∪ o.inside := hu.symm ▸ h
          exact incl f (subset_closure (hmem.resolve_right hy))
      · exact incl g hy
    have chosen : d f = (J f).side₁ ∨ d f = (J f).side₂ := (spec f).1
    rcases chosen with h | h
    · apply work (J f).side₂
      · rw [h]; exact (J f).complementary
      · rw [h]; exact (J f).disjoint
    · apply work (J f).side₁
      · rw [h, Set.union_comm]; exact (J f).complementary
      · rw [h]; exact (J f).disjoint.symm
  have boundary : Fᶜ ⊆ interior A ∪ Aᶜ := by
    intro y hy
    by_cases hm : y ∈ A
    · left
      change y ∈ ⋃ f, closure (d f).inside at hm
      obtain ⟨f, hf⟩ := Set.mem_iUnion.mp hm
      change y ∈ closure (d f).inside at hf
      rw [(d f).closure_inside] at hf
      rcases hf with h | ⟨z, _, rfl⟩
      · exact interior_maximal (fun _ hz => incl f (subset_closure hz)) (d f).isOpen_inside h
      · exact localEdge z hy
    · exact Or.inr hm
  have hv : Nonempty V := Fintype.card_pos_iff.mp (by have := hG.card_ge_four; omega)
  obtain ⟨v⟩ := hv
  have conn := puncturedSphere_connected (F := F) (Set.finite_range _) (p := i (vPoint v)) ⟨v, rfl⟩
  have dis : Disjoint (interior A) Aᶜ :=
    Set.disjoint_left.mpr fun _ hy hn => hn (interior_subset hy)
  have full : ∀ y, y ∈ A := by
    rcases IsPreconnected.subset_or_subset isOpen_interior hclosed.isOpen_compl
        dis boundary conn.isPreconnected with h | h
    · intro y
      by_cases hy : y ∈ F
      · obtain ⟨w, rfl⟩ := hy
        exact graph _
      · exact interior_subset (h hy)
    · obtain ⟨f, _⟩ := exists_mem_closedFace S.rotation (graphInclusion hG S.rotation (vPoint v))
      obtain ⟨y, hy⟩ := (d f).connected_inside.nonempty
      have hout : y ∉ F := by
        rintro ⟨w, rfl⟩
        exact Set.disjoint_left.mp (avoid f) hy ⟨_, rfl⟩
      exact (h hout (incl f (subset_closure hy))).elim
  exact ⟨d, fun f => (spec f).2.2, recover, @separate, fun y => Set.mem_iUnion.mp (full y)⟩

/-- A cycle is peripheral exactly when its trace bounds a complementary region.
The covering by closed face disks supplies the converse without an Euler bound. -/
theorem isPeripheralWalk_iff_exists_region (hG : ThreeVertexConnected G) (S : SphericalRotationSystem G)
    {v : V} (p : G.Walk v v) (hp : p.IsCycle) (i : GraphRealization G → StandardSphere)
    (hi : Topology.IsEmbedding i)
    (sch : ∀ K : Set StandardSphere, IsArcPolygon K → Nonempty (JordanDiskPair K)) :
    IsPeripheralWalk G p ↔ ∃ U : ComplementRegion (Set.range i),
      closure U.1 ∩ Set.range i = i '' edgeTrace (G := G) p.edgeSet := by
  constructor
  · intro h
    obtain ⟨U, _, hu, _⟩ := exists_region_of_peripheralWalk hG S p h i hi sch
    exact ⟨U, hu⟩
  · rintro ⟨U, hU⟩
    obtain ⟨d, region, recover, _, cover⟩ := exists_covering_face_sides hG S i hi
      (fun f => sch _ (isArcPolygon_faceTrace hG S i hi f))
    obtain ⟨y, hy, hcomp⟩ := U.2
    have hyU : y ∈ U.1 := by
      rw [hcomp]
      exact mem_connectedComponentIn hy
    obtain ⟨f, hf⟩ := cover y
    rw [(d f).closure_inside] at hf
    -- A point off the graph cannot lie on the rim of a face disk.
    have hyf : y ∈ (d f).inside := hf.resolve_right (by
      rintro ⟨z, _, hz⟩
      exact hy ⟨z, hz⟩)
    have heq : U = (⟨(d f).inside, region f⟩ : ComplementRegion (Set.range i)) :=
      region_eq_of_mem hyU hyf
    have hu : U.1 = (d f).inside := congrArg Subtype.val heq
    rw [hu, recover f, faceTrace_eq_edgeTrace] at hU
    apply (isPeripheralWalk_iff_exists_face hG S p hp).mpr
    refine ⟨f, edgeTrace_injOn (G := G) ?_ ?_ ?_⟩
    · rintro q ⟨a, rfl⟩
      exact a.1.edge_mem
    · exact p.edges_subset_edgeSet
    · ext z
      have he := Set.ext_iff.mp hU (i z)
      constructor
      · intro hz
        obtain ⟨w, hw, heq⟩ := he.mp ⟨z, hz, rfl⟩
        exact hi.injective heq ▸ hw
      · intro hz
        obtain ⟨w, hw, heq⟩ := he.mpr ⟨z, hz, rfl⟩
        exact hi.injective heq ▸ hw

/-- Gluing the empty sides requires no numerical formula for the regions. -/
theorem exists_sphere_realization_of_jordan (hG : ThreeVertexConnected G)
    (S : SphericalRotationSystem G) (i : GraphRealization G → StandardSphere)
    (hi : Topology.IsEmbedding i)
    (hJ : ∀ f, Nonempty (JordanDiskPair (i '' faceTrace hG S.rotation f))) :
    ∃ Φ : IncidenceRealization S.rotation ≃ₜ StandardSphere,
      ∀ z, Φ (graphInclusion hG S.rotation z) = i z := by
  classical
  obtain ⟨d, _, recover, separate, full⟩ := exists_covering_face_sides hG S i hi hJ
  have ksub (f) : i '' faceTrace hG S.rotation f ⊆ Set.range i := by
    rintro _ ⟨z, _, rfl⟩
    exact ⟨z, rfl⟩
  apply exists_sphere_realization_of_faceDisks hG S i hi
    (fun f => closure (d f).inside) (fun f => (d f).disk) (fun f => (d f).rim.symm)
  · exact full
  · intro f g hfg y hy hz
    rw [(d f).rim, (d g).rim]
    have hgraph : y ∈ Set.range i := by
      by_contra hn
      rw [(d f).closure_inside] at hy
      rw [(d g).closure_inside] at hz
      exact Set.disjoint_left.mp (separate hfg)
        (hy.resolve_right fun h => hn (ksub f h)) (hz.resolve_right fun h => hn (ksub g h))
    exact ⟨(Set.ext_iff.mp (recover f) y).mp ⟨hy, hgraph⟩,
      (Set.ext_iff.mp (recover g) y).mp ⟨hz, hgraph⟩⟩

/-- Each actual face has a pole off its trace. Its stereographic image
satisfies the same arc-polygon conditions in the Euclidean plane. -/
theorem exists_plane_polygon_of_face (hG : ThreeVertexConnected G)
    (S : SphericalRotationSystem G) (i : GraphRealization G → StandardSphere)
    (hi : Topology.IsEmbedding i) (f : S.rotation.Face) :
    ∃ p : StandardSphere, p ∉ i '' faceTrace hG S.rotation f ∧
      IsArcPolygon (stereographic' 2 p '' (i '' faceTrace hG S.rotation f)) := by
  classical
  let K := i '' faceTrace hG S.rotation f
  obtain ⟨z, hz⟩ := (isPathConnected_compl_faceTrace hG S f).isConnected.nonempty
  have hp : i z ∉ K := by
    rintro ⟨w, hw, he⟩
    exact hz (hi.injective he ▸ hw)
  let e := stereographic' 2 (i z)
  have hsub : K ⊆ e.source := by
    intro y hy
    have hne : y ≠ i z := fun he => hp (he ▸ hy)
    simpa [e] using hne
  obtain ⟨n, hn, c, a, hc, ha, hsep, hK⟩ := isArcPolygon_faceTrace hG S i hi f
  have ham (j : Fin n) (t : unitInterval) : a j t ∈ K := by
    change a j t ∈ i '' faceTrace hG S.rotation f
    rw [hK]
    exact Set.mem_iUnion.mpr ⟨j, t, rfl⟩
  have hcm (j : Fin n) : c j ∈ K := (ha j).2.2.1 ▸ ham j 0
  refine ⟨i z, hp, n, hn, fun j => e (c j), fun j t => e (a j t), ?_, ?_, ?_, ?_⟩
  · intro j k h
    exact hc (e.injOn (hsub (hcm j)) (hsub (hcm k)) h)
  · intro j
    refine ⟨continuousOn_univ.mp (e.continuousOn.comp (ha j).1.continuousOn
      (fun t _ => hsub (ham j t))), ?_,
      congrArg e (ha j).2.2.1, congrArg e (ha j).2.2.2⟩
    intro t u h
    exact (ha j).2.1 (e.injOn (hsub (ham j t)) (hsub (ham j u)) h)
  · intro j k hjk t u h
    exact hsep j k hjk t u (e.injOn (hsub (ham j t)) (hsub (ham k u)) h)
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hK] at hx
      obtain ⟨j, t, rfl⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨j, t, rfl⟩
    · intro h
      obtain ⟨j, t, rfl⟩ := Set.mem_iUnion.mp h
      exact ⟨_, ham j t, rfl⟩

theorem whitney_sphere_of_schoenflies (hG : ThreeVertexConnected G) (S : SphericalRotationSystem G)
    (sch : ∀ K : Set StandardSphere, IsArcPolygon K → Nonempty (JordanDiskPair K))
    (i j : GraphRealization G → StandardSphere) (hi : Topology.IsEmbedding i)
    (hj : Topology.IsEmbedding j) :
    ∃ H : StandardSphere ≃ₜ StandardSphere, ∀ z, H (i z) = j z := by
  obtain ⟨I, hI⟩ := exists_sphere_realization_of_jordan hG S i hi
    (fun f => sch _ (isArcPolygon_faceTrace hG S i hi f))
  obtain ⟨J, hJ⟩ := exists_sphere_realization_of_jordan hG S j hj
    (fun f => sch _ (isArcPolygon_faceTrace hG S j hj f))
  refine ⟨I.symm.trans J, fun z => ?_⟩
  change J (I.symm (i z)) = j z
  rw [← hI z, I.symm_apply_apply, hJ z]

end GraphFormalization.Whitney.FaceOrbit.FaceRealization

end

/-! ## Projected circles and uniqueness on the sphere -/

section

namespace GraphFormalization.Whitney.FaceOrbit.FaceRealization
open Set Filter
open scoped Topology OnePoint
noncomputable section

private def recip (x : OnePoint ℂ) : OnePoint ℂ :=
  x.elim (↑(0 : ℂ)) (fun z => if z = 0 then ∞ else ↑z⁻¹)

private theorem recip_inv (x : OnePoint ℂ) : recip (recip x) = x := by
  induction x using OnePoint.rec with
  | infty => simp [recip]
  | coe z => by_cases h : z = 0 <;> simp [recip, h]

private theorem recip_cont : Continuous recip := by
  classical
  apply (OnePoint.continuous_iff _).2
  have atInf : Tendsto ((↑) : ℂ → OnePoint ℂ) (Bornology.cobounded ℂ) (𝓝 ∞) := by
    simpa [coclosedCompact_eq_cocompact, Metric.cobounded_eq_cocompact] using
      (OnePoint.tendsto_coe_infty (X := ℂ))
  constructor
  · rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    apply (OnePoint.continuous_coe.continuousAt.tendsto.comp
      (tendsto_inv₀_cobounded (α := ℂ))).congr'
    filter_upwards [Bornology.eventually_ne_cobounded (0 : ℂ)] with z hz
    simp [recip, hz]
  · apply continuous_iff_continuousAt.2
    intro z
    by_cases hz : z = 0
    · subst z
      rw [continuousAt_iff_punctured_nhds]
      simp only [recip, OnePoint.elim_some]
      apply (atInf.comp (tendsto_inv₀_nhdsNE_zero (α := ℂ))).congr'
      filter_upwards [self_mem_nhdsWithin] with w hw
      simp [show w ≠ 0 from hw]
    · have hh : (fun w : ℂ => recip ↑w) =ᶠ[𝓝 z] fun w => (↑w⁻¹ : OnePoint ℂ) := by
        filter_upwards [isOpen_ne.mem_nhds hz] with w hw
        simp [recip, hw]
      exact ((OnePoint.continuous_coe.continuousAt.comp (continuousAt_inv₀ hz)).congr_of_eventuallyEq hh)

private def swapPoles : OnePoint ℂ ≃ₜ OnePoint ℂ where
  toFun := recip
  invFun := recip
  left_inv := recip_inv
  right_inv := recip_inv
  continuous_toFun := recip_cont
  continuous_invFun := recip_cont

private abbrev rimC : Set ℂ := {z | ‖z‖ = 1}
private abbrev diskC : Set ℂ := {z | ‖z‖ ≤ 1}
private abbrev ballC : Set ℂ := {z | ‖z‖ < 1}
private def chartMap (H : OnePoint ℂ ≃ₜ StandardSphere) (z : ℂ) := H ↑z

private theorem chartOpen (H : OnePoint ℂ ≃ₜ StandardSphere) :
    Topology.IsOpenEmbedding (chartMap H) := H.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe

private theorem chartClosure (H : OnePoint ℂ ≃ₜ StandardSphere) :
    closure (chartMap H '' ballC) = chartMap H '' diskC := by
  have hb : ballC = Metric.ball (0 : ℂ) 1 := by ext z; simp [ballC]
  have hd : diskC = Metric.closedBall (0 : ℂ) 1 := by ext z; simp [diskC]
  have hcl : closure ballC = diskC := by rw [hb, hd, closure_ball (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0)]
  apply Set.Subset.antisymm
  · apply closure_minimal (Set.image_mono (show ballC ⊆ diskC from fun z hz => (show ‖z‖ < 1 from hz).le))
    rw [hd]
    exact ((isCompact_closedBall (0 : ℂ) 1).image (chartOpen H).continuous).isClosed
  · rw [← hcl]
    exact image_closure_subset_closure_image (chartOpen H).continuous

private def chartSide (H : OnePoint ℂ ≃ₜ StandardSphere) {K : Set StandardSphere}
    (hr : chartMap H '' rimC = K) : JordanDiskSide K := by
  let e := ((chartOpen H).isEmbedding.homeomorphImage diskC).trans
    (Homeomorph.setCongr (chartClosure H).symm)
  refine { inside := chartMap H '' ballC
           isOpen_inside := (chartOpen H).isOpenMap _ (isOpen_lt continuous_norm continuous_const)
           connected_inside := ?_
           closure_inside := ?_
           disk := e
           rim := ?_ }
  · have he : ballC = Metric.ball (0 : ℂ) 1 := by ext z; simp [ballC]
    rw [he]
    exact (convex_ball (0 : ℂ) (1 : ℝ)).isConnected
      ⟨0, Metric.mem_ball_self zero_lt_one⟩ |>.image _ (chartOpen H).continuous.continuousOn
  · rw [chartClosure, ← hr, ← Set.image_union]
    apply congrArg (Set.image (chartMap H))
    ext z
    exact (le_iff_lt_or_eq : ‖z‖ ≤ 1 ↔ ‖z‖ < 1 ∨ ‖z‖ = 1)
  · rw [← hr]
    ext y
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨u.val, u.property, rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨⟨z,hz⟩,rfl⟩

private theorem pair_of_unit_circle (H : OnePoint ℂ ≃ₜ StandardSphere)
    {K : Set StandardSphere} (h : chartMap H '' rimC = K) : Nonempty (JordanDiskPair K) := by
  classical
  let R := swapPoles.trans H
  have hinv (z : ℂ) (hz : z ≠ 0) : chartMap R z = chartMap H z⁻¹ := by
    simp [chartMap, R, swapPoles, recip, hz]
  have h0 : chartMap R 0 = H ∞ := by simp [chartMap, R, swapPoles, recip]
  have nz {z : ℂ} (hz : ‖z‖ = 1) : z ≠ 0 := by intro he; norm_num [he] at hz
  have hR : chartMap R '' rimC = K := by
    rw [← h]
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z⁻¹, by change ‖z⁻¹‖ = 1; rw [norm_inv, show ‖z‖ = 1 from hz, inv_one], (hinv z (nz hz)).symm⟩
    · rintro ⟨z,hz,rfl⟩
      refine ⟨z⁻¹, ?_, ?_⟩
      · change ‖z⁻¹‖ = 1
        rw [norm_inv, show ‖z‖ = 1 from hz, inv_one]
      · rw [hinv _ (inv_ne_zero (nz hz)), inv_inv]
  refine ⟨⟨chartSide H h, chartSide R hR, ?_, ?_⟩⟩
  · apply Set.disjoint_left.mpr
    rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,he⟩
    change ‖z‖ < 1 at hz
    change ‖w‖ < 1 at hw
    change chartMap R w = chartMap H z at he
    by_cases hzero : w = 0
    · subst w
      rw [h0] at he
      exact OnePoint.infty_ne_coe z (H.injective he)
    · rw [hinv w hzero] at he
      have eq : w⁻¹ = z := OnePoint.coe_injective (H.injective he)
      rw [← eq, norm_inv] at hz
      nlinarith [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hzero),
        mul_lt_mul_of_pos_right hz (norm_pos_iff.mpr hzero)]
  · change chartMap H '' ballC ∪ chartMap R '' ballC = Kᶜ
    rw [← h]
    ext y
    obtain ⟨x,rfl⟩ := H.surjective y
    induction x using OnePoint.rec with
    | infty =>
      constructor
      · rintro _ ⟨z,_,he⟩
        exact OnePoint.coe_ne_infty z (H.injective he)
      · intro _
        exact Or.inr ⟨0, by simp [ballC], h0⟩
    | coe z =>
      have test : H ↑z ∈ chartMap H '' rimC ↔ ‖z‖ = 1 :=
        (chartOpen H).injective.mem_set_image
      constructor
      · rintro (⟨w,hw,he⟩ | ⟨w,hw,he⟩) hz
        · have eq : w = z := (chartOpen H).injective he
          exact (ne_of_lt (show ‖w‖ < 1 from hw)) (eq.symm ▸ test.mp hz)
        · by_cases hw0 : w = 0
          · subst w; rw [h0] at he
            exact OnePoint.infty_ne_coe z (H.injective he)
          · rw [hinv w hw0] at he
            have eq : w⁻¹ = z := (chartOpen H).injective he
            have hr := test.mp hz
            rw [← eq, norm_inv, inv_eq_one] at hr
            exact (ne_of_lt (show ‖w‖ < 1 from hw)) hr
      · intro hn
        have ne : ‖z‖ ≠ 1 := fun he => hn (test.mpr he)
        rcases lt_or_gt_of_ne ne with hz | hz
        · exact Or.inl ⟨z, hz, rfl⟩
        · have hnz : z ≠ 0 := by intro he; norm_num [he] at hz
          refine Or.inr ⟨z⁻¹, ?_, ?_⟩
          · change ‖z⁻¹‖ < 1
            rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz
          · rw [hinv _ (inv_ne_zero hnz), inv_inv]; rfl

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
private abbrev poleChart (p : StandardSphere) := stereographic' 2 p

private def sphereFromPlane (p : StandardSphere) : OnePoint (EuclideanSpace ℝ (Fin 2)) ≃ₜ StandardSphere := by
  let e := poleChart p
  apply OnePoint.equivOfIsEmbeddingOfRangeEq p e.symm
  · exact (e.symm.to_isOpenEmbedding (by simp [e, poleChart])).isEmbedding
  · ext x
    constructor
    · rintro ⟨z,rfl⟩
      have hx := e.map_target (show z ∈ e.target by simp [e, poleChart])
      simpa [e, poleChart] using hx
    · intro hx
      have hs : x ∈ e.source := by simpa [e, poleChart] using hx
      exact ⟨e x, e.left_inv hs⟩

/-- A planar straightening of the projected rim supplies both closed disks on the sphere. -/
theorem jordanDiskPair_of_projected_circle {K : Set StandardSphere} (p : StandardSphere)
    (hp : p ∉ K) (T : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2))
    (ht : T '' Metric.sphere 0 1 = stereographic' 2 p '' K) :
    Nonempty (JordanDiskPair K) := by
  let M := Complex.orthonormalBasisOneI.repr
  let H := (M.toHomeomorph.trans T).onePointCongr.trans (sphereFromPlane p)
  apply pair_of_unit_circle H
  have app (z : ℂ) : chartMap H z = (poleChart p).symm (T (M z)) := rfl
  have hs {x} (hx : x ∈ K) : x ∈ (poleChart p).source := by
    have hne : x ≠ p := fun he => hp (he ▸ hx)
    simpa [poleChart] using hne
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    have hm : M z ∈ Metric.sphere 0 1 := mem_sphere_zero_iff_norm.mpr
      ((M.norm_map z).trans hz)
    have hy := (Set.ext_iff.mp ht (T (M z))).mp ⟨M z,hm,rfl⟩
    obtain ⟨y,hyk,he⟩ := hy
    rw [app, ← he, (poleChart p).left_inv (hs hyk)]
    exact hyk
  · intro hx
    obtain ⟨w,hw,he⟩ := (Set.ext_iff.mp ht (poleChart p x)).mpr ⟨x,hx,rfl⟩
    refine ⟨M.symm w, (M.symm.norm_map w).trans (mem_sphere_zero_iff_norm.mp hw), ?_⟩
    rw [app, M.apply_symm_apply, he, (poleChart p).left_inv (hs hx)]

/-- The finite family of simple arcs in an arc polygon parametrizes a circle. -/
theorem circleHomeomorph_of_isArcPolygon {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {K : Set Y} (h : IsArcPolygon K) : Nonempty (Circle ≃ₜ ↥K) := by
  classical
  obtain ⟨n, hn, corner, arc, hc, ha, hd, hK⟩ := h
  cases n with
  | zero => omega
  | succ m =>
    let N : ℝ := (m+1 : ℕ)
    have hN : 0 < N := by dsimp [N]; positivity
    letI : Fact (0 < N) := ⟨hN⟩
    let q (p : Fin (m+1) × unitInterval) : AddCircle N :=
      ((p.1.val : ℝ) + p.2.val : ℝ)
    let a (p : Fin (m+1) × unitInterval) : ↥K :=
      ⟨arc p.1 p.2, hK.symm ▸ Set.mem_iUnion.mpr ⟨p.1,p.2,rfl⟩⟩
    have cq : Continuous q := by
      apply continuous_prod_of_discrete_left.mpr
      intro j
      apply (AddCircle.continuous_mk' N).comp
      change Continuous (fun t : unitInterval => (j.val : ℝ) + t.val)
      fun_prop
    have ca : Continuous a := (continuous_prod_of_discrete_left.mpr (fun j => (ha j).1)).subtype_mk _
    have surja : Function.Surjective a := by
      intro y
      have hy := (Set.ext_iff.mp hK y.val).mp y.property
      obtain ⟨j,t,ht⟩ := Set.mem_iUnion.mp hy
      exact ⟨(j,t), Subtype.ext ht⟩
    have surjq : Function.Surjective q := by
      intro y
      have hs := (Set.ext_iff.mp (AddCircle.coe_image_Ico_eq N 0) y).2 (Set.mem_univ _)
      obtain ⟨x,hx,rfl⟩ := hs
      have hx0 : 0 ≤ x := hx.1
      have hxn : x < ((m+1 : ℕ) : ℝ) := by simpa [N] using hx.2
      let k := ⌊x⌋₊
      have hk : (k : ℝ) ≤ x := Nat.floor_le hx0
      have hk' : x < (k : ℝ)+1 := Nat.lt_floor_add_one x
      have hkn : k < m+1 := by exact_mod_cast lt_of_le_of_lt hk hxn
      refine ⟨(⟨k,hkn⟩, ⟨x-k, by constructor <;> linarith⟩), ?_⟩
      change (((k : ℝ) + (x-k) : ℝ) : AddCircle N) = _
      rw [add_sub_cancel]
    have endpoint (j : Fin (m+1)) : q (j,1) = q (finRotate (m+1) j,0) := by
      by_cases hj : j = Fin.last m
      · subst j
        change (((m : ℝ)+1 : ℝ) : AddCircle N) = _
        rw [finRotate_last]
        simpa [q, N] using (AddCircle.coe_period N)
      · have hs := coe_finRotate_of_ne_last hj
        change (((j.val : ℝ)+1 : ℝ) : AddCircle N) = (((_ : ℕ) : ℝ) + 0 : ℝ)
        rw [hs]; simp
    have normalize (p) : ∃ r : Fin (m+1) × unitInterval,
        r.2.val < 1 ∧ q p = q r ∧ a p = a r := by
      by_cases ht : p.2 = (1 : unitInterval)
      · obtain ⟨j,t⟩ := p
        change t = 1 at ht
        subst t
        exact ⟨(_,0), zero_lt_one, endpoint j,
          Subtype.ext ((ha j).2.2.2.trans (ha _).2.2.1.symm)⟩
      · exact ⟨p, lt_of_le_of_ne p.2.property.2 (fun he => ht (Subtype.ext he)), rfl, rfl⟩
    have uniqueQ {p r : Fin (m+1) × unitInterval} (hp : p.2.val < 1)
        (hr : r.2.val < 1) (eq : q p = q r) : p = r := by
      have bounds (s : Fin (m+1) × unitInterval) (hs : s.2.val < 1) :
          (s.1.val : ℝ) + s.2.val ∈ Set.Ico 0 (0+N) := by
        have hj : (s.1.val : ℝ) + 1 ≤ N := by dsimp [N]; exact_mod_cast s.1.isLt
        exact ⟨add_nonneg (Nat.cast_nonneg _) s.2.property.1, by linarith⟩
      have he := (AddCircle.coe_eq_coe_iff_of_mem_Ico (bounds p hp) (bounds r hr)).mp eq
      have index : p.1 = r.1 := by
        apply Fin.ext
        by_contra hn
        rcases lt_or_gt_of_ne hn with hlt | hgt
        · have : (p.1.val : ℝ)+1 ≤ r.1.val := by exact_mod_cast hlt
          linarith [r.2.property.1]
        · have : (r.1.val : ℝ)+1 ≤ p.1.val := by exact_mod_cast hgt
          linarith [p.2.property.1]
      rw [index] at he
      exact Prod.ext index (Subtype.ext (add_left_cancel he))
    have uniqueA {p r : Fin (m+1) × unitInterval} (hp : p.2.val < 1)
        (hr : r.2.val < 1) (eq : a p = a r) : p = r := by
      have he : arc p.1 p.2 = arc r.1 r.2 := congrArg Subtype.val eq
      by_cases hi : p.1 = r.1
      · rw [hi] at he
        exact Prod.ext hi ((ha _).2.1 he)
      · obtain ⟨hl,hh⟩ := hd _ _ hi _ _ he
        have pz := hl.resolve_right (fun h => (ne_of_lt hp) (congrArg Subtype.val h))
        have rz := hh.resolve_right (fun h => (ne_of_lt hr) (congrArg Subtype.val h))
        rw [pz,rz,(ha _).2.2.1,(ha _).2.2.1] at he
        exact (hi (hc he)).elim
    have fibers (p r) : q p = q r ↔ a p = a r := by
      obtain ⟨s,hs,qs,as'⟩ := normalize p
      obtain ⟨t,ht,qt,at'⟩ := normalize r
      rw [qs,qt,as',at']
      exact ⟨fun h => congrArg a (uniqueQ hs ht h), fun h => congrArg q (uniqueA hs ht h)⟩
    let g (y : AddCircle N) := a (Classical.choose (surjq y))
    have agrees (p) : g (q p) = a p :=
      (fibers _ _).mp (Classical.choose_spec (surjq (q p)))
    have cg : Continuous g := by
      apply (cq.isClosedMap.isQuotientMap cq surjq).continuous_iff.mpr
      convert ca using 1
      exact funext agrees
    have bij : Function.Bijective g := by
      constructor
      · intro y z
        obtain ⟨p,rfl⟩ := surjq y
        obtain ⟨r,rfl⟩ := surjq z
        rw [agrees,agrees]
        exact (fibers p r).mpr
      · intro y
        obtain ⟨p,rfl⟩ := surja y
        exact ⟨q p, agrees p⟩
    exact ⟨(AddCircle.homeomorphCircle hN.ne').symm.trans
      (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g bij) cg)⟩

/-- A projected face boundary has a parametrization by the Euclidean unit circle. -/
theorem planeCircleHomeomorph_of_isArcPolygon
    {C : Set (EuclideanSpace ℝ (Fin 2))} (h : IsArcPolygon C) :
    Nonempty (↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ≃ₜ ↥C) := by
  let e := Complex.orthonormalBasisOneI.repr
  have himg : e '' Metric.sphere (0 : ℂ) 1 = Metric.sphere 0 1 := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact mem_sphere_zero_iff_norm.mpr ((e.norm_map w).trans (mem_sphere_zero_iff_norm.mp hw))
    · intro hz
      exact ⟨e.symm z, mem_sphere_zero_iff_norm.mpr
        ((e.symm.norm_map z).trans (mem_sphere_zero_iff_norm.mp hz)), e.apply_symm_apply z⟩
  let b := (e.toHomeomorph.isEmbedding.homeomorphImage (Metric.sphere (0 : ℂ) 1)).trans
    (Homeomorph.setCongr himg)
  obtain ⟨u⟩ := circleHomeomorph_of_isArcPolygon h
  exact ⟨b.symm.trans u⟩

private theorem sphere_plane_charts (p : StandardSphere) :
    ∃ j : EuclideanSpace ℝ (Fin 2) → StandardSphere, Topology.IsOpenEmbedding j ∧ Set.range j = {p}ᶜ := by
  let e := poleChart p
  refine ⟨e.symm,e.symm.to_isOpenEmbedding (by simp [e,poleChart]),?_⟩
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    have m := e.map_target (show z ∈ e.target by simp [e,poleChart])
    simpa [e,poleChart] using m
  · intro hx
    have hs : x ∈ e.source := by simpa [e,poleChart] using hx
    exact ⟨e x,e.left_inv hs⟩

/-- A circle parametrization in the sphere determines two closed Jordan disks. A
point outside the curve supplies the punctured-plane chart. -/
theorem jordanDiskPair_of_circle {K : Set StandardSphere} (c : Circle ≃ₜ K) : Nonempty (JordanDiskPair K) := by
  classical
  obtain ⟨p,hp⟩ := exists_point_outside_circle_of_punctured_plane sphere_plane_charts c
  let M := Complex.orthonormalBasisOneI.repr
  let P := EuclideanSpace ℝ (Fin 2)
  have unit : M '' Metric.sphere (0:ℂ) 1 = Metric.sphere (0:P) 1 := by
    change M.toIsometryEquiv '' Metric.sphere (0:ℂ) 1 = _
    rw [M.toIsometryEquiv.image_sphere,show M.toIsometryEquiv 0 = 0 from M.map_zero]
  let circ : Circle ≃ₜ ↥(Metric.sphere (0:P) 1) := (M.toHomeomorph.image _).trans (Homeomorph.setCongr unit)
  let b := circ.symm.trans c
  obtain ⟨U,V,dis,cover,sides⟩ := jordan_disk_charts_of_punctured_plane sphere_plane_charts p hp b
  have ball : M '' diskC = Metric.closedBall (0:P) 1 := by
    have eq : diskC = Metric.closedBall (0:ℂ) 1 := by ext z; simp [diskC]
    rw [eq]; change M.toIsometryEquiv '' Metric.closedBall (0:ℂ) 1 = _
    rw [M.toIsometryEquiv.image_closedBall,show M.toIsometryEquiv 0 = 0 from M.map_zero]
  let disk : ClosedDisk ≃ₜ ↥(Metric.closedBall (0:P) 1) := (M.toHomeomorph.image diskC).trans (Homeomorph.setCongr ball)
  have side (W) (h : W ∈ ({U,V} : Set (Set StandardSphere))) : ∃ d : JordanDiskSide K, d.inside = W := by
    obtain ⟨op,conn,cl,H,hH⟩ := sides W h
    let e := disk.trans H
    refine ⟨⟨W,op,conn,cl,e,?_⟩,rfl⟩
    have along (z : BoundaryCircle) :
        (e (circleInDisk z)).val = (c ⟨z.val,mem_sphere_zero_iff_norm.mpr z.property⟩).val := by
      let u : Circle := ⟨z.val,mem_sphere_zero_iff_norm.mpr z.property⟩
      exact (hH (circ u)).trans (congrArg (fun k : Circle => (c k).val) (circ.symm_apply_apply u))
    ext x
    constructor
    · rintro ⟨z,rfl⟩; change (e (circleInDisk z)).val ∈ K; rw [along]; exact (c _).property
    · intro hx
      obtain ⟨u,hu⟩ := c.surjective ⟨x,hx⟩
      let z : BoundaryCircle := ⟨u.val,mem_sphere_zero_iff_norm.mp u.property⟩
      exact ⟨z,(along z).trans (congrArg Subtype.val hu)⟩
  obtain ⟨l,hl⟩ := side U (by simp)
  obtain ⟨r,hr⟩ := side V (by simp)
  exact ⟨⟨l,r,by rw [hl,hr]; exact dis,by rw [hl,hr]; exact cover⟩⟩

/-- The cyclic arc presentation gives a circle parametrization, to which
`jordanDiskPair_of_circle` applies. -/
theorem jordanDiskPair_of_isArcPolygon {K : Set StandardSphere} (h : IsArcPolygon K) : Nonempty (JordanDiskPair K) :=
  jordanDiskPair_of_circle (circleHomeomorph_of_isArcPolygon h).some

/-- The homeomorphism from the incidence realization to the sphere agrees with the
given embedding on the graph. -/
theorem exists_sphere_realization_of_embedding {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : ThreeVertexConnected G)
    (S : SphericalRotationSystem G) (i : GraphRealization G → StandardSphere)
    (hi : Topology.IsEmbedding i) :
    ∃ Φ : IncidenceRealization S.rotation ≃ₜ StandardSphere,
      ∀ z, Φ (graphInclusion hG S.rotation z) = i z :=
  exists_sphere_realization_of_jordan hG S i hi fun f =>
    jordanDiskPair_of_isArcPolygon (isArcPolygon_faceTrace hG S i hi f)

/-- Whitney's uniqueness theorem for arbitrary embeddings of the realization
of a finite 3-vertex-connected graph admitting a spherical rotation system. -/
theorem whitney_sphere_unique {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : ThreeVertexConnected G)
    (S : SphericalRotationSystem G) (i j : GraphRealization G → StandardSphere)
    (hi : Topology.IsEmbedding i) (hj : Topology.IsEmbedding j) :
    ∃ H : StandardSphere ≃ₜ StandardSphere, ∀ z, H (i z) = j z :=
  whitney_sphere_of_schoenflies hG S (fun _ h => jordanDiskPair_of_isArcPolygon h) i j hi hj

/-- Apply the transfer theorem to the identity model of a three-connected graph. -/
private theorem rotation_of_threeVertexConnected_of_isPlanar
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : ThreeVertexConnected G) (hp : IsPlanar G) :
    Nonempty (SphericalRotationSystem G) := by
  classical
  have four := hG.card_ge_four
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have conn : G.Connected := hG.delete_empty.map
    (_root_.SimpleGraph.Embedding.induce (G := G) {v : V | v ∉ (∅ : Finset V)}).toHom
    (fun v => ⟨⟨v, by simp⟩, rfl⟩)
  have size : 3 ≤ G.support.ncard := by
    rw [conn.preconnected.support_eq_univ, Set.ncard_univ, Nat.card_eq_fintype_card]
    omega
  exact (TopologicalMinor.Model.refl G).exists_sphericalRotationSystem_of_isPlanar hp
    conn.preconnected size

/-- Whitney uniqueness under the componentwise planarity predicate.
The ambient homeomorphism respects the given parametrization of the graph. -/
theorem whitney_sphere_unique_of_isPlanar {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : ThreeVertexConnected G) (hp : IsPlanar G)
    (i j : GraphRealization G → StandardSphere) (hi : Topology.IsEmbedding i)
    (hj : Topology.IsEmbedding j) :
    ∃ H : StandardSphere ≃ₜ StandardSphere, ∀ z, H (i z) = j z := by
  obtain ⟨S⟩ := rotation_of_threeVertexConnected_of_isPlanar hG hp
  exact whitney_sphere_unique hG S i j hi hj

/-- A homeomorphism of the sphere carries either given embedding of a finite,
three-connected combinatorially planar graph to the other, pointwise on the graph. -/
theorem exists_sphere_homeomorph_of_isPlanar {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : ThreeVertexConnected G) (hp : IsPlanar G)
    (i j : GraphRealization G → StandardSphere) (hi : Topology.IsEmbedding i)
    (hj : Topology.IsEmbedding j) :
    ∃ H : StandardSphere ≃ₜ StandardSphere, ∀ z, H (i z) = j z :=
  whitney_sphere_unique_of_isPlanar hG hp i j hi hj

end
end GraphFormalization.Whitney.FaceOrbit.FaceRealization

end

/-!
## From a sphere embedding to combinatorial planarity

Each realization path of a subdivision model gives a simple arc on the sphere.
In either forbidden graph, three cycles share an edge and each leaves a
connected remainder in the drawing. Their empty sides would give three
distinct complementary regions along the interior of that edge.
-/

namespace GraphFormalization.Whitney.FaceOrbit.FaceRealization
open _root_.SimpleGraph Set Function TopologicalMinor
universe u v

/-- A drawing by simple arcs. The two orientations of an edge need not be
compared, since we will use only one orientation of each pattern edge. -/
structure SphereDrawing {V : Type*} (G : SimpleGraph V) where
  point : V → StandardSphere
  inj : Function.Injective point
  arc : (d : G.Dart) → Path (point d.fst) (point d.snd)
  simple : ∀ d, Function.Injective (arc d)
  vertex : ∀ d t v, arc d t = point v → t = 0 ∨ t = 1
  meet : ∀ d e : G.Dart, d.edge ≠ e.edge →
    ∀ t u, arc d t = arc e u → t = 0 ∨ t = 1

/-- Vertex points and parametrized edges of an embedded graph realization. -/
noncomputable def sphereDrawingOfEmbedding {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (i : GraphRealization G → StandardSphere)
    (hi : Topology.IsEmbedding i) : SphereDrawing G where
  point v := i (vPoint v)
  inj := hi.injective.comp vPoint_injective
  arc d :=
    { toFun := fun t => i (edgeArc d t)
      continuous_toFun := hi.continuous.comp (continuous_edgeArc d)
      source' := congrArg i (edgeArc_ends d).1
      target' := congrArg i (edgeArc_ends d).2 }
  simple d := hi.injective.comp (edgeArc_injective d)
  meet _ _ h _ _ eq := endpoint_of_different_edge h (hi.injective eq)
  vertex d t v eq := by
    classical
    have h := congrArg (fun z : GraphRealization G => z.1 (.inr (dEdge d)))
      (hi.injective eq)
    have hz : min (2*t.1) (2*(1-t.1)) = 0 := by
      simpa [edgeArc, edgeCoords, vPoint, graphVertex] using h
    rcases le_total (2*t.1) (2*(1-t.1)) with hh | hh
    · rw [min_eq_left hh] at hz
      exact Or.inl (Subtype.ext (show t.1 = 0 by linarith))
    · rw [min_eq_right hh] at hz
      exact Or.inr (Subtype.ext (show t.1 = 1 by linarith))

namespace SphereDrawing
variable {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
variable (D : SphereDrawing G)

/-- Points supported on a vertex set or on an edge with both ends in it. -/
private def carried (A : V → Prop) (x : StandardSphere) : Prop :=
  (∃ v, A v ∧ D.point v = x) ∨
    ∃ d : G.Dart, A d.fst ∧ A d.snd ∧ ∃ t, t ≠ 0 ∧ t ≠ 1 ∧ D.arc d t = x

private theorem extend_support {A B : V → Prop} (h : ∀ v, A v → B v)
    {x} (hx : D.carried A x) : D.carried B x := by
  rcases hx with ⟨v,hv,rfl⟩ | ⟨d,hf,hs,hr⟩
  · exact Or.inl ⟨v,h _ hv,rfl⟩
  · exact Or.inr ⟨d,h _ hf,h _ hs,hr⟩

private theorem carried_point {A : V → Prop} {v : V} (hx : D.carried A (D.point v)) : A v := by
  rcases hx with ⟨w,hw,he⟩ | ⟨d,_,_,t,h0,h1,he⟩
  · exact D.inj he ▸ hw
  · exact ((D.vertex d t v he).elim h0 h1).elim

private theorem contact {A B : V → Prop} {x} (ha : D.carried A x) (hb : D.carried B x)
    (one : ∀ a b, A a → B a → A b → B b → a = b) :
    ∃ v, A v ∧ B v ∧ D.point v = x := by
  rcases ha with ⟨v,hv,rfl⟩ | ⟨d,hf,hs,t,h0,h1,he⟩
  · exact ⟨v,hv,D.carried_point hb,rfl⟩
  rcases hb with ⟨v,hv,hx⟩ | ⟨e,ef,es,s,_,_,he'⟩
  · exact ((D.vertex d t v (he.trans hx.symm)).elim h0 h1).elim
  have eq : d.edge = e.edge := by
    by_contra hn
    exact (D.meet d e hn t s (he.trans he'.symm)).elim h0 h1
  have ends (v : V) (hv : v ∈ d.edge) : B v := by
    rw [eq] at hv
    rcases Sym2.mem_iff.mp hv with h | h
    · exact h.symm ▸ ef
    · exact h.symm ▸ es
  exact (d.fst_ne_snd (one d.fst d.snd hf (ends _ (by simp [Dart.edge]))
    hs (ends _ (by simp [Dart.edge])))).elim

private theorem edge_carried (d : G.Dart) (t : unitInterval) :
    D.carried (fun v => v = d.fst ∨ v = d.snd) (D.arc d t) := by
  by_cases h : t = 0
  · exact Or.inl ⟨_,Or.inl rfl, by rw [h, Path.source]⟩
  by_cases k : t = 1
  · exact Or.inl ⟨_,Or.inr rfl, by rw [k, Path.target]⟩
  exact Or.inr ⟨d, Or.inl rfl, Or.inr rfl,t,h,k,rfl⟩

/-- Concatenation at a single common endpoint preserves injectivity. -/
private theorem join_arc {a b c : StandardSphere} {p : Path a b} {q : Path b c}
    (hp : Injective p) (hq : Injective q)
    (meet : ∀ s t, p s = q t → t = 0) : Injective (p.trans q) := by
  intro s t he
  rw [Path.trans_apply, Path.trans_apply] at he
  split_ifs at he with hs ht ht
  · have h := congrArg Subtype.val (hp he)
    apply Subtype.ext
    change 2 * s.val = 2 * t.val at h
    linarith
  · have h := congrArg Subtype.val (meet _ _ he)
    change 2 * t.val - 1 = 0 at h
    exfalso
    linarith
  · have h := congrArg Subtype.val (meet _ _ he.symm)
    change 2 * s.val - 1 = 0 at h
    exfalso
    linarith
  · have h := congrArg Subtype.val (hq he)
    apply Subtype.ext
    change 2 * s.val - 1 = 2 * t.val - 1 at h
    linarith

private theorem draw_path {a b : V} (p : G.Walk a b) (hp : p.IsPath) (hne : a ≠ b) :
    ∃ q : Path (D.point a) (D.point b), Injective q ∧
      ∀ t, D.carried (fun v => v ∈ p.support) (q t) := by
  induction p with
  | nil => exact (hne rfl).elim
  | @cons a b c h p ih =>
    obtain ⟨ht,ha⟩ := (Walk.cons_isPath_iff h p).mp hp
    let d : G.Dart := ⟨(a,b), h⟩
    have head (v : V) (hv : v = d.fst ∨ v = d.snd) : v ∈ (p.cons h).support := by
      rw [Walk.support_cons]
      rcases hv with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ p.start_mem_support
    by_cases he : b = c
    · subst c
      exact ⟨D.arc d, D.simple d, fun t => D.extend_support head (D.edge_carried d t)⟩
    obtain ⟨q,hq,carry⟩ := ih ht he
    refine ⟨(D.arc d).trans q, join_arc (D.simple d) hq ?_, ?_⟩
    · intro s t eq
      have only (v : V) (hv : v = d.fst ∨ v = d.snd) (hmem : v ∈ p.support) : v = b := by
        rcases hv with hv | hv
        · change v = a at hv
          exact (ha (hv ▸ hmem)).elim
        · exact hv
      have hs := D.edge_carried d s
      rw [eq] at hs
      obtain ⟨v,hv,hm,ev⟩ := D.contact hs (carry t)
        (fun x y hx hy hx' hy' => (only x hx hy).trans (only y hx' hy').symm)
      rw [only v hv hm] at ev
      exact hq (ev.symm.trans q.source.symm)
    · intro t
      have ht' := mem_range_self (f := ⇑((D.arc d).trans q)) t
      rw [Path.trans_range] at ht'
      rcases ht' with ⟨s,hs⟩ | ⟨s,hs⟩
      · exact hs ▸ D.extend_support head (D.edge_carried d s)
      · rw [← hs]
        exact D.extend_support (fun _ hv => by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hv) (carry s)

private theorem support_endpoint (M : Model H G) (d : H.Dart) (v : W)
    (h : M.branch v ∈ (M.path d).support) : v = d.fst ∨ v = d.snd := by
  by_contra hn
  exact M.branch_avoids_internal d (M.branch v)
    ⟨h, fun e => hn (.inl (M.branch.injective e)), fun e => hn (.inr (M.branch.injective e))⟩
    ⟨v,rfl⟩

private theorem common_endpoint (M : Model H G) (d e : H.Dart) (ne : d.edge ≠ e.edge)
    (x : V) (hd : x ∈ (M.path d).support) (he : x ∈ (M.path e).support) :
    ∃ v, M.branch v = x ∧ (v = d.fst ∨ v = d.snd) ∧ (v = e.fst ∨ v = e.snd) := by
  have br : x ∈ range M.branch := by
    by_contra hn
    have aux (a : H.Dart) (h : x ∈ (M.path a).support) : x ∈ internalVertexSet (M.path a) :=
      ⟨h, fun eq => hn ⟨_,eq.symm⟩, fun eq => hn ⟨_,eq.symm⟩⟩
    exact disjoint_left.mp (M.internally_disjoint d e ne) (aux d hd) (aux e he)
  obtain ⟨v,rfl⟩ := br
  exact ⟨v,rfl,support_endpoint M d v hd,support_endpoint M e v he⟩

private theorem support_contact (M : Model H G) (d e : H.Dart) (ne : d.edge ≠ e.edge)
    (x y : V) (hx : x ∈ (M.path d).support) (hx' : x ∈ (M.path e).support)
    (hy : y ∈ (M.path d).support) (hy' : y ∈ (M.path e).support) : x = y := by
  obtain ⟨a,rfl,ha,ha'⟩ := common_endpoint M d e ne x hx hx'
  obtain ⟨b,rfl,hb,hb'⟩ := common_endpoint M d e ne y hy hy'
  by_contra h
  have hne : a ≠ b := fun he => h (congrArg M.branch he)
  have edge (q : H.Dart) (h₁ : a = q.fst ∨ a = q.snd)
      (h₂ : b = q.fst ∨ b = q.snd) : q.edge = s(a,b) := by
    rcases h₁ with e₁ | e₁ <;> rcases h₂ with e₂ | e₂
    · exact (hne (e₁.trans e₂.symm)).elim
    · rw [e₁,e₂]; rfl
    · rw [e₁,e₂,Sym2.eq_swap]; rfl
    · exact (hne (e₁.trans e₂.symm)).elim
  exact ne ((edge d ha hb).trans (edge e ha' hb').symm)

/-- Restrict a drawing to the realization paths of a topological-minor model. -/
theorem of_model (M : Model H G) (S : SphereDrawing G) : Nonempty (SphereDrawing H) := by
  choose a simple carry using fun d => S.draw_path (M.path d) (M.path_isPath d)
    (M.branch.injective.ne d.fst_ne_snd)
  have endpoint (d : H.Dart) (t : unitInterval) (v : W) (he : a d t = S.point (M.branch v)) :
      t = 0 ∨ t = 1 := by
    have h := carry d t
    rw [he] at h
    rcases support_endpoint M d v (S.carried_point h) with rfl | rfl
    · exact Or.inl (simple d (he.trans (a d).source.symm))
    · exact Or.inr (simple d (he.trans (a d).target.symm))
  refine ⟨⟨S.point ∘ M.branch, S.inj.comp M.branch.injective, a, simple, endpoint, ?_⟩⟩
  intro d e ne t u eq
  have he := carry e u
  erw [← eq] at he
  obtain ⟨x,hx,hx',h⟩ := S.contact (carry d t) he (support_contact M d e ne)
  obtain ⟨v,rfl,_,_⟩ := common_endpoint M d e ne x hx hx'
  exact endpoint d t v h.symm

variable {m n : ℕ}

/-- A cycle in a finite list of oriented edges. The edge indexed by r
is disjoint from the cycle and every other noncycle edge meets it. -/
private abbrev Rim (E : Fin m → G.Dart) (q : Fin n → Fin m) (r : Fin m) : Prop :=
  3 ≤ n ∧
  (∀ j, (E (q j)).snd = (E (q (finRotate n j))).fst) ∧
  (∀ j k, (E (q j)).fst = (E (q k)).fst → j = k) ∧
  (∀ j, (E r).fst ≠ (E (q j)).fst ∧ (E r).snd ≠ (E (q j)).fst) ∧
  ∀ k, (∃ j, q j = k) ∨
    (E k).fst = (E r).fst ∨ (E k).fst = (E r).snd ∨
    (E k).snd = (E r).fst ∨ (E k).snd = (E r).snd

private def picture {ι : Type*} (F : ι → G.Dart) : Set StandardSphere :=
  ⋃ k, range (D.arc (F k))

private theorem polygon {E : Fin m → G.Dart} {q : Fin n → Fin m} {r : Fin m}
    (edges : ∀ j k, (E j).edge = (E k).edge → j = k) (h : Rim E q r) :
    IsArcPolygon (D.picture (E ∘ q)) := by
  refine ⟨n, h.1, fun j => D.point (E (q j)).fst, fun j => D.arc (E (q j)),
    fun j k e => h.2.2.1 j k (D.inj e), ?_, ?_, rfl⟩
  · intro j
    exact ⟨(D.arc _).continuous, D.simple _, (D.arc _).source,
      (D.arc _).target.trans (congrArg D.point (h.2.1 j))⟩
  · intro j k hjk t u he
    have hn : (E (q j)).edge ≠ (E (q k)).edge := by
      intro eq
      exact hjk (h.2.2.1 j k (congrArg (fun l => (E l).fst) (edges _ _ eq)))
    exact ⟨D.meet _ _ hn _ _ he, D.meet _ _ hn.symm _ _ he.symm⟩

private theorem subpicture (E : Fin m → G.Dart) (q : Fin n → Fin m) :
    D.picture (E ∘ q) ⊆ D.picture E := by
  intro x hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨q j,hj⟩

private theorem on_rim {E : Fin m → G.Dart} {q : Fin n → Fin m} {r : Fin m}
    (h : Rim E q r) (v : V) (hv : D.point v ∈ D.picture (E ∘ q)) :
    ∃ j, v = (E (q j)).fst := by
  obtain ⟨j,t,ht⟩ := mem_iUnion.mp hv
  change D.arc (E (q j)) t = D.point v at ht
  rcases D.vertex _ _ _ ht with rfl | rfl
  · exact ⟨j, D.inj (ht.symm.trans (D.arc _).source)⟩
  · exact ⟨finRotate n j, (D.inj (ht.symm.trans (D.arc _).target)).trans (h.2.1 j)⟩

private theorem rim_hit {E : Fin m → G.Dart} {q : Fin n → Fin m}
    (edges : ∀ j k, (E j).edge = (E k).edge → j = k)
    {k : Fin m} (out : ¬∃ j, q j = k) {t : unitInterval}
    (ht : D.arc (E k) t ∈ D.picture (E ∘ q)) : t = 0 ∨ t = 1 := by
  obtain ⟨j,u,hu⟩ := mem_iUnion.mp ht
  exact D.meet (E k) (E (q j)) (fun eq => out ⟨j,edges _ _ eq.symm⟩) t u hu.symm

/-- Outside a rim the opposite edge is a connected core. Every other
remaining point can reach that edge along a closed subinterval of its arc. -/
private theorem remainder {E : Fin m → G.Dart} {q : Fin n → Fin m} {r : Fin m}
    (edges : ∀ j k, (E j).edge = (E k).edge → j = k) (h : Rim E q r) :
    IsPreconnected (D.picture E \ D.picture (E ∘ q)) := by
  let K := D.picture (E ∘ q)
  let B := range (D.arc (E r))
  have out : ¬∃ j, q j = r := by
    rintro ⟨j,eq⟩
    exact (h.2.2.2.1 j).1 (by rw [eq])
  have b0 : D.point (E r).fst ∈ B := ⟨0,(D.arc _).source⟩
  have b1 : D.point (E r).snd ∈ B := ⟨1,(D.arc _).target⟩
  have core : B ⊆ D.picture E \ K := by
    rintro _ ⟨t,rfl⟩
    refine ⟨mem_iUnion.mpr ⟨r,t,rfl⟩, ?_⟩
    intro ht
    rcases D.rim_hit edges out ht with rfl | rfl
    · rw [Path.source] at ht
      obtain ⟨j,hj⟩ := D.on_rim h _ ht
      exact (h.2.2.2.1 j).1 hj
    · rw [Path.target] at ht
      obtain ⟨j,hj⟩ := D.on_rim h _ ht
      exact (h.2.2.2.1 j).2 hj
  apply isPreconnected_of_forall (D.point (E r).fst)
  rintro y ⟨hy,ho⟩
  obtain ⟨k,t,rfl⟩ := mem_iUnion.mp hy
  have no : ¬∃ j, q j = k := by
    rintro ⟨j,rfl⟩
    exact ho (mem_iUnion.mpr ⟨j,t,rfl⟩)
  have anchor : ∃ s : unitInterval, D.arc (E k) s ∈ B := by
    rcases (h.2.2.2.2 k).resolve_left no with eq | eq | eq | eq
    · exact ⟨0, by rw [Path.source, eq]; exact b0⟩
    · exact ⟨0, by rw [Path.source, eq]; exact b1⟩
    · exact ⟨1, by rw [Path.target, eq]; exact b0⟩
    · exact ⟨1, by rw [Path.target, eq]; exact b1⟩
  obtain ⟨s,hs⟩ := anchor
  let I := Icc (min s t) (max s t)
  have hI : s ∈ I := ⟨min_le_left _ _,le_max_left _ _⟩
  have ht : t ∈ I := ⟨min_le_right _ _,le_max_right _ _⟩
  have ends (u : unitInterval) (hu : u ∈ I) (he : u = 0 ∨ u = 1) : u = s ∨ u = t := by
    rcases he with rfl | rfl
    · have hmin := le_antisymm hu.1 (show (0 : unitInterval) ≤ min s t from bot_le)
      rcases min_choice s t with e | e
      · exact Or.inl (hmin.symm.trans e)
      · exact Or.inr (hmin.symm.trans e)
    · have hmax := le_antisymm (show max s t ≤ (1 : unitInterval) from le_top) hu.2
      rcases max_choice s t with e | e
      · exact Or.inl (hmax.symm.trans e)
      · exact Or.inr (hmax.symm.trans e)
  refine ⟨B ∪ D.arc (E k) '' I, union_subset core ?_, Or.inl b0,
    Or.inr ⟨t,ht,rfl⟩, IsPreconnected.union (D.arc (E k) s) hs ⟨s,hI,rfl⟩
      (isPreconnected_range (D.arc _).continuous)
      (isPreconnected_Icc.image _ (D.arc _).continuous.continuousOn)⟩
  rintro _ ⟨u,hu,rfl⟩
  refine ⟨mem_iUnion.mpr ⟨k,u,rfl⟩, fun hit => ?_⟩
  rcases ends u hu (D.rim_hit edges no hit) with rfl | rfl
  · exact (core hs).2 hit
  · exact ho hit

private noncomputable def middle : unitInterval := ⟨1/2, by norm_num, by norm_num⟩

private theorem middle_interior : ¬ (middle = 0 ∨ middle = 1) := by
  rintro (h | h) <;> have e := congrArg Subtype.val h <;> norm_num [middle] at e

private abbrev Differs (p q : Fin n → Fin m) : Prop := ∃ j, ∀ k, q k ≠ p j

private theorem distinct {E : Fin m → G.Dart} {p q : Fin n → Fin m}
    (edges : ∀ j k, (E j).edge = (E k).edge → j = k) (h : Differs p q) :
    D.picture (E ∘ p) ≠ D.picture (E ∘ q) := by
  intro heq
  obtain ⟨j,hj⟩ := h
  have hx : D.arc (E (p j)) middle ∈ D.picture (E ∘ p) :=
    mem_iUnion.mpr ⟨j,middle,rfl⟩
  rw [heq] at hx
  exact middle_interior (D.rim_hit edges (fun ⟨k,hk⟩ => hj k hk) hx)

/-- Three rims share the arc indexed by b. Compactness of the other arcs
gives a neighborhood of its midpoint meeting only this arc. -/
private theorem obstruction (D : SphereDrawing G) (E : Fin m → G.Dart)
    (edges : ∀ j k, (E j).edge = (E k).edge → j = k)
    (p q w : Fin n → Fin m) (r s t b : Fin m)
    (hp : Rim E p r) (hq : Rim E q s) (hw : Rim E w t)
    (hpq : Differs p q) (hpw : Differs p w) (hqw : Differs q w)
    (bp : ∃ j, p j = b) (bq : ∃ j, q j = b) (bw : ∃ j, w j = b) : False := by
  let x := D.arc (E b) middle
  let Z := ⋃ k : {k // k ≠ b}, range (D.arc (E k.val))
  have hZ : IsClosed Z :=
    isClosed_iUnion_of_finite fun k => (isCompact_range (D.arc (E k.val)).continuous).isClosed
  have hx : x ∈ Zᶜ := by
    intro hit
    obtain ⟨k,u,hu⟩ := mem_iUnion.mp hit
    exact middle_interior (D.meet (E b) (E k.val) (fun eq => k.property (edges _ _ eq.symm))
      middle u hu.symm)
  have incl (a : Fin n → Fin m) (ha : ∃ j, a j = b) :
      range (D.arc (E b)) ⊆ D.picture (E ∘ a) := by
    obtain ⟨j,hj⟩ := ha
    rw [← hj]
    exact subset_iUnion (fun l => range (D.arc (E (a l)))) j
  have hb : x ∈ range (D.arc (E b)) := ⟨middle,rfl⟩
  have hloc : Zᶜ ∩ D.picture E ⊆ D.picture (E ∘ p) := by
    rintro y ⟨hy,hm⟩
    obtain ⟨k,hk⟩ := mem_iUnion.mp hm
    by_cases eq : k = b
    · subst k
      exact incl p bp hk
    · exact (hy (mem_iUnion.mpr ⟨⟨k,eq⟩,hk⟩)).elim
  obtain ⟨J⟩ := jordanDiskPair_of_isArcPolygon (D.polygon edges hp)
  obtain ⟨L⟩ := jordanDiskPair_of_isArcPolygon (D.polygon edges hq)
  obtain ⟨M⟩ := jordanDiskPair_of_isArcPolygon (D.polygon edges hw)
  exact no_three_jordan_curves_at_local_arc J L M
    (D.subpicture E p) (D.subpicture E q) (D.subpicture E w)
    (D.distinct edges hpq) (D.distinct edges hpw) (D.distinct edges hqw)
    (D.remainder edges hp) (D.remainder edges hq) (D.remainder edges hw)
    (incl q bq hb) (incl w bw hb) hZ.isOpen_compl hx hloc

/-- The first seven edges form the triangles 012, 013 and 014.
The edges opposite these triangles have indices 8, 9 and 7, respectively. -/
private def completeEdges : Fin 10 → K5.Dart :=
  ![⟨(0,1),by decide⟩, ⟨(1,2),by decide⟩, ⟨(2,0),by decide⟩,
    ⟨(1,3),by decide⟩, ⟨(3,0),by decide⟩, ⟨(1,4),by decide⟩,
    ⟨(4,0),by decide⟩, ⟨(2,3),by decide⟩, ⟨(3,4),by decide⟩, ⟨(4,2),by decide⟩]

theorem no_K5 (S : SphereDrawing K5) : False := by
  apply S.obstruction completeEdges (n := 3) _ ![0,1,2] ![0,3,4] ![0,5,6] 8 9 7 0
  all_goals decide

private def lr (a b : Fin 3) : K33.Dart :=
  ⟨(Sum.inl a, Sum.inr b), by simp [K33]⟩

/-- Three quadrilaterals share the edge joining the vertices numbered 0.
The opposite edges have indices 8, 7 and 4, respectively. -/
private def bipartiteEdges : Fin 9 → K33.Dart :=
  ![lr 0 0, (lr 1 0).symm, lr 1 1, (lr 0 1).symm, lr 1 2,
    (lr 0 2).symm, (lr 2 0).symm, lr 2 1, lr 2 2]

theorem no_K33 (S : SphereDrawing K33) : False := by
  apply S.obstruction bipartiteEdges (n := 4) _ ![0,1,2,3] ![0,1,4,5] ![0,6,7,3] 8 7 4 0
  all_goals decide

end SphereDrawing

/-- Embeddability of the whole graph realization into the unit sphere. -/
def SphereEmbeddable {V : Type*} [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ i : GraphRealization G → StandardSphere, Topology.IsEmbedding i

section
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- A subdivision model supplies a drawing of the forbidden graph by arcs.
Edges outside the model play no role in the separation argument. -/
theorem no_K33_of_sphere_embedding (i : GraphRealization G → StandardSphere)
    (hi : Topology.IsEmbedding i) : ¬ HasTopologicalMinor G K33 := by
  classical
  rintro ⟨M⟩
  obtain ⟨D⟩ := SphereDrawing.of_model M (sphereDrawingOfEmbedding i hi)
  exact D.no_K33

theorem no_K5_of_sphere_embedding (i : GraphRealization G → StandardSphere)
    (hi : Topology.IsEmbedding i) : ¬ HasTopologicalMinor G K5 := by
  classical
  rintro ⟨M⟩
  obtain ⟨D⟩ := SphereDrawing.of_model M (sphereDrawingOfEmbedding i hi)
  exact D.no_K5

/-- An embedding of the graph realization excludes both forbidden subdivisions.
No connectivity or rotation system on the host graph is required. -/
theorem isPlanar_of_sphere_embedding (i : GraphRealization G → StandardSphere)
    (hi : Topology.IsEmbedding i) : IsPlanar G :=
  (GraphFormalization.kuratowski_characterization G).mpr
    ⟨no_K33_of_sphere_embedding i hi, no_K5_of_sphere_embedding i hi⟩

/-- Sphere embeddability implies componentwise combinatorial planarity. -/
theorem SphereEmbeddable.isPlanar (h : SphereEmbeddable G) : IsPlanar G := by
  obtain ⟨i, hi⟩ := h
  exact isPlanar_of_sphere_embedding i hi

/-- A finite graph admitting a topological embedding in the sphere is five-colorable. -/
theorem fiveColorable_of_sphereEmbeddable (h : SphereEmbeddable G) : G.Colorable 5 := by
  classical
  exact h.isPlanar.fiveColorable

/-- In a sphere embedding of a finite three-vertex-connected graph, a cycle is
peripheral exactly when its trace bounds a complementary region. The embedding
supplies planarity, and the Jordan disk pairs come from the sphere theorem. -/
theorem isPeripheralWalk_iff_exists_region_of_embedding
    (hG : ThreeVertexConnected G) {v : V} (p : G.Walk v v) (hp : p.IsCycle)
    (i : GraphRealization G → StandardSphere) (hi : Topology.IsEmbedding i) :
    IsPeripheralWalk G p ↔ ∃ U : ComplementRegion (Set.range i),
      closure U.1 ∩ Set.range i = i '' edgeTrace (G := G) p.edgeSet := by
  classical
  obtain ⟨S⟩ := rotation_of_threeVertexConnected_of_isPlanar hG (isPlanar_of_sphere_embedding i hi)
  exact isPeripheralWalk_iff_exists_region hG S p hp i hi
    (fun _ h => jordanDiskPair_of_isArcPolygon h)

/-- Whitney uniqueness for two arbitrary sphere embeddings of a finite
three-vertex-connected graph. The first embedding supplies planarity. -/
theorem whitney_sphere_unique_of_embeddings (hG : ThreeVertexConnected G)
    (i j : GraphRealization G → StandardSphere) (hi : Topology.IsEmbedding i)
    (hj : Topology.IsEmbedding j) :
    ∃ H : StandardSphere ≃ₜ StandardSphere, ∀ z, H (i z) = j z := by
  classical
  exact whitney_sphere_unique_of_isPlanar hG (isPlanar_of_sphere_embedding i hi) i j hi hj

end
end GraphFormalization.Whitney.FaceOrbit.FaceRealization
