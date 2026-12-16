import GraphFormalization.Topology.TuttePeripheral
import GraphFormalization.Coloring.FiveColor.PortPlacement
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.Set.Card
import Mathlib.Logic.Relation

/-!
# Facial chords and local orientation

A chord and its crossing ear determine a subgraph whose rank and face incidences
constrain the local rotations.
-/

/-! ## Preservation of face orbits under restriction -/

section

/-! A face survives restriction to a subgraph containing all its darts. -/

namespace GraphFormalization
namespace FiveColor
namespace OneEdgeRotation

open SimpleGraph
universe u

variable {V : Type u}
variable {G : SimpleGraph V} [DecidableRel G.Adj]
/-- Lifting a dart from a smaller graph is injective. -/
theorem liftDartOfLE_injective
    {G K : SimpleGraph V} (hKG : K ≤ G) :
    Function.Injective (liftDartOfLE hKG) := by
  intro q r h

  have hprod :
      (liftDartOfLE hKG q).toProd =
        (liftDartOfLE hKG r).toProd :=
    congrArg (fun d : G.Dart => d.toProd) h

  apply SimpleGraph.Dart.toProd_injective
  simpa only [liftDartOfLE_toProd] using hprod

/-- A face step survives a deletion chain whenever its two darts survive. -/
theorem RotationDeletionReach.facePerm_apply_of_source_apply
    [Fintype V] [DecidableEq V]
    {G K : SimpleGraph V}
    {R : RotationSystem G} {S : RotationSystem K}
    (hReach : RotationDeletionReach G R K S)
    (q r : K.Dart)
    (hSource :
      R.facePerm (liftDartOfLE hReach.target_le_source q) =
        liftDartOfLE hReach.target_le_source r) :
    S.facePerm q = r := by
  have hSourceRotation :
      R.rotation
          (liftDartOfLE hReach.target_le_source q.symm) =
        liftDartOfLE hReach.target_le_source r := by
    calc
      R.rotation (liftDartOfLE hReach.target_le_source q.symm) =
          R.rotation
            ((liftDartOfLE hReach.target_le_source q).symm) := by
        rw [liftDartOfLE_symm]
      _ = liftDartOfLE hReach.target_le_source r := by
        simpa only [RotationSystem.facePerm_apply] using hSource
  have hNew : S.rotation q.symm = r :=
    hReach.rotation_apply_of_source_apply q.symm r hSourceRotation
  simpa only [RotationSystem.facePerm_apply] using hNew

/-- A surviving face step is unchanged by canonical restriction to a spanning
subgraph. -/
theorem spanningSubgraphRotation_facePerm_apply_of_source_apply
    [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : RotationSystem G)
    (K : SimpleGraph V) [DecidableRel K.Adj]
    (hKG : K ≤ G) (q r : K.Dart)
    (hSource :
      R.facePerm (liftDartOfLE hKG q) = liftDartOfLE hKG r) :
    (spanningSubgraphRotation G R K hKG).facePerm q = r := by
  have hReach := spanningSubgraphRotation_reachable G R K hKG
  have hle : hReach.target_le_source = hKG := Subsingleton.elim _ _
  apply hReach.facePerm_apply_of_source_apply q r
  simpa only [hle] using hSource

/-- A face survives restriction if the subgraph retains all its boundary darts. -/
def OldFaceDartsSurvive
    {G K : SimpleGraph V}
    (hKG : K ≤ G) (R : RotationSystem G) (f : R.Face) : Prop :=
  ∀ d : G.Dart, R.faceOfDart d = f →
    ∃ q : K.Dart, liftDartOfLE hKG q = d

/-- Under survival of the whole old boundary, any forward iterate of the
new face permutation agrees with the corresponding old iterate. -/
theorem RotationDeletionReach.facePerm_pow_lift_of_oldFace
    [Fintype V] [DecidableEq V]
    {G K : SimpleGraph V}
    {R : RotationSystem G} {S : RotationSystem K}
    (hReach : RotationDeletionReach G R K S)
    (f : R.Face)
    (hSurvive : OldFaceDartsSurvive hReach.target_le_source R f)
    (q : K.Dart)
    (hq : R.faceOfDart (liftDartOfLE hReach.target_le_source q) = f)
    (n : ℕ) :
    liftDartOfLE hReach.target_le_source ((S.facePerm ^ n) q) =
      (R.facePerm ^ n) (liftDartOfLE hReach.target_le_source q) := by
  let lift := liftDartOfLE hReach.target_le_source
  have hOldFace :
      ∀ m : ℕ, R.faceOfDart ((R.facePerm ^ m) (lift q)) = f := by
    intro m
    induction m with
    | zero => simpa [lift] using hq
    | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact (R.faceOfDart_facePerm _).trans ih
  induction n with
  | zero => simp
  | succ n ih =>
      have hCurrentFace :
          R.faceOfDart (lift ((S.facePerm ^ n) q)) = f := (congrArg R.faceOfDart ih).trans (hOldFace n)
      obtain ⟨r, hr⟩ := hSurvive
        (R.facePerm (lift ((S.facePerm ^ n) q)))
        ((R.faceOfDart_facePerm _).trans hCurrentFace)
      have hNext : S.facePerm ((S.facePerm ^ n) q) = r :=
        hReach.facePerm_apply_of_source_apply _ r hr.symm
      calc
        lift ((S.facePerm ^ (n + 1)) q) =
            lift (S.facePerm ((S.facePerm ^ n) q)) := by
              rw [pow_succ', Equiv.Perm.mul_apply]
        _ = lift r := congrArg lift hNext
        _ = R.facePerm (lift ((S.facePerm ^ n) q)) := hr
        _ = R.facePerm ((R.facePerm ^ n) (lift q)) :=
              congrArg R.facePerm ih
        _ = (R.facePerm ^ (n + 1)) (lift q) := by
              rw [pow_succ', Equiv.Perm.mul_apply]

/-- An entire old face orbit remains one face orbit after deletion; this is
stronger than merely preserving its individual successors. -/
theorem RotationDeletionReach.same_newFace_of_same_oldFace
    [Fintype V] [DecidableEq V]
    {G K : SimpleGraph V}
    {R : RotationSystem G} {S : RotationSystem K}
    (hReach : RotationDeletionReach G R K S)
    (f : R.Face)
    (hSurvive : OldFaceDartsSurvive hReach.target_le_source R f)
    (q r : K.Dart)
    (hq : R.faceOfDart (liftDartOfLE hReach.target_le_source q) = f)
    (hr : R.faceOfDart (liftDartOfLE hReach.target_le_source r) = f) :
    S.faceOfDart q = S.faceOfDart r := by
  classical
  let lift := liftDartOfLE hReach.target_le_source
  have hOldOrbit : R.facePerm.SameCycle (lift q) (lift r) :=
    Quotient.exact (hq.trans hr.symm)
  obtain ⟨n, hn⟩ := hOldOrbit.exists_nat_pow_eq
  have hIter :=
    hReach.facePerm_pow_lift_of_oldFace f hSurvive q hq n
  have hNewPow : (S.facePerm ^ n) q = r :=
    (liftDartOfLE_injective hReach.target_le_source) (hIter.trans hn)
  apply Quotient.sound
  refine ⟨(n : ℤ), ?_⟩
  simpa only [zpow_natCast] using hNewPow


/-- No newly joined dart can enter the preserved face: the *reverse*
face-orbit implication follows from iteration compatibility. -/
theorem RotationDeletionReach.oldFace_of_same_newFace
    [Fintype V] [DecidableEq V]
    {G K : SimpleGraph V}
    {R : RotationSystem G} {S : RotationSystem K}
    (hReach : RotationDeletionReach G R K S)
    (f : R.Face)
    (hSurvive : OldFaceDartsSurvive hReach.target_le_source R f)
    (q r : K.Dart)
    (hq : R.faceOfDart (liftDartOfLE hReach.target_le_source q) = f)
    (hsame : S.faceOfDart q = S.faceOfDart r) :
    R.faceOfDart (liftDartOfLE hReach.target_le_source r) = f := by
  classical

  letI : Finite K.Dart :=
    Finite.of_injective
      (fun d : K.Dart => d.toProd)
      (SimpleGraph.Dart.toProd_injective)

  let lift := liftDartOfLE hReach.target_le_source

  have hOrbit : S.facePerm.SameCycle q r :=
    Quotient.exact hsame

  obtain ⟨n, hn⟩ := hOrbit.exists_nat_pow_eq

  have hIter :=
    hReach.facePerm_pow_lift_of_oldFace
      f hSurvive q hq n

  have hOldFace :
      ∀ m : ℕ,
        R.faceOfDart ((R.facePerm ^ m) (lift q)) = f := by
    intro m
    induction m with
    | zero =>
        simpa [lift] using hq
    | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact (R.faceOfDart_facePerm _).trans ih

  have hLift :
      lift r = (R.facePerm ^ n) (lift q) := by
    calc
      lift r = lift ((S.facePerm ^ n) q) :=
        congrArg lift hn.symm
      _ = (R.facePerm ^ n) (lift q) := hIter

  exact (congrArg R.faceOfDart hLift).trans (hOldFace n)

/-- The original face is *exactly* one face in the restricted rotation,
provided all its old darts survive. This controls both the absence of face
splitting and the absence of unexpected new darts in that face. -/
theorem RotationDeletionReach.sourceFace_iff_targetFace
    [Fintype V] [DecidableEq V]
    {G K : SimpleGraph V}
    {R : RotationSystem G} {S : RotationSystem K}
    (hReach : RotationDeletionReach G R K S)
    (f : R.Face)
    (hSurvive : OldFaceDartsSurvive hReach.target_le_source R f)
    (q0 : K.Dart)
    (hq0 : R.faceOfDart
      (liftDartOfLE hReach.target_le_source q0) = f)
    (q : K.Dart) :
    R.faceOfDart (liftDartOfLE hReach.target_le_source q) = f ↔
      S.faceOfDart q = S.faceOfDart q0 := by
  constructor
  · intro hq
    exact hReach.same_newFace_of_same_oldFace f hSurvive
      q q0 hq hq0
  · intro hq
    exact hReach.oldFace_of_same_newFace f hSurvive
      q0 q hq0 hq.symm

/-- Main application: the chosen face's *degree* is unchanged when deleting
any collection of other edges, provided its own entire dart orbit survives.
This bypasses a separate induction over deleted edges. -/
theorem RotationDeletionReach.faceDegree_eq_of_oldFaceDartsSurvive
    [Fintype V] [DecidableEq V]
    {G K : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel K.Adj]
    {R : RotationSystem G} {S : RotationSystem K}
    (hReach : RotationDeletionReach G R K S)
    (f : R.Face)
    (hSurvive : OldFaceDartsSurvive hReach.target_le_source R f)
    (q0 : K.Dart)
    (hq0 : R.faceOfDart
      (liftDartOfLE hReach.target_le_source q0) = f) :
    S.faceDegree (S.faceOfDart q0) = R.faceDegree f := by
  classical
  let lift := liftDartOfLE hReach.target_le_source
  letI : Fintype (R.BoundaryDart f) := Fintype.ofFinite _
  letI : Fintype (S.BoundaryDart (S.faceOfDart q0)) := Fintype.ofFinite _
  let Eold :
      {q : K.Dart // R.faceOfDart (lift q) = f} ≃
        R.BoundaryDart f :=
    { toFun := fun q => ⟨lift q.1, q.2⟩
      invFun := fun d =>
        ⟨Classical.choose (hSurvive d.1 d.2), by
          have h :=
            Classical.choose_spec (hSurvive d.1 d.2)
          exact (congrArg R.faceOfDart h).trans d.2⟩
      left_inv := by
        intro q
        apply Subtype.ext
        apply liftDartOfLE_injective hReach.target_le_source
        exact Classical.choose_spec (hSurvive (lift q.1) q.2)
      right_inv := by
        intro d
        apply Subtype.ext
        exact Classical.choose_spec (hSurvive d.1 d.2) }
  let Enew :
      {q : K.Dart // R.faceOfDart (lift q) = f} ≃
        S.BoundaryDart (S.faceOfDart q0) :=
    { toFun := fun q =>
        ⟨q.1, (hReach.sourceFace_iff_targetFace f hSurvive q0 hq0 q.1).1 q.2⟩
      invFun := fun q =>
        ⟨q.1, (hReach.sourceFace_iff_targetFace f hSurvive q0 hq0 q.1).2 q.2⟩
      left_inv := by intro q; apply Subtype.ext; rfl
      right_inv := by intro q; apply Subtype.ext; rfl }
  have hcard :
      Fintype.card (R.BoundaryDart f) =
        Fintype.card (S.BoundaryDart (S.faceOfDart q0)) :=
    Fintype.card_congr (Eold.symm.trans Enew)
  simpa only [RotationSystem.faceDegree] using hcard.symm


/-- The face-survival condition is simply edge containment; no separate
hypothesis about individual directed orientations is needed. -/
theorem oldFaceDartsSurvive_of_boundaryEdges_le
    {G K : SimpleGraph V}
    (hKG : K ≤ G) (R : RotationSystem G) (f : R.Face)
    (hEdges : ∀ d : G.Dart,
      R.faceOfDart d = f → d.edge ∈ K.edgeSet) :
    OldFaceDartsSurvive hKG R f := by
  intro d hd
  let q : K.Dart :=
    ⟨d.toProd, by simpa [SimpleGraph.Dart.edge] using hEdges d hd⟩
  refine ⟨q, ?_⟩
  apply SimpleGraph.Dart.toProd_injective
  rfl

/-- Retaining every dart of a face preserves a face of the same degree under
canonical restriction. -/
theorem spanningSubgraphRotation_preserves_faceDegree
    [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : RotationSystem G)
    (K : SimpleGraph V) [DecidableRel K.Adj]
    (hKG : K ≤ G) (f : R.Face)
    (hEdges : ∀ d : G.Dart,
      R.faceOfDart d = f → d.edge ∈ K.edgeSet)
    (d0 : R.BoundaryDart f) :
    ∃ q0 : K.Dart,
      (spanningSubgraphRotation G R K hKG).faceDegree
        ((spanningSubgraphRotation G R K hKG).faceOfDart q0) =
        R.faceDegree f := by
  let hReach := spanningSubgraphRotation_reachable G R K hKG
  have hle : hReach.target_le_source = hKG := Subsingleton.elim _ _
  have hSurvive : OldFaceDartsSurvive hReach.target_le_source R f := by
    rw [hle]
    exact oldFaceDartsSurvive_of_boundaryEdges_le hKG R f hEdges
  obtain ⟨q0, hq0⟩ := hSurvive d0.1 d0.2
  have hq0f : R.faceOfDart
      (liftDartOfLE hReach.target_le_source q0) = f := by
    rw [hq0]
    exact d0.2
  exact ⟨q0,
    hReach.faceDegree_eq_of_oldFaceDartsSurvive f hSurvive q0 hq0f⟩



open GraphFormalization.Whitney.FaceOrbit

variable [Fintype V] [DecidableEq V]

/-- The smallest edge graph needed for the hypothetical facial chord:
    the old facial cycle, the chord itself, and the crossing path. -/
def facialChordCoreGraph
    (R : RotationSystem G) (f : R.Face)
    (d : R.BoundaryDart f) (e : G.Dart)
    {u v : V} (T : G.Walk u v) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet
    ((faceBoundaryWalk R f d).edgeSet ∪ T.edgeSet ∪ {e.edge})

/-- Every edge of the core graph is an edge of the ambient graph. -/
theorem facialChordCoreGraph_le
    (R : RotationSystem G) (f : R.Face)
    (d : R.BoundaryDart f) (e : G.Dart)
    {u v : V} (T : G.Walk u v) :
    facialChordCoreGraph R f d e T ≤ G := by
  unfold facialChordCoreGraph
  apply (SimpleGraph.fromEdgeSet_le G).2
  intro a ha
  have ha' : a ∈
      ((faceBoundaryWalk R f d).edgeSet ∪ T.edgeSet ∪ {e.edge}) := ha.1
  rcases ha' with (hC | hT) | he
  · exact (faceBoundaryWalk R f d).edges_subset_edgeSet
      (SimpleGraph.Walk.mem_edgeSet.mp hC)
  · exact T.edges_subset_edgeSet
      (SimpleGraph.Walk.mem_edgeSet.mp hT)
  · have heq : a = e.edge := Set.mem_singleton_iff.mp he
    subst a
    exact e.adj

/-- Every boundary edge of the chosen old face is still in the core graph. -/
theorem facialChordCoreGraph_contains_face_edge
    (R : RotationSystem G) (f : R.Face)
    (d : R.BoundaryDart f) (e : G.Dart)
    {u v : V} (T : G.Walk u v)
    (a : G.Dart) (ha : R.faceOfDart a = f) :
    a.edge ∈ (facialChordCoreGraph R f d e T).edgeSet := by
  have hC : a.edge ∈ (faceBoundaryWalk R f d).edgeSet := by
    rw [faceBoundaryWalk_edgeSet_eq]
    exact ⟨⟨a, ha⟩, rfl⟩
  have hG : a.edge ∈ G.edgeSet := a.adj
  have hdiag : a.edge ∉ Sym2.diagSet := by
    simpa only [Sym2.mem_diagSet] using
      (G.not_isDiag_of_mem_edgeSet hG)
  change a.edge ∈
    (SimpleGraph.fromEdgeSet
      ((faceBoundaryWalk R f d).edgeSet ∪ T.edgeSet ∪ {e.edge})).edgeSet
  rw [SimpleGraph.edgeSet_fromEdgeSet]
  exact ⟨Or.inl (Or.inl hC), hdiag⟩

/-- The hypothetically existing chord is an actual edge of the core graph. -/
theorem facialChordCoreGraph_contains_chord
    (R : RotationSystem G) (f : R.Face)
    (d : R.BoundaryDart f) (e : G.Dart)
    {u v : V} (T : G.Walk u v) :
    e.edge ∈ (facialChordCoreGraph R f d e T).edgeSet := by
  have hdiag : e.edge ∉ Sym2.diagSet := by
    simpa only [Sym2.mem_diagSet] using
      (G.not_isDiag_of_mem_edgeSet
        (show e.edge ∈ G.edgeSet from e.adj))
  change e.edge ∈
    (SimpleGraph.fromEdgeSet
      ((faceBoundaryWalk R f d).edgeSet ∪ T.edgeSet ∪ {e.edge})).edgeSet
  rw [SimpleGraph.edgeSet_fromEdgeSet]
  exact ⟨Or.inr (by simp), hdiag⟩

/-- All edges of the crossing path are also actual core edges. -/
theorem facialChordCoreGraph_contains_crossing_edge
    (R : RotationSystem G) (f : R.Face)
    (d : R.BoundaryDart f) (e : G.Dart)
    {u v : V} (T : G.Walk u v)
    {a : Sym2 V} (ha : a ∈ T.edgeSet) :
    a ∈ (facialChordCoreGraph R f d e T).edgeSet := by
  have hG : a ∈ G.edgeSet := T.edges_subset_edgeSet (SimpleGraph.Walk.mem_edgeSet.mp ha)
  have hdiag : a ∉ Sym2.diagSet := by
    simpa only [Sym2.mem_diagSet] using
      (G.not_isDiag_of_mem_edgeSet hG)
  change a ∈
    (SimpleGraph.fromEdgeSet
      ((faceBoundaryWalk R f d).edgeSet ∪ T.edgeSet ∪ {e.edge})).edgeSet
  rw [SimpleGraph.edgeSet_fromEdgeSet]
  exact ⟨Or.inl (Or.inr ha), hdiag⟩

/-- Deleting all edges outside the core preserves the chosen face and its degree. -/
theorem facialChordCoreGraph_preserves_faceDegree
    {V : Type u} {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype V] [DecidableEq V]
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (R : RotationSystem G) (f : R.Face)
    (d : R.BoundaryDart f) (e : G.Dart)
    {u v : V} (T : G.Walk u v)
    [DecidableRel (facialChordCoreGraph R f d e T).Adj] :
    ∃ q0 : (facialChordCoreGraph R f d e T).Dart,
      (spanningSubgraphRotation G R
        (facialChordCoreGraph R f d e T)
        (facialChordCoreGraph_le R f d e T)).faceDegree
          ((spanningSubgraphRotation G R
            (facialChordCoreGraph R f d e T)
            (facialChordCoreGraph_le R f d e T)).faceOfDart q0) =
        R.faceDegree f := by
  classical
  exact spanningSubgraphRotation_preserves_faceDegree
    G R
    (facialChordCoreGraph R f d e T)
    (facialChordCoreGraph_le R f d e T)
    f
    (by
      intro a ha
      exact facialChordCoreGraph_contains_face_edge
        R f d e T a ha)
    d

/-! Connected spanning subgraphs inherit the spherical rotation produced by `spanningSubgraphRotation`. -/

/-- Deleting one edge whose removal leaves the same connected active support
preserves the sphere equation for the existing `rotationSystemAfterDartDeletion`.
Unlike `SphericalRotationSystem.deleteEdge`, this uses the *same* one-edge
rotation as `RotationDeletionReach.delete`. -/
noncomputable def sphericalDeletedRotationSystem
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (S : SphericalRotationSystem G)
    (d : G.Dart)
    (hconn : PreconnectedOnSupport
      (G.deleteEdges ({d.edge} : Set (Sym2 V))))
    (hsupp :
      (G.deleteEdges ({d.edge} : Set (Sym2 V))).support = G.support)
    (hcard : 3 ≤ G.support.ncard) :
    SphericalRotationSystem
      (G.deleteEdges ({d.edge} : Set (Sym2 V))) := by
  classical
  let e : G.edgeSet := ⟨d.edge, d.adj⟩
  have he : (e : Sym2 V) ∉
      (G.deleteEdges ({d.edge} : Set (Sym2 V))).edgeSet := by
    intro h
    have hAdj :
        (G.deleteEdges ({d.edge} : Set (Sym2 V))).Adj d.fst d.snd := by
      simp [e] at h
    have hNot : d.edge ∉ ({d.edge} : Set (Sym2 V)) :=
      (SimpleGraph.deleteEdges_adj.mp hAdj).2
    exact hNot (by simp)
  have hsep := S.extraEdge_separatesFaces
    (SimpleGraph.deleteEdges_le ({d.edge} : Set (Sym2 V)))
    hconn hsupp e he
  have hfaces :
      S.rotation.faceOfDart d.symm ≠ S.rotation.faceOfDart d := by
    intro hEq
    have hsame : S.rotation.facePerm.SameCycle d d.symm :=
      Quotient.exact hEq.symm
    let q : G.Dart := SimpleGraph.dartOfEdge G e
    have hqedge : q.edge = d.edge := by
      simpa only [q, e] using SimpleGraph.dartOfEdge_edge G e
    have hcases : q = d ∨ q = d.symm :=
      (SimpleGraph.dart_edge_eq_iff q d).mp hqedge
    apply hsep
    change S.rotation.facePerm.SameCycle q q.symm
    rcases hcases with h | h
    · rw [h]
      exact hsame
    · rw [h]
      simpa only [SimpleGraph.Dart.symm_symm] using hsame.symm
  refine {
    rotation := rotationSystemAfterDartDeletion S.rotation d
    preconnectedOnSupport := hconn
    euler := ?_
    facePerm_sq_ne_self := ?_
  }
  · have hOld := S.euler_edgeFinset
    have hEdge := deletedEdgeCard_add_one (G := G) d
    have hFace :=
      deletedFaceCard_add_one_eq_of_distinct_incident_faces
        S.rotation d hfaces

    have hEdgeCard :
        Nat.card (G.deleteEdges ({d.edge} : Set (Sym2 V))).edgeSet =
          (G.deleteEdges ({d.edge} : Set (Sym2 V))).edgeFinset.card := by
      rw [Nat.card_eq_fintype_card]
      exact SimpleGraph.card_edgeSet
    have hFaceCard :
        Nat.card (rotationSystemAfterDartDeletion S.rotation d).Face =
          (rotationSystemAfterDartDeletion S.rotation d).faceCard := by
      rw [Nat.card_eq_fintype_card]
      rfl
    rw [hEdgeCard, hFaceCard, hsupp]
    change
      (G.deleteEdges ({d.edge} : Set (Sym2 V))).edgeFinset.card + 2 =
        G.support.ncard +
          (rotationSystemAfterDartDeletion S.rotation d).faceCard
    omega
  · intro q
    exact RotationSystem.facePerm_sq_ne_self_of_preconnectedOnSupport
      (rotationSystemAfterDartDeletion S.rotation d)
      hconn (by rwa [hsupp]) q




/-- Along an *actual deletion chain*, a spherical rotation remains spherical
provided its final graph is connected and has all the original active
vertices.  This proves rotation compatibility, not merely existence. -/
theorem RotationDeletionReach.spherical_of_connected_spanning
    {V : Type u} [Fintype V] [DecidableEq V]
    [Fintype V] [DecidableEq V]
    {G K : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel K.Adj]
    {R : RotationSystem G} {T : RotationSystem K}
    (hReach : RotationDeletionReach G R K T)
    (S : SphericalRotationSystem G)
    (hR : S.rotation = R)
    (hconn : PreconnectedOnSupport K)
    (hsupp : K.support = G.support)
    (hcard : 3 ≤ G.support.ncard) :
    ∃ S' : SphericalRotationSystem K, S'.rotation = T := by
  classical
  revert hcard hsupp hconn hR S
  induction hReach with
  | refl _ =>
      intro S hR hconn hsupp hcard
      exact ⟨S, hR⟩
  | @delete H R₀ T₀ instH hPrev d ih =>
      intro S hR hconn hsupp hcard
      let K : SimpleGraph V :=
        H.deleteEdges ({d.edge} : Set (Sym2 V))
      have hKH : K ≤ H :=
        SimpleGraph.deleteEdges_le ({d.edge} : Set (Sym2 V))
      have hHG : H ≤ G := hPrev.target_le_source
      have hsuppH : H.support = G.support := by
        apply Set.Subset.antisymm
        · exact SimpleGraph.support_mono hHG
        · rw [← hsupp]
          exact SimpleGraph.support_mono hKH
      have hconnH : PreconnectedOnSupport H := by
        intro x y hx hy
        have hxK : x ∈ K.support := by
          rw [hsupp, ← hsuppH]
          exact hx
        have hyK : y ∈ K.support := by
          rw [hsupp, ← hsuppH]
          exact hy
        exact (H.reachable_iff_reflTransGen x y).2
          (((K.reachable_iff_reflTransGen x y).1
            (hconn x y hxK hyK)).mono hKH)
      obtain ⟨SH, hSH⟩ := ih S hR hconnH hsuppH hcard
      have hsuppDel : K.support = H.support := hsupp.trans hsuppH.symm
      have hcardH : 3 ≤ H.support.ncard := by
        rwa [hsuppH]
      let SK := sphericalDeletedRotationSystem SH d
        hconn hsuppDel hcardH
      refine ⟨SK, ?_⟩
      change rotationSystemAfterDartDeletion SH.rotation d =
        rotationSystemAfterDartDeletion T₀ d
      exact congrArg (fun r => rotationSystemAfterDartDeletion r d) hSH

/-- The requested spherical structure is on the *canonical* restricted
rotation, so it can be combined with face-degree preservation. -/
noncomputable def sphericalSpanningSubgraphRotation
    [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : SphericalRotationSystem G)
    (K : SimpleGraph V) [DecidableRel K.Adj]
    (hKG : K ≤ G)
    (hconn : PreconnectedOnSupport K)
    (hsupp : K.support = G.support)
    (hcard : 3 ≤ G.support.ncard) :
    SphericalRotationSystem K := by
  classical

  have hExists :
      ∃ SK : SphericalRotationSystem K,
        SK.rotation =
          spanningSubgraphRotation G S.rotation K hKG :=
    RotationDeletionReach.spherical_of_connected_spanning
      (spanningSubgraphRotation_reachable G S.rotation K hKG)
      S rfl hconn hsupp hcard

  let SK : SphericalRotationSystem K :=
    Classical.choose hExists

  have hSK :
      SK.rotation =
        spanningSubgraphRotation G S.rotation K hKG :=
    Classical.choose_spec hExists

  exact {
    rotation := spanningSubgraphRotation G S.rotation K hKG
    preconnectedOnSupport := SK.preconnectedOnSupport
    euler := by
      simpa only [hSK] using SK.euler
    facePerm_sq_ne_self := by
      simpa only [hSK] using SK.facePerm_sq_ne_self
  }



open GraphFormalization.Whitney
open GraphFormalization.Whitney.FaceOrbit
/-- An edge joining two nonconsecutive vertices on a simple facial cycle
forces the corresponding face to have at least four darts. -/
theorem facialChord_faceDegree_ge_four
    (hG : ThreeVertexConnected G)
    (S : SphericalRotationSystem G)
    (f : S.rotation.Face)
    (d : S.rotation.BoundaryDart f)
    (e : G.Dart)
    (hc : IsFacialChord S.rotation f e) :
    4 ≤ S.rotation.faceDegree f := by
  classical
  obtain ⟨hx, P, Q, hPQ, _hP, _hQ, _hdis, hlenP, hlenQ, _hcover⟩ :=
    facialChord_ordered_long_arc_partition hG S f d e hc
  have hWalkLength :
      P.length + Q.length =
        (faceBoundaryWalk S.rotation f d).length := by
    have h := congrArg
      (fun w : G.Walk e.fst e.fst => w.length) hPQ
    simpa only [SimpleGraph.Walk.length_append,
      SimpleGraph.Walk.length_rotate] using h
  have hFaceLength :
      (faceBoundaryWalk S.rotation f d).length =
        S.rotation.faceDegree f := by
    rw [faceBoundaryWalk_length, boundaryNext_order_eq_faceDegree]
  omega

/-- The four-dart lower bound and Euler's inequality give the K₄ counting
obstruction. -/
theorem no_facial_chord_of_four_vertices_six_edges
    (hG : ThreeVertexConnected G)
    (S : SphericalRotationSystem G)
    (hV : G.support.ncard = 4)
    (hE : G.edgeFinset.card = 6)
    (f : S.rotation.Face)
    (d : S.rotation.BoundaryDart f)
    (e : G.Dart) :
    ¬ IsFacialChord S.rotation f e := by
  intro hc
  exact no_facial_quadrilateral_of_four_vertices_six_edges
    S hV hE f
    (facialChord_faceDegree_ge_four hG S f d e hc)

/-! Nonpositivity of the Euler characteristic propagates back along the deletions. -/

/-- A deletion-reachable sparse rotation with at most one face cannot
originate from a spherical rotation system. No connectedness or support
assumption is required on the target graph. -/
theorem no_sparse_oneFace_target_of_spherical_deletion
    {V : Type u} [Fintype V] [DecidableEq V]
    [Fintype V] [DecidableEq V]
    {G K : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel K.Adj]
    (S : SphericalRotationSystem G)
    (R : RotationSystem K)
    (hReach :
      GraphFormalization.FiveColor.OneEdgeRotation.RotationDeletionReach
        G S.rotation K R)
    (hEdges : K.edgeFinset.card = Fintype.card V + 1)
    (hFaces : R.faceCard ≤ 1) : False := by
  classical
  have hTarget :
      Fintype.card V + R.faceCard ≤ K.edgeFinset.card := by
    omega
  have hSource :
      Fintype.card V + S.rotation.faceCard ≤ G.edgeFinset.card :=
    GraphFormalization.FiveColor.OneEdgeRotation.eulerNonpositive_of_rotationDeletionReach
      hReach hTarget
  have hEuler := S.euler_edgeFinset
  have hSupport : G.support.ncard ≤ Fintype.card V := by
    simpa only [Nat.card_eq_fintype_card] using
      (Set.ncard_le_card G.support)
  omega

/-- The actual form to use after applying the finite-permutation
interlaced double-splice theorem: a single face-permutation orbit is enough.
This avoids creating a spherical structure on the target. -/
theorem no_interlaced_twoChord_rotation_of_spherical_deletion
    {V : Type u} [Fintype V] [DecidableEq V]
    [Fintype V] [DecidableEq V]
    {G K : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel K.Adj]
    (S : SphericalRotationSystem G)
    (R : RotationSystem K)
    (hReach :
      GraphFormalization.FiveColor.OneEdgeRotation.RotationDeletionReach
        G S.rotation K R)
    (hEdges : K.edgeFinset.card = Fintype.card V + 1)
    (hOneOrbit :
      ∀ q r : K.Dart, R.facePerm.SameCycle q r) : False := by
  classical

  have hOneNat : Nat.card R.Face ≤ 1 := by
    exact
      (GraphFormalization.FiveColor.CyclicFiveNeighbors.natCard_face_le_one_iff_all_sameCycle R).2
        hOneOrbit

  have hOne : R.faceCard ≤ 1 := by
    simpa only [RotationSystem.faceCard, Nat.card_eq_fintype_card]
      using hOneNat

  exact no_sparse_oneFace_target_of_spherical_deletion
    S R hReach hEdges hOne


/-! A facial cycle, a chord and a crossing path yield the Euler obstruction for a spanning subgraph of rank three. -/

/-- A connected spanning subgraph of a spherical ribbon graph with
`|E| = |support| + 2` has exactly four face-permutation orbits, for the
*canonical* deleted rotation (not just for some embedding). -/
theorem spanningSubgraphRotation_faceCard_eq_four_of_rankThree
    {V : Type u} [Fintype V] [DecidableEq V]
    [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : SphericalRotationSystem G)
    (K : SimpleGraph V) [DecidableRel K.Adj]
    (hKG : K ≤ G)
    (hconn : PreconnectedOnSupport K)
    (hsupp : K.support = G.support)
    (hcard : 3 ≤ G.support.ncard)
    (hRank : K.edgeFinset.card = K.support.ncard + 2) :
    (spanningSubgraphRotation G S.rotation K hKG).faceCard = 4 := by
  classical
  let SK : SphericalRotationSystem K :=
    sphericalSpanningSubgraphRotation G S K hKG hconn hsupp hcard
  have hEuler := SK.euler_edgeFinset
  change K.edgeFinset.card + 2 =
    K.support.ncard +
      (spanningSubgraphRotation G S.rotation K hKG).faceCard at hEuler
  omega

/-- Contradiction in the precise numerical form needed for the
four-alternating-attachment configuration. To finish no_facial_chord,
one must produce K and prove its face count is at most three. -/
theorem no_rankThree_spanning_at_most_three_faces
    {V : Type u} [Fintype V] [DecidableEq V]
    [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : SphericalRotationSystem G)
    (K : SimpleGraph V) [DecidableRel K.Adj]
    (hKG : K ≤ G)
    (hconn : PreconnectedOnSupport K)
    (hsupp : K.support = G.support)
    (hcard : 3 ≤ G.support.ncard)
    (hRank : K.edgeFinset.card = K.support.ncard + 2)
    (hFew : (spanningSubgraphRotation G S.rotation K hKG).faceCard ≤ 3) :
    False := by
  have hFour :=
    spanningSubgraphRotation_faceCard_eq_four_of_rankThree
      G S K hKG hconn hsupp hcard hRank
  omega



theorem facialChord_six_K4_branch_paths
    (hG : ThreeVertexConnected G)
    (S : SphericalRotationSystem G)
    (f : S.rotation.Face)
    (d : S.rotation.BoundaryDart f)
    (e : G.Dart)
    (hc : IsFacialChord S.rotation f e) :
    ∃ (u v : V)
      (A : G.Walk e.fst u) (B : G.Walk u e.snd)
      (C : G.Walk e.snd v) (D : G.Walk v e.fst)
      (T : G.Walk u v)
      (hx : e.fst ∈ (faceBoundaryWalk S.rotation f d).support),
      e.fst ≠ u ∧ e.fst ≠ e.snd ∧ e.fst ≠ v ∧
      u ≠ e.snd ∧ u ≠ v ∧ e.snd ≠ v ∧
      A.IsPath ∧ B.IsPath ∧ C.IsPath ∧ D.IsPath ∧ T.IsPath ∧
      (e.adj.toWalk).IsPath ∧
      (A.append B).append (C.append D) =
        (faceBoundaryWalk S.rotation f d).rotate e.fst hx ∧
      (A.append B).support.tail.Disjoint (C.append D).support.tail ∧
      (∀ z : V, z ∈ T.support →
        ((z ∈ A.support ∨ z ∈ B.support) ↔ z = u) ∧
        ((z ∈ C.support ∨ z ∈ D.support) ↔ z = v)) := by
  classical
  obtain ⟨hx, P, Q, u, v, T, hPQ, hP, hQ, hT,
      hdis, hu, hv, huv, _hTx, _hTy,
      hux, huy, hvx, hvy, hmeet⟩ :=
    facialChord_ordered_exact_crossing_path hG S f d e hc
  have huP : u ∈ P.support :=
    (SimpleGraph.Walk.mem_support_iff P).2 (Or.inr hu)
  have hvQ : v ∈ Q.support :=
    (SimpleGraph.Walk.mem_support_iff Q).2 (Or.inr hv)
  let A : G.Walk e.fst u := P.takeUntil u huP
  let B : G.Walk u e.snd := P.dropUntil u huP
  let C : G.Walk e.snd v := Q.takeUntil v hvQ
  let D : G.Walk v e.fst := Q.dropUntil v hvQ
  have hAB : A.append B = P := SimpleGraph.Walk.take_spec P huP
  have hCD : C.append D = Q := SimpleGraph.Walk.take_spec Q hvQ
  have hA : A.IsPath := hP.takeUntil huP
  have hB : B.IsPath := hP.dropUntil huP
  have hC : C.IsPath := hQ.takeUntil hvQ
  have hD : D.IsPath := hQ.dropUntil hvQ
  have hOrder :
      (A.append B).append (C.append D) =
        (faceBoundaryWalk S.rotation f d).rotate e.fst hx := by
    rw [hAB, hCD]
    exact hPQ
  have hDisjoint :
      (A.append B).support.tail.Disjoint (C.append D).support.tail := by
    rw [hAB, hCD]
    exact hdis
  have hAttachments :
      ∀ z : V, z ∈ T.support →
        ((z ∈ A.support ∨ z ∈ B.support) ↔ z = u) ∧
        ((z ∈ C.support ∨ z ∈ D.support) ↔ z = v) := by
    intro z hz
    have hABmem :
        z ∈ P.support ↔ z ∈ A.support ∨ z ∈ B.support := by
      rw [← hAB]
      exact SimpleGraph.Walk.mem_support_append_iff A B
    have hCDmem :
        z ∈ Q.support ↔ z ∈ C.support ∨ z ∈ D.support := by
      rw [← hCD]
      exact SimpleGraph.Walk.mem_support_append_iff C D
    exact ⟨hABmem.symm.trans (hmeet z hz).1,
      hCDmem.symm.trans (hmeet z hz).2⟩
  exact ⟨u, v, A, B, C, D, T, hx,
    hux.symm, e.snd_ne_fst.symm, hvx.symm,
    huy, huv, hvy.symm,
    hA, hB, hC, hD, hT,
    SimpleGraph.Walk.IsPath.of_adj e.adj,
    hOrder, hDisjoint, hAttachments⟩

theorem facialBoundary_isInduced_of_faceDegree_le_three
    (hG : ThreeVertexConnected G)
    (S : SphericalRotationSystem G)
    (f : S.rotation.Face)
    (d : S.rotation.BoundaryDart f)
    (hdeg : S.rotation.faceDegree f ≤ 3) :
    IsInducedCycleWalk G
      (faceBoundaryWalk S.rotation f d) := by
  apply
    (faceBoundaryWalk_isInduced_iff_noFacialChords
      hG S f d).2
  intro e hc
  have hfour :=
    facialChord_faceDegree_ge_four hG S f d e hc
  omega



/-- Incidence double counting rules out a K4 subdivision with a facial
boundary passing through all four branch vertices. This counts branch-vertex
incidences rather than the lengths of the six subdivided paths. -/
theorem k4_branch_face_incidence_impossible
    {B F : Type*} [Fintype B] [Fintype F]
    (incident : B → F → Prop)
    [DecidableRel incident]
    (hB : Fintype.card B = 4)
    (hF : Fintype.card F = 4)
    (hBranch : ∀ b : B,
      (Finset.univ.filter
        (fun f : F => incident b f)).card = 3)
    (hFace : ∀ f : F,
      3 ≤ (Finset.univ.filter
        (fun b : B => incident b f)).card)
    (f0 : F)
    (hAll : ∀ b : B, incident b f0) :
    False := by
  classical
  let nb : B → ℕ := fun b =>
    (Finset.univ.filter (fun f : F => incident b f)).card
  let nf : F → ℕ := fun f =>
    (Finset.univ.filter (fun b : B => incident b f)).card
  have hCount : (∑ b : B, nb b) = ∑ f : F, nf f := by
    dsimp [nb, nf]
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
  have hRow : (∑ b : B, nb b) = 12 := by
    calc
      (∑ b : B, nb b) = ∑ _b : B, (3 : ℕ) := by
        apply Finset.sum_congr rfl
        intro b _
        exact hBranch b
      _ = 12 := by simp [hB]
  have hf0 : nf f0 = 4 := by
    have heq :
        (Finset.univ.filter (fun b : B => incident b f0)) = Finset.univ := by
      ext b
      simp [hAll b]
    simp [nf, heq, hB]
  have hCol : (∑ f : F, (3 : ℕ)) < ∑ f : F, nf f := by
    apply Finset.sum_lt_sum
    · intro f _
      exact hFace f
    · exact ⟨f0, Finset.mem_univ _, by omega⟩
  have hThree : (∑ _f : F, (3 : ℕ)) = 12 := by
    simp [hF]
  omega



/-- Retaining every dart of an old face preserves its entire vertex boundary
under the canonical rotation restriction, not just its cardinality. -/
theorem spanningSubgraphRotation_preserves_boundaryVertices
    {V : Type u} [Fintype V] [DecidableEq V]
    [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : RotationSystem G)
    (K : SimpleGraph V) [DecidableRel K.Adj]
    (hKG : K ≤ G) (f : R.Face)
    (hEdges : ∀ a : G.Dart,
      R.faceOfDart a = f → a.edge ∈ K.edgeSet)
    (d0 : R.BoundaryDart f) :
    ∃ q0 : K.Dart,
      boundaryVertices (spanningSubgraphRotation G R K hKG)
          ((spanningSubgraphRotation G R K hKG).faceOfDart q0) =
        boundaryVertices R f := by
  classical
  let hReach := spanningSubgraphRotation_reachable G R K hKG
  have hle : hReach.target_le_source = hKG := Subsingleton.elim _ _
  have hSurvive :
      OldFaceDartsSurvive hReach.target_le_source R f := by
    rw [hle]
    exact oldFaceDartsSurvive_of_boundaryEdges_le hKG R f hEdges
  obtain ⟨q0, hq0⟩ := hSurvive d0.1 d0.2
  have hq0Old :
      R.faceOfDart (liftDartOfLE hReach.target_le_source q0) = f := by
    rw [hq0]
    exact d0.2
  refine ⟨q0, ?_⟩
  ext v
  constructor
  · rintro ⟨q, hv⟩
    have hOld :
        R.faceOfDart (liftDartOfLE hReach.target_le_source q.1) = f :=
      (hReach.sourceFace_iff_targetFace f hSurvive q0 hq0Old q.1).2 q.2
    refine ⟨⟨liftDartOfLE hReach.target_le_source q.1, hOld⟩, ?_⟩
    exact (liftDartOfLE_fst hReach.target_le_source q.1).trans hv
  · rintro ⟨a, hv⟩
    obtain ⟨q, hq⟩ := hSurvive a.1 a.2
    have hOld :
        R.faceOfDart (liftDartOfLE hReach.target_le_source q) = f := by
      rw [hq]
      exact a.2
    have hNew :
        (spanningSubgraphRotation G R K hKG).faceOfDart q =
          (spanningSubgraphRotation G R K hKG).faceOfDart q0 :=
      (hReach.sourceFace_iff_targetFace f hSurvive q0 hq0Old q).1 hOld
    refine ⟨⟨q, hNew⟩, ?_⟩
    calc
      q.fst = (liftDartOfLE hReach.target_le_source q).fst :=
        (liftDartOfLE_fst hReach.target_le_source q).symm
      _ = a.1.fst := congrArg (fun t : G.Dart => t.fst) hq
      _ = v := hv

/-- Restriction to the facial-chord core preserves the boundary vertices, including
the four branch vertices of the K₄ subdivision. -/
theorem facialChordCoreGraph_preserves_boundaryVertices
    {V : Type u} {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype V] [DecidableEq V]
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (R : RotationSystem G) (f : R.Face)
    (d : R.BoundaryDart f) (e : G.Dart)
    {u v : V} (T : G.Walk u v)
    [DecidableRel (facialChordCoreGraph R f d e T).Adj] :
    ∃ q0 : (facialChordCoreGraph R f d e T).Dart,
      boundaryVertices
          (spanningSubgraphRotation G R
            (facialChordCoreGraph R f d e T)
            (facialChordCoreGraph_le R f d e T))
          ((spanningSubgraphRotation G R
            (facialChordCoreGraph R f d e T)
            (facialChordCoreGraph_le R f d e T)).faceOfDart q0) =
        boundaryVertices R f := by
  classical
  exact spanningSubgraphRotation_preserves_boundaryVertices
    G R (facialChordCoreGraph R f d e T)
    (facialChordCoreGraph_le R f d e T) f
    (by
      intro a ha
      exact facialChordCoreGraph_contains_face_edge R f d e T a ha)
    d



/-- The cycle, crossing ear, and chord really are an edge-disjoint core.
Unlike cardinality statements about arbitrary finite sets, this concerns
`facialChordCoreGraph` itself. -/
theorem facialChordCoreGraph_edgeFinset_card_exact
    (hG : ThreeVertexConnected G)
    (S : SphericalRotationSystem G)
    (f : S.rotation.Face)
    (d : S.rotation.BoundaryDart f)
    (e : G.Dart)
    (hc : IsFacialChord S.rotation f e) :
    ∃ (u v : V) (T : G.Walk u v),
      T.IsPath ∧ u ≠ v ∧
      Nat.card (facialChordCoreGraph S.rotation f d e T).edgeSet =
        (faceBoundaryWalk S.rotation f d).length + T.length + 1 := by
  classical
  obtain ⟨u, v, T, hT, huv, hDisjoint, heT, heC⟩ :=
    facialChord_crossing_ear_edge_disjoint hG S f d e hc
  let C := faceBoundaryWalk S.rotation f d
  let K := facialChordCoreGraph S.rotation f d e T
  have hCcycle : C.IsCycle :=
    faceBoundaryWalk_isCycle_of_threeVertexConnected hG S f d
  have hCcard : C.edges.toFinset.card = C.length := by
    simpa only [SimpleGraph.Walk.length_edges] using
      (List.toFinset_card_of_nodup hCcycle.edges_nodup)
  have hTcard : T.edges.toFinset.card = T.length := by
    simpa only [SimpleGraph.Walk.length_edges] using
      (List.toFinset_card_of_nodup hT.edges_nodup)
  have hDisjFin : Disjoint C.edges.toFinset T.edges.toFinset := by
    apply Finset.disjoint_left.mpr
    intro a haC haT
    have haCs : a ∈ C.edgeSet := by
      simpa only [List.mem_toFinset, SimpleGraph.Walk.mem_edgeSet] using haC
    have haTs : a ∈ T.edgeSet := by
      simpa only [List.mem_toFinset, SimpleGraph.Walk.mem_edgeSet] using haT
    exact (Set.disjoint_left.mp hDisjoint) haTs haCs
  have heNotUnion : e.edge ∉ C.edges.toFinset ∪ T.edges.toFinset := by
    simp only [Finset.mem_union, not_or]
    constructor
    · intro he
      apply heC
      simpa only [List.mem_toFinset, SimpleGraph.Walk.mem_edgeSet] using he
    · intro he
      apply heT
      simpa only [List.mem_toFinset, SimpleGraph.Walk.mem_edgeSet] using he
  have hEdges : K.edgeFinset =
      (C.edges.toFinset ∪ T.edges.toFinset) ∪ {e.edge} := by
    ext a
    change a ∈ (facialChordCoreGraph S.rotation f d e T).edgeFinset ↔ _
    rw [SimpleGraph.mem_edgeFinset]
    change a ∈ (SimpleGraph.fromEdgeSet
      (C.edgeSet ∪ T.edgeSet ∪ {e.edge})).edgeSet ↔ _
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    constructor
    · intro ha
      have hmem :
          a ∈ C.edgeSet ∪ T.edgeSet ∪ {e.edge} := ha.1
      simpa only [Set.mem_union, Set.mem_singleton_iff,
        SimpleGraph.Walk.mem_edgeSet, Finset.mem_union,
        Finset.mem_singleton, List.mem_toFinset] using hmem
    · intro ha
      have hmem :
          a ∈ C.edgeSet ∪ T.edgeSet ∪ {e.edge} := by
        simpa only [Set.mem_union, Set.mem_singleton_iff,
          SimpleGraph.Walk.mem_edgeSet, Finset.mem_union,
          Finset.mem_singleton, List.mem_toFinset] using ha
      have haG : a ∈ G.edgeSet := by
        rcases hmem with (hC | hTedge) | he
        · exact C.edges_subset_edgeSet
            (SimpleGraph.Walk.mem_edgeSet.mp hC)
        · exact T.edges_subset_edgeSet
            (SimpleGraph.Walk.mem_edgeSet.mp hTedge)
        · have hae : a = e.edge :=
            Set.mem_singleton_iff.mp he
          subst a
          exact e.adj
      have hNotDiag : a ∉ Sym2.diagSet := by
        simpa only [Sym2.mem_diagSet] using
          (G.not_isDiag_of_mem_edgeSet haG)
      exact ⟨hmem, hNotDiag⟩
  have hUnionCard :
      ((C.edges.toFinset ∪ T.edges.toFinset) ∪ {e.edge}).card =
        C.length + T.length + 1 := by
    have hcardCT := Finset.card_union_of_disjoint hDisjFin
    have hcardAdd :
        ((C.edges.toFinset ∪ T.edges.toFinset) ∪ {e.edge}).card =
          (C.edges.toFinset ∪ T.edges.toFinset).card + 1 := by
      rw [Finset.union_comm, Finset.card_union_of_disjoint]
      · simp [Nat.add_comm]
      · apply Finset.disjoint_left.mpr
        intro a ha haCT
        have hae : a = e.edge := Finset.mem_singleton.mp ha
        exact heNotUnion (hae ▸ haCT)
    omega
  have hNatCard : Nat.card K.edgeSet = K.edgeFinset.card := by
    rw [Nat.card_eq_fintype_card]
    exact SimpleGraph.card_edgeSet
  refine ⟨u, v, T, hT, huv, ?_⟩
  change Nat.card K.edgeSet = C.length + T.length + 1
  rw [hNatCard, hEdges]
  exact hUnionCard


/-! Support of the facial-chord core. -/


theorem core_mem_support_of_edge_mem
    {V : Type*} {K : SimpleGraph V}
    {a : Sym2 V} (ha : a ∈ K.edgeSet)
    {z : V} (hz : z ∈ a) : z ∈ K.support := by
  revert ha hz
  refine Sym2.inductionOn a ?_
  intro x y hxy hz
  change K.Adj x y at hxy
  rcases (Sym2.mem_iff.mp hz) with rfl | rfl
  · exact (SimpleGraph.mem_support K).2 ⟨y, hxy⟩
  · exact (SimpleGraph.mem_support K).2 ⟨x, hxy.symm⟩

/-- The active vertices of the chord + facial cycle + ear graph are exactly
those on the original facial cycle or the ear.  Notice the chord introduces
no additional vertices because both of its endpoints are already facial. -/
theorem facialChordCoreGraph_support_eq_cycle_union_ear
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : ThreeVertexConnected G)
    (S : SphericalRotationSystem G)
    (f : S.rotation.Face)
    (d : S.rotation.BoundaryDart f)
    (e : G.Dart)
    (hc : IsFacialChord S.rotation f e)
    {u v : V} (T : G.Walk u v)
    (huv : u ≠ v) :
    (facialChordCoreGraph S.rotation f d e T).support =
      {z : V | z ∈ (faceBoundaryWalk S.rotation f d).support ∨
        z ∈ T.support} := by
  classical
  let C := faceBoundaryWalk S.rotation f d
  let K := facialChordCoreGraph S.rotation f d e T
  have hx : e.fst ∈ C.support := ((Set.ext_iff.mp
      (faceBoundaryWalk_support_eq S.rotation f d)) e.fst).2 hc.1
  have hy : e.snd ∈ C.support := ((Set.ext_iff.mp
      (faceBoundaryWalk_support_eq S.rotation f d)) e.snd).2 hc.2.1
  have hCnon : ¬ C.Nil :=
    (faceBoundaryWalk_isCycle_of_threeVertexConnected hG S f d).not_nil
  ext z
  constructor
  · intro hz
    rcases (SimpleGraph.mem_support K).1 hz with ⟨w, hzw⟩
    have he : s(z,w) ∈ K.edgeSet := hzw
    change s(z,w) ∈ (SimpleGraph.fromEdgeSet
      (C.edgeSet ∪ T.edgeSet ∪ {e.edge})).edgeSet at he
    rw [SimpleGraph.edgeSet_fromEdgeSet] at he
    rcases he.1 with (hC | hT) | heChord
    · exact Or.inl ((SimpleGraph.Walk.mem_support_iff_exists_mem_edges).2
        (Or.inr ⟨s(z,w), SimpleGraph.Walk.mem_edgeSet.mp hC, by simp⟩))
    · exact Or.inr ((SimpleGraph.Walk.mem_support_iff_exists_mem_edges).2
        (Or.inr ⟨s(z,w), SimpleGraph.Walk.mem_edgeSet.mp hT, by simp⟩))
    · have hEq : s(z,w) = e.edge :=
        Set.mem_singleton_iff.mp heChord
      have hzChord : z ∈ e.edge := by
        rw [← hEq]
        simp
      have hxy : z = e.fst ∨ z = e.snd := by
        simpa only [SimpleGraph.Dart.edge, Sym2.mem_iff] using hzChord
      exact Or.inl (hxy.elim (fun h => h ▸ hx) (fun h => h ▸ hy))
  · intro hz
    rcases hz with hzC | hzT
    · obtain ⟨a, ha, hza⟩ :=
        (SimpleGraph.Walk.mem_support_iff_exists_mem_edges_of_not_nil hCnon).1 hzC
      have haG : a ∈ G.edgeSet := C.edges_subset_edgeSet ha
      have haK : a ∈ K.edgeSet := by
        change a ∈ (SimpleGraph.fromEdgeSet
          (C.edgeSet ∪ T.edgeSet ∪ {e.edge})).edgeSet
        rw [SimpleGraph.edgeSet_fromEdgeSet]
        refine ⟨Or.inl (Or.inl ?_), ?_⟩
        · exact ha
        · simpa only [Sym2.mem_diagSet] using G.not_isDiag_of_mem_edgeSet haG
      exact core_mem_support_of_edge_mem haK hza
    · have hTnon : ¬ T.Nil := by
        intro hn
        exact huv (SimpleGraph.Walk.Nil.eq hn)
      obtain ⟨a, ha, hza⟩ :=
        (SimpleGraph.Walk.mem_support_iff_exists_mem_edges_of_not_nil hTnon).1 hzT
      have haG : a ∈ G.edgeSet := T.edges_subset_edgeSet ha
      have haK : a ∈ K.edgeSet := by
        change a ∈ (SimpleGraph.fromEdgeSet
          (C.edgeSet ∪ T.edgeSet ∪ {e.edge})).edgeSet
        rw [SimpleGraph.edgeSet_fromEdgeSet]
        refine ⟨Or.inl (Or.inr ?_), ?_⟩
        · exact ha
        · simpa only [Sym2.mem_diagSet] using G.not_isDiag_of_mem_edgeSet haG
      exact core_mem_support_of_edge_mem haK hza

/-- Convert the exact support description to the finite vertex count that
will be combined with the already-proved exact edge count. -/
theorem facialChordCoreGraph_support_ncard_eq_walk_union
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : ThreeVertexConnected G)
    (S : SphericalRotationSystem G)
    (f : S.rotation.Face)
    (d : S.rotation.BoundaryDart f)
    (e : G.Dart)
    (hc : IsFacialChord S.rotation f e)
    {u v : V} (T : G.Walk u v)
    (huv : u ≠ v) :
    (facialChordCoreGraph S.rotation f d e T).support.ncard =
      ((faceBoundaryWalk S.rotation f d).support.toFinset ∪
        T.support.toFinset).card := by
  classical
  rw [facialChordCoreGraph_support_eq_cycle_union_ear
    hG S f d e hc T huv]
  rw [Set.ncard_eq_toFinset_card]
  congr 1
  ext z
  simp

/-- Three-vertex-connectedness implies ordinary graph connectivity. -/
theorem threeVertexConnected_connected_graph
    {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : ThreeVertexConnected G) :
    G.Connected := by
  have hEmpty := hG.delete_empty
  let f : deleteVertices G (∅ : Finset V) →g G :=
    (SimpleGraph.Embedding.induce
      (G := G) {v : V | v ∉ (∅ : Finset V)}).toHom
  have hf : Function.Surjective f := by
    intro v
    exact ⟨⟨v, by simp⟩, rfl⟩
  exact hEmpty.map f hf

/-- A connected core can be enlarged to a connected *spanning* subgraph,
while preserving every edge of the core. The spanning tree used in the
extension includes a spanning forest of K, so it cannot create extra
connections between vertices already connected inside K. -/
theorem exists_spherical_spanning_extension
    {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : ThreeVertexConnected G)
    (S : SphericalRotationSystem G)
    (K : SimpleGraph V) (hKG : K ≤ G) :
    ∃ H : SimpleGraph V,
      K ≤ H ∧ H ≤ G ∧
      H.support = G.support ∧ H.Connected ∧
      Nonempty (SphericalRotationSystem H) := by
  classical
  have hFour : 4 ≤ Fintype.card V := hG.card_ge_four
  letI : Nontrivial V :=
    Fintype.one_lt_card_iff_nontrivial.mp (by omega : 1 < Fintype.card V)
  have hConnG : G.Connected := threeVertexConnected_connected_graph hG

  -- Extend a spanning forest of K to a spanning tree of G.
  obtain ⟨F, hFK, hAcyclic, hReachFK⟩ :=
    SimpleGraph.exists_isAcyclic_reachable_eq_le (G := K)
  obtain ⟨T, hFT, hTG, hTree⟩ :=
    hConnG.exists_isTree_le_of_le_of_isAcyclic
      (hFK.trans hKG) hAcyclic

  let H : SimpleGraph V := K ⊔ T
  have hKH : K ≤ H := le_sup_left
  have hHG : H ≤ G := sup_le hKG hTG
  have hTH : T ≤ H := le_sup_right
  have hConnH : H.Connected := SimpleGraph.Connected.mono hTH hTree.connected
  have hSupport : H.support = G.support := by
    calc
      H.support = (Set.univ : Set V) :=
        hConnH.preconnected.support_eq_univ
      _ = G.support := hConnG.preconnected.support_eq_univ.symm
  have hCard : 3 ≤ G.support.ncard := by
    have hN : G.support.ncard = Fintype.card V := by
      rw [hConnG.preconnected.support_eq_univ]
      simp
    omega

  letI : DecidableRel H.Adj := Classical.decRel _
  let SH : SphericalRotationSystem H :=
    sphericalSpanningSubgraphRotation G S H hHG
      (preconnectedOnSupport_of_preconnected hConnH.preconnected)
      hSupport hCard
  exact ⟨H, hKH, hHG, hSupport, hConnH, ⟨SH⟩⟩




/-- When every dart of an old face is retained, its exact set of
undirected boundary edges is unchanged in the canonical restricted
rotation, even if the restricted graph has lost vertices of its support. -/
theorem spanningSubgraphRotation_preserves_boundaryEdges
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : RotationSystem G)
    (K : SimpleGraph V) [DecidableRel K.Adj]
    (hKG : K ≤ G) (f : R.Face)
    (hEdges : ∀ a : G.Dart,
      R.faceOfDart a = f → a.edge ∈ K.edgeSet)
    (d0 : R.BoundaryDart f) :
    ∃ q0 : K.Dart,
      boundaryEdges (spanningSubgraphRotation G R K hKG)
          ((spanningSubgraphRotation G R K hKG).faceOfDart q0) =
        boundaryEdges R f := by
  classical
  let hReach := spanningSubgraphRotation_reachable G R K hKG
  have hle : hReach.target_le_source = hKG := Subsingleton.elim _ _
  have hSurvive :
      OldFaceDartsSurvive hReach.target_le_source R f := by
    rw [hle]
    exact oldFaceDartsSurvive_of_boundaryEdges_le hKG R f hEdges
  obtain ⟨q0, hq0⟩ := hSurvive d0.1 d0.2
  have hq0Old :
      R.faceOfDart (liftDartOfLE hReach.target_le_source q0) = f := by
    rw [hq0]
    exact d0.2
  have edgeLift (q : K.Dart) :
      (liftDartOfLE hReach.target_le_source q).edge = q.edge := rfl
  refine ⟨q0, ?_⟩
  ext a
  constructor
  · rintro ⟨q, hqa⟩
    have hOld :
        R.faceOfDart (liftDartOfLE hReach.target_le_source q.1) = f :=
      (hReach.sourceFace_iff_targetFace f hSurvive q0 hq0Old q.1).2 q.2
    exact ⟨⟨liftDartOfLE hReach.target_le_source q.1, hOld⟩,
      (edgeLift q.1).trans hqa⟩
  · rintro ⟨a0, ha0⟩
    obtain ⟨q, hq⟩ := hSurvive a0.1 a0.2
    have hOld :
        R.faceOfDart (liftDartOfLE hReach.target_le_source q) = f := by
      rw [hq]
      exact a0.2
    have hNew :
        (spanningSubgraphRotation G R K hKG).faceOfDart q =
          (spanningSubgraphRotation G R K hKG).faceOfDart q0 :=
      (hReach.sourceFace_iff_targetFace f hSurvive q0 hq0Old q).1 hOld
    exact ⟨⟨q, hNew⟩,
      (edgeLift q).symm.trans ((congrArg SimpleGraph.Dart.edge hq).trans ha0)⟩

/-- The specific face of a hypothetical facial chord remains exactly the
same face-edge set when restricting to its K4-subdivision core. This uses
NO spanning-support hypothesis. -/
theorem facialChordCoreGraph_preserves_boundaryEdges
    {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G) (f : R.Face)
    (d : R.BoundaryDart f) (e : G.Dart)
    {u v : V} (P : G.Walk u v)
    [DecidableRel (facialChordCoreGraph R f d e P).Adj] :
    ∃ q : (facialChordCoreGraph R f d e P).Dart,
      boundaryEdges
        (spanningSubgraphRotation G R
          (facialChordCoreGraph R f d e P)
          (facialChordCoreGraph_le R f d e P))
        ((spanningSubgraphRotation G R
          (facialChordCoreGraph R f d e P)
          (facialChordCoreGraph_le R f d e P)).faceOfDart q) =
          boundaryEdges R f := by
  classical
  apply spanningSubgraphRotation_preserves_boundaryEdges
    G R (facialChordCoreGraph R f d e P)
    (facialChordCoreGraph_le R f d e P) f ?_ d
  intro a ha
  exact facialChordCoreGraph_contains_face_edge R f d e P a ha

/-- In the restricted rotation, the chord and the crossing ear lie outside the
preserved facial boundary. -/
theorem facialChordCoreGraph_chord_and_ear_outside_old_face
    {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G) (f : R.Face)
    (d : R.BoundaryDart f) (e : G.Dart)
    {u v : V} (P : G.Walk u v)
    [DecidableRel (facialChordCoreGraph R f d e P).Adj]
    (hc : IsFacialChord R f e)
    (hDisjoint : Disjoint P.edgeSet (faceBoundaryWalk R f d).edgeSet) :
    ∃ q : (facialChordCoreGraph R f d e P).Dart,
      let RK := spanningSubgraphRotation G R
        (facialChordCoreGraph R f d e P)
        (facialChordCoreGraph_le R f d e P)
      boundaryEdges RK (RK.faceOfDart q) = boundaryEdges R f ∧
        e.edge ∉ boundaryEdges RK (RK.faceOfDart q) ∧
        Disjoint P.edgeSet (boundaryEdges RK (RK.faceOfDart q)) := by
  classical
  obtain ⟨q, hFace⟩ :=
    facialChordCoreGraph_preserves_boundaryEdges R f d e P
  refine ⟨q, hFace, ?_, ?_⟩
  · rw [hFace]
    exact hc.2.2
  · rw [hFace, ← faceBoundaryWalk_edgeSet_eq R f d]
    exact hDisjoint


/-- A vertex belongs to a facial boundary exactly when it
    is an endpoint of one of its boundary edges. -/
theorem mem_boundaryVertices_iff_incident_boundaryEdge
    {V : Type*} {G : SimpleGraph V}
    (R : RotationSystem G) (f : R.Face) (v : V) :
    v ∈ boundaryVertices R f ↔
      ∃ ed ∈ boundaryEdges R f, v ∈ ed := by
  constructor
  · rintro ⟨d, hd⟩
    refine ⟨d.1.edge, edge_mem_boundaryEdges R f d, ?_⟩
    change v ∈ s(d.1.fst, d.1.snd)
    rw [Sym2.mem_iff]
    exact Or.inl hd.symm
  · rintro ⟨ed, hed, hv⟩
    obtain ⟨d, hd⟩ := hed
    rw [← hd] at hv
    change v ∈ s(d.1.fst, d.1.snd) at hv
    rw [Sym2.mem_iff] at hv
    rcases hv with hfst | hsnd
    · simpa only [hfst] using
        (fst_mem_boundaryVertices R f d)
    · simpa only [hsnd] using
        (snd_mem_boundaryVertices R f d)

/-- Exact boundary-edge equality forces boundary-vertex equality,
    even for rotations of different subgraphs. -/
theorem boundaryVertices_eq_of_boundaryEdges_eq
    {V : Type*} {G H : SimpleGraph V}
    (R : RotationSystem G) (Q : RotationSystem H)
    (f : R.Face) (g : Q.Face)
    (hEdges : boundaryEdges R f = boundaryEdges Q g) :
    boundaryVertices R f = boundaryVertices Q g := by
  ext v
  rw [
    mem_boundaryVertices_iff_incident_boundaryEdge R f v,
    mem_boundaryVertices_iff_incident_boundaryEdge Q g v,
    hEdges
  ]


theorem facialChordCoreGraph_chord_not_isBridge
    {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G) (f : R.Face)
    (d : R.BoundaryDart f) (e : G.Dart)
    (hc : IsFacialChord R f e)
    {u v : V} (P : G.Walk u v) :
    ¬ (facialChordCoreGraph R f d e P).IsBridge e.edge := by
  classical
  let C := faceBoundaryWalk R f d
  let K := facialChordCoreGraph R f d e P
  let D := K.deleteEdges ({e.edge} : Set (Sym2 V))

  have heC : e.edge ∉ C.edgeSet := by
    intro he
    apply hc.2.2
    change e.edge ∈ (faceBoundaryWalk R f d).edgeSet at he
    rw [faceBoundaryWalk_edgeSet_eq R f d] at he
    exact he

  have hEdges : ∀ a ∈ C.edges, a ∈ D.edgeSet := by
    intro a ha
    have haG : a ∈ G.edgeSet := C.edges_subset_edgeSet ha
    have haK : a ∈ K.edgeSet := by
      have hNotDiag : a ∉ Sym2.diagSet := by
        simpa only [Sym2.mem_diagSet] using
          (G.not_isDiag_of_mem_edgeSet haG)
      change a ∈ (SimpleGraph.fromEdgeSet
        (C.edgeSet ∪ P.edgeSet ∪ {e.edge})).edgeSet
      rw [SimpleGraph.edgeSet_fromEdgeSet]
      exact ⟨Or.inl (Or.inl (SimpleGraph.Walk.mem_edgeSet.mpr ha)), hNotDiag⟩
    have haNe : a ≠ e.edge := by
      intro hEq
      apply heC
      rw [← hEq]
      exact SimpleGraph.Walk.mem_edgeSet.mpr ha
    revert haK haNe
    refine Sym2.inductionOn a ?_
    intro x y haK haNe
    have hKxy : K.Adj x y :=
      (SimpleGraph.mem_edgeSet K).1 haK
    have hDxy : D.Adj x y :=
      (SimpleGraph.deleteEdges_adj).2
        ⟨hKxy, by simpa only [Set.mem_singleton_iff] using haNe⟩
    exact (SimpleGraph.mem_edgeSet D).2 hDxy

  have hStart : e.fst ∈ C.support :=
    ((Set.ext_iff.mp (faceBoundaryWalk_support_eq R f d)) e.fst).2 hc.1
  have hEnd : e.snd ∈ C.support :=
    ((Set.ext_iff.mp (faceBoundaryWalk_support_eq R f d)) e.snd).2 hc.2.1
  let w := C.transfer D hEdges
  have hwStart : e.fst ∈ w.support := by
    simpa only [w, SimpleGraph.Walk.support_transfer] using hStart
  have hwEnd : e.snd ∈ w.support := by
    simpa only [w, SimpleGraph.Walk.support_transfer] using hEnd
  have hReach : D.Reachable e.fst e.snd :=
    ⟨(w.takeUntil e.fst hwStart).reverse.append
      (w.takeUntil e.snd hwEnd)⟩

  intro hBridge
  have hNoReach : ¬ D.Reachable e.fst e.snd := (SimpleGraph.isBridge_iff.mp
      (show K.IsBridge s(e.fst, e.snd) from hBridge)).2
  exact hNoReach hReach

/-- Since bridgehood descends to subgraphs, the facial chord is also
    non-bridge in any supergraph of its exact core, in particular H=K⊔T. -/
theorem facialChordCoreGraph_chord_not_isBridge_of_le
    {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G) (f : R.Face)
    (d : R.BoundaryDart f) (e : G.Dart)
    (hc : IsFacialChord R f e)
    {u v : V} (P : G.Walk u v)
    (H : SimpleGraph V)
    (hKH : facialChordCoreGraph R f d e P ≤ H) :
    ¬ H.IsBridge e.edge := by
  classical
  let K := facialChordCoreGraph R f d e P
  intro hBridge

  have hDelLe :
      K.deleteEdges ({e.edge} : Set (Sym2 V)) ≤
        H.deleteEdges ({e.edge} : Set (Sym2 V)) := by
    apply (SimpleGraph.le_iff_adj).2
    intro a b hab
    have hp := (SimpleGraph.deleteEdges_adj).1 hab
    exact (SimpleGraph.deleteEdges_adj).2
      ⟨hKH hp.1, hp.2⟩

  have hKAdj : K.Adj e.fst e.snd := by
    apply (SimpleGraph.mem_edgeSet K).1
    exact facialChordCoreGraph_contains_chord R f d e P

  have hKBridge : K.IsBridge e.edge := by
    apply (SimpleGraph.isBridge_iff).2
    constructor
    · exact hKAdj
    · intro hReach
      have hHReach :
          (H.deleteEdges ({e.edge} : Set (Sym2 V))).Reachable
            e.fst e.snd :=
        SimpleGraph.Reachable.mono hDelLe hReach
      exact (SimpleGraph.isBridge_iff.mp hBridge).2 hHReach

  exact facialChordCoreGraph_chord_not_isBridge
    R f d e hc P hKBridge

end OneEdgeRotation
end FiveColor
end GraphFormalization

end

/-! ## The rank-three core of a facial chord -/

section

namespace GraphFormalization
namespace Whitney
namespace FaceOrbit

/-! The same crossing ear determines the edge count and the rank-three core. -/

open SimpleGraph
open GraphFormalization.FiveColor.OneEdgeRotation

/-- The core for a fixed simple crossing ear has cycle rank three. -/
theorem facialChordCoreGraph_rank_three_of_ear
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : ThreeVertexConnected G)
    (S : SphericalRotationSystem G)
    (f : S.rotation.Face)
    (d : S.rotation.BoundaryDart f)
    (e : G.Dart)
    (hc : IsFacialChord S.rotation f e)
    {u v : V} (T : G.Walk u v)
    (hT : T.IsPath) (huv : u ≠ v)
    (hu : u ∈ (faceBoundaryWalk S.rotation f d).support)
    (hv : v ∈ (faceBoundaryWalk S.rotation f d).support)
    (hMeet : ∀ z : V, z ∈ T.support →
      (z ∈ (faceBoundaryWalk S.rotation f d).support ↔ z = u ∨ z = v))
    (hDisjoint : Disjoint T.edgeSet (faceBoundaryWalk S.rotation f d).edgeSet)
    (heT : e.edge ∉ T.edgeSet)
    (heC : e.edge ∉ (faceBoundaryWalk S.rotation f d).edgeSet) :
    (facialChordCoreGraph S.rotation f d e T).edgeFinset.card =
      (facialChordCoreGraph S.rotation f d e T).support.ncard + 2 := by
  classical
  let C := faceBoundaryWalk S.rotation f d
  let K := facialChordCoreGraph S.rotation f d e T
  have hCcycle : C.IsCycle :=
    faceBoundaryWalk_isCycle_of_threeVertexConnected hG S f d

  -- A closed simple cycle has exactly `length` distinct vertices.
  have hStartTail : d.1.fst ∈ C.support.tail := C.end_mem_tail_support hCcycle.not_nil
  have hCset : C.support.toFinset = C.support.tail.toFinset := by
    ext z
    simp only [List.mem_toFinset]
    constructor
    · intro hz
      rcases (SimpleGraph.Walk.mem_support_iff C).mp hz with hz | hz
      · exact hz ▸ hStartTail
      · exact hz
    · intro hz
      exact (SimpleGraph.Walk.mem_support_iff C).mpr (Or.inr hz)
  have hCcard : C.support.toFinset.card = C.length := by
    rw [hCset, List.toFinset_card_of_nodup hCcycle.support_nodup]
    have hLen := C.length_support
    have hCons := congrArg List.length (SimpleGraph.Walk.cons_tail_support C)
    simp only [List.length_cons] at hCons
    omega
  have hTcard : T.support.toFinset.card = T.length + 1 := by
    rw [List.toFinset_card_of_nodup hT.support_nodup]
    exact T.length_support

  -- The cycle and the ear share exactly their two endpoints.
  have hIntersection :
      C.support.toFinset ∩ T.support.toFinset = ({u, v} : Finset V) := by
    ext z
    simp only [Finset.mem_inter, List.mem_toFinset,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hzC, hzT⟩
      exact (hMeet z hzT).mp hzC
    · intro hz
      rcases hz with rfl | rfl
      · exact ⟨hu, T.start_mem_support⟩
      · exact ⟨hv, T.end_mem_support⟩
  have hIntersectionCard :
      (C.support.toFinset ∩ T.support.toFinset).card = 2 := by
    rw [hIntersection]
    simp [huv]
  have hVertices : K.support.ncard + 1 = C.length + T.length := by
    have hUnion :=
      Finset.card_union_add_card_inter C.support.toFinset T.support.toFinset
    rw [hIntersectionCard, hCcard, hTcard] at hUnion
    have hSupport :=
      facialChordCoreGraph_support_ncard_eq_walk_union
        hG S f d e hc T huv
    change K.support.ncard =
      (C.support.toFinset ∪ T.support.toFinset).card at hSupport
    omega

  -- Exact cardinality of the same ear's three disjoint edge sets.
  have hCedges : C.edges.toFinset.card = C.length := by
    simpa only [SimpleGraph.Walk.length_edges] using
      (List.toFinset_card_of_nodup hCcycle.edges_nodup)
  have hTedges : T.edges.toFinset.card = T.length := by
    simpa only [SimpleGraph.Walk.length_edges] using
      (List.toFinset_card_of_nodup hT.edges_nodup)
  have hDisj : Disjoint C.edges.toFinset T.edges.toFinset := by
    apply Finset.disjoint_left.mpr
    intro a haC haT
    have haCs : a ∈ C.edgeSet := by
      simpa only [List.mem_toFinset, SimpleGraph.Walk.mem_edgeSet] using haC
    have haTs : a ∈ T.edgeSet := by
      simpa only [List.mem_toFinset, SimpleGraph.Walk.mem_edgeSet] using haT
    exact (Set.disjoint_left.mp hDisjoint) haTs haCs
  have heNotUnion : e.edge ∉ C.edges.toFinset ∪ T.edges.toFinset := by
    simp only [Finset.mem_union, not_or]
    constructor
    · intro he
      apply heC
      simpa only [List.mem_toFinset, SimpleGraph.Walk.mem_edgeSet] using he
    · intro he
      apply heT
      simpa only [List.mem_toFinset, SimpleGraph.Walk.mem_edgeSet] using he
  have hEdges : K.edgeFinset =
      (C.edges.toFinset ∪ T.edges.toFinset) ∪ {e.edge} := by
    ext a
    change a ∈ (facialChordCoreGraph S.rotation f d e T).edgeFinset ↔ _
    rw [SimpleGraph.mem_edgeFinset]
    change a ∈ (SimpleGraph.fromEdgeSet
      (C.edgeSet ∪ T.edgeSet ∪ {e.edge})).edgeSet ↔ _
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    constructor
    · intro ha
      have hmem : a ∈ C.edgeSet ∪ T.edgeSet ∪ {e.edge} := ha.1
      simpa only [Set.mem_union, Set.mem_singleton_iff,
        SimpleGraph.Walk.mem_edgeSet, Finset.mem_union,
        Finset.mem_singleton, List.mem_toFinset] using hmem
    · intro ha
      have hmem : a ∈ C.edgeSet ∪ T.edgeSet ∪ {e.edge} := by
        simpa only [Set.mem_union, Set.mem_singleton_iff,
          SimpleGraph.Walk.mem_edgeSet, Finset.mem_union,
          Finset.mem_singleton, List.mem_toFinset] using ha
      have haG : a ∈ G.edgeSet := by
        rcases hmem with (hC | hTedge) | he
        · exact C.edges_subset_edgeSet
            (SimpleGraph.Walk.mem_edgeSet.mp hC)
        · exact T.edges_subset_edgeSet
            (SimpleGraph.Walk.mem_edgeSet.mp hTedge)
        · have hae : a = e.edge := Set.mem_singleton_iff.mp he
          subst a
          exact e.adj
      have hNotDiag : a ∉ Sym2.diagSet := by
        simpa only [Sym2.mem_diagSet] using
          (G.not_isDiag_of_mem_edgeSet haG)
      exact ⟨hmem, hNotDiag⟩
  have hEdgesCard : K.edgeFinset.card = C.length + T.length + 1 := by
    have hUnion := Finset.card_union_of_disjoint hDisj
    have hPlusOne :
        ((C.edges.toFinset ∪ T.edges.toFinset) ∪ {e.edge}).card =
          (C.edges.toFinset ∪ T.edges.toFinset).card + 1 := by
      rw [Finset.union_comm, Finset.card_union_of_disjoint]
      · simp [Nat.add_comm]
      · apply Finset.disjoint_left.mpr
        intro a ha haCT
        have hae : a = e.edge := Finset.mem_singleton.mp ha
        exact heNotUnion (hae ▸ haCT)
    rw [hEdges, hPlusOne, hUnion, hCedges, hTedges]
  have hRank : K.edgeFinset.card = K.support.ncard + 2 := by
    omega
  simpa only [K, SimpleGraph.edgeFinset, Set.toFinset_card,
    Fintype.card_eq_nat_card] using hRank

/-- Two walks with at most one common vertex cannot use the same
undirected edge. This is used to keep one and the same crossing ear in the
count, instead of choosing two unrelated existential witnesses. -/
theorem no_shared_edge_of_unique_meeting
    {V : Type*} {G : SimpleGraph V}
    {a b u v : V} (P : G.Walk a b) (T : G.Walk u v) (w : V)
    (hMeet : ∀ z : V, z ∈ T.support → z ∈ P.support → z = w) :
    ∀ edge : Sym2 V, edge ∈ T.edges → edge ∉ P.edges :=
  walk_edges_disjoint_of_unique_meeting P T w hMeet

/-- The concrete K4-subdivision core extracted from a hypothetical facial
chord has cyclomatic rank three; all quantities use a single crossing ear. -/
theorem facialChordCoreGraph_exists_rank_three
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : ThreeVertexConnected G)
    (S : SphericalRotationSystem G)
    (f : S.rotation.Face)
    (d : S.rotation.BoundaryDart f)
    (e : G.Dart)
    (hc : IsFacialChord S.rotation f e) :
    ∃ (u v : V) (T : G.Walk u v),
      T.IsPath ∧
      (facialChordCoreGraph S.rotation f d e T).edgeFinset.card =
        (facialChordCoreGraph S.rotation f d e T).support.ncard + 2 := by
  classical
  obtain ⟨hx, P, Q, u, v, T,
    hPQ, _hP, _hQ, hT, _hDisj, hu, hv, huv,
    hTx, _hTy, _hux, _huy, _hvx, _hvy, hMeet⟩ :=
      facialChord_ordered_exact_crossing_path hG S f d e hc
  let C := faceBoundaryWalk S.rotation f d
  have hNoP : ∀ edge : Sym2 V, edge ∈ T.edges → edge ∉ P.edges := by
    apply no_shared_edge_of_unique_meeting P T u
    intro z hzT hzP
    exact (hMeet z hzT).1.mp hzP
  have hNoQ : ∀ edge : Sym2 V, edge ∈ T.edges → edge ∉ Q.edges := by
    apply no_shared_edge_of_unique_meeting Q T v
    intro z hzT hzQ
    exact (hMeet z hzT).2.mp hzQ
  have hDisjoint : Disjoint T.edgeSet C.edgeSet := by
    apply Set.disjoint_left.mpr
    intro edge heT heC
    have heRot : edge ∈ (C.rotate e.fst hx).edges :=
      (SimpleGraph.Walk.rotate_edges C e.fst hx).mem_iff.mpr
        (SimpleGraph.Walk.mem_edgeSet.mp heC)
    rw [← hPQ, SimpleGraph.Walk.edges_append] at heRot
    have heTL : edge ∈ T.edges := SimpleGraph.Walk.mem_edgeSet.mp heT
    rcases List.mem_append.mp heRot with hp | hq
    · exact hNoP edge heTL hp
    · exact hNoQ edge heTL hq
  have heT : e.edge ∉ T.edgeSet := by
    intro he
    apply hTx
    rw [SimpleGraph.Walk.mem_support_iff_exists_mem_edges]
    exact Or.inr ⟨e.edge, (SimpleGraph.Walk.mem_edgeSet.mp he), by
      simp [SimpleGraph.Dart.edge]⟩
  have heC : e.edge ∉ C.edgeSet := by
    intro he
    apply hc.2.2
    change e.edge ∈ (faceBoundaryWalk S.rotation f d).edgeSet at he
    rw [faceBoundaryWalk_edgeSet_eq S.rotation f d] at he
    exact he
  have hCmem : ∀ z : V,
      z ∈ C.support ↔ z ∈ P.support ∨ z ∈ Q.support := by
    intro z
    calc
      z ∈ C.support ↔ z ∈ (C.rotate e.fst hx).support :=
        (SimpleGraph.Walk.mem_support_rotate_iff C e.fst hx).symm
      _ ↔ z ∈ (P.append Q).support := by rw [hPQ]
      _ ↔ z ∈ P.support ∨ z ∈ Q.support :=
        SimpleGraph.Walk.mem_support_append_iff P Q
  have huP : u ∈ P.support :=
    (SimpleGraph.Walk.mem_support_iff P).2 (Or.inr hu)
  have hvQ : v ∈ Q.support :=
    (SimpleGraph.Walk.mem_support_iff Q).2 (Or.inr hv)
  have huC : u ∈ C.support := (hCmem u).2 (Or.inl huP)
  have hvC : v ∈ C.support := (hCmem v).2 (Or.inr hvQ)
  have hExact : ∀ z : V, z ∈ T.support →
      (z ∈ C.support ↔ z = u ∨ z = v) := by
    intro z hzT
    exact (hCmem z).trans
      (or_congr (hMeet z hzT).1 (hMeet z hzT).2)
  exact ⟨u, v, T, hT,
    facialChordCoreGraph_rank_three_of_ear
      hG S f d e hc T hT huv huC hvC hExact hDisjoint heT heC⟩
universe u

/-- A tree extending a spanning forest of `K` cannot use any additional
edge of `K`: such an edge would close a cycle within the tree. -/
theorem spanningForest_inter_tree_eq
    {V : Type u} {F K T : SimpleGraph V}
    (hFK : F ≤ K) (hFT : F ≤ T)
    (hReach : F.Reachable = K.Reachable)
    (hTacyclic : T.IsAcyclic) :
    K ⊓ T = F := by
  apply le_antisymm
  · apply (SimpleGraph.le_iff_adj).2
    intro x y hxy
    have hpair : K.Adj x y ∧ T.Adj x y :=
      (SimpleGraph.inf_adj K T x y).1 hxy
    have hK : K.Adj x y := hpair.1
    have hT : T.Adj x y := hpair.2
    by_contra hNotF
    have heNotF : s(x, y) ∉ F.edgeSet := by
      simpa only [SimpleGraph.mem_edgeSet] using hNotF
    have hFdelete : F ≤ T.deleteEdges ({s(x, y)} : Set (Sym2 V)) := by
      apply (SimpleGraph.le_iff_adj).2
      intro a b hab
      have habT : T.Adj a b := hFT hab
      apply (SimpleGraph.deleteEdges_adj).2
      refine ⟨habT, ?_⟩
      simp only [Set.mem_singleton_iff]
      intro heq
      have habF : s(a, b) ∈ F.edgeSet :=
        (SimpleGraph.mem_edgeSet F).2 hab
      exact heNotF (heq ▸ habF)
    have hFreachable : F.Reachable x y := by
      rw [hReach]
      exact hK.reachable
    have hDeleteReachable :
        (T.deleteEdges ({s(x, y)} : Set (Sym2 V))).Reachable x y :=
      SimpleGraph.Reachable.mono hFdelete hFreachable
    have hBridge : T.IsBridge s(x, y) :=
      (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hTacyclic) hT
    exact False.elim
      ((SimpleGraph.isBridge_iff.mp hBridge).2 hDeleteReachable)
  · exact le_inf hFK hFT

/-- No extra core edges enter the spanning tree. This is the precise
inclusion-exclusion formula used to preserve the cycle rank of the core
when passing to the connected spanning extension `K ⊔ T`. -/
theorem spanningForest_extension_edge_ncard
    {V : Type u} [Fintype V]
    {F K T : SimpleGraph V}
    (hFK : F ≤ K) (hFT : F ≤ T)
    (hReach : F.Reachable = K.Reachable)
    (hTacyclic : T.IsAcyclic) :
    (K ⊔ T).edgeSet.ncard + F.edgeSet.ncard =
      K.edgeSet.ncard + T.edgeSet.ncard := by
  classical
  have hInter : K.edgeSet ∩ T.edgeSet = F.edgeSet := by
    have h := congrArg SimpleGraph.edgeSet
      (spanningForest_inter_tree_eq hFK hFT hReach hTacyclic)
    simpa only [SimpleGraph.edgeSet_inf] using h
  have hCard :=
    Set.ncard_union_add_ncard_inter K.edgeSet T.edgeSet
  simpa only [SimpleGraph.edgeSet_sup, hInter] using hCard



/-- The witness records the spanning forest and its tree extension for the edge
count. -/
theorem core_exists_spanning_extension_with_forest
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : ThreeVertexConnected G)
    (K : SimpleGraph V) (hKG : K ≤ G) :
    ∃ (F T : SimpleGraph V),
      F ≤ K ∧ F ≤ T ∧ F.IsAcyclic ∧
      F.Reachable = K.Reachable ∧
      T ≤ G ∧ T.IsTree ∧
      (K ⊔ T).support = G.support ∧
      (K ⊔ T).edgeSet.ncard + F.edgeSet.ncard =
        K.edgeSet.ncard + T.edgeSet.ncard := by
  classical
  have hFour : 4 ≤ Fintype.card V := hG.card_ge_four
  letI : Nontrivial V :=
    Fintype.one_lt_card_iff_nontrivial.mp
      (by omega : 1 < Fintype.card V)
  have hConnG : G.Connected :=
    threeVertexConnected_connected_graph hG
  obtain ⟨F, hFK, hAcyclic, hReach⟩ :=
    SimpleGraph.exists_isAcyclic_reachable_eq_le (G := K)
  obtain ⟨T, hFT, hTG, hTree⟩ :=
    hConnG.exists_isTree_le_of_le_of_isAcyclic
      (hFK.trans hKG) hAcyclic
  have hConn : (K ⊔ T).Connected :=
    SimpleGraph.Connected.mono le_sup_right hTree.connected
  have hSupport : (K ⊔ T).support = G.support := by
    calc
      (K ⊔ T).support = (Set.univ : Set V) :=
        hConn.preconnected.support_eq_univ
      _ = G.support := hConnG.preconnected.support_eq_univ.symm
  have hEdges := spanningForest_extension_edge_ncard
    hFK hFT hReach hTree.isAcyclic
  exact ⟨F, T, hFK, hFT, hAcyclic, hReach,
    hTG, hTree, hSupport, hEdges⟩

/-- Restriction to any intermediate graph containing the core preserves the chosen
face and its boundary vertices. -/
theorem core_spanning_extension_preserves_facial_vertices
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (S : SphericalRotationSystem G)
    (f : S.rotation.Face) (d : S.rotation.BoundaryDart f)
    (e : G.Dart) {u v : V} (P : G.Walk u v)
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hKH : facialChordCoreGraph S.rotation f d e P ≤ H)
    (hHG : H ≤ G) :
    ∃ q : H.Dart,
      boundaryVertices
        (spanningSubgraphRotation G S.rotation H hHG)
        ((spanningSubgraphRotation G S.rotation H hHG).faceOfDart q) =
      boundaryVertices S.rotation f := by
  apply spanningSubgraphRotation_preserves_boundaryVertices
    G S.rotation H hHG f ?_ d
  intro a ha
  have hCore : a.edge ∈
      (facialChordCoreGraph S.rotation f d e P).edgeSet :=
    facialChordCoreGraph_contains_face_edge S.rotation f d e P a ha
  exact (SimpleGraph.edgeSet_mono hKH) hCore

/-! The forest edge count gives four faces for the fixed spanning extension. -/

/-- A forest with the same reachability relation as the core has exactly
its active vertices.  This ensures that its edge-count formula is about
the *core support*, not all ambient vertices. -/
theorem spanningForest_support_eq
    {V : Type*} {F K : SimpleGraph V}
    (hFK : F ≤ K)
    (hReach : F.Reachable = K.Reachable) :
    F.support = K.support := by
  apply Set.Subset.antisymm
  · exact SimpleGraph.support_mono hFK
  · intro x hx
    obtain ⟨y, hxy⟩ := (SimpleGraph.mem_support K).mp hx
    have hne : x ≠ y := K.ne_of_adj hxy
    have hFreach : F.Reachable x y := by
      rw [hReach]
      exact hxy.reachable
    exact SimpleGraph.mem_support_of_reachable hne hFreach

/-- The forest edge count and Euler's identity give four faces for the spanning
extension `K ⊔ T`. -/
theorem spanning_extension_faceCard_eq_four
    {V : Type*} [Fintype V]
    {F K T : SimpleGraph V}
    (hFK : F ≤ K) (hFT : F ≤ T)
    (hReach : F.Reachable = K.Reachable)
    (hTree : T.IsTree)
    (hCore : K.edgeSet.ncard = K.support.ncard + 2)
    (hForest : F.edgeSet.ncard + 1 = K.support.ncard)
    (hSpanning : (K ⊔ T).support = Set.univ)
    (SH : SphericalRotationSystem (K ⊔ T)) :
    Nat.card SH.rotation.Face = 4 := by
  classical
  have hJoin := spanningForest_extension_edge_ncard
    hFK hFT hReach hTree.isAcyclic
  have hTreeEdges : T.edgeSet.ncard + 1 = Nat.card V := by
    have ht := hTree.card_edgeFinset
    simpa only [SimpleGraph.edgeFinset, Set.toFinset_card,
      Fintype.card_eq_nat_card, Nat.card_coe_set_eq] using ht
  have hSupport : (K ⊔ T).support.ncard = Nat.card V := by
    rw [hSpanning]
    simp
  have hEuler :
      (K ⊔ T).edgeSet.ncard + 2 =
        (K ⊔ T).support.ncard + Nat.card SH.rotation.Face := by
    simpa only [Nat.card_coe_set_eq] using SH.euler
  omega


/-- A spanning forest of a graph connected on its active vertices
has exactly one fewer edge than active vertices. The ambient type
may contain arbitrarily many isolated vertices. -/
theorem spanningForest_edge_ncard_add_one_eq_support
    {V : Type*} [Fintype V] [DecidableEq V]
    {F K : SimpleGraph V}
    (hFK : F ≤ K)
    (hReach : F.Reachable = K.Reachable)
    (hAcyclic : F.IsAcyclic)
    (hKconn : PreconnectedOnSupport K)
    (hKnonempty : K.support.Nonempty) :
    F.edgeSet.ncard + 1 = K.support.ncard := by
  classical
  have hSupport : F.support = K.support :=
    spanningForest_support_eq hFK hReach
  let s : Set V := F.support
  let J : SimpleGraph s := F.induce s
  have hsNonempty : Nonempty s := by
    obtain ⟨z, hz⟩ := hKnonempty
    exact ⟨⟨z, by simpa only [s, hSupport] using hz⟩⟩
  have hJpreconnected : J.Preconnected := by
    intro a b
    have haK : (a : V) ∈ K.support := by
      simpa only [s, hSupport] using a.property
    have hbK : (b : V) ∈ K.support := by
      simpa only [s, hSupport] using b.property
    have habK : K.Reachable (a : V) (b : V) :=
      hKconn (a : V) (b : V) haK hbK
    have habF : F.Reachable (a : V) (b : V) := by
      rw [hReach]
      exact habK
    obtain ⟨w⟩ := habF
    have hw : ∀ z ∈ w.support, z ∈ s := by
      intro z hz
      by_cases hza : z = (a : V)
      · simpa only [s, hza] using a.property
      · have hzaReach : F.Reachable z (a : V) :=
          ⟨(w.takeUntil z hz).reverse⟩
        exact SimpleGraph.mem_support_of_reachable hza hzaReach
    exact ⟨w.induce s hw⟩
  have hJacyclic : J.IsAcyclic := hAcyclic.induce s
  have hJtree : J.IsTree := {
    preconnected := hJpreconnected
    nonempty := hsNonempty
    isAcyclic := hJacyclic
  }
  have hJedges : J.edgeFinset.card = F.edgeFinset.card := by
    simpa only [J, s] using
      (SimpleGraph.card_edgeFinset_induce_support (G := F))
  have hTreeCount : J.edgeFinset.card + 1 = Fintype.card s :=
    hJtree.card_edgeFinset
  rw [hJedges] at hTreeCount
  have hFcount : F.edgeSet.ncard + 1 = F.support.ncard := by
    simpa only [SimpleGraph.edgeFinset, Set.toFinset_card,
      Fintype.card_eq_nat_card, Nat.card_coe_set_eq, s] using hTreeCount
  rwa [hSupport] at hFcount

/-- Four faces for the fixed spanning extension, without assuming a
forest-cardinality formula. -/
theorem spanning_extension_faceCard_eq_four_no_hForest
    {V : Type*} [Fintype V] [DecidableEq V]
    {F K T : SimpleGraph V}
    (hFK : F ≤ K) (hFT : F ≤ T)
    (hReach : F.Reachable = K.Reachable)
    (hAcyclic : F.IsAcyclic)
    (hKconn : PreconnectedOnSupport K)
    (hKnonempty : K.support.Nonempty)
    (hTree : T.IsTree)
    (hCore : K.edgeSet.ncard = K.support.ncard + 2)
    (hSpanning : (K ⊔ T).support = Set.univ)
    (SH : SphericalRotationSystem (K ⊔ T)) :
    Nat.card SH.rotation.Face = 4 := by
  have hForest : F.edgeSet.ncard + 1 = K.support.ncard :=
    spanningForest_edge_ncard_add_one_eq_support
      hFK hReach hAcyclic hKconn hKnonempty
  exact spanning_extension_faceCard_eq_four
    hFK hFT hReach hTree hCore hForest hSpanning SH

/-- Apply the preceding result to an actual rank-three core inside a
three-vertex-connected spherical graph. The returned H is the canonical
spanning extension, and its spherical rotation has precisely four faces. -/
theorem exists_rankThree_core_spanning_four_faces
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : ThreeVertexConnected G)
    (S : SphericalRotationSystem G)
    (K : SimpleGraph V) (hKG : K ≤ G)
    (hKconn : PreconnectedOnSupport K)
    (hKnonempty : K.support.Nonempty)
    (hKrank : K.edgeSet.ncard = K.support.ncard + 2) :
    ∃ H : SimpleGraph V, K ≤ H ∧ H ≤ G ∧
      ∃ SH : SphericalRotationSystem H,
        Nat.card SH.rotation.Face = 4 := by
  classical
  obtain ⟨F, T, hFK, hFT, hAcyclic, hReach,
    hTG, hTree, hSupport, _hEdges⟩ :=
    core_exists_spanning_extension_with_forest hG K hKG
  let H : SimpleGraph V := K ⊔ T
  have hHG : H ≤ G := sup_le hKG hTG
  have hConnG : G.Connected := by
    have hEmpty := hG.delete_empty
    let f : deleteVertices G (∅ : Finset V) →g G :=
      (SimpleGraph.Embedding.induce
        (G := G) {v : V | v ∉ (∅ : Finset V)}).toHom
    have hf : Function.Surjective f := by
      intro v
      exact ⟨⟨v, by simp⟩, rfl⟩
    exact hEmpty.map f hf
  have hConnH : H.Connected :=
    SimpleGraph.Connected.mono le_sup_right hTree.connected
  have hFour : 4 ≤ Fintype.card V := hG.card_ge_four
  letI : Nontrivial V :=
    Fintype.one_lt_card_iff_nontrivial.mp
      (by omega : 1 < Fintype.card V)

  have hGSupport : G.support = (Set.univ : Set V) :=
    hConnG.preconnected.support_eq_univ
  have hHSupport : H.support = (Set.univ : Set V) := hSupport.trans hGSupport
  have hCard : 3 ≤ G.support.ncard := by
    have hc : 4 ≤ Fintype.card V := hG.card_ge_four
    have hs : G.support.ncard = Fintype.card V := by
      rw [hGSupport]
      simp
    omega
  letI : DecidableRel H.Adj := Classical.decRel _
  let SH : SphericalRotationSystem H :=
    sphericalSpanningSubgraphRotation G S H hHG
      (preconnectedOnSupport_of_preconnected hConnH.preconnected)
      hSupport hCard
  have hFour : Nat.card SH.rotation.Face = 4 := spanning_extension_faceCard_eq_four_no_hForest
      hFK hFT hReach hAcyclic hKconn hKnonempty
      hTree hKrank hHSupport SH
  exact ⟨H, le_sup_left, hHG, SH, hFour⟩




end FaceOrbit
end Whitney
end GraphFormalization

end

/-! ## Bridges outside the chord core -/

section

namespace GraphFormalization
namespace Whitney
namespace FaceOrbit

open SimpleGraph

/-! Every edge added to the connected core by its spanning forest extension is a bridge. -/

/-- An edge of the extending tree not belonging to the core is a bridge
of the *union* graph, not merely a bridge of the tree. -/
theorem spanningForest_extension_extra_edge_isBridge
    {V : Type*} {F K T : SimpleGraph V}
    (hFK : F ≤ K) (hFT : F ≤ T)
    (hReach : F.Reachable = K.Reachable)
    (hTree : T.IsTree)
    {x y : V} (hTxy : T.Adj x y) (hNotK : ¬ K.Adj x y) :
    (K ⊔ T).IsBridge s(x, y) := by
  classical
  let e : Sym2 V := s(x, y)
  let N : SimpleGraph V := T.deleteEdges ({e} : Set (Sym2 V))
  let H : SimpleGraph V := K ⊔ T
  let D : SimpleGraph V := H.deleteEdges ({e} : Set (Sym2 V))

  have hNotF : e ∉ F.edgeSet := by
    intro he
    have hFxy : F.Adj x y := (SimpleGraph.mem_edgeSet F).1 he
    exact hNotK (hFK hFxy)

  have hFN : F ≤ N := by
    apply (SimpleGraph.le_iff_adj).2
    intro a b hab
    change (T.deleteEdges ({e} : Set (Sym2 V))).Adj a b
    apply (SimpleGraph.deleteEdges_adj).2
    refine ⟨hFT hab, ?_⟩
    simp only [Set.mem_singleton_iff]
    intro heq
    have habF : s(a, b) ∈ F.edgeSet :=
      (SimpleGraph.mem_edgeSet F).2 hab
    exact hNotF (heq ▸ habF)

  have hDStep : ∀ a b : V, D.Adj a b → N.Reachable a b := by
    intro a b hab
    have hab' : H.Adj a b ∧ s(a, b) ∉ ({e} : Set (Sym2 V)) := (SimpleGraph.deleteEdges_adj).1 hab
    have habSup : K.Adj a b ∨ T.Adj a b := (SimpleGraph.sup_adj K T a b).1 hab'.1
    rcases habSup with habK | habT
    · have habF : F.Reachable a b := by
        rw [hReach]
        exact habK.reachable
      exact SimpleGraph.Reachable.mono hFN habF
    · have habN : N.Adj a b := by
        change (T.deleteEdges ({e} : Set (Sym2 V))).Adj a b
        exact (SimpleGraph.deleteEdges_adj).2 ⟨habT, hab'.2⟩
      exact habN.reachable

  have hTransfer : ∀ a b : V, D.Reachable a b → N.Reachable a b := by
    intro a b hab
    have hClosure :
        (∀ p q : V, D.Adj p q →
          Relation.ReflTransGen N.Adj p q) := by
      intro p q hpq
      exact (N.reachable_iff_reflTransGen p q).1 (hDStep p q hpq)
    have hDclosure : Relation.ReflTransGen D.Adj a b :=
      (D.reachable_iff_reflTransGen a b).1 hab
    have hNclosure : Relation.ReflTransGen N.Adj a b :=
      (Relation.reflTransGen_closed
        (r := D.Adj) (p := N.Adj) hClosure) hDclosure
    exact (N.reachable_iff_reflTransGen a b).2 hNclosure

  have hTbridge : T.IsBridge e := (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp
      hTree.isAcyclic) hTxy
  have hNnot : ¬ N.Reachable x y := (SimpleGraph.isBridge_iff.mp hTbridge).2
  have hDnot : ¬ D.Reachable x y := by
    intro hxy
    exact hNnot (hTransfer x y hxy)
  apply (SimpleGraph.isBridge_iff).2
  constructor
  · exact (SimpleGraph.sup_adj K T x y).2 (Or.inr hTxy)
  · exact hDnot

/-- Any dart in the spanning extension not belonging to the core is a
bridge.  This directly yields equality of the two incident faces. -/
theorem spanningForest_extension_outside_core_faces_eq
    {V : Type*} [Fintype V] [DecidableEq V]
    {F K T : SimpleGraph V}
    (hFK : F ≤ K) (hFT : F ≤ T)
    (hReach : F.Reachable = K.Reachable)
    (hTree : T.IsTree)
    [DecidableRel (K ⊔ T).Adj]
    (R : RotationSystem (K ⊔ T))
    (d : (K ⊔ T).Dart)
    (hOutside : d.edge ∉ K.edgeSet) :
    R.faceOfDart d = R.faceOfDart d.symm := by
  have hNotK : ¬ K.Adj d.fst d.snd := by
    intro hab
    exact hOutside ((SimpleGraph.mem_edgeSet K).2 hab)
  have hTxy : T.Adj d.fst d.snd := by
    rcases (SimpleGraph.sup_adj K T d.fst d.snd).1 d.adj with hK | hT
    · exact (hNotK hK).elim
    · exact hT
  have hBridge : (K ⊔ T).IsBridge d.edge := by
    simpa only [SimpleGraph.Dart.edge] using
      spanningForest_extension_extra_edge_isBridge
        hFK hFT hReach hTree hTxy hNotK
  exact (GraphFormalization.FiveColor.OneEdgeTreeCotree.incident_faces_eq_of_isBridge
    R d hBridge).symm

theorem spanning_extension_cycle_edges_in_core
    {V : Type*} {F K T : SimpleGraph V}
    (hFK : F ≤ K) (hFT : F ≤ T)
    (hReach : F.Reachable = K.Reachable)
    (hTree : T.IsTree)
    {x : V}
    (c : (K ⊔ T).Walk x x)
    (hc : c.IsCycle) :
    ∀ ed ∈ c.edges, ed ∈ K.edgeSet := by
  intro ed hmem
  revert hmem
  refine Sym2.inductionOn ed ?_
  intro a b hmem
  by_contra hn

  have hH : (K ⊔ T).Adj a b :=
    (SimpleGraph.mem_edgeSet (K ⊔ T)).1
      (c.edges_subset_edgeSet hmem)

  have hNoK : ¬ K.Adj a b := by
    intro hab
    exact hn ((SimpleGraph.mem_edgeSet K).2 hab)

  have hT : T.Adj a b := by
    rcases (SimpleGraph.sup_adj K T a b).1 hH with hK | hT
    · exact (hNoK hK).elim
    · exact hT

  have hBridge : (K ⊔ T).IsBridge s(a, b) :=
    spanningForest_extension_extra_edge_isBridge
      hFK hFT hReach hTree hT hNoK

  have hNotInCycle : s(a, b) ∉ c.edges :=
    (SimpleGraph.isBridge_iff_mem_and_forall_cycle_notMem.mp hBridge).2 c hc
  exact hNotInCycle hmem

end FaceOrbit
end Whitney
end GraphFormalization

end

/-! ## Connectedness of the core -/

section

namespace GraphFormalization
namespace Whitney
namespace FaceOrbit

open SimpleGraph
open GraphFormalization.FiveColor.OneEdgeRotation

universe u

/-- The core consisting of one facial cycle, one ear attached to it,
and one facial chord is connected on its active vertex set. -/
theorem facialChordCoreGraph_preconnectedOnSupport_of_ear
    {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : ThreeVertexConnected G)
    (S : SphericalRotationSystem G)
    (f : S.rotation.Face)
    (d : S.rotation.BoundaryDart f)
    (e : G.Dart)
    (hc : IsFacialChord S.rotation f e)
    {u v : V} (T : G.Walk u v)
    (huv : u ≠ v)
    (hu : u ∈ (faceBoundaryWalk S.rotation f d).support) :
    PreconnectedOnSupport
      (facialChordCoreGraph S.rotation f d e T) := by
  classical
  let C := faceBoundaryWalk S.rotation f d
  let K := facialChordCoreGraph S.rotation f d e T

  have hCedges : ∀ a ∈ C.edges, a ∈ K.edgeSet := by
    intro a ha
    change a ∈ (SimpleGraph.fromEdgeSet
      (C.edgeSet ∪ T.edgeSet ∪ {e.edge})).edgeSet
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    refine ⟨Or.inl (Or.inl ?_), ?_⟩
    · exact SimpleGraph.Walk.mem_edgeSet.mpr ha
    · have haG : a ∈ G.edgeSet := C.edges_subset_edgeSet ha
      simpa only [Sym2.mem_diagSet] using
        (G.not_isDiag_of_mem_edgeSet haG)

  have hTedges : ∀ a ∈ T.edges, a ∈ K.edgeSet := by
    intro a ha
    exact facialChordCoreGraph_contains_crossing_edge
      S.rotation f d e T (SimpleGraph.Walk.mem_edgeSet.mpr ha)

  have hToRoot : ∀ z : V, z ∈ K.support → K.Reachable z u := by
    intro z hz
    have hSupport :
      K.support =
        {z : V | z ∈ C.support ∨ z ∈ T.support} := by
      exact
        facialChordCoreGraph_support_eq_cycle_union_ear
          hG S f d e hc T huv
    have hz' : z ∈ C.support ∨ z ∈ T.support := (Set.ext_iff.mp hSupport z).mp hz
    rcases hz' with hzC | hzT
    · let w := C.transfer K hCedges
      have hzK : z ∈ w.support := by
        simpa only [w, SimpleGraph.Walk.support_transfer] using hzC
      have huK : u ∈ w.support := by
        simpa only [w, SimpleGraph.Walk.support_transfer] using hu
      exact ⟨(w.takeUntil z hzK).reverse.append
        (w.takeUntil u huK)⟩

    · let w := T.transfer K hTedges
      have hzK : z ∈ w.support := by
        simpa only [w, SimpleGraph.Walk.support_transfer] using hzT
      have huK : u ∈ w.support := by
        simpa only [w, SimpleGraph.Walk.support_transfer] using
          T.start_mem_support
      exact ⟨(w.takeUntil z hzK).reverse.append
        (w.takeUntil u huK)⟩

  intro x y hx hy
  exact (hToRoot x hx).trans (hToRoot y hy).symm

end FaceOrbit
end Whitney
end GraphFormalization

end

/-! ## Faces incident to core vertices -/

section

/-! When every edge outside the core is a bridge, each face incident with an active core vertex has an outgoing core dart. -/

universe u
namespace GraphFormalization
namespace Whitney
namespace FaceOrbit
open SimpleGraph
open GraphFormalization.FiveColor
open scoped Classical


/-- In a rotation whose non-core edges are bridges, a face incident at
an active core vertex is represented by a dart of the core leaving that
vertex. The proof walks around the local rotation until it first hits a
core edge; every preceding edge is a bridge and thus preserves the face. -/
theorem incident_face_has_outgoing_core_dart
    {V : Type u} [Fintype V] [DecidableEq V]
    {K H : SimpleGraph V} [DecidableRel H.Adj]
    (hKH : K ≤ H)
    (hOutside : ∀ d : H.Dart,
      d.edge ∉ K.edgeSet → H.IsBridge d.edge)
    (R : RotationSystem H) (x : V)
    (hx : x ∈ K.support) (f : R.Face)
    (hf : x ∈ boundaryVertices R f) :
    ∃ q : H.Dart,
      q.fst = x ∧ q.edge ∈ K.edgeSet ∧ R.faceOfDart q = f := by
  classical
  obtain ⟨y, hxy⟩ := (SimpleGraph.mem_support K).1 hx
  let c : H.Dart := ⟨(x, y), hKH hxy⟩
  have hcCore : c.edge ∈ K.edgeSet := by
    change s(x, y) ∈ K.edgeSet
    exact (SimpleGraph.mem_edgeSet K).2 hxy
  obtain ⟨p, hp⟩ := hf
  have hpEq : p.1.fst = c.fst := by
    simpa only [c] using hp
  have hSame : R.rotation.SameCycle p.1 c :=
    (R.sameCycle_iff_fst_eq p.1 c).2 hpEq
  obtain ⟨m, hm⟩ := hSame.exists_nat_pow_eq
  have hex : ∃ n : ℕ,
      ((R.rotation ^ n) p.1).edge ∈ K.edgeSet := by
    refine ⟨m, ?_⟩
    rw [hm]
    exact hcCore
  let n : ℕ := Nat.find hex
  have hn : ((R.rotation ^ n) p.1).edge ∈ K.edgeSet :=
    Nat.find_spec hex
  have hBefore : ∀ k : ℕ, k < n →
      H.IsBridge (((R.rotation ^ k) p.1).edge) := by
    intro k hk
    apply hOutside
    intro hCore
    exact (Nat.find_min hex hk) hCore
  have hFaces :
      R.faceOfDart ((R.rotation ^ n) p.1) = R.faceOfDart p.1 :=
    TreeContour.faceOfDart_rotation_pow_eq_of_bridges_before
      R p.1 n hBefore
  refine ⟨(R.rotation ^ n) p.1, ?_, hn, ?_⟩
  · calc
      ((R.rotation ^ n) p.1).fst = p.1.fst :=
        TreeContour.rotation_pow_fst R p.1 n
      _ = x := hp
  · exact hFaces.trans p.2



/-- The number of different faces incident with x is at most the number
of outgoing darts of H at x whose undirected edge belongs to K. -/
theorem card_incident_faces_le_outgoing_core_darts
    {V : Type u} [Fintype V] [DecidableEq V]
    {K H : SimpleGraph V} [DecidableRel H.Adj]
    (hKH : K ≤ H)
    (hOutside : ∀ d : H.Dart,
      d.edge ∉ K.edgeSet → H.IsBridge d.edge)
    (R : RotationSystem H) (x : V) (hx : x ∈ K.support) :
    (Finset.univ.filter
      (fun f : R.Face => x ∈ boundaryVertices R f)).card ≤
    (Finset.univ.filter
      (fun d : H.Dart => d.fst = x ∧ d.edge ∈ K.edgeSet)).card := by
  classical
  let Fs : Finset R.Face :=
    Finset.univ.filter (fun f => x ∈ boundaryVertices R f)
  let Ds : Finset H.Dart :=
    Finset.univ.filter (fun d => d.fst = x ∧ d.edge ∈ K.edgeSet)
  have hSub : Fs ⊆ Ds.image R.faceOfDart := by
    intro f hf
    have hfx : x ∈ boundaryVertices R f :=
      (Finset.mem_filter.mp hf).2
    obtain ⟨q, hqx, hqK, hqf⟩ :=
      incident_face_has_outgoing_core_dart
        hKH hOutside R x hx f hfx
    apply Finset.mem_image.mpr
    refine ⟨q, ?_, hqf⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ⟨hqx, hqK⟩⟩
  change Fs.card ≤ Ds.card
  calc
    Fs.card ≤ (Ds.image R.faceOfDart).card :=
      Finset.card_le_card hSub
    _ ≤ Ds.card := Finset.card_image_le

/-- The bound for `K ⊔ T` follows because every edge outside the core is a bridge. -/
theorem spanning_extension_incident_faces_le_core_darts
    {V : Type u} [Fintype V] [DecidableEq V]
    {F K T : SimpleGraph V}
    (hFK : F ≤ K) (hFT : F ≤ T)
    (hReach : F.Reachable = K.Reachable)
    (hTree : T.IsTree)
    [DecidableRel (K ⊔ T).Adj]
    (R : RotationSystem (K ⊔ T))
    (x : V) (hx : x ∈ K.support) :
    (Finset.univ.filter
      (fun f : R.Face => x ∈ boundaryVertices R f)).card ≤
    (Finset.univ.filter
      (fun d : (K ⊔ T).Dart =>
        d.fst = x ∧ d.edge ∈ K.edgeSet)).card := by
  apply card_incident_faces_le_outgoing_core_darts
    (K := K) (H := K ⊔ T) le_sup_left ?_ R x hx
  intro d hd
  have hNotK : ¬ K.Adj d.fst d.snd := by
    intro hxy
    exact hd ((SimpleGraph.mem_edgeSet K).2 hxy)
  have hTxy : T.Adj d.fst d.snd := by
    rcases (SimpleGraph.sup_adj K T d.fst d.snd).1 d.adj with hK | hT
    · exact (hNotK hK).elim
    · exact hT
  simpa only [SimpleGraph.Dart.edge] using
    (spanningForest_extension_extra_edge_isBridge
      hFK hFT hReach hTree hTxy hNotK)


/-- At most three incident faces per branch vertex suffice for the K₄ incidence
bound. -/
theorem k4_branch_face_incidence_impossible_atMostThree
    {B F : Type*} [Fintype B] [Fintype F]
    (incident : B → F → Prop)
    (hB : Fintype.card B = 4)
    (hF : Fintype.card F = 4)
    (hBranch : ∀ b : B,
      (Finset.univ.filter (fun f : F => incident b f)).card ≤ 3)
    (hFace : ∀ f : F,
      3 ≤ (Finset.univ.filter (fun b : B => incident b f)).card)
    (f0 : F) (hAll : ∀ b : B, incident b f0) : False := by
  classical
  let nb : B → ℕ := fun b =>
    (Finset.univ.filter (fun f : F => incident b f)).card
  let nf : F → ℕ := fun f =>
    (Finset.univ.filter (fun b : B => incident b f)).card
  have hCount : (∑ b : B, nb b) = ∑ f : F, nf f := by
    dsimp [nb, nf]
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
  have hUpper : (∑ b : B, nb b) ≤ 12 := by
    calc
      (∑ b : B, nb b) ≤ ∑ _b : B, (3 : ℕ) := by
        apply Finset.sum_le_sum
        intro b _
        exact hBranch b
      _ = 12 := by simp [hB]
  have hf0 : nf f0 = 4 := by
    have heq : (Finset.univ.filter
        (fun b : B => incident b f0)) = Finset.univ := by
      ext b
      simp [hAll b]
    simp [nf, heq, hB]
  have hLower : 12 < ∑ f : F, nf f := by
    have hlt : (∑ f : F, (3 : ℕ)) < ∑ f : F, nf f := by
      apply Finset.sum_lt_sum
      · intro f _
        exact hFace f
      · exact ⟨f0, Finset.mem_univ _, by omega⟩
    have hThree : (∑ _f : F, (3 : ℕ)) = 12 := by
      simp [hF]
    omega
  omega


/-- Given four faces and four branch vertices, if every branch is on at
most three faces but one particular face contains all four branches,
then ANOTHER face has at most two branch vertices.  The remaining Whitney
obstruction can therefore be attacked at one concrete bad face. -/
theorem exists_other_face_with_at_most_two_branches
    {B F : Type*} [Fintype B] [Fintype F]
    (incident : B → F → Prop)
    (hB : Fintype.card B = 4)
    (hF : Fintype.card F = 4)
    (hBranch : ∀ b : B,
      (Finset.univ.filter (fun f : F => incident b f)).card ≤ 3)
    (f0 : F) (hAll : ∀ b : B, incident b f0) :
    ∃ f : F, f ≠ f0 ∧
      (Finset.univ.filter (fun b : B => incident b f)).card ≤ 2 := by
  classical
  by_contra hNo
  have hEvery : ∀ f : F,
      3 ≤ (Finset.univ.filter (fun b : B => incident b f)).card := by
    intro f
    by_cases heq : f = f0
    · subst f
      have hFull : (Finset.univ.filter
          (fun b : B => incident b f0)) = Finset.univ := by
        ext b
        simp [hAll b]
      rw [hFull]
      simp [hB]
    · by_contra hSmall
      have hle : (Finset.univ.filter
          (fun b : B => incident b f)).card ≤ 2 := by omega
      exact hNo ⟨f, heq, hle⟩
  exact k4_branch_face_incidence_impossible_atMostThree
    incident hB hF hBranch hEvery f0 hAll


/-- If both orientations of an edge belong to the same face,
the vertex-rotation step preserves that face. -/
theorem faceOfDart_rotation_eq_of_face_eq
    {V : Type u} {H : SimpleGraph V}
    (R : RotationSystem H) (d : H.Dart)
    (h : R.faceOfDart d = R.faceOfDart d.symm) :
    R.faceOfDart (R.rotation d) = R.faceOfDart d := by
  have hrot : R.rotation d = R.facePerm d.symm := by
    simp only [
      RotationSystem.facePerm_apply,
      SimpleGraph.Dart.symm_symm
    ]
  calc
    R.faceOfDart (R.rotation d) =
        R.faceOfDart (R.facePerm d.symm) := by rw [hrot]
    _ = R.faceOfDart d.symm := R.faceOfDart_facePerm _
    _ = R.faceOfDart d := h.symm

/-- Iterating the vertex rotation across edges whose two orientations
belong to the same face leaves the face unchanged. -/
theorem faceOfDart_rotation_pow_eq_of_outside_face_eq
    {V : Type u} {H K : SimpleGraph V}
    (R : RotationSystem H)
    (hOutside : ∀ q : H.Dart,
      q.edge ∉ K.edgeSet →
        R.faceOfDart q = R.faceOfDart q.symm)
    (d : H.Dart) (n : ℕ)
    (hBefore : ∀ k : ℕ, k < n →
      ((R.rotation ^ k) d).edge ∉ K.edgeSet) :
    R.faceOfDart ((R.rotation ^ n) d) =
      R.faceOfDart d := by
  revert d hBefore
  induction n with
  | zero =>
      intro d hBefore
      simp
  | succ n ih =>
      intro d hBefore
      have h0 : d.edge ∉ K.edgeSet :=
        hBefore 0 (by omega)
      have hStep :=
        faceOfDart_rotation_eq_of_face_eq R d
          (hOutside d h0)
      have hTail :
          ∀ k : ℕ, k < n →
            ((R.rotation ^ k) (R.rotation d)).edge ∉
              K.edgeSet := by
        intro k hk
        have hk' : k + 1 < n + 1 := by omega
        have hpow :
            (R.rotation ^ (k + 1)) d =
              (R.rotation ^ k) (R.rotation d) := by
          rw [pow_succ, Equiv.Perm.mul_apply]
        rw [← hpow]
        exact hBefore (k + 1) hk'
      rw [pow_succ, Equiv.Perm.mul_apply]
      calc
        R.faceOfDart ((R.rotation ^ n) (R.rotation d)) =
            R.faceOfDart (R.rotation d) :=
          ih (R.rotation d) hTail
        _ = R.faceOfDart d := hStep

/-- A face incident with a vertex of the core has an outgoing
core dart whenever every outside dart has equal incident faces. -/
theorem incident_face_has_outgoing_core_dart_of_face_eq
    {V : Type u} [Fintype V] [DecidableEq V]
    {K H : SimpleGraph V} [DecidableRel H.Adj]
    (hKH : K ≤ H)
    (R : RotationSystem H)
    (hOutside : ∀ d : H.Dart,
      d.edge ∉ K.edgeSet →
        R.faceOfDart d = R.faceOfDart d.symm)
    (x : V)
    (hx : x ∈ K.support)
    (f : R.Face)
    (hf : x ∈ boundaryVertices R f) :
    ∃ q : H.Dart,
      q.fst = x ∧ q.edge ∈ K.edgeSet ∧
        R.faceOfDart q = f := by
  classical
  obtain ⟨y, hxy⟩ := (SimpleGraph.mem_support K).1 hx
  let c : H.Dart := ⟨(x, y), hKH hxy⟩
  have hcCore : c.edge ∈ K.edgeSet := by
    change s(x, y) ∈ K.edgeSet
    exact (SimpleGraph.mem_edgeSet K).2 hxy
  obtain ⟨p, hp⟩ := hf
  have hpEq : p.1.fst = c.fst := by
    simpa only [c] using hp
  have hSame : R.rotation.SameCycle p.1 c :=
    (R.sameCycle_iff_fst_eq p.1 c).2 hpEq
  obtain ⟨m, hm⟩ := hSame.exists_nat_pow_eq
  have hex : ∃ n : ℕ,
      ((R.rotation ^ n) p.1).edge ∈ K.edgeSet := by
    refine ⟨m, ?_⟩
    rw [hm]
    exact hcCore
  let n : ℕ := Nat.find hex
  have hn : ((R.rotation ^ n) p.1).edge ∈ K.edgeSet :=
    Nat.find_spec hex
  have hBefore : ∀ k : ℕ, k < n →
      ((R.rotation ^ k) p.1).edge ∉ K.edgeSet := by
    intro k hk hCore
    exact (Nat.find_min hex hk) hCore
  have hFaces :
      R.faceOfDart ((R.rotation ^ n) p.1) =
        R.faceOfDart p.1 :=
    faceOfDart_rotation_pow_eq_of_outside_face_eq
      R hOutside p.1 n hBefore
  refine ⟨(R.rotation ^ n) p.1, ?_, hn, ?_⟩
  · calc
      ((R.rotation ^ n) p.1).fst = p.1.fst :=
        TreeContour.rotation_pow_fst R p.1 n
      _ = x := hp
  · exact hFaces.trans p.2

/-- The number of faces incident with a core vertex is bounded by
the number of outgoing core darts. -/
theorem card_incident_faces_le_outgoing_core_darts_of_face_eq
    {V : Type u} [Fintype V] [DecidableEq V]
    {K H : SimpleGraph V} [DecidableRel H.Adj]
    (hKH : K ≤ H)
    (R : RotationSystem H)
    (hOutside : ∀ d : H.Dart,
      d.edge ∉ K.edgeSet →
        R.faceOfDart d = R.faceOfDart d.symm)
    (x : V) (hx : x ∈ K.support) :
    (Finset.univ.filter
      (fun f : R.Face => x ∈ boundaryVertices R f)).card ≤
    (Finset.univ.filter
      (fun d : H.Dart =>
        d.fst = x ∧ d.edge ∈ K.edgeSet)).card := by
  classical
  let Fs : Finset R.Face :=
    Finset.univ.filter (fun f => x ∈ boundaryVertices R f)
  let Ds : Finset H.Dart :=
    Finset.univ.filter
      (fun d => d.fst = x ∧ d.edge ∈ K.edgeSet)
  have hSub : Fs ⊆ Ds.image R.faceOfDart := by
    intro f hf
    have hfx : x ∈ boundaryVertices R f :=
      (Finset.mem_filter.mp hf).2
    obtain ⟨q, hqx, hqK, hqf⟩ :=
      incident_face_has_outgoing_core_dart_of_face_eq
      hKH R hOutside x hx f hfx
    apply Finset.mem_image.mpr
    refine ⟨q, ?_, hqf⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ⟨hqx, hqK⟩⟩
  change Fs.card ≤ Ds.card
  calc
    Fs.card ≤ (Ds.image R.faceOfDart).card :=
      Finset.card_le_card hSub
    _ ≤ Ds.card := Finset.card_image_le

/-- In a four-face extension, if four distinct core vertices are
all on one face and each has at most three outgoing core darts,
some other face contains at most two of those vertices. -/
theorem four_face_extension_has_bad_branch_face
    {V : Type u} [Fintype V] [DecidableEq V]
    {K H : SimpleGraph V} [DecidableRel H.Adj]
    (hKH : K ≤ H)
    (R : RotationSystem H)
    (hOutside : ∀ d : H.Dart,
      d.edge ∉ K.edgeSet →
        R.faceOfDart d = R.faceOfDart d.symm)
    (hFaces : Nat.card R.Face = 4)
    (b : Fin 4 ↪ V)
    (hBranchCore : ∀ i : Fin 4, b i ∈ K.support)
    (hCoreDarts : ∀ i : Fin 4,
      (Finset.univ.filter
        (fun d : H.Dart =>
          d.fst = b i ∧ d.edge ∈ K.edgeSet)).card ≤ 3)
    (f0 : R.Face)
    (hAll : ∀ i : Fin 4, b i ∈ boundaryVertices R f0) :
    ∃ f : R.Face, f ≠ f0 ∧
      (Finset.univ.filter
        (fun i : Fin 4 => b i ∈ boundaryVertices R f)).card ≤ 2 := by
  classical
  have hF : Fintype.card R.Face = 4 := by
    simpa only [Nat.card_eq_fintype_card] using hFaces
  let incident : Fin 4 → R.Face → Prop :=
    fun i f => b i ∈ boundaryVertices R f
  have hBranch : ∀ i : Fin 4,
      (Finset.univ.filter
        (fun f : R.Face => incident i f)).card ≤ 3 := by
    intro i
    change (Finset.univ.filter
      (fun f : R.Face =>
        b i ∈ boundaryVertices R f)).card ≤ 3
    calc
      (Finset.univ.filter
        (fun f : R.Face =>
          b i ∈ boundaryVertices R f)).card ≤
        (Finset.univ.filter
          (fun d : H.Dart =>
            d.fst = b i ∧ d.edge ∈ K.edgeSet)).card :=
        card_incident_faces_le_outgoing_core_darts_of_face_eq
          hKH R hOutside (b i) (hBranchCore i)
      _ ≤ 3 := hCoreDarts i
  have hAll' : ∀ i : Fin 4, incident i f0 := hAll
  obtain ⟨f, hne, hsmall⟩ :=
    exists_other_face_with_at_most_two_branches
      incident (by simp) hF hBranch f0 hAll'
  exact ⟨f, hne, by simpa [incident] using hsmall⟩



end FaceOrbit
end Whitney
end GraphFormalization

end

/-! ## Four distinct boundary vertices in the K₄ core -/

section

/-! The obstruction uses the four branch vertices of the K₄ subdivision. -/

namespace GraphFormalization
namespace Whitney
namespace FaceOrbit

open SimpleGraph
universe u v
variable {V : Type u} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A four-vertex six-edge spherical graph cannot have one face incident
with four distinct vertices.  Unlike the facial-degree version, this lemma
can be applied after suppressing paths while retaining their four endpoints. -/
theorem no_four_distinct_boundary_vertices_of_K4
    (S : SphericalRotationSystem G)
    (hV : G.support.ncard = 4)
    (hE : G.edgeFinset.card = 6)
    (f : S.rotation.Face)
    (a b c d : V)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (ha : a ∈ boundaryVertices S.rotation f)
    (hb : b ∈ boundaryVertices S.rotation f)
    (hc : c ∈ boundaryVertices S.rotation f)
    (hd : d ∈ boundaryVertices S.rotation f) : False := by
  classical
  let R := S.rotation
  obtain ⟨qa, hqa⟩ := ha
  obtain ⟨qb, hqb⟩ := hb
  obtain ⟨qc, hqc⟩ := hc
  obtain ⟨qd, hqd⟩ := hd
  have distinguish :
      ∀ (p q : R.BoundaryDart f) (x y : V),
        p.1.fst = x → q.1.fst = y → x ≠ y → p ≠ q := by
    intro p q x y hp hq hxy hpq
    apply hxy
    calc
      x = p.1.fst := hp.symm
      _ = q.1.fst := congrArg (fun t : R.BoundaryDart f => t.1.fst) hpq
      _ = y := hq
  have h01 : qa ≠ qb := distinguish qa qb a b hqa hqb hab
  have h02 : qa ≠ qc := distinguish qa qc a c hqa hqc hac
  have h03 : qa ≠ qd := distinguish qa qd a d hqa hqd had
  have h12 : qb ≠ qc := distinguish qb qc b c hqb hqc hbc
  have h13 : qb ≠ qd := distinguish qb qd b d hqb hqd hbd
  have h23 : qc ≠ qd := distinguish qc qd c d hqc hqd hcd
  have hFour :
      ({qa, qb, qc, qd} : Finset (R.BoundaryDart f)).card = 4 := by
    simp [h01, h02, h03, h12, h13, h23]
  have hLe :
      ({qa, qb, qc, qd} : Finset (R.BoundaryDart f)).card ≤
        (Finset.univ : Finset (R.BoundaryDart f)).card :=
    Finset.card_le_card (Finset.subset_univ _)
  have hFace : 4 ≤ R.faceDegree f := by
    simpa only [hFour, Finset.card_univ, RotationSystem.faceDegree]
      using hLe
  exact no_facial_quadrilateral_of_four_vertices_six_edges S hV hE f hFace

/-- All four branch vertices of the crossing-path construction lie on the chosen
face. -/
theorem facialChord_four_distinct_boundary_vertices
    (hG : ThreeVertexConnected G)
    (S : SphericalRotationSystem G)
    (f : S.rotation.Face)
    (d : S.rotation.BoundaryDart f)
    (e : G.Dart)
    (hc : IsFacialChord S.rotation f e) :
    ∃ u v : V,
      e.fst ≠ u ∧ e.fst ≠ e.snd ∧ e.fst ≠ v ∧
      u ≠ e.snd ∧ u ≠ v ∧ e.snd ≠ v ∧
      e.fst ∈ boundaryVertices S.rotation f ∧
      u ∈ boundaryVertices S.rotation f ∧
      e.snd ∈ boundaryVertices S.rotation f ∧
      v ∈ boundaryVertices S.rotation f := by
  classical
  obtain ⟨hx, P, Q, u, v, T, hPQ, _hP, _hQ, _hT,
      _hdis, hu, hv, huv, _hTx, _hTy, hux, huy,
      hvx, hvy, _hmeet⟩ :=
    facialChord_ordered_exact_crossing_path hG S f d e hc
  have huP : u ∈ P.support :=
    (SimpleGraph.Walk.mem_support_iff P).2 (Or.inr hu)
  have hvQ : v ∈ Q.support :=
    (SimpleGraph.Walk.mem_support_iff Q).2 (Or.inr hv)
  have hBoundary :
      ∀ z : V, z ∈ (P.append Q).support →
        z ∈ boundaryVertices S.rotation f := by
    intro z hz
    have hzRot :
        z ∈ ((faceBoundaryWalk S.rotation f d).rotate e.fst hx).support := by
      rw [← hPQ]
      exact hz
    have hzWalk :
        z ∈ (faceBoundaryWalk S.rotation f d).support :=
      (SimpleGraph.Walk.mem_support_rotate_iff
        (faceBoundaryWalk S.rotation f d) e.fst hx).1 hzRot
    exact ((Set.ext_iff.mp
      (faceBoundaryWalk_support_eq S.rotation f d)) z).1 hzWalk
  have huFace : u ∈ boundaryVertices S.rotation f :=
    hBoundary u ((SimpleGraph.Walk.mem_support_append_iff P Q).2
      (Or.inl huP))
  have hvFace : v ∈ boundaryVertices S.rotation f :=
    hBoundary v ((SimpleGraph.Walk.mem_support_append_iff P Q).2
      (Or.inr hvQ))
  exact ⟨u, v, hux.symm, e.snd_ne_fst.symm, hvx.symm,
    huy, huv, hvy.symm, hc.1, huFace, hc.2.1, hvFace⟩

end FaceOrbit
end Whitney
end GraphFormalization

end

/-! ## Four faces for a fixed crossing ear -/

section

/-! The rank, four faces, boundary transport and bridges refer to one crossing ear. -/

namespace GraphFormalization
namespace Whitney
namespace FaceOrbit

open SimpleGraph
open GraphFormalization.FiveColor.OneEdgeRotation

universe u

/-- For the fixed crossing ear, the spanning extension has four faces and retains the
distinguished boundary. Every edge outside the core is a bridge with the same
face on both sides. -/
theorem facialChord_sameEar_fourFaces_boundary_and_bridges
    {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : ThreeVertexConnected G)
    (S : SphericalRotationSystem G)
    (f : S.rotation.Face)
    (d : S.rotation.BoundaryDart f)
    (e : G.Dart)
    (hc : IsFacialChord S.rotation f e)
    {u v : V} (P : G.Walk u v)
    (huv : u ≠ v)
    (hu : u ∈ (faceBoundaryWalk S.rotation f d).support)
    (hRank :
      (facialChordCoreGraph S.rotation f d e P).edgeFinset.card =
      (facialChordCoreGraph S.rotation f d e P).support.ncard + 2) :
    ∃ (H : SimpleGraph V) (SH : SphericalRotationSystem H),
      facialChordCoreGraph S.rotation f d e P ≤ H ∧
      H ≤ G ∧
      Nat.card SH.rotation.Face = 4 ∧
      (∃ q : H.Dart,
        boundaryVertices SH.rotation (SH.rotation.faceOfDart q) =
          boundaryVertices S.rotation f) ∧
      (∀ q : H.Dart,
        q.edge ∉ (facialChordCoreGraph S.rotation f d e P).edgeSet →
          SH.rotation.faceOfDart q =
            SH.rotation.faceOfDart q.symm) := by
  classical
  let K := facialChordCoreGraph S.rotation f d e P
  have hKG : K ≤ G :=
    facialChordCoreGraph_le S.rotation f d e P
  have hKconn : PreconnectedOnSupport K :=
    facialChordCoreGraph_preconnectedOnSupport_of_ear
      hG S f d e hc P huv hu
  have hKnonempty : K.support.Nonempty := by
    have hAdj : K.Adj e.fst e.snd :=
      (SimpleGraph.mem_edgeSet K).mp
        (facialChordCoreGraph_contains_chord S.rotation f d e P)
    exact ⟨e.fst, (SimpleGraph.mem_support K).2 ⟨e.snd, hAdj⟩⟩
  have hKrank : K.edgeSet.ncard = K.support.ncard + 2 := by
    simpa only [K, SimpleGraph.edgeFinset, Set.toFinset_card,
      Fintype.card_eq_nat_card] using hRank

  obtain ⟨F, T, hFK, hFT, hAcyclic, hReach,
    hTG, hTree, hSupport, _hJoin⟩ :=
      core_exists_spanning_extension_with_forest hG K hKG

  have hFourVertices : 4 ≤ Fintype.card V := hG.card_ge_four
  letI : Nontrivial V :=
    Fintype.one_lt_card_iff_nontrivial.mp
      (by omega : 1 < Fintype.card V)

  have hConnG : G.Connected :=
    threeVertexConnected_connected_graph hG
  have hGsupport : G.support = (Set.univ : Set V) :=
    hConnG.preconnected.support_eq_univ
  have hCardG : 3 ≤ G.support.ncard := by
    have hGcard : G.support.ncard = Fintype.card V := by
      rw [hGsupport]
      simp
    omega

  let H : SimpleGraph V := K ⊔ T
  have hHG : H ≤ G := sup_le hKG hTG
  have hKH : K ≤ H := le_sup_left
  have hHconn : H.Connected :=
    SimpleGraph.Connected.mono le_sup_right hTree.connected
  have hHsupport : H.support = (Set.univ : Set V) :=
    hSupport.trans hGsupport
  letI : DecidableRel H.Adj := Classical.decRel _

  let SH : SphericalRotationSystem H :=
    sphericalSpanningSubgraphRotation G S H hHG
      (preconnectedOnSupport_of_preconnected hHconn.preconnected)
      hSupport hCardG
  have hFour : Nat.card SH.rotation.Face = 4 :=
    spanning_extension_faceCard_eq_four_no_hForest
      hFK hFT hReach hAcyclic hKconn hKnonempty
      hTree hKrank hHsupport SH

  have hPreserved :
      ∃ q : H.Dart,
        boundaryVertices SH.rotation (SH.rotation.faceOfDart q) =
          boundaryVertices S.rotation f := core_spanning_extension_preserves_facial_vertices
      S f d e P H hKH hHG

  have hBridgeFaces : ∀ q : H.Dart,
      q.edge ∉ K.edgeSet →
        SH.rotation.faceOfDart q =
          SH.rotation.faceOfDart q.symm := by
    intro q hOutside
    exact spanningForest_extension_outside_core_faces_eq
      hFK hFT hReach hTree SH.rotation q hOutside

  exact ⟨H, SH, hKH, hHG, hFour, hPreserved, hBridgeFaces⟩

end FaceOrbit
end Whitney
end GraphFormalization

end

/-! ## Consistency of local orientations -/

section

namespace GraphFormalization
namespace Whitney
namespace FaceOrbit

open SimpleGraph

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The cyclic order of the darts leaving a fixed vertex. -/
def localRotationAt
    (R : RotationSystem G) (v : V) :
    Equiv.Perm {d : G.Dart // d.1.fst = v} :=
  R.rotation.subtypePerm (by
    intro d
    constructor
    · intro hd
      calc
        d.fst = (R.rotation d).fst :=
          (R.rotation_fst d).symm
        _ = v := hd
    · intro hd
      calc
        (R.rotation d).fst = d.fst :=
          R.rotation_fst d
        _ = v := hd)

/-- Applying the inverse local rotation is the same as applying the
inverse global rotation to the underlying dart. -/
theorem localRotationAt_inv_apply
    (R : RotationSystem G) (v : V)
    (d : {e : G.Dart // e.1.fst = v}) :
    (localRotationAt R v)⁻¹ d =
      ⟨R.rotation⁻¹ d.1,
        (inverse_rotation_fst R d.1).trans d.2⟩ := by
  apply (localRotationAt R v).injective
  simp [localRotationAt]

@[simp] theorem localRotationAt_coe
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G) (v : V)
    (d : {e : G.Dart // e.fst = v}) :
    ((localRotationAt R v d : {e : G.Dart // e.fst = v}) : G.Dart) =
      R.rotation (d : G.Dart) := rfl
theorem rotation_eq_of_localRotationAt_eq
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (S T : RotationSystem G)
    (h : ∀ v : V,
      localRotationAt T v = localRotationAt S v) :
    T.rotation = S.rotation := by
  apply Equiv.ext
  intro d
  have hd := congrArg
    (fun p : Equiv.Perm {e : G.Dart // e.fst = d.fst} =>
      ((p ⟨d, rfl⟩ : {e : G.Dart // e.fst = d.fst}) : G.Dart))
    (h d.fst)
  simpa using hd

/-- Reversal of the local cyclic order at every vertex determines
the globally reversed rotation permutation. -/
theorem rotation_eq_inverse_of_localRotationAt_eq_inv
    (S T : RotationSystem G)
    (h : ∀ v : V,
      localRotationAt T v = (localRotationAt S v)⁻¹) :
    T.rotation = S.rotation⁻¹ := by
  apply Equiv.ext
  intro d
  have hd := congrArg
    (fun p : Equiv.Perm {e : G.Dart // e.fst = d.fst} =>
      ((p ⟨d, rfl⟩ :
        {e : G.Dart // e.fst = d.fst}) : G.Dart))
    (h d.fst)
  simpa only [
    localRotationAt_coe,
    localRotationAt_inv_apply,
    Subtype.coe_mk
  ] using hd

/--
Whitney's conclusion in the uniform local-orientation case.

At each vertex the two local cyclic orders agree or are reverses.
If every edge has endpoints of the same local orientation type,
connectedness forces that type to be constant throughout the graph.
-/
theorem whitney_unique_of_local_orientation_consistent
    (hG : ThreeVertexConnected G)
    (S T : SphericalRotationSystem G)
    (hLocal : ∀ v : V,
      localRotationAt T.rotation v =
        localRotationAt S.rotation v ∨
      localRotationAt T.rotation v =
        (localRotationAt S.rotation v)⁻¹)
    (hEdge : ∀ d : G.Dart,
      (localRotationAt T.rotation d.fst =
        localRotationAt S.rotation d.fst) ↔
      (localRotationAt T.rotation d.snd =
        localRotationAt S.rotation d.snd)) :
    T.rotation.rotation = S.rotation.rotation ∨
      T.rotation.rotation = S.rotation.rotation⁻¹ := by
  classical

  let same : V → Prop := fun v =>
    localRotationAt T.rotation v =
      localRotationAt S.rotation v

  have hEdgeAdj : ∀ {x y : V}, G.Adj x y →
      (same x ↔ same y) := by
    intro x y hxy
    let d : G.Dart := ⟨(x, y), hxy⟩
    simpa [same, d] using hEdge d

  have hAlong :
      ∀ {x y : V},
        Relation.ReflTransGen G.Adj x y →
          (same x ↔ same y) := by
    intro x y hxy
    induction hxy with
    | refl =>
        exact Iff.rfl
    | @tail y z hxy hyz ih =>
        exact ih.trans (hEdgeAdj hyz)

  have hFour : 4 ≤ Fintype.card V :=
    hG.card_ge_four

  have hCard : 1 < Fintype.card V := by
    omega

  letI : Nontrivial V :=
    Fintype.one_lt_card_iff_nontrivial.mp hCard

  have hEmpty :
    (deleteVertices G (∅ : Finset V)).Connected := hG.2 ∅ (by simp)

  let f : deleteVertices G (∅ : Finset V) →g G :=
    (SimpleGraph.Embedding.induce
      (G := G) {v : V | v ∉ (∅ : Finset V)}).toHom

  have hf : Function.Surjective f := by
    intro v
    exact ⟨⟨v, by simp⟩, rfl⟩

  have hConn : G.Connected :=
    hEmpty.map f hf

  have hSupport : G.support = (Set.univ : Set V) :=
    hConn.preconnected.support_eq_univ

  have hVpos : 0 < Fintype.card V := by
    omega

  let v0 : V :=
    Classical.choice (Fintype.card_pos_iff.mp hVpos)

  have hAll : ∀ v : V, same v ↔ same v0 := by
    intro v
    have hv : v ∈ G.support := by
      rw [hSupport]
      simp
    have hv0 : v0 ∈ G.support := by
      rw [hSupport]
      simp
    have hReach : G.Reachable v v0 :=
      hConn.preconnected v v0
    exact hAlong
      ((G.reachable_iff_reflTransGen v v0).1 hReach)

  by_cases hbase : same v0
  · have hSameAll : ∀ v : V, same v := by
      intro v
      exact (hAll v).2 hbase
    exact Or.inl
      (rotation_eq_of_localRotationAt_eq
        S.rotation T.rotation hSameAll)
  · have hNoSame : ∀ v : V, ¬ same v := by
      intro v hv
      exact hbase ((hAll v).1 hv)

    have hInverseAll : ∀ v : V,
        localRotationAt T.rotation v =
          (localRotationAt S.rotation v)⁻¹ := by
      intro v
      rcases hLocal v with heq | hinv
      · exact False.elim (hNoSame v heq)
      · exact hinv

    exact Or.inr
      (rotation_eq_inverse_of_localRotationAt_eq_inv
        S.rotation T.rotation hInverseAll)
/-- If every dart's initial vertex has another outgoing dart,
the face permutation has no orbit of length one or two. -/

theorem facePerm_sq_ne_self_of_alternative_outgoing
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    [Fintype V] [DecidableEq V]
    (R : RotationSystem G)
    (hAlt : ∀ d : G.Dart,
      ∃ q : G.Dart, q.fst = d.fst ∧ q ≠ d) :
    ∀ d : G.Dart, R.facePerm (R.facePerm d) ≠ d := by
  intro d hsq

  -- A two-step face orbit forces both endpoints to have
  -- at most one neighbor.
  obtain ⟨hfstSub, _hsndSub⟩ :=
    R.endpoint_neighborSets_subsingleton_of_facePerm_sq_eq d hsq

  -- Choose another dart with the same initial vertex.
  obtain ⟨q, hqfst, hqne⟩ := hAlt d

  -- The two darts must have different terminal vertices.
  have hqSndNe : q.snd ≠ d.snd := by
    intro hsnd
    apply hqne
    apply SimpleGraph.Dart.toProd_injective
    apply Prod.ext
    · exact hqfst
    · exact hsnd

  -- Both terminal vertices belong to the neighbor set of d.fst.
  have hqMem : q.snd ∈ G.neighborSet d.fst := by
    simpa [hqfst] using q.adj

  have hdMem : d.snd ∈ G.neighborSet d.fst := d.adj

  -- But that neighbor set is a subsingleton, a contradiction.
  have hEq : q.snd = d.snd :=
  hfstSub hqMem hdMem
  exact hqSndNe hEq

noncomputable section ClassicalBoundaryDecidable

local instance (p : Prop) : Decidable p :=
  Classical.propDecidable p

@[deprecated_arg hb _hb (since := "2026-12-07")]
theorem no_four_branch_face_incidence
    {V : Type u} [Fintype V] [DecidableEq V]
    {K H : SimpleGraph V}
    [DecidableRel K.Adj] [DecidableRel H.Adj]
    (hKH : K ≤ H)
    (hOutside : ∀ d : H.Dart,
      d.edge ∉ K.edgeSet → H.IsBridge d.edge)
    (R : RotationSystem H)
    (b : Fin 4 → V)
    (_hb : Function.Injective b)
    (hBsupport : ∀ i : Fin 4, b i ∈ K.support)
    (hCoreDarts : ∀ i : Fin 4,
      (Finset.univ.filter
        (fun d : H.Dart =>
          d.fst = b i ∧ d.edge ∈ K.edgeSet)).card ≤ 3)
    (hFaceCount : Nat.card R.Face = 4)
    (f₀ : R.Face)
    (hAll : ∀ i : Fin 4,
      b i ∈ boundaryVertices R f₀)
    (hEveryFace : ∀ f : R.Face,
      3 ≤ (Finset.univ.filter
        (fun i : Fin 4 =>
          b i ∈ boundaryVertices R f)).card) :
    False := by

  let incident : Fin 4 → R.Face → Prop :=
    fun i f => b i ∈ boundaryVertices R f

  have hF : Fintype.card R.Face = 4 := by
    simpa only [Nat.card_eq_fintype_card] using hFaceCount

  -- Each branch vertex is incident with at most three faces.
  have hBranch : ∀ i : Fin 4,
      (Finset.univ.filter
        (fun f : R.Face => incident i f)).card ≤ 3 := by
    intro i

    let Fs : Finset R.Face :=
      Finset.univ.filter
        (fun f : R.Face => incident i f)

    let Ds : Finset H.Dart :=
      Finset.univ.filter
        (fun d : H.Dart =>
          d.fst = b i ∧ d.edge ∈ K.edgeSet)

    have hSub : Fs ⊆ Ds.image R.faceOfDart := by
      intro f hf

      have hfx : b i ∈ boundaryVertices R f := by
        simpa [incident] using
          (Finset.mem_filter.mp hf).2

      obtain ⟨q, hqx, hqK, hqf⟩ :=
        incident_face_has_outgoing_core_dart
          hKH hOutside R (b i) (hBsupport i) f hfx

      apply Finset.mem_image.mpr
      refine ⟨q, ?_, hqf⟩

      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ⟨hqx, hqK⟩⟩

    have hle : Fs.card ≤ Ds.card := by
      calc
        Fs.card ≤ (Ds.image R.faceOfDart).card :=
          Finset.card_le_card hSub
        _ ≤ Ds.card :=
          Finset.card_image_le

    calc
      (Finset.univ.filter
          (fun f : R.Face => incident i f)).card
          = Fs.card := rfl
      _ ≤ Ds.card := hle
      _ ≤ 3 := hCoreDarts i

  -- Every face contains at least three branch vertices.
  have hFace : ∀ f : R.Face,
      3 ≤ (Finset.univ.filter
        (fun i : Fin 4 => incident i f)).card := by
    intro f
    simpa [incident] using hEveryFace f

  have hAll' : ∀ i : Fin 4, incident i f₀ := by
    intro i
    simpa [incident] using hAll i

  have hB : Fintype.card (Fin 4) = 4 := by
    simp

  -- Four faces, four branches, and the incidence bounds
  -- contradict the existence of a face containing all branches.
  exact k4_branch_face_incidence_impossible_atMostThree
    incident hB hF hBranch hFace f₀ hAll'




end ClassicalBoundaryDecidable

end FaceOrbit
end Whitney
end GraphFormalization

end
