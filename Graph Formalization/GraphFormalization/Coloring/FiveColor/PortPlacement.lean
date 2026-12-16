import GraphFormalization.Coloring.FiveColor.TreeCotree

/-!
# Edge deletion and the five-color theorem

Merging two distinct incident faces contracts the corresponding edge of the dual tree
when the deleted edge is dual. Deleting a primal edge instead creates a cut. If a
surviving edge crosses the cut, the certificate identifies the dual edge
corresponding to the replacement.
-/

namespace GraphFormalization

universe u

open SimpleGraph

namespace FiveColor
namespace OneEdgeTreeCotree

open OneEdgeRotation

variable {V : Type u} {G : SimpleGraph V}
variable {R : RotationSystem G}

/-! ### A concrete model of the merged old-face quotient -/

/-- Normalize the left incident old face to the right incident face and leave
all other old faces unchanged.  Under `hfaces`, the result avoids the left
face. -/
noncomputable def normalizeMergedOldFace
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (hfaces : R.faceOfDart d.symm ≠ R.faceOfDart d)
    (f : R.Face) :
    OldFaceExceptDeletedLeft R d := by
  classical
  by_cases hf : f = R.faceOfDart d
  · exact ⟨R.faceOfDart d.symm, hfaces⟩
  · exact ⟨f, hf⟩

@[simp]
theorem normalizeMergedOldFace_left
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (hfaces : R.faceOfDart d.symm ≠ R.faceOfDart d) :
    normalizeMergedOldFace R d hfaces (R.faceOfDart d) =
      ⟨R.faceOfDart d.symm, hfaces⟩ := by
  classical
  simp [normalizeMergedOldFace]

@[simp]
theorem normalizeMergedOldFace_of_ne_left
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (hfaces : R.faceOfDart d.symm ≠ R.faceOfDart d)
    (f : R.Face)
    (hf : f ≠ R.faceOfDart d) :
    normalizeMergedOldFace R d hfaces f = ⟨f, hf⟩ := by
  classical
  simp [normalizeMergedOldFace, hf]

/-- The normalization is constant on the merged-pair equivalence relation. -/
theorem normalizeMergedOldFace_eq_of_related
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (hfaces : R.faceOfDart d.symm ≠ R.faceOfDart d)
    {f g : R.Face}
    (hfg : FacePairMerged R d f g) :
    normalizeMergedOldFace R d hfaces f =
      normalizeMergedOldFace R d hfaces g := by
  classical
  apply Subtype.ext
  rcases hfg with hfg | ⟨hf, hg⟩
  · subst g
    rfl
  · rcases hf with hf | hf <;> rcases hg with hg | hg
    · subst f
      subst g
      rfl
    · subst f
      subst g
      simp [normalizeMergedOldFace, hfaces]
    · subst f
      subst g
      simp [normalizeMergedOldFace, hfaces]
    · subst f
      subst g
      rfl

/-- Map the merged old-face quotient to the concrete old-face subtype. -/
noncomputable def mergedOldFaceQuotientToExcept
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (hfaces : R.faceOfDart d.symm ≠ R.faceOfDart d) :
    Quotient (facePairMergedSetoid R d) →
      OldFaceExceptDeletedLeft R d :=
  Quotient.lift
    (normalizeMergedOldFace R d hfaces)
    (fun _ _ h => normalizeMergedOldFace_eq_of_related R d hfaces h)

/-- Insert an old face different from the left incident face into the merged
quotient. -/
def oldFaceExceptToMergedQuotient
    {G : SimpleGraph V}
    (R : RotationSystem G)
    (d : G.Dart) :
    OldFaceExceptDeletedLeft R d →
      Quotient (facePairMergedSetoid R d) :=
  fun f => Quotient.mk (facePairMergedSetoid R d) (f : R.Face)

/-- Normalizing a non-left old face does nothing. -/
theorem mergedOldFaceQuotientToExcept_oldFaceExcept
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (hfaces : R.faceOfDart d.symm ≠ R.faceOfDart d)
    (f : OldFaceExceptDeletedLeft R d) :
    mergedOldFaceQuotientToExcept R d hfaces
        (oldFaceExceptToMergedQuotient R d f) = f := by
  apply Subtype.ext
  simp [mergedOldFaceQuotientToExcept,
    oldFaceExceptToMergedQuotient,
    normalizeMergedOldFace, f.2]

/-- Every quotient class is recovered after normalization and reinsertion. -/
theorem oldFaceExceptToMergedQuotient_mergedOldFaceQuotientToExcept
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (hfaces : R.faceOfDart d.symm ≠ R.faceOfDart d)
    (x : Quotient (facePairMergedSetoid R d)) :
    oldFaceExceptToMergedQuotient R d
        (mergedOldFaceQuotientToExcept R d hfaces x) = x := by
  classical
  refine Quotient.inductionOn x ?_
  intro f
  by_cases hf : f = R.faceOfDart d
  · subst f
    change
      Quotient.mk (facePairMergedSetoid R d)
          ((normalizeMergedOldFace R d hfaces
              (R.faceOfDart d) :
            OldFaceExceptDeletedLeft R d) : R.Face) =
        Quotient.mk (facePairMergedSetoid R d)
          (R.faceOfDart d)

    rw [normalizeMergedOldFace_left R d hfaces]

    apply Quotient.sound
    show
      FacePairMerged R d
        (R.faceOfDart d.symm)
        (R.faceOfDart d)
    exact Or.inr ⟨Or.inr rfl, Or.inl rfl⟩

  · change
      Quotient.mk (facePairMergedSetoid R d)
          ((normalizeMergedOldFace R d hfaces f :
            OldFaceExceptDeletedLeft R d) : R.Face) =
        Quotient.mk (facePairMergedSetoid R d) f

    rw [normalizeMergedOldFace_of_ne_left R d hfaces f hf]

/-- When the incident old faces are distinct, merging them is concretely the
same as deleting the left face from the old face type. -/
noncomputable def mergedOldFaceQuotientEquiv
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (hfaces : R.faceOfDart d.symm ≠ R.faceOfDart d) :
    Quotient (facePairMergedSetoid R d) ≃
      OldFaceExceptDeletedLeft R d where
  toFun := mergedOldFaceQuotientToExcept R d hfaces
  invFun := oldFaceExceptToMergedQuotient R d
  left_inv := oldFaceExceptToMergedQuotient_mergedOldFaceQuotientToExcept
    R d hfaces
  right_inv := mergedOldFaceQuotientToExcept_oldFaceExcept
    R d hfaces

/-! ### The quotient has an explicit section into actual deleted faces -/

/-- The representative map is a section of the quotient map on
every old face different from the left incident face. -/
theorem deletedFaceToMergedOldFace_oldFaceExcept
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (f : OldFaceExceptDeletedLeft R d) :
    deletedFaceToMergedOldFace R d
        (oldFaceExceptToDeletedFace R d f) =
      oldFaceExceptToMergedQuotient R d f := by
  change
    deletedFaceToMergedOldFace R d
        ((rotationSystemAfterDartDeletion R d).faceOfDart
          (deletedDartOfOldFaceExcept R d f)) = _
  rw [deletedFaceToMergedOldFace_faceOfDart]
  rw [oldFaceOf_deletedDartOfOldFaceExcept]
  rfl

/-- Canonical map from the merged old-face quotient into the actual deleted
face type. -/
noncomputable def mergedOldFaceToDeletedFace
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (hfaces : R.faceOfDart d.symm ≠ R.faceOfDart d) :
    Quotient (facePairMergedSetoid R d) →
      (rotationSystemAfterDartDeletion R d).Face :=
  fun x =>
    oldFaceExceptToDeletedFace R d
      (mergedOldFaceQuotientEquiv R d hfaces x)

/-- Mapping a quotient class to a deleted face and back gives the original
class. -/
theorem deletedFaceToMergedOldFace_mergedOldFaceToDeletedFace
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (hfaces : R.faceOfDart d.symm ≠ R.faceOfDart d)
    (x : Quotient (facePairMergedSetoid R d)) :
    deletedFaceToMergedOldFace R d
        (mergedOldFaceToDeletedFace R d hfaces x) = x := by
  unfold mergedOldFaceToDeletedFace
  rw [deletedFaceToMergedOldFace_oldFaceExcept]
  exact (mergedOldFaceQuotientEquiv R d hfaces).symm_apply_apply x

/-- In particular the concrete quotient-to-deleted-face map is injective. -/
theorem mergedOldFaceToDeletedFace_injective
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (hfaces : R.faceOfDart d.symm ≠ R.faceOfDart d) :
    Function.Injective (mergedOldFaceToDeletedFace R d hfaces) := by
  intro x y hxy
  have := congrArg (deletedFaceToMergedOldFace R d) hxy
  simpa [deletedFaceToMergedOldFace_mergedOldFaceToDeletedFace]
    using this

/-- The quotient section and its left inverse transport the contracted dual tree. -/
structure DeletedFaceMergeSectionData
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (hfaces : R.faceOfDart d.symm ≠ R.faceOfDart d) where
  toDeleted :
    Quotient (facePairMergedSetoid R d) →
      (rotationSystemAfterDartDeletion R d).Face
  toMerged :
    (rotationSystemAfterDartDeletion R d).Face →
      Quotient (facePairMergedSetoid R d)
  leftInverse : Function.LeftInverse toMerged toDeleted

/-- Concrete merged-face section data. -/
noncomputable def deletedFaceMergeSectionData
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (hfaces : R.faceOfDart d.symm ≠ R.faceOfDart d) :
    DeletedFaceMergeSectionData R d hfaces where
  toDeleted := mergedOldFaceToDeletedFace R d hfaces
  toMerged := deletedFaceToMergedOldFace R d
  leftInverse := deletedFaceToMergedOldFace_mergedOldFaceToDeletedFace
    R d hfaces

/-! ### The fundamental primal cut -/

/-- The left side of the fundamental cut obtained by deleting `d.edge` from
the old primal spanning tree. -/
def InDeletedPrimalLeft
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (v : V) : Prop :=
  (deletedPrimalForest T d).Reachable d.fst v

/-- The left endpoint belongs to the left side. -/
theorem inDeletedPrimalLeft_fst
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart) :
    InDeletedPrimalLeft T d d.fst :=
  SimpleGraph.Reachable.refl d.fst

/-- A host dart crosses the fundamental cut when its endpoints lie on opposite
sides. -/
def DartCrossesDeletedPrimalCut
    (T : R.TreeCotreeCertificate)
    (d q : G.Dart) : Prop :=
  InDeletedPrimalLeft T d q.fst ↔
    ¬ InDeletedPrimalLeft T d q.snd

/-- Symmetry of the crossing predicate under dart reversal. -/
theorem dartCrossesDeletedPrimalCut_symm
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d q : G.Dart) :
    DartCrossesDeletedPrimalCut T d q.symm ↔
      DartCrossesDeletedPrimalCut T d q := by
  unfold DartCrossesDeletedPrimalCut
  change
    (InDeletedPrimalLeft T d q.snd ↔
        ¬ InDeletedPrimalLeft T d q.fst) ↔
      (InDeletedPrimalLeft T d q.fst ↔
        ¬ InDeletedPrimalLeft T d q.snd)
  tauto

/-- Every surviving old primal edge stays inside one side of the fundamental
cut. -/
theorem not_crosses_of_deletedPrimalForest_adj
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d q : G.Dart)
    (hq : (deletedPrimalForest T d).Adj q.fst q.snd) :
    ¬ DartCrossesDeletedPrimalCut T d q := by
  intro hcross

  have hreach :
      InDeletedPrimalLeft T d q.fst ↔
        InDeletedPrimalLeft T d q.snd := by
    constructor
    · intro h
      exact SimpleGraph.Reachable.trans
        h
        (SimpleGraph.Adj.reachable hq)

    · intro h
      exact SimpleGraph.Reachable.trans
        h
        (SimpleGraph.Adj.reachable
          ((deletedPrimalForest T d).symm hq))

  unfold DartCrossesDeletedPrimalCut at hcross
  tauto

/-- A surviving old primal edge cannot cross the fundamental cut. -/
theorem not_crosses_of_old_primal_of_ne_deleted
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d q : G.Dart)
    (hqPrimal : T.primalTree.Adj q.fst q.snd)
    (hqne : q.edge ≠ d.edge) :
    ¬ DartCrossesDeletedPrimalCut T d q := by
  apply not_crosses_of_deletedPrimalForest_adj R T d q
  rw [deletedPrimalForest, SimpleGraph.deleteEdges_adj]
  exact ⟨hqPrimal, by simpa using hqne⟩

/-- A crossing host edge different from the deleted edge cannot be classified
on the old primal side. -/
theorem crossing_edge_not_oldPrimal
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d q : G.Dart)
    (hqne : q.edge ≠ d.edge)
    (hcross : DartCrossesDeletedPrimalCut T d q) :
    q.edge ∉ T.primalTree.edgeSet := by
  intro hmem
  have hAdj : T.primalTree.Adj q.fst q.snd := by
    simpa using hmem
  exact not_crosses_of_old_primal_of_ne_deleted
    R T d q hAdj hqne hcross

/-- Every crossing host edge other than the deleted primal edge is returned by
the old certificate as a concrete dual-tree edge. -/
theorem crossing_edge_partition_isDual
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d q : G.Dart)
    (hqne : q.edge ≠ d.edge)
    (hcross : DartCrossesDeletedPrimalCut T d q) :
    ∃ td : T.dualTree.edgeSet,
      T.edgePartition
          (⟨q.edge, by simp⟩ : G.edgeSet) =
        Sum.inr td := by
  cases hpart :
      T.edgePartition
        (⟨q.edge, by simp⟩ : G.edgeSet) with
  | inl tp =>
      exfalso
      apply crossing_edge_not_oldPrimal R T d q hqne hcross
      have hEq :
          (q.edge : Sym2 V) = (tp : Sym2 V) :=
        T.primal_part_preserves_edge
          (⟨q.edge, by simp⟩ : G.edgeSet)
          tp hpart
      rw [hEq]
      exact tp.2
  | inr td =>
      exact ⟨td, rfl⟩

/-- A crossing edge comes with the exact old dual face pair represented by its
certificate edge. -/
theorem crossing_edge_gives_oldDualFaceEdge
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d q : G.Dart)
    (hqne : q.edge ≠ d.edge)
    (hcross : DartCrossesDeletedPrimalCut T d q) :
    ∃ td : T.dualTree.edgeSet,
      T.edgePartition
          (⟨q.edge, by simp⟩ : G.edgeSet) =
          Sum.inr td ∧
      (td : Sym2 R.Face) =
        s(R.faceOfDart q, R.faceOfDart q.symm) := by
  obtain ⟨td, hpart⟩ :=
    crossing_edge_partition_isDual R T d q hqne hcross
  obtain ⟨r, hredge, hrfaces⟩ :=
    T.dual_part_is_face_edge
      (⟨q.edge, by simp⟩ : G.edgeSet)
      td hpart
  have hRq : r = q ∨ r = q.symm := (SimpleGraph.dart_edge_eq_iff r q).mp hredge
  rcases hRq with rfl | rfl
  · exact ⟨td, hpart, hrfaces⟩
  · refine ⟨td, hpart, ?_⟩
    simpa [Sym2.eq_swap] using hrfaces

/-! ### Concrete endpoint data for the primal branch -/

/-- A primal classification identifies the deleted edge with the concrete old
primal-tree edge returned by the partition. -/
theorem primal_partition_edge_value
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (tp : T.primalTree.edgeSet)
    (hpart : T.edgePartition (dartHostEdge d) = Sum.inl tp) :
    (tp : Sym2 V) = d.edge := by
  have h := T.primal_part_preserves_edge (dartHostEdge d) tp hpart
  simpa [dartHostEdge] using h.symm

/-- In the primal branch the deleted dart is an actual edge of the old primal
tree. -/
theorem primalTree_adj_endpoints_of_partition
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (tp : T.primalTree.edgeSet)
    (hpart : T.edgePartition (dartHostEdge d) = Sum.inl tp) :
    T.primalTree.Adj d.fst d.snd := by
  have hval := primal_partition_edge_value R T d tp hpart
  have hmem : d.edge ∈ T.primalTree.edgeSet := by
    rw [← hval]
    exact tp.2
  simpa using hmem

theorem not_reachable_endpoints_deletedPrimalForest_of_primal_partition
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (tp : T.primalTree.edgeSet)
    (hpart : T.edgePartition (dartHostEdge d) = Sum.inl tp) :
    ¬ (deletedPrimalForest T d).Reachable d.fst d.snd := by
  have hbridge : T.primalTree.IsBridge s(d.fst, d.snd) :=
    (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp
      T.primalTree_isTree.isAcyclic)
      (primalTree_adj_endpoints_of_partition R T d tp hpart)

  have hnot :=
    (SimpleGraph.isBridge_iff.mp hbridge).2

  unfold deletedPrimalForest
  change
    ¬ (T.primalTree.deleteEdges
        ({s(d.fst, d.snd)} : Set (Sym2 V))).Reachable
        d.fst d.snd
  exact hnot

/-- Hence the right endpoint lies outside the selected left side. -/
theorem not_inDeletedPrimalLeft_snd_of_primal_partition
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (tp : T.primalTree.edgeSet)
    (hpart : T.edgePartition (dartHostEdge d) = Sum.inl tp) :
    ¬ InDeletedPrimalLeft T d d.snd := not_reachable_endpoints_deletedPrimalForest_of_primal_partition
    R T d tp hpart

/-- The deleted primal dart itself crosses the fundamental cut. -/
theorem deleted_dart_crosses_primal_cut
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (tp : T.primalTree.edgeSet)
    (hpart : T.edgePartition (dartHostEdge d) = Sum.inl tp) :
    DartCrossesDeletedPrimalCut T d d := by
  unfold DartCrossesDeletedPrimalCut
  constructor
  · intro _
    exact not_inDeletedPrimalLeft_snd_of_primal_partition
      R T d tp hpart
  · intro _
    exact inDeletedPrimalLeft_fst R T d

end OneEdgeTreeCotree
end FiveColor
end GraphFormalization

/-!
## Exchanging a primal edge

A path in the deleted host between the endpoints of the removed tree edge crosses its
fundamental cut. The crossing edge reconnects the primal tree and determines which
dual edge to remove.
-/

namespace GraphFormalization

universe u

open SimpleGraph

namespace FiveColor
namespace OneEdgeTreeCotree

open OneEdgeRotation

variable {V : Type u} {G : SimpleGraph V}
variable {R : RotationSystem G}

/-! ### A predicate change along a walk produces an actual crossing dart -/

/-- If a vertex predicate holds at the beginning of a walk and fails at its
end, one oriented edge of the walk crosses from the predicate side to its
complement. -/
theorem exists_dart_crossing_predicate_of_walk
    {H : SimpleGraph V}
    (P : V → Prop)
    {a b : V}
    (p : H.Walk a b)
    (ha : P a)
    (hb : ¬ P b) :
    ∃ q : H.Dart, P q.fst ∧ ¬ P q.snd := by
  induction p with
  | nil =>
      exact False.elim (hb ha)
  | @cons a c b hac p ih =>
      by_cases hc : P c
      · exact ih hc hb
      · exact ⟨⟨(a, c), hac⟩, ha, hc⟩

/-- Reachability form of the preceding walk lemma. -/
theorem exists_dart_crossing_predicate_of_reachable
    {H : SimpleGraph V}
    (P : V → Prop)
    {a b : V}
    (hab : H.Reachable a b)
    (ha : P a)
    (hb : ¬ P b) :
    ∃ q : H.Dart, P q.fst ∧ ¬ P q.snd := by
  rcases hab with ⟨p⟩
  exact exists_dart_crossing_predicate_of_walk P p ha hb

/-! ### Every deleted-host dart is a surviving old host dart -/

/-- The old host dart underlying a dart of the one-edge-deleted graph. -/
noncomputable def oldDartOfDeletedHostDart
    {G : SimpleGraph V}
    (d : G.Dart)
    (q : (DeletedHostGraph G d).Dart) : G.Dart :=
  (deleteDartEdgeDartEquiv G d q).1

@[simp]
theorem oldDartOfDeletedHostDart_fst
    {G : SimpleGraph V}
    (d : G.Dart)
    (q : (DeletedHostGraph G d).Dart) :
    (oldDartOfDeletedHostDart d q).fst = q.fst := rfl
@[simp]
theorem oldDartOfDeletedHostDart_snd
    {G : SimpleGraph V}
    (d : G.Dart)
    (q : (DeletedHostGraph G d).Dart) :
    (oldDartOfDeletedHostDart d q).snd = q.snd := rfl
/-- The underlying old dart cannot be either orientation of the removed edge. -/
theorem oldDartOfDeletedHostDart_ne_left
    {G : SimpleGraph V}
    (d : G.Dart)
    (q : (DeletedHostGraph G d).Dart) :
    oldDartOfDeletedHostDart d q ≠ d :=
  (deleteDartEdgeDartEquiv G d q).2.1

/-- Reverse-orientation version of the preceding survival fact. -/
theorem oldDartOfDeletedHostDart_ne_right
    {G : SimpleGraph V}
    (d : G.Dart)
    (q : (DeletedHostGraph G d).Dart) :
    oldDartOfDeletedHostDart d q ≠ d.symm :=
  (deleteDartEdgeDartEquiv G d q).2.2

/-- Consequently its unordered edge is different from the removed edge. -/
theorem oldDartOfDeletedHostDart_edge_ne
    {G : SimpleGraph V}
    (d : G.Dart)
    (q : (DeletedHostGraph G d).Dart) :
    (oldDartOfDeletedHostDart d q).edge ≠ d.edge := by
  intro hEq
  rcases (SimpleGraph.dart_edge_eq_iff
      (oldDartOfDeletedHostDart d q) d).mp hEq with h | h
  · exact oldDartOfDeletedHostDart_ne_left d q h
  · exact oldDartOfDeletedHostDart_ne_right d q h

/-- Crossing the cut is unchanged when a deleted-host dart is viewed in the
old host graph. -/
theorem oldDartOfDeletedHostDart_crosses_iff
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (q : (DeletedHostGraph G d).Dart) :
    DartCrossesDeletedPrimalCut T d
        (oldDartOfDeletedHostDart d q) ↔
      (InDeletedPrimalLeft T d q.fst ↔
        ¬ InDeletedPrimalLeft T d q.snd) := Iff.rfl
/-! ### Extracting the controlled exchange edge -/

/-- In the primal branch, connectedness of the deleted host produces a real
surviving edge across the fundamental cut. -/
theorem exists_deletedHostDart_crossing_primal_cut
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (tp : T.primalTree.edgeSet)
    (hpart : T.edgePartition (dartHostEdge d) = Sum.inl tp)
    (hconn : (DeletedHostGraph G d).Connected) :
    ∃ q : (DeletedHostGraph G d).Dart,
      InDeletedPrimalLeft T d q.fst ∧
      ¬ InDeletedPrimalLeft T d q.snd := by
  have hreach :
      (DeletedHostGraph G d).Reachable d.fst d.snd :=
    hconn.preconnected d.fst d.snd
  exact
    exists_dart_crossing_predicate_of_reachable
      (InDeletedPrimalLeft T d)
      hreach
      (inDeletedPrimalLeft_fst R T d)
      (not_inDeletedPrimalLeft_snd_of_primal_partition
        R T d tp hpart)

theorem exists_oldDart_crossing_primal_cut
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (tp : T.primalTree.edgeSet)
    (hpart : T.edgePartition (dartHostEdge d) = Sum.inl tp)
    (hconn : (DeletedHostGraph G d).Connected) :
    ∃ q : G.Dart,
      q.edge ≠ d.edge ∧
      DartCrossesDeletedPrimalCut T d q := by
  obtain ⟨q, hqL, hqR⟩ :=
    exists_deletedHostDart_crossing_primal_cut
      R T d tp hpart hconn

  refine ⟨oldDartOfDeletedHostDart d q,
    oldDartOfDeletedHostDart_edge_ne d q, ?_⟩

  exact
    (oldDartOfDeletedHostDart_crosses_iff R T d q).2
      ⟨fun _ => hqR, fun _ => hqL⟩

/-- The complete single-exchange data in the connected primal-deletion branch.
The promoted host edge and the exact old dual-tree edge representing it are
stored together with the old incident-face equality. -/
structure ConnectedPrimalExchangeData
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart) where
  promotedDart : G.Dart
  promoted_ne_deleted : promotedDart.edge ≠ d.edge
  promoted_crosses :
    DartCrossesDeletedPrimalCut T d promotedDart
  promotedDualEdge : T.dualTree.edgeSet
  promoted_partition :
    T.edgePartition
        (⟨promotedDart.edge, by simp⟩ :
          G.edgeSet) =
      Sum.inr promotedDualEdge
  promoted_face_pair :
    (promotedDualEdge : Sym2 R.Face) =
      s(R.faceOfDart promotedDart,
        R.faceOfDart promotedDart.symm)

/-- Construct the controlled exchange data from connectedness of the deleted
host. This contains no arbitrary spanning-tree extension. -/
noncomputable def connectedPrimalExchangeData
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (tp : T.primalTree.edgeSet)
    (hpart : T.edgePartition (dartHostEdge d) = Sum.inl tp)
    (hconn : (DeletedHostGraph G d).Connected) :
    ConnectedPrimalExchangeData R T d := by
  classical

  let hqExists :
      ∃ q : G.Dart,
        q.edge ≠ d.edge ∧
          DartCrossesDeletedPrimalCut T d q :=
    exists_oldDart_crossing_primal_cut
      R T d tp hpart hconn

  let q : G.Dart :=
    Classical.choose hqExists

  have hqSpec :
      q.edge ≠ d.edge ∧
        DartCrossesDeletedPrimalCut T d q := by
    simpa [q] using
      (Classical.choose_spec hqExists)

  have hqne :
      q.edge ≠ d.edge :=
    hqSpec.1

  have hqcross :
      DartCrossesDeletedPrimalCut T d q :=
    hqSpec.2

  let htdExists :=
    crossing_edge_gives_oldDualFaceEdge
      R T d q hqne hqcross

  let td :=
    Classical.choose htdExists

  have htdSpec := Classical.choose_spec htdExists

  exact
    { promotedDart := q
      promoted_ne_deleted := hqne
      promoted_crosses := hqcross
      promotedDualEdge := td
      promoted_partition := htdSpec.1
      promoted_face_pair := htdSpec.2 }

/-! ### The promoted edge repairs acyclicity by one basis exchange -/

/-- Opposite cut sides cannot be reachable in the cut primal forest. -/
theorem not_reachable_of_crosses_deletedPrimalCut
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d q : G.Dart)
    (hcross : DartCrossesDeletedPrimalCut T d q) :
    ¬ (deletedPrimalForest T d).Reachable q.fst q.snd := by
  intro hreach
  have hsides :
      InDeletedPrimalLeft T d q.fst ↔
        InDeletedPrimalLeft T d q.snd := by
    constructor
    · intro hleft
      exact hleft.trans hreach
    · intro hright
      exact hright.trans hreach.symm
  unfold DartCrossesDeletedPrimalCut at hcross
  tauto

/-- Add the single controlled crossing edge to the cut old primal tree. -/
def exchangedPrimalTree
    (T : R.TreeCotreeCertificate)
    (d q : G.Dart) : SimpleGraph V :=
  deletedPrimalForest T d ⊔ SimpleGraph.edge q.fst q.snd

/-- The one-edge exchange remains acyclic. -/
theorem exchangedPrimalTree_isAcyclic
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d q : G.Dart)
    (hcross : DartCrossesDeletedPrimalCut T d q) :
    (exchangedPrimalTree T d q).IsAcyclic := by
  exact
    SimpleGraph.IsAcyclic.sup_edge_of_not_reachable
      (not_reachable_of_crosses_deletedPrimalCut R T d q hcross)
      (deletedPrimalForest_isAcyclic R T d)

/-- If the promoted edge survives deletion, the exchanged tree is a subgraph
of the deleted host. -/
theorem exchangedPrimalTree_le_deletedHost
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d q : G.Dart)
    (hqne : q.edge ≠ d.edge) :
    exchangedPrimalTree T d q ≤ DeletedHostGraph G d := by
  intro a b hab
  rw [exchangedPrimalTree, SimpleGraph.sup_adj] at hab
  rcases hab with hab | hab
  · exact deletedPrimalForest_le_deletedHost R T d hab
  · have hqab :=
      (SimpleGraph.edge_adj q.fst q.snd a b).mp hab
    rcases hqab.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [DeletedHostGraph, SimpleGraph.deleteEdges_adj]
      exact ⟨q.adj, by
        simpa [SimpleGraph.Dart.edge] using hqne⟩
    · rw [DeletedHostGraph, SimpleGraph.deleteEdges_adj]
      refine ⟨q.adj.symm, ?_⟩
      simpa [SimpleGraph.Dart.edge, Sym2.eq_swap] using hqne

/-- An acyclic replacement for the primal forest together with the corresponding dual
edge. -/
structure ConnectedPrimalExchangeCore
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart) where
  data : ConnectedPrimalExchangeData R T d
  primalCandidate : SimpleGraph V
  primalCandidate_eq :
    primalCandidate = exchangedPrimalTree T d data.promotedDart
  primalCandidate_le : primalCandidate ≤ DeletedHostGraph G d
  primalCandidate_isAcyclic : primalCandidate.IsAcyclic

/-- Concrete controlled core for the connected primal branch. -/
noncomputable def connectedPrimalExchangeCore
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (tp : T.primalTree.edgeSet)
    (hpart : T.edgePartition (dartHostEdge d) = Sum.inl tp)
    (hconn : (DeletedHostGraph G d).Connected) :
    ConnectedPrimalExchangeCore R T d := by
  classical
  let X := connectedPrimalExchangeData R T d tp hpart hconn
  exact
    { data := X
      primalCandidate := exchangedPrimalTree T d X.promotedDart
      primalCandidate_eq := rfl
      primalCandidate_le :=
        exchangedPrimalTree_le_deletedHost
          R T d X.promotedDart X.promoted_ne_deleted
      primalCandidate_isAcyclic :=
        exchangedPrimalTree_isAcyclic
          R T d X.promotedDart X.promoted_crosses }

end OneEdgeTreeCotree
end FiveColor
end GraphFormalization

/-!
## Connectivity after the exchange

Removing a tree edge leaves two components, each containing one endpoint. The
replacement edge connects them.
-/

namespace GraphFormalization

universe u

open SimpleGraph

namespace FiveColor
namespace OneEdgeTreeCotree

open OneEdgeRotation

variable {V : Type u}
variable {G : SimpleGraph V}
variable {R : RotationSystem G}

/-! ### The cut forest has exactly the two endpoint components -/

/-- Along a walk in the old primal tree, membership in one of the two
components of the cut forest is preserved by surviving edges and switched only
when the removed edge itself is traversed. -/
theorem deletedPrimalForest_reachable_left_or_right_of_walk
    {G : SimpleGraph V}
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    {a b : V}
    (p : T.primalTree.Walk a b)
    (ha :
      (deletedPrimalForest T d).Reachable d.fst a ∨
        (deletedPrimalForest T d).Reachable d.snd a) :
    (deletedPrimalForest T d).Reachable d.fst b ∨
      (deletedPrimalForest T d).Reachable d.snd b := by
  induction p with
  | nil =>
      exact ha

  | @cons a c b hac p ih =>
      have hc :
          (deletedPrimalForest T d).Reachable d.fst c ∨
            (deletedPrimalForest T d).Reachable d.snd c := by
        by_cases he : s(a, c) = d.edge

        · have hedge :
              (SimpleGraph.edge d.fst d.snd).Adj a c := by
            rw [SimpleGraph.adj_edge]
            exact ⟨he.symm, hac.ne⟩

          have horient :=
            (SimpleGraph.edge_adj d.fst d.snd a c).mp hedge

          rcases horient.1 with
              ⟨haFst, hcSnd⟩ | ⟨haSnd, hcFst⟩

          · subst a
            subst c
            exact Or.inr
              (SimpleGraph.Reachable.refl d.snd)

          · subst a
            subst c
            exact Or.inl
              (SimpleGraph.Reachable.refl d.fst)

        · have hacForest :
              (deletedPrimalForest T d).Adj a c := by
            rw [deletedPrimalForest, SimpleGraph.deleteEdges_adj]
            exact ⟨hac, by simpa using he⟩

          rcases ha with haLeft | haRight

          · exact Or.inl
              (SimpleGraph.Reachable.trans
                haLeft
                (SimpleGraph.Adj.reachable hacForest))

          · exact Or.inr
              (SimpleGraph.Reachable.trans
                haRight
                (SimpleGraph.Adj.reachable hacForest))

      exact ih hc

/-- Every vertex lies in the cut-forest component of one endpoint of the
removed old primal-tree edge. -/
theorem deletedPrimalForest_reachable_left_or_right
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (v : V) :
    (deletedPrimalForest T d).Reachable d.fst v ∨
      (deletedPrimalForest T d).Reachable d.snd v := by
  rcases T.primalTree_isTree.preconnected d.fst v with ⟨p⟩
  exact
    deletedPrimalForest_reachable_left_or_right_of_walk
      R T d p (Or.inl (SimpleGraph.Reachable.refl d.fst))

/-- A vertex outside the selected left component belongs to the component of
the right endpoint. -/
theorem deletedPrimalForest_reachable_from_snd_of_not_left
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (v : V)
    (hv : ¬ InDeletedPrimalLeft T d v) :
    (deletedPrimalForest T d).Reachable d.snd v := by
  exact
    Or.resolve_left
      (deletedPrimalForest_reachable_left_or_right R T d v)
      hv

/-! ### A crossing edge reconnects the two cut components -/

/-- The cut forest is a subgraph of its one-edge exchange. -/
theorem deletedPrimalForest_le_exchangedPrimalTree
    (T : R.TreeCotreeCertificate)
    (d q : G.Dart) :
    deletedPrimalForest T d ≤ exchangedPrimalTree T d q := by
  intro a b hab
  exact Or.inl hab

/-- The promoted edge is present in the exchanged primal graph. -/
theorem exchangedPrimalTree_adj_promoted
    (T : R.TreeCotreeCertificate)
    (d q : G.Dart) :
    (exchangedPrimalTree T d q).Adj q.fst q.snd := by
  rw [exchangedPrimalTree, SimpleGraph.sup_adj]
  apply Or.inr
  rw [SimpleGraph.edge_adj]
  exact ⟨Or.inl ⟨rfl, rfl⟩, q.fst_ne_snd⟩

/-- A crossing edge supplies a walk in the exchanged graph from the left root
to the right root. -/
theorem exchangedPrimalTree_reachable_endpoints
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d q : G.Dart)
    (hcross : DartCrossesDeletedPrimalCut T d q) :
    (exchangedPrimalTree T d q).Reachable d.fst d.snd := by
  classical
  let F := deletedPrimalForest T d
  let E := exchangedPrimalTree T d q
  have hFE : F ≤ E := by
    intro a b hab
    exact Or.inl hab
  have hqAdj : E.Adj q.fst q.snd := exchangedPrimalTree_adj_promoted T d q
  by_cases hqLeft : InDeletedPrimalLeft T d q.fst
  · have hqRightNot : ¬ InDeletedPrimalLeft T d q.snd :=
      (show InDeletedPrimalLeft T d q.fst ↔
          ¬ InDeletedPrimalLeft T d q.snd from hcross).mp hqLeft
    have hLeftF : F.Reachable d.fst q.fst := hqLeft
    have hRightF : F.Reachable d.snd q.snd :=
      deletedPrimalForest_reachable_from_snd_of_not_left
        R T d q.snd hqRightNot
    have hLeftE : E.Reachable d.fst q.fst :=
      SimpleGraph.Reachable.mono hFE hLeftF
    have hRightE : E.Reachable d.snd q.snd :=
      SimpleGraph.Reachable.mono hFE hRightF
    exact hLeftE.trans (hqAdj.reachable.trans hRightE.symm)
  · have hqSndLeft : InDeletedPrimalLeft T d q.snd := by
      by_contra hqSndNot
      exact hqLeft
        ((show InDeletedPrimalLeft T d q.fst ↔
            ¬ InDeletedPrimalLeft T d q.snd from hcross).mpr hqSndNot)
    have hRightF : F.Reachable d.snd q.fst :=
      deletedPrimalForest_reachable_from_snd_of_not_left
        R T d q.fst hqLeft
    have hLeftF : F.Reachable d.fst q.snd := hqSndLeft
    have hRightE : E.Reachable d.snd q.fst :=
      SimpleGraph.Reachable.mono hFE hRightF
    have hLeftE : E.Reachable d.fst q.snd :=
      SimpleGraph.Reachable.mono hFE hLeftF
    exact hLeftE.trans (hqAdj.symm.reachable.trans hRightE.symm)

/-- Every vertex is reachable from the left root in the exchanged primal
graph. -/
theorem exchangedPrimalTree_reachable_from_fst
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d q : G.Dart)
    (hcross : DartCrossesDeletedPrimalCut T d q)
    (v : V) :
    (exchangedPrimalTree T d q).Reachable d.fst v := by
  let F := deletedPrimalForest T d
  let E := exchangedPrimalTree T d q
  have hFE : F ≤ E := by
    intro a b hab
    exact Or.inl hab
  rcases deletedPrimalForest_reachable_left_or_right R T d v with
      hvLeft | hvRight
  · exact SimpleGraph.Reachable.mono hFE hvLeft
  · have hRoots : E.Reachable d.fst d.snd :=
      exchangedPrimalTree_reachable_endpoints R T d q hcross
    exact hRoots.trans (SimpleGraph.Reachable.mono hFE hvRight)

/-- The exchanged primal graph is preconnected. -/
theorem exchangedPrimalTree_preconnected
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d q : G.Dart)
    (hcross : DartCrossesDeletedPrimalCut T d q) :
    (exchangedPrimalTree T d q).Preconnected := by
  intro a b
  exact
    (exchangedPrimalTree_reachable_from_fst R T d q hcross a).symm.trans
      (exchangedPrimalTree_reachable_from_fst R T d q hcross b)

/-- The exchanged tree spans the original vertex type. -/
theorem exchangedPrimalTree_isTree
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d q : G.Dart)
    (hcross : DartCrossesDeletedPrimalCut T d q) :
    (exchangedPrimalTree T d q).IsTree where
  preconnected := exchangedPrimalTree_preconnected R T d q hcross
  nonempty := T.primalTree_isTree.nonempty
  isAcyclic := exchangedPrimalTree_isAcyclic R T d q hcross

/-! ### Spanning tree after a connected primal deletion -/

/-- The primal exchange data with a proof that the replacement graph is a tree. -/
structure ConnectedPrimalExchangeTreeData
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart) where
  exchange : ConnectedPrimalExchangeData R T d
  primalTree : SimpleGraph V
  primalTree_eq :
    primalTree = exchangedPrimalTree T d exchange.promotedDart
  primalTree_le : primalTree ≤ DeletedHostGraph G d
  primalTree_isTree : primalTree.IsTree

/-- Construct the complete primal side of the connected deletion branch. -/
noncomputable def connectedPrimalExchangeTreeData
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (tp : T.primalTree.edgeSet)
    (hpart : T.edgePartition (dartHostEdge d) = Sum.inl tp)
    (hconn : (DeletedHostGraph G d).Connected) :
    ConnectedPrimalExchangeTreeData R T d := by
  classical
  let X := connectedPrimalExchangeData R T d tp hpart hconn
  exact
    { exchange := X
      primalTree := exchangedPrimalTree T d X.promotedDart
      primalTree_eq := rfl
      primalTree_le :=
        exchangedPrimalTree_le_deletedHost
          R T d X.promotedDart X.promoted_ne_deleted
      primalTree_isTree :=
        exchangedPrimalTree_isTree
          R T d X.promotedDart X.promoted_crosses }

/-! ### Connectivity/bridge split for an actual deletion -/

/-- The old host graph is connected because it contains the certificate's
primal spanning tree. -/
theorem host_connected_of_treeCotreeCertificate
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate) :
    G.Connected where
  preconnected := T.primalTree_isTree.preconnected.mono T.primalTree_le
  nonempty := T.primalTree_isTree.nonempty

theorem deletedHost_connected_of_not_isBridge
    [DecidableEq V]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (hbridge : ¬ G.IsBridge d.edge) :
    (DeletedHostGraph G d).Connected := by
  simpa [DeletedHostGraph] using
    SimpleGraph.Connected.connected_delete_edge_of_not_isBridge
      (host_connected_of_treeCotreeCertificate R T)
      (x := d.fst)
      (y := d.snd)
      (by simpa using hbridge)

/-- The deleted host is connected or the removed edge is a bridge. -/
theorem deletedHost_connected_or_isBridge
    [DecidableEq V]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart) :
    (DeletedHostGraph G d).Connected ∨ G.IsBridge d.edge := by
  classical
  by_cases hbridge : G.IsBridge d.edge
  · exact Or.inr hbridge
  · exact Or.inl (deletedHost_connected_of_not_isBridge R T d hbridge)

end OneEdgeTreeCotree
end FiveColor
end GraphFormalization


/-!
## Cases for edge deletion

A dual edge leaves the primal tree intact. A primal nonbridge admits a replacement
across the cut. A bridge separates the host into its two endpoint components.
-/

namespace GraphFormalization

universe u

open SimpleGraph

namespace FiveColor
namespace OneEdgeTreeCotree

open OneEdgeRotation

variable {V : Type u} {G : SimpleGraph V}

/-! ### Dual-classified deletion cannot be a bridge -/

/-- A connected deleted graph contradicts the assertion that the removed
actual edge is a bridge. -/
theorem not_isBridge_of_deletedHost_connected
    [DecidableEq V]
    (d : G.Dart)
    (hconn : (DeletedHostGraph G d).Connected) :
    ¬ G.IsBridge d.edge := by
  intro hbridge
  have hnreach :
      ¬ (DeletedHostGraph G d).Reachable d.fst d.snd := by
    simpa [DeletedHostGraph] using
      (SimpleGraph.isBridge_iff.mp hbridge)
  exact hnreach (hconn.preconnected d.fst d.snd)

/-- An edge assigned to the old dual tree is not a bridge of the host graph.
The old primal spanning tree survives the deletion and keeps the graph
connected. -/
theorem not_isBridge_of_dual_partition
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (td : T.dualTree.edgeSet)
    (hpart : T.edgePartition (dartHostEdge d) = Sum.inr td) :
    ¬ G.IsBridge d.edge := by
  exact
    not_isBridge_of_deletedHost_connected d
      (deletedHost_connected_of_dual_partition R T d td hpart)

/-- Consequently a bridge represented by an actual dart must lie on the old
primal side of the edge partition. -/
theorem partition_is_primal_of_isBridge
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (hbridge : G.IsBridge d.edge) :
    ∃ tp : T.primalTree.edgeSet,
      T.edgePartition (dartHostEdge d) = Sum.inl tp := by
  classical
  cases hpart : T.edgePartition (dartHostEdge d) with
  | inl tp =>
      exact ⟨tp, rfl⟩
  | inr td =>
      exact False.elim
        ((not_isBridge_of_dual_partition R T d td hpart) hbridge)

/-! ### A host bridge leaves no surviving crossing edge -/

/-- Any surviving deleted-host adjacency crossing the old primal fundamental
cut would reconnect the endpoints of the removed edge.  Therefore no such
adjacency exists in the bridge branch. -/
theorem no_deletedHost_adj_crosses_primal_cut_of_isBridge
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (hbridge : G.IsBridge d.edge)
    {a b : V}
    (hab : (DeletedHostGraph G d).Adj a b) :
    ¬ (InDeletedPrimalLeft T d a ↔
        ¬ InDeletedPrimalLeft T d b) := by
  intro hcross
  have hRoots :
      (DeletedHostGraph G d).Reachable d.fst d.snd := by
    by_cases ha : InDeletedPrimalLeft T d a
    · have hbNot : ¬ InDeletedPrimalLeft T d b := hcross.mp ha
      have hfa :
          (deletedPrimalForest T d).Reachable d.fst a := ha
      have hsb :
          (deletedPrimalForest T d).Reachable d.snd b :=
        deletedPrimalForest_reachable_from_snd_of_not_left
          R T d b hbNot
      have hFle : deletedPrimalForest T d ≤ DeletedHostGraph G d :=
        deletedPrimalForest_le_deletedHost R T d
      have hfa' :
          (DeletedHostGraph G d).Reachable d.fst a :=
        SimpleGraph.Reachable.mono hFle hfa
      have hsb' :
          (DeletedHostGraph G d).Reachable d.snd b :=
        SimpleGraph.Reachable.mono hFle hsb
      exact hfa'.trans (hab.reachable.trans hsb'.symm)
    · have hb : InDeletedPrimalLeft T d b := by
        by_contra hbNot
        exact ha (hcross.mpr hbNot)
      have hsa :
          (deletedPrimalForest T d).Reachable d.snd a :=
        deletedPrimalForest_reachable_from_snd_of_not_left
          R T d a ha
      have hfb :
          (deletedPrimalForest T d).Reachable d.fst b := hb
      have hFle : deletedPrimalForest T d ≤ DeletedHostGraph G d :=
        deletedPrimalForest_le_deletedHost R T d
      have hsa' :
          (DeletedHostGraph G d).Reachable d.snd a :=
        SimpleGraph.Reachable.mono hFle hsa
      have hfb' :
          (DeletedHostGraph G d).Reachable d.fst b :=
        SimpleGraph.Reachable.mono hFle hfb
      exact hfb'.trans (hab.symm.reachable.trans hsa'.symm)

  have hnreach :
      ¬ (DeletedHostGraph G d).Reachable d.fst d.snd := by
    simpa [DeletedHostGraph] using
      (SimpleGraph.isBridge_iff.mp hbridge)
  exact hnreach hRoots

/-- Every surviving deleted-host adjacency stays on one side of the
fundamental cut. -/
theorem inDeletedPrimalLeft_iff_of_deletedHost_adj_of_isBridge
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (hbridge : G.IsBridge d.edge)
    {a b : V}
    (hab : (DeletedHostGraph G d).Adj a b) :
    InDeletedPrimalLeft T d a ↔
      InDeletedPrimalLeft T d b := by
  classical
  constructor
  · intro ha
    by_contra hb
    exact
      no_deletedHost_adj_crosses_primal_cut_of_isBridge
        R T d hbridge hab
        ⟨fun _ => hb, fun _ => ha⟩

  · intro hb
    by_contra ha
    exact
      no_deletedHost_adj_crosses_primal_cut_of_isBridge
        R T d hbridge
        ((DeletedHostGraph G d).symm hab)
        ⟨fun _ => ha, fun _ => hb⟩

/-- Reachability in the bridge-deleted host preserves the selected side of the
fundamental cut. -/
theorem inDeletedPrimalLeft_iff_of_deletedHost_reachable_of_isBridge
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (hbridge : G.IsBridge d.edge)
    {a b : V}
    (hab : (DeletedHostGraph G d).Reachable a b) :
    InDeletedPrimalLeft T d a ↔
      InDeletedPrimalLeft T d b := by
  rcases hab with ⟨p⟩
  induction p with
  | nil => exact Iff.rfl
  | @cons a c b hac p ih =>
      exact
        (inDeletedPrimalLeft_iff_of_deletedHost_adj_of_isBridge
          R T d hbridge hac).trans ih



/-- In the bridge branch, the two endpoint connected components of the deleted
host are distinct. -/
theorem deletedHost_endpoint_components_ne_of_isBridge
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (d : G.Dart)
    (hbridge : G.IsBridge d.edge) :
    (DeletedHostGraph G d).connectedComponentMk d.fst ≠
      (DeletedHostGraph G d).connectedComponentMk d.snd := by
  intro hcomp

  have hreach :
      (DeletedHostGraph G d).Reachable d.fst d.snd :=
    SimpleGraph.ConnectedComponent.exact hcomp

  have hnreach :
      ¬ (DeletedHostGraph G d).Reachable d.fst d.snd := by
    change
      ¬ (G.deleteEdges
          ({s(d.fst, d.snd)} : Set (Sym2 V))).Reachable
          d.fst d.snd
    exact (SimpleGraph.isBridge_iff.mp hbridge).2

  exact hnreach hreach

/-- Every vertex of a bridge-deleted host lies in the endpoint component on
its fundamental-cut side. -/
@[deprecated_arg hbridge _hbridge (since := "2026-12-07")]
theorem deletedHost_component_eq_left_or_right_of_isBridge
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (_hbridge : G.IsBridge d.edge)
    (v : V) :
    (DeletedHostGraph G d).connectedComponentMk v =
        (DeletedHostGraph G d).connectedComponentMk d.fst ∨
      (DeletedHostGraph G d).connectedComponentMk v =
        (DeletedHostGraph G d).connectedComponentMk d.snd := by
  rcases deletedPrimalForest_reachable_left_or_right R T d v with
      hvLeft | hvRight

  · left
    exact
      (SimpleGraph.ConnectedComponent.eq).2
        (SimpleGraph.Reachable.mono
          (deletedPrimalForest_le_deletedHost R T d)
          hvLeft.symm)

  · right
    exact
      (SimpleGraph.ConnectedComponent.eq).2
        (SimpleGraph.Reachable.mono
          (deletedPrimalForest_le_deletedHost R T d)
          hvRight.symm)

/-- A bridge deletion creates exactly the two endpoint components. -/
theorem deletedHost_component_eq_endpoint_iff_of_isBridge
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (hbridge : G.IsBridge d.edge)
    (c : (DeletedHostGraph G d).ConnectedComponent) :
    c = (DeletedHostGraph G d).connectedComponentMk d.fst ∨
      c = (DeletedHostGraph G d).connectedComponentMk d.snd := by
  obtain ⟨v, hv⟩ := c.exists_rep
  rcases deletedHost_component_eq_left_or_right_of_isBridge
      R T d hbridge v with h | h
  · left
    exact hv.symm.trans h
  · right
    exact hv.symm.trans h

/-! ### Exhaustive constructive case package -/

/-- The dual and primal nonbridge cases supply a new primal spanning tree. The bridge
case records the separation of the endpoints. -/
inductive ActualDartDeletionCase
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart) : Type u
  | dual
      (td : T.dualTree.edgeSet)
      (partition_eq : T.edgePartition (dartHostEdge d) = Sum.inr td)
      (deleted_connected : (DeletedHostGraph G d).Connected)
      (incident_faces_ne :
        R.faceOfDart d.symm ≠ R.faceOfDart d)
      : ActualDartDeletionCase R T d
  | primalConnected
      (tp : T.primalTree.edgeSet)
      (partition_eq : T.edgePartition (dartHostEdge d) = Sum.inl tp)
      (deleted_connected : (DeletedHostGraph G d).Connected)
      (exchangeTree : ConnectedPrimalExchangeTreeData R T d)
      : ActualDartDeletionCase R T d
  | primalBridge
      (tp : T.primalTree.edgeSet)
      (partition_eq : T.edgePartition (dartHostEdge d) = Sum.inl tp)
      (isBridge : G.IsBridge d.edge)
      (endpoint_components_ne :
        (DeletedHostGraph G d).connectedComponentMk d.fst ≠
          (DeletedHostGraph G d).connectedComponentMk d.snd)
      (all_components_endpoint :
        ∀ c : (DeletedHostGraph G d).ConnectedComponent,
          c = (DeletedHostGraph G d).connectedComponentMk d.fst ∨
            c = (DeletedHostGraph G d).connectedComponentMk d.snd)
      (leftTree :
        DeletedComponentPrimalTreeData R T d
          ((DeletedHostGraph G d).connectedComponentMk d.fst))
      (rightTree :
        DeletedComponentPrimalTreeData R T d
          ((DeletedHostGraph G d).connectedComponentMk d.snd))
      : ActualDartDeletionCase R T d

/-- Construct the exhaustive deletion case directly from the old edge
partition and the host bridge test. -/
noncomputable def actualDartDeletionCase
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart) :
    ActualDartDeletionCase R T d := by
  classical
  cases hpart : T.edgePartition (dartHostEdge d) with

  | inr td =>
      have hfaces :
          R.faceOfDart d.symm ≠ R.faceOfDart d := by
        obtain ⟨q, hqedge, hqfaces⟩ :=
          dual_partition_gives_distinct_incident_faces
            R T d td hpart

        rcases
            (SimpleGraph.dart_edge_eq_iff q d).mp hqedge with
          hqd | hqdsymm

        · subst q
          exact hqfaces.symm

        · subst q
          simpa using hqfaces

      exact
        ActualDartDeletionCase.dual
          td
          hpart
          (deletedHost_connected_of_dual_partition
            R T d td hpart)
          hfaces

  | inl tp =>
      by_cases hbridge : G.IsBridge d.edge

      · exact
          ActualDartDeletionCase.primalBridge
            tp
            hpart
            hbridge
            (deletedHost_endpoint_components_ne_of_isBridge
              d hbridge)
            (deletedHost_component_eq_endpoint_iff_of_isBridge
              R T d hbridge)
            (deletedComponentPrimalTreeData
              R T d
              ((DeletedHostGraph G d).connectedComponentMk d.fst))
            (deletedComponentPrimalTreeData
              R T d
              ((DeletedHostGraph G d).connectedComponentMk d.snd))

      · have hconn :
            (DeletedHostGraph G d).Connected :=
          deletedHost_connected_of_not_isBridge
            R T d hbridge

        exact
          ActualDartDeletionCase.primalConnected
            tp
            hpart
            hconn
            (connectedPrimalExchangeTreeData
              R T d tp hpart hconn)

/-- In the bridge case the endpoint component selected by a vertex is uniquely
one of the two components stored in the case package. -/
theorem ActualDartDeletionCase.component_eq_left_or_right
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {R : RotationSystem G}
    {T : R.TreeCotreeCertificate}
    {d : G.Dart}
    (K : ActualDartDeletionCase R T d)
    (c : (DeletedHostGraph G d).ConnectedComponent)
    (hbridge : G.IsBridge d.edge) :
    c = (DeletedHostGraph G d).connectedComponentMk d.fst ∨
      c = (DeletedHostGraph G d).connectedComponentMk d.snd := by
  cases K with
  | dual td hp hc hf =>
      exact False.elim ((not_isBridge_of_dual_partition R T d td hp) hbridge)
  | primalConnected tp hp hc hx =>
      exact False.elim ((not_isBridge_of_deletedHost_connected d hc) hbridge)
  | primalBridge tp hp hb hne hall hleft hright =>
      exact hall c

end OneEdgeTreeCotree
end FiveColor
end GraphFormalization



/-!
## Decomposition after deleting a bridge

The two endpoint components partition the vertices. The deleted graph is isomorphic
to their disjoint sum.
-/

namespace GraphFormalization

universe u

open SimpleGraph

namespace FiveColor
namespace OneEdgeTreeCotree

open OneEdgeRotation

variable {V : Type u} {G : SimpleGraph V}

/-- The endpoint component containing the first endpoint of the deleted dart. -/
abbrev DeletedBridgeLeftComponent
    (G : SimpleGraph V) (d : G.Dart) :
    (DeletedHostGraph G d).ConnectedComponent :=
  (DeletedHostGraph G d).connectedComponentMk d.fst

/-- The endpoint component containing the second endpoint of the deleted dart. -/
abbrev DeletedBridgeRightComponent
    (G : SimpleGraph V) (d : G.Dart) :
    (DeletedHostGraph G d).ConnectedComponent :=
  (DeletedHostGraph G d).connectedComponentMk d.snd

/-- Vertex type of the left bridge component. -/
abbrev DeletedBridgeLeftVertex
    (G : SimpleGraph V) (d : G.Dart) : Type u :=
  (DeletedBridgeLeftComponent G d).supp

/-- Vertex type of the right bridge component. -/
abbrev DeletedBridgeRightVertex
    (G : SimpleGraph V) (d : G.Dart) : Type u :=
  (DeletedBridgeRightComponent G d).supp

/-- A vertex of a bridge-deleted graph lies on one of the two endpoint sides. -/
theorem mem_deletedBridgeLeft_or_right
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (hbridge : G.IsBridge d.edge)
    (v : V) :
    v ∈ (DeletedBridgeLeftComponent G d).supp ∨
      v ∈ (DeletedBridgeRightComponent G d).supp := by
  rcases deletedHost_component_eq_left_or_right_of_isBridge
      R T d hbridge v with hv | hv
  · left
    exact hv
  · right
    exact hv

/-- No vertex belongs to both endpoint components after deleting a bridge. -/
theorem not_mem_deletedBridgeLeft_and_right
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (d : G.Dart)
    (hbridge : G.IsBridge d.edge)
    (v : V) :
    ¬ (v ∈ (DeletedBridgeLeftComponent G d).supp ∧
        v ∈ (DeletedBridgeRightComponent G d).supp) := by
  rintro ⟨hvL, hvR⟩
  apply deletedHost_endpoint_components_ne_of_isBridge d hbridge
  have hL :
      (DeletedHostGraph G d).connectedComponentMk v =
        DeletedBridgeLeftComponent G d :=
    (SimpleGraph.ConnectedComponent.mem_supp_iff
      (DeletedBridgeLeftComponent G d) v).mp hvL
  have hR :
      (DeletedHostGraph G d).connectedComponentMk v =
        DeletedBridgeRightComponent G d :=
    (SimpleGraph.ConnectedComponent.mem_supp_iff
      (DeletedBridgeRightComponent G d) v).mp hvR
  exact hL.symm.trans hR

/-- The two bridge sides form a concrete disjoint-union decomposition of the
whole old vertex type. -/
noncomputable def deletedBridgeVertexEquiv
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (hbridge : G.IsBridge d.edge) :
    DeletedBridgeLeftVertex G d ⊕ DeletedBridgeRightVertex G d ≃ V := by
  classical
  let f : DeletedBridgeLeftVertex G d ⊕ DeletedBridgeRightVertex G d → V
    | Sum.inl v => v.1
    | Sum.inr v => v.1
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b hab
    cases a with
    | inl a =>
        cases b with
        | inl b =>
            apply congrArg Sum.inl
            apply Subtype.ext
            exact hab
        | inr b =>
            exfalso
            have habVal : a.1 = b.1 := hab
            have haRight : a.1 ∈ (DeletedBridgeRightComponent G d).supp := by
              rw [habVal]
              exact b.2
            exact not_mem_deletedBridgeLeft_and_right d hbridge a.1
              ⟨a.2, haRight⟩
    | inr a =>
        cases b with
        | inl b =>
            exfalso
            have habVal : a.1 = b.1 := hab
            have hbRight : b.1 ∈ (DeletedBridgeRightComponent G d).supp := by
              rw [← habVal]
              exact a.2
            exact not_mem_deletedBridgeLeft_and_right d hbridge b.1
              ⟨b.2, hbRight⟩
        | inr b =>
            apply congrArg Sum.inr
            apply Subtype.ext
            exact hab
  · intro v
    rcases mem_deletedBridgeLeft_or_right R T d hbridge v with hv | hv
    · exact ⟨Sum.inl ⟨v, hv⟩, rfl⟩
    · exact ⟨Sum.inr ⟨v, hv⟩, rfl⟩

@[simp]
theorem deletedBridgeVertexEquiv_apply_inl
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (hbridge : G.IsBridge d.edge)
    (v : DeletedBridgeLeftVertex G d) :
    deletedBridgeVertexEquiv R T d hbridge (Sum.inl v) = v.1 :=
  rfl

@[simp]
theorem deletedBridgeVertexEquiv_apply_inr
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (hbridge : G.IsBridge d.edge)
    (v : DeletedBridgeRightVertex G d) :
    deletedBridgeVertexEquiv R T d hbridge (Sum.inr v) = v.1 :=
  rfl

/-- An edge of the deleted graph cannot run between the two bridge sides. -/
theorem not_deletedHost_adj_left_right_of_isBridge
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (d : G.Dart)
    (hbridge : G.IsBridge d.edge)
    (u : DeletedBridgeLeftVertex G d)
    (v : DeletedBridgeRightVertex G d) :
    ¬ (DeletedHostGraph G d).Adj u.1 v.1 := by
  intro huv
  apply deletedHost_endpoint_components_ne_of_isBridge d hbridge
  calc
    (DeletedBridgeLeftComponent G d) =
        (DeletedHostGraph G d).connectedComponentMk u.1 := by
      exact
        ((SimpleGraph.ConnectedComponent.mem_supp_iff
          (DeletedBridgeLeftComponent G d) u.1).mp u.2).symm
    _ = (DeletedHostGraph G d).connectedComponentMk v.1 :=
      SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj huv
    _ = (DeletedBridgeRightComponent G d) :=
      (SimpleGraph.ConnectedComponent.mem_supp_iff
        (DeletedBridgeRightComponent G d) v.1).mp v.2

/-- The edge-deleted host graph is exactly the graph sum of its two endpoint
components in the bridge branch. -/
noncomputable def deletedBridgeGraphIso
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (hbridge : G.IsBridge d.edge) :
    ((DeletedBridgeLeftComponent G d).toSimpleGraph ⊕g
      (DeletedBridgeRightComponent G d).toSimpleGraph) ≃g
        DeletedHostGraph G d where
  toEquiv := deletedBridgeVertexEquiv R T d hbridge
  map_rel_iff' := by
    intro a b
    cases a with
    | inl a =>
        cases b with
        | inl b =>
            rfl
        | inr b =>
            constructor
            · intro hab
              exact False.elim
                (not_deletedHost_adj_left_right_of_isBridge
                  d hbridge a b hab)
            · intro hab
              simp at hab
    | inr a =>
        cases b with
        | inl b =>
            constructor
            · intro hab
              exact False.elim
                (not_deletedHost_adj_left_right_of_isBridge
                  d hbridge b a hab.symm)
            · intro hab
              simp at hab
        | inr b =>
            rfl

/-- Complete graph-side data for the bridge branch: the deleted graph is the
sum of the two endpoint component graphs and each summand carries a concrete
spanning tree extending the restricted old primal forest. -/
structure DeletedBridgeGraphDecomposition
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart) where
  isBridge : G.IsBridge d.edge
  leftTree :
    DeletedComponentPrimalTreeData R T d
      (DeletedBridgeLeftComponent G d)
  rightTree :
    DeletedComponentPrimalTreeData R T d
      (DeletedBridgeRightComponent G d)
  graphIso :
    ((DeletedBridgeLeftComponent G d).toSimpleGraph ⊕g
      (DeletedBridgeRightComponent G d).toSimpleGraph) ≃g
        DeletedHostGraph G d

/-- Construct the exact bridge decomposition from a bridge proof. -/
noncomputable def deletedBridgeGraphDecomposition
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (hbridge : G.IsBridge d.edge) :
    DeletedBridgeGraphDecomposition R T d where
  isBridge := hbridge
  leftTree :=
    deletedComponentPrimalTreeData R T d
      (DeletedBridgeLeftComponent G d)
  rightTree :=
    deletedComponentPrimalTreeData R T d
      (DeletedBridgeRightComponent G d)
  graphIso := deletedBridgeGraphIso R T d hbridge

/-- Recover the exact bridge graph decomposition from the exhaustive deletion
case package. -/
@[deprecated_arg K _K (since := "2026-12-07")]
noncomputable def ActualDartDeletionCase.bridgeDecomposition
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {R : RotationSystem G}
    {T : R.TreeCotreeCertificate}
    {d : G.Dart}
    (_K : ActualDartDeletionCase R T d)
    (hbridge : G.IsBridge d.edge) :
    DeletedBridgeGraphDecomposition R T d := by
  exact deletedBridgeGraphDecomposition R T d hbridge

end OneEdgeTreeCotree
end FiveColor
end GraphFormalization

/-!
## Face orbits on surviving darts

Conjugate the deleted face permutation to the subtype of surviving darts. Its orbits
give a concrete description of the map to the quotient that identifies the two
incident faces.
-/

namespace GraphFormalization

universe u

open SimpleGraph

namespace FiveColor
namespace OneEdgeRotation

variable {V : Type u}

/-- The deleted face permutation, conjugated back to the concrete subtype of
old darts different from `d` and `d.symm`. -/
noncomputable def deletedFacePermOnSurvivors
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart) :
    Equiv.Perm (SurvivingDartPair d) :=
  transportPermLocal
    (deleteDartEdgeDartEquiv G d)
    (rotationSystemAfterDartDeletion R d).facePerm

@[simp]
theorem deletedFacePermOnSurvivors_val
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (q : SurvivingDartPair d) :
    (deletedFacePermOnSurvivors R d q).1 =
      if R.facePerm q.1 = d then
        R.facePerm d.symm
      else if R.facePerm q.1 = d.symm then
        R.facePerm d
      else
        R.facePerm q.1 := by
  classical
  let E := deleteDartEdgeDartEquiv G d

  change
    (E ((rotationSystemAfterDartDeletion R d).facePerm
      (E.symm q))).1 =
      if R.facePerm q.1 = d then
        R.facePerm d.symm
      else if R.facePerm q.1 = d.symm then
        R.facePerm d
      else
        R.facePerm q.1

  rw [deletedFacePerm_host_apply]

  have hsurv :
      E (E.symm q) = q :=
    E.apply_symm_apply q

  have hval :
      (E (E.symm q)).1 = q.1 := congrArg
      (fun z : SurvivingDartPair d => z.1)
      hsurv

  rw [hval]

/-- Same-cycle transport for the concrete survivor face permutation. -/
theorem deletedFacePermOnSurvivors_sameCycle_iff
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (q r : SurvivingDartPair d) :
    (deletedFacePermOnSurvivors R d).SameCycle q r ↔
      (rotationSystemAfterDartDeletion R d).facePerm.SameCycle
        ((deleteDartEdgeDartEquiv G d).symm q)
        ((deleteDartEdgeDartEquiv G d).symm r) := by
  let E := deleteDartEdgeDartEquiv G d
  change
    (transportPermLocal E
      (rotationSystemAfterDartDeletion R d).facePerm).SameCycle q r ↔ _
  have h :=
    sameCycle_transportPermLocal
      E (rotationSystemAfterDartDeletion R d).facePerm
      (E.symm q) (E.symm r)
  simpa only [Equiv.apply_symm_apply] using h

/-- Orbit quotient of the explicit cross-spliced permutation on surviving old
darts. -/
abbrev DeletedFaceSurvivorOrbit
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart) : Type u :=
  Quotient
    (Equiv.Perm.SameCycle.setoid
      (deletedFacePermOnSurvivors R d))

/-- Actual deleted faces are canonically equivalent to the orbit quotient of
the explicit survivor permutation. -/
noncomputable def deletedFaceSurvivorOrbitEquiv
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart) :
    (rotationSystemAfterDartDeletion R d).Face ≃
      DeletedFaceSurvivorOrbit R d where
  toFun := Quotient.map (deleteDartEdgeDartEquiv G d) (by
    intro q r hqr
    have ht :=
      (deletedFacePermOnSurvivors_sameCycle_iff
        R d
        (deleteDartEdgeDartEquiv G d q)
        (deleteDartEdgeDartEquiv G d r)).2 hqr
    simpa only [Equiv.symm_apply_apply] using ht)
  invFun := Quotient.map (deleteDartEdgeDartEquiv G d).symm (by
    intro q r hqr
    exact
      (deletedFacePermOnSurvivors_sameCycle_iff R d q r).1 hqr)
  left_inv := by
    intro f
    refine Quotient.inductionOn f ?_
    intro q
    simp only [Quotient.map_mk, Equiv.symm_apply_apply]
  right_inv := by
    intro f
    refine Quotient.inductionOn f ?_
    intro q
    simp only [Quotient.map_mk, Equiv.apply_symm_apply]

@[simp]
theorem deletedFaceSurvivorOrbitEquiv_faceOfDart
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (q :
      (G.deleteEdges ({d.edge} : Set (Sym2 V))).Dart) :
    deletedFaceSurvivorOrbitEquiv R d
        ((rotationSystemAfterDartDeletion R d).faceOfDart q) =
      Quotient.mk _ (deleteDartEdgeDartEquiv G d q) :=
  rfl

/-- The old face represented by a concrete surviving old dart. -/
def oldFaceOfSurvivingDart
    {G : SimpleGraph V}
    (R : RotationSystem G)
    {d : G.Dart}
    (q : SurvivingDartPair d) : R.Face :=
  R.faceOfDart q.1

/-- One survivor-face orbit can contain only equal old faces or the two old
faces incident with the deleted edge. This quotient-level result is
stated entirely on old surviving darts. -/
theorem oldFaces_related_of_survivor_sameCycle
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    {q r : SurvivingDartPair d}
    (hqr : (deletedFacePermOnSurvivors R d).SameCycle q r) :
    FacePairMerged R d
      (oldFaceOfSurvivingDart R q)
      (oldFaceOfSurvivingDart R r) := by
  let E := deleteDartEdgeDartEquiv G d
  have hnew :
      (rotationSystemAfterDartDeletion R d).facePerm.SameCycle
        (E.symm q) (E.symm r) :=
    (deletedFacePermOnSurvivors_sameCycle_iff R d q r).1 hqr
  have hold := oldFaces_related_of_deletedFace_sameCycle R d hnew
  simpa [oldFaceOfSurvivingDart, oldFaceOfDeletedDart, E] using hold

/-- The map from survivor face orbits to merged old faces. -/
noncomputable def survivorOrbitToMergedOldFace
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart) :
    DeletedFaceSurvivorOrbit R d →
      Quotient (facePairMergedSetoid R d) :=
  Quotient.map
    (oldFaceOfSurvivingDart R)
    (by
      intro q r hqr
      exact oldFaces_related_of_survivor_sameCycle R d hqr)

/-- Factoring through the survivor quotient recovers the deleted-face map. -/
theorem survivorOrbitToMergedOldFace_comp_equiv
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (f : (rotationSystemAfterDartDeletion R d).Face) :
    survivorOrbitToMergedOldFace R d
        (deletedFaceSurvivorOrbitEquiv R d f) =
      deletedFaceToMergedOldFace R d f := by
  refine Quotient.inductionOn f ?_
  intro q
  rfl

/-- A single step of the explicit survivor permutation satisfies the merged
old-face relation.  This is the local form used by the forthcoming reverse
orbit theorem. -/
theorem oldFaceOfSurvivingDart_step_related
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (q : SurvivingDartPair d) :
    FacePairMerged R d
      (oldFaceOfSurvivingDart R q)
      (oldFaceOfSurvivingDart R
        (deletedFacePermOnSurvivors R d q)) := by
  have hcycle :
      (deletedFacePermOnSurvivors R d).SameCycle q
        (deletedFacePermOnSurvivors R d q) :=
    (Equiv.Perm.SameCycle.refl
      (deletedFacePermOnSurvivors R d) q).apply_right
  exact oldFaces_related_of_survivor_sameCycle R d hcycle

end OneEdgeRotation
end FiveColor
end GraphFormalization

/-!
## Factoring the face permutation

Left-multiply the old face permutation by the transposition of the two removed darts,
then erase both darts from the cycles.
-/

namespace GraphFormalization

universe u

open SimpleGraph

namespace FiveColor
namespace OneEdgeRotation

variable {V : Type u}

/-- Ambient value of one point-erasure before restricting to the complement. -/
def firstEraseValue
    {α : Type*} [DecidableEq α]
    (p : Equiv.Perm α) (a x : α) : α :=
  if p x = a then p a else p x

/-- Generic exact value formula for deleting `d` and `d.symm` from an arbitrary
permutation.  It deliberately retains the nested first-erasure formula, so it
requires no special property of a rotation system. -/
theorem eraseDartPairPerm_apply_val
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V}
    (p : Equiv.Perm G.Dart)
    (d : G.Dart)
    (q : SurvivingDartPair d) :
    (eraseDartPairPerm p d q).1 =
      if firstEraseValue p d q.1 = d.symm then
        firstEraseValue p d d.symm
      else
        firstEraseValue p d q.1 := by
  classical
  let d₁ : {z : G.Dart // z ≠ d} :=
    reverseInFirstComplement d
  let q₂ : {z : {z : G.Dart // z ≠ d} // z ≠ d₁} :=
    survivingToSecondComplement d q
  let p₁ : Equiv.Perm {z : G.Dart // z ≠ d} :=
    PermErase.erasePoint p d

  have hp₁q :
      ((p₁ q₂.1 : {z : G.Dart // z ≠ d}) : G.Dart) =
        firstEraseValue p d q.1 := by
    simpa [p₁, q₂, firstEraseValue] using
      (PermErase.erasePoint_coe_apply
        p d (survivingToFirstComplement d q))

  have hp₁d :
      ((p₁ d₁ : {z : G.Dart // z ≠ d}) : G.Dart) =
        firstEraseValue p d d.symm := by
    simpa [p₁, d₁, firstEraseValue] using
      (PermErase.erasePoint_coe_apply
        p d (reverseInFirstComplement d))

  have htest :
      p₁ q₂.1 = d₁ ↔
        firstEraseValue p d q.1 = d.symm := by
    constructor
    · intro h
      calc
        firstEraseValue p d q.1 =
            ((p₁ q₂.1 : {z : G.Dart // z ≠ d}) : G.Dart) :=
          hp₁q.symm
        _ = (d₁ : G.Dart) := congrArg Subtype.val h
        _ = d.symm := rfl
    · intro h
      apply Subtype.ext
      calc
        ((p₁ q₂.1 : {z : G.Dart // z ≠ d}) : G.Dart) =
            firstEraseValue p d q.1 := hp₁q
        _ = d.symm := h
        _ = (d₁ : G.Dart) := rfl

  change
    (((PermErase.erasePoint p₁ d₁ q₂ :
        {z : {z : G.Dart // z ≠ d} // z ≠ d₁}) :
          {z : G.Dart // z ≠ d}) : G.Dart) = _
  rw [PermErase.erasePoint_coe_apply]
  by_cases h : p₁ q₂.1 = d₁
  · rw [if_pos h, if_pos (htest.mp h)]
    exact hp₁d
  · rw [if_neg h, if_neg (by
      intro hval
      exact h (htest.mpr hval))]
    exact hp₁q

/-- The old face permutation after exchanging the two removed darts in its
output. Multiplication is on the left, so the transposition is applied after
one old face step. -/
def crossSwappedOldFacePerm
    {G : SimpleGraph V}
    [DecidableEq V]
    (R : RotationSystem G)
    (d : G.Dart) : Equiv.Perm G.Dart :=
  Equiv.swap d d.symm * R.facePerm

@[simp]
theorem crossSwappedOldFacePerm_apply
    {G : SimpleGraph V}
    [DecidableEq V]
    (R : RotationSystem G)
    (d q : G.Dart) :
    crossSwappedOldFacePerm R d q =
      Equiv.swap d d.symm (R.facePerm q) :=
  rfl

/-- Erasing both exchanged darts induces the cross-splice on the surviving darts. -/
theorem erase_crossSwappedOldFacePerm_apply_val
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (q : SurvivingDartPair d) :
    (eraseDartPairPerm (crossSwappedOldFacePerm R d) d q).1 =
      if R.facePerm q.1 = d then
        R.facePerm d.symm
      else if R.facePerm q.1 = d.symm then
        R.facePerm d
      else
        R.facePerm q.1 := by
  classical
  rw [eraseDartPairPerm_apply_val]

  by_cases hqd : R.facePerm q.1 = d

  · rw [if_pos hqd]

    have hpRight_ne_right :
        R.facePerm d.symm ≠ d.symm :=
      R.facePerm_apply_ne_self d.symm

    have hpRight_ne_left :
        R.facePerm d.symm ≠ d := by
      intro hbad
      have hqeq : q.1 = d.symm := by
        apply R.facePerm.injective
        exact hqd.trans hbad.symm
      exact q.2.2 hqeq

    have hpq :
        crossSwappedOldFacePerm R d q.1 = d.symm := by
      rw [crossSwappedOldFacePerm_apply, hqd]
      exact Equiv.swap_apply_left d d.symm

    have hpRight :
        crossSwappedOldFacePerm R d d.symm =
          R.facePerm d.symm := by
      rw [crossSwappedOldFacePerm_apply]
      exact
        Equiv.swap_apply_of_ne_of_ne
          hpRight_ne_left
          hpRight_ne_right

    have hfirstq :
        firstEraseValue
            (crossSwappedOldFacePerm R d) d q.1 =
          d.symm := by
      unfold firstEraseValue
      rw [hpq, if_neg d.symm_ne]

    have hfirstRight :
        firstEraseValue
            (crossSwappedOldFacePerm R d) d d.symm =
          R.facePerm d.symm := by
      unfold firstEraseValue
      rw [hpRight, if_neg hpRight_ne_left]

    rw [hfirstq, if_pos rfl, hfirstRight]

  · rw [if_neg hqd]

    by_cases hqds : R.facePerm q.1 = d.symm

    · rw [if_pos hqds]

      have hpLeft_ne_left :
          R.facePerm d ≠ d :=
        R.facePerm_apply_ne_self d

      have hpLeft_ne_right :
          R.facePerm d ≠ d.symm := by
        intro hbad
        have hqeq : q.1 = d := by
          apply R.facePerm.injective
          exact hqds.trans hbad.symm
        exact q.2.1 hqeq

      have hpq :
          crossSwappedOldFacePerm R d q.1 = d := by
        rw [crossSwappedOldFacePerm_apply, hqds]
        exact Equiv.swap_apply_right d d.symm

      have hpLeft :
          crossSwappedOldFacePerm R d d =
            R.facePerm d := by
        rw [crossSwappedOldFacePerm_apply]
        exact
          Equiv.swap_apply_of_ne_of_ne
            hpLeft_ne_left
            hpLeft_ne_right

      have hfirstq :
          firstEraseValue
              (crossSwappedOldFacePerm R d) d q.1 =
            R.facePerm d := by
        unfold firstEraseValue
        rw [hpq, if_pos rfl, hpLeft]

      rw [hfirstq, if_neg hpLeft_ne_right]

    · rw [if_neg hqds]

      have hpq :
          crossSwappedOldFacePerm R d q.1 =
            R.facePerm q.1 := by
        rw [crossSwappedOldFacePerm_apply]
        exact
          Equiv.swap_apply_of_ne_of_ne
            hqd
            hqds

      have hfirstq :
          firstEraseValue
              (crossSwappedOldFacePerm R d) d q.1 =
            R.facePerm q.1 := by
        unfold firstEraseValue
        rw [hpq, if_neg hqd]

      rw [hfirstq, if_neg hqds]

/-- Exact factorization of the deleted face permutation on surviving old darts:
transposition followed by two point erasures. -/
theorem deletedFacePermOnSurvivors_eq_erase_crossSwapped
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart) :
    deletedFacePermOnSurvivors R d =
      eraseDartPairPerm (crossSwappedOldFacePerm R d) d := by
  apply Equiv.ext
  intro q
  apply Subtype.ext
  rw [deletedFacePermOnSurvivors_val]
  exact erase_crossSwappedOldFacePerm_apply_val R d q |>.symm

/-- The actual deleted-face cycle relation is therefore exactly the old
cross-swapped cycle relation restricted to surviving darts. -/
theorem deletedFacePermOnSurvivors_sameCycle_iff_crossSwapped
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (q r : SurvivingDartPair d) :
    (deletedFacePermOnSurvivors R d).SameCycle q r ↔
      (crossSwappedOldFacePerm R d).SameCycle q.1 r.1 := by
  rw [deletedFacePermOnSurvivors_eq_erase_crossSwapped]
  exact
    eraseDartPairPerm_sameCycle_iff
      (crossSwappedOldFacePerm R d) d q r

/-- Equivalent form directly on actual deleted darts. -/
theorem deletedFace_sameCycle_iff_crossSwappedOld
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (q r :
      (GraphFormalization.FiveColor.OneEdgeTreeCotree.DeletedHostGraph G d).Dart) :
    (rotationSystemAfterDartDeletion R d).facePerm.SameCycle q r ↔
      (crossSwappedOldFacePerm R d).SameCycle
        (deleteDartEdgeDartEquiv G d q).1
        (deleteDartEdgeDartEquiv G d r).1 := by
  let E := deleteDartEdgeDartEquiv G d
  calc
    (rotationSystemAfterDartDeletion R d).facePerm.SameCycle q r ↔
        (deletedFacePermOnSurvivors R d).SameCycle
          (E q) (E r) := by
      have h :=
        deletedFacePermOnSurvivors_sameCycle_iff
          R d (E q) (E r)
      simpa only [Equiv.symm_apply_apply] using h.symm

    _ ↔ (crossSwappedOldFacePerm R d).SameCycle
          (E q).1 (E r).1 :=
      deletedFacePermOnSurvivors_sameCycle_iff_crossSwapped
        R d (E q) (E r)

end OneEdgeRotation
end FiveColor
end GraphFormalization

/-!
## Face correspondence and the Euler obstruction

Injectivity of the map to merged faces yields a face equivalence. A sparse spanning
subgraph gives the Euler bound. Colorings of the connected components then combine
into a coloring of the graph.
-/

namespace GraphFormalization

universe u v

open SimpleGraph

namespace FiveColor

/-! ### The deleted-face equivalence from concrete injectivity -/

namespace OneEdgeRotation

open OneEdgeTreeCotree

variable {V : Type u}

/-- In the distinct-face case, equality in the merged-face quotient must imply
equality of deleted faces. -/
def DeletedFaceMergeInjective
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart) : Prop :=
  Function.Injective (deletedFaceToMergedOldFace R d)

/-- Injectivity of the deleted-face quotient map upgrades the section
to an actual equivalence.  The orientation is chosen so that both application
rules below are definitionally transparent. -/
noncomputable def deletedFaceMergedOldFaceEquiv_of_injective
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (hfaces : R.faceOfDart d.symm ≠ R.faceOfDart d)
    (hinj : DeletedFaceMergeInjective R d) :
    (rotationSystemAfterDartDeletion R d).Face ≃
      Quotient (facePairMergedSetoid R d) where
  toFun := deletedFaceToMergedOldFace R d
  invFun := mergedOldFaceToDeletedFace R d hfaces
  left_inv := by
    intro f
    apply hinj
    exact
      deletedFaceToMergedOldFace_mergedOldFaceToDeletedFace
        R d hfaces (deletedFaceToMergedOldFace R d f)
  right_inv :=
    deletedFaceToMergedOldFace_mergedOldFaceToDeletedFace
      R d hfaces

/-- The opposite orientation, convenient when transporting a graph whose
vertices are merged old faces to the actual deleted-face type. -/
noncomputable def mergedOldFaceDeletedFaceEquiv_of_injective
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (hfaces : R.faceOfDart d.symm ≠ R.faceOfDart d)
    (hinj : DeletedFaceMergeInjective R d) :
    Quotient (facePairMergedSetoid R d) ≃
      (rotationSystemAfterDartDeletion R d).Face :=
  (deletedFaceMergedOldFaceEquiv_of_injective
    R d hfaces hinj).symm

@[simp]
theorem deletedFaceMergedOldFaceEquiv_of_injective_apply
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (hfaces : R.faceOfDart d.symm ≠ R.faceOfDart d)
    (hinj : DeletedFaceMergeInjective R d)
    (f : (rotationSystemAfterDartDeletion R d).Face) :
    deletedFaceMergedOldFaceEquiv_of_injective R d hfaces hinj f =
      deletedFaceToMergedOldFace R d f := by
  change deletedFaceToMergedOldFace R d f = _
  rfl

@[simp]
theorem deletedFaceMergedOldFaceEquiv_of_injective_symm_apply
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (hfaces : R.faceOfDart d.symm ≠ R.faceOfDart d)
    (hinj : DeletedFaceMergeInjective R d)
    (f : Quotient (facePairMergedSetoid R d)) :
    (deletedFaceMergedOldFaceEquiv_of_injective
      R d hfaces hinj).symm f =
        mergedOldFaceToDeletedFace R d hfaces f := by
  change mergedOldFaceToDeletedFace R d hfaces f = _
  rfl

/-- Injectivity of the quotient map is equivalent to surjectivity of the
explicit merged-face section. -/
theorem deletedFaceMergeInjective_iff_section_surjective
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (hfaces : R.faceOfDart d.symm ≠ R.faceOfDart d) :
    DeletedFaceMergeInjective R d ↔
      Function.Surjective (mergedOldFaceToDeletedFace R d hfaces) := by
  constructor
  · intro hinj f
    refine ⟨deletedFaceToMergedOldFace R d f, ?_⟩
    apply hinj
    exact
      deletedFaceToMergedOldFace_mergedOldFaceToDeletedFace
        R d hfaces (deletedFaceToMergedOldFace R d f)
  · intro hsurj f g hfg
    obtain ⟨q, rfl⟩ := hsurj f
    obtain ⟨r, rfl⟩ := hsurj g
    have hqr : q = r := by
      simpa only [
        deletedFaceToMergedOldFace_mergedOldFaceToDeletedFace
      ] using hfg
    subst r
    rfl

/-- Surjectivity may be supplied directly by a representative theorem. -/
theorem deletedFaceMergeInjective_of_every_face_has_section_rep
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (hfaces : R.faceOfDart d.symm ≠ R.faceOfDart d)
    (hrep :
      ∀ f : (rotationSystemAfterDartDeletion R d).Face,
        ∃ q : Quotient (facePairMergedSetoid R d),
          mergedOldFaceToDeletedFace R d hfaces q = f) :
    DeletedFaceMergeInjective R d :=
  (deletedFaceMergeInjective_iff_section_surjective
    R d hfaces).2 hrep

end OneEdgeRotation

/-! ### A concrete sparse target for the Euler obstruction -/

namespace CyclicFiveNeighbors

variable {W : Type u} {H : SimpleGraph W}

/-- The sparse target stores a decidable adjacency relation so that `edgeFinset` and
`faceCard` use the same instance. -/
structure InterlacedHostPathEulerReductionData
    [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (R : RotationSystem H)
    (x : W)
    (hdeg : H.degree x = 5)
    (P : InterlacedHostPathPairData
      (cyclicFiveNeighborsOfDegreeEqFive R x hdeg)) where
  targetGraph : SimpleGraph W
  targetAdj : DecidableRel targetGraph.Adj
  targetRotation : RotationSystem targetGraph
  deletionReach :
    OneEdgeRotation.RotationDeletionReach
      H R targetGraph targetRotation
  targetEdgeCard :
    Nat.card targetGraph.edgeSet = Fintype.card W + 1
  targetFaceCard :
    Nat.card targetRotation.Face ≤ 1

/-- The sparse target has nonpositive Euler characteristic, in an instance-free
`Nat.card` form. -/
theorem InterlacedHostPathEulerReductionData.target_euler_nonpositive
    [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {R : RotationSystem H}
    {x : W}
    {hdeg : H.degree x = 5}
    {P : InterlacedHostPathPairData
      (cyclicFiveNeighborsOfDegreeEqFive R x hdeg)}
    (D : InterlacedHostPathEulerReductionData R x hdeg P) :
    Fintype.card W + Nat.card D.targetRotation.Face ≤
      Nat.card D.targetGraph.edgeSet := by
  calc
    Fintype.card W + Nat.card D.targetRotation.Face ≤
        Fintype.card W + 1 :=
      Nat.add_le_add_left D.targetFaceCard (Fintype.card W)
    _ = Nat.card D.targetGraph.edgeSet := D.targetEdgeCard.symm

/-- Euler nonpositivity propagates from the sparse target through the complete
actual-dart deletion chain. -/
theorem eulerNonpositive_of_interlacedHostPathEulerReductionData
    [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {R : RotationSystem H}
    {x : W}
    {hdeg : H.degree x = 5}
    {P : InterlacedHostPathPairData
      (cyclicFiveNeighborsOfDegreeEqFive R x hdeg)}
    (D : InterlacedHostPathEulerReductionData R x hdeg P) :
    Fintype.card W + R.faceCard ≤ H.edgeFinset.card := by
  letI : DecidableRel D.targetGraph.Adj := D.targetAdj

  have htargetNat :
      Fintype.card W + Nat.card D.targetRotation.Face ≤
        Nat.card D.targetGraph.edgeSet :=
    D.target_euler_nonpositive

  have htarget :
      Fintype.card W + D.targetRotation.faceCard ≤
        D.targetGraph.edgeFinset.card := by
    simpa only [
      RotationSystem.faceCard,
      ← Nat.card_eq_fintype_card,
      ← SimpleGraph.card_edgeSet
    ] using htargetNat

  exact
    OneEdgeRotation.eulerNonpositive_of_rotationDeletionReach
      D.deletionReach htarget

/-- Existence of a sparse spanning subgraph with the required Euler bound. -/
def InterlacedHostPathEulerReductionPrinciple : Prop :=
  ∀ {W : Type u}
      [Fintype W] [DecidableEq W]
      {H : SimpleGraph W} [DecidableRel H.Adj]
      (R : RotationSystem H)
      (x : W) (hdeg : H.degree x = 5)
      (P : InterlacedHostPathPairData
        (cyclicFiveNeighborsOfDegreeEqFive R x hdeg)),
    H.Preconnected →
      Nonempty (InterlacedHostPathEulerReductionData R x hdeg P)

/-- The sparse subgraph gives the numerical Euler bound for interlaced paths. -/
theorem interlacedHostPathEulerCharacteristicNonpositive_of_reduction
    (hReduce : InterlacedHostPathEulerReductionPrinciple.{u}) :
    InterlacedHostPathEulerCharacteristicNonpositivePrinciple.{u} := by
  intro W instFW instDW H instAdj R x hdeg P hconn
  obtain ⟨D⟩ :=
    hReduce (W := W) (H := H) R x hdeg P hconn
  exact eulerNonpositive_of_interlacedHostPathEulerReductionData D

end CyclicFiveNeighbors

/-! ### Gluing colourings of connected components -/

/-- A vertex regarded as a vertex of its own connected-component graph. -/
def vertexInOwnConnectedComponent
    {V : Type u}
    (G : SimpleGraph V)
    (x : V) : (G.connectedComponentMk x).supp :=
  ⟨x, (SimpleGraph.ConnectedComponent.mem_supp_iff
    (G.connectedComponentMk x) x).2 rfl⟩

/-- Assemble a family of proper colourings of component graphs into one proper
colouring of the ambient graph. -/
noncomputable def coloringOfConnectedComponents
    {V : Type u} {α : Type v}
    {G : SimpleGraph V}
    (C : ∀ c : G.ConnectedComponent,
      c.toSimpleGraph.Coloring α) :
    G.Coloring α := by
  classical
  refine SimpleGraph.Coloring.mk
    (fun x => C (G.connectedComponentMk x)
      (vertexInOwnConnectedComponent G x)) ?_

  intro x y hxy

  have componentColor_ne
      (c d : G.ConnectedComponent)
      (hcd : c = d)
      (xc : c.supp)
      (yd : d.supp)
      (hadj : G.Adj xc.1 yd.1) :
      C c xc ≠ C d yd := by
    subst d
    exact (C c).valid hadj

  exact
    componentColor_ne
      (G.connectedComponentMk x)
      (G.connectedComponentMk y)
      (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hxy)
      (vertexInOwnConnectedComponent G x)
      (vertexInOwnConnectedComponent G y)
      hxy

/-- If every component graph is `n`-colourable, then the whole graph is
`n`-colourable. -/
theorem colorable_of_connectedComponents
    {V : Type u}
    {G : SimpleGraph V}
    {n : ℕ}
    (hC : ∀ c : G.ConnectedComponent,
      c.toSimpleGraph.Colorable n) :
    G.Colorable n := by
  classical
  refine ⟨coloringOfConnectedComponents (fun c => ?_)⟩
  exact Classical.choice (hC c)

/-- Five-colourability is componentwise. -/
theorem fiveColorable_of_connectedComponents
    {V : Type u}
    {G : SimpleGraph V}
    (hC : ∀ c : G.ConnectedComponent,
      FiveColorable c.toSimpleGraph) :
    FiveColorable G :=
  colorable_of_connectedComponents hC

/-- A connected-embedding theorem extends to the project's componentwise
planarity predicate. -/
theorem fiveColorable_of_componentwisePlane_of_connectedTheorem
    (hConnected :
      ∀ {W : Type u}
        [Fintype W] [DecidableEq W]
        {H : SimpleGraph W} [DecidableRel H.Adj],
        ConnectedPlaneEmbedding H → FiveColorable H)
    {V : Type u}
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : ComponentwisePlane G) :
    FiveColorable G := by
  classical
  apply fiveColorable_of_connectedComponents
  intro c
  letI : Fintype c.supp := Fintype.ofFinite c.supp
  letI : DecidableEq c.supp := Classical.decEq c.supp
  letI : DecidableRel c.toSimpleGraph.Adj := Classical.decRel _
  rcases hG c with ⟨P⟩
  exact hConnected P

/-- The reduction for componentwise planarity. -/
theorem componentwisePlane_fiveColorable_of_singleEdgeDeletion_and_eulerReduction
    (hSingle :
      FiveColorFiniteSubgraph.SingleEdgeDeletionComponentwisePrinciple.{u})
    (hReduce :
      CyclicFiveNeighbors.InterlacedHostPathEulerReductionPrinciple.{u})
    {V : Type u}
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : ComponentwisePlane G) :
    FiveColorable G := by
  apply fiveColorable_of_componentwisePlane_of_connectedTheorem
  · intro W instFW instDW H instAdj P
    exact
      fiveColorable_of_singleEdgeDeletion_and_interlacedHostPathEuler
        (V := W)
        (G := H)
        hSingle
        (CyclicFiveNeighbors.interlacedHostPathEulerCharacteristicNonpositive_of_reduction
          hReduce)
        P
  · exact hG

/-- Data-producing version of the preceding componentwise theorem. -/
noncomputable def fiveColoringOfComponentwisePlane
    (hSingle :
      FiveColorFiniteSubgraph.SingleEdgeDeletionComponentwisePrinciple.{u})
    (hReduce :
      CyclicFiveNeighbors.InterlacedHostPathEulerReductionPrinciple.{u})
    {V : Type u}
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : ComponentwisePlane G) :
    G.Coloring (Fin 5) :=
  Classical.choice
    (componentwisePlane_fiveColorable_of_singleEdgeDeletion_and_eulerReduction
      hSingle hReduce hG)

end FiveColor
end GraphFormalization

/-!
## Reduce deleted-face injectivity to one pure permutation theorem
-/

namespace GraphFormalization

open SimpleGraph

namespace FiveColor
namespace OneEdgeRotation

open OneEdgeTreeCotree

variable {V : Type u}

/-- Reverse direction of the orbit theorem, on actual darts of the deleted
host. -/
def DeletedFaceReverseOrbitExact
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart) : Prop :=
  ∀ q r : (DeletedHostGraph G d).Dart,
    FacePairMerged R d
        (oldFaceOfDeletedDart R d q)
        (oldFaceOfDeletedDart R d r) →
      (rotationSystemAfterDartDeletion R d).facePerm.SameCycle q r

/-- Reverse orbit exactness makes the quotient map injective. -/
theorem deletedFaceMergeInjective_of_reverseOrbitExact
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (hReverse : DeletedFaceReverseOrbitExact R d) :
    DeletedFaceMergeInjective R d := by
  intro f g hfg
  revert g
  refine Quotient.inductionOn f ?_
  intro q g
  refine Quotient.inductionOn g ?_
  intro r hfg

  apply Quotient.sound
  apply hReverse q r

  have hclasses :
      Quotient.mk (facePairMergedSetoid R d)
          (oldFaceOfDeletedDart R d q) =
        Quotient.mk (facePairMergedSetoid R d)
          (oldFaceOfDeletedDart R d r) := by
    simpa only [deletedFaceToMergedOldFace_faceOfDart] using hfg

  exact Quotient.exact hclasses

/-- Reverse orbit exactness on the concrete subtype of surviving old darts. -/
def SurvivorFaceReverseOrbitExact
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart) : Prop :=
  ∀ q r : SurvivingDartPair d,
    FacePairMerged R d
        (oldFaceOfSurvivingDart R q)
        (oldFaceOfSurvivingDart R r) →
      (deletedFacePermOnSurvivors R d).SameCycle q r

/-- Exactness on surviving old darts implies exactness on actual deleted
darts. -/
theorem deletedFaceReverseOrbitExact_of_survivor
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (hSurvivor : SurvivorFaceReverseOrbitExact R d) :
    DeletedFaceReverseOrbitExact R d := by
  intro q r hmerged
  let E := deleteDartEdgeDartEquiv G d

  have hmerged' :
      FacePairMerged R d
        (oldFaceOfSurvivingDart R (E q))
        (oldFaceOfSurvivingDart R (E r)) := by
    simpa [E, oldFaceOfSurvivingDart, oldFaceOfDeletedDart] using hmerged

  have hsurv :
      (deletedFacePermOnSurvivors R d).SameCycle (E q) (E r) :=
    hSurvivor (E q) (E r) hmerged'

  have hactual :=
    (deletedFacePermOnSurvivors_sameCycle_iff
      R d (E q) (E r)).1 hsurv

  simpa only [Equiv.symm_apply_apply] using hactual

/-- Pure old-permutation form of reverse exactness. -/
def CrossSwappedFaceReverseOrbitExact
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart) : Prop :=
  ∀ q r : SurvivingDartPair d,
    FacePairMerged R d
        (oldFaceOfSurvivingDart R q)
        (oldFaceOfSurvivingDart R r) →
      (crossSwappedOldFacePerm R d).SameCycle q.1 r.1

/-- The cross-splice identity converts the old-permutation statement into survivor-orbit
exactness. -/
theorem survivorFaceReverseOrbitExact_of_crossSwapped
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (hCross : CrossSwappedFaceReverseOrbitExact R d) :
    SurvivorFaceReverseOrbitExact R d := by
  intro q r hmerged
  exact
    (deletedFacePermOnSurvivors_sameCycle_iff_crossSwapped
      R d q r).2
      (hCross q r hmerged)

/-- Complete quotient-level consequence of the pure transposition-orbit
statement. -/
theorem deletedFaceMergeInjective_of_crossSwapped
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (hCross : CrossSwappedFaceReverseOrbitExact R d) :
    DeletedFaceMergeInjective R d := by
  apply deletedFaceMergeInjective_of_reverseOrbitExact R d
  apply deletedFaceReverseOrbitExact_of_survivor R d
  exact survivorFaceReverseOrbitExact_of_crossSwapped R d hCross

/-- In the distinct-face branch the pure orbit theorem supplies the exact face
equivalence needed by the cotree update. -/
noncomputable def deletedFaceMergedOldFaceEquiv_of_crossSwapped
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (hfaces : R.faceOfDart d.symm ≠ R.faceOfDart d)
    (hCross : CrossSwappedFaceReverseOrbitExact R d) :
    (rotationSystemAfterDartDeletion R d).Face ≃
      Quotient (facePairMergedSetoid R d) :=
  deletedFaceMergedOldFaceEquiv_of_injective
    R d hfaces
    (deletedFaceMergeInjective_of_crossSwapped R d hCross)

end OneEdgeRotation
end FiveColor
end GraphFormalization
/-!
## Merging distinct cycles by a transposition

In `Equiv.swap d d.symm * R.facePerm`, the first return to either selected dart
enters the other cycle. Cycles disjoint from both darts are unchanged.
-/

namespace GraphFormalization

open SimpleGraph

namespace FiveColor
namespace OneEdgeRotation

open OneEdgeTreeCotree

variable {V : Type u}

namespace PermCrossSplice

variable {α : Type*}

/-- Convenient pointwise form of `pow_succ'` for permutations. -/
theorem pow_succ_apply
    (f : Equiv.Perm α) (n : ℕ) (x : α) :
    f ((f ^ n) x) = (f ^ (n + 1)) x := by
  simpa [Equiv.Perm.mul_apply] using
    congrArg (fun g : Equiv.Perm α => g x) (pow_succ' f n).symm

/-- A point outside both transposition supports is fixed by their
successive left actions. -/
theorem swap_apply_swap_apply_of_ne
    [DecidableEq α]
    (a b c d x : α)
    (hxa : x ≠ a) (hxb : x ≠ b)
    (hxc : x ≠ c) (hxd : x ≠ d) :
    Equiv.swap a b (Equiv.swap c d x) = x := by
  rw [Equiv.swap_apply_of_ne_of_ne hxc hxd]
  exact Equiv.swap_apply_of_ne_of_ne hxa hxb

/-- A natural power equality is a `SameCycle` witness. -/
theorem sameCycle_of_nat_pow_eq
    (f : Equiv.Perm α)
    {x y : α} {n : ℕ}
    (h : (f ^ n) x = y) :
    f.SameCycle x y := by
  refine ⟨(n : ℤ), ?_⟩
  simpa using h

/-- Before the old `a`-cycle closes, left multiplication by `swap a b`
does not change the successive values starting from `a`, provided `a` and
`b` lie in distinct old cycles. -/
theorem swap_mul_pow_apply_eq_before_cycle
    [Fintype α] [DecidableEq α]
    (p : Equiv.Perm α)
    (a b : α)
    (hab : ¬ p.SameCycle a b)
    (ha : p a ≠ a)
    {k : ℕ}
    (hk : k < (p.cycleOf a).support.card) :
    ((Equiv.swap a b * p) ^ k) a = (p ^ k) a := by
  induction k with
  | zero =>
      simp
  | succ k ih =>
      have hk' : k < (p.cycleOf a).support.card := by
        omega

      have hih :
          ((Equiv.swap a b * p) ^ k) a = (p ^ k) a :=
        ih hk'

      have haMem : a ∈ (p.cycleOf a).support :=
        (Equiv.Perm.mem_support_cycleOf_iff' ha).2
          (Equiv.Perm.SameCycle.refl p a)

      have hnext_ne_a : (p ^ (k + 1)) a ≠ a := by
        intro hreturn
        have hdiv :
            (p.cycleOf a).support.card ∣ k + 1 :=
          ((p.isCycleOn_support_cycleOf a).pow_apply_eq haMem).1
            hreturn
        have hle :
            (p.cycleOf a).support.card ≤ k + 1 :=
          Nat.le_of_dvd (by omega) hdiv
        omega

      have hnext_ne_b : (p ^ (k + 1)) a ≠ b := by
        intro hreach
        apply hab
        exact
          sameCycle_of_nat_pow_eq p
            (x := a) (y := b) hreach

      calc
        ((Equiv.swap a b * p) ^ (k + 1)) a =
            (Equiv.swap a b * p)
              (((Equiv.swap a b * p) ^ k) a) :=
          (pow_succ_apply (Equiv.swap a b * p) k a).symm
        _ = (Equiv.swap a b * p) ((p ^ k) a) := by
          rw [hih]
        _ = Equiv.swap a b (p ((p ^ k) a)) := rfl
        _ = Equiv.swap a b ((p ^ (k + 1)) a) := by
          rw [pow_succ_apply p k a]
        _ = (p ^ (k + 1)) a :=
          Equiv.swap_apply_of_ne_of_ne hnext_ne_a hnext_ne_b

/-- At the first return of the old `a`-cycle, the cross swap jumps to `b`. -/
theorem swap_mul_pow_cycleCard_apply
    [Fintype α] [DecidableEq α]
    (p : Equiv.Perm α)
    (a b : α)
    (hab : ¬ p.SameCycle a b)
    (ha : p a ≠ a) :
    ((Equiv.swap a b * p) ^ (p.cycleOf a).support.card) a = b := by
  let m : ℕ := (p.cycleOf a).support.card

  have hm2 : 2 ≤ m := by
    dsimp [m]
    exact
      (Equiv.Perm.two_le_card_support_cycleOf_iff).2 ha

  have hmpos : 0 < m := by
    omega

  have hpred : m - 1 < m :=
    Nat.sub_lt hmpos (by omega)

  have hbefore :
      ((Equiv.swap a b * p) ^ (m - 1)) a =
        (p ^ (m - 1)) a := by
    apply swap_mul_pow_apply_eq_before_cycle p a b hab ha
    simpa [m] using hpred

  have haMem : a ∈ (p.cycleOf a).support :=
    (Equiv.Perm.mem_support_cycleOf_iff' ha).2
      (Equiv.Perm.SameCycle.refl p a)

  have hpwrap :
      (p ^ (p.cycleOf a).support.card) a = a :=
    (p.isCycleOn_support_cycleOf a).pow_card_apply haMem

  have hpwrap_m : (p ^ m) a = a := by
    simpa [m] using hpwrap

  have hm : (m - 1) + 1 = m :=
    Nat.sub_add_cancel (by omega)

  calc
    ((Equiv.swap a b * p) ^ (p.cycleOf a).support.card) a =
        ((Equiv.swap a b * p) ^ m) a := rfl
    _ = (Equiv.swap a b * p)
          (((Equiv.swap a b * p) ^ (m - 1)) a) := by
        rw [← hm]
        exact
          (pow_succ_apply
            (Equiv.swap a b * p) (m - 1) a).symm
    _ = (Equiv.swap a b * p) ((p ^ (m - 1)) a) := by
        rw [hbefore]
    _ = Equiv.swap a b (p ((p ^ (m - 1)) a)) := rfl
    _ = Equiv.swap a b ((p ^ m) a) := by
        rw [← hm]
        exact congrArg (Equiv.swap a b)
          (pow_succ_apply p (m - 1) a)
    _ = Equiv.swap a b a := by
        rw [hpwrap_m]
    _ = b :=
      Equiv.swap_apply_left a b

/-- Every point of the old `a`-cycle lies in the new cross-spliced cycle
containing `a`. -/
theorem swap_mul_sameCycle_base_of_old_sameCycle
    [Fintype α] [DecidableEq α]
    (p : Equiv.Perm α)
    (a b x : α)
    (hab : ¬ p.SameCycle a b)
    (ha : p a ≠ a)
    (hax : p.SameCycle a x) :
    (Equiv.swap a b * p).SameCycle a x := by
  have haMem : a ∈ p.support := by
    simpa [Equiv.Perm.mem_support] using ha

  obtain ⟨i, hi, hix⟩ :=
    hax.exists_pow_eq_of_mem_support haMem

  apply sameCycle_of_nat_pow_eq
  exact
    (swap_mul_pow_apply_eq_before_cycle
      p a b hab ha hi).trans hix

/-- The cross-spliced permutation joins the two distinguished old cycles. -/
theorem swap_mul_sameCycle_left_right
    [Fintype α] [DecidableEq α]
    (p : Equiv.Perm α)
    (a b : α)
    (hab : ¬ p.SameCycle a b)
    (ha : p a ≠ a) :
    (Equiv.swap a b * p).SameCycle a b := by
  apply sameCycle_of_nat_pow_eq
  exact swap_mul_pow_cycleCard_apply p a b hab ha

/-- If the old orbit of `x` contains neither `a` nor `b`, every finite initial
segment from `x` is unchanged by the cross swap. -/
theorem swap_mul_pow_apply_eq_of_avoids
    [Fintype α] [DecidableEq α]
    (p : Equiv.Perm α)
    (a b x : α)
    (hxa : ¬ p.SameCycle x a)
    (hxb : ¬ p.SameCycle x b)
    (n : ℕ) :
    ((Equiv.swap a b * p) ^ n) x = (p ^ n) x := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      have hnext_ne_a : (p ^ (n + 1)) x ≠ a := by
        intro hreach
        apply hxa
        exact
          sameCycle_of_nat_pow_eq p
            (x := x) (y := a) hreach

      have hnext_ne_b : (p ^ (n + 1)) x ≠ b := by
        intro hreach
        apply hxb
        exact
          sameCycle_of_nat_pow_eq p
            (x := x) (y := b) hreach

      calc
        ((Equiv.swap a b * p) ^ (n + 1)) x =
            (Equiv.swap a b * p)
              (((Equiv.swap a b * p) ^ n) x) :=
          (pow_succ_apply (Equiv.swap a b * p) n x).symm
        _ = (Equiv.swap a b * p) ((p ^ n) x) := by
          rw [ih]
        _ = Equiv.swap a b (p ((p ^ n) x)) := rfl
        _ = Equiv.swap a b ((p ^ (n + 1)) x) := by
          rw [pow_succ_apply p n x]
        _ = (p ^ (n + 1)) x :=
          Equiv.swap_apply_of_ne_of_ne hnext_ne_a hnext_ne_b

/-- Left multiplication by a transposition joining two distinct old cycles
does not split any old cycle. -/
theorem swap_mul_preserves_sameCycle
    [Fintype α] [DecidableEq α]
    (p : Equiv.Perm α)
    (a b : α)
    (hab : ¬ p.SameCycle a b)
    (ha : p a ≠ a)
    (hb : p b ≠ b)
    {x y : α}
    (hxy : p.SameCycle x y) :
    (Equiv.swap a b * p).SameCycle x y := by
  by_cases hax : p.SameCycle a x
  · have hay : p.SameCycle a y :=
      hax.trans hxy
    exact
      (swap_mul_sameCycle_base_of_old_sameCycle
        p a b x hab ha hax).symm.trans
      (swap_mul_sameCycle_base_of_old_sameCycle
        p a b y hab ha hay)

  by_cases hbx : p.SameCycle b x
  · have hby : p.SameCycle b y :=
      hbx.trans hxy

    have hba : ¬ p.SameCycle b a := by
      intro h
      exact hab h.symm

    have hx' :
        (Equiv.swap b a * p).SameCycle b x :=
      swap_mul_sameCycle_base_of_old_sameCycle
        p b a x hba hb hbx

    have hy' :
        (Equiv.swap b a * p).SameCycle b y :=
      swap_mul_sameCycle_base_of_old_sameCycle
        p b a y hba hb hby

    simpa [Equiv.swap_comm] using hx'.symm.trans hy'

  · have hxa : ¬ p.SameCycle x a := by
      intro h
      exact hax h.symm

    have hxb : ¬ p.SameCycle x b := by
      intro h
      exact hbx h.symm

    obtain ⟨n, hn⟩ := hxy.exists_nat_pow_eq

    apply sameCycle_of_nat_pow_eq
    exact
      (swap_mul_pow_apply_eq_of_avoids
        p a b x hxa hxb n).trans hn

end PermCrossSplice

/-- Distinct old incident faces are exactly the hypothesis saying that the two
orientations of the deleted edge lie in distinct old face cycles. -/
theorem facePerm_not_sameCycle_of_distinct_incident_faces
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (hfaces : R.faceOfDart d.symm ≠ R.faceOfDart d) :
    ¬ R.facePerm.SameCycle d d.symm := by
  intro hcycle
  have hface :
      R.faceOfDart d = R.faceOfDart d.symm :=
    Quotient.sound hcycle
  exact hfaces hface.symm

/-- In the distinct-face branch, the cross-swapped old face permutation has
exactly the merged orbit relation required for injectivity. -/
theorem crossSwappedFaceReverseOrbitExact_of_distinct_faces
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (hfaces : R.faceOfDart d.symm ≠ R.faceOfDart d) :
    CrossSwappedFaceReverseOrbitExact R d := by
  classical
  intro q r hmerged

  have hab :
      ¬ R.facePerm.SameCycle d d.symm :=
    facePerm_not_sameCycle_of_distinct_incident_faces
      R d hfaces

  have hd : R.facePerm d ≠ d :=
    R.facePerm_apply_ne_self d

  have hds : R.facePerm d.symm ≠ d.symm :=
    R.facePerm_apply_ne_self d.symm

  have preserve
      {x y : G.Dart}
      (hxy : R.facePerm.SameCycle x y) :
      (crossSwappedOldFacePerm R d).SameCycle x y := by
    change
      (Equiv.swap d d.symm * R.facePerm).SameCycle x y
    exact
      PermCrossSplice.swap_mul_preserves_sameCycle
        R.facePerm d d.symm hab hd hds hxy

  have hbridge :
      (crossSwappedOldFacePerm R d).SameCycle d d.symm := by
    change
      (Equiv.swap d d.symm * R.facePerm).SameCycle d d.symm
    exact
      PermCrossSplice.swap_mul_sameCycle_left_right
        R.facePerm d d.symm hab hd

  rcases hmerged with hsame | ⟨hqIncident, hrIncident⟩

  · apply preserve
    exact Quotient.exact hsame

  · have toLeft
        (z : SurvivingDartPair d)
        (hz :
          IsDeletedEdgeIncidentFace R d
            (oldFaceOfSurvivingDart R z)) :
        (crossSwappedOldFacePerm R d).SameCycle z.1 d := by
      rcases hz with hz | hz
      · exact preserve (Quotient.exact hz)
      · exact (preserve (Quotient.exact hz)).trans hbridge.symm

    exact
      (toLeft q hqIncident).trans
        (toLeft r hrIncident).symm

/-- The deleted-face map is injective when the two incident faces are distinct. -/
theorem deletedFaceToMergedOldFace_injective_of_distinct_faces
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (hfaces : R.faceOfDart d.symm ≠ R.faceOfDart d) :
    DeletedFaceMergeInjective R d :=
  deletedFaceMergeInjective_of_crossSwapped
    R d
    (crossSwappedFaceReverseOrbitExact_of_distinct_faces
      R d hfaces)

/-- Canonical equivalence between the actual deleted faces and the quotient
obtained by merging the two distinct old incident faces. -/
noncomputable def deletedFaceEquivMergedOldFaces
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (hfaces : R.faceOfDart d.symm ≠ R.faceOfDart d) :
    (rotationSystemAfterDartDeletion R d).Face ≃
      Quotient (facePairMergedSetoid R d) :=
  deletedFaceMergedOldFaceEquiv_of_injective
    R d hfaces
    (deletedFaceToMergedOldFace_injective_of_distinct_faces
      R d hfaces)

@[simp]
theorem deletedFaceEquivMergedOldFaces_apply
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (hfaces : R.faceOfDart d.symm ≠ R.faceOfDart d)
    (f : (rotationSystemAfterDartDeletion R d).Face) :
    deletedFaceEquivMergedOldFaces R d hfaces f =
      deletedFaceToMergedOldFace R d f := by
  change deletedFaceToMergedOldFace R d f =
    deletedFaceToMergedOldFace R d f
  rfl

@[simp]
theorem deletedFaceEquivMergedOldFaces_symm_apply
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (hfaces : R.faceOfDart d.symm ≠ R.faceOfDart d)
    (f : Quotient (facePairMergedSetoid R d)) :
    (deletedFaceEquivMergedOldFaces R d hfaces).symm f =
      mergedOldFaceToDeletedFace R d hfaces f := by
  change mergedOldFaceToDeletedFace R d hfaces f =
    mergedOldFaceToDeletedFace R d hfaces f
  rfl

end OneEdgeRotation
end FiveColor
end GraphFormalization
/-!
## Face and edge counts after deletion

Deleting an edge incident with two distinct faces decreases both the edge count and
the face count by one.
-/

namespace GraphFormalization

open SimpleGraph

namespace FiveColor
namespace OneEdgeRotation

open OneEdgeTreeCotree

variable {V : Type u}

/-- If the two orientations of the deleted edge lie in distinct old faces,
the new face type is equivalent to the old face type with the face of `d`
removed. -/
noncomputable def deletedFaceEquivOldFacesExcept
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (hfaces : R.faceOfDart d.symm ≠ R.faceOfDart d) :
    (rotationSystemAfterDartDeletion R d).Face ≃
      OldFaceExceptDeletedLeft R d :=
  (deletedFaceEquivMergedOldFaces R d hfaces).trans
    (mergedOldFaceQuotientEquiv R d hfaces)

/-- Deleting an edge whose two orientations lie in distinct old faces lowers
the number of faces by exactly one. -/
theorem deletedFaceCard_add_one_eq_of_distinct_incident_faces
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (hfaces : R.faceOfDart d.symm ≠ R.faceOfDart d) :
    (rotationSystemAfterDartDeletion R d).faceCard + 1 =
      R.faceCard := by
  classical

  letI : Fintype (OldFaceExceptDeletedLeft R d) :=
    Fintype.ofFinite _

  letI : Fintype (rotationSystemAfterDartDeletion R d).Face :=
    RotationSystem.faceFintype
      (rotationSystemAfterDartDeletion R d)

  have hDeletedFaces :
      Fintype.card (rotationSystemAfterDartDeletion R d).Face =
        Fintype.card (OldFaceExceptDeletedLeft R d) :=
    Fintype.card_congr
      (deletedFaceEquivOldFacesExcept R d hfaces)

  have hOldFaces :
      Fintype.card R.Face =
        Fintype.card (OldFaceExceptDeletedLeft R d) + 1 := by
    calc
      Fintype.card R.Face =
          Fintype.card
            (Option (OldFaceExceptDeletedLeft R d)) :=
        (Fintype.card_congr
          (optionOldFaceExceptEquiv R d)).symm
      _ =
          Fintype.card (OldFaceExceptDeletedLeft R d) + 1 := by
        simp

  unfold RotationSystem.faceCard
  omega

/-- Euler's formula is preserved by deleting an edge whose two orientations
belong to distinct old faces.  Both the edge count and the face count decrease
by one. -/
theorem euler_nat_after_distinct_incident_face_deletion
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (hfaces : R.faceOfDart d.symm ≠ R.faceOfDart d)
    (hEuler :
      G.edgeFinset.card + 2 =
        Fintype.card V + R.faceCard) :
    (DeletedHostGraph G d).edgeFinset.card + 2 =
      Fintype.card V +
        (rotationSystemAfterDartDeletion R d).faceCard := by
  have hEdge :
      (DeletedHostGraph G d).edgeFinset.card + 1 =
        G.edgeFinset.card := by
    simpa only [DeletedHostGraph] using
      (deletedEdgeCard_add_one (G := G) d)

  have hFace :
      (rotationSystemAfterDartDeletion R d).faceCard + 1 =
        R.faceCard :=
    deletedFaceCard_add_one_eq_of_distinct_incident_faces
      R d hfaces

  omega

/-- An edge assigned to the dual-tree part of a tree--cotree decomposition has
two distinct incident faces. -/
theorem incident_faces_ne_of_dual_tree_edge
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (td : T.dualTree.edgeSet)
    (hpart :
      T.edgePartition (dartHostEdge d) =
        Sum.inr td) :
    R.faceOfDart d.symm ≠ R.faceOfDart d := by
  obtain ⟨q, hqedge, hqfaces⟩ :=
    dual_partition_gives_distinct_incident_faces
      R T d td hpart

  rcases (SimpleGraph.dart_edge_eq_iff q d).mp hqedge with
    hqd | hqdsymm

  · subst q
    exact hqfaces.symm

  · subst q
    simpa using hqfaces

/-- Deleting an edge in the dual-tree part preserves Euler's formula for the
canonically spliced rotation system. -/
theorem euler_nat_after_dual_tree_edge_deletion
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (td : T.dualTree.edgeSet)
    (hpart :
      T.edgePartition (dartHostEdge d) =
        Sum.inr td) :
    (DeletedHostGraph G d).edgeFinset.card + 2 =
      Fintype.card V +
        (rotationSystemAfterDartDeletion R d).faceCard := by
  exact
    euler_nat_after_distinct_incident_face_deletion
      R d
      (incident_faces_ne_of_dual_tree_edge
        R T d td hpart)
      T.euler_nat

end OneEdgeRotation

/-!
### Degree at most five from Euler's formula

The Euler identity and the lower bound on face lengths give a strict upper bound of
six on the average degree.
-/

/-- Euler's formula together with `3 |F| ≤ 2 |E|` yields a vertex of degree at
most five. -/
theorem exists_degree_le_five_of_euler_and_face_bound
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (hNonempty : Nonempty V)
    (hEuler :
      G.edgeFinset.card + 2 =
        Fintype.card V + R.faceCard)
    (hFace :
      3 ≤ Fintype.card V →
        R.FaceLengthAtLeastThree) :
    ∃ v : V, G.degree v ≤ 5 := by
  classical

  by_cases hV : 3 ≤ Fintype.card V

  · have hFaces :
        3 * R.faceCard ≤
          2 * G.edgeFinset.card :=
      R.three_mul_faceCard_le_twice_card_edges
        (hFace hV)

    have hAverage :
        2 * G.edgeFinset.card <
          6 * Fintype.card V :=
      twice_edges_lt_six_vertices_of_euler_and_faces
        G R.faceCard hV hEuler hFaces

    exact
      exists_degree_le_five_of_twice_edges_lt_six_vertices
        G hAverage

  · obtain ⟨v⟩ := hNonempty
    refine ⟨v, ?_⟩
    have hDegree := G.degree_lt_card_verts v
    omega

/-- The tree--cotree decomposition of a cellular plane embedding supplies the
Euler and face-length hypotheses of the preceding numerical theorem. -/
theorem exists_degree_le_five_of_tree_cotree
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate) :
    ∃ v : V, G.degree v ≤ 5 := by
  exact
    exists_degree_le_five_of_euler_and_face_bound
      R
      T.primalTree_isTree.nonempty
      T.euler_nat
      (fun hV => T.faceLengthAtLeastThree hV)

end FiveColor
end GraphFormalization

/-!
## Spanning subgraphs and the two-chord Euler bound

One-edge deletions realize any spanning subgraph. Adding two distinct missing edges
to a spanning tree gives one more edge than vertex, so at most one face suffices for
nonpositive Euler characteristic.
-/

namespace GraphFormalization

universe u

open SimpleGraph

namespace FiveColor
namespace OneEdgeRotation

variable {V : Type u}

/-! ### Composition of canonical deletion chains -/

/-- Canonical actual-dart deletion chains compose. -/
theorem RotationDeletionReach.trans
    [Fintype V] [DecidableEq V]
    {G H K : SimpleGraph V}
    {R : RotationSystem G}
    {S : RotationSystem H}
    {T : RotationSystem K}
    (hGH : RotationDeletionReach G R H S)
    (hHK : RotationDeletionReach H S K T) :
    RotationDeletionReach G R K T := by
  induction hHK with
  | refl _ =>
      exact hGH
  | delete h d ih =>
      exact RotationDeletionReach.delete (ih hGH) d

/-- If the target is a spanning subgraph of the source, then some rotation on
that target is obtained by repeatedly applying the canonical one-edge splice.

The induction is on the cardinality of the source edge subtype.  Using
`Nat.card` keeps the measure independent of the particular decidable-adjacency
instance installed for an intermediate deleted graph. -/

theorem exists_rotationDeletionReach_of_le
    [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : RotationSystem G)
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hHG : H ≤ G) :
    ∃ S : RotationSystem H,
      RotationDeletionReach G R H S := by
  classical

  generalize hn : Nat.card G.edgeSet = n
  revert G R H

  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro G instG R H instH hHG hn

      by_cases hEq : H = G

      · subst H
        exact
          ⟨R, RotationDeletionReach.refl G R⟩

      · have hnotGH : ¬ G ≤ H := by
          intro hGH
          exact hEq (le_antisymm hHG hGH)

        have hdiff :
            ∃ a b : V,
              G.Adj a b ∧ ¬ H.Adj a b := by
          by_contra h
          apply hnotGH
          intro a b habG
          by_contra habH
          exact h ⟨a, b, habG, habH⟩

        obtain ⟨a, b, habG, habH⟩ := hdiff

        let d : G.Dart :=
          ⟨(a, b), habG⟩

        let G' : SimpleGraph V :=
          G.deleteEdges ({d.edge} : Set (Sym2 V))

        letI : DecidableRel G'.Adj :=
          Classical.decRel _

        have hHG' : H ≤ G' := by
          intro x y hxy

          change
            (G.deleteEdges
              ({d.edge} : Set (Sym2 V))).Adj x y

          rw [SimpleGraph.deleteEdges_adj]

          refine ⟨hHG hxy, ?_⟩

          simp only [Set.mem_singleton_iff]

          intro hedge

          have hmem :
              d.edge ∈ H.edgeSet := by
            rw [← hedge]
            simpa using hxy

          apply habH
          simpa [d] using hmem

        have hcard :
            Nat.card G'.edgeSet + 1 =
              Nat.card G.edgeSet := by
          simpa only [
            G',
            ← Nat.card_eq_fintype_card,
            ← SimpleGraph.card_edgeSet
          ] using
            (deletedEdgeCard_add_one
              (G := G) d)

        have hlt :
            Nat.card G'.edgeSet < n := by
          omega

        obtain ⟨S, hReach⟩ :=
          ih
            (Nat.card G'.edgeSet)
            hlt
            (G := G')
            (R :=
              rotationSystemAfterDartDeletion R d)
            (H := H)
            hHG'
            rfl

        have hFirst :
            RotationDeletionReach
              G R
              G'
              (rotationSystemAfterDartDeletion R d) := by
          simpa [G'] using
            (RotationDeletionReach.delete
              (RotationDeletionReach.refl G R)
              d)

        exact
          ⟨S,
            RotationDeletionReach.trans
              hFirst hReach⟩


/-- A canonical (classically chosen) rotation on a spanning subgraph, obtained
by the preceding deletion theorem. -/
noncomputable def spanningSubgraphRotation
    [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : RotationSystem G)
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hHG : H ≤ G) : RotationSystem H :=
  Classical.choose
    (exists_rotationDeletionReach_of_le G R H hHG)

/-- The canonical spanning-subgraph rotation is connected to the source by the
canonical actual-dart deletion relation. -/
theorem spanningSubgraphRotation_reachable
    [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : RotationSystem G)
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hHG : H ≤ G) :
    RotationDeletionReach G R H
      (spanningSubgraphRotation G R H hHG) :=
  Classical.choose_spec
    (exists_rotationDeletionReach_of_le G R H hHG)

end OneEdgeRotation

/-! ### A spanning tree plus two missing chords -/

namespace CyclicFiveNeighbors

variable {W : Type u}

/-- Add two specified chords to a spanning graph. -/
def twoChordExtension
    (T : SimpleGraph W)
    (a b c d : W) : SimpleGraph W :=
  (T ⊔ SimpleGraph.edge a b) ⊔
    SimpleGraph.edge c d

/-- The two-chord extension remains inside a host graph whenever the tree and
both chords do. -/
theorem twoChordExtension_le
    {H T : SimpleGraph W}
    {a b c d : W}
    (hT : T ≤ H)
    (hab : H.Adj a b)
    (hcd : H.Adj c d) :
    twoChordExtension T a b c d ≤ H := by
  unfold twoChordExtension
  apply sup_le
  · apply sup_le
    · exact hT
    · exact (SimpleGraph.edge_le_iff H).2 (Or.inr hab)
  · exact (SimpleGraph.edge_le_iff H).2 (Or.inr hcd)

/--
Adding two distinct non-tree edges to a spanning tree produces a graph with
exactly two more edges than the tree, hence `|V| + 1` edges.

The result is stated with `Nat.card` so it is insensitive to which
`Fintype edgeSet` instance is selected for a graph expression involving
successive suprema.
-/
theorem twoChordExtension_edgeFinset_card
    [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj]
    {a b c d : W}
    (hTree : T.IsTree)
    (hab : a ≠ b)
    (hcd : c ≠ d)
    (habT : ¬ T.Adj a b)
    (hcdT : ¬ T.Adj c d)
    (hchords : s(a, b) ≠ s(c, d)) :
    Nat.card (twoChordExtension T a b c d).edgeSet =
      Fintype.card W + 1 := by
  classical

  have hcdFirst :
      ¬ (T ⊔ SimpleGraph.edge a b).Adj c d := by
    intro hAdj
    rw [SimpleGraph.sup_adj] at hAdj
    rcases hAdj with hAdj | hAdj

    · exact hcdT hAdj

    · have hedge :
          s(a, b) = s(c, d) :=
        (SimpleGraph.adj_edge a b).mp hAdj |>.1

      exact hchords hedge

  have hFirst :
      Nat.card (T ⊔ SimpleGraph.edge a b).edgeSet =
        Nat.card T.edgeSet + 1 := by
    simpa only [
      ← Nat.card_eq_fintype_card,
      ← SimpleGraph.card_edgeSet
    ] using
      (SimpleGraph.card_edgeFinset_sup_edge
        T habT hab)

  have hSecond :
      Nat.card
          ((T ⊔ SimpleGraph.edge a b) ⊔
            SimpleGraph.edge c d).edgeSet =
        Nat.card
            (T ⊔ SimpleGraph.edge a b).edgeSet + 1 := by
    simpa only [
      ← Nat.card_eq_fintype_card,
      ← SimpleGraph.card_edgeSet
    ] using
      (SimpleGraph.card_edgeFinset_sup_edge
        (T ⊔ SimpleGraph.edge a b)
        hcdFirst
        hcd)

  have hTreeCard :
      Nat.card T.edgeSet + 1 =
        Fintype.card W := by
    simpa only [
      ← Nat.card_eq_fintype_card,
      ← SimpleGraph.card_edgeSet
    ] using
      hTree.card_edgeFinset

  unfold twoChordExtension
  omega


end CyclicFiveNeighbors

/-! ### A tree with two additional chords -/

namespace CyclicFiveNeighbors

variable {W : Type u} {H : SimpleGraph W}

/-- Distinct cyclic neighbours determine distinct spokes from the centre. -/
theorem centerSpoke_edge_ne_of_ne
    {R : RotationSystem H}
    {x : W}
    (O : CyclicFiveNeighbors R x)
    {i j : Fin 5}
    (hij : i ≠ j) :
    s(x, (O.order i).1) ≠
      s(x, (O.order j).1) := by
  intro hedge

  have hcases :
      (O.order i).1 = (O.order j).1 ∨
        (x = (O.order j).1 ∧ (O.order i).1 = x) := by
    simpa using hedge

  rcases hcases with hval | hincident
  · apply hij
    apply O.order.injective
    apply Subtype.ext
    exact hval
  · exact (O.order j).2.ne hincident.1

/-- The spanning tree avoids the two spokes to be reinserted as chords. -/
structure InterlacedHostPathTwoChordTreeData
    [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (R : RotationSystem H)
    (x : W)
    (hdeg : H.degree x = 5)
    (P : InterlacedHostPathPairData
      (cyclicFiveNeighborsOfDegreeEqFive R x hdeg)) where
  spanningTree : SimpleGraph W
  spanningTreeAdj : DecidableRel spanningTree.Adj
  spanningTree_le : spanningTree ≤ H
  spanningTree_isTree : spanningTree.IsTree
  spoke0_not_mem :
    ¬ spanningTree.Adj x
      ((cyclicFiveNeighborsOfDegreeEqFive R x hdeg).order 0).1
  spoke1_not_mem :
    ¬ spanningTree.Adj x
      ((cyclicFiveNeighborsOfDegreeEqFive R x hdeg).order 1).1

/-- The graph underlying the two-chord tree data. -/
noncomputable abbrev InterlacedHostPathTwoChordTreeData.targetGraph
    [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {R : RotationSystem H}
    {x : W}
    {hdeg : H.degree x = 5}
    {P : InterlacedHostPathPairData
      (cyclicFiveNeighborsOfDegreeEqFive R x hdeg)}
    (D : InterlacedHostPathTwoChordTreeData R x hdeg P) :
    SimpleGraph W :=
  twoChordExtension D.spanningTree
    x ((cyclicFiveNeighborsOfDegreeEqFive R x hdeg).order 0).1
    x ((cyclicFiveNeighborsOfDegreeEqFive R x hdeg).order 1).1

/-- The two-chord target is a spanning subgraph of the host. -/
theorem InterlacedHostPathTwoChordTreeData.targetGraph_le
    [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {R : RotationSystem H}
    {x : W}
    {hdeg : H.degree x = 5}
    {P : InterlacedHostPathPairData
      (cyclicFiveNeighborsOfDegreeEqFive R x hdeg)}
    (D : InterlacedHostPathTwoChordTreeData R x hdeg P) :
    D.targetGraph ≤ H := by
  apply twoChordExtension_le D.spanningTree_le
  · exact
      ((cyclicFiveNeighborsOfDegreeEqFive R x hdeg).order 0).2
  · exact
      ((cyclicFiveNeighborsOfDegreeEqFive R x hdeg).order 1).2

/-- The two-chord target has the exact edge count required by the Euler
reduction structure. -/
theorem InterlacedHostPathTwoChordTreeData.target_edgeCard
    [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {R : RotationSystem H}
    {x : W}
    {hdeg : H.degree x = 5}
    {P : InterlacedHostPathPairData
      (cyclicFiveNeighborsOfDegreeEqFive R x hdeg)}
    (D : InterlacedHostPathTwoChordTreeData R x hdeg P) :
    Nat.card D.targetGraph.edgeSet = Fintype.card W + 1 := by
  classical
  letI : DecidableRel D.spanningTree.Adj := D.spanningTreeAdj

  change
    Nat.card
        (twoChordExtension
          D.spanningTree
          x
          ((cyclicFiveNeighborsOfDegreeEqFive R x hdeg).order 0).1
          x
          ((cyclicFiveNeighborsOfDegreeEqFive R x hdeg).order 1).1).edgeSet =
      Fintype.card W + 1

  exact
    twoChordExtension_edgeFinset_card
      D.spanningTree
      D.spanningTree_isTree
      ((cyclicFiveNeighborsOfDegreeEqFive R x hdeg).order 0).2.ne
      ((cyclicFiveNeighborsOfDegreeEqFive R x hdeg).order 1).2.ne
      D.spoke0_not_mem
      D.spoke1_not_mem
      (centerSpoke_edge_ne_of_ne
        (cyclicFiveNeighborsOfDegreeEqFive R x hdeg)
        (i := 0) (j := 1) (by decide))


/-- The canonical target rotation produced by deleting every edge outside the
two-chord target. -/
noncomputable def InterlacedHostPathTwoChordTreeData.targetRotation
    [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {R : RotationSystem H}
    {x : W}
    {hdeg : H.degree x = 5}
    {P : InterlacedHostPathPairData
      (cyclicFiveNeighborsOfDegreeEqFive R x hdeg)}
    (D : InterlacedHostPathTwoChordTreeData R x hdeg P) :
    RotationSystem D.targetGraph := by
  classical
  letI : DecidableRel D.targetGraph.Adj := Classical.decRel _
  exact
    OneEdgeRotation.spanningSubgraphRotation
      H R D.targetGraph D.targetGraph_le

/-- The canonical target rotation is reached by actual-dart deletions. -/
theorem InterlacedHostPathTwoChordTreeData.targetRotation_reachable
    [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {R : RotationSystem H}
    {x : W}
    {hdeg : H.degree x = 5}
    {P : InterlacedHostPathPairData
      (cyclicFiveNeighborsOfDegreeEqFive R x hdeg)}
    (D : InterlacedHostPathTwoChordTreeData R x hdeg P) :
    OneEdgeRotation.RotationDeletionReach
      H R D.targetGraph D.targetRotation := by
  classical
  letI : DecidableRel D.targetGraph.Adj := Classical.decRel _
  exact
    OneEdgeRotation.spanningSubgraphRotation_reachable
      H R D.targetGraph D.targetGraph_le

/-- Data left after the deletion-chain and edge-count bookkeeping have been
removed from the interlaced-path Euler reduction.  Only the spanning ribbon
tree and the one-face conclusion for its canonical two-chord rotation remain. -/
structure InterlacedHostPathTwoChordCoreData
    [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (R : RotationSystem H)
    (x : W)
    (hdeg : H.degree x = 5)
    (P : InterlacedHostPathPairData
      (cyclicFiveNeighborsOfDegreeEqFive R x hdeg)) where
  treeData : InterlacedHostPathTwoChordTreeData R x hdeg P
  targetFaceCard : Nat.card treeData.targetRotation.Face ≤ 1

/-- The smaller two-chord core data automatically supplies the complete
Euler-reduction data. -/
noncomputable def InterlacedHostPathTwoChordCoreData.toEulerReductionData
    [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {R : RotationSystem H}
    {x : W}
    {hdeg : H.degree x = 5}
    {P : InterlacedHostPathPairData
      (cyclicFiveNeighborsOfDegreeEqFive R x hdeg)}
    (D : InterlacedHostPathTwoChordCoreData R x hdeg P) :
    InterlacedHostPathEulerReductionData R x hdeg P := by
  classical
  let K : SimpleGraph W := D.treeData.targetGraph
  letI : DecidableRel K.Adj := Classical.decRel _

  exact
    { targetGraph := K
      targetAdj := inferInstance
      targetRotation := D.treeData.targetRotation
      deletionReach := by
        simpa [K] using D.treeData.targetRotation_reachable
      targetEdgeCard := by
        simpa [K] using D.treeData.target_edgeCard
      targetFaceCard := D.targetFaceCard }

/-- The two-chord formulation requires a suitable spanning tree and the face bound
for the inherited rotation. -/
def InterlacedHostPathTwoChordCorePrinciple : Prop :=
  ∀ {W : Type u}
      [Fintype W] [DecidableEq W]
      {H : SimpleGraph W} [DecidableRel H.Adj]
      (R : RotationSystem H)
      (x : W) (hdeg : H.degree x = 5)
      (P : InterlacedHostPathPairData
        (cyclicFiveNeighborsOfDegreeEqFive R x hdeg)),
    H.Preconnected →
      Nonempty (InterlacedHostPathTwoChordCoreData R x hdeg P)

/-- The two-chord condition implies the Euler reduction. -/
theorem interlacedHostPathEulerReduction_of_twoChordCore
    (hCore : InterlacedHostPathTwoChordCorePrinciple.{u}) :
    InterlacedHostPathEulerReductionPrinciple.{u} := by
  intro W instFW instDW H instAdj R x hdeg P hconn
  obtain ⟨D⟩ :=
    hCore (W := W) (H := H) R x hdeg P hconn
  exact ⟨D.toEulerReductionData⟩

end CyclicFiveNeighbors

/-! ### Five-colorability from the two-chord bound -/

/-- Reduction of five-colorability to the two-chord condition. -/
theorem componentwisePlane_fiveColorable_of_singleEdgeDeletion_and_twoChordCore
    (hSingle :
      FiveColorFiniteSubgraph.SingleEdgeDeletionComponentwisePrinciple.{u})
    (hCore :
      CyclicFiveNeighbors.InterlacedHostPathTwoChordCorePrinciple.{u})
    {V : Type u}
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : ComponentwisePlane G) :
    FiveColorable G := by
  exact
    componentwisePlane_fiveColorable_of_singleEdgeDeletion_and_eulerReduction
      hSingle
      (CyclicFiveNeighbors.interlacedHostPathEulerReduction_of_twoChordCore
        hCore)
      hG

end FiveColor
end GraphFormalization
/-!
## Finding a spanning tree that avoids the two spokes

Delete the two distinguished spokes while preserving connectivity, then choose a
spanning tree of the resulting graph.
-/

namespace GraphFormalization

universe u

open SimpleGraph

namespace FiveColor
namespace CyclicFiveNeighbors

variable {W : Type u} {H : SimpleGraph W}

/-! ### Face cardinality at most one is a single-orbit statement -/

/-- A finite rotation system has at most one face exactly when all of its darts
belong to one face-permutation orbit. -/
theorem natCard_face_le_one_iff_all_sameCycle
    [Fintype W] [DecidableEq W]
    {K : SimpleGraph W} [DecidableRel K.Adj]
    (S : RotationSystem K) :
    Nat.card S.Face ≤ 1 ↔
      ∀ q r : K.Dart, S.facePerm.SameCycle q r := by
  classical

  letI : Fintype S.Face :=
    RotationSystem.faceFintype S

  rw [Finite.card_le_one_iff_subsingleton]

  constructor
  · intro hSub q r
    have hFace :
        S.faceOfDart q = S.faceOfDart r :=
      @Subsingleton.elim S.Face hSub
        (S.faceOfDart q) (S.faceOfDart r)
    exact Quotient.exact hFace

  · intro hOrbit
    exact
      { allEq := by
          intro f g
          revert g
          refine Quotient.inductionOn f ?_
          intro q g
          refine Quotient.inductionOn g ?_
          intro r
          exact Quotient.sound (hOrbit q r) }

/-! ### Edge-avoidance facts for the two return paths -/

namespace InterlacedHostPathPairData

variable {R : RotationSystem H} {x : W}

/-- If a walk avoids the centre as a vertex, then it avoids every edge joining
the centre to a cyclic neighbour. -/
theorem centerSpoke_not_mem_walk_edges_of_center_not_mem_support
    (O : CyclicFiveNeighbors R x)
    {a b : W}
    (p : H.Walk a b)
    (hx : x ∉ p.support)
    (i : Fin 5) :
    s(x, (O.order i).1) ∉ p.edges := by
  intro hedge
  apply hx
  rw [SimpleGraph.Walk.mem_support_iff_exists_mem_edges]
  exact
    Or.inr
      ⟨s(x, (O.order i).1), hedge, by simp⟩

/-- Distinct cyclic positions give distinct centre spokes even when the second
spoke is written with the opposite orientation. -/
theorem centerSpoke_edge_ne_reverse_of_ne
    (O : CyclicFiveNeighbors R x)
    {i j : Fin 5}
    (hij : i ≠ j) :
    s(x, (O.order i).1) ≠
      s((O.order j).1, x) := by
  intro hedge

  have hcases :
      (x = (O.order j).1 ∧
          (O.order i).1 = x) ∨
        (O.order i).1 = (O.order j).1 := by
    simpa using hedge

  rcases hcases with hincident | hval

  · exact (O.order j).2.ne hincident.1

  · apply hij
    apply O.order.injective
    apply Subtype.ext
    exact hval

/-- The first distinguished spoke is absent from the return path belonging to
the second alternating pair. -/
theorem spoke_zero_not_mem_return13Path_edges
    (O : CyclicFiveNeighbors R x)
    (P : InterlacedHostPathPairData O) :
    s(x, (O.order 0).1) ∉
      ((P.return13Path O :
          H.Path (O.order 1).1 x) :
        H.Walk (O.order 1).1 x).edges := by
  simp [
    return13Path,
    centerSpoke_not_mem_walk_edges_of_center_not_mem_support
      O P.path13 P.center_not_mem_path13 0,
    centerSpoke_edge_ne_reverse_of_ne
      O (i := 0) (j := 3) (by decide)
  ]

/-- Symmetrically, the second distinguished spoke is absent from the return
path belonging to the first alternating pair. -/
theorem spoke_one_not_mem_return02Path_edges
    (O : CyclicFiveNeighbors R x)
    (P : InterlacedHostPathPairData O) :
    s(x, (O.order 1).1) ∉
      ((P.return02Path O :
          H.Path (O.order 0).1 x) :
        H.Walk (O.order 0).1 x).edges := by
  simp [
    return02Path,
    centerSpoke_not_mem_walk_edges_of_center_not_mem_support
      O P.path02 P.center_not_mem_path02 1,
    centerSpoke_edge_ne_reverse_of_ne
      O (i := 1) (j := 2) (by decide)
  ]

/-! ### Successive deletion of the two spokes preserves connectedness -/

/-- The spoke at cyclic position `0` is not a bridge: the reverse of
`return02Path` is an alternative route from the centre to that neighbour. -/
theorem not_isBridge_centerSpoke_zero
    [Fintype W] [DecidableEq W] [DecidableRel H.Adj]
    (O : CyclicFiveNeighbors R x)
    (P : InterlacedHostPathPairData O) :
    ¬ H.IsBridge s(x, (O.order 0).1) := by
  intro hBridge

  have hNotReach :
      ¬ (H.deleteEdges
          ({s(x, (O.order 0).1)} : Set (Sym2 W))).Reachable
          x (O.order 0).1 := by
    exact
      (SimpleGraph.isBridge_iff.mp hBridge).2

  apply hNotReach

  let p :
      H.Walk x (O.order 0).1 :=
    ((P.return02Path O :
        H.Path (O.order 0).1 x) :
      H.Walk (O.order 0).1 x).reverse

  have hpAvoid :
      s(x, (O.order 0).1) ∉ p.edges := by
    simpa [p] using
      P.first_spoke_not_mem_return02Path_edges O

  exact
    ⟨p.toDeleteEdge
      s(x, (O.order 0).1)
      hpAvoid⟩

/-- After deleting the position-`0` spoke, the position-`1` spoke is still not
a bridge. The reverse of `return13Path` avoids both deleted spokes. -/
theorem not_isBridge_centerSpoke_one_after_zero_deletion
    [Fintype W] [DecidableEq W] [DecidableRel H.Adj]
    (O : CyclicFiveNeighbors R x)
    (P : InterlacedHostPathPairData O) :
    ¬
      (H.deleteEdges
        ({s(x, (O.order 0).1)} : Set (Sym2 W))).IsBridge
        s(x, (O.order 1).1) := by
  intro hBridge

  have hNotReach :
      ¬
        ((H.deleteEdges
            ({s(x, (O.order 0).1)} : Set (Sym2 W))).deleteEdges
          ({s(x, (O.order 1).1)} : Set (Sym2 W))).Reachable
          x (O.order 1).1 := by
    exact
      (SimpleGraph.isBridge_iff.mp hBridge).2

  apply hNotReach

  let p :
      H.Walk x (O.order 1).1 :=
    ((P.return13Path O :
        H.Path (O.order 1).1 x) :
      H.Walk (O.order 1).1 x).reverse

  have hpAvoidZero :
      s(x, (O.order 0).1) ∉ p.edges := by
    simpa [p] using
      P.spoke_zero_not_mem_return13Path_edges O

  have hpAvoidOne :
      s(x, (O.order 1).1) ∉ p.edges := by
    simpa [p] using
      P.first_spoke_not_mem_return13Path_edges O

  rw [SimpleGraph.deleteEdges_deleteEdges]

  refine
    ⟨p.toDeleteEdges
      (({s(x, (O.order 0).1)} : Set (Sym2 W)) ∪
        ({s(x, (O.order 1).1)} : Set (Sym2 W)))
      ?_⟩

  intro e he hDeleted

  simp only [
    Set.mem_union,
    Set.mem_singleton_iff
  ] at hDeleted

  rcases hDeleted with hZero | hOne

  · subst e
    exact hpAvoidZero he

  · subst e
    exact hpAvoidOne he



/-- Deleting the two distinguished centre spokes leaves a connected spanning
subgraph. -/
theorem connected_after_deleting_first_two_centerSpokes
    [Fintype W] [DecidableEq W] [DecidableRel H.Adj]
    (O : CyclicFiveNeighbors R x)
    (P : InterlacedHostPathPairData O)
    (hconn : H.Preconnected) :
    ((H.deleteEdges
        ({s(x, (O.order 0).1)} : Set (Sym2 W))).deleteEdges
      ({s(x, (O.order 1).1)} : Set (Sym2 W))).Connected := by
  have hHostConnected : H.Connected :=
    { preconnected := hconn
      nonempty := ⟨x⟩ }

  have hAfterZero :
      (H.deleteEdges
        ({s(x, (O.order 0).1)} : Set (Sym2 W))).Connected :=
    hHostConnected.connected_delete_edge_of_not_isBridge
      (P.not_isBridge_centerSpoke_zero O)

  exact
    hAfterZero.connected_delete_edge_of_not_isBridge
      (P.not_isBridge_centerSpoke_one_after_zero_deletion O)

end InterlacedHostPathPairData

/-! ### Existence of the spanning tree avoiding both chords -/

/-- The spanning-tree part of the two-chord reduction follows from the two
alternative return paths and mathlib's theorem that every connected graph has
a spanning tree. -/
theorem exists_interlacedHostPathTwoChordTreeData
    [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (R : RotationSystem H)
    (x : W)
    (hdeg : H.degree x = 5)
    (P : InterlacedHostPathPairData
      (cyclicFiveNeighborsOfDegreeEqFive R x hdeg))
    (hconn : H.Preconnected) :
    Nonempty
      (InterlacedHostPathTwoChordTreeData R x hdeg P) := by
  classical

  let O : CyclicFiveNeighbors R x :=
    cyclicFiveNeighborsOfDegreeEqFive R x hdeg

  let H₀ : SimpleGraph W :=
    H.deleteEdges
      ({s(x, (O.order 0).1)} : Set (Sym2 W))

  let H₀₁ : SimpleGraph W :=
    H₀.deleteEdges
      ({s(x, (O.order 1).1)} : Set (Sym2 W))

  have hConnected : H₀₁.Connected := by
    simpa [H₀, H₀₁, O] using
      P.connected_after_deleting_first_two_centerSpokes
        O hconn

  obtain ⟨T, hTle, hTree⟩ :=
    hConnected.exists_isTree_le

  have hH₀₁_le_H₀ : H₀₁ ≤ H₀ := by
    dsimp [H₀₁]
    exact
      SimpleGraph.deleteEdges_le
        ({s(x, (O.order 1).1)} : Set (Sym2 W))

  have hH₀_le_H : H₀ ≤ H := by
    dsimp [H₀]
    exact
      SimpleGraph.deleteEdges_le
        ({s(x, (O.order 0).1)} : Set (Sym2 W))

  have hTleH : T ≤ H :=
    hTle.trans (hH₀₁_le_H₀.trans hH₀_le_H)

  have hTnotZero :
      ¬ T.Adj x (O.order 0).1 := by
    intro hAdj
    have hFinalAdj : H₀₁.Adj x (O.order 0).1 :=
      hTle hAdj

    have hFirstAdj : H₀.Adj x (O.order 0).1 := by
      exact
        (SimpleGraph.deleteEdges_adj.mp hFinalAdj).1

    have hAvoid :
        s(x, (O.order 0).1) ∉
          ({s(x, (O.order 0).1)} : Set (Sym2 W)) :=
      (SimpleGraph.deleteEdges_adj.mp hFirstAdj).2

    exact hAvoid (by simp)

  have hTnotOne :
      ¬ T.Adj x (O.order 1).1 := by
    intro hAdj
    have hFinalAdj : H₀₁.Adj x (O.order 1).1 :=
      hTle hAdj

    have hAvoid :
        s(x, (O.order 1).1) ∉
          ({s(x, (O.order 1).1)} : Set (Sym2 W)) :=
      (SimpleGraph.deleteEdges_adj.mp hFinalAdj).2

    exact hAvoid (by simp)

  refine
    ⟨{
      spanningTree := T
      spanningTreeAdj := Classical.decRel _
      spanningTree_le := hTleH
      spanningTree_isTree := hTree
      spoke0_not_mem := ?_
      spoke1_not_mem := ?_
    }⟩

  · simpa [O] using hTnotZero

  · simpa [O] using hTnotOne

/-- Existence of the tree in the two-chord construction. -/
def InterlacedHostPathTwoChordTreePrinciple : Prop :=
  ∀ {W : Type u}
      [Fintype W] [DecidableEq W]
      {H : SimpleGraph W} [DecidableRel H.Adj]
      (R : RotationSystem H)
      (x : W) (hdeg : H.degree x = 5)
      (P : InterlacedHostPathPairData
        (cyclicFiveNeighborsOfDegreeEqFive R x hdeg)),
    H.Preconnected →
      Nonempty (InterlacedHostPathTwoChordTreeData R x hdeg P)

/-- The two-chord spanning-tree principle requires no additional geometric
assumption. -/
theorem interlacedHostPathTwoChordTreePrinciple :
    InterlacedHostPathTwoChordTreePrinciple.{u} := by
  intro W instFW instDW H instAdj R x hdeg P hconn
  exact
    exists_interlacedHostPathTwoChordTreeData
      R x hdeg P hconn

/-! ### The face count as an orbit condition -/

/-- The inherited rotation on the chosen tree with both chords restored has one face
orbit. -/
def InterlacedHostPathTwoChordSingleFaceOrbitPrinciple : Prop :=
  ∀ {W : Type u}
      [Fintype W] [DecidableEq W]
      {H : SimpleGraph W} [DecidableRel H.Adj]
      (R : RotationSystem H)
      (x : W) (hdeg : H.degree x = 5)
      (P : InterlacedHostPathPairData
        (cyclicFiveNeighborsOfDegreeEqFive R x hdeg)),
    H.Preconnected →
      ∃ D : InterlacedHostPathTwoChordTreeData R x hdeg P,
        ∀ q r : D.targetGraph.Dart,
          D.targetRotation.facePerm.SameCycle q r

/-- The single-face orbit theorem supplies the complete two-chord core. -/
theorem interlacedHostPathTwoChordCore_of_singleFaceOrbit
    (hOrbit :
      InterlacedHostPathTwoChordSingleFaceOrbitPrinciple.{u}) :
    InterlacedHostPathTwoChordCorePrinciple.{u} := by
  intro W instFW instDW H instAdj R x hdeg P hconn

  obtain ⟨D, hD⟩ :=
    hOrbit (W := W) (H := H)
      R x hdeg P hconn

  letI : DecidableRel D.targetGraph.Adj :=
    Classical.decRel _

  refine
    ⟨{
      treeData := D
      targetFaceCard := ?_
    }⟩

  exact
    (natCard_face_le_one_iff_all_sameCycle
      D.targetRotation).2 hD

end CyclicFiveNeighbors

/-! ### Five-colorability from a single face orbit -/

/-- After deleting the two spokes, the Euler argument requires only the
single-orbit theorem for the two-chord rotation.  The spanning tree, deletion
chain, target edge count, and quotient-cardinality conversion are all proved
internally. -/
theorem componentwisePlane_fiveColorable_of_singleEdgeDeletion_and_singleFaceOrbit
    (hSingle :
      FiveColorFiniteSubgraph.SingleEdgeDeletionComponentwisePrinciple.{u})
    (hOrbit :
      CyclicFiveNeighbors.InterlacedHostPathTwoChordSingleFaceOrbitPrinciple.{u})
    {V : Type u}
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : ComponentwisePlane G) :
    FiveColorable G := by
  exact
    componentwisePlane_fiveColorable_of_singleEdgeDeletion_and_twoChordCore
      hSingle
      (CyclicFiveNeighbors.interlacedHostPathTwoChordCore_of_singleFaceOrbit
        hOrbit)
      hG

end FiveColor
end GraphFormalization

/-!
## Component rotations and primal trees after bridge deletion

Restrict the rotation to each connected component. On both sides of a deleted bridge,
the surviving primal edges form a spanning tree.
-/

namespace GraphFormalization

universe u

open SimpleGraph

namespace FiveColor
namespace OneEdgeTreeCotree

open OneEdgeRotation

variable {V : Type u}
variable {H : SimpleGraph V}

/-! ### Restricting a rotation system to one connected component -/

/-- Ambient darts whose first endpoint belongs to the chosen component. -/
abbrev ComponentHostDart
    (H : SimpleGraph V)
    (c : H.ConnectedComponent) : Type u :=
  {q : H.Dart // q.fst ∈ c.supp}

/-- Darts of a connected-component graph are exactly ambient darts based in
that component. -/
def componentDartEquiv
    (c : H.ConnectedComponent) :
    c.toSimpleGraph.Dart ≃ ComponentHostDart H c where
  toFun q := by
    have hadjH :
        H.Adj (q.fst : V) (q.snd : V) := c.toSimpleGraph_hom.map_adj q.adj

    let qH : H.Dart :=
      ⟨((q.fst : V), (q.snd : V)), hadjH⟩

    refine ⟨qH, ?_⟩

    change (q.fst : V) ∈ c
    exact q.fst.property

  invFun q := by
    have hfst :
        q.1.fst ∈ c := by
      change q.1.fst ∈ c.supp
      exact q.2

    have hsndSupp :
        q.1.snd ∈ c.supp :=
      c.mem_supp_of_adj_mem_supp
        q.2 q.1.adj

    have hsnd :
        q.1.snd ∈ c := by
      change q.1.snd ∈ c.supp
      exact hsndSupp

    refine
      ⟨(⟨q.1.fst, hfst⟩,
         ⟨q.1.snd, hsnd⟩), ?_⟩

    exact
      (c.toSimpleGraph_adj hfst hsnd).2
        q.1.adj

  left_inv q := by
    apply SimpleGraph.Dart.toProd_injective
    rfl

  right_inv q := by
    apply Subtype.ext
    apply SimpleGraph.Dart.toProd_injective
    rfl

@[simp]
theorem componentDartEquiv_fst
    (c : H.ConnectedComponent)
    (q : c.toSimpleGraph.Dart) :
    (componentDartEquiv c q).1.fst = (q.fst : V) :=
  rfl

@[simp]
theorem componentDartEquiv_snd
    (c : H.ConnectedComponent)
    (q : c.toSimpleGraph.Dart) :
    (componentDartEquiv c q).1.snd = (q.snd : V) :=
  rfl

@[simp]
theorem componentDartEquiv_symm_val
    (c : H.ConnectedComponent)
    (q : c.toSimpleGraph.Dart) :
    (componentDartEquiv c q.symm).1 =
      (componentDartEquiv c q).1.symm := by
  apply SimpleGraph.Dart.toProd_injective
  rfl

/-- The ambient vertex rotation preserves the component-dart subtype. -/
def componentHostRotation
    (R : RotationSystem H)
    (c : H.ConnectedComponent) :
    Equiv.Perm (ComponentHostDart H c) :=
  R.rotation.subtypePerm (fun q => by
    rw [R.rotation_fst])

@[simp]
theorem componentHostRotation_val
    (R : RotationSystem H)
    (c : H.ConnectedComponent)
    (q : ComponentHostDart H c) :
    (componentHostRotation R c q).1 = R.rotation q.1 :=
  rfl

/-- Transport the restricted ambient rotation to the component dart type. -/
def componentRotationPerm
    (R : RotationSystem H)
    (c : H.ConnectedComponent) :
    Equiv.Perm c.toSimpleGraph.Dart :=
  transportPermLocal
    (componentDartEquiv c).symm
    (componentHostRotation R c)

@[simp]
theorem componentDartEquiv_componentRotationPerm
    (R : RotationSystem H)
    (c : H.ConnectedComponent)
    (q : c.toSimpleGraph.Dart) :
    componentDartEquiv c (componentRotationPerm R c q) =
      componentHostRotation R c (componentDartEquiv c q) := by
  change
    componentDartEquiv c
        ((componentDartEquiv c).symm
          (componentHostRotation R c (componentDartEquiv c q))) = _
  simp

/-- Same-cycle transport for the component vertex rotation. -/
theorem componentRotationPerm_sameCycle_iff
    (R : RotationSystem H)
    (c : H.ConnectedComponent)
    (q r : c.toSimpleGraph.Dart) :
    (componentRotationPerm R c).SameCycle q r ↔
      R.rotation.SameCycle
        (componentDartEquiv c q).1
        (componentDartEquiv c r).1 := by
  let E := componentDartEquiv c
  let p := componentHostRotation R c

  calc
    (componentRotationPerm R c).SameCycle q r ↔
        p.SameCycle (E q) (E r) := by
      have h :=
        sameCycle_transportPermLocal
          E.symm p (E q) (E r)
      simpa [componentRotationPerm, E, p] using h

    _ ↔
        R.rotation.SameCycle
          (E q).1 (E r).1 := by
      dsimp only [p, componentHostRotation]
      rw [Equiv.Perm.sameCycle_subtypePerm]

/-- Canonical rotation system on a connected-component graph. -/
noncomputable def componentRotationSystem
    (R : RotationSystem H)
    (c : H.ConnectedComponent) :
    RotationSystem c.toSimpleGraph where
  rotation := componentRotationPerm R c

  sameCycle_iff_fst_eq := by
    intro q r
    rw [componentRotationPerm_sameCycle_iff]
    rw [R.sameCycle_iff_fst_eq]
    constructor
    · intro h
      exact Subtype.ext h
    · intro h
      exact congrArg Subtype.val h

@[simp]
theorem componentRotationSystem_rotation
    (R : RotationSystem H)
    (c : H.ConnectedComponent) :
    (componentRotationSystem R c).rotation =
      componentRotationPerm R c :=
  rfl

/-- A face-permutation step crosses the edge carried by the input dart. -/
theorem facePerm_step_reachable
    (R : RotationSystem H)
    (q : H.Dart) :
    H.Reachable q.fst (R.facePerm q).fst := by
  have hfst : (R.facePerm q).fst = q.snd := by
    rw [R.facePerm_apply]
    rw [R.rotation_fst]
    rfl
  rw [hfst]
  exact q.adj.reachable

/-- One ambient face step preserves membership in a connected component. -/
theorem componentHostFaceInvariant
    (R : RotationSystem H)
    (c : H.ConnectedComponent)
    (q : H.Dart) :
    (R.facePerm q).fst ∈ c.supp ↔ q.fst ∈ c.supp := by
  have hfst : (R.facePerm q).fst = q.snd := by
    rw [R.facePerm_apply]
    rw [R.rotation_fst]
    rfl

  rw [hfst]
  exact (c.mem_supp_congr_adj q.adj).symm

/-- Ambient face permutation restricted to darts in one component. -/
def componentHostFacePerm
    (R : RotationSystem H)
    (c : H.ConnectedComponent) :
    Equiv.Perm (ComponentHostDart H c) :=
  R.facePerm.subtypePerm (componentHostFaceInvariant R c)

@[simp]
theorem componentHostFacePerm_val
    (R : RotationSystem H)
    (c : H.ConnectedComponent)
    (q : ComponentHostDart H c) :
    (componentHostFacePerm R c q).1 = R.facePerm q.1 :=
  rfl

/-- The face permutation induced by the component rotation is the restriction
of the ambient face permutation. -/
@[simp]
theorem componentDartEquiv_facePerm
    (R : RotationSystem H)
    (c : H.ConnectedComponent)
    (q : c.toSimpleGraph.Dart) :
    componentDartEquiv c
        ((componentRotationSystem R c).facePerm q) =
      componentHostFacePerm R c (componentDartEquiv c q) := by
  change
    componentDartEquiv c (componentRotationPerm R c q.symm) = _
  rw [componentDartEquiv_componentRotationPerm]
  apply Subtype.ext
  change
    R.rotation (componentDartEquiv c q.symm).1 =
      R.facePerm (componentDartEquiv c q).1
  rw [componentDartEquiv_symm_val]
  rfl

/-- Exact same-cycle comparison between component faces and ambient faces. -/
theorem componentFacePerm_sameCycle_iff
    (R : RotationSystem H)
    (c : H.ConnectedComponent)
    (q r : c.toSimpleGraph.Dart) :
    (componentRotationSystem R c).facePerm.SameCycle q r ↔
      R.facePerm.SameCycle
        (componentDartEquiv c q).1
        (componentDartEquiv c r).1 := by
  let E := componentDartEquiv c
  let p := componentHostFacePerm R c

  have hperm :
      (componentRotationSystem R c).facePerm =
        transportPermLocal E.symm p := by
    apply Equiv.ext
    intro q
    apply E.injective
    change
      E ((componentRotationSystem R c).facePerm q) =
        p (E q)
    simpa [E, p] using componentDartEquiv_facePerm R c q

  rw [hperm]

  calc
    (transportPermLocal E.symm p).SameCycle q r ↔
        p.SameCycle (E q) (E r) := by
      have h :=
        sameCycle_transportPermLocal
          E.symm p (E q) (E r)
      simpa using h

    _ ↔
        R.facePerm.SameCycle
          (E q).1 (E r).1 := by
      change
        (R.facePerm.subtypePerm
          (componentHostFaceInvariant R c)).SameCycle
            (E q) (E r) ↔
          R.facePerm.SameCycle
            (E q).1 (E r).1
      exact Equiv.Perm.sameCycle_subtypePerm

/-- Ambient faces containing a dart based in the selected component. -/
abbrev FacesMeetingComponent
    (R : RotationSystem H)
    (c : H.ConnectedComponent) : Type u :=
  {f : R.Face //
    ∃ q : H.Dart,
      q.fst ∈ c.supp ∧ R.faceOfDart q = f}

/-- Ambient face represented by a component dart. -/
def componentDartAmbientFace
    (R : RotationSystem H)
    (c : H.ConnectedComponent)
    (q : c.toSimpleGraph.Dart) :
    FacesMeetingComponent R c :=
  ⟨R.faceOfDart (componentDartEquiv c q).1,
    ⟨(componentDartEquiv c q).1,
      (componentDartEquiv c q).2,
      rfl⟩⟩

/-- The ambient-face map is constant on component face cycles. -/
theorem componentDartAmbientFace_eq_of_sameCycle
    (R : RotationSystem H)
    (c : H.ConnectedComponent)
    {q r : c.toSimpleGraph.Dart}
    (hqr :
      (componentRotationSystem R c).facePerm.SameCycle q r) :
    componentDartAmbientFace R c q =
      componentDartAmbientFace R c r := by
  apply Subtype.ext
  exact Quotient.sound
    ((componentFacePerm_sameCycle_iff R c q r).1 hqr)

/-- Map a component face to the ambient face containing it. -/
noncomputable def componentFaceToAmbient
    (R : RotationSystem H)
    (c : H.ConnectedComponent) :
    (componentRotationSystem R c).Face →
      FacesMeetingComponent R c :=
  Quotient.lift
    (componentDartAmbientFace R c)
    (by
      intro q r hqr
      exact componentDartAmbientFace_eq_of_sameCycle R c hqr)

@[simp]
theorem componentFaceToAmbient_faceOfDart
    (R : RotationSystem H)
    (c : H.ConnectedComponent)
    (q : c.toSimpleGraph.Dart) :
    componentFaceToAmbient R c
        ((componentRotationSystem R c).faceOfDart q) =
      componentDartAmbientFace R c q :=
  rfl

/-- Choose an ambient representative of a face known to meet the component. -/
noncomputable def ambientFaceComponentRepresentative
    (R : RotationSystem H)
    (c : H.ConnectedComponent)
    (f : FacesMeetingComponent R c) :
    ComponentHostDart H c :=
  ⟨Classical.choose f.2,
    (Classical.choose_spec f.2).1⟩

@[simp]
theorem ambientFaceComponentRepresentative_face
    (R : RotationSystem H)
    (c : H.ConnectedComponent)
    (f : FacesMeetingComponent R c) :
    R.faceOfDart (ambientFaceComponentRepresentative R c f).1 = f.1 :=
  (Classical.choose_spec f.2).2

/-- Map an ambient face meeting the component back to the component face of a
chosen representative dart. -/
noncomputable def ambientFaceToComponent
    (R : RotationSystem H)
    (c : H.ConnectedComponent) :
    FacesMeetingComponent R c →
      (componentRotationSystem R c).Face :=
  fun f =>
    (componentRotationSystem R c).faceOfDart
      ((componentDartEquiv c).symm
        (ambientFaceComponentRepresentative R c f))

/-- The chosen-representative map is a left inverse. -/
theorem ambientFaceToComponent_componentFaceToAmbient
    (R : RotationSystem H)
    (c : H.ConnectedComponent)
    (f : (componentRotationSystem R c).Face) :
    ambientFaceToComponent R c
        (componentFaceToAmbient R c f) = f := by
  refine Quotient.inductionOn f ?_
  intro q

  apply Quotient.sound
  apply (componentFacePerm_sameCycle_iff R c _ _).2

  have hface :
      R.faceOfDart
          (ambientFaceComponentRepresentative R c
            (componentDartAmbientFace R c q)).1 =
        R.faceOfDart (componentDartEquiv c q).1 := by
    simp [componentDartAmbientFace]

  simpa using (Quotient.exact hface)

/-- The chosen-representative map is a right inverse. -/
theorem componentFaceToAmbient_ambientFaceToComponent
    (R : RotationSystem H)
    (c : H.ConnectedComponent)
    (f : FacesMeetingComponent R c) :
    componentFaceToAmbient R c
        (ambientFaceToComponent R c f) = f := by
  apply Subtype.ext
  change
    R.faceOfDart
        (componentDartEquiv c
          ((componentDartEquiv c).symm
            (ambientFaceComponentRepresentative R c f))).1 =
      f.1
  rw [(componentDartEquiv c).apply_symm_apply]
  exact ambientFaceComponentRepresentative_face R c f

/-- Component faces are canonically the ambient faces meeting that component. -/
noncomputable def componentFaceEquivAmbientSubtype
    (R : RotationSystem H)
    (c : H.ConnectedComponent) :
    (componentRotationSystem R c).Face ≃
      FacesMeetingComponent R c where
  toFun := componentFaceToAmbient R c
  invFun := ambientFaceToComponent R c
  left_inv := ambientFaceToComponent_componentFaceToAmbient R c
  right_inv := componentFaceToAmbient_ambientFaceToComponent R c

@[simp]
theorem componentFaceEquivAmbientSubtype_faceOfDart
    (R : RotationSystem H)
    (c : H.ConnectedComponent)
    (q : c.toSimpleGraph.Dart) :
    componentFaceEquivAmbientSubtype R c
        ((componentRotationSystem R c).faceOfDart q) =
      componentDartAmbientFace R c q :=
  rfl

/-! ### Canonical primal trees on the two sides of a deleted bridge -/

variable {G : SimpleGraph V}

/-- A walk in the surviving old primal forest, starting in one deleted-host
component, can be lifted to the induced forest on that component. -/
theorem exists_deletedComponentPrimalForest_walk
    [DecidableEq V]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (c : (DeletedHostGraph G d).ConnectedComponent)
    {a b : V}
    (p : (deletedPrimalForest T d).Walk a b)
    (ha : a ∈ c.supp) :
    ∃ hb : b ∈ c.supp,
      Nonempty
        ((deletedComponentPrimalForest R T d c).Walk
          ⟨a, ha⟩ ⟨b, hb⟩) := by
  induction p with
  | nil =>
      exact
        ⟨ha, ⟨SimpleGraph.Walk.nil⟩⟩

  | @cons a z b haz p ih =>
      have hazDeleted :
          (DeletedHostGraph G d).Adj a z :=
        deletedPrimalForest_le_deletedHost R T d haz

      have hz : z ∈ c.supp :=
        c.mem_supp_of_adj_mem_supp ha hazDeleted

      obtain ⟨hb, ⟨pComponent⟩⟩ := ih hz

      have hazComponent :
          (deletedComponentPrimalForest R T d c).Adj
            ⟨a, ha⟩ ⟨z, hz⟩ := by
        change (deletedPrimalForest T d).Adj a z
        exact haz

      exact
        ⟨hb,
          ⟨SimpleGraph.Walk.cons
            hazComponent
            pComponent⟩⟩

/-- Reachability in the surviving forest restricts to its induced graph on a
component. -/
theorem deletedPrimalForest_reachable_to_component
    [DecidableEq V]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (c : (DeletedHostGraph G d).ConnectedComponent)
    {a b : V}
    (ha : a ∈ c.supp)
    (hb : b ∈ c.supp)
    (hab : (deletedPrimalForest T d).Reachable a b) :
    (deletedComponentPrimalForest R T d c).Reachable
      ⟨a, ha⟩ ⟨b, hb⟩ := by
  rcases hab with ⟨p⟩

  obtain ⟨hb', ⟨pComponent⟩⟩ :=
    exists_deletedComponentPrimalForest_walk
      R T d c p ha

  have hend :
      (⟨b, hb'⟩ : c) = ⟨b, hb⟩ :=
    Subtype.ext rfl

  exact
    ⟨hend ▸ pComponent⟩

/-- In the bridge branch every vertex of the left endpoint component is
reachable from the left endpoint through surviving old primal-tree edges. -/
theorem deletedPrimalForest_reachable_left_of_mem_leftComponent
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (hbridge : G.IsBridge d.edge)
    (v : V)
    (hv : v ∈ (DeletedBridgeLeftComponent G d).supp) :
    (deletedPrimalForest T d).Reachable d.fst v := by
  rcases deletedPrimalForest_reachable_left_or_right R T d v with
      hvLeft | hvRight
  · exact hvLeft

  · exfalso
    apply deletedHost_endpoint_components_ne_of_isBridge d hbridge

    have hleft :
        (DeletedHostGraph G d).connectedComponentMk v =
          DeletedBridgeLeftComponent G d :=
      (SimpleGraph.ConnectedComponent.mem_supp_iff
        (DeletedBridgeLeftComponent G d) v).mp hv

    have hright :
        (DeletedHostGraph G d).connectedComponentMk v =
          DeletedBridgeRightComponent G d :=
      (SimpleGraph.ConnectedComponent.eq).2
        (SimpleGraph.Reachable.mono
          (deletedPrimalForest_le_deletedHost R T d)
          hvRight.symm)

    exact hleft.symm.trans hright

/-- Symmetric right-component form. -/
theorem deletedPrimalForest_reachable_right_of_mem_rightComponent
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (hbridge : G.IsBridge d.edge)
    (v : V)
    (hv : v ∈ (DeletedBridgeRightComponent G d).supp) :
    (deletedPrimalForest T d).Reachable d.snd v := by
  rcases deletedPrimalForest_reachable_left_or_right R T d v with
      hvLeft | hvRight

  · exfalso
    apply deletedHost_endpoint_components_ne_of_isBridge d hbridge

    have hleft :
        (DeletedHostGraph G d).connectedComponentMk v =
          DeletedBridgeLeftComponent G d :=
      (SimpleGraph.ConnectedComponent.eq).2
        (SimpleGraph.Reachable.mono
          (deletedPrimalForest_le_deletedHost R T d)
          hvLeft.symm)

    have hright :
        (DeletedHostGraph G d).connectedComponentMk v =
          DeletedBridgeRightComponent G d :=
      (SimpleGraph.ConnectedComponent.mem_supp_iff
        (DeletedBridgeRightComponent G d) v).mp hv

    exact hleft.symm.trans hright

  · exact hvRight

/-- The restricted surviving old primal forest is already a tree on the left
bridge component. -/
theorem deletedComponentPrimalForest_left_isTree_of_bridge
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (hbridge : G.IsBridge d.edge) :
    (deletedComponentPrimalForest
      R T d (DeletedBridgeLeftComponent G d)).IsTree := by
  let c := DeletedBridgeLeftComponent G d

  refine
    { preconnected := ?_
      nonempty := c.connected_toSimpleGraph.nonempty
      isAcyclic :=
        deletedComponentPrimalForest_isAcyclic R T d c }

  intro a b

  have haAmbient :
      (deletedPrimalForest T d).Reachable d.fst a.1 :=
    deletedPrimalForest_reachable_left_of_mem_leftComponent
      R T d hbridge a.1 a.2

  have hbAmbient :
      (deletedPrimalForest T d).Reachable d.fst b.1 :=
    deletedPrimalForest_reachable_left_of_mem_leftComponent
      R T d hbridge b.1 b.2

  have hroot : d.fst ∈ c.supp := by
    exact
      (SimpleGraph.ConnectedComponent.mem_supp_iff c d.fst).2 rfl

  have haComponent :=
    deletedPrimalForest_reachable_to_component
      R T d c hroot a.2 haAmbient

  have hbComponent :=
    deletedPrimalForest_reachable_to_component
      R T d c hroot b.2 hbAmbient

  exact haComponent.symm.trans hbComponent

/-- The restricted surviving old primal forest is already a tree on the right
bridge component. -/
theorem deletedComponentPrimalForest_right_isTree_of_bridge
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (hbridge : G.IsBridge d.edge) :
    (deletedComponentPrimalForest
      R T d (DeletedBridgeRightComponent G d)).IsTree := by
  let c := DeletedBridgeRightComponent G d

  refine
    { preconnected := ?_
      nonempty := c.connected_toSimpleGraph.nonempty
      isAcyclic :=
        deletedComponentPrimalForest_isAcyclic R T d c }

  intro a b

  have haAmbient :
      (deletedPrimalForest T d).Reachable d.snd a.1 :=
    deletedPrimalForest_reachable_right_of_mem_rightComponent
      R T d hbridge a.1 a.2

  have hbAmbient :
      (deletedPrimalForest T d).Reachable d.snd b.1 :=
    deletedPrimalForest_reachable_right_of_mem_rightComponent
      R T d hbridge b.1 b.2

  have hroot : d.snd ∈ c.supp := by
    exact
      (SimpleGraph.ConnectedComponent.mem_supp_iff c d.snd).2 rfl

  have haComponent :=
    deletedPrimalForest_reachable_to_component
      R T d c hroot a.2 haAmbient

  have hbComponent :=
    deletedPrimalForest_reachable_to_component
      R T d c hroot b.2 hbAmbient

  exact haComponent.symm.trans hbComponent

end OneEdgeTreeCotree
end FiveColor
end GraphFormalization

/-!
## Contracting a tree edge

Identify the endpoints of an edge of a finite tree. The contraction preserves
connectivity and removes one vertex and one edge.
-/

namespace GraphFormalization

universe u

open SimpleGraph

namespace FiveColor
namespace OneEdgeTreeCotree

namespace TreeEdgeContraction

variable {A : Type u}

/-- The vertex type obtained by deleting the representative `a`.  The point
`a` will be identified with a fixed different point `b`. -/
abbrev AwayVertex (a : A) : Type u :=
  {z : A // z ≠ a}

/-- Identify `a` with `b` and leave every other vertex fixed. -/
def mergeAway
    [DecidableEq A]
    (a b : A)
    (hba : b ≠ a) :
    A → AwayVertex a :=
  fun z =>
    if hz : z = a then
      ⟨b, hba⟩
    else
      ⟨z, hz⟩

@[simp]
theorem mergeAway_left
    [DecidableEq A]
    (a b : A)
    (hba : b ≠ a) :
    mergeAway a b hba a = ⟨b, hba⟩ := by
  simp [mergeAway]

@[simp]
theorem mergeAway_of_ne
    [DecidableEq A]
    (a b z : A)
    (hba : b ≠ a)
    (hz : z ≠ a) :
    mergeAway a b hba z = ⟨z, hz⟩ := by
  simp [mergeAway, hz]

@[simp]
theorem mergeAway_right
    [DecidableEq A]
    (a b : A)
    (hba : b ≠ a) :
    mergeAway a b hba b = ⟨b, hba⟩ := mergeAway_of_ne a b b hba hba

/-- The two endpoints selected for contraction have the same image. -/
theorem mergeAway_left_eq_right
    [DecidableEq A]
    (a b : A)
    (hba : b ≠ a) :
    mergeAway a b hba a = mergeAway a b hba b := by
  rw [mergeAway_left, mergeAway_right]

/-- Every surviving vertex has a preimage under the contraction map. -/
theorem mergeAway_surjective
    [DecidableEq A]
    (a b : A)
    (hba : b ≠ a) :
    Function.Surjective (mergeAway a b hba) := by
  intro z
  by_cases hz : (z : A) = b
  · refine ⟨a, ?_⟩
    apply Subtype.ext
    simpa [mergeAway] using hz.symm
  · refine ⟨(z : A), ?_⟩
    apply Subtype.ext
    simp [mergeAway, z.2]

/-- The only nontrivial fibre of the contraction map is `{a,b}`. -/
theorem mergeAway_eq_iff
    [DecidableEq A]
    (a b x y : A)
    (hba : b ≠ a) :
    mergeAway a b hba x = mergeAway a b hba y ↔
      x = y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  constructor
  · intro hxy
    have hval := congrArg Subtype.val hxy
    by_cases hx : x = a
    · subst x
      by_cases hy : y = a
      · exact Or.inl hy.symm
      · right
        left
        refine ⟨rfl, ?_⟩
        simpa [mergeAway, hy] using hval.symm
    · by_cases hy : y = a
      · subst y
        right
        right
        refine ⟨?_, rfl⟩
        simpa [mergeAway, hx] using hval
      · left
        simpa [mergeAway, hx, hy] using hval
  · intro hxy
    rcases hxy with hxy | hxy | hxy
    · subst y
      rfl
    · rcases hxy with ⟨rfl, rfl⟩
      exact mergeAway_left_eq_right x y hba
    · rcases hxy with ⟨rfl, rfl⟩
      exact (mergeAway_left_eq_right y x hba).symm

/-- An edge different from the contracted edge still has two distinct endpoint
images. -/
theorem mergeAway_ne_of_adj_of_edge_ne
    [DecidableEq A]
    {D : SimpleGraph A}
    {a b x y : A}
    (hba : b ≠ a)
    (hxy : D.Adj x y)
    (hedge : s(x, y) ≠ s(a, b)) :
    mergeAway a b hba x ≠ mergeAway a b hba y := by
  intro hEq
  rcases (mergeAway_eq_iff a b x y hba).1 hEq with
      hxyEq | hContract | hContract
  · exact hxy.ne hxyEq
  · rcases hContract with ⟨rfl, rfl⟩
    exact hedge rfl
  · rcases hContract with ⟨rfl, rfl⟩
    exact hedge Sym2.eq_swap

/-- The graph obtained by contracting the tree edge `a-b`. -/
def contractGraph
    [DecidableEq A]
    (D : SimpleGraph A)
    {a b : A}
    (hab : D.Adj a b) :
    SimpleGraph (AwayVertex a) :=
  SimpleGraph.map (mergeAway a b hab.ne') D

/-- The distinguished edge as an element of the old edge subtype. -/
def distinguishedEdge
    {D : SimpleGraph A}
    {a b : A}
    (hab : D.Adj a b) :
    D.edgeSet :=
  ⟨s(a, b), by simpa using hab⟩

/-- Old tree edges other than the edge which is contracted. -/
abbrev SurvivingEdge
    {D : SimpleGraph A}
    {a b : A}
    (hab : D.Adj a b) : Type u :=
  {e : D.edgeSet // e ≠ distinguishedEdge hab}

/-- Underlying unordered pair of a surviving edge is not `s(a,b)`. -/
theorem SurvivingEdge.val_ne_pair
    {D : SimpleGraph A}
    {a b : A}
    (hab : D.Adj a b)
    (e : SurvivingEdge hab) :
    (e.1 : Sym2 A) ≠ s(a, b) := by
  intro heq
  apply e.2
  apply Subtype.ext
  exact heq

/-- Map a surviving edge to the corresponding edge of the contracted graph. -/
noncomputable def contractEdgeMap
    [DecidableEq A]
    {D : SimpleGraph A}
    {a b : A}
    (hab : D.Adj a b) :
    SurvivingEdge hab →
      (contractGraph D hab).edgeSet := by
  classical
  intro e

  refine
    ⟨Sym2.map
        (mergeAway a b hab.ne')
        (e.1 : Sym2 A),
      ?_⟩

  have hmem :
      ∀ z : Sym2 A,
        z ∈ D.edgeSet →
        z ≠ s(a, b) →
        Sym2.map
            (mergeAway a b hab.ne') z ∈
          (contractGraph D hab).edgeSet := by
    intro z hzD hzNe
    revert hzD hzNe
    refine Sym2.inductionOn z ?_
    intro x y hxyMem hxyNe

    have hxy : D.Adj x y := by
      simpa using hxyMem

    have hmapNe :
        mergeAway a b hab.ne' x ≠
          mergeAway a b hab.ne' y :=
      mergeAway_ne_of_adj_of_edge_ne
        hab.ne' hxy hxyNe

    have hAdj :
        (contractGraph D hab).Adj
          (mergeAway a b hab.ne' x)
          (mergeAway a b hab.ne' y) := by
      unfold contractGraph
      exact
        (SimpleGraph.map_adj'
          (mergeAway a b hab.ne') D
          (mergeAway a b hab.ne' x)
          (mergeAway a b hab.ne' y)).2
          ⟨hmapNe, x, y, hxy, rfl, rfl⟩

    simpa [Sym2.map_mk] using hAdj

  exact
    hmem
      (e.1 : Sym2 A)
      e.1.2
      (SurvivingEdge.val_ne_pair hab e)

@[simp]
theorem contractEdgeMap_coe
    [DecidableEq A]
    {D : SimpleGraph A}
    {a b : A}
    (hab : D.Adj a b)
    (e : SurvivingEdge hab) :
    (contractEdgeMap hab e : Sym2 (AwayVertex a)) =
      Sym2.map (mergeAway a b hab.ne') (e.1 : Sym2 A) := by
  classical
  rcases e with ⟨⟨e, heD⟩, heNe⟩
  revert heD heNe
  refine Sym2.inductionOn e ?_
  intro x y hxyMem hxyNe
  simp [contractEdgeMap]

/-- Every edge of the contracted graph comes from a surviving old edge. -/
theorem contractEdgeMap_surjective
    [DecidableEq A]
    {D : SimpleGraph A}
    {a b : A}
    (hab : D.Adj a b) :
    Function.Surjective (contractEdgeMap hab) := by
  classical
  intro e
  rcases e with ⟨e, he⟩
  revert he
  refine Sym2.inductionOn e ?_
  intro u v huvMem

  have huv : (contractGraph D hab).Adj u v := by
    simpa using huvMem

  obtain ⟨huvNe, x, y, hxy, hxu, hyv⟩ :=
    (SimpleGraph.map_adj'
      (mergeAway a b hab.ne') D u v).1 huv

  subst u
  subst v

  have hpairNe : s(x, y) ≠ s(a, b) := by
    intro hpair
    rcases (Sym2.eq_iff.mp hpair) with hdirect | hreverse
    · rcases hdirect with ⟨rfl, rfl⟩
      exact huvNe (mergeAway_left_eq_right x y hab.ne')
    · rcases hreverse with ⟨rfl, rfl⟩
      exact huvNe (mergeAway_left_eq_right y x hab.ne').symm

  let eOld : D.edgeSet :=
    ⟨s(x, y), by simpa using hxy⟩

  have eOldNe : eOld ≠ distinguishedEdge hab := by
    intro hEq
    apply hpairNe
    exact congrArg Subtype.val hEq

  let eSurv : SurvivingEdge hab :=
    ⟨eOld, eOldNe⟩

  refine ⟨eSurv, ?_⟩
  apply Subtype.ext
  rw [contractEdgeMap_coe]
  simp [eSurv, eOld]

/-- Reachability is preserved by contraction, with the contracted edge simply
removed from a walk when its two endpoint images coincide. -/
theorem contractGraph_reachable
    [DecidableEq A]
    {D : SimpleGraph A}
    {a b x y : A}
    (hab : D.Adj a b)
    (hxy : D.Reachable x y) :
    (contractGraph D hab).Reachable
      (mergeAway a b hab.ne' x)
      (mergeAway a b hab.ne' y) := by
  rcases hxy with ⟨p⟩
  induction p with
  | nil =>
      exact SimpleGraph.Reachable.refl _

  | @cons x z y hxz p ih =>
      by_cases hm :
          mergeAway a b hab.ne' x =
            mergeAway a b hab.ne' z

      · simpa [hm] using ih

      · have hxzMapped :
            (contractGraph D hab).Adj
              (mergeAway a b hab.ne' x)
              (mergeAway a b hab.ne' z) := by
          unfold contractGraph
          exact
            (SimpleGraph.map_adj'
              (mergeAway a b hab.ne') D
              (mergeAway a b hab.ne' x)
              (mergeAway a b hab.ne' z)).2
              ⟨hm, x, z, hxz, rfl, rfl⟩

        exact hxzMapped.reachable.trans ih

/-- Contracting an edge of a connected graph remains connected. -/
theorem contractGraph_connected
    [DecidableEq A]
    {D : SimpleGraph A}
    {a b : A}
    (hab : D.Adj a b)
    (hD : D.Connected) :
    (contractGraph D hab).Connected := by
  refine
    { preconnected := ?_
      nonempty := ⟨⟨b, hab.ne'⟩⟩ }
  intro u v
  obtain ⟨x, rfl⟩ := mergeAway_surjective a b hab.ne' u
  obtain ⟨y, rfl⟩ := mergeAway_surjective a b hab.ne' v
  exact contractGraph_reachable hab (hD.preconnected x y)

/-- Splitting off one specified element from a finite type. -/
noncomputable def optionAwayEquiv
    [DecidableEq A]
    (a : A) :
    Option (AwayVertex a) ≃ A := by
  classical
  refine
    { toFun := fun z =>
        match z with
        | none => a
        | some x => (x : A)
      invFun := fun x =>
        if hx : x = a then
          none
        else
          some ⟨x, hx⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro z
    cases z with
    | none => simp
    | some x => simp [x.2]
  · intro x
    by_cases hx : x = a
    · simp [hx]
    · simp [hx]

/-- The surviving edge subtype has one fewer element than the old edge
subtype. -/
theorem card_survivingEdge_add_one
    [Fintype A] [DecidableEq A]
    {D : SimpleGraph A}
    {a b : A}
    (hab : D.Adj a b) :
    Nat.card (SurvivingEdge hab) + 1 =
      Nat.card D.edgeSet := by
  classical

  calc
    Nat.card (SurvivingEdge hab) + 1 =
        Nat.card (Option (SurvivingEdge hab)) := by
      exact
        (Finite.card_option
          (α := SurvivingEdge hab)).symm

    _ = Nat.card D.edgeSet := by
      exact
        Nat.card_congr
          (optionAwayEquiv
            (distinguishedEdge hab))

/-- The contracted vertex type has one fewer element than the old vertex type. -/
theorem card_awayVertex_add_one
    [Fintype A] [DecidableEq A]
    (a : A) :
    Nat.card (AwayVertex a) + 1 =
      Nat.card A := by
  classical

  calc
    Nat.card (AwayVertex a) + 1 =
        Nat.card (Option (AwayVertex a)) := by
      exact
        (Finite.card_option
          (α := AwayVertex a)).symm

    _ = Nat.card A := Nat.card_congr (optionAwayEquiv a)

/-- Sharp edge cardinality for the contracted graph of a finite tree. -/
theorem card_contractGraph_edgeSet_add_one
    [Fintype A] [DecidableEq A]
    {D : SimpleGraph A}
    {a b : A}
    (hab : D.Adj a b)
    (hTree : D.IsTree) :
    Nat.card (contractGraph D hab).edgeSet + 1 =
      Nat.card (AwayVertex a) := by
  classical

  have hOldTree :
      Nat.card D.edgeSet + 1 =
        Nat.card A :=
    (SimpleGraph.isTree_iff_connected_and_card.mp
      hTree).2

  have hSurv :
      Nat.card (SurvivingEdge hab) + 1 =
        Nat.card D.edgeSet :=
    card_survivingEdge_add_one hab

  have hVert :
      Nat.card (AwayVertex a) + 1 =
        Nat.card A :=
    card_awayVertex_add_one a

  have hUpper :
      Nat.card (contractGraph D hab).edgeSet ≤
        Nat.card (SurvivingEdge hab) := by
    exact
      Nat.card_le_card_of_surjective
        (contractEdgeMap hab)
        (contractEdgeMap_surjective hab)

  have hConn :
      (contractGraph D hab).Connected :=
    contractGraph_connected hab hTree.connected

  have hLower :
      Nat.card (AwayVertex a) ≤
        Nat.card (contractGraph D hab).edgeSet + 1 :=
    hConn.card_vert_le_card_edgeSet_add_one

  omega

/-- Contracting one edge of a finite tree produces a finite tree. -/
theorem contractGraph_isTree
    [Fintype A] [DecidableEq A]
    {D : SimpleGraph A}
    {a b : A}
    (hab : D.Adj a b)
    (hTree : D.IsTree) :
    (contractGraph D hab).IsTree := by
  classical

  exact
    (SimpleGraph.isTree_iff_connected_and_card).2
      ⟨contractGraph_connected hab hTree.connected,
        card_contractGraph_edgeSet_add_one hab hTree⟩

/-- The edge map is an equivalence after contraction of an edge in a finite
tree. -/
noncomputable def survivingEdgeEquiv
    [Fintype A] [DecidableEq A]
    {D : SimpleGraph A}
    {a b : A}
    (hab : D.Adj a b)
    (hTree : D.IsTree) :
    SurvivingEdge hab ≃
      (contractGraph D hab).edgeSet := by
  classical

  have hOldTree :
      Nat.card D.edgeSet + 1 =
        Nat.card A :=
    (SimpleGraph.isTree_iff_connected_and_card.mp
      hTree).2

  have hSource :
      Nat.card (SurvivingEdge hab) + 1 =
        Nat.card D.edgeSet :=
    card_survivingEdge_add_one hab

  have hVert :
      Nat.card (AwayVertex a) + 1 =
        Nat.card A :=
    card_awayVertex_add_one a

  have hTarget :
      Nat.card (contractGraph D hab).edgeSet + 1 =
        Nat.card (AwayVertex a) :=
    card_contractGraph_edgeSet_add_one hab hTree

  have hCard :
      Nat.card (SurvivingEdge hab) =
        Nat.card (contractGraph D hab).edgeSet := by
    omega

  letI : Fintype (SurvivingEdge hab) :=
    Fintype.ofFinite _

  letI : Fintype (contractGraph D hab).edgeSet :=
    Fintype.ofFinite _

  refine Equiv.ofBijective (contractEdgeMap hab) ?_

  apply
    (Fintype.bijective_iff_surjective_and_card
      (contractEdgeMap hab)).2

  constructor
  · exact contractEdgeMap_surjective hab

  · simpa only [Nat.card_eq_fintype_card] using hCard

end TreeEdgeContraction

end OneEdgeTreeCotree
end FiveColor
end GraphFormalization

/-!
## Contracting the dual tree

The dual edge associated with the deleted host edge joins its two incident faces.
Contracting this edge realizes the identification of those faces.
-/

namespace GraphFormalization

universe u

open SimpleGraph

namespace FiveColor
namespace OneEdgeTreeCotree

open OneEdgeRotation

variable {V : Type u} {G : SimpleGraph V}

/-- In the dual-classified branch, the selected old dual edge is the unordered
pair of the two faces incident with the selected dart. -/
theorem dual_partition_edge_eq_incident_faces
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (td : T.dualTree.edgeSet)
    (hpart :
      T.edgePartition (dartHostEdge d) = Sum.inr td) :
    (td : Sym2 R.Face) =
      s(R.faceOfDart d, R.faceOfDart d.symm) := by
  obtain ⟨q, hqedge, hqfaces⟩ :=
    dual_partition_gives_incident_face_edge R T d td hpart

  rcases (SimpleGraph.dart_edge_eq_iff q d).mp hqedge with
      hqd | hqds
  · subst q
    exact hqfaces
  · subst q
    simpa [Sym2.eq_swap] using hqfaces

/-- The two old incident faces are adjacent in the old dual tree. -/
theorem dualDeletedAdj
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (td : T.dualTree.edgeSet)
    (hpart :
      T.edgePartition (dartHostEdge d) = Sum.inr td) :
    T.dualTree.Adj
      (R.faceOfDart d)
      (R.faceOfDart d.symm) := by
  have hmem :
      s(R.faceOfDart d, R.faceOfDart d.symm) ∈
        T.dualTree.edgeSet := by
    rw [← dual_partition_edge_eq_incident_faces
      R T d td hpart]
    exact td.2
  simpa using hmem

/-- The generic contracted-tree vertex type is definitionally the old-face
subtype already used by the deleted-face equivalence. -/
noncomputable abbrev dualContractedOldFaceTree
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (td : T.dualTree.edgeSet)
    (hpart :
      T.edgePartition (dartHostEdge d) = Sum.inr td) :
    SimpleGraph (OldFaceExceptDeletedLeft R d) := by
  letI : DecidableEq R.Face :=
    Classical.decEq R.Face

  exact
    TreeEdgeContraction.contractGraph
      T.dualTree
      (dualDeletedAdj R T d td hpart)

/-- The contracted old dual graph is a tree. -/
theorem dualContractedOldFaceTree_isTree
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (td : T.dualTree.edgeSet)
    (hpart :
      T.edgePartition (dartHostEdge d) = Sum.inr td) :
    (dualContractedOldFaceTree R T d td hpart).IsTree := by
  letI : DecidableEq R.Face :=
    Classical.decEq R.Face

  change
    (TreeEdgeContraction.contractGraph
      T.dualTree
      (dualDeletedAdj R T d td hpart)).IsTree

  exact
    TreeEdgeContraction.contractGraph_isTree
      (dualDeletedAdj R T d td hpart)
      T.dualTree_isTree

/-- The generic distinguished edge used in the contraction construction is
exactly the old dual edge selected by the certificate. -/
theorem dualDeletedDistinguishedEdge_eq
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (td : T.dualTree.edgeSet)
    (hpart :
      T.edgePartition (dartHostEdge d) = Sum.inr td) :
    TreeEdgeContraction.distinguishedEdge
        (dualDeletedAdj R T d td hpart) = td := by
  apply Subtype.ext
  exact
    (dual_partition_edge_eq_incident_faces
      R T d td hpart).symm

/-- Re-express the old dual-edge complement using the generic contraction
subtype. -/
noncomputable def dualRemainingToContractionSurvivors
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (td : T.dualTree.edgeSet)
    (hpart :
      T.edgePartition (dartHostEdge d) = Sum.inr td) :
    {t : T.dualTree.edgeSet // t ≠ td} ≃
      TreeEdgeContraction.SurvivingEdge
        (dualDeletedAdj R T d td hpart) :=
  Equiv.subtypeEquivRight (fun t => by
    rw [dualDeletedDistinguishedEdge_eq R T d td hpart])

/-- Exact equivalence between the surviving old dual edges and the edges of the
contracted old-face tree. -/
noncomputable def dualRemainingContractedEdgeEquiv
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (td : T.dualTree.edgeSet)
    (hpart :
      T.edgePartition (dartHostEdge d) = Sum.inr td) :
    {t : T.dualTree.edgeSet // t ≠ td} ≃
      (dualContractedOldFaceTree R T d td hpart).edgeSet := by
  letI : DecidableEq R.Face :=
    Classical.decEq R.Face

  change
    {t : T.dualTree.edgeSet // t ≠ td} ≃
      (TreeEdgeContraction.contractGraph
        T.dualTree
        (dualDeletedAdj R T d td hpart)).edgeSet

  exact
    (dualRemainingToContractionSurvivors
        R T d td hpart).trans
      (TreeEdgeContraction.survivingEdgeEquiv
        (dualDeletedAdj R T d td hpart)
        T.dualTree_isTree)

/-- The face equivalence in the orientation needed to transport the contracted
old dual tree to the actual deleted-face type. -/
noncomputable abbrev oldFaceExceptToDeletedFaceEquiv
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (hfaces : R.faceOfDart d.symm ≠ R.faceOfDart d) :
    OldFaceExceptDeletedLeft R d ≃
      (rotationSystemAfterDartDeletion R d).Face :=
  (deletedFaceEquivOldFacesExcept R d hfaces).symm

/-- The actual new dual tree for the dual-classified deletion branch. -/
noncomputable abbrev dualDeletionDualTree
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (td : T.dualTree.edgeSet)
    (hpart :
      T.edgePartition (dartHostEdge d) = Sum.inr td)
    (hfaces : R.faceOfDart d.symm ≠ R.faceOfDart d) :
    SimpleGraph (rotationSystemAfterDartDeletion R d).Face :=
  (dualContractedOldFaceTree R T d td hpart).map
    (oldFaceExceptToDeletedFaceEquiv R d hfaces)

/-- The transported contracted dual graph is a tree on the actual deleted-face
type. -/
theorem dualDeletionDualTree_isTree
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (td : T.dualTree.edgeSet)
    (hpart :
      T.edgePartition (dartHostEdge d) = Sum.inr td)
    (hfaces : R.faceOfDart d.symm ≠ R.faceOfDart d) :
    (dualDeletionDualTree
      R T d td hpart hfaces).IsTree := by
  exact
    (SimpleGraph.Iso.map
      (oldFaceExceptToDeletedFaceEquiv R d hfaces)
      (dualContractedOldFaceTree R T d td hpart)).isTree_iff.mp
        (dualContractedOldFaceTree_isTree
          R T d td hpart)

/-- Exact equivalence from surviving old dual edges to the new actual dual-tree
edge subtype. -/
noncomputable def dualRemainingDeletedFaceEdgeEquiv
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (td : T.dualTree.edgeSet)
    (hpart :
      T.edgePartition (dartHostEdge d) = Sum.inr td)
    (hfaces : R.faceOfDart d.symm ≠ R.faceOfDart d) :
    {t : T.dualTree.edgeSet // t ≠ td} ≃
      (dualDeletionDualTree
        R T d td hpart hfaces).edgeSet :=
  (dualRemainingContractedEdgeEquiv
      R T d td hpart).trans
    ((SimpleGraph.Iso.map
      (oldFaceExceptToDeletedFaceEquiv R d hfaces)
      (dualContractedOldFaceTree R T d td hpart)).mapEdgeSet)

/-- Exact edge partition for the dual-classified deletion branch. -/
noncomputable def dualDeletionEdgePartition
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (td : T.dualTree.edgeSet)
    (hpart :
      T.edgePartition (dartHostEdge d) = Sum.inr td)
    (hfaces : R.faceOfDart d.symm ≠ R.faceOfDart d) :
    (DeletedHostGraph G d).edgeSet ≃
      (T.primalTree.edgeSet ⊕
        (dualDeletionDualTree
          R T d td hpart hfaces).edgeSet) :=
  (dualBranchSurvivingPartition
      R T d td hpart).trans
    (Equiv.sumCongr
      (Equiv.refl T.primalTree.edgeSet)
      (dualRemainingDeletedFaceEdgeEquiv
        R T d td hpart hfaces))

/-- The raw dual-branch partition keeps the old primal edge and its underlying
unordered host pair unchanged. -/
theorem dualBranchSurvivingPartition_primal_value
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (td : T.dualTree.edgeSet)
    (hpart :
      T.edgePartition (dartHostEdge d) = Sum.inr td)
    (e : (DeletedHostGraph G d).edgeSet)
    (t : T.primalTree.edgeSet)
    (heq :
      dualBranchSurvivingPartition R T d td hpart e =
        Sum.inl t) :
    (e : Sym2 V) = (t : Sym2 V) := by
  let E₁ :
      {z : T.primalTree.edgeSet ⊕ T.dualTree.edgeSet //
        z ≠ T.edgePartition (dartHostEdge d)} ≃
      {z : T.primalTree.edgeSet ⊕ T.dualTree.edgeSet //
        z ≠ Sum.inr td} :=
    Equiv.subtypeEquivRight
      (fun z => by rw [hpart])

  let E₂ :
      {z : T.primalTree.edgeSet ⊕ T.dualTree.edgeSet //
        z ≠ Sum.inr td} ≃
      (T.primalTree.edgeSet ⊕
        {t : T.dualTree.edgeSet // t ≠ td}) :=
    sumAwayInrEquiv td

  change
    E₂
        (E₁
          (survivingOldPartition R T d e)) =
      Sum.inl t at heq

  have hPulled :=
    congrArg
      (fun z =>
        (E₁.symm (E₂.symm z)).1)
      heq

  simp only [Equiv.symm_apply_apply] at hPulled

  have hRight :
      (E₁.symm
        (E₂.symm
          (Sum.inl t))).1 =
        (Sum.inl t :
          T.primalTree.edgeSet ⊕
            T.dualTree.edgeSet) := rfl
  rw [hRight] at hPulled

  have hOld :
      T.edgePartition
          ((deletedHostEdgeSetEquiv G d e).1) =
        Sum.inl t := by
    simpa [
      survivingOldPartition,
      equivAwayPoint
    ] using hPulled

  have hval :=
    T.primal_part_preserves_edge
      ((deletedHostEdgeSetEquiv G d e).1)
      t
      hOld

  simpa [deletedHostEdgeSetEquiv] using hval

/-- The raw dual branch records the original dual edge before contraction. -/
theorem dualBranchSurvivingPartition_dual_value
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (td : T.dualTree.edgeSet)
    (hpart :
      T.edgePartition (dartHostEdge d) = Sum.inr td)
    (e : (DeletedHostGraph G d).edgeSet)
    (t : {t : T.dualTree.edgeSet // t ≠ td})
    (heq :
      dualBranchSurvivingPartition R T d td hpart e =
        Sum.inr t) :
    T.edgePartition
        ((deletedHostEdgeSetEquiv G d e).1) =
      Sum.inr t.1 := by
  let E₁ :
      {z : T.primalTree.edgeSet ⊕ T.dualTree.edgeSet //
        z ≠ T.edgePartition (dartHostEdge d)} ≃
      {z : T.primalTree.edgeSet ⊕ T.dualTree.edgeSet //
        z ≠ Sum.inr td} :=
    Equiv.subtypeEquivRight
      (fun z => by rw [hpart])

  let E₂ :
      {z : T.primalTree.edgeSet ⊕ T.dualTree.edgeSet //
        z ≠ Sum.inr td} ≃
      (T.primalTree.edgeSet ⊕
        {t : T.dualTree.edgeSet // t ≠ td}) :=
    sumAwayInrEquiv td

  change
    E₂
        (E₁
          (survivingOldPartition R T d e)) =
      Sum.inr t at heq

  have hPulled :=
    congrArg
      (fun z =>
        (E₁.symm (E₂.symm z)).1)
      heq

  simp only [Equiv.symm_apply_apply] at hPulled

  have hRight :
      (E₁.symm
        (E₂.symm
          (Sum.inr t))).1 =
        (Sum.inr t.1 :
          T.primalTree.edgeSet ⊕
            T.dualTree.edgeSet) := rfl
  rw [hRight] at hPulled

  simpa [
    survivingOldPartition,
    equivAwayPoint
  ] using hPulled

/-- The final dual-deletion partition has the required primal compatibility
field. -/
theorem dualDeletionEdgePartition_primal_value
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (td : T.dualTree.edgeSet)
    (hpart :
      T.edgePartition (dartHostEdge d) = Sum.inr td)
    (hfaces : R.faceOfDart d.symm ≠ R.faceOfDart d)
    (e : (DeletedHostGraph G d).edgeSet)
    (t : T.primalTree.edgeSet)
    (heq :
      dualDeletionEdgePartition
          R T d td hpart hfaces e =
        Sum.inl t) :
    (e : Sym2 V) = (t : Sym2 V) := by
  have hRaw :
      dualBranchSurvivingPartition R T d td hpart e =
        Sum.inl t := by
    have h := congrArg
      (Equiv.sumCongr
        (Equiv.refl T.primalTree.edgeSet)
        (dualRemainingDeletedFaceEdgeEquiv
          R T d td hpart hfaces)).symm
      heq
    simpa [dualDeletionEdgePartition] using h

  exact
    dualBranchSurvivingPartition_primal_value
      R T d td hpart e t hRaw

end OneEdgeTreeCotree
end FiveColor
end GraphFormalization

namespace GraphFormalization

universe u

open SimpleGraph

namespace FiveColor
namespace OneEdgeTreeCotree

open OneEdgeRotation

variable {V : Type u} {G : SimpleGraph V}

/-- The generic edge-contraction map on old faces agrees with the face
normalization already used to describe the merged deleted face. -/
theorem dualMergeAway_eq_normalizeMergedOldFace
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (td : T.dualTree.edgeSet)
    (hpart :
      T.edgePartition (dartHostEdge d) = Sum.inr td)
    (hfaces :
      R.faceOfDart d.symm ≠ R.faceOfDart d) :
    (@TreeEdgeContraction.mergeAway
        R.Face
        (Classical.decEq R.Face)
        (R.faceOfDart d)
        (R.faceOfDart d.symm)
        (dualDeletedAdj R T d td hpart).ne') =
      normalizeMergedOldFace R d hfaces := by
  classical
  funext f

  by_cases hf : f = R.faceOfDart d

  · subst f

    have hMerge :
        (@TreeEdgeContraction.mergeAway
            R.Face
            (Classical.decEq R.Face)
            (R.faceOfDart d)
            (R.faceOfDart d.symm)
            (dualDeletedAdj R T d td hpart).ne')
          (R.faceOfDart d) =
            ⟨R.faceOfDart d.symm,
              (dualDeletedAdj R T d td hpart).ne'⟩ :=
      @TreeEdgeContraction.mergeAway_left
        R.Face
        (Classical.decEq R.Face)
        (R.faceOfDart d)
        (R.faceOfDart d.symm)
        (dualDeletedAdj R T d td hpart).ne'

    rw [hMerge]
    rw [normalizeMergedOldFace_left]

  · have hMerge :
        (@TreeEdgeContraction.mergeAway
            R.Face
            (Classical.decEq R.Face)
            (R.faceOfDart d)
            (R.faceOfDart d.symm)
            (dualDeletedAdj R T d td hpart).ne')
          f =
            ⟨f, hf⟩ :=
      @TreeEdgeContraction.mergeAway_of_ne
        R.Face
        (Classical.decEq R.Face)
        (R.faceOfDart d)
        (R.faceOfDart d.symm)
        f
        (dualDeletedAdj R T d td hpart).ne'
        hf

    rw [hMerge]
    rw [normalizeMergedOldFace_of_ne_left
      R d hfaces f hf]

/-- Concrete value of the surviving-old-dual-edge equivalence before transport
to actual deleted faces. -/
theorem dualRemainingContractedEdgeEquiv_coe
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (td : T.dualTree.edgeSet)
    (hpart :
      T.edgePartition (dartHostEdge d) = Sum.inr td)
    (hfaces : R.faceOfDart d.symm ≠ R.faceOfDart d)
    (t : {t : T.dualTree.edgeSet // t ≠ td}) :
    (dualRemainingContractedEdgeEquiv
        R T d td hpart t :
      Sym2 (OldFaceExceptDeletedLeft R d)) =
      Sym2.map
        (normalizeMergedOldFace R d hfaces)
        (t.1 : Sym2 R.Face) := by
  letI : DecidableEq R.Face :=
    Classical.decEq R.Face

  change
    (TreeEdgeContraction.contractEdgeMap
        (dualDeletedAdj R T d td hpart)
        (dualRemainingToContractionSurvivors
          R T d td hpart t) :
      Sym2 (OldFaceExceptDeletedLeft R d)) =
        Sym2.map
          (normalizeMergedOldFace R d hfaces)
          (t.1 : Sym2 R.Face)

  rw [TreeEdgeContraction.contractEdgeMap_coe]

  change
    Sym2.map
        (@TreeEdgeContraction.mergeAway
          R.Face
          (Classical.decEq R.Face)
          (R.faceOfDart d)
          (R.faceOfDart d.symm)
          (dualDeletedAdj R T d td hpart).ne')
        (t.1 : Sym2 R.Face) =
      Sym2.map
        (normalizeMergedOldFace R d hfaces)
        (t.1 : Sym2 R.Face)

  rw [
    dualMergeAway_eq_normalizeMergedOldFace
      R T d td hpart hfaces
  ]

/-- A deleted face represented by a concrete dart maps to the normalization of
its old ambient face. -/
@[simp]
theorem deletedFaceEquivOldFacesExcept_faceOfDart
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (hfaces : R.faceOfDart d.symm ≠ R.faceOfDart d)
    (q : (DeletedHostGraph G d).Dart) :
    deletedFaceEquivOldFacesExcept R d hfaces
        ((rotationSystemAfterDartDeletion R d).faceOfDart q) =
      normalizeMergedOldFace R d hfaces
        (oldFaceOfDeletedDart R d q) := by
  change
    mergedOldFaceQuotientToExcept R d hfaces
        (Quotient.mk (facePairMergedSetoid R d)
          (oldFaceOfDeletedDart R d q)) = _
  rfl

/-- Inverse form of the preceding face correspondence. -/
theorem oldFaceExceptToDeletedFaceEquiv_normalize
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (hfaces : R.faceOfDart d.symm ≠ R.faceOfDart d)
    (q : (DeletedHostGraph G d).Dart) :
    oldFaceExceptToDeletedFaceEquiv R d hfaces
        (normalizeMergedOldFace R d hfaces
          (oldFaceOfDeletedDart R d q)) =
      (rotationSystemAfterDartDeletion R d).faceOfDart q := by
  apply (deletedFaceEquivOldFacesExcept R d hfaces).injective
  simp [oldFaceExceptToDeletedFaceEquiv]

/-- Concrete value of the final surviving-dual-edge equivalence. -/
theorem dualRemainingDeletedFaceEdgeEquiv_coe
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (td : T.dualTree.edgeSet)
    (hpart :
      T.edgePartition (dartHostEdge d) = Sum.inr td)
    (hfaces : R.faceOfDart d.symm ≠ R.faceOfDart d)
    (t : {t : T.dualTree.edgeSet // t ≠ td}) :
    (dualRemainingDeletedFaceEdgeEquiv
        R T d td hpart hfaces t :
      Sym2 (rotationSystemAfterDartDeletion R d).Face) =
      Sym2.map
        (oldFaceExceptToDeletedFaceEquiv R d hfaces)
        (Sym2.map
          (normalizeMergedOldFace R d hfaces)
          (t.1 : Sym2 R.Face)) := by
  change
    (SimpleGraph.Hom.mapEdgeSet
      (SimpleGraph.Iso.map
        (oldFaceExceptToDeletedFaceEquiv R d hfaces)
        (dualContractedOldFaceTree R T d td hpart)).toHom
      (dualRemainingContractedEdgeEquiv
        R T d td hpart t) :
      Sym2 (rotationSystemAfterDartDeletion R d).Face) = _

  rw [SimpleGraph.Hom.mapEdgeSet_coe]

  rw [
    dualRemainingContractedEdgeEquiv_coe
      R T d td hpart hfaces
  ]

  have hcoe :
      (⇑(SimpleGraph.Iso.map
          (oldFaceExceptToDeletedFaceEquiv R d hfaces)
          (dualContractedOldFaceTree R T d td hpart)).toHom :
        OldFaceExceptDeletedLeft R d →
          (rotationSystemAfterDartDeletion R d).Face) =
      ⇑(oldFaceExceptToDeletedFaceEquiv R d hfaces) := by
    funext f
    change
      (SimpleGraph.Iso.map
        (oldFaceExceptToDeletedFaceEquiv R d hfaces)
        (dualContractedOldFaceTree R T d td hpart)) f =
      oldFaceExceptToDeletedFaceEquiv R d hfaces f

    exact
      SimpleGraph.Iso.map_apply
        (oldFaceExceptToDeletedFaceEquiv R d hfaces)
        (dualContractedOldFaceTree R T d td hpart)
        f

  rw [hcoe]

/-- Turn an old dart whose edge survives into a dart of the deleted host. -/
def deletedDartOfOldDart
    [DecidableEq V]
    {G : SimpleGraph V}
    (d q : G.Dart)
    (hne : q.edge ≠ d.edge) :
    (DeletedHostGraph G d).Dart := by
  refine ⟨(q.fst, q.snd), ?_⟩
  rw [DeletedHostGraph, SimpleGraph.deleteEdges_adj]
  exact ⟨q.adj, by
    simpa [SimpleGraph.Dart.edge] using hne⟩

@[simp]
theorem deletedDartOfOldDart_fst
    [DecidableEq V]
    {G : SimpleGraph V}
    (d q : G.Dart)
    (hne : q.edge ≠ d.edge) :
    (deletedDartOfOldDart d q hne).fst = q.fst :=
  rfl

@[simp]
theorem deletedDartOfOldDart_snd
    [DecidableEq V]
    {G : SimpleGraph V}
    (d q : G.Dart)
    (hne : q.edge ≠ d.edge) :
    (deletedDartOfOldDart d q hne).snd = q.snd :=
  rfl

/-- The old face attached to the surviving deleted dart is its original face. -/
@[simp]
theorem oldFaceOfDeletedDart_deletedDartOfOldDart
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d q : G.Dart)
    (hne : q.edge ≠ d.edge) :
    oldFaceOfDeletedDart R d
        (deletedDartOfOldDart d q hne) =
      R.faceOfDart q := by
  apply Quotient.sound
  exact Equiv.Perm.SameCycle.refl R.facePerm q

/-- Reversal commutes with the surviving-dart construction. -/
theorem deletedDartOfOldDart_symm
    [DecidableEq V]
    {G : SimpleGraph V}
    (d q : G.Dart)
    (hne : q.edge ≠ d.edge) :
    (deletedDartOfOldDart d q hne).symm =
      deletedDartOfOldDart d q.symm (by simpa using hne) := by
  apply SimpleGraph.Dart.toProd_injective
  rfl


/-- The final dual-deletion partition has the required geometric dual
compatibility field. -/
theorem dualDeletionEdgePartition_dual_face_edge
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (td : T.dualTree.edgeSet)
    (hpart :
      T.edgePartition (dartHostEdge d) = Sum.inr td)
    (hfaces : R.faceOfDart d.symm ≠ R.faceOfDart d)
    (e : (DeletedHostGraph G d).edgeSet)
    (t : (dualDeletionDualTree
      R T d td hpart hfaces).edgeSet)
    (heq :
      dualDeletionEdgePartition
          R T d td hpart hfaces e =
        Sum.inr t) :
    ∃ q : (DeletedHostGraph G d).Dart,
      q.edge = (e : Sym2 V) ∧
      (t : Sym2 (rotationSystemAfterDartDeletion R d).Face) =
        s((rotationSystemAfterDartDeletion R d).faceOfDart q,
          (rotationSystemAfterDartDeletion R d).faceOfDart q.symm) := by
  let E :=
    dualRemainingDeletedFaceEdgeEquiv
      R T d td hpart hfaces

  let tOld : {t : T.dualTree.edgeSet // t ≠ td} :=
    E.symm t

  have hRaw :
      dualBranchSurvivingPartition R T d td hpart e =
        Sum.inr tOld := by
    have h := congrArg
      (Equiv.sumCongr
        (Equiv.refl T.primalTree.edgeSet) E).symm
      heq
    simpa [dualDeletionEdgePartition, E, tOld] using h

  have hOldPart :
      T.edgePartition
          ((deletedHostEdgeSetEquiv G d e).1) =
        Sum.inr tOld.1 :=
    dualBranchSurvivingPartition_dual_value
      R T d td hpart e tOld hRaw

  obtain ⟨qOld, hqEdge, hqFaces⟩ :=
    T.dual_part_is_face_edge
      ((deletedHostEdgeSetEquiv G d e).1)
      tOld.1 hOldPart

  have eData :
      (e : Sym2 V) ∈ G.edgeSet ∧
        (e : Sym2 V) ≠ d.edge := by
    simpa only [DeletedHostGraph,
      SimpleGraph.edgeSet_deleteEdges,
      Set.mem_diff, Set.mem_singleton_iff] using e.2

  have hqEdgeDeleted : qOld.edge = (e : Sym2 V) := by
    simpa [deletedHostEdgeSetEquiv] using hqEdge

  have hqNe : qOld.edge ≠ d.edge := by
    intro hbad
    exact eData.2 (hqEdgeDeleted.symm.trans hbad)

  let qNew : (DeletedHostGraph G d).Dart :=
    deletedDartOfOldDart d qOld hqNe

  refine ⟨qNew, ?_, ?_⟩
  · simpa [qNew] using hqEdgeDeleted

  · have ht : E tOld = t := E.apply_symm_apply t
    rw [← ht]
    rw [dualRemainingDeletedFaceEdgeEquiv_coe
      R T d td hpart hfaces]
    rw [hqFaces]
    simp only [Sym2.map_mk]

    change
      s(oldFaceExceptToDeletedFaceEquiv R d hfaces
          (normalizeMergedOldFace R d hfaces
            (R.faceOfDart qOld)),
        oldFaceExceptToDeletedFaceEquiv R d hfaces
          (normalizeMergedOldFace R d hfaces
            (R.faceOfDart qOld.symm))) =
      s((rotationSystemAfterDartDeletion R d).faceOfDart qNew,
        (rotationSystemAfterDartDeletion R d).faceOfDart qNew.symm)

    have hleft :
        oldFaceExceptToDeletedFaceEquiv R d hfaces
            (normalizeMergedOldFace R d hfaces
              (R.faceOfDart qOld)) =
          (rotationSystemAfterDartDeletion R d).faceOfDart qNew := by
      simpa [qNew] using
        oldFaceExceptToDeletedFaceEquiv_normalize
          R d hfaces qNew

    have hright :
        oldFaceExceptToDeletedFaceEquiv R d hfaces
            (normalizeMergedOldFace R d hfaces
              (R.faceOfDart qOld.symm)) =
          (rotationSystemAfterDartDeletion R d).faceOfDart qNew.symm := by
      have hsymm := deletedDartOfOldDart_symm d qOld hqNe
      rw [hsymm]
      simpa using
        oldFaceExceptToDeletedFaceEquiv_normalize
          R d hfaces
          (deletedDartOfOldDart d qOld.symm (by simpa using hqNe))

    rw [hleft, hright]

/-- Complete tree--cotree certificate in the dual-classified deletion branch. -/
noncomputable def dualDeletionTreeCotreeCertificate
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (td : T.dualTree.edgeSet)
    (hpart :
      T.edgePartition (dartHostEdge d) = Sum.inr td)
    (hfaces : R.faceOfDart d.symm ≠ R.faceOfDart d) :
    (rotationSystemAfterDartDeletion R d).TreeCotreeCertificate where
  primalTree := T.primalTree
  primalTree_le :=
    primalTree_le_deletedHost_of_not_mem
      R T d
      (not_mem_primal_of_dual_partition
        R T d td hpart)
  primalTree_isTree := T.primalTree_isTree
  dualTree := dualDeletionDualTree
    R T d td hpart hfaces
  dualTree_isTree :=
    dualDeletionDualTree_isTree
      R T d td hpart hfaces
  edgePartition :=
    dualDeletionEdgePartition
      R T d td hpart hfaces
  primal_part_preserves_edge :=
    dualDeletionEdgePartition_primal_value
      R T d td hpart hfaces
  dual_part_is_face_edge :=
    dualDeletionEdgePartition_dual_face_edge
      R T d td hpart hfaces

/-- A connected plane embedding after deleting a dual-classified edge. -/
noncomputable def connectedPlaneEmbedding_after_dualDeletion
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (td : T.dualTree.edgeSet)
    (hpart :
      T.edgePartition (dartHostEdge d) = Sum.inr td)
    (hfaces : R.faceOfDart d.symm ≠ R.faceOfDart d) :
    ConnectedPlaneEmbedding (DeletedHostGraph G d) :=
  ConnectedPlaneEmbedding.cellular
    (rotationSystemAfterDartDeletion R d)
    (dualDeletionTreeCotreeCertificate
      R T d td hpart hfaces)

end OneEdgeTreeCotree
end FiveColor
end GraphFormalization

/-!
## Deleting a tree edge and identifying separated vertices

Removing one dual edge splits the tree. Identifying vertices in different components
reconnects it without introducing a cycle.
-/

namespace GraphFormalization

universe u

open SimpleGraph

namespace FiveColor
namespace OneEdgeTreeCotree
namespace TreeEdgeContraction

variable {A : Type u}

/-- If `a` and `b` are not adjacent, identifying them does not collapse the
endpoints of any graph edge. -/
theorem mergeAway_ne_of_adj_of_not_adj
    [DecidableEq A]
    {F : SimpleGraph A}
    {a b x y : A}
    (hba : b ≠ a)
    (hab : ¬ F.Adj a b)
    (hxy : F.Adj x y) :
    mergeAway a b hba x ≠ mergeAway a b hba y := by
  intro hEq
  rcases (mergeAway_eq_iff a b x y hba).1 hEq with
      hxyEq | hContract | hContract
  · exact hxy.ne hxyEq
  · rcases hContract with ⟨rfl, rfl⟩
    exact hab hxy
  · rcases hContract with ⟨rfl, rfl⟩
    exact hab hxy.symm

/-- Identify two distinct, nonadjacent vertices of a graph.  In the intended
application the graph is the forest obtained by deleting one edge of a tree,
and the two vertices lie in its two different components. -/
def identifySeparatedVerticesGraph
    [DecidableEq A]
    (F : SimpleGraph A)
    (a b : A)
    (hba : b ≠ a) :
    SimpleGraph (AwayVertex a) :=
  SimpleGraph.map (mergeAway a b hba) F

/-- Every old forest edge maps to an edge after the two separated roots are
identified. -/
noncomputable def identifySeparatedVerticesEdgeMap
    [DecidableEq A]
    {F : SimpleGraph A}
    {a b : A}
    (hba : b ≠ a)
    (hab : ¬ F.Adj a b) :
    F.edgeSet →
      (identifySeparatedVerticesGraph F a b hba).edgeSet := by
  classical
  intro e

  refine
    ⟨Sym2.map (mergeAway a b hba) (e : Sym2 A), ?_⟩

  have hmem :
      ∀ z : Sym2 A,
        z ∈ F.edgeSet →
        Sym2.map (mergeAway a b hba) z ∈
          (identifySeparatedVerticesGraph F a b hba).edgeSet := by
    intro z hz
    revert hz
    refine Sym2.inductionOn z ?_
    intro x y hxyMem

    have hxy : F.Adj x y := by
      simpa using hxyMem

    have hmapNe :
        mergeAway a b hba x ≠ mergeAway a b hba y :=
      mergeAway_ne_of_adj_of_not_adj hba hab hxy

    have hAdj :
        (identifySeparatedVerticesGraph F a b hba).Adj
          (mergeAway a b hba x)
          (mergeAway a b hba y) := by
      unfold identifySeparatedVerticesGraph
      exact
        (SimpleGraph.map_adj'
          (mergeAway a b hba) F
          (mergeAway a b hba x)
          (mergeAway a b hba y)).2
          ⟨hmapNe, x, y, hxy, rfl, rfl⟩

    simpa [Sym2.map_mk] using hAdj

  exact hmem (e : Sym2 A) e.2

@[simp]
theorem identifySeparatedVerticesEdgeMap_coe
    [DecidableEq A]
    {F : SimpleGraph A}
    {a b : A}
    (hba : b ≠ a)
    (hab : ¬ F.Adj a b)
    (e : F.edgeSet) :
    (identifySeparatedVerticesEdgeMap hba hab e :
      Sym2 (AwayVertex a)) =
      Sym2.map (mergeAway a b hba) (e : Sym2 A) := by
  classical
  rcases e with ⟨e, he⟩
  revert he
  refine Sym2.inductionOn e ?_
  intro x y hxy
  simp [identifySeparatedVerticesEdgeMap]

/-- The edge map onto the vertex-identified graph is surjective. -/
theorem identifySeparatedVerticesEdgeMap_surjective
    [DecidableEq A]
    {F : SimpleGraph A}
    {a b : A}
    (hba : b ≠ a)
    (hab : ¬ F.Adj a b) :
    Function.Surjective
      (identifySeparatedVerticesEdgeMap hba hab) := by
  classical
  intro e
  rcases e with ⟨e, he⟩
  revert he
  refine Sym2.inductionOn e ?_
  intro u v huvMem

  have huv :
      (identifySeparatedVerticesGraph F a b hba).Adj u v := by
    simpa using huvMem

  obtain ⟨huvNe, x, y, hxy, hxu, hyv⟩ :=
    (SimpleGraph.map_adj'
      (mergeAway a b hba) F u v).1 huv

  subst u
  subst v

  let eOld : F.edgeSet :=
    ⟨s(x, y), by simpa using hxy⟩

  refine ⟨eOld, ?_⟩
  apply Subtype.ext
  rw [identifySeparatedVerticesEdgeMap_coe]
  simp [eOld]

/-- Reachability in the old forest maps to reachability after identifying the
separated roots. -/
theorem identifySeparatedVerticesGraph_reachable
    [DecidableEq A]
    {F : SimpleGraph A}
    {a b x y : A}
    (hba : b ≠ a)
    (hab : ¬ F.Adj a b)
    (hxy : F.Reachable x y) :
    (identifySeparatedVerticesGraph F a b hba).Reachable
      (mergeAway a b hba x)
      (mergeAway a b hba y) := by
  rcases hxy with ⟨p⟩
  induction p with
  | nil =>
      exact SimpleGraph.Reachable.refl _

  | @cons x z y hxz p ih =>
      have hxzMapped :
          (identifySeparatedVerticesGraph F a b hba).Adj
            (mergeAway a b hba x)
            (mergeAway a b hba z) := by
        unfold identifySeparatedVerticesGraph
        exact
          (SimpleGraph.map_adj'
            (mergeAway a b hba) F
            (mergeAway a b hba x)
            (mergeAway a b hba z)).2
            ⟨mergeAway_ne_of_adj_of_not_adj hba hab hxz,
              x, z, hxz, rfl, rfl⟩

      exact hxzMapped.reachable.trans ih

/-- If every old vertex lies in the forest component rooted at `a` or in the
one rooted at `b`, identifying the two roots makes the image graph connected. -/
theorem identifySeparatedVerticesGraph_connected
    [DecidableEq A]
    {F : SimpleGraph A}
    {a b : A}
    (hba : b ≠ a)
    (hab : ¬ F.Adj a b)
    (hcover :
      ∀ z : A,
        F.Reachable a z ∨ F.Reachable b z) :
    (identifySeparatedVerticesGraph F a b hba).Connected := by
  have hroot :
      ∀ z : A,
        (identifySeparatedVerticesGraph F a b hba).Reachable
          (mergeAway a b hba a)
          (mergeAway a b hba z) := by
    intro z
    rcases hcover z with hz | hz
    · exact identifySeparatedVerticesGraph_reachable hba hab hz
    · have hzMapped :=
        identifySeparatedVerticesGraph_reachable hba hab hz
      simpa only [mergeAway_left_eq_right a b hba] using hzMapped

  refine
    { preconnected := ?_
      nonempty := ⟨⟨b, hba⟩⟩ }

  intro u v
  obtain ⟨x, rfl⟩ := mergeAway_surjective a b hba u
  obtain ⟨y, rfl⟩ := mergeAway_surjective a b hba v
  exact (hroot x).symm.trans (hroot y)

/-- Sharp edge cardinality after joining a two-component finite forest. -/
theorem card_identifySeparatedVerticesGraph_edgeSet_add_one
    [Fintype A] [DecidableEq A]
    {F : SimpleGraph A}
    {a b : A}
    (hba : b ≠ a)
    (hab : ¬ F.Adj a b)
    (hcover :
      ∀ z : A,
        F.Reachable a z ∨ F.Reachable b z)
    (hForestCard :
      Nat.card F.edgeSet + 2 = Nat.card A) :
    Nat.card
        (identifySeparatedVerticesGraph F a b hba).edgeSet + 1 =
      Nat.card (AwayVertex a) := by
  classical

  have hVert :
      Nat.card (AwayVertex a) + 1 = Nat.card A :=
    card_awayVertex_add_one a

  have hUpper :
      Nat.card
          (identifySeparatedVerticesGraph F a b hba).edgeSet ≤
        Nat.card F.edgeSet := by
    exact
      Nat.card_le_card_of_surjective
        (identifySeparatedVerticesEdgeMap hba hab)
        (identifySeparatedVerticesEdgeMap_surjective hba hab)

  have hConn :
      (identifySeparatedVerticesGraph F a b hba).Connected :=
    identifySeparatedVerticesGraph_connected hba hab hcover

  have hLower :
      Nat.card (AwayVertex a) ≤
        Nat.card
            (identifySeparatedVerticesGraph F a b hba).edgeSet + 1 :=
    hConn.card_vert_le_card_edgeSet_add_one

  omega

/-- Joining the two components of a finite forest by identifying their roots
produces a tree. -/
theorem identifySeparatedVerticesGraph_isTree
    [Fintype A] [DecidableEq A]
    {F : SimpleGraph A}
    {a b : A}
    (hba : b ≠ a)
    (hab : ¬ F.Adj a b)
    (hcover :
      ∀ z : A,
        F.Reachable a z ∨ F.Reachable b z)
    (hForestCard :
      Nat.card F.edgeSet + 2 = Nat.card A) :
    (identifySeparatedVerticesGraph F a b hba).IsTree := by
  exact
    (SimpleGraph.isTree_iff_connected_and_card).2
      ⟨identifySeparatedVerticesGraph_connected hba hab hcover,
        card_identifySeparatedVerticesGraph_edgeSet_add_one
          hba hab hcover hForestCard⟩

/-- The old forest edges are exactly the edges of the joined tree. -/
noncomputable def identifySeparatedVerticesEdgeEquiv
    [Fintype A] [DecidableEq A]
    {F : SimpleGraph A}
    {a b : A}
    (hba : b ≠ a)
    (hab : ¬ F.Adj a b)
    (hcover :
      ∀ z : A,
        F.Reachable a z ∨ F.Reachable b z)
    (hForestCard :
      Nat.card F.edgeSet + 2 = Nat.card A) :
    F.edgeSet ≃
      (identifySeparatedVerticesGraph F a b hba).edgeSet := by
  classical

  have hTarget :
      Nat.card
          (identifySeparatedVerticesGraph F a b hba).edgeSet + 1 =
        Nat.card (AwayVertex a) :=
    card_identifySeparatedVerticesGraph_edgeSet_add_one
      hba hab hcover hForestCard

  have hVert :
      Nat.card (AwayVertex a) + 1 = Nat.card A :=
    card_awayVertex_add_one a

  have hCard :
      Nat.card F.edgeSet =
        Nat.card
          (identifySeparatedVerticesGraph F a b hba).edgeSet := by
    omega

  letI : Fintype F.edgeSet :=
    Fintype.ofFinite _

  letI : Fintype
      (identifySeparatedVerticesGraph F a b hba).edgeSet :=
    Fintype.ofFinite _

  refine
    Equiv.ofBijective
      (identifySeparatedVerticesEdgeMap hba hab) ?_

  apply
    (Fintype.bijective_iff_surjective_and_card
      (identifySeparatedVerticesEdgeMap hba hab)).2

  constructor
  · exact identifySeparatedVerticesEdgeMap_surjective hba hab
  · simpa only [Nat.card_eq_fintype_card] using hCard

/-! ### Specialization to a tree with one edge removed -/

/-- The forest obtained by deleting one specified edge of a tree. -/
abbrev deleteTreeEdgeGraph
    (D : SimpleGraph A)
    (e : D.edgeSet) :
    SimpleGraph A :=
  D.deleteEdges ({(e : Sym2 A)} : Set (Sym2 A))

/-- Edges of the one-edge-deleted graph are exactly old edges different from
the deleted edge. -/
noncomputable def deleteTreeEdgeSetEquivAway
    [DecidableEq A]
    (D : SimpleGraph A)
    (e : D.edgeSet) :
    (deleteTreeEdgeGraph D e).edgeSet ≃ AwayVertex e where
  toFun f := by
    have hf :
        (f : Sym2 A) ∈ D.edgeSet ∧
          (f : Sym2 A) ≠ (e : Sym2 A) := by
      simpa only [deleteTreeEdgeGraph,
        SimpleGraph.edgeSet_deleteEdges,
        Set.mem_diff, Set.mem_singleton_iff] using f.2

    exact
      ⟨⟨(f : Sym2 A), hf.1⟩, by
        intro hEq
        exact hf.2 (congrArg Subtype.val hEq)⟩

  invFun f := by
    refine
      ⟨(f.1 : Sym2 A), ?_⟩

    rw [deleteTreeEdgeGraph,
      SimpleGraph.edgeSet_deleteEdges,
      Set.mem_diff, Set.mem_singleton_iff]

    refine ⟨f.1.2, ?_⟩
    intro hEq
    apply f.2
    apply Subtype.ext
    exact hEq

  left_inv f := by
    apply Subtype.ext
    rfl

  right_inv f := by
    apply Subtype.ext
    apply Subtype.ext
    rfl

/-- Deleting one actual edge removes exactly one element from the edge type. -/
theorem card_deleteTreeEdgeGraph_edgeSet_add_one
    [Fintype A] [DecidableEq A]
    (D : SimpleGraph A)
    (e : D.edgeSet) :
    Nat.card (deleteTreeEdgeGraph D e).edgeSet + 1 =
      Nat.card D.edgeSet := by
  calc
    Nat.card (deleteTreeEdgeGraph D e).edgeSet + 1 =
        Nat.card (AwayVertex e) + 1 := by
      rw [Nat.card_congr (deleteTreeEdgeSetEquivAway D e)]

    _ = Nat.card D.edgeSet :=
      card_awayVertex_add_one e

/-- A finite tree with one edge removed has the sharp two-component forest
cardinality. -/
theorem card_deleteTreeEdgeGraph_edgeSet_add_two
    [Fintype A] [DecidableEq A]
    {D : SimpleGraph A}
    (hTree : D.IsTree)
    (e : D.edgeSet) :
    Nat.card (deleteTreeEdgeGraph D e).edgeSet + 2 =
      Nat.card A := by
  have hDelete := card_deleteTreeEdgeGraph_edgeSet_add_one D e

  have hTreeCard :
      Nat.card D.edgeSet + 1 = Nat.card A :=
    (SimpleGraph.isTree_iff_connected_and_card.mp hTree).2

  omega

/-- Delete one edge of a tree and identify two vertices separated by that
deletion. -/
def joinTreeAcrossDeletedEdge
    [DecidableEq A]
    (D : SimpleGraph A)
    (e : D.edgeSet)
    (a b : A)
    (hba : b ≠ a) :
    SimpleGraph (AwayVertex a) :=
  identifySeparatedVerticesGraph
    (deleteTreeEdgeGraph D e) a b hba

/-- The path-edge deletion and endpoint identification operation produces a
finite tree.  The two hypotheses say exactly that `a` and `b` lie in the two
components of the cut tree. -/
theorem joinTreeAcrossDeletedEdge_isTree
    [Fintype A] [DecidableEq A]
    {D : SimpleGraph A}
    (hTree : D.IsTree)
    (e : D.edgeSet)
    (a b : A)
    (hba : b ≠ a)
    (hseparated :
      ¬ (deleteTreeEdgeGraph D e).Reachable a b)
    (hcover :
      ∀ z : A,
        (deleteTreeEdgeGraph D e).Reachable a z ∨
          (deleteTreeEdgeGraph D e).Reachable b z) :
    (joinTreeAcrossDeletedEdge D e a b hba).IsTree := by
  have hab :
      ¬ (deleteTreeEdgeGraph D e).Adj a b := by
    intro hAdj
    exact hseparated hAdj.reachable

  exact
    identifySeparatedVerticesGraph_isTree
      hba hab hcover
      (card_deleteTreeEdgeGraph_edgeSet_add_two hTree e)

/-- Exact surviving-edge equivalence for the path-edge deletion and endpoint
identification operation. -/
noncomputable def joinTreeAcrossDeletedEdgeEdgeEquiv
    [Fintype A] [DecidableEq A]
    {D : SimpleGraph A}
    (hTree : D.IsTree)
    (e : D.edgeSet)
    (a b : A)
    (hba : b ≠ a)
    (hseparated :
      ¬ (deleteTreeEdgeGraph D e).Reachable a b)
    (hcover :
      ∀ z : A,
        (deleteTreeEdgeGraph D e).Reachable a z ∨
          (deleteTreeEdgeGraph D e).Reachable b z) :
    (deleteTreeEdgeGraph D e).edgeSet ≃
      (joinTreeAcrossDeletedEdge D e a b hba).edgeSet := by
  have hab :
      ¬ (deleteTreeEdgeGraph D e).Adj a b := by
    intro hAdj
    exact hseparated hAdj.reachable

  exact
    identifySeparatedVerticesEdgeEquiv
      hba hab hcover
      (card_deleteTreeEdgeGraph_edgeSet_add_two hTree e)

end TreeEdgeContraction
end OneEdgeTreeCotree
end FiveColor
end GraphFormalization

/-!
## Dual tree after a connected primal deletion

Apply the tree construction to the dual edge corresponding to the promoted primal
edge. Its deletion must separate the two faces incident with the removed host edge.
-/

namespace GraphFormalization

universe u

open SimpleGraph

namespace FiveColor
namespace OneEdgeTreeCotree

open OneEdgeRotation

variable {V : Type u} {G : SimpleGraph V}

namespace TreeEdgeContraction

@[simp]
theorem joinTreeAcrossDeletedEdgeEdgeEquiv_coe
    [Fintype A] [DecidableEq A]
    {D : SimpleGraph A}
    (hTree : D.IsTree)
    (e : D.edgeSet)
    (a b : A)
    (hba : b ≠ a)
    (hseparated :
      ¬ (deleteTreeEdgeGraph D e).Reachable a b)
    (hcover :
      ∀ z : A,
        (deleteTreeEdgeGraph D e).Reachable a z ∨
          (deleteTreeEdgeGraph D e).Reachable b z)
    (f : (deleteTreeEdgeGraph D e).edgeSet) :
    (joinTreeAcrossDeletedEdgeEdgeEquiv
        hTree e a b hba hseparated hcover f :
      Sym2 (AwayVertex a)) =
      Sym2.map (mergeAway a b hba) (f : Sym2 A) := by
  have hab :
      ¬ (deleteTreeEdgeGraph D e).Adj a b := by
    intro hAdj
    exact hseparated hAdj.reachable

  change
    (identifySeparatedVerticesEdgeMap hba hab f :
      Sym2 (AwayVertex a)) = _

  exact identifySeparatedVerticesEdgeMap_coe hba hab f

@[simp]
theorem deleteTreeEdgeSetEquivAway_symm_coe
    [DecidableEq A]
    (D : SimpleGraph A)
    (e : D.edgeSet)
    (f : AwayVertex e) :
    ((deleteTreeEdgeSetEquivAway D e).symm f : Sym2 A) =
      (f.1 : Sym2 A) := rfl
end TreeEdgeContraction

/-- The old dual forest obtained by deleting the edge promoted to the new
primal tree. -/
abbrev primalConnectedCutDualForest
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (X : ConnectedPrimalExchangeData R T d) :
    SimpleGraph R.Face :=
  TreeEdgeContraction.deleteTreeEdgeGraph
    T.dualTree X.promotedDualEdge

/-- Before transport to actual deleted faces, join the two components of the
cut old dual tree by identifying the two old incident faces. -/
noncomputable abbrev primalConnectedOldFaceDualTree
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (X : ConnectedPrimalExchangeData R T d)
    (hfaces : R.faceOfDart d.symm ≠ R.faceOfDart d) :
    SimpleGraph (OldFaceExceptDeletedLeft R d) := by
  letI : DecidableEq R.Face :=
    Classical.decEq R.Face

  exact
    TreeEdgeContraction.joinTreeAcrossDeletedEdge
      T.dualTree X.promotedDualEdge
      (R.faceOfDart d)
      (R.faceOfDart d.symm)
      hfaces

/-- The conditional cut-path hypotheses make the old-face dual candidate a
tree. -/
theorem primalConnectedOldFaceDualTree_isTree
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (X : ConnectedPrimalExchangeData R T d)
    (hfaces : R.faceOfDart d.symm ≠ R.faceOfDart d)
    (hseparated :
      ¬ (primalConnectedCutDualForest R T d X).Reachable
          (R.faceOfDart d)
          (R.faceOfDart d.symm))
    (hcover :
      ∀ f : R.Face,
        (primalConnectedCutDualForest R T d X).Reachable
            (R.faceOfDart d) f ∨
          (primalConnectedCutDualForest R T d X).Reachable
            (R.faceOfDart d.symm) f) :
    (primalConnectedOldFaceDualTree
      R T d X hfaces).IsTree := by
  letI : DecidableEq R.Face :=
    Classical.decEq R.Face

  change
    (TreeEdgeContraction.joinTreeAcrossDeletedEdge
      T.dualTree X.promotedDualEdge
      (R.faceOfDart d)
      (R.faceOfDart d.symm)
      hfaces).IsTree

  exact
    TreeEdgeContraction.joinTreeAcrossDeletedEdge_isTree
      T.dualTree_isTree
      X.promotedDualEdge
      (R.faceOfDart d)
      (R.faceOfDart d.symm)
      hfaces
      hseparated
      hcover

/-- Transport the connected-primal dual tree to the actual deleted-face type. -/
noncomputable abbrev primalConnectedDeletionDualTree
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (X : ConnectedPrimalExchangeData R T d)
    (hfaces : R.faceOfDart d.symm ≠ R.faceOfDart d) :
    SimpleGraph (rotationSystemAfterDartDeletion R d).Face :=
  (primalConnectedOldFaceDualTree R T d X hfaces).map
    (oldFaceExceptToDeletedFaceEquiv R d hfaces)

/-- The transported connected-primal dual graph is a tree. -/
theorem primalConnectedDeletionDualTree_isTree
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (X : ConnectedPrimalExchangeData R T d)
    (hfaces : R.faceOfDart d.symm ≠ R.faceOfDart d)
    (hseparated :
      ¬ (primalConnectedCutDualForest R T d X).Reachable
          (R.faceOfDart d)
          (R.faceOfDart d.symm))
    (hcover :
      ∀ f : R.Face,
        (primalConnectedCutDualForest R T d X).Reachable
            (R.faceOfDart d) f ∨
          (primalConnectedCutDualForest R T d X).Reachable
            (R.faceOfDart d.symm) f) :
    (primalConnectedDeletionDualTree
      R T d X hfaces).IsTree := by
  exact
    (SimpleGraph.Iso.map
      (oldFaceExceptToDeletedFaceEquiv R d hfaces)
      (primalConnectedOldFaceDualTree R T d X hfaces)).isTree_iff.mp
        (primalConnectedOldFaceDualTree_isTree
          R T d X hfaces hseparated hcover)

/-- Exact equivalence from old dual edges other than the promoted edge to the
new connected-primal dual-tree edges. -/
noncomputable def primalConnectedRemainingDualEdgeEquiv
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (X : ConnectedPrimalExchangeData R T d)
    (hfaces : R.faceOfDart d.symm ≠ R.faceOfDart d)
    (hseparated :
      ¬ (primalConnectedCutDualForest R T d X).Reachable
          (R.faceOfDart d)
          (R.faceOfDart d.symm))
    (hcover :
      ∀ f : R.Face,
        (primalConnectedCutDualForest R T d X).Reachable
            (R.faceOfDart d) f ∨
          (primalConnectedCutDualForest R T d X).Reachable
            (R.faceOfDart d.symm) f) :
    {t : T.dualTree.edgeSet // t ≠ X.promotedDualEdge} ≃
      (primalConnectedDeletionDualTree
        R T d X hfaces).edgeSet := by
  letI : DecidableEq R.Face :=
    Classical.decEq R.Face

  exact
    (TreeEdgeContraction.deleteTreeEdgeSetEquivAway
        T.dualTree X.promotedDualEdge).symm |>.trans
      ((TreeEdgeContraction.joinTreeAcrossDeletedEdgeEdgeEquiv
          T.dualTree_isTree
          X.promotedDualEdge
          (R.faceOfDart d)
          (R.faceOfDart d.symm)
          hfaces
          hseparated
          hcover).trans
        ((SimpleGraph.Iso.map
          (oldFaceExceptToDeletedFaceEquiv R d hfaces)
          (primalConnectedOldFaceDualTree
            R T d X hfaces)).mapEdgeSet))

/-- The generic face-identification map is exactly the already established
normalization of the merged old faces. -/
theorem mergeIncidentFaces_eq_normalizeMergedOldFace
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (hfaces : R.faceOfDart d.symm ≠ R.faceOfDart d) :
    (@TreeEdgeContraction.mergeAway
        R.Face
        (Classical.decEq R.Face)
        (R.faceOfDart d)
        (R.faceOfDart d.symm)
        hfaces) =
      normalizeMergedOldFace R d hfaces := by
  classical
  funext f

  by_cases hf : f = R.faceOfDart d

  · subst f

    calc
      (@TreeEdgeContraction.mergeAway
          R.Face
          (Classical.decEq R.Face)
          (R.faceOfDart d)
          (R.faceOfDart d.symm)
          hfaces)
          (R.faceOfDart d) =
        ⟨R.faceOfDart d.symm, hfaces⟩ := by
          exact
            @TreeEdgeContraction.mergeAway_left
              R.Face
              (Classical.decEq R.Face)
              (R.faceOfDart d)
              (R.faceOfDart d.symm)
              hfaces

      _ =
          normalizeMergedOldFace
            R d hfaces (R.faceOfDart d) := by
        exact
          (normalizeMergedOldFace_left
            R d hfaces).symm

  · calc
      (@TreeEdgeContraction.mergeAway
          R.Face
          (Classical.decEq R.Face)
          (R.faceOfDart d)
          (R.faceOfDart d.symm)
          hfaces) f =
        ⟨f, hf⟩ := by
          exact
            @TreeEdgeContraction.mergeAway_of_ne
              R.Face
              (Classical.decEq R.Face)
              (R.faceOfDart d)
              (R.faceOfDart d.symm)
              f
              hfaces
              hf

      _ =
          normalizeMergedOldFace R d hfaces f := by
        exact
          (normalizeMergedOldFace_of_ne_left
            R d hfaces f hf).symm

/-- Concrete value of the final surviving-dual-edge equivalence in the
connected primal branch. -/
theorem primalConnectedRemainingDualEdgeEquiv_coe
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (X : ConnectedPrimalExchangeData R T d)
    (hfaces : R.faceOfDart d.symm ≠ R.faceOfDart d)
    (hseparated :
      ¬ (primalConnectedCutDualForest R T d X).Reachable
          (R.faceOfDart d)
          (R.faceOfDart d.symm))
    (hcover :
      ∀ f : R.Face,
        (primalConnectedCutDualForest R T d X).Reachable
            (R.faceOfDart d) f ∨
          (primalConnectedCutDualForest R T d X).Reachable
            (R.faceOfDart d.symm) f)
    (t : {t : T.dualTree.edgeSet //
      t ≠ X.promotedDualEdge}) :
    (primalConnectedRemainingDualEdgeEquiv
        R T d X hfaces hseparated hcover t :
      Sym2 (rotationSystemAfterDartDeletion R d).Face) =
      Sym2.map
        (oldFaceExceptToDeletedFaceEquiv R d hfaces)
        (Sym2.map
          (normalizeMergedOldFace R d hfaces)
          (t.1 : Sym2 R.Face)) := by
  letI : DecidableEq R.Face :=
    Classical.decEq R.Face

  change
    (SimpleGraph.Hom.mapEdgeSet
      (SimpleGraph.Iso.map
        (oldFaceExceptToDeletedFaceEquiv R d hfaces)
        (primalConnectedOldFaceDualTree
          R T d X hfaces)).toHom
      (TreeEdgeContraction.joinTreeAcrossDeletedEdgeEdgeEquiv
        T.dualTree_isTree
        X.promotedDualEdge
        (R.faceOfDart d)
        (R.faceOfDart d.symm)
        hfaces
        hseparated
        hcover
        ((TreeEdgeContraction.deleteTreeEdgeSetEquivAway
          T.dualTree X.promotedDualEdge).symm t)) :
      Sym2 (rotationSystemAfterDartDeletion R d).Face) = _

  rw [SimpleGraph.Hom.mapEdgeSet_coe]
  rw [TreeEdgeContraction.joinTreeAcrossDeletedEdgeEdgeEquiv_coe]
  rw [TreeEdgeContraction.deleteTreeEdgeSetEquivAway_symm_coe]

  change
    Sym2.map
      (⇑(SimpleGraph.Iso.map
        (oldFaceExceptToDeletedFaceEquiv R d hfaces)
        (primalConnectedOldFaceDualTree
          R T d X hfaces)).toHom)
      (Sym2.map
        (@TreeEdgeContraction.mergeAway
          R.Face
          (Classical.decEq R.Face)
          (R.faceOfDart d)
          (R.faceOfDart d.symm)
          hfaces)
        (t.1 : Sym2 R.Face)) = _

  rw [mergeIncidentFaces_eq_normalizeMergedOldFace
    R d hfaces]

  have hcoe :
      (⇑(SimpleGraph.Iso.map
          (oldFaceExceptToDeletedFaceEquiv R d hfaces)
          (primalConnectedOldFaceDualTree
            R T d X hfaces)).toHom :
        OldFaceExceptDeletedLeft R d →
          (rotationSystemAfterDartDeletion R d).Face) =
      ⇑(oldFaceExceptToDeletedFaceEquiv R d hfaces) := by
    funext f
    exact
      SimpleGraph.Iso.map_apply
        (oldFaceExceptToDeletedFaceEquiv R d hfaces)
        (primalConnectedOldFaceDualTree
          R T d X hfaces)
        f

  rw [hcoe]

end OneEdgeTreeCotree
end FiveColor
end GraphFormalization

/-!
## Components of a cut tree

Every vertex belongs to the component of one endpoint of the deleted tree edge.
-/

namespace GraphFormalization

universe u

open SimpleGraph

namespace FiveColor
namespace OneEdgeTreeCotree

open OneEdgeRotation

variable {V : Type u} {G : SimpleGraph V}

namespace TreeEdgeContraction

variable {A : Type u}

/-- Along a walk in a graph, after deleting the edge `a-b`, every visited vertex
remains reachable from one of the two endpoints. -/
@[deprecated_arg hab _hab (since := "2026-12-07")]
theorem deleteEdge_reachable_left_or_right_of_walk
    [DecidableEq A]
    {D : SimpleGraph A}
    {a b x y : A}
    (_hab : D.Adj a b)
    (p : D.Walk x y)
    (hx :
      (D.deleteEdges ({s(a, b)} : Set (Sym2 A))).Reachable a x ∨
        (D.deleteEdges ({s(a, b)} : Set (Sym2 A))).Reachable b x) :
    (D.deleteEdges ({s(a, b)} : Set (Sym2 A))).Reachable a y ∨
      (D.deleteEdges ({s(a, b)} : Set (Sym2 A))).Reachable b y := by
  induction p with
  | nil =>
      exact hx

  | @cons x z y hxz p ih =>
      have hz :
          (D.deleteEdges ({s(a, b)} : Set (Sym2 A))).Reachable a z ∨
            (D.deleteEdges ({s(a, b)} : Set (Sym2 A))).Reachable b z := by
        by_cases he : s(x, z) = s(a, b)

        · have hedge :
              (SimpleGraph.edge a b).Adj x z := by
            rw [SimpleGraph.adj_edge]
            exact ⟨he.symm, hxz.ne⟩

          have horient :=
            (SimpleGraph.edge_adj a b x z).mp hedge

          rcases horient.1 with
              ⟨hxA, hzB⟩ | ⟨hxB, hzA⟩

          · subst x
            subst z
            exact Or.inr
              (SimpleGraph.Reachable.refl b)

          · subst x
            subst z
            exact Or.inl
              (SimpleGraph.Reachable.refl a)

        · have hxzDeleted :
              (D.deleteEdges ({s(a, b)} : Set (Sym2 A))).Adj x z := by
            rw [SimpleGraph.deleteEdges_adj]
            exact ⟨hxz, by simpa using he⟩

          rcases hx with hxLeft | hxRight

          · exact Or.inl
              (SimpleGraph.Reachable.trans
                hxLeft
                (SimpleGraph.Adj.reachable hxzDeleted))

          · exact Or.inr
              (SimpleGraph.Reachable.trans
                hxRight
                (SimpleGraph.Adj.reachable hxzDeleted))

      exact ih hz

/-- Deleting an actual edge from a tree leaves every vertex in the component of
one of the two endpoints. -/
theorem deleteEdge_reachable_left_or_right
    [DecidableEq A]
    {D : SimpleGraph A}
    (hTree : D.IsTree)
    {a b : A}
    (hab : D.Adj a b)
    (z : A) :
    (D.deleteEdges ({s(a, b)} : Set (Sym2 A))).Reachable a z ∨
      (D.deleteEdges ({s(a, b)} : Set (Sym2 A))).Reachable b z := by
  rcases hTree.preconnected a z with ⟨p⟩
  exact
    deleteEdge_reachable_left_or_right_of_walk
      hab p
      (Or.inl (SimpleGraph.Reachable.refl a))

/-- If two vertices are separated after deleting an edge of a tree, then those
two vertices are roots of the two components of the resulting forest. -/
theorem deleteEdge_cover_of_separated_roots
    [DecidableEq A]
    {D : SimpleGraph A}
    (hTree : D.IsTree)
    {u v : A}
    (huv : D.Adj u v)
    {a b : A}
    (hseparated :
      ¬ (D.deleteEdges ({s(u, v)} : Set (Sym2 A))).Reachable a b) :
    ∀ z : A,
      (D.deleteEdges ({s(u, v)} : Set (Sym2 A))).Reachable a z ∨
        (D.deleteEdges ({s(u, v)} : Set (Sym2 A))).Reachable b z := by
  intro z

  have ha := deleteEdge_reachable_left_or_right hTree huv a
  have hb := deleteEdge_reachable_left_or_right hTree huv b
  have hz := deleteEdge_reachable_left_or_right hTree huv z

  rcases ha with hau | hav

  · rcases hb with hbu | hbv

    · exact False.elim
        (hseparated (hau.symm.trans hbu))

    · rcases hz with hzu | hzv
      · exact Or.inl (hau.symm.trans hzu)
      · exact Or.inr (hbv.symm.trans hzv)

  · rcases hb with hbu | hbv

    · rcases hz with hzu | hzv
      · exact Or.inr (hbu.symm.trans hzu)
      · exact Or.inl (hav.symm.trans hzv)

    · exact False.elim
        (hseparated (hav.symm.trans hbv))

end TreeEdgeContraction

/-- Removing the dual edge corresponding to the promoted edge separates the two faces
incident with the deleted primal edge. -/
def PromotedDualEdgeSeparatesDeletedIncidentFaces
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (X : ConnectedPrimalExchangeData R T d) : Prop :=
  ¬ (primalConnectedCutDualForest R T d X).Reachable
      (R.faceOfDart d)
      (R.faceOfDart d.symm)

/-- Separation implies that the two incident old faces are distinct. -/
theorem deletedIncidentFaces_ne_of_promotedDualEdge_separates
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (X : ConnectedPrimalExchangeData R T d)
    (hseparated :
      PromotedDualEdgeSeparatesDeletedIncidentFaces R T d X) :
    R.faceOfDart d.symm ≠ R.faceOfDart d := by
  intro hfaces
  apply hseparated
  simp [hfaces]

/-- The separation statement automatically supplies the coverage hypothesis
used in the dual-tree construction. -/
theorem primalConnectedCutDualForest_cover_of_separated
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (X : ConnectedPrimalExchangeData R T d)
    (hseparated :
      PromotedDualEdgeSeparatesDeletedIncidentFaces R T d X) :
    ∀ f : R.Face,
      (primalConnectedCutDualForest R T d X).Reachable
          (R.faceOfDart d) f ∨
        (primalConnectedCutDualForest R T d X).Reachable
          (R.faceOfDart d.symm) f := by
  letI : DecidableEq R.Face :=
    Classical.decEq R.Face

  have hpromotedAdj :
      T.dualTree.Adj
        (R.faceOfDart X.promotedDart)
        (R.faceOfDart X.promotedDart.symm) := by
    have hmem :
        (X.promotedDualEdge : Sym2 R.Face) ∈
          T.dualTree.edgeSet :=
      X.promotedDualEdge.2

    rw [X.promoted_face_pair] at hmem
    simpa using hmem

  have hforest :
      primalConnectedCutDualForest R T d X =
        T.dualTree.deleteEdges
          ({s(R.faceOfDart X.promotedDart,
              R.faceOfDart X.promotedDart.symm)} :
            Set (Sym2 R.Face)) := by
    change
      T.dualTree.deleteEdges
          ({(X.promotedDualEdge : Sym2 R.Face)} :
            Set (Sym2 R.Face)) =
        T.dualTree.deleteEdges
          ({s(R.faceOfDart X.promotedDart,
              R.faceOfDart X.promotedDart.symm)} :
            Set (Sym2 R.Face))

    rw [X.promoted_face_pair]

  unfold PromotedDualEdgeSeparatesDeletedIncidentFaces at hseparated

  rw [hforest] at hseparated
  rw [hforest]

  exact
    TreeEdgeContraction.deleteEdge_cover_of_separated_roots
      T.dualTree_isTree
      hpromotedAdj
      hseparated

/-- The separation hypothesis makes the graph on merged faces a tree. -/
theorem primalConnectedOldFaceDualTree_isTree_of_separated
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (X : ConnectedPrimalExchangeData R T d)
    (hseparated :
      PromotedDualEdgeSeparatesDeletedIncidentFaces R T d X) :
    (primalConnectedOldFaceDualTree
      R T d X
      (deletedIncidentFaces_ne_of_promotedDualEdge_separates
        R T d X hseparated)).IsTree := by
  exact
    primalConnectedOldFaceDualTree_isTree
      R T d X
      (deletedIncidentFaces_ne_of_promotedDualEdge_separates
        R T d X hseparated)
      hseparated
      (primalConnectedCutDualForest_cover_of_separated
        R T d X hseparated)

/-- The actual deleted-face dual graph is a tree under the single separation
hypothesis. -/
theorem primalConnectedDeletionDualTree_isTree_of_separated
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (X : ConnectedPrimalExchangeData R T d)
    (hseparated :
      PromotedDualEdgeSeparatesDeletedIncidentFaces R T d X) :
    (primalConnectedDeletionDualTree
      R T d X
      (deletedIncidentFaces_ne_of_promotedDualEdge_separates
        R T d X hseparated)).IsTree := by
  exact
    primalConnectedDeletionDualTree_isTree
      R T d X
      (deletedIncidentFaces_ne_of_promotedDualEdge_separates
        R T d X hseparated)
      hseparated
      (primalConnectedCutDualForest_cover_of_separated
        R T d X hseparated)

/-- The surviving dual edges are exactly the edges of the new dual tree. -/
noncomputable def primalConnectedRemainingDualEdgeEquiv_of_separated
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (X : ConnectedPrimalExchangeData R T d)
    (hseparated :
      PromotedDualEdgeSeparatesDeletedIncidentFaces R T d X) :
    {t : T.dualTree.edgeSet // t ≠ X.promotedDualEdge} ≃
      (primalConnectedDeletionDualTree
        R T d X
        (deletedIncidentFaces_ne_of_promotedDualEdge_separates
          R T d X hseparated)).edgeSet :=
  primalConnectedRemainingDualEdgeEquiv
    R T d X
    (deletedIncidentFaces_ne_of_promotedDualEdge_separates
      R T d X hseparated)
    hseparated
    (primalConnectedCutDualForest_cover_of_separated
      R T d X hseparated)

/-- Concrete value of the preceding single-hypothesis edge equivalence. -/
theorem primalConnectedRemainingDualEdgeEquiv_of_separated_coe
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (X : ConnectedPrimalExchangeData R T d)
    (hseparated :
      PromotedDualEdgeSeparatesDeletedIncidentFaces R T d X)
    (t : {t : T.dualTree.edgeSet //
      t ≠ X.promotedDualEdge}) :
    (primalConnectedRemainingDualEdgeEquiv_of_separated
        R T d X hseparated t :
      Sym2 (rotationSystemAfterDartDeletion R d).Face) =
      Sym2.map
        (oldFaceExceptToDeletedFaceEquiv R d
          (deletedIncidentFaces_ne_of_promotedDualEdge_separates
            R T d X hseparated))
        (Sym2.map
          (normalizeMergedOldFace R d
            (deletedIncidentFaces_ne_of_promotedDualEdge_separates
              R T d X hseparated))
          (t.1 : Sym2 R.Face)) := by
  exact
    primalConnectedRemainingDualEdgeEquiv_coe
      R T d X
      (deletedIncidentFaces_ne_of_promotedDualEdge_separates
        R T d X hseparated)
      hseparated
      (primalConnectedCutDualForest_cover_of_separated
        R T d X hseparated)
      t

end OneEdgeTreeCotree
end FiveColor
end GraphFormalization

/-!
## The fundamental cut and the dual tree

Count crossings of the primal cut modulo two. On each component of the cut dual tree,
the face permutation reindexes the incident darts. The parity identity forces the two
incident faces into different components.
-/

namespace GraphFormalization

universe u

open SimpleGraph
open scoped BigOperators

namespace FiveColor
namespace OneEdgeTreeCotree

open OneEdgeRotation

variable {V : Type u} {G : SimpleGraph V}

namespace FundamentalCutDualParity

/-- A chosen orientation of an actual host edge. -/
noncomputable def chosenDartOfEdge
    (G : SimpleGraph V)
    (e : G.edgeSet) : G.Dart :=
  Classical.choose
    (FiveColorFiniteSubgraph.exists_dart_edge_eq_of_mem_edgeSet
      G (e : Sym2 V) e.2)

@[simp]
theorem chosenDartOfEdge_edge
    (G : SimpleGraph V)
    (e : G.edgeSet) :
    (chosenDartOfEdge G e).edge = (e : Sym2 V) :=
  Classical.choose_spec
    (FiveColorFiniteSubgraph.exists_dart_edge_eq_of_mem_edgeSet
      G (e : Sym2 V) e.2)

/-- Regard the edge of a dart as a member of the host edge subtype. -/
def edgeSubtypeOfDart
    (q : G.Dart) : G.edgeSet :=
  ⟨q.edge, q.edge_mem⟩

@[simp]
theorem edgeSubtypeOfDart_val
    (q : G.Dart) :
    (edgeSubtypeOfDart q : Sym2 V) = q.edge :=
  rfl

@[simp]
theorem edgeSubtypeOfDart_chosenDartOfEdge
    (G : SimpleGraph V)
    (e : G.edgeSet) :
    edgeSubtypeOfDart (chosenDartOfEdge G e) = e := by
  apply Subtype.ext
  exact chosenDartOfEdge_edge G e

@[simp]
theorem edgeSubtypeOfDart_symm
    (q : G.Dart) :
    edgeSubtypeOfDart q.symm = edgeSubtypeOfDart q := by
  apply Subtype.ext
  simp [edgeSubtypeOfDart]

/-- Every dart is one of the two orientations of its underlying edge. -/
noncomputable def edgeBoolDartEquiv
    (G : SimpleGraph V) :
    G.edgeSet × Bool ≃ G.Dart := by
  classical

  let f : G.edgeSet × Bool → G.Dart :=
    fun p =>
      if p.2 then
        (chosenDartOfEdge G p.1).symm
      else
        chosenDartOfEdge G p.1

  let g : G.Dart → G.edgeSet × Bool :=
    fun q =>
      if h :
          q =
            chosenDartOfEdge G
              (edgeSubtypeOfDart q) then
        (edgeSubtypeOfDart q, false)
      else
        (edgeSubtypeOfDart q, true)

  refine
    { toFun := f
      invFun := g
      left_inv := ?_
      right_inv := ?_ }

  · rintro ⟨e, b⟩

    cases b with
    | false =>
        change
          g (chosenDartOfEdge G e) =
            (e, false)

        simp only [g, edgeSubtypeOfDart_chosenDartOfEdge]
        exact dite_true

    | true =>
        have hne :
            (chosenDartOfEdge G e).symm ≠
              chosenDartOfEdge G e :=
          (chosenDartOfEdge G e).symm_ne

        change
          g ((chosenDartOfEdge G e).symm) =
            (e, true)

        simp only [
          g,
          edgeSubtypeOfDart_symm,
          edgeSubtypeOfDart_chosenDartOfEdge,
          dif_neg hne
        ]

  · intro q

    by_cases hq :
        q =
          chosenDartOfEdge G
            (edgeSubtypeOfDart q)

    · have hg :
          g q =
            (edgeSubtypeOfDart q, false) := by
        simp only [
          g,
          dif_pos hq
        ]

      rw [hg]

      change
        chosenDartOfEdge G
            (edgeSubtypeOfDart q) =
          q

      exact hq.symm

    · have hedge :
          q.edge =
            (chosenDartOfEdge G
              (edgeSubtypeOfDart q)).edge := by
        rw [chosenDartOfEdge_edge]
        rfl

      have horient :
          q =
              chosenDartOfEdge G
                (edgeSubtypeOfDart q) ∨
            q =
              (chosenDartOfEdge G
                (edgeSubtypeOfDart q)).symm :=
        (SimpleGraph.dart_edge_eq_iff
          q
          (chosenDartOfEdge G
            (edgeSubtypeOfDart q))).mp hedge

      have hqsymm :
          q =
            (chosenDartOfEdge G
              (edgeSubtypeOfDart q)).symm :=
        Or.resolve_left horient hq

      have hg :
          g q =
            (edgeSubtypeOfDart q, true) := by
        simp only [
          g,
          dif_neg hq
        ]

      rw [hg]

      change
        (chosenDartOfEdge G
          (edgeSubtypeOfDart q)).symm =
          q

      exact hqsymm.symm

@[simp]
theorem edgeBoolDartEquiv_false
    (G : SimpleGraph V)
    (e : G.edgeSet) :
    edgeBoolDartEquiv G (e, false) =
      chosenDartOfEdge G e := rfl
@[simp]
theorem edgeBoolDartEquiv_true
    (G : SimpleGraph V)
    (e : G.edgeSet) :
    edgeBoolDartEquiv G (e, true) =
      (chosenDartOfEdge G e).symm := rfl
/-- The characteristic function of a proposition with values in `ZMod 2`. -/
noncomputable def bit (P : Prop) : ZMod 2 := by
  classical
  exact if P then 1 else 0

@[simp]
theorem bit_of_true {P : Prop} (hP : P) : bit P = 1 := by
  classical
  simp [bit, hP]

@[simp]
theorem bit_of_false {P : Prop} (hP : ¬ P) : bit P = 0 := by
  classical
  simp [bit, hP]

/-- Two equal truth values add to zero modulo two. -/
theorem bit_add_bit_eq_zero_of_iff
    {P Q : Prop}
    (hPQ : P ↔ Q) :
    bit P + bit Q = 0 := by
  classical
  have htwo : (2 : ZMod 2) = 0 := by decide
  by_cases hP : P <;> by_cases hQ : Q
  · simpa [bit, hP, hQ] using htwo
  · exact False.elim (hQ (hPQ.mp hP))
  · exact False.elim (hP (hPQ.mpr hQ))
  · simp [bit, hP, hQ]

/-- Opposite truth values add to one modulo two. -/
theorem bit_add_bit_eq_one_of_xor
    {P Q : Prop}
    (hPQ : P ↔ ¬ Q) :
    bit P + bit Q = 1 := by
  classical
  by_cases hP : P <;> by_cases hQ : Q
  · exact False.elim ((hPQ.mp hP) hQ)
  · norm_num [bit, hP, hQ]
  · norm_num [bit, hP, hQ]
  · exact False.elim (hP (hPQ.mpr hQ))

/-- Mod-two indicator of the selected side of the fundamental primal cut. -/
noncomputable def primalSideBit
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (v : V) : ZMod 2 :=
  bit (InDeletedPrimalLeft T d v)

/-- Mod-two indicator that the old face of a dart lies in one selected
component of an old dual forest. -/
noncomputable def faceComponentBit
    (R : RotationSystem G)
    (F : SimpleGraph R.Face)
    (root : R.Face)
    (q : G.Dart) : ZMod 2 :=
  bit (F.Reachable root (R.faceOfDart q))

/-- The mod-two crossing weight of one oriented host dart. -/
noncomputable def dartCutWeight
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d q : G.Dart) : ZMod 2 :=
  primalSideBit R T d q.fst +
    primalSideBit R T d q.snd

/-- A noncrossing dart has zero cut weight. -/
theorem dartCutWeight_eq_zero_of_not_crosses
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d q : G.Dart)
    (hcross : ¬ DartCrossesDeletedPrimalCut T d q) :
    dartCutWeight R T d q = 0 := by
  classical
  have htwo : (2 : ZMod 2) = 0 := by decide
  unfold dartCutWeight primalSideBit
  unfold DartCrossesDeletedPrimalCut at hcross
  by_cases hfst : InDeletedPrimalLeft T d q.fst <;>
    by_cases hsnd : InDeletedPrimalLeft T d q.snd
  · simpa [bit, hfst, hsnd] using htwo
  · exact False.elim (hcross (by tauto))
  · exact False.elim (hcross (by tauto))
  · simp [bit, hfst, hsnd]

/-- A crossing dart has cut weight one. -/
theorem dartCutWeight_eq_one_of_crosses
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d q : G.Dart)
    (hcross : DartCrossesDeletedPrimalCut T d q) :
    dartCutWeight R T d q = 1 := by
  classical
  unfold dartCutWeight primalSideBit
  unfold DartCrossesDeletedPrimalCut at hcross
  by_cases hfst : InDeletedPrimalLeft T d q.fst <;>
    by_cases hsnd : InDeletedPrimalLeft T d q.snd
  · exact False.elim ((hcross.mp hfst) hsnd)
  · norm_num [bit, hfst, hsnd]
  · norm_num [bit, hfst, hsnd]
  · exact False.elim (hfst (hcross.mpr hsnd))

/-- Weight of one dart for the component-boundary parity calculation. -/
noncomputable def componentCutWeight
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (F : SimpleGraph R.Face)
    (root : R.Face)
    (q : G.Dart) : ZMod 2 :=
  faceComponentBit R F root q *
    dartCutWeight R T d q

@[simp]
theorem faceComponentBit_facePerm
    (R : RotationSystem G)
    (F : SimpleGraph R.Face)
    (root : R.Face)
    (q : G.Dart) :
    faceComponentBit R F root (R.facePerm q) =
      faceComponentBit R F root q := by
  unfold faceComponentBit
  rw [R.faceOfDart_facePerm]

/-- The total cut-crossing weight around every union of old face orbits is zero
modulo two. -/
theorem sum_componentCutWeight_eq_zero
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (F : SimpleGraph R.Face)
    (root : R.Face) :
    (∑ q : G.Dart,
      componentCutWeight R T d F root q) = 0 := by
  classical

  let A : ZMod 2 :=
    ∑ q : G.Dart,
      faceComponentBit R F root q *
        primalSideBit R T d q.fst

  have hsnd :
      (∑ q : G.Dart,
        faceComponentBit R F root q *
          primalSideBit R T d q.snd) = A := by
    calc
      (∑ q : G.Dart,
          faceComponentBit R F root q *
            primalSideBit R T d q.snd) =
        ∑ q : G.Dart,
          faceComponentBit R F root q *
            primalSideBit R T d (R.facePerm q).fst := by
              apply Fintype.sum_congr
              intro q
              rw [R.facePerm_fst]

      _ =
        ∑ q : G.Dart,
          faceComponentBit R F root (R.facePerm q) *
            primalSideBit R T d (R.facePerm q).fst := by
              apply Fintype.sum_congr
              intro q
              rw [faceComponentBit_facePerm]

      _ = A := by
        exact
          Fintype.sum_equiv
            R.facePerm
            (fun q : G.Dart =>
              faceComponentBit R F root (R.facePerm q) *
                primalSideBit R T d (R.facePerm q).fst)
            (fun q : G.Dart =>
              faceComponentBit R F root q *
                primalSideBit R T d q.fst)
            (fun _ => rfl)

  calc
    (∑ q : G.Dart,
        componentCutWeight R T d F root q) =
      (∑ q : G.Dart,
          faceComponentBit R F root q *
            primalSideBit R T d q.fst) +
        (∑ q : G.Dart,
          faceComponentBit R F root q *
            primalSideBit R T d q.snd) := by
      unfold componentCutWeight dartCutWeight
      simp_rw [mul_add]
      exact Finset.sum_add_distrib

    _ = A + A := by
      rw [hsnd]


    _ = 0 := by
      have htwo : (2 : ZMod 2) = 0 := by decide
      calc
        A + A = 2 * A := by ring
        _ = 0 := by rw [htwo, zero_mul]

/-- Contribution of the two orientations of one unoriented host edge. -/
noncomputable def edgePairCutContribution
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (F : SimpleGraph R.Face)
    (root : R.Face)
    (e : G.edgeSet) : ZMod 2 :=
  componentCutWeight R T d F root
      (chosenDartOfEdge G e) +
    componentCutWeight R T d F root
      (chosenDartOfEdge G e).symm

/-- Reindex the total dart sum by unoriented host edges and their two
orientations. -/
theorem sum_componentCutWeight_eq_sum_edgePair
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (F : SimpleGraph R.Face)
    (root : R.Face) :
    (∑ q : G.Dart,
      componentCutWeight R T d F root q) =
    ∑ e : G.edgeSet,
      edgePairCutContribution R T d F root e := by
  classical

  calc
    (∑ q : G.Dart,
        componentCutWeight R T d F root q) =
      ∑ p : G.edgeSet × Bool,
        componentCutWeight R T d F root
          (edgeBoolDartEquiv G p) := by
      exact
        (Fintype.sum_equiv
          (edgeBoolDartEquiv G)
          (fun p : G.edgeSet × Bool =>
            componentCutWeight R T d F root
              (edgeBoolDartEquiv G p))
          (fun q : G.Dart =>
            componentCutWeight R T d F root q)
          (fun _ => rfl)).symm

    _ =
      ∑ e : G.edgeSet,
        ∑ b : Bool,
          componentCutWeight R T d F root
            (edgeBoolDartEquiv G (e, b)) := by
      rw [Fintype.sum_prod_type]

    _ =
      ∑ e : G.edgeSet,
        edgePairCutContribution R T d F root e := by
      apply Fintype.sum_congr
      intro e
      rw [Fintype.sum_bool]
      simp [edgePairCutContribution, add_comm]

/-- If the chosen orientation of an edge does not cross the primal cut, its
pair contribution vanishes. -/
theorem edgePairCutContribution_eq_zero_of_not_crosses
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (F : SimpleGraph R.Face)
    (root : R.Face)
    (e : G.edgeSet)
    (hcross :
      ¬ DartCrossesDeletedPrimalCut T d
        (chosenDartOfEdge G e)) :
    edgePairCutContribution R T d F root e = 0 := by
  unfold edgePairCutContribution componentCutWeight
  rw [dartCutWeight_eq_zero_of_not_crosses R T d _ hcross]
  have hcrossSymm :
      ¬ DartCrossesDeletedPrimalCut T d
        (chosenDartOfEdge G e).symm := by
    intro hs
    exact hcross
      ((dartCrossesDeletedPrimalCut_symm
        R T d (chosenDartOfEdge G e)).1 hs)
  rw [dartCutWeight_eq_zero_of_not_crosses R T d _ hcrossSymm]
  simp

/-- For a crossing edge, its pair contribution is the sum of the two incident
face-component bits. -/
theorem edgePairCutContribution_eq_faceBits_of_crosses
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (F : SimpleGraph R.Face)
    (root : R.Face)
    (e : G.edgeSet)
    (hcross :
      DartCrossesDeletedPrimalCut T d
        (chosenDartOfEdge G e)) :
    edgePairCutContribution R T d F root e =
      faceComponentBit R F root (chosenDartOfEdge G e) +
        faceComponentBit R F root
          (chosenDartOfEdge G e).symm := by
  unfold edgePairCutContribution componentCutWeight
  rw [dartCutWeight_eq_one_of_crosses R T d _ hcross]
  have hcrossSymm :
      DartCrossesDeletedPrimalCut T d
        (chosenDartOfEdge G e).symm :=
    (dartCrossesDeletedPrimalCut_symm R T d
      (chosenDartOfEdge G e)).2 hcross
  rw [dartCutWeight_eq_one_of_crosses R T d _ hcrossSymm]
  simp

/-- If the two incident old faces of an edge lie in the same selected forest
component, its pair contribution vanishes. -/
theorem edgePairCutContribution_eq_zero_of_face_reachable_iff
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (F : SimpleGraph R.Face)
    (root : R.Face)
    (e : G.edgeSet)
    (hfaces :
      F.Reachable root
          (R.faceOfDart (chosenDartOfEdge G e)) ↔
        F.Reachable root
          (R.faceOfDart (chosenDartOfEdge G e).symm)) :
    edgePairCutContribution R T d F root e = 0 := by
  by_cases hcross :
      DartCrossesDeletedPrimalCut T d
        (chosenDartOfEdge G e)
  · rw [edgePairCutContribution_eq_faceBits_of_crosses
      R T d F root e hcross]
    unfold faceComponentBit
    exact bit_add_bit_eq_zero_of_iff hfaces
  · exact edgePairCutContribution_eq_zero_of_not_crosses
      R T d F root e hcross

/-- The chosen orientation of an inverse-partition dual edge represents the
same old face pair as that dual edge. -/
theorem chosenDartOfDualPartition_face_pair
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (t : T.dualTree.edgeSet) :
    (t : Sym2 R.Face) =
      s(R.faceOfDart
          (chosenDartOfEdge G
            (T.edgePartition.symm (Sum.inr t))),
        R.faceOfDart
          (chosenDartOfEdge G
            (T.edgePartition.symm (Sum.inr t))).symm) := by
  let e : G.edgeSet :=
    T.edgePartition.symm (Sum.inr t)

  have hpart : T.edgePartition e = Sum.inr t := T.edgePartition.apply_symm_apply (Sum.inr t)

  obtain ⟨q, hqedge, hqfaces⟩ :=
    T.dual_part_is_face_edge e t hpart

  have hchosen :
      (chosenDartOfEdge G e).edge = q.edge := by
    rw [chosenDartOfEdge_edge]
    exact hqedge.symm

  rcases
      (SimpleGraph.dart_edge_eq_iff
        (chosenDartOfEdge G e) q).mp hchosen with
    hq | hq
  · simpa [e, hq] using hqfaces
  · simpa [e, hq, Sym2.eq_swap] using hqfaces

/-- Every old dual edge other than the promoted edge has zero contribution in
one component of the cut old dual tree. -/
theorem dual_edgePairCutContribution_eq_zero_of_ne_promoted
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (X : ConnectedPrimalExchangeData R T d)
    (root : R.Face)
    (t : T.dualTree.edgeSet)
    (ht : t ≠ X.promotedDualEdge) :
    edgePairCutContribution R T d
        (primalConnectedCutDualForest R T d X)
        root
        (T.edgePartition.symm (Sum.inr t)) = 0 := by
  let q : G.Dart :=
    chosenDartOfEdge G
      (T.edgePartition.symm (Sum.inr t))

  have hpair :
      (t : Sym2 R.Face) =
        s(R.faceOfDart q, R.faceOfDart q.symm) := by
    simpa [q] using
      chosenDartOfDualPartition_face_pair R T t

  have hadjOld :
      T.dualTree.Adj
        (R.faceOfDart q)
        (R.faceOfDart q.symm) := by
    simpa [hpair] using t.2

  have hadjForest :
      (primalConnectedCutDualForest R T d X).Adj
        (R.faceOfDart q)
        (R.faceOfDart q.symm) := by
    change
      (T.dualTree.deleteEdges
        ({(X.promotedDualEdge : Sym2 R.Face)} :
          Set (Sym2 R.Face))).Adj
        (R.faceOfDart q)
        (R.faceOfDart q.symm)
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨hadjOld, ?_⟩
    intro hmem
    apply ht
    apply Subtype.ext
    have hEq :
        s(R.faceOfDart q, R.faceOfDart q.symm) =
          (X.promotedDualEdge : Sym2 R.Face) := by
      simpa using hmem
    exact hpair.trans hEq

  have hreachIff :
      (primalConnectedCutDualForest R T d X).Reachable
          root (R.faceOfDart q) ↔
        (primalConnectedCutDualForest R T d X).Reachable
          root (R.faceOfDart q.symm) := by
    constructor
    · intro h
      exact h.trans hadjForest.reachable
    · intro h
      exact h.trans hadjForest.symm.reachable

  exact
    edgePairCutContribution_eq_zero_of_face_reachable_iff
      R T d
      (primalConnectedCutDualForest R T d X)
      root
      (T.edgePartition.symm (Sum.inr t))
      (by simpa [q] using hreachIff)

/-- Every old primal-tree edge other than the deleted one has zero contribution
because it does not cross the fundamental cut. -/
theorem primal_edgePairCutContribution_eq_zero_of_ne_deleted
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (tp : T.primalTree.edgeSet)
    (hpart : T.edgePartition (dartHostEdge d) = Sum.inl tp)
    (F : SimpleGraph R.Face)
    (root : R.Face)
    (t : T.primalTree.edgeSet)
    (ht : t ≠ tp) :
    edgePairCutContribution R T d F root
        (T.edgePartition.symm (Sum.inl t)) = 0 := by
  let e : G.edgeSet :=
    T.edgePartition.symm (Sum.inl t)
  let q : G.Dart := chosenDartOfEdge G e

  have hePart : T.edgePartition e = Sum.inl t :=
    T.edgePartition.apply_symm_apply (Sum.inl t)

  have heVal : (e : Sym2 V) = (t : Sym2 V) :=
    T.primal_part_preserves_edge e t hePart

  have hqPrimal :
      T.primalTree.Adj q.fst q.snd := by
    have hmem : q.edge ∈ T.primalTree.edgeSet := by
      rw [chosenDartOfEdge_edge, heVal]
      exact t.2
    simpa using hmem

  have htVal : (tp : Sym2 V) = d.edge :=
    primal_partition_edge_value R T d tp hpart

  have hqne : q.edge ≠ d.edge := by
    intro hEq
    apply ht
    apply Subtype.ext
    calc
      (t : Sym2 V) = (e : Sym2 V) := heVal.symm
      _ = q.edge := (chosenDartOfEdge_edge G e).symm
      _ = d.edge := hEq
      _ = (tp : Sym2 V) := htVal.symm

  have hnotcross :
      ¬ DartCrossesDeletedPrimalCut T d q :=
    not_crosses_of_old_primal_of_ne_deleted
      R T d q hqPrimal hqne

  exact
    edgePairCutContribution_eq_zero_of_not_crosses
      R T d F root e (by simpa [q, e] using hnotcross)

/-- Under the contrary assumption that the two deleted incident faces lie in
one cut-dual component, the deleted primal edge contributes zero. -/
theorem deleted_primal_edgePairCutContribution_eq_zero
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (tp : T.primalTree.edgeSet)
    (hpart : T.edgePartition (dartHostEdge d) = Sum.inl tp)
    (X : ConnectedPrimalExchangeData R T d)
    (hbad :
      (primalConnectedCutDualForest R T d X).Reachable
        (R.faceOfDart d)
        (R.faceOfDart d.symm)) :
    edgePairCutContribution R T d
        (primalConnectedCutDualForest R T d X)
        (R.faceOfDart d)
        (T.edgePartition.symm (Sum.inl tp)) = 0 := by
  classical

  let e : G.edgeSet :=
    T.edgePartition.symm (Sum.inl tp)
  let q : G.Dart := chosenDartOfEdge G e

  have heEq : e = dartHostEdge d := by
    apply T.edgePartition.injective
    rw [T.edgePartition.apply_symm_apply]
    exact hpart.symm

  have hqedge : q.edge = d.edge := by
    rw [chosenDartOfEdge_edge]
    simp [e, heEq, dartHostEdge]

  have horient : q = d ∨ q = d.symm :=
    (SimpleGraph.dart_edge_eq_iff q d).mp hqedge

  have hleft :
      (primalConnectedCutDualForest R T d X).Reachable
        (R.faceOfDart d) (R.faceOfDart q) := by
    rcases horient with hqd | hqd
    · rw [hqd]

    · rw [hqd]
      exact hbad

  have hright :
      (primalConnectedCutDualForest R T d X).Reachable
        (R.faceOfDart d) (R.faceOfDart q.symm) := by
    rcases horient with hqd | hqd
    · rw [hqd]
      exact hbad
    · rw [hqd]
      simp

  exact
    edgePairCutContribution_eq_zero_of_face_reachable_iff
      R T d
      (primalConnectedCutDualForest R T d X)
      (R.faceOfDart d)
      e
      (by
        change
          (primalConnectedCutDualForest R T d X).Reachable
              (R.faceOfDart d) (R.faceOfDart q) ↔
            (primalConnectedCutDualForest R T d X).Reachable
              (R.faceOfDart d) (R.faceOfDart q.symm)
        exact iff_of_true hleft hright)

/-- The promoted old dual edge is the unique edge-pair contributing one to the
selected cut-dual component. -/
theorem promoted_dual_edgePairCutContribution_eq_one
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (X : ConnectedPrimalExchangeData R T d) :
    edgePairCutContribution R T d
        (primalConnectedCutDualForest R T d X)
        (R.faceOfDart d)
        (T.edgePartition.symm
          (Sum.inr X.promotedDualEdge)) = 1 := by
  classical
  let e : G.edgeSet :=
    T.edgePartition.symm (Sum.inr X.promotedDualEdge)
  let q : G.Dart := chosenDartOfEdge G e

  have heEq :
      e =
        (⟨X.promotedDart.edge, X.promotedDart.edge_mem⟩ :
          G.edgeSet) := by
    apply T.edgePartition.injective
    rw [T.edgePartition.apply_symm_apply]
    exact X.promoted_partition.symm

  have hqedge : q.edge = X.promotedDart.edge := by
    rw [chosenDartOfEdge_edge]
    simp [e, heEq]

  have hqcross : DartCrossesDeletedPrimalCut T d q := by
    rcases
        (SimpleGraph.dart_edge_eq_iff q X.promotedDart).mp hqedge with
      hq | hq
    · simpa [hq] using X.promoted_crosses
    · simpa [hq] using
        (dartCrossesDeletedPrimalCut_symm
          R T d X.promotedDart).2 X.promoted_crosses

  have hpair :
      (X.promotedDualEdge : Sym2 R.Face) =
        s(R.faceOfDart q, R.faceOfDart q.symm) := by
    simpa [q, e] using
      chosenDartOfDualPartition_face_pair
        R T X.promotedDualEdge

  have hadjOld :
      T.dualTree.Adj
        (R.faceOfDart q)
        (R.faceOfDart q.symm) := by
    simpa [hpair] using X.promotedDualEdge.2

  have hnot :
      ¬ (primalConnectedCutDualForest R T d X).Reachable
          (R.faceOfDart q)
          (R.faceOfDart q.symm) := by
    have hbridge :
        T.dualTree.IsBridge
          s(R.faceOfDart q, R.faceOfDart q.symm) :=
      (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp
        T.dualTree_isTree.isAcyclic) hadjOld

    have h := (SimpleGraph.isBridge_iff.mp hbridge).2
    change
      ¬ (T.dualTree.deleteEdges
          ({(X.promotedDualEdge : Sym2 R.Face)} :
            Set (Sym2 R.Face))).Reachable
          (R.faceOfDart q)
          (R.faceOfDart q.symm)
    simpa [hpair] using h

  have hcover :
      (primalConnectedCutDualForest R T d X).Reachable
          (R.faceOfDart q) (R.faceOfDart d) ∨
        (primalConnectedCutDualForest R T d X).Reachable
          (R.faceOfDart q.symm) (R.faceOfDart d) := by
    have h :=
      TreeEdgeContraction.deleteEdge_reachable_left_or_right
        T.dualTree_isTree hadjOld (R.faceOfDart d)
    simpa [primalConnectedCutDualForest,
      TreeEdgeContraction.deleteTreeEdgeGraph, hpair] using h

  have hxor :
      (primalConnectedCutDualForest R T d X).Reachable
          (R.faceOfDart d) (R.faceOfDart q) ↔
        ¬ (primalConnectedCutDualForest R T d X).Reachable
          (R.faceOfDart d) (R.faceOfDart q.symm) := by
    constructor
    · intro hleft hright
      exact hnot (hleft.symm.trans hright)
    · intro hnotright
      rcases hcover with hleft | hright
      · exact hleft.symm
      · exact False.elim (hnotright hright.symm)

  rw [edgePairCutContribution_eq_faceBits_of_crosses
    R T d
    (primalConnectedCutDualForest R T d X)
    (R.faceOfDart d)
    e]
  · unfold faceComponentBit
    exact bit_add_bit_eq_one_of_xor hxor
  · simpa [e, q] using hqcross

end FundamentalCutDualParity

/-- Fundamental-cut/dual-path theorem for the promoted exchange edge. -/
theorem promotedDualEdgeSeparatesDeletedIncidentFaces_of_primal_partition
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (tp : T.primalTree.edgeSet)
    (hpart : T.edgePartition (dartHostEdge d) = Sum.inl tp)
    (X : ConnectedPrimalExchangeData R T d) :
    PromotedDualEdgeSeparatesDeletedIncidentFaces R T d X := by
  classical
  intro hbad

  let F : SimpleGraph R.Face :=
    primalConnectedCutDualForest R T d X
  let root : R.Face := R.faceOfDart d

  have hzero :
      (∑ e : G.edgeSet,
        FundamentalCutDualParity.edgePairCutContribution
          R T d F root e) = 0 := by
    rw [← FundamentalCutDualParity.sum_componentCutWeight_eq_sum_edgePair
      R T d F root]
    exact FundamentalCutDualParity.sum_componentCutWeight_eq_zero
      R T d F root

  have hpartition :
      (∑ e : G.edgeSet,
        FundamentalCutDualParity.edgePairCutContribution
          R T d F root e) =
      ∑ z : T.primalTree.edgeSet ⊕ T.dualTree.edgeSet,
        FundamentalCutDualParity.edgePairCutContribution
          R T d F root (T.edgePartition.symm z) := by
    exact
      Fintype.sum_equiv
        T.edgePartition
        (fun e : G.edgeSet =>
          FundamentalCutDualParity.edgePairCutContribution
            R T d F root e)
        (fun z : T.primalTree.edgeSet ⊕ T.dualTree.edgeSet =>
          FundamentalCutDualParity.edgePairCutContribution
            R T d F root (T.edgePartition.symm z))
        (fun e => by simp)

  have hprimal :
      (∑ t : T.primalTree.edgeSet,
        FundamentalCutDualParity.edgePairCutContribution
          R T d F root
          (T.edgePartition.symm (Sum.inl t))) = 0 := by
    apply Fintype.sum_eq_zero
    intro t
    by_cases ht : t = tp
    · subst t
      simpa [F, root] using
        FundamentalCutDualParity.deleted_primal_edgePairCutContribution_eq_zero
          R T d tp hpart X hbad
    · exact
        FundamentalCutDualParity.primal_edgePairCutContribution_eq_zero_of_ne_deleted
          R T d tp hpart F root t ht

  have hdual :
      (∑ t : T.dualTree.edgeSet,
        FundamentalCutDualParity.edgePairCutContribution
          R T d F root
          (T.edgePartition.symm (Sum.inr t))) = 1 := by
    calc
      (∑ t : T.dualTree.edgeSet,
          FundamentalCutDualParity.edgePairCutContribution
            R T d F root
            (T.edgePartition.symm (Sum.inr t))) =
        FundamentalCutDualParity.edgePairCutContribution
          R T d F root
          (T.edgePartition.symm
            (Sum.inr X.promotedDualEdge)) := by
          apply Fintype.sum_eq_single X.promotedDualEdge
          intro t ht
          exact
            FundamentalCutDualParity.dual_edgePairCutContribution_eq_zero_of_ne_promoted
              R T d X root t ht

      _ = 1 := by
        simpa [F, root] using
          FundamentalCutDualParity.promoted_dual_edgePairCutContribution_eq_one
            R T d X

  have hone :
      (∑ e : G.edgeSet,
        FundamentalCutDualParity.edgePairCutContribution
          R T d F root e) = 1 := by
    rw [hpartition]
    rw [Fintype.sum_sum_type]
    rw [hprimal, hdual]
    norm_num

  rw [hzero] at hone
  exact zero_ne_one hone

/-- The promoted dual edge separates the two faces incident with the deleted edge. -/
theorem promotedDualEdgeSeparatesDeletedIncidentFaces
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (tp : T.primalTree.edgeSet)
    (hpart : T.edgePartition (dartHostEdge d) = Sum.inl tp)
    (hconn : (DeletedHostGraph G d).Connected) :
    PromotedDualEdgeSeparatesDeletedIncidentFaces
      R T d
      (connectedPrimalExchangeData R T d tp hpart hconn) :=
  promotedDualEdgeSeparatesDeletedIncidentFaces_of_primal_partition
    R T d tp hpart
    (connectedPrimalExchangeData R T d tp hpart hconn)

end OneEdgeTreeCotree
end FiveColor
end GraphFormalization

/-!
## Complete certificate in the connected primal branch
-/

namespace GraphFormalization

universe u

open SimpleGraph

namespace FiveColor
namespace OneEdgeTreeCotree

open OneEdgeRotation

variable {V : Type u} {G : SimpleGraph V}

/-- Split one distinguished element from a type as a left `PUnit` summand. -/
noncomputable def splitPointPUnitEquiv
    {A : Type u}
    [DecidableEq A]
    (a : A) :
    A ≃ PUnit.{u + 1} ⊕ {x : A // x ≠ a} := by
  classical
  refine
    { toFun := fun x =>
        if hx : x = a then
          Sum.inl PUnit.unit
        else
          Sum.inr ⟨x, hx⟩
      invFun := fun z =>
        match z with
        | Sum.inl _ => a
        | Sum.inr x => x.1
      left_inv := ?_
      right_inv := ?_ }
  · intro x
    by_cases hx : x = a
    · simp [hx]
    · simp [hx]
  · intro z
    cases z with
    | inl u =>
        cases u
        simp
    | inr x =>
        simp [x.2]

/-- Source type for the new primal-tree edge equivalence. -/
abbrev PrimalExchangeEdgeSource
    {G : SimpleGraph V}
    {R : RotationSystem G}
    (T : R.TreeCotreeCertificate)
    (tp : T.primalTree.edgeSet) :=
  {t : T.primalTree.edgeSet // t ≠ tp} ⊕ PUnit.{u + 1}

/-- Map the surviving old primal edges and the promoted edge to the exchanged
primal tree. -/
def primalExchangeEdgeMap
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (tp : T.primalTree.edgeSet)
    (hpart : T.edgePartition (dartHostEdge d) = Sum.inl tp)
    (X : ConnectedPrimalExchangeData R T d) :
    PrimalExchangeEdgeSource T tp →
      (exchangedPrimalTree T d X.promotedDart).edgeSet
  | Sum.inl t => by
      refine ⟨(t.1 : Sym2 V), ?_⟩

      have hOld :
          (t.1 : Sym2 V) ∈
            (deletedPrimalForest T d).edgeSet := by
        rw [deletedPrimalForest,
          SimpleGraph.edgeSet_deleteEdges,
          Set.mem_diff, Set.mem_singleton_iff]
        refine ⟨t.1.2, ?_⟩
        intro hEq
        apply t.2
        apply Subtype.ext
        calc
          (t.1 : Sym2 V) = d.edge := hEq
          _ = (tp : Sym2 V) :=
            (primal_partition_edge_value
              R T d tp hpart).symm

      have hsubset :
          (deletedPrimalForest T d).edgeSet ⊆
            (exchangedPrimalTree
              T d X.promotedDart).edgeSet := by
        intro z hz
        revert hz
        refine Sym2.inductionOn z ?_
        intro a b hab
        have habOld :
            (deletedPrimalForest T d).Adj a b := by
          simpa using hab
        have habNew :
            (exchangedPrimalTree
              T d X.promotedDart).Adj a b := by
          rw [exchangedPrimalTree, SimpleGraph.sup_adj]
          exact Or.inl habOld
        simpa using habNew

      exact hsubset hOld

  | Sum.inr _ => by
      refine ⟨X.promotedDart.edge, ?_⟩
      change
        (exchangedPrimalTree T d X.promotedDart).Adj
          X.promotedDart.fst X.promotedDart.snd
      rw [exchangedPrimalTree, SimpleGraph.sup_adj]
      right
      exact
        (SimpleGraph.edge_adj
          X.promotedDart.fst X.promotedDart.snd
          X.promotedDart.fst X.promotedDart.snd).2
          ⟨Or.inl ⟨rfl, rfl⟩,
            X.promotedDart.adj.ne⟩

@[simp]
theorem primalExchangeEdgeMap_inl_coe
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (tp : T.primalTree.edgeSet)
    (hpart : T.edgePartition (dartHostEdge d) = Sum.inl tp)
    (X : ConnectedPrimalExchangeData R T d)
    (t : {t : T.primalTree.edgeSet // t ≠ tp}) :
    (primalExchangeEdgeMap R T d tp hpart X (Sum.inl t) :
      Sym2 V) = (t.1 : Sym2 V) :=
  rfl

@[simp]
theorem primalExchangeEdgeMap_inr_coe
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (tp : T.primalTree.edgeSet)
    (hpart : T.edgePartition (dartHostEdge d) = Sum.inl tp)
    (X : ConnectedPrimalExchangeData R T d)
    (u : PUnit.{u + 1}) :
    (primalExchangeEdgeMap R T d tp hpart X (Sum.inr u) :
      Sym2 V) = X.promotedDart.edge :=
  rfl

/-- The preceding map is injective. -/
theorem primalExchangeEdgeMap_injective
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (tp : T.primalTree.edgeSet)
    (hpart : T.edgePartition (dartHostEdge d) = Sum.inl tp)
    (X : ConnectedPrimalExchangeData R T d) :
    Function.Injective
      (primalExchangeEdgeMap R T d tp hpart X) := by
  intro a b hab

  cases a with
  | inl a =>
      cases b with
      | inl b =>
          have habEdge :
              (a.1 : Sym2 V) = (b.1 : Sym2 V) := by
            have h := congrArg Subtype.val hab
            change
              (a.1 : Sym2 V) =
                (b.1 : Sym2 V) at h
            exact h

          have habOld :
              a.1 = b.1 := Subtype.ext habEdge

          have habSub :
              a = b := Subtype.ext habOld

          subst b
          rfl

      | inr b =>
          exfalso

          have hval :
              (a.1 : Sym2 V) =
                X.promotedDart.edge := by
            have h := congrArg Subtype.val hab
            change
              (a.1 : Sym2 V) =
                X.promotedDart.edge at h
            exact h

          apply crossing_edge_not_oldPrimal
            R T d X.promotedDart
            X.promoted_ne_deleted
            X.promoted_crosses

          rw [← hval]
          exact a.1.2

  | inr a =>
      cases b with
      | inl b =>
          exfalso

          have hval :
              X.promotedDart.edge =
                (b.1 : Sym2 V) := by
            have h := congrArg Subtype.val hab
            change
              X.promotedDart.edge =
                (b.1 : Sym2 V) at h
            exact h

          apply crossing_edge_not_oldPrimal
            R T d X.promotedDart
            X.promoted_ne_deleted
            X.promoted_crosses

          rw [hval]
          exact b.1.2

      | inr b =>
          cases a
          cases b
          rfl

/-- Every edge of the exchanged primal tree is either a surviving old primal
edge or the promoted crossing edge. -/
theorem primalExchangeEdgeMap_surjective
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (tp : T.primalTree.edgeSet)
    (hpart : T.edgePartition (dartHostEdge d) = Sum.inl tp)
    (X : ConnectedPrimalExchangeData R T d) :
    Function.Surjective
      (primalExchangeEdgeMap R T d tp hpart X) := by
  intro e
  rcases e with ⟨e, he⟩
  revert he
  refine Sym2.inductionOn e ?_
  intro a b hab
  have hab' :
      (exchangedPrimalTree T d X.promotedDart).Adj a b := by
    simpa using hab
  rw [exchangedPrimalTree, SimpleGraph.sup_adj] at hab'
  rcases hab' with hold | hprom
  · have holdData :=
      (SimpleGraph.deleteEdges_adj.mp hold)
    let tOld : T.primalTree.edgeSet :=
      ⟨s(a, b), by simpa using holdData.1⟩
    have hne : tOld ≠ tp := by
      intro hEq
      have hval := congrArg Subtype.val hEq
      have htp := primal_partition_edge_value R T d tp hpart
      exact holdData.2 (by simpa [tOld, htp] using hval)
    refine ⟨Sum.inl ⟨tOld, hne⟩, ?_⟩
    apply Subtype.ext
    rfl

  · have horient :=
      (SimpleGraph.edge_adj
        X.promotedDart.fst X.promotedDart.snd a b).mp hprom
    rcases horient.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨Sum.inr PUnit.unit, ?_⟩
      apply Subtype.ext
      rfl
    · refine ⟨Sum.inr PUnit.unit, ?_⟩
      apply Subtype.ext
      change
        s(X.promotedDart.toProd.1, X.promotedDart.toProd.2) =
          s(X.promotedDart.toProd.2, X.promotedDart.toProd.1)
      exact Sym2.eq_swap

/-- Exact equivalence from surviving old primal edges plus the promoted edge to
the exchanged primal-tree edges. -/
noncomputable def primalExchangeEdgeEquiv
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (tp : T.primalTree.edgeSet)
    (hpart : T.edgePartition (dartHostEdge d) = Sum.inl tp)
    (X : ConnectedPrimalExchangeData R T d) :
    PrimalExchangeEdgeSource T tp ≃
      (exchangedPrimalTree T d X.promotedDart).edgeSet :=
  Equiv.ofBijective
    (primalExchangeEdgeMap R T d tp hpart X)
    ⟨primalExchangeEdgeMap_injective R T d tp hpart X,
      primalExchangeEdgeMap_surjective R T d tp hpart X⟩

/-- Rearrange the raw primal-branch partition so that the promoted old dual
edge is moved to the new primal side. -/
noncomputable def primalConnectedRawRepartition
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (tp : T.primalTree.edgeSet)
    (hpart : T.edgePartition (dartHostEdge d) = Sum.inl tp)
    (X : ConnectedPrimalExchangeData R T d) :
    (DeletedHostGraph G d).edgeSet ≃
      (PrimalExchangeEdgeSource T tp ⊕
        {t : T.dualTree.edgeSet //
          t ≠ X.promotedDualEdge}) := by
  classical
  exact
    (primalBranchSurvivingPartition R T d tp hpart).trans
    ((Equiv.sumCongr
      (Equiv.refl {t : T.primalTree.edgeSet // t ≠ tp})
      (splitPointPUnitEquiv X.promotedDualEdge)).trans
    (Equiv.sumAssoc
      {t : T.primalTree.edgeSet // t ≠ tp}
      PUnit.{u + 1}
      {t : T.dualTree.edgeSet //
        t ≠ X.promotedDualEdge}).symm)

/-- Final edge partition in the connected primal branch. -/
noncomputable def primalConnectedDeletionEdgePartition
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (tp : T.primalTree.edgeSet)
    (hpart : T.edgePartition (dartHostEdge d) = Sum.inl tp)
    (X : ConnectedPrimalExchangeData R T d)
    (hseparated :
      PromotedDualEdgeSeparatesDeletedIncidentFaces R T d X) :
    (DeletedHostGraph G d).edgeSet ≃
      ((exchangedPrimalTree T d X.promotedDart).edgeSet ⊕
        (primalConnectedDeletionDualTree
          R T d X
          (deletedIncidentFaces_ne_of_promotedDualEdge_separates
            R T d X hseparated)).edgeSet) :=
  (primalConnectedRawRepartition
      R T d tp hpart X).trans
    (Equiv.sumCongr
      (primalExchangeEdgeEquiv R T d tp hpart X)
      (primalConnectedRemainingDualEdgeEquiv_of_separated
        R T d X hseparated))

/-- Raw primal branch, old-primal output: recover the underlying host edge. -/
theorem primalBranchSurvivingPartition_primal_value
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (tp : T.primalTree.edgeSet)
    (hpart : T.edgePartition (dartHostEdge d) = Sum.inl tp)
    (e : (DeletedHostGraph G d).edgeSet)
    (t : {t : T.primalTree.edgeSet // t ≠ tp})
    (heq :
      primalBranchSurvivingPartition R T d tp hpart e =
        Sum.inl t) :
    (e : Sym2 V) = (t.1 : Sym2 V) := by
  let E₁ :
      {z : T.primalTree.edgeSet ⊕ T.dualTree.edgeSet //
        z ≠ T.edgePartition (dartHostEdge d)} ≃
      {z : T.primalTree.edgeSet ⊕ T.dualTree.edgeSet //
        z ≠ Sum.inl tp} :=
    Equiv.subtypeEquivRight (fun z => by rw [hpart])

  let E₂ := sumAwayInlEquiv
    (β := T.dualTree.edgeSet) tp

  change
    E₂ (E₁ (survivingOldPartition R T d e)) =
      Sum.inl t at heq

  have hPulled := congrArg
    (fun z => (E₁.symm (E₂.symm z)).1) heq

  simp only [Equiv.symm_apply_apply] at hPulled

  have hOld :
      T.edgePartition
          ((deletedHostEdgeSetEquiv G d e).1) =
        Sum.inl t.1 := by
    simpa [survivingOldPartition,
      equivAwayPoint] using hPulled

  have hval :=
    T.primal_part_preserves_edge
      ((deletedHostEdgeSetEquiv G d e).1)
      t.1 hOld

  simpa [deletedHostEdgeSetEquiv] using hval

/-- Raw primal branch, old-dual output: recover the original dual edge. -/
theorem primalBranchSurvivingPartition_dual_value
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (tp : T.primalTree.edgeSet)
    (hpart : T.edgePartition (dartHostEdge d) = Sum.inl tp)
    (e : (DeletedHostGraph G d).edgeSet)
    (t : T.dualTree.edgeSet)
    (heq :
      primalBranchSurvivingPartition R T d tp hpart e =
        Sum.inr t) :
    T.edgePartition
        ((deletedHostEdgeSetEquiv G d e).1) =
      Sum.inr t := by
  let E₁ :
      {z : T.primalTree.edgeSet ⊕ T.dualTree.edgeSet //
        z ≠ T.edgePartition (dartHostEdge d)} ≃
      {z : T.primalTree.edgeSet ⊕ T.dualTree.edgeSet //
        z ≠ Sum.inl tp} :=
    Equiv.subtypeEquivRight (fun z => by rw [hpart])

  let E₂ := sumAwayInlEquiv
    (β := T.dualTree.edgeSet) tp

  change
    E₂ (E₁ (survivingOldPartition R T d e)) =
      Sum.inr t at heq

  have hPulled := congrArg
    (fun z => (E₁.symm (E₂.symm z)).1) heq

  simp only [Equiv.symm_apply_apply] at hPulled

  simpa [survivingOldPartition,
    equivAwayPoint] using hPulled

/-- The final connected-primal partition preserves primal host-edge values. -/
theorem primalConnectedDeletionEdgePartition_primal_value
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (tp : T.primalTree.edgeSet)
    (hpart : T.edgePartition (dartHostEdge d) = Sum.inl tp)
    (X : ConnectedPrimalExchangeData R T d)
    (hseparated :
      PromotedDualEdgeSeparatesDeletedIncidentFaces R T d X)
    (e : (DeletedHostGraph G d).edgeSet)
    (t : (exchangedPrimalTree T d X.promotedDart).edgeSet)
    (heq :
      primalConnectedDeletionEdgePartition
          R T d tp hpart X hseparated e =
        Sum.inl t) :
    (e : Sym2 V) = (t : Sym2 V) := by
  classical

  let EP := primalExchangeEdgeEquiv R T d tp hpart X
  let ED :=
    primalConnectedRemainingDualEdgeEquiv_of_separated
      R T d X hseparated
  let raw :=
    primalConnectedRawRepartition R T d tp hpart X
  let E := Equiv.sumCongr EP ED
  let ER :=
    (Equiv.sumCongr
      (Equiv.refl {t : T.primalTree.edgeSet // t ≠ tp})
      (splitPointPUnitEquiv X.promotedDualEdge)).trans
    (Equiv.sumAssoc
      {t : T.primalTree.edgeSet // t ≠ tp}
      PUnit.{u + 1}
      {t : T.dualTree.edgeSet //
        t ≠ X.promotedDualEdge}).symm

  change E (raw e) = Sum.inl t at heq

  have hsource : raw e = Sum.inl (EP.symm t) := by
    apply E.injective
    calc
      E (raw e) = Sum.inl t := heq
      _ = E (Sum.inl (EP.symm t)) := by
        simp [E]

  cases hs : EP.symm t with
  | inl oldt =>
      rw [hs] at hsource

      change
        ER (primalBranchSurvivingPartition
          R T d tp hpart e) =
            Sum.inl (Sum.inl oldt) at hsource

      have hrawOld :
          primalBranchSurvivingPartition R T d tp hpart e =
            Sum.inl oldt := by
        apply ER.injective
        calc
          ER (primalBranchSurvivingPartition
              R T d tp hpart e) =
              Sum.inl (Sum.inl oldt) := hsource
          _ = ER (Sum.inl oldt) := rfl
      have hEP : EP (Sum.inl oldt) = t := by
        simpa [hs] using EP.apply_symm_apply t

      calc
        (e : Sym2 V) = (oldt.1 : Sym2 V) :=
          primalBranchSurvivingPartition_primal_value
            R T d tp hpart e oldt hrawOld
        _ = (EP (Sum.inl oldt) :
              (exchangedPrimalTree
                T d X.promotedDart).edgeSet) := rfl
        _ = (t : Sym2 V) :=
          congrArg Subtype.val hEP

  | inr u =>
      rw [hs] at hsource
      cases u

      change
        ER (primalBranchSurvivingPartition
          R T d tp hpart e) =
            Sum.inl (Sum.inr PUnit.unit) at hsource

      have hrawPromoted :
          primalBranchSurvivingPartition R T d tp hpart e =
            Sum.inr X.promotedDualEdge := by
        apply ER.injective
        calc
          ER (primalBranchSurvivingPartition
              R T d tp hpart e) =
              Sum.inl (Sum.inr PUnit.unit) := hsource
          _ = ER (Sum.inr X.promotedDualEdge) := by
            simp [ER, splitPointPUnitEquiv]

      have hOldPart :=
        primalBranchSurvivingPartition_dual_value
          R T d tp hpart e
          X.promotedDualEdge hrawPromoted

      have hHost :
          (e : Sym2 V) = X.promotedDart.edge := by
        have hinj := T.edgePartition.injective
          (hOldPart.trans X.promoted_partition.symm)
        simpa [deletedHostEdgeSetEquiv] using
          congrArg Subtype.val hinj

      have hEP : EP (Sum.inr PUnit.unit) = t := by
        simpa [hs] using EP.apply_symm_apply t

      calc
        (e : Sym2 V) = X.promotedDart.edge := hHost
        _ = (EP (Sum.inr PUnit.unit) :
              (exchangedPrimalTree
                T d X.promotedDart).edgeSet) := rfl
        _ = (t : Sym2 V) :=
          congrArg Subtype.val hEP

/-- The final connected-primal partition has the required geometric dual
compatibility. -/
theorem primalConnectedDeletionEdgePartition_dual_face_edge
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (tp : T.primalTree.edgeSet)
    (hpart :
      T.edgePartition (dartHostEdge d) = Sum.inl tp)
    (X : ConnectedPrimalExchangeData R T d)
    (hseparated :
      PromotedDualEdgeSeparatesDeletedIncidentFaces
        R T d X)
    (e : (DeletedHostGraph G d).edgeSet)
    (t :
      (primalConnectedDeletionDualTree
        R T d X
        (deletedIncidentFaces_ne_of_promotedDualEdge_separates
          R T d X hseparated)).edgeSet)
    (heq :
      primalConnectedDeletionEdgePartition
          R T d tp hpart X hseparated e =
        Sum.inr t) :
    ∃ q : (DeletedHostGraph G d).Dart,
      q.edge = (e : Sym2 V) ∧
      (t :
          Sym2
            (rotationSystemAfterDartDeletion R d).Face) =
        s(
          (rotationSystemAfterDartDeletion R d).faceOfDart q,
          (rotationSystemAfterDartDeletion R d).faceOfDart
            q.symm
        ) := by
  classical

  let hfaces :=
    deletedIncidentFaces_ne_of_promotedDualEdge_separates
      R T d X hseparated

  let ED :=
    primalConnectedRemainingDualEdgeEquiv_of_separated
      R T d X hseparated

  let EP :=
    primalExchangeEdgeEquiv
      R T d tp hpart X

  let raw :=
    primalConnectedRawRepartition
      R T d tp hpart X

  let tOld :
      {t : T.dualTree.edgeSet //
        t ≠ X.promotedDualEdge} :=
    ED.symm t

  let E :=
    Equiv.sumCongr EP ED

  let ER :
      ({t : T.primalTree.edgeSet // t ≠ tp} ⊕
        T.dualTree.edgeSet) ≃
      (PrimalExchangeEdgeSource T tp ⊕
        {t : T.dualTree.edgeSet //
          t ≠ X.promotedDualEdge}) :=
    (Equiv.sumCongr
        (Equiv.refl
          {t : T.primalTree.edgeSet // t ≠ tp})
        (splitPointPUnitEquiv
          X.promotedDualEdge)).trans
      (Equiv.sumAssoc
        {t : T.primalTree.edgeSet // t ≠ tp}
        PUnit.{u + 1}
        {t : T.dualTree.edgeSet //
          t ≠ X.promotedDualEdge}).symm

  change
    E (raw e) = Sum.inr t
    at heq

  have hsource :
      raw e = Sum.inr tOld := by
    apply E.injective

    calc
      E (raw e) =
          Sum.inr t :=
        heq

      _ =
          E (Sum.inr tOld) := by
        change
          Sum.inr t =
            Sum.inr (ED tOld)

        rw [
          show ED tOld = t from
            ED.apply_symm_apply t
        ]

  have hsourceER :
      ER
          (primalBranchSurvivingPartition
            R T d tp hpart e) =
        Sum.inr tOld := by
    simpa only [
      raw,
      primalConnectedRawRepartition,
      Equiv.trans_apply,
      ER
    ] using hsource

  have hrawOld :
      primalBranchSurvivingPartition
          R T d tp hpart e =
        Sum.inr tOld.1 := by
    apply ER.injective

    calc
      ER
          (primalBranchSurvivingPartition
            R T d tp hpart e) =
        Sum.inr tOld :=
          hsourceER

      _ =
          ER (Sum.inr tOld.1) := by

        simp [
          ER,
          splitPointPUnitEquiv,
          tOld.2
        ]

  have hOldPart :=
    primalBranchSurvivingPartition_dual_value
      R T d tp hpart e tOld.1 hrawOld

  obtain ⟨qOld, hqEdge, hqFaces⟩ :=
    T.dual_part_is_face_edge
      ((deletedHostEdgeSetEquiv G d e).1)
      tOld.1
      hOldPart

  have eData :
      (e : Sym2 V) ∈ G.edgeSet ∧
        (e : Sym2 V) ≠ d.edge := by
    simpa only [
      DeletedHostGraph,
      SimpleGraph.edgeSet_deleteEdges,
      Set.mem_diff,
      Set.mem_singleton_iff
    ] using e.2

  have hqEdgeDeleted :
      qOld.edge = (e : Sym2 V) := by
    simpa [deletedHostEdgeSetEquiv] using
      hqEdge

  have hqNe :
      qOld.edge ≠ d.edge := by
    intro hbad

    exact
      eData.2
        (hqEdgeDeleted.symm.trans hbad)

  let qNew :
      (DeletedHostGraph G d).Dart :=
    deletedDartOfOldDart
      d qOld hqNe

  refine ⟨qNew, ?_, ?_⟩

  · simpa [qNew] using
      hqEdgeDeleted

  · have ht :
        ED tOld = t :=
      ED.apply_symm_apply t

    rw [← ht]

    rw [
      primalConnectedRemainingDualEdgeEquiv_of_separated_coe
        R T d X hseparated
    ]

    rw [hqFaces]

    simp only [Sym2.map_mk]

    change
      s(
        oldFaceExceptToDeletedFaceEquiv
          R d hfaces
          (normalizeMergedOldFace
            R d hfaces
            (R.faceOfDart qOld)),
        oldFaceExceptToDeletedFaceEquiv
          R d hfaces
          (normalizeMergedOldFace
            R d hfaces
            (R.faceOfDart qOld.symm))
      ) =
      s(
        (rotationSystemAfterDartDeletion R d).faceOfDart
          qNew,
        (rotationSystemAfterDartDeletion R d).faceOfDart
          qNew.symm
      )

    have hleft :
        oldFaceExceptToDeletedFaceEquiv
            R d hfaces
            (normalizeMergedOldFace
              R d hfaces
              (R.faceOfDart qOld)) =
          (rotationSystemAfterDartDeletion R d).faceOfDart
            qNew := by
      simpa [qNew] using
        oldFaceExceptToDeletedFaceEquiv_normalize
          R d hfaces qNew

    have hright :
        oldFaceExceptToDeletedFaceEquiv
            R d hfaces
            (normalizeMergedOldFace
              R d hfaces
              (R.faceOfDart qOld.symm)) =
          (rotationSystemAfterDartDeletion R d).faceOfDart
            qNew.symm := by
      have hsymm :=
        deletedDartOfOldDart_symm
          d qOld hqNe

      rw [hsymm]

      simpa using
        oldFaceExceptToDeletedFaceEquiv_normalize
          R d hfaces
          (deletedDartOfOldDart
            d
            qOld.symm
            (by
              simpa using hqNe))

    rw [hleft, hright]

/-- Complete tree--cotree certificate in the connected primal-deletion branch. -/
noncomputable def primalConnectedDeletionTreeCotreeCertificate
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (tp : T.primalTree.edgeSet)
    (hpart : T.edgePartition (dartHostEdge d) = Sum.inl tp)
    (hconn : (DeletedHostGraph G d).Connected) :
    (rotationSystemAfterDartDeletion R d).TreeCotreeCertificate := by
  let X := connectedPrimalExchangeData R T d tp hpart hconn
  let hsep :
      PromotedDualEdgeSeparatesDeletedIncidentFaces R T d X :=
    promotedDualEdgeSeparatesDeletedIncidentFaces
      R T d tp hpart hconn

  exact
    { primalTree := exchangedPrimalTree T d X.promotedDart
      primalTree_le :=
        exchangedPrimalTree_le_deletedHost
          R T d X.promotedDart X.promoted_ne_deleted
      primalTree_isTree :=
        exchangedPrimalTree_isTree
          R T d X.promotedDart X.promoted_crosses
      dualTree :=
        primalConnectedDeletionDualTree
          R T d X
          (deletedIncidentFaces_ne_of_promotedDualEdge_separates
            R T d X hsep)
      dualTree_isTree :=
        primalConnectedDeletionDualTree_isTree_of_separated
          R T d X hsep
      edgePartition :=
        primalConnectedDeletionEdgePartition
          R T d tp hpart X hsep
      primal_part_preserves_edge :=
        primalConnectedDeletionEdgePartition_primal_value
          R T d tp hpart X hsep
      dual_part_is_face_edge :=
        primalConnectedDeletionEdgePartition_dual_face_edge
          R T d tp hpart X hsep }

/-- A connected plane embedding after replacing a deleted primal edge. -/
noncomputable def connectedPlaneEmbedding_after_primalConnectedDeletion
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (tp : T.primalTree.edgeSet)
    (hpart : T.edgePartition (dartHostEdge d) = Sum.inl tp)
    (hconn : (DeletedHostGraph G d).Connected) :
    ConnectedPlaneEmbedding (DeletedHostGraph G d) :=
  ConnectedPlaneEmbedding.cellular
    (rotationSystemAfterDartDeletion R d)
    (primalConnectedDeletionTreeCotreeCertificate
      R T d tp hpart hconn)

end OneEdgeTreeCotree
end FiveColor
end GraphFormalization

/-!
## Splitting a bridge face

Both orientations of a bridge belong to one face. Exchanging the two darts splits
that orbit. After erasure, the surviving orbits determine the faces on the two sides
of the bridge. An isolated endpoint is handled by the singleton embedding.
-/

namespace GraphFormalization

universe u

open SimpleGraph

namespace FiveColor

open OneEdgeRotation
open OneEdgeTreeCotree

namespace OneEdgeRotation
namespace PermCrossSplit

variable {α : Type*}

/-- A fixed point remains fixed under every natural power. -/
theorem pow_apply_eq_self_of_apply_eq_self
    (p : Equiv.Perm α)
    {x : α}
    (hx : p x = x) :
    ∀ n : ℕ, (p ^ n) x = x := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      calc
        (p ^ (n + 1)) x = p ((p ^ n) x) := (PermCrossSplice.pow_succ_apply p n x).symm
        _ = p x := by rw [ih]
        _ = x := hx

/-- Distinct points in one cycle cannot have the first point fixed. -/
theorem apply_ne_self_of_sameCycle_of_ne
    [Fintype α] [DecidableEq α]
    (p : Equiv.Perm α)
    {x y : α}
    (hxy : p.SameCycle x y)
    (hxyNe : x ≠ y) :
    p x ≠ x := by
  intro hx
  obtain ⟨n, hn⟩ := hxy.exists_nat_pow_eq
  have hpow : (p ^ n) x = x :=
    pow_apply_eq_self_of_apply_eq_self p hx n
  exact hxyNe (hpow.symm.trans hn)

/-- The first natural exponent carrying `x` to `y`. -/
noncomputable def firstPowIndex
    [Fintype α] [DecidableEq α]
    (p : Equiv.Perm α)
    (x y : α)
    (hxy : p.SameCycle x y) : ℕ :=
  Nat.find hxy.exists_nat_pow_eq

@[simp]
theorem firstPowIndex_spec
    [Fintype α] [DecidableEq α]
    (p : Equiv.Perm α)
    (x y : α)
    (hxy : p.SameCycle x y) :
    (p ^ firstPowIndex p x y hxy) x = y := by
  classical
  simpa [firstPowIndex] using
    (Nat.find_spec hxy.exists_nat_pow_eq)

/-- No smaller natural exponent carries `x` to `y`. -/
theorem firstPowIndex_min
    [Fintype α] [DecidableEq α]
    (p : Equiv.Perm α)
    (x y : α)
    (hxy : p.SameCycle x y)
    {n : ℕ}
    (hn : n < firstPowIndex p x y hxy) :
    (p ^ n) x ≠ y := by
  classical
  simpa [firstPowIndex] using
    (Nat.find_min hxy.exists_nat_pow_eq hn)

/-- The first exponent between distinct points is positive. -/
theorem firstPowIndex_pos
    [Fintype α] [DecidableEq α]
    (p : Equiv.Perm α)
    {x y : α}
    (hxy : p.SameCycle x y)
    (hxyNe : x ≠ y) :
    0 < firstPowIndex p x y hxy := by
  by_contra h
  have hzero : firstPowIndex p x y hxy = 0 := by omega
  have hs := firstPowIndex_spec p x y hxy
  rw [hzero] at hs
  simpa using hxyNe hs

/-- The first exponent from a supported point to a point in its cycle is
strictly smaller than the cycle cardinality. -/
theorem firstPowIndex_lt_cycleCard
    [Fintype α] [DecidableEq α]
    (p : Equiv.Perm α)
    {x y : α}
    (hxy : p.SameCycle x y)
    (hx : p x ≠ x) :
    firstPowIndex p x y hxy < (p.cycleOf x).support.card := by
  have hxMem : x ∈ p.support := by
    simpa [Equiv.Perm.mem_support] using hx
  obtain ⟨i, hi, hix⟩ :=
    hxy.exists_pow_eq_of_mem_support hxMem
  have hle : firstPowIndex p x y hxy ≤ i := by
    classical
    simpa [firstPowIndex] using
      (Nat.find_min' hxy.exists_nat_pow_eq hix)
  omega

/-- Before reaching `b` for the first time, the cross-swapped permutation
follows the old orbit starting at `a`. -/
theorem swap_mul_pow_apply_eq_before_first
    [Fintype α] [DecidableEq α]
    (p : Equiv.Perm α)
    (a b : α)
    (hab : a ≠ b)
    (hcycle : p.SameCycle a b)
    {k : ℕ}
    (hk : k < firstPowIndex p a b hcycle) :
    ((Equiv.swap a b * p) ^ k) a = (p ^ k) a := by
  have ha : p a ≠ a :=
    apply_ne_self_of_sameCycle_of_ne p hcycle hab
  have hnCard :
      firstPowIndex p a b hcycle <
        (p.cycleOf a).support.card :=
    firstPowIndex_lt_cycleCard p hcycle ha
  have haMem : a ∈ (p.cycleOf a).support :=
    (Equiv.Perm.mem_support_cycleOf_iff' ha).2
      (Equiv.Perm.SameCycle.refl p a)

  induction k with
  | zero => simp
  | succ k ih =>
      have hkPred : k < firstPowIndex p a b hcycle := by omega
      have hih := ih hkPred

      have hnextNeB : (p ^ (k + 1)) a ≠ b :=
        firstPowIndex_min p a b hcycle (by omega)

      have hnextNeA : (p ^ (k + 1)) a ≠ a := by
        intro hreturn
        have hdiv :
            (p.cycleOf a).support.card ∣ k + 1 :=
          ((p.isCycleOn_support_cycleOf a).pow_apply_eq haMem).1
            hreturn
        have hcardPos : 0 < (p.cycleOf a).support.card := Finset.card_pos.mpr ⟨a, haMem⟩
        have hle : (p.cycleOf a).support.card ≤ k + 1 :=
          Nat.le_of_dvd (by omega) hdiv
        omega

      calc
        ((Equiv.swap a b * p) ^ (k + 1)) a =
            (Equiv.swap a b * p)
              (((Equiv.swap a b * p) ^ k) a) :=
          (PermCrossSplice.pow_succ_apply
            (Equiv.swap a b * p) k a).symm
        _ = (Equiv.swap a b * p) ((p ^ k) a) := by rw [hih]
        _ = Equiv.swap a b (p ((p ^ k) a)) := rfl
        _ = Equiv.swap a b ((p ^ (k + 1)) a) := by
          rw [PermCrossSplice.pow_succ_apply]
        _ = (p ^ (k + 1)) a :=
          Equiv.swap_apply_of_ne_of_ne hnextNeA hnextNeB

/-- At the first old arrival at `b`, the transposition closes the new cycle
back at `a`. -/
theorem swap_mul_pow_first_apply_eq_self
    [Fintype α] [DecidableEq α]
    (p : Equiv.Perm α)
    (a b : α)
    (hab : a ≠ b)
    (hcycle : p.SameCycle a b) :
    ((Equiv.swap a b * p) ^ firstPowIndex p a b hcycle) a = a := by
  let n := firstPowIndex p a b hcycle
  have hnPos : 0 < n := firstPowIndex_pos p hcycle hab
  have hpred : n - 1 < n := Nat.sub_lt hnPos (by omega)
  have hbefore :
      ((Equiv.swap a b * p) ^ (n - 1)) a =
        (p ^ (n - 1)) a := swap_mul_pow_apply_eq_before_first
      p a b hab hcycle hpred
  have hn : (p ^ n) a = b := by
    simp [n]
  have hstep : (n - 1) + 1 = n := Nat.sub_add_cancel (by omega)

  calc
    ((Equiv.swap a b * p) ^ n) a =
        (Equiv.swap a b * p)
          (((Equiv.swap a b * p) ^ (n - 1)) a) := by
      rw [← hstep]
      exact
        (PermCrossSplice.pow_succ_apply
          (Equiv.swap a b * p) (n - 1) a).symm
    _ = (Equiv.swap a b * p) ((p ^ (n - 1)) a) := by
      rw [hbefore]
    _ = Equiv.swap a b (p ((p ^ (n - 1)) a)) := rfl
    _ = Equiv.swap a b ((p ^ n) a) := by
      rw [← hstep]
      exact congrArg (Equiv.swap a b)
        (PermCrossSplice.pow_succ_apply p (n - 1) a)
    _ = Equiv.swap a b b := by rw [hn]
    _ = a := Equiv.swap_apply_right a b

/-- Multiplying a cycle by a transposition of two points in that cycle splits
those points into different new cycles. -/
theorem swap_mul_not_sameCycle_left_right
    [Fintype α] [DecidableEq α]
    (p : Equiv.Perm α)
    (a b : α)
    (hab : a ≠ b)
    (hcycle : p.SameCycle a b) :
    ¬ (Equiv.swap a b * p).SameCycle a b := by
  intro hnew
  let q : Equiv.Perm α := Equiv.swap a b * p
  let n := firstPowIndex p a b hcycle
  have hnPos : 0 < n := firstPowIndex_pos p hcycle hab
  have hclose : (q ^ n) a = a := by
    simpa [q, n] using
      swap_mul_pow_first_apply_eq_self p a b hab hcycle

  by_cases hqa : q a = a
  · obtain ⟨k, hk⟩ := hnew.exists_nat_pow_eq
    have hfixed : (q ^ k) a = a :=
      pow_apply_eq_self_of_apply_eq_self q hqa k
    exact hab (hfixed.symm.trans hk)

  · have haMem : a ∈ q.support := by
      simpa [Equiv.Perm.mem_support] using hqa
    have haCycleMem : a ∈ (q.cycleOf a).support :=
      (Equiv.Perm.mem_support_cycleOf_iff' hqa).2
        (Equiv.Perm.SameCycle.refl q a)
    have hdiv : (q.cycleOf a).support.card ∣ n :=
      ((q.isCycleOn_support_cycleOf a).pow_apply_eq haCycleMem).1 hclose
    have hcardPos : 0 < (q.cycleOf a).support.card :=
      Finset.card_pos.mpr ⟨a, haCycleMem⟩
    have hcardLe : (q.cycleOf a).support.card ≤ n :=
      Nat.le_of_dvd hnPos hdiv

    obtain ⟨k, hkCard, hkb⟩ :=
      hnew.exists_pow_eq_of_mem_support haMem
    have hkn : k < n := Nat.lt_of_lt_of_le hkCard hcardLe
    have hfollow : (q ^ k) a = (p ^ k) a := by
      simpa [q, n] using
        swap_mul_pow_apply_eq_before_first
          p a b hab hcycle hkn
    exact
      (firstPowIndex_min p a b hcycle hkn)
        (hfollow.symm.trans hkb)

/-- Every point of the old distinguished cycle lies in exactly one of the two
new cycles rooted at the transposed points. -/
theorem swap_mul_sameCycle_left_or_right
    [Fintype α] [DecidableEq α]
    (p : Equiv.Perm α)
    (a b x : α)
    (hab : a ≠ b)
    (habCycle : p.SameCycle a b)
    (hax : p.SameCycle a x) :
    (Equiv.swap a b * p).SameCycle a x ∨
      (Equiv.swap a b * p).SameCycle b x := by
  let n := firstPowIndex p a b habCycle
  let i := firstPowIndex p a x hax
  have hnPos : 0 < n := firstPowIndex_pos p habCycle hab
  have hn : (p ^ n) a = b := by
    simp [n]
  have hi : (p ^ i) a = x := by
    simp [i]

  by_cases hin : i < n
  · left
    apply PermCrossSplice.sameCycle_of_nat_pow_eq
    exact
      (swap_mul_pow_apply_eq_before_first
        p a b hab habCycle hin).trans hi

  · right
    have hba : b ≠ a := hab.symm
    have hbaCycle : p.SameCycle b a := habCycle.symm
    let m := firstPowIndex p b a hbaCycle
    let j := i - n
    have hij : n + j = i := by
      dsimp [j]
      omega

    have hjbx : (p ^ j) b = x := by
      calc
        (p ^ j) b = (p ^ j) ((p ^ n) a) := by rw [hn]
        _ = (p ^ (j + n)) a := by
          rw [pow_add, Equiv.Perm.mul_apply]
        _ = (p ^ i) a := by
          congr 2
          omega
        _ = x := hi

    have hjm : j < m := by
      by_contra hnot
      have hmj : m ≤ j := by omega
      let k := j - m
      have hm : (p ^ m) b = a := by
        simp [m]
      have hkj : k + m = j := by
        dsimp [k]
        omega
      have hkax : (p ^ k) a = x := by
        calc
          (p ^ k) a = (p ^ k) ((p ^ m) b) := by rw [hm]
          _ = (p ^ (k + m)) b := by
            rw [pow_add, Equiv.Perm.mul_apply]
          _ = (p ^ j) b := by rw [hkj]
          _ = x := hjbx
      have hki : k < i := by
        dsimp [k, j]
        omega
      exact (firstPowIndex_min p a x hax hki) hkax

    have hfollow :
        ((Equiv.swap b a * p) ^ j) b = (p ^ j) b :=
      swap_mul_pow_apply_eq_before_first
        p b a hba hbaCycle hjm

    apply PermCrossSplice.sameCycle_of_nat_pow_eq
    simpa [Equiv.swap_comm] using hfollow.trans hjbx

end PermCrossSplit
end OneEdgeRotation

namespace OneEdgeTreeCotree

variable {V : Type u} {G : SimpleGraph V}

/-! ### B1. A bridge is incident with one old face -/

/-- Following successive face-permutation darts, while all traversed edges
survive, gives reachability in the edge-deleted graph. -/
theorem deletedHost_reachable_along_facePerm_tail
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (n : ℕ)
    (hsurv :
      ∀ k : ℕ, 1 ≤ k → k ≤ n →
        ((R.facePerm ^ k) d).edge ≠ d.edge) :
    (DeletedHostGraph G d).Reachable
      (R.facePerm d).fst
      ((R.facePerm ^ (n + 1)) d).fst := by
  induction n with
  | zero =>
      simp

  | succ n ih =>
      have hsurvPrev :
          ∀ k : ℕ, 1 ≤ k → k ≤ n →
            ((R.facePerm ^ k) d).edge ≠ d.edge := by
        intro k hk1 hkn
        exact hsurv k hk1 (by omega)

      have hreach := ih hsurvPrev

      let q : G.Dart := (R.facePerm ^ (n + 1)) d

      have hqSurv : q.edge ≠ d.edge := hsurv (n + 1) (by omega) (by omega)

      have hnext :
          (R.facePerm ^ (n + 2)) d = R.facePerm q := by
        dsimp [q]
        exact
          (PermCrossSplice.pow_succ_apply
            R.facePerm (n + 1) d).symm

      have hadjG :
          G.Adj q.fst ((R.facePerm ^ (n + 2)) d).fst := by
        rw [hnext, R.facePerm_fst]
        exact q.adj

      have hadjDeleted :
          (DeletedHostGraph G d).Adj
            q.fst ((R.facePerm ^ (n + 2)) d).fst := by
        rw [DeletedHostGraph, SimpleGraph.deleteEdges_adj]
        refine ⟨hadjG, ?_⟩
        rw [hnext, R.facePerm_fst]
        simpa [SimpleGraph.Dart.edge] using hqSurv

      exact hreach.trans hadjDeleted.reachable

/-- A graph-theoretic bridge has the same old face on its two orientations. -/
theorem incident_faces_eq_of_isBridge
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (hbridge : G.IsBridge d.edge) :
    R.faceOfDart d.symm = R.faceOfDart d := by
  by_contra hfaces

  have hnotCycle : ¬ R.facePerm.SameCycle d d.symm := by
    intro hcycle
    apply hfaces
    exact Quotient.sound hcycle |>.symm

  have hdMove : R.facePerm d ≠ d :=
    R.facePerm_apply_ne_self d

  have hdMem : d ∈ (R.facePerm.cycleOf d).support :=
    (Equiv.Perm.mem_support_cycleOf_iff' hdMove).2
      (Equiv.Perm.SameCycle.refl R.facePerm d)

  let m := (R.facePerm.cycleOf d).support.card

  have hmTwo : 2 ≤ m := by
    dsimp [m]
    exact (Equiv.Perm.two_le_card_support_cycleOf_iff).2 hdMove

  have hwrap : (R.facePerm ^ m) d = d := by
    simpa [m] using
      (R.facePerm.isCycleOn_support_cycleOf d).pow_card_apply hdMem

  have hsurv :
      ∀ k : ℕ, 1 ≤ k → k ≤ m - 1 →
        ((R.facePerm ^ k) d).edge ≠ d.edge := by
    intro k hk1 hkTop

    have hklt : k < m := by omega

    have hkNeD : (R.facePerm ^ k) d ≠ d := by
      intro hkD
      have hdiv : m ∣ k := by
        dsimp [m]
        exact
          ((R.facePerm.isCycleOn_support_cycleOf d).pow_apply_eq hdMem).1
            hkD
      have hmLe : m ≤ k := Nat.le_of_dvd hk1 hdiv
      omega

    have hkNeSymm : (R.facePerm ^ k) d ≠ d.symm := by
      intro hkSymm
      apply hnotCycle
      exact PermCrossSplice.sameCycle_of_nat_pow_eq
        R.facePerm hkSymm

    intro hedge
    rcases
        (SimpleGraph.dart_edge_eq_iff
          ((R.facePerm ^ k) d) d).mp hedge with
      hk | hk
    · exact hkNeD hk
    · exact hkNeSymm hk

  have hreach :=
    deletedHost_reachable_along_facePerm_tail
      R d (m - 1) hsurv

  have hstart : (R.facePerm d).fst = d.snd :=
    R.facePerm_fst d

  have hend : ((R.facePerm ^ ((m - 1) + 1)) d).fst = d.fst := by
    rw [Nat.sub_add_cancel (by omega)]
    rw [hwrap]

  have hreachEndpoints :
      (DeletedHostGraph G d).Reachable d.snd d.fst := by
    simpa [hstart, hend] using hreach

  have hnotReach :
      ¬ (DeletedHostGraph G d).Reachable d.fst d.snd := by
    change
      ¬ (G.deleteEdges
          ({s(d.fst, d.snd)} : Set (Sym2 V))).Reachable
          d.fst d.snd
    exact (SimpleGraph.isBridge_iff.mp hbridge).2

  exact hnotReach hreachEndpoints.symm

/-- When the two incident old faces coincide, `FacePairMerged` is just equality. -/
theorem facePairMerged_iff_eq_of_incident_faces_eq
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (hsame : R.faceOfDart d.symm = R.faceOfDart d)
    (f g : R.Face) :
    FacePairMerged R d f g ↔ f = g := by
  constructor
  · intro h
    rcases h with h | ⟨hf, hg⟩
    · exact h
    · rcases hf with hf | hf <;>
      rcases hg with hg | hg
      · exact hf.trans hg.symm
      · exact hf.trans (hg.trans hsame).symm
      · exact (hf.trans hsame).trans hg.symm
      · exact (hf.trans hsame).trans (hg.trans hsame).symm
  · exact Or.inl

/-! ### B2. Component faces map injectively to old faces -/

/-- The old ambient face represented by a dart of a bridge-deleted component. -/
noncomputable def bridgeComponentDartOldFace
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (c : (DeletedHostGraph G d).ConnectedComponent)
    (q : c.toSimpleGraph.Dart) : R.Face :=
  oldFaceOfDeletedDart R d (componentDartEquiv c q).1

/-- Component face to old-face map in the bridge branch. -/
noncomputable def bridgeComponentFaceToOldFace
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (hbridge : G.IsBridge d.edge)
    (c : (DeletedHostGraph G d).ConnectedComponent) :
    (componentRotationSystem
      (rotationSystemAfterDartDeletion R d) c).Face → R.Face :=
  Quotient.lift
    (bridgeComponentDartOldFace R d c)
    (by
      intro q r hqr
      have hactual :
          (rotationSystemAfterDartDeletion R d).facePerm.SameCycle
            (componentDartEquiv c q).1
            (componentDartEquiv c r).1 :=
        (componentFacePerm_sameCycle_iff
          (rotationSystemAfterDartDeletion R d) c q r).1 hqr
      have hmerged :=
        oldFaces_related_of_deletedFace_sameCycle R d hactual
      exact
        (facePairMerged_iff_eq_of_incident_faces_eq
          R d (incident_faces_eq_of_isBridge R d hbridge) _ _).1
          hmerged)

@[simp]
theorem bridgeComponentFaceToOldFace_faceOfDart
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (hbridge : G.IsBridge d.edge)
    (c : (DeletedHostGraph G d).ConnectedComponent)
    (q : c.toSimpleGraph.Dart) :
    bridgeComponentFaceToOldFace R d hbridge c
        ((componentRotationSystem
          (rotationSystemAfterDartDeletion R d) c).faceOfDart q) =
      bridgeComponentDartOldFace R d c q :=
  rfl

/-- Same deleted face cycles have the same component membership. -/
theorem deletedFace_sameCycle_mem_component_iff
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (c : (DeletedHostGraph G d).ConnectedComponent)
    {q r : (DeletedHostGraph G d).Dart}
    (hqr :
      (rotationSystemAfterDartDeletion R d).facePerm.SameCycle q r) :
    q.fst ∈ c.supp ↔ r.fst ∈ c.supp := by
  obtain ⟨n, hn⟩ := hqr.exists_nat_pow_eq

  have hpow :
      ∀ n : ℕ,
        (((rotationSystemAfterDartDeletion R d).facePerm ^ n) q).fst ∈ c.supp ↔
          q.fst ∈ c.supp := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        have hstep :=
          componentHostFaceInvariant
            (rotationSystemAfterDartDeletion R d)
            c
            (((rotationSystemAfterDartDeletion R d).facePerm ^ n) q)
        rw [← PermCrossSplice.pow_succ_apply]
        exact hstep.trans ih

  have h := hpow n
  rw [hn] at h
  exact h.symm

/-- A nonincident old face is not split by deleting a bridge. -/
theorem deletedFace_sameCycle_of_same_nonincident_oldFace
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (hbridge : G.IsBridge d.edge)
    (q r : (DeletedHostGraph G d).Dart)
    (hold : oldFaceOfDeletedDart R d q = oldFaceOfDeletedDart R d r)
    (hnonincident :
      oldFaceOfDeletedDart R d q ≠ R.faceOfDart d) :
    (rotationSystemAfterDartDeletion R d).facePerm.SameCycle q r := by
  let E := deleteDartEdgeDartEquiv G d
  let p := R.facePerm
  let sq := (E q).1
  let sr := (E r).1

  have hp : p.SameCycle sq sr := Quotient.exact hold

  have hsqD : ¬ p.SameCycle sq d := by
    intro h
    apply hnonincident
    unfold oldFaceOfDeletedDart
    exact Quotient.sound h

  have hsame := incident_faces_eq_of_isBridge R d hbridge

  have hsqDs : ¬ p.SameCycle sq d.symm := by
    intro h
    apply hnonincident
    unfold oldFaceOfDeletedDart
    exact (Quotient.sound h).trans hsame

  obtain ⟨n, hn⟩ := hp.exists_nat_pow_eq

  have hpow :
      ((Equiv.swap d d.symm * p) ^ n) sq = sr :=
    (PermCrossSplice.swap_mul_pow_apply_eq_of_avoids
      p d d.symm sq hsqD hsqDs n).trans hn

  apply (deletedFace_sameCycle_iff_crossSwappedOld R d q r).2
  change (Equiv.swap d d.symm * p).SameCycle sq sr
  exact PermCrossSplice.sameCycle_of_nat_pow_eq _ hpow

/-- A surviving old dart in the new cycle rooted at `d` lies in the right
endpoint component.  If the cycle consists only of the deleted dart, the
statement is vacuous. -/
@[
  deprecated_arg T _T (since := "2026-12-07"),
  deprecated_arg hbridge _hbridge (since := "2026-12-07")
]
theorem crossSwapped_d_cycle_mem_right
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (_T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (_hbridge : G.IsBridge d.edge)
    (q : (DeletedHostGraph G d).Dart)
    (hq :
      (crossSwappedOldFacePerm R d).SameCycle d
        (deleteDartEdgeDartEquiv G d q).1) :
    q.fst ∈ (DeletedBridgeRightComponent G d).supp := by
  classical
  let E := deleteDartEdgeDartEquiv G d
  let p := R.facePerm
  let z := (E q).1

  by_cases hpd : p d = d.symm
  · have hfix : crossSwappedOldFacePerm R d d = d := by
      rw [crossSwappedOldFacePerm_apply, hpd]
      exact Equiv.swap_apply_right d d.symm

    obtain ⟨n, hn⟩ := hq.exists_nat_pow_eq

    have hfixed :
        ((crossSwappedOldFacePerm R d) ^ n) d = d :=
      PermCrossSplit.pow_apply_eq_self_of_apply_eq_self
        (crossSwappedOldFacePerm R d) hfix n

    have hz : z = d := hn.symm.trans hfixed
    exact False.elim ((E q).2.1 hz)

  · have hpdD : p d ≠ d :=
      R.facePerm_apply_ne_self d

    let z0 : SurvivingDartPair d :=
      ⟨p d, hpdD, hpd⟩

    let q0 : (DeletedHostGraph G d).Dart :=
      E.symm z0

    have hstep :
        crossSwappedOldFacePerm R d d = p d := by
      change Equiv.swap d d.symm (p d) = p d
      exact Equiv.swap_apply_of_ne_of_ne hpdD hpd

    have hroot :
        (crossSwappedOldFacePerm R d).SameCycle d (p d) :=
      PermCrossSplice.sameCycle_of_nat_pow_eq
        (n := 1)
        (crossSwappedOldFacePerm R d)
        (by simpa using hstep)

    have hE0 : E q0 = z0 :=
      E.apply_symm_apply z0

    have hsurvCycle :
        (crossSwappedOldFacePerm R d).SameCycle
          (E q0).1 (E q).1 := by
      simpa [z0] using hroot.symm.trans hq

    have hnew :
        (rotationSystemAfterDartDeletion R d).facePerm.SameCycle q0 q :=
      (deletedFace_sameCycle_iff_crossSwappedOld R d q0 q).2
        hsurvCycle

    have hq0fst : q0.fst = d.snd := by
      calc
        q0.fst = (E q0).1.fst := (deleteDartEdgeDartEquiv_fst G d q0).symm
        _ = z0.1.fst := congrArg (fun w : SurvivingDartPair d => w.1.fst) hE0
        _ = (p d).fst := rfl
        _ = d.snd := R.facePerm_fst d

    have hq0mem :
        q0.fst ∈ (DeletedBridgeRightComponent G d).supp := by
      rw [hq0fst]
      exact
        (SimpleGraph.ConnectedComponent.mem_supp_iff
          (DeletedBridgeRightComponent G d) d.snd).2 rfl

    exact
      (deletedFace_sameCycle_mem_component_iff
        R d (DeletedBridgeRightComponent G d) hnew).1 hq0mem

/-- Symmetric left-side classification for the new cycle rooted at `d.symm`. -/
@[
  deprecated_arg T _T (since := "2026-12-07"),
  deprecated_arg hbridge _hbridge (since := "2026-12-07")
]
theorem crossSwapped_symm_cycle_mem_left
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (_T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (_hbridge : G.IsBridge d.edge)
    (q : (DeletedHostGraph G d).Dart)
    (hq :
      (crossSwappedOldFacePerm R d).SameCycle d.symm
        (deleteDartEdgeDartEquiv G d q).1) :
    q.fst ∈ (DeletedBridgeLeftComponent G d).supp := by
  classical

  let E := deleteDartEdgeDartEquiv G d
  let p := R.facePerm
  let z := (E q).1

  by_cases hpds : p d.symm = d

  · have hfix :
        crossSwappedOldFacePerm R d d.symm =
          d.symm := by
      rw [crossSwappedOldFacePerm_apply, hpds]
      exact Equiv.swap_apply_left d d.symm

    obtain ⟨n, hn⟩ :=
      hq.exists_nat_pow_eq

    have hfixed :
        ((crossSwappedOldFacePerm R d) ^ n) d.symm =
          d.symm :=
      PermCrossSplit.pow_apply_eq_self_of_apply_eq_self
        (crossSwappedOldFacePerm R d)
        hfix
        n

    have hz : z = d.symm := hn.symm.trans hfixed

    exact False.elim ((E q).2.2 hz)

  · have hpdsD :
        p d.symm ≠ d.symm :=
      R.facePerm_apply_ne_self d.symm

    let z0 : SurvivingDartPair d :=
      ⟨p d.symm, hpds, hpdsD⟩

    let q0 : (DeletedHostGraph G d).Dart :=
      E.symm z0

    have hstep :
        crossSwappedOldFacePerm R d d.symm =
          p d.symm := by
      change
        Equiv.swap d d.symm (p d.symm) =
          p d.symm
      exact
        Equiv.swap_apply_of_ne_of_ne
          hpds
          hpdsD

    have hroot :
        (crossSwappedOldFacePerm R d).SameCycle
          d.symm
          (p d.symm) := by
      exact
        PermCrossSplice.sameCycle_of_nat_pow_eq
          (n := 1)
          (crossSwappedOldFacePerm R d)
          (by simpa using hstep)

    have hE0 :
        E q0 = z0 :=
      E.apply_symm_apply z0

    have hsurvCycle :
        (crossSwappedOldFacePerm R d).SameCycle
          (E q0).1
          (E q).1 := by
      simpa [z0] using
        hroot.symm.trans hq

    have hnew :
        (rotationSystemAfterDartDeletion R d).facePerm.SameCycle
          q0 q :=
      (deletedFace_sameCycle_iff_crossSwappedOld
        R d q0 q).2 hsurvCycle

    have hq0fst :
        q0.fst = d.fst := by
      calc
        q0.fst =
            (E q0).1.fst := by
          exact
            (deleteDartEdgeDartEquiv_fst
              G d q0).symm

        _ =
            z0.1.fst := by
          exact
            congrArg
              (fun w : SurvivingDartPair d =>
                w.1.fst)
              hE0

        _ =
            (p d.symm).fst := rfl
        _ =
            d.symm.snd := by
          dsimp only [p]
          exact R.facePerm_fst d.symm

        _ =
            d.fst := rfl
    have hq0mem :
        q0.fst ∈
          (DeletedBridgeLeftComponent G d).supp := by
      rw [hq0fst]

      exact
        (SimpleGraph.ConnectedComponent.mem_supp_iff
          (DeletedBridgeLeftComponent G d)
          d.fst).2 rfl

    exact
      (deletedFace_sameCycle_mem_component_iff
        R d
        (DeletedBridgeLeftComponent G d)
        hnew).1 hq0mem

/-- Every surviving dart in the old bridge face belongs to one of the two split
cycles. -/
theorem crossSwapped_cycle_classification_of_bridgeFace
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (hbridge : G.IsBridge d.edge)
    (q : (DeletedHostGraph G d).Dart)
    (hold : oldFaceOfDeletedDart R d q = R.faceOfDart d) :
    (crossSwappedOldFacePerm R d).SameCycle d
        (deleteDartEdgeDartEquiv G d q).1 ∨
      (crossSwappedOldFacePerm R d).SameCycle d.symm
        (deleteDartEdgeDartEquiv G d q).1 := by
  have holdCycle :
      R.facePerm.SameCycle d (deleteDartEdgeDartEquiv G d q).1 := Quotient.exact hold.symm

  change
    (Equiv.swap d d.symm * R.facePerm).SameCycle d
        (deleteDartEdgeDartEquiv G d q).1 ∨
      (Equiv.swap d d.symm * R.facePerm).SameCycle d.symm
        (deleteDartEdgeDartEquiv G d q).1

  exact
    PermCrossSplit.swap_mul_sameCycle_left_or_right
      R.facePerm d d.symm
      (deleteDartEdgeDartEquiv G d q).1
      d.symm_ne.symm
      (Quotient.exact
        (incident_faces_eq_of_isBridge R d hbridge).symm)
      holdCycle

/-- The component face-to-old-face map is injective.  Thus the single old
bridge face is split at most once inside each endpoint component. -/
theorem bridgeComponentFaceToOldFace_injective
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (hbridge : G.IsBridge d.edge)
    (c : (DeletedHostGraph G d).ConnectedComponent) :
    Function.Injective
      (bridgeComponentFaceToOldFace R d hbridge c) := by
  intro f g hfg
  revert g
  refine Quotient.inductionOn f ?_
  intro q g
  refine Quotient.inductionOn g ?_
  intro r hfg

  apply Quotient.sound
  apply
    (componentFacePerm_sameCycle_iff
      (rotationSystemAfterDartDeletion R d) c q r).2

  let qH : (DeletedHostGraph G d).Dart := (componentDartEquiv c q).1
  let rH : (DeletedHostGraph G d).Dart := (componentDartEquiv c r).1

  have hold : oldFaceOfDeletedDart R d qH = oldFaceOfDeletedDart R d rH := by
    simpa [bridgeComponentFaceToOldFace,
      bridgeComponentDartOldFace, qH, rH] using hfg

  by_cases hroot : oldFaceOfDeletedDart R d qH = R.faceOfDart d
  · have hrootR : oldFaceOfDeletedDart R d rH = R.faceOfDart d :=
      hold.symm.trans hroot

    rcases crossSwapped_cycle_classification_of_bridgeFace
        R d hbridge qH hroot with hqD | hqS
    <;>
    rcases crossSwapped_cycle_classification_of_bridgeFace
        R d hbridge rH hrootR with hrD | hrS

    · apply (deletedFace_sameCycle_iff_crossSwappedOld R d qH rH).2
      exact hqD.symm.trans hrD

    · rcases deletedHost_component_eq_endpoint_iff_of_isBridge
          R T d hbridge c with hc | hc
      · have hqRight :=
          crossSwapped_d_cycle_mem_right R T d hbridge qH hqD
        have hqLeft : qH.fst ∈ (DeletedBridgeLeftComponent G d).supp := by
          simpa [qH, hc] using (componentDartEquiv c q).2
        exact False.elim
          (not_mem_deletedBridgeLeft_and_right d hbridge qH.fst
            ⟨hqLeft, hqRight⟩)
      · have hrLeft :=
          crossSwapped_symm_cycle_mem_left R T d hbridge rH hrS
        have hrRight : rH.fst ∈ (DeletedBridgeRightComponent G d).supp := by
          simpa [rH, hc] using (componentDartEquiv c r).2
        exact False.elim
          (not_mem_deletedBridgeLeft_and_right d hbridge rH.fst
            ⟨hrLeft, hrRight⟩)

    · rcases deletedHost_component_eq_endpoint_iff_of_isBridge
          R T d hbridge c with hc | hc
      · have hrRight :=
          crossSwapped_d_cycle_mem_right R T d hbridge rH hrD
        have hrLeft : rH.fst ∈ (DeletedBridgeLeftComponent G d).supp := by
          simpa [rH, hc] using (componentDartEquiv c r).2
        exact False.elim
          (not_mem_deletedBridgeLeft_and_right d hbridge rH.fst
            ⟨hrLeft, hrRight⟩)
      · have hqLeft :=
          crossSwapped_symm_cycle_mem_left R T d hbridge qH hqS
        have hqRight : qH.fst ∈ (DeletedBridgeRightComponent G d).supp := by
          simpa [qH, hc] using (componentDartEquiv c q).2
        exact False.elim
          (not_mem_deletedBridgeLeft_and_right d hbridge qH.fst
            ⟨hqLeft, hqRight⟩)

    · apply (deletedFace_sameCycle_iff_crossSwappedOld R d qH rH).2
      exact hqS.symm.trans hrS

  · exact
      deletedFace_sameCycle_of_same_nonincident_oldFace
        R d hbridge qH rH hold hroot

/-- Component faces are equivalent to their image in the old face type. -/
noncomputable def bridgeComponentFaceEquivOldImage
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (hbridge : G.IsBridge d.edge)
    (c : (DeletedHostGraph G d).ConnectedComponent) :
    (componentRotationSystem
      (rotationSystemAfterDartDeletion R d) c).Face ≃
      Set.range (bridgeComponentFaceToOldFace R d hbridge c) :=
  Equiv.ofInjective
    (bridgeComponentFaceToOldFace R d hbridge c)
    (bridgeComponentFaceToOldFace_injective R T d hbridge c)

/-! ### C3. The old dual tree splits into component dual trees -/

/-- Old faces represented by a face of the selected deleted component. -/
def BridgeOldFaceInComponent
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (hbridge : G.IsBridge d.edge)
    (c : (DeletedHostGraph G d).ConnectedComponent)
    (f : R.Face) : Prop :=
  ∃ fc : (componentRotationSystem
      (rotationSystemAfterDartDeletion R d) c).Face,
    bridgeComponentFaceToOldFace R d hbridge c fc = f

/-- An old dual edge incident with a non-bridge-face vertex cannot leave the
selected deleted component's old-face image. -/
theorem bridgeOldFaceInComponent_of_dual_adj
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (tp : T.primalTree.edgeSet)
    (hpart : T.edgePartition (dartHostEdge d) = Sum.inl tp)
    (hbridge : G.IsBridge d.edge)
    (c : (DeletedHostGraph G d).ConnectedComponent)
    {f g : R.Face}
    (hfg : T.dualTree.Adj f g)
    (hfRoot : f ≠ R.faceOfDart d)
    (hf : BridgeOldFaceInComponent R d hbridge c f) :
    BridgeOldFaceInComponent R d hbridge c g := by
  classical
  rcases hf with ⟨fc, hfc⟩

  let t : T.dualTree.edgeSet := ⟨s(f, g), by simpa using hfg⟩
  let eOld : G.edgeSet := T.edgePartition.symm (Sum.inr t)
  let qOld : G.Dart := FundamentalCutDualParity.chosenDartOfEdge G eOld

  have heNe : (eOld : Sym2 V) ≠ d.edge := by
    intro heq
    have heSubtype : eOld = dartHostEdge d := by
      apply Subtype.ext
      simpa [dartHostEdge] using heq
    have hpartition := congrArg T.edgePartition heSubtype
    rw [T.edgePartition.apply_symm_apply, hpart] at hpartition
    cases hpartition

  have hqNe : qOld.edge ≠ d.edge := by
    simpa [qOld, FundamentalCutDualParity.chosenDartOfEdge_edge] using heNe

  let qNew : (DeletedHostGraph G d).Dart :=
    deletedDartOfOldDart d qOld hqNe

  have hpair :
      s(f, g) = s(R.faceOfDart qOld, R.faceOfDart qOld.symm) := by
    change (t : Sym2 R.Face) = _
    exact FundamentalCutDualParity.chosenDartOfDualPartition_face_pair R T t

  let rC :
      (componentRotationSystem
        (rotationSystemAfterDartDeletion R d) c).Face := fc
  let rD : c.toSimpleGraph.Dart := Quotient.out rC
  let rNew : (DeletedHostGraph G d).Dart := (componentDartEquiv c rD).1

  have hrFace :
      oldFaceOfDeletedDart R d rNew = f := by
    have hout :
        (componentRotationSystem
          (rotationSystemAfterDartDeletion R d) c).faceOfDart rD = rC :=
      Quotient.out_eq rC
    calc
      oldFaceOfDeletedDart R d rNew =
          bridgeComponentFaceToOldFace R d hbridge c
            ((componentRotationSystem
              (rotationSystemAfterDartDeletion R d) c).faceOfDart rD) := rfl
      _ = bridgeComponentFaceToOldFace R d hbridge c rC := by rw [hout]
      _ = f := hfc

  rcases (Sym2.eq_iff.mp hpair) with horient | horient

  · rcases horient with ⟨hfq, hgq⟩

    have hqFace : oldFaceOfDeletedDart R d qNew = f := by
      rw [oldFaceOfDeletedDart_deletedDartOfOldDart]
      exact hfq.symm

    have hsameNew :
        (rotationSystemAfterDartDeletion R d).facePerm.SameCycle qNew rNew :=
      deletedFace_sameCycle_of_same_nonincident_oldFace
        R d hbridge qNew rNew (hqFace.trans hrFace.symm)
        (by
          intro hroot
          exact hfRoot (hqFace.symm.trans hroot))

    have hqMem : qNew.fst ∈ c.supp :=
      (deletedFace_sameCycle_mem_component_iff
        R d c hsameNew).2 (componentDartEquiv c rD).2

    have hqSymmMem : qNew.symm.fst ∈ c.supp := by
      change qNew.snd ∈ c.supp
      exact c.mem_supp_of_adj_mem_supp hqMem qNew.adj

    let qC : c.toSimpleGraph.Dart :=
      (componentDartEquiv c).symm ⟨qNew, hqMem⟩

    refine
      ⟨(componentRotationSystem
          (rotationSystemAfterDartDeletion R d) c).faceOfDart qC.symm, ?_⟩

    change oldFaceOfDeletedDart R d (componentDartEquiv c qC.symm).1 = g
    rw [componentDartEquiv_symm_val]
    have hqC : componentDartEquiv c qC = ⟨qNew, hqMem⟩ :=
      (componentDartEquiv c).apply_symm_apply _
    have hqCval : (componentDartEquiv c qC).1 = qNew :=
      congrArg Subtype.val hqC
    rw [hqCval]
    rw [deletedDartOfOldDart_symm]
    rw [oldFaceOfDeletedDart_deletedDartOfOldDart]
    exact hgq.symm

  · rcases horient with ⟨hfq, hgq⟩

    have hqSymmFace : oldFaceOfDeletedDart R d qNew.symm = f := by
      rw [deletedDartOfOldDart_symm]
      rw [oldFaceOfDeletedDart_deletedDartOfOldDart]
      exact hfq.symm

    have hsameNew :
        (rotationSystemAfterDartDeletion R d).facePerm.SameCycle
          qNew.symm rNew :=
      deletedFace_sameCycle_of_same_nonincident_oldFace
        R d hbridge qNew.symm rNew
        (hqSymmFace.trans hrFace.symm)
        (by
          intro hroot
          exact hfRoot (hqSymmFace.symm.trans hroot))

    have hqSymmMem : qNew.symm.fst ∈ c.supp :=
      (deletedFace_sameCycle_mem_component_iff
        R d c hsameNew).2 (componentDartEquiv c rD).2

    have hqMem : qNew.fst ∈ c.supp := by
      change qNew.fst ∈ c.supp
      exact c.mem_supp_of_adj_mem_supp hqSymmMem qNew.adj.symm

    let qC : c.toSimpleGraph.Dart :=
      (componentDartEquiv c).symm ⟨qNew, hqMem⟩

    refine
      ⟨(componentRotationSystem
          (rotationSystemAfterDartDeletion R d) c).faceOfDart qC, ?_⟩

    change oldFaceOfDeletedDart R d (componentDartEquiv c qC).1 = g
    have hqC : componentDartEquiv c qC = ⟨qNew, hqMem⟩ :=
      (componentDartEquiv c).apply_symm_apply _
    have hqCval : (componentDartEquiv c qC).1 = qNew :=
      congrArg Subtype.val hqC
    rw [hqCval]
    rw [oldFaceOfDeletedDart_deletedDartOfOldDart]
    exact hgq.symm

/-- A nonempty-dart bridge component contains the old bridge face in its old
face image. -/
theorem bridgeIncidentOldFaceInComponent
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (tp : T.primalTree.edgeSet)
    (hpart : T.edgePartition (dartHostEdge d) = Sum.inl tp)
    (hbridge : G.IsBridge d.edge)
    (c : (DeletedHostGraph G d).ConnectedComponent)
    (q0 : c.toSimpleGraph.Dart) :
    BridgeOldFaceInComponent R d hbridge c (R.faceOfDart d) := by
  let S := componentRotationSystem
    (rotationSystemAfterDartDeletion R d) c
  let f0 : S.Face := S.faceOfDart q0
  let start : R.Face := bridgeComponentFaceToOldFace R d hbridge c f0

  have hstart : BridgeOldFaceInComponent R d hbridge c start :=
    ⟨f0, rfl⟩

  rcases T.dualTree_isTree.preconnected start (R.faceOfDart d) with ⟨p⟩

  have propagate :
      ∀ {x y : R.Face},
        T.dualTree.Walk x y →
        y = R.faceOfDart d →
        BridgeOldFaceInComponent R d hbridge c x →
        BridgeOldFaceInComponent R d hbridge c (R.faceOfDart d) := by
    intro x y p hy
    induction p with
    | nil =>
        intro hx
        simpa [hy] using hx

    | @cons x z y hxz p ih =>
        intro hx
        by_cases hxRoot : x = R.faceOfDart d
        · simpa [hxRoot] using hx
        · exact
            ih hy
              (bridgeOldFaceInComponent_of_dual_adj
                R T d tp hpart hbridge c hxz hxRoot hx)

  exact propagate p rfl hstart

/-- The old dual tree induced on the old-face image of one deleted component. -/
def bridgeComponentOldDualTree
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (hbridge : G.IsBridge d.edge)
    (c : (DeletedHostGraph G d).ConnectedComponent) :
    SimpleGraph (Set.range
      (bridgeComponentFaceToOldFace R d hbridge c)) :=
  T.dualTree.induce
    (Set.range (bridgeComponentFaceToOldFace R d hbridge c))

/-- The induced old-face dual graph of a component with a dart is a tree. -/
theorem bridgeComponentOldDualTree_isTree
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (tp : T.primalTree.edgeSet)
    (hpart : T.edgePartition (dartHostEdge d) = Sum.inl tp)
    (hbridge : G.IsBridge d.edge)
    (c : (DeletedHostGraph G d).ConnectedComponent)
    (q0 : c.toSimpleGraph.Dart) :
    (bridgeComponentOldDualTree R T d hbridge c).IsTree := by
  let φ := bridgeComponentFaceToOldFace R d hbridge c
  have hrootRange : R.faceOfDart d ∈ Set.range φ :=
    bridgeIncidentOldFaceInComponent
      R T d tp hpart hbridge c q0

  let root : Set.range φ := ⟨R.faceOfDart d, hrootRange⟩

  have reachRoot :
      ∀ a : Set.range φ,
        (bridgeComponentOldDualTree R T d hbridge c).Reachable a root := by
    intro a
    rcases T.dualTree_isTree.preconnected a.1 root.1 with ⟨p⟩

    have lift :
        ∀ {x y : R.Face}
          (p : T.dualTree.Walk x y),
          y = root.1 →
          ∀ (ax : Set.range φ),
            ax.1 = x →
            (bridgeComponentOldDualTree R T d hbridge c).Reachable ax root := by
      intro x y p hy
      induction p with
      | nil =>
          intro ax hax
          have hval : ax.1 = root.1 := hax.trans hy
          have hsub : ax = root := Subtype.ext hval
          subst ax
          exact SimpleGraph.Reachable.refl root

      | @cons x z y hxz p ih =>
          intro ax hax
          by_cases hxRoot : x = R.faceOfDart d
          · have hval : ax.1 = root.1 := hax.trans hxRoot
            have hsub : ax = root := Subtype.ext hval
            subst ax
            exact SimpleGraph.Reachable.refl root

          · have hxImage : BridgeOldFaceInComponent R d hbridge c x := by
              rcases ax.2 with ⟨fc, hfc⟩
              exact ⟨fc, hfc.trans hax⟩

            have hzImage : BridgeOldFaceInComponent R d hbridge c z :=
              bridgeOldFaceInComponent_of_dual_adj
                R T d tp hpart hbridge c hxz hxRoot hxImage

            rcases hzImage with ⟨fcZ, hfcZ⟩
            let az : Set.range φ := ⟨z, ⟨fcZ, hfcZ⟩⟩

            have hAdj :
                (bridgeComponentOldDualTree R T d hbridge c).Adj ax az := by
              change T.dualTree.Adj ax.1 az.1
              simpa [az, hax] using hxz

            exact hAdj.reachable.trans (ih hy az rfl)

    exact lift p rfl a rfl

  refine
    { preconnected := ?_
      nonempty := ?_
      isAcyclic := ?_ }

  · intro a b
    exact (reachRoot a).trans (reachRoot b).symm

  · let S := componentRotationSystem
      (rotationSystemAfterDartDeletion R d) c
    let f0 : S.Face := S.faceOfDart q0
    exact ⟨⟨φ f0, ⟨f0, rfl⟩⟩⟩

  · exact T.dualTree_isTree.isAcyclic.induce
      (Set.range φ)

/-- The actual component dual tree, obtained by transporting the induced old
subtree across the component-face image equivalence. -/
noncomputable def bridgeComponentDualTree
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (hbridge : G.IsBridge d.edge)
    (c : (DeletedHostGraph G d).ConnectedComponent) :
    SimpleGraph
      (componentRotationSystem
        (rotationSystemAfterDartDeletion R d) c).Face :=
  (bridgeComponentOldDualTree R T d hbridge c).map
    (bridgeComponentFaceEquivOldImage R T d hbridge c).symm

/-- Every component containing a dart receives an actual dual tree. -/
theorem bridgeComponentDualTree_isTree
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (tp : T.primalTree.edgeSet)
    (hpart : T.edgePartition (dartHostEdge d) = Sum.inl tp)
    (hbridge : G.IsBridge d.edge)
    (c : (DeletedHostGraph G d).ConnectedComponent)
    (q0 : c.toSimpleGraph.Dart) :
    (bridgeComponentDualTree R T d hbridge c).IsTree := by
  exact
    (SimpleGraph.Iso.map
      (bridgeComponentFaceEquivOldImage R T d hbridge c).symm
      (bridgeComponentOldDualTree R T d hbridge c)).isTree_iff.mp
      (bridgeComponentOldDualTree_isTree
        R T d tp hpart hbridge c q0)

/-- Left bridge-side specialization. -/
theorem leftBridgeDeletionDualTree_isTree
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (tp : T.primalTree.edgeSet)
    (hpart : T.edgePartition (dartHostEdge d) = Sum.inl tp)
    (hbridge : G.IsBridge d.edge)
    (q0 : (DeletedBridgeLeftComponent G d).toSimpleGraph.Dart) :
    (bridgeComponentDualTree
      R T d hbridge (DeletedBridgeLeftComponent G d)).IsTree :=
  bridgeComponentDualTree_isTree
    R T d tp hpart hbridge
    (DeletedBridgeLeftComponent G d) q0

/-- Right bridge-side specialization. -/
theorem rightBridgeDeletionDualTree_isTree
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (tp : T.primalTree.edgeSet)
    (hpart : T.edgePartition (dartHostEdge d) = Sum.inl tp)
    (hbridge : G.IsBridge d.edge)
    (q0 : (DeletedBridgeRightComponent G d).toSimpleGraph.Dart) :
    (bridgeComponentDualTree
      R T d hbridge (DeletedBridgeRightComponent G d)).IsTree :=
  bridgeComponentDualTree_isTree
    R T d tp hpart hbridge
    (DeletedBridgeRightComponent G d) q0

end OneEdgeTreeCotree
end FiveColor
end GraphFormalization

/-!
## Certificates for the bridge components

Classify the surviving edges on each side using the old partition. Transport the dual
edges to the new face types and combine the two component certificates.
-/

namespace GraphFormalization

universe u

open SimpleGraph

namespace FiveColor
namespace OneEdgeTreeCotree

open OneEdgeRotation
open OneEdgeTreeCotree


variable {V : Type u} {G : SimpleGraph V}

/-! ### Elementary subtype-edge transport -/

/-- Mapping unordered pairs along an injective function is injective. -/
theorem sym2_map_injective_of_injective
    {A B : Type*}
    (f : A → B)
    (hf : Function.Injective f) :
    Function.Injective (Sym2.map f) := by
  intro e g heg
  revert g
  refine Sym2.inductionOn e ?_
  intro a b g
  refine Sym2.inductionOn g ?_
  intro c d h
  apply Sym2.eq_iff.mpr
  rcases Sym2.eq_iff.mp h with hdir | hrev
  · exact Or.inl ⟨hf hdir.1, hf hdir.2⟩
  · exact Or.inr ⟨hf hrev.1, hf hrev.2⟩

/-- Mapping unordered pairs along a subtype inclusion is injective. -/
theorem sym2_map_subtypeVal_injective
    {A : Type*} {p : A → Prop} :
    Function.Injective
      (Sym2.map (fun z : {a : A // p a} => (z : A))) := by
  intro e f hef
  revert f
  refine Sym2.inductionOn e ?_
  intro a b f
  refine Sym2.inductionOn f ?_
  intro c d h
  apply Sym2.eq_iff.mpr
  rcases Sym2.eq_iff.mp h with hdir | hrev
  · exact Or.inl
      ⟨Subtype.ext hdir.1,
        Subtype.ext hdir.2⟩
  · exact Or.inr
      ⟨Subtype.ext hrev.1,
        Subtype.ext hrev.2⟩

/-- Regard a component edge first as an edge of the deleted host and then as a
surviving edge of the old host. -/
@[deprecated_arg T _T (since := "2026-12-07")]
noncomputable def bridgeComponentOldHostEdge
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (_T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (c : (DeletedHostGraph G d).ConnectedComponent)
    (e : c.toSimpleGraph.edgeSet) :
    G.edgeSet := by
  exact ((deletedHostEdgeSetEquiv G d)
    (SimpleGraph.Hom.mapEdgeSet c.toSimpleGraph_hom e)).1

@[simp]
theorem bridgeComponentOldHostEdge_coe
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (c : (DeletedHostGraph G d).ConnectedComponent)
    (e : c.toSimpleGraph.edgeSet) :
    (bridgeComponentOldHostEdge R T d c e : Sym2 V) =
      Sym2.map (fun z : c => (z : V)) (e : Sym2 c) := by
  change
    (SimpleGraph.Hom.mapEdgeSet c.toSimpleGraph_hom e : Sym2 V) =
      Sym2.map (fun z : c => (z : V)) (e : Sym2 c)
  exact SimpleGraph.Hom.mapEdgeSet_coe c.toSimpleGraph_hom e

/-- The old-host edge attached to a component edge determines that component
edge uniquely. -/
theorem bridgeComponentOldHostEdge_injective
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (c : (DeletedHostGraph G d).ConnectedComponent) :
    Function.Injective
      (bridgeComponentOldHostEdge R T d c) := by
  intro e f hef
  apply Subtype.ext
  apply sym2_map_subtypeVal_injective
  have h := congrArg Subtype.val hef
  simpa [bridgeComponentOldHostEdge_coe] using h

/-- The old edge attached to a component edge is different from the deleted
bridge edge. -/
theorem bridgeComponentOldHostEdge_ne_deleted
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (c : (DeletedHostGraph G d).ConnectedComponent)
    (e : c.toSimpleGraph.edgeSet) :
    (bridgeComponentOldHostEdge R T d c e : Sym2 V) ≠ d.edge := by
  let eDeleted : (DeletedHostGraph G d).edgeSet :=
    SimpleGraph.Hom.mapEdgeSet c.toSimpleGraph_hom e
  let eAway := deletedHostEdgeSetEquiv G d eDeleted
  have hAway : eAway.1 ≠ dartHostEdge d := eAway.2
  intro hEq
  apply hAway
  apply Subtype.ext
  simpa [bridgeComponentOldHostEdge, eDeleted, eAway, dartHostEdge]
    using hEq

/-! ### The primal tree on an arbitrary bridge component -/

/-- The restricted surviving primal forest is a tree on either endpoint
component of a bridge deletion. -/
theorem bridgeComponentPrimalForest_isTree
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (hbridge : G.IsBridge d.edge)
    (c : (DeletedHostGraph G d).ConnectedComponent) :
    (deletedComponentPrimalForest R T d c).IsTree := by
  rcases deletedHost_component_eq_endpoint_iff_of_isBridge
      R T d hbridge c with hc | hc
  · subst c
    exact deletedComponentPrimalForest_left_isTree_of_bridge
      R T d hbridge
  · subst c
    exact deletedComponentPrimalForest_right_isTree_of_bridge
      R T d hbridge

/-! ### Concrete equivalence on component dual edges -/

/-- Edge transport accompanying the face-image graph isomorphism. -/
noncomputable def bridgeComponentDualEdgeEquiv
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (hbridge : G.IsBridge d.edge)
    (c : (DeletedHostGraph G d).ConnectedComponent) :
    (bridgeComponentOldDualTree R T d hbridge c).edgeSet ≃
      (bridgeComponentDualTree R T d hbridge c).edgeSet :=
  (SimpleGraph.Iso.map
    (bridgeComponentFaceEquivOldImage R T d hbridge c).symm
    (bridgeComponentOldDualTree R T d hbridge c)).mapEdgeSet

/-- The inclusion of the induced old-face dual tree into the old dual tree. -/
def bridgeComponentOldDualTreeHom
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (hbridge : G.IsBridge d.edge)
    (c : (DeletedHostGraph G d).ConnectedComponent) :
    bridgeComponentOldDualTree R T d hbridge c →g T.dualTree where
  toFun := Subtype.val
  map_rel' := by
    intro f g hfg
    exact hfg

/-- Forget the face-image subtypes on an induced old dual edge. -/
noncomputable def oldDualEdgeOfBridgeComponentDualEdge
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (hbridge : G.IsBridge d.edge)
    (c : (DeletedHostGraph G d).ConnectedComponent)
    (t : (bridgeComponentDualTree R T d hbridge c).edgeSet) :
    T.dualTree.edgeSet :=
  SimpleGraph.Hom.mapEdgeSet
    (bridgeComponentOldDualTreeHom R T d hbridge c)
    ((bridgeComponentDualEdgeEquiv R T d hbridge c).symm t)

@[simp]
theorem oldDualEdgeOfBridgeComponentDualEdge_coe
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (hbridge : G.IsBridge d.edge)
    (c : (DeletedHostGraph G d).ConnectedComponent)
    (t : (bridgeComponentDualTree R T d hbridge c).edgeSet) :
    (oldDualEdgeOfBridgeComponentDualEdge
        R T d hbridge c t : Sym2 R.Face) =
      Sym2.map Subtype.val
        ((bridgeComponentDualEdgeEquiv
          R T d hbridge c).symm t :
          Sym2 (Set.range
            (bridgeComponentFaceToOldFace R d hbridge c))) := by
  unfold oldDualEdgeOfBridgeComponentDualEdge
  rw [SimpleGraph.Hom.mapEdgeSet_coe]
  rfl

/-- A component dual edge is uniquely determined by its underlying old dual
edge. -/
theorem oldDualEdgeOfBridgeComponentDualEdge_injective
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (hbridge : G.IsBridge d.edge)
    (c : (DeletedHostGraph G d).ConnectedComponent) :
    Function.Injective
      (oldDualEdgeOfBridgeComponentDualEdge
        R T d hbridge c) := by
  classical
  intro a b hab
  let E := bridgeComponentDualEdgeEquiv R T d hbridge c
  apply E.symm.injective
  apply Subtype.ext
  apply sym2_map_subtypeVal_injective
  have h := congrArg Subtype.val hab
  simpa [oldDualEdgeOfBridgeComponentDualEdge_coe, E] using h

/-! ### Turning an old dual classification into a component dual edge -/

/-- A chosen old dual classification of a component edge determines an edge of
the induced old-face dual tree. -/
noncomputable def inducedDualEdgeOfBridgeComponentEdge
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (hbridge : G.IsBridge d.edge)
    (c : (DeletedHostGraph G d).ConnectedComponent)
    (e : c.toSimpleGraph.edgeSet)
    (td : T.dualTree.edgeSet)
    (hpart :
      T.edgePartition (bridgeComponentOldHostEdge R T d c e) =
        Sum.inr td) :
    (bridgeComponentOldDualTree R T d hbridge c).edgeSet := by
  classical

  let eDeleted : (DeletedHostGraph G d).edgeSet :=
    SimpleGraph.Hom.mapEdgeSet c.toSimpleGraph_hom e
  let eAway := deletedHostEdgeSetEquiv G d eDeleted
  let eOld : G.edgeSet := eAway.1

  have hGeom := T.dual_part_is_face_edge eOld td hpart
  let qOld : G.Dart := Classical.choose hGeom
  have hqEdge : qOld.edge = (eOld : Sym2 V) :=
    (Classical.choose_spec hGeom).1
  have hqFaces :
      (td : Sym2 R.Face) =
        s(R.faceOfDart qOld, R.faceOfDart qOld.symm) :=
    (Classical.choose_spec hGeom).2

  have hqNe : qOld.edge ≠ d.edge := by
    intro hEq
    apply eAway.2
    apply Subtype.ext
    simpa [eOld, dartHostEdge] using hqEdge.symm.trans hEq

  let qNew : (DeletedHostGraph G d).Dart :=
    deletedDartOfOldDart d qOld hqNe

  let rC : c.toSimpleGraph.Dart :=
    FundamentalCutDualParity.chosenDartOfEdge c.toSimpleGraph e
  let rNew : (DeletedHostGraph G d).Dart :=
    (componentDartEquiv c rC).1

  have hqEdgeNew :
      qNew.edge =
        Sym2.map (fun z : c => (z : V)) (e : Sym2 c) := by
    calc
      qNew.edge = qOld.edge := rfl
      _ = (eOld : Sym2 V) := hqEdge
      _ = (bridgeComponentOldHostEdge R T d c e : Sym2 V) := rfl
      _ = Sym2.map (fun z : c => (z : V)) (e : Sym2 c) :=
        bridgeComponentOldHostEdge_coe R T d c e

  have hrEdgeNew :
      rNew.edge =
        Sym2.map (fun z : c => (z : V)) (e : Sym2 c) := by
    rw [← FundamentalCutDualParity.chosenDartOfEdge_edge
      c.toSimpleGraph e]
    rfl

  have hqMem : qNew.fst ∈ c.supp := by
    rcases
        (SimpleGraph.dart_edge_eq_iff qNew rNew).mp
          (hqEdgeNew.trans hrEdgeNew.symm) with h | h
    · rw [h]
      exact (componentDartEquiv c rC).2
    · rw [h]
      change rNew.snd ∈ c.supp
      exact c.mem_supp_of_adj_mem_supp
        (componentDartEquiv c rC).2 rNew.adj

  let qC : c.toSimpleGraph.Dart :=
    (componentDartEquiv c).symm ⟨qNew, hqMem⟩

  have hqC : componentDartEquiv c qC = ⟨qNew, hqMem⟩ :=
    (componentDartEquiv c).apply_symm_apply _
  have hqCval : (componentDartEquiv c qC).1 = qNew :=
    congrArg Subtype.val hqC

  let S := componentRotationSystem
    (rotationSystemAfterDartDeletion R d) c
  let φ := bridgeComponentFaceToOldFace R d hbridge c
  let fC : S.Face := S.faceOfDart qC
  let gC : S.Face := S.faceOfDart qC.symm

  have hfOld : φ fC = R.faceOfDart qOld := by
    change oldFaceOfDeletedDart R d (componentDartEquiv c qC).1 = _
    rw [hqCval]
    exact oldFaceOfDeletedDart_deletedDartOfOldDart R d qOld hqNe

  have hgOld : φ gC = R.faceOfDart qOld.symm := by
    change oldFaceOfDeletedDart R d
      (componentDartEquiv c qC.symm).1 = _
    rw [componentDartEquiv_symm_val]
    rw [hqCval]
    rw [deletedDartOfOldDart_symm]
    exact oldFaceOfDeletedDart_deletedDartOfOldDart
      R d qOld.symm (by simpa using hqNe)

  let fOld : Set.range φ :=
    ⟨R.faceOfDart qOld, ⟨fC, hfOld⟩⟩
  let gOld : Set.range φ :=
    ⟨R.faceOfDart qOld.symm, ⟨gC, hgOld⟩⟩

  refine ⟨s(fOld, gOld), ?_⟩
  change T.dualTree.Adj (fOld : R.Face) (gOld : R.Face)
  have htd :
      T.dualTree.Adj
        (R.faceOfDart qOld)
        (R.faceOfDart qOld.symm) := by
    simpa [hqFaces] using td.2
  exact htd

/-- The preceding induced edge remembers exactly the classified old dual
edge. -/
theorem inducedDualEdgeOfBridgeComponentEdge_old_value
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (hbridge : G.IsBridge d.edge)
    (c : (DeletedHostGraph G d).ConnectedComponent)
    (e : c.toSimpleGraph.edgeSet)
    (td : T.dualTree.edgeSet)
    (hpart :
      T.edgePartition (bridgeComponentOldHostEdge R T d c e) =
        Sum.inr td) :
    (oldDualEdgeOfBridgeComponentDualEdge R T d hbridge c
      (bridgeComponentDualEdgeEquiv R T d hbridge c
        (inducedDualEdgeOfBridgeComponentEdge
          R T d hbridge c e td hpart))) = td := by
  classical
  apply Subtype.ext

  let eDeleted : (DeletedHostGraph G d).edgeSet :=
    SimpleGraph.Hom.mapEdgeSet c.toSimpleGraph_hom e
  let eAway := deletedHostEdgeSetEquiv G d eDeleted
  let eOld : G.edgeSet := eAway.1
  have hGeom := T.dual_part_is_face_edge eOld td hpart
  let qOld : G.Dart := Classical.choose hGeom
  have hqFaces :
      (td : Sym2 R.Face) =
        s(R.faceOfDart qOld, R.faceOfDart qOld.symm) :=
    (Classical.choose_spec hGeom).2

  rw [oldDualEdgeOfBridgeComponentDualEdge_coe]
  rw [(bridgeComponentDualEdgeEquiv
      R T d hbridge c).symm_apply_apply]
  change
    s(R.faceOfDart qOld, R.faceOfDart qOld.symm) =
      (td : Sym2 R.Face)
  exact hqFaces.symm

/-! ### The bridge-component edge classifier -/

/-- The component edge obtained when the old partition classifies the edge as
primal. Its underlying unordered pair is definitionally the original
component edge. -/
noncomputable def bridgeComponentPrimalEdgeOfPartition
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (c : (DeletedHostGraph G d).ConnectedComponent)
    (e : c.toSimpleGraph.edgeSet)
    (tpOld : T.primalTree.edgeSet)
    (hpart :
      T.edgePartition
          (bridgeComponentOldHostEdge R T d c e) =
        Sum.inl tpOld) :
    (deletedComponentPrimalForest R T d c).edgeSet := by
  classical

  refine ⟨(e : Sym2 c), ?_⟩

  have hval :
      (bridgeComponentOldHostEdge
          R T d c e : Sym2 V) =
        (tpOld : Sym2 V) :=
    T.primal_part_preserves_edge
      (bridgeComponentOldHostEdge R T d c e)
      tpOld
      hpart

  have hne :
      (bridgeComponentOldHostEdge
          R T d c e : Sym2 V) ≠
        d.edge :=
    bridgeComponentOldHostEdge_ne_deleted
      R T d c e

  let qC : c.toSimpleGraph.Dart :=
    FundamentalCutDualParity.chosenDartOfEdge
      c.toSimpleGraph e

  have hqCEdge :
      qC.edge = (e : Sym2 c) :=
    FundamentalCutDualParity.chosenDartOfEdge_edge
      c.toSimpleGraph e

  have hOldEdgePair :
      (bridgeComponentOldHostEdge
          R T d c e : Sym2 V) =
        s((qC.fst : V), (qC.snd : V)) := by
    calc
      (bridgeComponentOldHostEdge
          R T d c e : Sym2 V) =
          Sym2.map
            (fun z : c => (z : V))
            (e : Sym2 c) :=
        bridgeComponentOldHostEdge_coe
          R T d c e

      _ =
          Sym2.map
            (fun z : c => (z : V))
            qC.edge := by
        rw [hqCEdge]

      _ =
          s((qC.fst : V), (qC.snd : V)) := by
        change
          Sym2.map
              (fun z : c => (z : V))
              s(qC.fst, qC.snd) =
            s((qC.fst : V), (qC.snd : V))
        simp only [Sym2.map_mk]

  let qPrimal : T.primalTree.Dart :=
    FundamentalCutDualParity.chosenDartOfEdge
      T.primalTree tpOld

  have hqPrimalEdge :
      qPrimal.edge = (tpOld : Sym2 V) :=
    FundamentalCutDualParity.chosenDartOfEdge_edge
      T.primalTree tpOld

  have hEdge :
      qPrimal.edge =
        s((qC.fst : V), (qC.snd : V)) := by
    calc
      qPrimal.edge =
          (tpOld : Sym2 V) :=
        hqPrimalEdge

      _ =
          (bridgeComponentOldHostEdge
            R T d c e : Sym2 V) :=
        hval.symm

      _ =
          s((qC.fst : V), (qC.snd : V)) :=
        hOldEdgePair

  have hPrimalAdj :
      T.primalTree.Adj
        (qC.fst : V)
        (qC.snd : V) := by
    rcases Sym2.eq_iff.mp hEdge with hdirect | hreverse

    · rcases hdirect with ⟨hfst, hsnd⟩
      rw [← hfst, ← hsnd]
      exact qPrimal.adj

    · rcases hreverse with ⟨hfst, hsnd⟩
      rw [← hsnd, ← hfst]
      exact qPrimal.adj.symm

  have hDeletedAdj :
      (deletedPrimalForest T d).Adj
        (qC.fst : V)
        (qC.snd : V) := by
    rw [
      deletedPrimalForest,
      SimpleGraph.deleteEdges_adj
    ]

    refine ⟨hPrimalAdj, ?_⟩

    intro hmem

    have hpair :
        s((qC.fst : V), (qC.snd : V)) =
          d.edge := by
      simpa only [Set.mem_singleton_iff] using hmem

    apply hne
    exact hOldEdgePair.trans hpair

  have hComponentAdj :
      (deletedComponentPrimalForest
          R T d c).Adj qC.fst qC.snd := by
    change
      (deletedPrimalForest T d).Adj
        (qC.fst : V)
        (qC.snd : V)

    exact hDeletedAdj

  let qForest :
      (deletedComponentPrimalForest
        R T d c).Dart :=
    ⟨(qC.fst, qC.snd), hComponentAdj⟩

  have hqForestEdge :
      qForest.edge = (e : Sym2 c) := by
    change qC.edge = (e : Sym2 c)
    exact hqCEdge

  rw [← hqForestEdge]
  exact qForest.edge_mem

@[simp]
theorem bridgeComponentPrimalEdgeOfPartition_coe
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (c : (DeletedHostGraph G d).ConnectedComponent)
    (e : c.toSimpleGraph.edgeSet)
    (tpOld : T.primalTree.edgeSet)
    (hpart :
      T.edgePartition (bridgeComponentOldHostEdge R T d c e) =
        Sum.inl tpOld) :
    (bridgeComponentPrimalEdgeOfPartition
        R T d c e tpOld hpart : Sym2 c) = (e : Sym2 c) :=
  rfl

/-- Classify every component edge by the old certificate. Old primal edges
remain primal and old dual edges are transported through the induced
dual tree. -/
noncomputable def bridgeComponentEdgeMap
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (hbridge : G.IsBridge d.edge)
    (c : (DeletedHostGraph G d).ConnectedComponent) :
    c.toSimpleGraph.edgeSet →
      ((deletedComponentPrimalForest R T d c).edgeSet ⊕
        (bridgeComponentDualTree R T d hbridge c).edgeSet) := by
  classical

  intro e

  exact
    match hpart :
        T.edgePartition
            (bridgeComponentOldHostEdge R T d c e) with

    | Sum.inl tpOld =>
        (Sum.inl
          (bridgeComponentPrimalEdgeOfPartition
            R T d c e tpOld hpart) :
          (deletedComponentPrimalForest R T d c).edgeSet ⊕
            (bridgeComponentDualTree
              R T d hbridge c).edgeSet)

    | Sum.inr td =>
        (Sum.inr
          (bridgeComponentDualEdgeEquiv
            R T d hbridge c
            (inducedDualEdgeOfBridgeComponentEdge
              R T d hbridge c e td hpart)) :
          (deletedComponentPrimalForest R T d c).edgeSet ⊕
            (bridgeComponentDualTree
              R T d hbridge c).edgeSet)


/-- Exact value of the component classifier in the old-primal branch. -/
theorem bridgeComponentEdgeMap_eq_inl
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (hbridge : G.IsBridge d.edge)
    (c : (DeletedHostGraph G d).ConnectedComponent)
    (e : c.toSimpleGraph.edgeSet)
    (tpOld : T.primalTree.edgeSet)
    (hpart :
      T.edgePartition
          (bridgeComponentOldHostEdge R T d c e) =
        Sum.inl tpOld) :
    bridgeComponentEdgeMap R T d hbridge c e =
      Sum.inl
        (bridgeComponentPrimalEdgeOfPartition
          R T d c e tpOld hpart) := by
  classical

  unfold bridgeComponentEdgeMap

  split

  · rename_i tp htp

    have htpEq : tp = tpOld := by
      apply Sum.inl.inj
      exact htp.symm.trans hpart

    subst tpOld

    apply congrArg
      (fun x :
          (deletedComponentPrimalForest R T d c).edgeSet =>
        (Sum.inl x :
          (deletedComponentPrimalForest R T d c).edgeSet ⊕
            (bridgeComponentDualTree
              R T d hbridge c).edgeSet))

    apply Subtype.ext
    rfl

  · rename_i td htd

    have hcontra :
        (Sum.inr td :
            T.primalTree.edgeSet ⊕ T.dualTree.edgeSet) =
          Sum.inl tpOld := htd.symm.trans hpart

    cases hcontra

/-- Exact value of the component classifier in the old-dual branch. -/
theorem bridgeComponentEdgeMap_eq_inr
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (hbridge : G.IsBridge d.edge)
    (c : (DeletedHostGraph G d).ConnectedComponent)
    (e : c.toSimpleGraph.edgeSet)
    (td : T.dualTree.edgeSet)
    (hpart :
      T.edgePartition
          (bridgeComponentOldHostEdge R T d c e) =
        Sum.inr td) :
    bridgeComponentEdgeMap R T d hbridge c e =
      Sum.inr
        (bridgeComponentDualEdgeEquiv
          R T d hbridge c
          (inducedDualEdgeOfBridgeComponentEdge
            R T d hbridge c e td hpart)) := by
  classical

  unfold bridgeComponentEdgeMap
  split

  · rename_i tp htp

    have hbad :
        (Sum.inl tp :
          T.primalTree.edgeSet ⊕ T.dualTree.edgeSet) =
        Sum.inr td := htp.symm.trans hpart

    cases hbad

  · rename_i td' htd'

    have htdEq : td' = td := by
      apply Sum.inr.inj
      exact htd'.symm.trans hpart

    cases htdEq

    have hproof : htd' = hpart := Subsingleton.elim _ _

    cases hproof
    rfl

/-- In the dual branch the classifier remembers the exact old dual edge. -/
theorem bridgeComponentEdgeMap_dual_old_value
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (hbridge : G.IsBridge d.edge)
    (c : (DeletedHostGraph G d).ConnectedComponent)
    (e : c.toSimpleGraph.edgeSet)
    (td : T.dualTree.edgeSet)
    (hpart :
      T.edgePartition (bridgeComponentOldHostEdge R T d c e) =
        Sum.inr td) :
    oldDualEdgeOfBridgeComponentDualEdge R T d hbridge c
      (bridgeComponentDualEdgeEquiv R T d hbridge c
        (inducedDualEdgeOfBridgeComponentEdge
          R T d hbridge c e td hpart)) = td :=
  inducedDualEdgeOfBridgeComponentEdge_old_value
    R T d hbridge c e td hpart




/-- The component classifier is injective.  Equality on the primal side is
read from the underlying component edge.  Equality on the dual side is pulled
back first to the old dual edge and then through the old edge partition. -/
theorem bridgeComponentEdgeMap_injective
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (hbridge : G.IsBridge d.edge)
    (c : (DeletedHostGraph G d).ConnectedComponent) :
    Function.Injective (bridgeComponentEdgeMap R T d hbridge c) := by
  classical
  intro e f hef
  cases he : T.edgePartition
      (bridgeComponentOldHostEdge R T d c e) with
  | inl te =>
      cases hf : T.edgePartition
          (bridgeComponentOldHostEdge R T d c f) with
      | inl tf =>
          have hmapE := bridgeComponentEdgeMap_eq_inl
            R T d hbridge c e te he
          have hmapF := bridgeComponentEdgeMap_eq_inl
            R T d hbridge c f tf hf
          rw [hmapE, hmapF] at hef
          have hsub :
              bridgeComponentPrimalEdgeOfPartition
                  R T d c e te he =
                bridgeComponentPrimalEdgeOfPartition
                  R T d c f tf hf :=
            Sum.inl.inj hef
          apply Subtype.ext
          have hval := congrArg Subtype.val hsub
          simpa using hval

      | inr tf =>
          have hmapE := bridgeComponentEdgeMap_eq_inl
            R T d hbridge c e te he
          have hmapF := bridgeComponentEdgeMap_eq_inr
            R T d hbridge c f tf hf
          rw [hmapE, hmapF] at hef
          cases hef

  | inr te =>
      cases hf : T.edgePartition
          (bridgeComponentOldHostEdge R T d c f) with
      | inl tf =>
          have hmapE := bridgeComponentEdgeMap_eq_inr
            R T d hbridge c e te he
          have hmapF := bridgeComponentEdgeMap_eq_inl
            R T d hbridge c f tf hf
          rw [hmapE, hmapF] at hef
          cases hef

      | inr tf =>
          have hmapE := bridgeComponentEdgeMap_eq_inr
            R T d hbridge c e te he
          have hmapF := bridgeComponentEdgeMap_eq_inr
            R T d hbridge c f tf hf
          rw [hmapE, hmapF] at hef
          have hdual :
              bridgeComponentDualEdgeEquiv R T d hbridge c
                  (inducedDualEdgeOfBridgeComponentEdge
                    R T d hbridge c e te he) =
                bridgeComponentDualEdgeEquiv R T d hbridge c
                  (inducedDualEdgeOfBridgeComponentEdge
                    R T d hbridge c f tf hf) :=
            Sum.inr.inj hef

          have hte : te = tf := by
            have hOld := congrArg
              (oldDualEdgeOfBridgeComponentDualEdge
                R T d hbridge c) hdual
            rw [bridgeComponentEdgeMap_dual_old_value
                  R T d hbridge c e te he,
                bridgeComponentEdgeMap_dual_old_value
                  R T d hbridge c f tf hf] at hOld
            exact hOld

          have hOldHost :
              bridgeComponentOldHostEdge R T d c e =
                bridgeComponentOldHostEdge R T d c f := by
            apply T.edgePartition.injective
            calc
              T.edgePartition (bridgeComponentOldHostEdge R T d c e) =
                  Sum.inr te := he
              _ = Sum.inr tf := by rw [hte]
              _ = T.edgePartition (bridgeComponentOldHostEdge R T d c f) :=
                hf.symm

          exact bridgeComponentOldHostEdge_injective R T d c hOldHost

/-! ### Every target primal edge has a component-edge preimage -/

/-- Inclusion of the restricted primal forest into its component graph. -/
def deletedComponentPrimalForestHom
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (c : (DeletedHostGraph G d).ConnectedComponent) :
    deletedComponentPrimalForest R T d c →g c.toSimpleGraph where
  toFun := id
  map_rel' := by
    intro a b hab
    exact deletedComponentPrimalForest_le R T d c hab

/-- A primal edge of the restricted forest is also an edge of the component
host graph. -/
noncomputable def bridgeComponentHostEdgeOfPrimal
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (c : (DeletedHostGraph G d).ConnectedComponent)
    (t : (deletedComponentPrimalForest R T d c).edgeSet) :
    c.toSimpleGraph.edgeSet :=
  SimpleGraph.Hom.mapEdgeSet
    (deletedComponentPrimalForestHom R T d c) t

@[simp]
theorem bridgeComponentHostEdgeOfPrimal_coe
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (c : (DeletedHostGraph G d).ConnectedComponent)
    (t : (deletedComponentPrimalForest R T d c).edgeSet) :
    (bridgeComponentHostEdgeOfPrimal R T d c t : Sym2 c) =
      (t : Sym2 c) := by
  classical

  unfold bridgeComponentHostEdgeOfPrimal
  rw [SimpleGraph.Hom.mapEdgeSet_coe]

  rcases t with ⟨z, hz⟩

  change
    Sym2.map
        (fun x : c =>
          (deletedComponentPrimalForestHom R T d c) x)
        z =
      z

  refine Sym2.inductionOn z ?_

  intro a b

  change s(a, b) = s(a, b)

  rfl

/-- The old host value of a restricted primal edge belongs to the old primal
tree. -/
noncomputable def oldPrimalEdgeOfBridgeComponentPrimal
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (c : (DeletedHostGraph G d).ConnectedComponent)
    (t : (deletedComponentPrimalForest R T d c).edgeSet) :
    T.primalTree.edgeSet := by
  classical
  refine
    ⟨Sym2.map (fun z : c => (z : V)) (t : Sym2 c), ?_⟩
  rcases t with ⟨z, hz⟩
  revert hz
  refine Sym2.inductionOn z ?_
  intro a b hab
  change T.primalTree.Adj (a : V) (b : V)
  change (deletedPrimalForest T d).Adj (a : V) (b : V) at hab
  exact (SimpleGraph.deleteEdges_adj.mp hab).1

@[simp]
theorem oldPrimalEdgeOfBridgeComponentPrimal_coe
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (c : (DeletedHostGraph G d).ConnectedComponent)
    (t : (deletedComponentPrimalForest R T d c).edgeSet) :
    (oldPrimalEdgeOfBridgeComponentPrimal R T d c t : Sym2 V) =
      Sym2.map (fun z : c => (z : V)) (t : Sym2 c) :=
  rfl

/-- The old partition classifies the component host edge underlying a
restricted primal edge as that exact old primal edge. -/
theorem bridgeComponentHostEdgeOfPrimal_partition
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (c : (DeletedHostGraph G d).ConnectedComponent)
    (t : (deletedComponentPrimalForest R T d c).edgeSet) :
    T.edgePartition
        (bridgeComponentOldHostEdge R T d c
          (bridgeComponentHostEdgeOfPrimal R T d c t)) =
      Sum.inl
        (oldPrimalEdgeOfBridgeComponentPrimal R T d c t) := by
  classical

  let tp :=
    oldPrimalEdgeOfBridgeComponentPrimal R T d c t

  let e0 : G.edgeSet :=
    T.edgePartition.symm (Sum.inl tp)

  have h0 :
      T.edgePartition e0 = Sum.inl tp :=
    T.edgePartition.apply_symm_apply _

  have hval :
      (e0 : Sym2 V) = (tp : Sym2 V) :=
    T.primal_part_preserves_edge e0 tp h0

  have heq :
      e0 =
        bridgeComponentOldHostEdge R T d c
          (bridgeComponentHostEdgeOfPrimal R T d c t) := by
    apply Subtype.ext

    calc
      (e0 : Sym2 V) =
          (tp : Sym2 V) :=
        hval

      _ =
          Sym2.map
            (fun z : c => (z : V))
            (t : Sym2 c) := rfl
      _ =
          Sym2.map
            (fun z : c => (z : V))
            (bridgeComponentHostEdgeOfPrimal
              R T d c t : Sym2 c) := by
        congr 1
        exact
          (bridgeComponentHostEdgeOfPrimal_coe
            R T d c t).symm

      _ =
          (bridgeComponentOldHostEdge R T d c
            (bridgeComponentHostEdgeOfPrimal
              R T d c t) : Sym2 V) := by
        exact
          (bridgeComponentOldHostEdge_coe
            R T d c
              (bridgeComponentHostEdgeOfPrimal
                R T d c t)).symm

  rw [← heq]

  change T.edgePartition e0 = Sum.inl tp

  exact h0

/-- Every target primal edge occurs in the image of the component classifier. -/
theorem bridgeComponentEdgeMap_surjective_inl
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (hbridge : G.IsBridge d.edge)
    (c : (DeletedHostGraph G d).ConnectedComponent)
    (t : (deletedComponentPrimalForest R T d c).edgeSet) :
    ∃ e : c.toSimpleGraph.edgeSet,
      bridgeComponentEdgeMap R T d hbridge c e =
        Sum.inl t := by
  classical

  let e :=
    bridgeComponentHostEdgeOfPrimal R T d c t

  let tp :=
    oldPrimalEdgeOfBridgeComponentPrimal R T d c t

  have hpart :
      T.edgePartition
          (bridgeComponentOldHostEdge R T d c e) =
        Sum.inl tp := by
    simpa only [e, tp] using
      bridgeComponentHostEdgeOfPrimal_partition
        R T d c t

  refine ⟨e, ?_⟩

  rw [
    bridgeComponentEdgeMap_eq_inl
      R T d hbridge c e tp hpart
  ]

  apply congrArg
    (fun x :
        (deletedComponentPrimalForest R T d c).edgeSet =>
      (Sum.inl x :
        (deletedComponentPrimalForest R T d c).edgeSet ⊕
          (bridgeComponentDualTree
            R T d hbridge c).edgeSet))

  apply Subtype.ext

  change
    (bridgeComponentPrimalEdgeOfPartition
        R T d c e tp hpart : Sym2 c) =
      (t : Sym2 c)

  calc
    (bridgeComponentPrimalEdgeOfPartition
        R T d c e tp hpart : Sym2 c) =
        (e : Sym2 c) :=
      bridgeComponentPrimalEdgeOfPartition_coe
        R T d c e tp hpart

    _ = (t : Sym2 c) := by
      change
        (bridgeComponentHostEdgeOfPrimal
            R T d c t : Sym2 c) =
          (t : Sym2 c)

      exact
        bridgeComponentHostEdgeOfPrimal_coe
          R T d c t

/-! ### Every target dual edge has a component-edge preimage -/

/-- A surviving dart whose old face is a non-bridge face represented in the
selected component starts in that component. -/
@[deprecated_arg T _T (since := "2026-12-07")]
theorem deletedDart_fst_mem_component_of_oldFace_in_image
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (_T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (hbridge : G.IsBridge d.edge)
    (c : (DeletedHostGraph G d).ConnectedComponent)
    (q : (DeletedHostGraph G d).Dart)
    (hroot : oldFaceOfDeletedDart R d q ≠ R.faceOfDart d)
    (himage :
      BridgeOldFaceInComponent R d hbridge c
        (oldFaceOfDeletedDart R d q)) :
    q.fst ∈ c.supp := by
  classical
  rcases himage with ⟨fc, hfc⟩
  let rC :
      (componentRotationSystem
        (rotationSystemAfterDartDeletion R d) c).Face := fc
  let rD : c.toSimpleGraph.Dart := Quotient.out rC
  let rNew : (DeletedHostGraph G d).Dart :=
    (componentDartEquiv c rD).1

  have hrFace :
      oldFaceOfDeletedDart R d rNew =
        oldFaceOfDeletedDart R d q := by
    have hout :
        (componentRotationSystem
          (rotationSystemAfterDartDeletion R d) c).faceOfDart rD = rC :=
      Quotient.out_eq rC
    calc
      oldFaceOfDeletedDart R d rNew =
          bridgeComponentFaceToOldFace R d hbridge c
            ((componentRotationSystem
              (rotationSystemAfterDartDeletion R d) c).faceOfDart rD) := rfl
      _ = bridgeComponentFaceToOldFace R d hbridge c rC := by
        rw [hout]
      _ = oldFaceOfDeletedDart R d q := hfc

  have hsame :
      (rotationSystemAfterDartDeletion R d).facePerm.SameCycle q rNew :=
    deletedFace_sameCycle_of_same_nonincident_oldFace
      R d hbridge q rNew hrFace.symm hroot

  exact
    (deletedFace_sameCycle_mem_component_iff R d c hsame).2
      (componentDartEquiv c rD).2

/-- Data attached to the preimage of one component dual-tree edge. -/
structure BridgeComponentDualPreimageData
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (hbridge : G.IsBridge d.edge)
    (c : (DeletedHostGraph G d).ConnectedComponent)
    (t : (bridgeComponentDualTree R T d hbridge c).edgeSet) where
  componentEdge : c.toSimpleGraph.edgeSet
  oldDualEdge : T.dualTree.edgeSet
  partition_eq :
    T.edgePartition
        (bridgeComponentOldHostEdge R T d c componentEdge) =
      Sum.inr oldDualEdge
  oldDualEdge_eq :
    oldDualEdgeOfBridgeComponentDualEdge R T d hbridge c t =
      oldDualEdge
  componentDart : c.toSimpleGraph.Dart
  componentDart_edge :
    componentDart.edge = (componentEdge : Sym2 c)
  dual_face_pair :
    (t : Sym2
      (componentRotationSystem
        (rotationSystemAfterDartDeletion R d) c).Face) =
      s((componentRotationSystem
          (rotationSystemAfterDartDeletion R d) c).faceOfDart componentDart,
        (componentRotationSystem
          (rotationSystemAfterDartDeletion R d) c).faceOfDart componentDart.symm)

/-- Every edge of the component dual tree is induced by an actual
edge of that deleted component. -/
noncomputable def bridgeComponentDualPreimageData
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (hbridge : G.IsBridge d.edge)
    (c : (DeletedHostGraph G d).ConnectedComponent)
    (t : (bridgeComponentDualTree R T d hbridge c).edgeSet) :
    BridgeComponentDualPreimageData R T d hbridge c t := by
  classical

  let E :=
    bridgeComponentDualEdgeEquiv R T d hbridge c

  let sOld :=
    E.symm t

  let td : T.dualTree.edgeSet :=
    oldDualEdgeOfBridgeComponentDualEdge
      R T d hbridge c t

  let eOld : G.edgeSet :=
    T.edgePartition.symm (Sum.inr td)

  have hpartOld :
      T.edgePartition eOld = Sum.inr td :=
    T.edgePartition.apply_symm_apply _

  let hGeom :=
    T.dual_part_is_face_edge
      eOld td hpartOld

  let qOld : G.Dart :=
    Classical.choose hGeom

  have hqEdge :
      qOld.edge = (eOld : Sym2 V) :=
    (Classical.choose_spec hGeom).1

  have hqFaces :
      (td : Sym2 R.Face) =
        s(R.faceOfDart qOld,
          R.faceOfDart qOld.symm) :=
    (Classical.choose_spec hGeom).2

  have hqNe :
      qOld.edge ≠ d.edge := by
    intro hEq

    have heq :
        eOld = dartHostEdge d := by
      apply Subtype.ext

      simpa [dartHostEdge] using
        hqEdge.symm.trans hEq

    cases hD :
        T.edgePartition (dartHostEdge d) with

    | inl tp =>
        have hp := hpartOld

        rw [heq, hD] at hp

        cases hp

    | inr td' =>
        exact
          (not_isBridge_of_dual_partition
            R T d td' hD) hbridge

  let qNew :
      (DeletedHostGraph G d).Dart :=
    deletedDartOfOldDart d qOld hqNe

  have htdValue :
      (td : Sym2 R.Face) =
        Sym2.map Subtype.val
          (sOld :
            Sym2
              (Set.range
                (bridgeComponentFaceToOldFace
                  R d hbridge c))) := by
    simp [td, sOld, E]

  let qDual :
      (bridgeComponentOldDualTree
        R T d hbridge c).Dart :=
    FundamentalCutDualParity.chosenDartOfEdge
      (bridgeComponentOldDualTree
        R T d hbridge c)
      sOld

  let f :
      Set.range
        (bridgeComponentFaceToOldFace
          R d hbridge c) :=
    qDual.fst

  let g :
      Set.range
        (bridgeComponentFaceToOldFace
          R d hbridge c) :=
    qDual.snd

  have hqDualEdge :
      qDual.edge =
        (sOld :
          Sym2
            (Set.range
              (bridgeComponentFaceToOldFace
                R d hbridge c))) :=
    FundamentalCutDualParity.chosenDartOfEdge_edge
      (bridgeComponentOldDualTree
        R T d hbridge c)
      sOld

  have hfg :
      (bridgeComponentOldDualTree
        R T d hbridge c).Adj f g := by
    change
      (bridgeComponentOldDualTree
        R T d hbridge c).Adj
          qDual.fst qDual.snd

    exact qDual.adj

  have hfgOld :
      T.dualTree.Adj
        (f : R.Face)
        (g : R.Face) := hfg

  have hfgNe :
      (f : R.Face) ≠ (g : R.Face) :=
    hfgOld.ne

  have htdPair :
      (td : Sym2 R.Face) =
        s((f : R.Face), (g : R.Face)) := by
    calc
      (td : Sym2 R.Face) =
          Sym2.map Subtype.val
            (sOld :
              Sym2
                (Set.range
                  (bridgeComponentFaceToOldFace
                    R d hbridge c))) :=
        htdValue

      _ =
          Sym2.map Subtype.val qDual.edge := by
        rw [hqDualEdge]

      _ =
          s((qDual.fst : R.Face),
            (qDual.snd : R.Face)) := by
        change
          Sym2.map Subtype.val
              s(qDual.fst, qDual.snd) =
            s((qDual.fst : R.Face),
              (qDual.snd : R.Face))

        rw [Sym2.map_mk]

      _ =
          s((f : R.Face), (g : R.Face)) := rfl
  have hpair :
      s((f : R.Face), (g : R.Face)) =
        s(R.faceOfDart qOld,
          R.faceOfDart qOld.symm) := htdPair.symm.trans hqFaces

  have hqMem :
      qNew.fst ∈ c.supp := by
    rcases Sym2.eq_iff.mp hpair with
      horient | horient

    · rcases horient with ⟨hfq, hgq⟩

      by_cases hfRoot :
          (f : R.Face) = R.faceOfDart d

      · have hgRoot :
            (g : R.Face) ≠
              R.faceOfDart d := by
          intro hg

          exact
            hfgNe
              (hfRoot.trans hg.symm)

        have hOldSymm :
            oldFaceOfDeletedDart
                R d qNew.symm =
              (g : R.Face) := by
          rw [deletedDartOfOldDart_symm]

          rw [
            oldFaceOfDeletedDart_deletedDartOfOldDart
          ]

          exact hgq.symm

        have hsymmMem :
            qNew.symm.fst ∈ c.supp :=
          deletedDart_fst_mem_component_of_oldFace_in_image
            R T d hbridge c qNew.symm
            (by
              simpa [hOldSymm] using hgRoot)
            (by
              rw [hOldSymm]
              exact g.2)

        exact
          c.mem_supp_of_adj_mem_supp
            hsymmMem qNew.adj.symm

      · have hOld :
            oldFaceOfDeletedDart R d qNew =
              (f : R.Face) := by
          rw [
            oldFaceOfDeletedDart_deletedDartOfOldDart
          ]

          exact hfq.symm

        exact
          deletedDart_fst_mem_component_of_oldFace_in_image
            R T d hbridge c qNew
            (by
              simpa [hOld] using hfRoot)
            (by
              rw [hOld]
              exact f.2)

    · rcases horient with ⟨hfq, hgq⟩

      by_cases hfRoot :
          (f : R.Face) = R.faceOfDart d

      · have hgRoot :
            (g : R.Face) ≠
              R.faceOfDart d := by
          intro hg

          exact
            hfgNe
              (hfRoot.trans hg.symm)

        have hOld :
            oldFaceOfDeletedDart R d qNew =
              (g : R.Face) := by
          rw [
            oldFaceOfDeletedDart_deletedDartOfOldDart
          ]

          exact hgq.symm

        exact
          deletedDart_fst_mem_component_of_oldFace_in_image
            R T d hbridge c qNew
            (by
              simpa [hOld] using hgRoot)
            (by
              rw [hOld]
              exact g.2)

      · have hOldSymm :
            oldFaceOfDeletedDart
                R d qNew.symm =
              (f : R.Face) := by
          rw [deletedDartOfOldDart_symm]

          rw [
            oldFaceOfDeletedDart_deletedDartOfOldDart
          ]

          exact hfq.symm

        have hsymmMem :
            qNew.symm.fst ∈ c.supp :=
          deletedDart_fst_mem_component_of_oldFace_in_image
            R T d hbridge c qNew.symm
            (by
              simpa [hOldSymm] using hfRoot)
            (by
              rw [hOldSymm]
              exact f.2)

        exact
          c.mem_supp_of_adj_mem_supp
            hsymmMem qNew.adj.symm

  let qC :
      c.toSimpleGraph.Dart :=
    (componentDartEquiv c).symm
      ⟨qNew, hqMem⟩

  let eC :
      c.toSimpleGraph.edgeSet :=
    ⟨qC.edge, qC.edge_mem⟩

  have hqC :
      componentDartEquiv c qC =
        ⟨qNew, hqMem⟩ :=
    (componentDartEquiv c).apply_symm_apply _

  have hqCval :
      (componentDartEquiv c qC).1 =
        qNew :=
    congrArg Subtype.val hqC

  have hOldEdge :
      bridgeComponentOldHostEdge
          R T d c eC =
        eOld := by
    apply Subtype.ext

    calc
      (bridgeComponentOldHostEdge
          R T d c eC : Sym2 V) =
          Sym2.map
            (fun z : c => (z : V))
            (eC : Sym2 c) :=
        bridgeComponentOldHostEdge_coe
          R T d c eC

      _ = qNew.edge := by
        change
          Sym2.map
              (fun z : c => (z : V))
              qC.edge =
            qNew.edge

        have hpairC :=
          congrArg SimpleGraph.Dart.edge
            hqCval

        simpa using hpairC

      _ = qOld.edge := rfl
      _ = (eOld : Sym2 V) :=
        hqEdge

  have hpartC :
      T.edgePartition
          (bridgeComponentOldHostEdge
            R T d c eC) =
        Sum.inr td := by
    rw [hOldEdge]

    exact hpartOld

  let S :=
    componentRotationSystem
      (rotationSystemAfterDartDeletion R d) c

  let φ :=
    bridgeComponentFaceToOldFace
      R d hbridge c

  have hfC :
      φ (S.faceOfDart qC) =
        R.faceOfDart qOld := by
    change
      oldFaceOfDeletedDart
          R d (componentDartEquiv c qC).1 =
        R.faceOfDart qOld

    rw [hqCval]

    exact
      oldFaceOfDeletedDart_deletedDartOfOldDart
        R d qOld hqNe

  have hgC :
      φ (S.faceOfDart qC.symm) =
        R.faceOfDart qOld.symm := by
    change
      oldFaceOfDeletedDart
          R d
          (componentDartEquiv c qC.symm).1 =
        R.faceOfDart qOld.symm

    rw [componentDartEquiv_symm_val]
    rw [hqCval]
    rw [deletedDartOfOldDart_symm]

    exact
      oldFaceOfDeletedDart_deletedDartOfOldDart
        R d qOld.symm
        (by
          simpa using hqNe)

  have hfacesFG :
      s((f : R.Face), (g : R.Face)) =
        s(φ (S.faceOfDart qC),
          φ (S.faceOfDart qC.symm)) := by
    rw [hfC, hgC]

    exact hpair

  have hfacesC :
      s(
          (bridgeComponentFaceEquivOldImage
            R T d hbridge c).symm f,
          (bridgeComponentFaceEquivOldImage
            R T d hbridge c).symm g
        ) =
        s(S.faceOfDart qC,
          S.faceOfDart qC.symm) := by
    let F :=
      bridgeComponentFaceEquivOldImage
        R T d hbridge c

    apply
      sym2_map_injective_of_injective
        φ
        (bridgeComponentFaceToOldFace_injective
          R T d hbridge c)

    rw [Sym2.map_mk]

    change
      s(φ (F.symm f), φ (F.symm g)) =
        s(φ (S.faceOfDart qC),
          φ (S.faceOfDart qC.symm))

    have hfBack :
        φ (F.symm f) = (f : R.Face) := by
      have hf :=
        F.apply_symm_apply f

      have hfVal :=
        congrArg
          (fun x :
            Set.range
              (bridgeComponentFaceToOldFace
                R d hbridge c) =>
              (x : R.Face))
          hf

      change
        φ (F.symm f) = (f : R.Face)
        at hfVal

      exact hfVal

    have hgBack :
        φ (F.symm g) = (g : R.Face) := by
      have hg :=
        F.apply_symm_apply g

      have hgVal :=
        congrArg
          (fun x :
            Set.range
              (bridgeComponentFaceToOldFace
                R d hbridge c) =>
              (x : R.Face))
          hg

      change
        φ (F.symm g) = (g : R.Face)
        at hgVal

      exact hgVal

    rw [hfBack, hgBack]

    exact hfacesFG

  have hEtVal :
      Sym2.map
          (bridgeComponentFaceEquivOldImage
            R T d hbridge c).symm
          (sOld :
            Sym2
              (Set.range
                (bridgeComponentFaceToOldFace
                  R d hbridge c))) =
        (t : Sym2 S.Face) := by
    have hEt :=
      E.apply_symm_apply t

    have hEtVal0 :=
      congrArg Subtype.val hEt

    change
      Sym2.map
          (bridgeComponentFaceEquivOldImage
            R T d hbridge c).symm
          (sOld :
            Sym2
              (Set.range
                (bridgeComponentFaceToOldFace
                  R d hbridge c))) =
        (t : Sym2 S.Face)
      at hEtVal0

    exact hEtVal0

  have hEtPair :
      Sym2.map
          (bridgeComponentFaceEquivOldImage
            R T d hbridge c).symm
          s(f, g) =
        (t : Sym2 S.Face) := by
    calc
      Sym2.map
          (bridgeComponentFaceEquivOldImage
            R T d hbridge c).symm
          s(f, g) =
          Sym2.map
            (bridgeComponentFaceEquivOldImage
              R T d hbridge c).symm
            qDual.edge := rfl
      _ =
          Sym2.map
            (bridgeComponentFaceEquivOldImage
              R T d hbridge c).symm
            (sOld :
              Sym2
                (Set.range
                  (bridgeComponentFaceToOldFace
                    R d hbridge c))) := by
        rw [hqDualEdge]

      _ = (t : Sym2 S.Face) :=
        hEtVal

  have hdualFace :
      (t : Sym2 S.Face) =
        s(S.faceOfDart qC,
          S.faceOfDart qC.symm) := by
    rw [Sym2.map_mk] at hEtPair

    exact
      hEtPair.symm.trans hfacesC

  refine
    { componentEdge := eC
      oldDualEdge := td
      partition_eq := hpartC
      oldDualEdge_eq := rfl
      componentDart := qC
      componentDart_edge := rfl
      dual_face_pair := by
        simpa [S] using hdualFace }

/-- Every target dual edge occurs in the image of the component classifier. -/
theorem bridgeComponentEdgeMap_surjective_inr
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (hbridge : G.IsBridge d.edge)
    (c : (DeletedHostGraph G d).ConnectedComponent)
    (t : (bridgeComponentDualTree R T d hbridge c).edgeSet) :
    ∃ e : c.toSimpleGraph.edgeSet,
      bridgeComponentEdgeMap R T d hbridge c e = Sum.inr t := by
  classical
  let D := bridgeComponentDualPreimageData R T d hbridge c t

  refine ⟨D.componentEdge, ?_⟩
  rw [bridgeComponentEdgeMap_eq_inr
    R T d hbridge c D.componentEdge D.oldDualEdge D.partition_eq]
  apply congrArg Sum.inr
  apply oldDualEdgeOfBridgeComponentDualEdge_injective
    R T d hbridge c

  calc
    oldDualEdgeOfBridgeComponentDualEdge R T d hbridge c
        (bridgeComponentDualEdgeEquiv R T d hbridge c
          (inducedDualEdgeOfBridgeComponentEdge
            R T d hbridge c D.componentEdge
              D.oldDualEdge D.partition_eq)) =
        D.oldDualEdge :=
      inducedDualEdgeOfBridgeComponentEdge_old_value
        R T d hbridge c D.componentEdge
          D.oldDualEdge D.partition_eq
    _ = oldDualEdgeOfBridgeComponentDualEdge R T d hbridge c t :=
      D.oldDualEdge_eq.symm

/-- The component classifier is surjective. -/
theorem bridgeComponentEdgeMap_surjective
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (hbridge : G.IsBridge d.edge)
    (c : (DeletedHostGraph G d).ConnectedComponent) :
    Function.Surjective (bridgeComponentEdgeMap R T d hbridge c) := by
  intro z
  cases z with
  | inl t =>
      exact bridgeComponentEdgeMap_surjective_inl
        R T d hbridge c t
  | inr t =>
      exact bridgeComponentEdgeMap_surjective_inr
        R T d hbridge c t

/-- Exact component edge partition in the bridge branch. -/
noncomputable def bridgeComponentEdgePartition
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (hbridge : G.IsBridge d.edge)
    (c : (DeletedHostGraph G d).ConnectedComponent) :
    c.toSimpleGraph.edgeSet ≃
      ((deletedComponentPrimalForest R T d c).edgeSet ⊕
        (bridgeComponentDualTree R T d hbridge c).edgeSet) :=
  Equiv.ofBijective
    (bridgeComponentEdgeMap R T d hbridge c)
    ⟨bridgeComponentEdgeMap_injective R T d hbridge c,
      bridgeComponentEdgeMap_surjective R T d hbridge c⟩

/-! ### Compatibility and the component certificate -/

/-- The `Equiv.ofBijective` partition has the classifier as its forward map. -/
@[simp]
theorem bridgeComponentEdgePartition_apply
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (hbridge : G.IsBridge d.edge)
    (c : (DeletedHostGraph G d).ConnectedComponent)
    (e : c.toSimpleGraph.edgeSet) :
    bridgeComponentEdgePartition R T d hbridge c e =
      bridgeComponentEdgeMap R T d hbridge c e :=
  rfl

/-- The component partition preserves primal edge values. -/
theorem bridgeComponentEdgePartition_primal_value
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (hbridge : G.IsBridge d.edge)
    (c : (DeletedHostGraph G d).ConnectedComponent)
    (e : c.toSimpleGraph.edgeSet)
    (t : (deletedComponentPrimalForest R T d c).edgeSet)
    (heq :
      bridgeComponentEdgePartition R T d hbridge c e = Sum.inl t) :
    (e : Sym2 c) = (t : Sym2 c) := by
  classical
  change bridgeComponentEdgeMap R T d hbridge c e = Sum.inl t at heq
  cases hpart : T.edgePartition
      (bridgeComponentOldHostEdge R T d c e) with
  | inl tpOld =>
      rw [bridgeComponentEdgeMap_eq_inl
        R T d hbridge c e tpOld hpart] at heq
      have ht :
          bridgeComponentPrimalEdgeOfPartition
              R T d c e tpOld hpart = t :=
        Sum.inl.inj heq
      calc
        (e : Sym2 c) =
            (bridgeComponentPrimalEdgeOfPartition
              R T d c e tpOld hpart : Sym2 c) := rfl
        _ = (t : Sym2 c) := congrArg Subtype.val ht
  | inr td =>
      rw [bridgeComponentEdgeMap_eq_inr
        R T d hbridge c e td hpart] at heq
      cases heq

/-- The canonical preimage data really maps to its prescribed dual edge. -/
theorem bridgeComponentDualPreimageData_map
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (hbridge : G.IsBridge d.edge)
    (c : (DeletedHostGraph G d).ConnectedComponent)
    (t : (bridgeComponentDualTree R T d hbridge c).edgeSet) :
    bridgeComponentEdgeMap R T d hbridge c
        (bridgeComponentDualPreimageData
          R T d hbridge c t).componentEdge =
      Sum.inr t := by
  classical
  let D := bridgeComponentDualPreimageData R T d hbridge c t
  rw [bridgeComponentEdgeMap_eq_inr
    R T d hbridge c D.componentEdge D.oldDualEdge D.partition_eq]
  apply congrArg Sum.inr
  apply oldDualEdgeOfBridgeComponentDualEdge_injective
    R T d hbridge c
  calc
    oldDualEdgeOfBridgeComponentDualEdge R T d hbridge c
        (bridgeComponentDualEdgeEquiv R T d hbridge c
          (inducedDualEdgeOfBridgeComponentEdge
            R T d hbridge c D.componentEdge
              D.oldDualEdge D.partition_eq)) =
        D.oldDualEdge :=
      inducedDualEdgeOfBridgeComponentEdge_old_value
        R T d hbridge c D.componentEdge
          D.oldDualEdge D.partition_eq
    _ = oldDualEdgeOfBridgeComponentDualEdge R T d hbridge c t :=
      D.oldDualEdge_eq.symm

/-- The component partition has the required geometric dual compatibility. -/
theorem bridgeComponentEdgePartition_dual_face_edge
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (hbridge : G.IsBridge d.edge)
    (c : (DeletedHostGraph G d).ConnectedComponent)
    (e : c.toSimpleGraph.edgeSet)
    (t : (bridgeComponentDualTree R T d hbridge c).edgeSet)
    (heq :
      bridgeComponentEdgePartition R T d hbridge c e = Sum.inr t) :
    ∃ q : c.toSimpleGraph.Dart,
      q.edge = (e : Sym2 c) ∧
      (t : Sym2
        (componentRotationSystem
          (rotationSystemAfterDartDeletion R d) c).Face) =
        s((componentRotationSystem
            (rotationSystemAfterDartDeletion R d) c).faceOfDart q,
          (componentRotationSystem
            (rotationSystemAfterDartDeletion R d) c).faceOfDart q.symm) := by
  classical
  let D := bridgeComponentDualPreimageData R T d hbridge c t

  have hmapE :
      bridgeComponentEdgeMap R T d hbridge c e = Sum.inr t := by
    simpa only [bridgeComponentEdgePartition_apply] using heq

  have hmapD :
      bridgeComponentEdgeMap R T d hbridge c D.componentEdge =
        Sum.inr t := by
    simpa [D] using
      bridgeComponentDualPreimageData_map R T d hbridge c t

  have heD : e = D.componentEdge :=
    bridgeComponentEdgeMap_injective R T d hbridge c
      (hmapE.trans hmapD.symm)

  refine ⟨D.componentDart, ?_, D.dual_face_pair⟩
  calc
    D.componentDart.edge = (D.componentEdge : Sym2 c) :=
      D.componentDart_edge
    _ = (e : Sym2 c) := by rw [heD]

/-- Complete tree--cotree certificate on every nontrivial component produced by
bridge deletion. -/
noncomputable def bridgeComponentTreeCotreeCertificate
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (tp : T.primalTree.edgeSet)
    (hpart : T.edgePartition (dartHostEdge d) = Sum.inl tp)
    (hbridge : G.IsBridge d.edge)
    (c : (DeletedHostGraph G d).ConnectedComponent)
    (q0 : c.toSimpleGraph.Dart) :
    (componentRotationSystem
      (rotationSystemAfterDartDeletion R d) c).TreeCotreeCertificate :=
  { primalTree := deletedComponentPrimalForest R T d c
    primalTree_le := deletedComponentPrimalForest_le R T d c
    primalTree_isTree :=
      bridgeComponentPrimalForest_isTree R T d hbridge c
    dualTree := bridgeComponentDualTree R T d hbridge c
    dualTree_isTree :=
      bridgeComponentDualTree_isTree
        R T d tp hpart hbridge c q0
    edgePartition := bridgeComponentEdgePartition R T d hbridge c
    primal_part_preserves_edge :=
      bridgeComponentEdgePartition_primal_value R T d hbridge c
    dual_part_is_face_edge :=
      bridgeComponentEdgePartition_dual_face_edge R T d hbridge c }

/-- A nontrivial bridge component therefore has a cellular connected plane
embedding. -/
noncomputable def connectedPlaneEmbedding_bridgeComponent_cellular
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (tp : T.primalTree.edgeSet)
    (hpart : T.edgePartition (dartHostEdge d) = Sum.inl tp)
    (hbridge : G.IsBridge d.edge)
    (c : (DeletedHostGraph G d).ConnectedComponent)
    (q0 : c.toSimpleGraph.Dart) :
    ConnectedPlaneEmbedding c.toSimpleGraph :=
  ConnectedPlaneEmbedding.cellular
    (componentRotationSystem (rotationSystemAfterDartDeletion R d) c)
    (bridgeComponentTreeCotreeCertificate
      R T d tp hpart hbridge c q0)

/-! ### Components with no dart are isolated vertices -/

/-- A connected-component graph with no dart has no edges. -/
theorem connectedComponentGraph_eq_bot_of_no_dart
    {A : Type*}
    (H : SimpleGraph A)
    (c : H.ConnectedComponent)
    (hNo : ¬ Nonempty c.toSimpleGraph.Dart) :
    c.toSimpleGraph = ⊥ := by
  apply le_antisymm
  · intro a b hab
    exact False.elim (hNo ⟨⟨(a, b), hab⟩⟩)
  · exact bot_le

/-- A connected component with no dart is equivalent to `PUnit`. -/
noncomputable def connectedComponentVertexEquivPUnit_of_no_dart
    {A : Type*}
    (H : SimpleGraph A)
    (c : H.ConnectedComponent)
    (hNo : ¬ Nonempty c.toSimpleGraph.Dart) :
    c ≃ PUnit := by
  classical
  have hbot : c.toSimpleGraph = ⊥ :=
    connectedComponentGraph_eq_bot_of_no_dart H c hNo
  have hconn : (⊥ : SimpleGraph c).Connected := by
    simpa [hbot] using c.connected_toSimpleGraph
  have hsub : Subsingleton c :=
    (SimpleGraph.connected_bot_iff.mp hconn).1
  have hnon : Nonempty c :=
    (SimpleGraph.connected_bot_iff.mp hconn).2
  let v0 : c := Classical.choice hnon
  exact
    { toFun := fun _ => PUnit.unit
      invFun := fun _ => v0
      left_inv := by
        intro z
        exact @Subsingleton.elim c hsub _ _
      right_inv := by
        intro z
        cases z
        rfl }

/-- A bridge-deleted component without a dart receives the isolated
constructor of the project embedding type. -/
@[deprecated_arg T _T (since := "2026-12-07")]
noncomputable def connectedPlaneEmbedding_bridgeComponent_isolated
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (_T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (c : (DeletedHostGraph G d).ConnectedComponent)
    (hNo : ¬ Nonempty c.toSimpleGraph.Dart) :
    ConnectedPlaneEmbedding c.toSimpleGraph := by
  exact ConnectedPlaneEmbedding.isolated
    (connectedComponentVertexEquivPUnit_of_no_dart
      (DeletedHostGraph G d) c hNo)
    (connectedComponentGraph_eq_bot_of_no_dart
      (DeletedHostGraph G d) c hNo)

/-- Every component in the bridge branch is connected-planar, using the
cellular construction when it has an edge and the isolated construction
otherwise. -/
noncomputable def connectedPlaneEmbedding_after_bridgeDeletion_component
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (tp : T.primalTree.edgeSet)
    (hpart : T.edgePartition (dartHostEdge d) = Sum.inl tp)
    (hbridge : G.IsBridge d.edge)
    (c : (DeletedHostGraph G d).ConnectedComponent) :
    ConnectedPlaneEmbedding c.toSimpleGraph := by
  classical
  by_cases hq : Nonempty c.toSimpleGraph.Dart
  · exact connectedPlaneEmbedding_bridgeComponent_cellular
      R T d tp hpart hbridge c (Classical.choice hq)
  · exact connectedPlaneEmbedding_bridgeComponent_isolated
      R T d c hq

/-! ### Eliminate the three local deletion branches -/

/-- If the full deleted graph remains connected, its connected embedding
transports to every component graph (there is only one component). -/
noncomputable def connectedPlaneEmbedding_component_of_connectedDeleted
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (d : G.Dart)
    (P : ConnectedPlaneEmbedding (DeletedHostGraph G d))
    (c : (DeletedHostGraph G d).ConnectedComponent) :
    ConnectedPlaneEmbedding c.toSimpleGraph := by
  let e : c.toSimpleGraph ≃g DeletedHostGraph G d :=
    connectedComponentIsoOfPreconnectedFC
      (connectedPlaneEmbedding_preconnected_fc P) c
  exact
    PlaneIsoTransport.connectedPlaneEmbeddingIsoTransport
      e.symm P

/-- Each of the three deletion cases gives an embedding for every component of the
resulting graph. -/
noncomputable def connectedPlaneEmbedding_after_cellularDeletion_component
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (c : (DeletedHostGraph G d).ConnectedComponent) :
    ConnectedPlaneEmbedding c.toSimpleGraph := by
  classical
  cases K : actualDartDeletionCase R T d with
  | dual td hpart hconn hfaces =>
      let P : ConnectedPlaneEmbedding (DeletedHostGraph G d) :=
        connectedPlaneEmbedding_after_dualDeletion
          R T d td hpart hfaces
      exact connectedPlaneEmbedding_component_of_connectedDeleted d P c

  | primalConnected tp hpart hconn X =>
      let P : ConnectedPlaneEmbedding (DeletedHostGraph G d) :=
        connectedPlaneEmbedding_after_primalConnectedDeletion
          R T d tp hpart hconn
      exact connectedPlaneEmbedding_component_of_connectedDeleted d P c

  | primalBridge tp hpart hbridge hne hall hleft hright =>
      exact connectedPlaneEmbedding_after_bridgeDeletion_component
        R T d tp hpart hbridge c

/-- Deleting an edge from a connected cellular embedding preserves componentwise
planarity. -/
theorem componentwisePlane_after_cellularDeletion
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart) :
    ComponentwisePlane (DeletedHostGraph G d) := by
  intro c
  exact ⟨connectedPlaneEmbedding_after_cellularDeletion_component
    R T d c⟩

end OneEdgeTreeCotree
end FiveColor
end GraphFormalization

/-!
## Deletion in a disconnected graph

Decompose the graph into the component containing the edge and its complement.
Deletion changes only the first summand.
-/

namespace GraphFormalization

universe u v

open SimpleGraph

namespace FiveColor

/-! ### Componentwise planarity is closed under graph sums -/

/-- Two componentwise plane graphs have a componentwise plane disjoint sum. -/
theorem componentwisePlane_sum
    {A : Type u} {B : Type v}
    (G : SimpleGraph A)
    (H : SimpleGraph B)
    (hG : ComponentwisePlane G)
    (hH : ComponentwisePlane H) :
    ComponentwisePlane (G ⊕g H) := by
  intro c
  refine SimpleGraph.ConnectedComponent.ind ?_ c
  intro z
  cases z with
  | inl x =>
      have hSource :
          IsConnectedPlanar (G.connectedComponentMk x).toSimpleGraph :=
        hG (G.connectedComponentMk x)
      exact
        (PlaneIsoTransport.isConnectedPlanar_iso_iff
          (FiveColorFiniteSubgraph.leftComponentGraphIso G H x)).mp hSource
  | inr y =>
      have hSource :
          IsConnectedPlanar (H.connectedComponentMk y).toSimpleGraph :=
        hH (H.connectedComponentMk y)
      exact
        (PlaneIsoTransport.isConnectedPlanar_iso_iff
          (FiveColorFiniteSubgraph.rightComponentGraphIso G H y)).mp hSource

/-! ### Split a graph into one component and its complement -/

/-- Vertices outside a selected connected component. -/
abbrev ConnectedComponentComplement
    {A : Type u}
    (G : SimpleGraph A)
    (c : G.ConnectedComponent) : Type u :=
  {x : A // x ∉ c.supp}

/-- The graph induced on all vertices outside the selected component. -/
abbrev connectedComponentComplementGraph
    {A : Type u}
    (G : SimpleGraph A)
    (c : G.ConnectedComponent) :
    SimpleGraph (ConnectedComponentComplement G c) :=
  SimpleGraph.induce {x : A | x ∉ c.supp} G

/-- The selected component and its complement form the whole vertex type. -/
noncomputable def connectedComponentSumEquiv
    {A : Type u}
    (G : SimpleGraph A)
    (c : G.ConnectedComponent) :
    c.supp ⊕ ConnectedComponentComplement G c ≃ A := by
  classical
  refine
    { toFun := fun z =>
        match z with
        | Sum.inl x => x.1
        | Sum.inr x => x.1
      invFun := fun x =>
        if hx : x ∈ c.supp then
          Sum.inl ⟨x, hx⟩
        else
          Sum.inr ⟨x, hx⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro z
    cases z with
    | inl x =>
        simp [x.2]
    | inr x =>
        simp [x.2]
  · intro x
    by_cases hx : x ∈ c.supp <;> simp [hx]

@[simp]
theorem connectedComponentSumEquiv_inl
    {A : Type u}
    (G : SimpleGraph A)
    (c : G.ConnectedComponent)
    (x : c.supp) :
    connectedComponentSumEquiv G c (Sum.inl x) = x.1 := rfl
@[simp]
theorem connectedComponentSumEquiv_inr
    {A : Type u}
    (G : SimpleGraph A)
    (c : G.ConnectedComponent)
    (x : ConnectedComponentComplement G c) :
    connectedComponentSumEquiv G c (Sum.inr x) = x.1 := rfl
/-- No host edge joins the selected component to its complement. -/
theorem not_adj_component_complement
    {A : Type u}
    {G : SimpleGraph A}
    (c : G.ConnectedComponent)
    (x : c.supp)
    (y : ConnectedComponentComplement G c) :
    ¬ G.Adj x.1 y.1 := by
  intro hxy
  exact y.2 (c.mem_supp_of_adj_mem_supp x.2 hxy)

/-- Exact disjoint-sum decomposition of a graph around one connected
component. -/
noncomputable def connectedComponentSumGraphIso
    {A : Type u}
    (G : SimpleGraph A)
    (c : G.ConnectedComponent) :
    (c.toSimpleGraph ⊕g connectedComponentComplementGraph G c) ≃g G where
  toEquiv := connectedComponentSumEquiv G c

  map_rel_iff' := by
    intro x y

    cases x with
    | inl x =>
        cases y with
        | inl y =>
            change
              G.Adj x.1 y.1 ↔
                (c.toSimpleGraph ⊕g
                    connectedComponentComplementGraph G c).Adj
                  (Sum.inl x) (Sum.inl y)

            constructor
            · intro hxy

              exact
                Eq.mpr
                  (SimpleGraph.sum_adj
                    c.toSimpleGraph
                    (connectedComponentComplementGraph G c)
                    (Sum.inl x)
                    (Sum.inl y))
                  hxy

            · intro hxy

              exact
                Eq.mp
                  (SimpleGraph.sum_adj
                    c.toSimpleGraph
                    (connectedComponentComplementGraph G c)
                    (Sum.inl x)
                    (Sum.inl y))
                  hxy

        | inr y =>
            change
              G.Adj x.1 y.1 ↔
                (c.toSimpleGraph ⊕g
                    connectedComponentComplementGraph G c).Adj
                  (Sum.inl x) (Sum.inr y)

            constructor
            · intro hxy

              exact False.elim
                (not_adj_component_complement c x y hxy)

            · intro hxy

              have hFalse : False :=
                Eq.mp
                  (SimpleGraph.sum_adj
                    c.toSimpleGraph
                    (connectedComponentComplementGraph G c)
                    (Sum.inl x)
                    (Sum.inr y))
                  hxy

              exact False.elim hFalse

    | inr x =>
        cases y with
        | inl y =>
            change
              G.Adj x.1 y.1 ↔
                (c.toSimpleGraph ⊕g
                    connectedComponentComplementGraph G c).Adj
                  (Sum.inr x) (Sum.inl y)

            constructor
            · intro hxy

              exact False.elim
                (not_adj_component_complement
                  c y x hxy.symm)

            · intro hxy

              have hFalse : False :=
                Eq.mp
                  (SimpleGraph.sum_adj
                    c.toSimpleGraph
                    (connectedComponentComplementGraph G c)
                    (Sum.inr x)
                    (Sum.inl y))
                  hxy

              exact False.elim hFalse

        | inr y =>
            change
              G.Adj x.1 y.1 ↔
                (c.toSimpleGraph ⊕g
                    connectedComponentComplementGraph G c).Adj
                  (Sum.inr x) (Sum.inr y)

            constructor
            · intro hxy

              exact
                Eq.mpr
                  (SimpleGraph.sum_adj
                    c.toSimpleGraph
                    (connectedComponentComplementGraph G c)
                    (Sum.inr x)
                    (Sum.inr y))
                  hxy

            · intro hxy

              exact
                Eq.mp
                  (SimpleGraph.sum_adj
                    c.toSimpleGraph
                    (connectedComponentComplementGraph G c)
                    (Sum.inr x)
                    (Sum.inr y))
                  hxy

/-! ### The actual dart inside its old connected component -/

/-- The component containing the initial endpoint of a dart. -/
abbrev DartConnectedComponent
    {A : Type u} {G : SimpleGraph A}
    (d : G.Dart) : G.ConnectedComponent :=
  G.connectedComponentMk d.fst

/-- The first endpoint belongs to the selected dart component. -/
theorem dart_fst_mem_own_component
    {A : Type u} {G : SimpleGraph A}
    (d : G.Dart) :
    d.fst ∈ (DartConnectedComponent d).supp :=
  (SimpleGraph.ConnectedComponent.mem_supp_iff
    (DartConnectedComponent d) d.fst).2 rfl

/-- The second endpoint belongs to the same component. -/
theorem dart_snd_mem_own_component
    {A : Type u} {G : SimpleGraph A}
    (d : G.Dart) :
    d.snd ∈ (DartConnectedComponent d).supp :=
  (DartConnectedComponent d).mem_supp_of_adj_mem_supp
    (dart_fst_mem_own_component d) d.adj

/-- Regard an ambient dart as a dart of its own connected-component graph. -/
def dartInOwnComponent
    {A : Type u} {G : SimpleGraph A}
    (d : G.Dart) :
    (DartConnectedComponent d).toSimpleGraph.Dart :=
  ⟨(⟨d.fst, dart_fst_mem_own_component d⟩,
     ⟨d.snd, dart_snd_mem_own_component d⟩),
    d.adj⟩

@[simp]
theorem dartInOwnComponent_fst
    {A : Type u} {G : SimpleGraph A}
    (d : G.Dart) :
    ((dartInOwnComponent d).fst : A) = d.fst :=
  rfl

@[simp]
theorem dartInOwnComponent_snd
    {A : Type u} {G : SimpleGraph A}
    (d : G.Dart) :
    ((dartInOwnComponent d).snd : A) = d.snd :=
  rfl

/-- Equality with the deleted component edge is reflected by the subtype
inclusion. -/
theorem component_pair_eq_dart_edge_iff
    {A : Type u} [DecidableEq A]
    {G : SimpleGraph A}
    (d : G.Dart)
    (x y : (DartConnectedComponent d).supp) :
    s((x : A), (y : A)) = d.edge ↔
      s(x, y) = (dartInOwnComponent d).edge := by
  constructor
  · intro h
    apply Sym2.eq_iff.mpr
    rcases Sym2.eq_iff.mp h with hdir | hrev
    · exact Or.inl
        ⟨Subtype.ext hdir.1,
          Subtype.ext hdir.2⟩
    · exact Or.inr
        ⟨Subtype.ext hrev.1,
          Subtype.ext hrev.2⟩
  · intro h
    have hm := congrArg
      (Sym2.map (fun z : (DartConnectedComponent d).supp => (z : A))) h
    simpa [Sym2.map_mk, dartInOwnComponent, SimpleGraph.Dart.edge]
      using hm

/-- An edge entirely in the complement cannot be the distinguished dart
edge. -/
theorem complement_pair_ne_dart_edge
    {A : Type u} [DecidableEq A]
    {G : SimpleGraph A}
    (d : G.Dart)
    (x y : ConnectedComponentComplement G (DartConnectedComponent d)) :
    s((x : A), (y : A)) ≠ d.edge := by
  intro h
  rcases Sym2.eq_iff.mp h with hdir | hrev
  · exact x.2 (by simp [hdir.1])
  · exact x.2 (by simpa [hrev.1] using dart_snd_mem_own_component d)

/-! ### Deletion acts only on the selected summand -/

/-! ### Deletion acts only on the selected summand -/

/-- Exact graph isomorphism showing that deletion changes only the old
component containing the deleted dart. -/
noncomputable def deletedGraphComponentSumIso
    {A : Type u} [DecidableEq A]
    (G : SimpleGraph A)
    (d : G.Dart) :
    (OneEdgeTreeCotree.DeletedHostGraph
        (DartConnectedComponent d).toSimpleGraph
        (dartInOwnComponent d) ⊕g
      connectedComponentComplementGraph
        G (DartConnectedComponent d)) ≃g
      OneEdgeTreeCotree.DeletedHostGraph G d where
  toEquiv :=
    connectedComponentSumEquiv
      G (DartConnectedComponent d)

  map_rel_iff' := by
    intro x y

    cases x with
    | inl x =>
        cases y with
        | inl y =>
            simp only [
              SimpleGraph.sum_adj,
              OneEdgeTreeCotree.DeletedHostGraph,
              SimpleGraph.deleteEdges_adj
            ]

            constructor

            · rintro ⟨hxy, hne⟩

              refine ⟨hxy, ?_⟩

              intro hEq

              apply hne

              apply Set.mem_singleton_iff.mpr

              have hComponentEq :
                  s(x, y) =
                    (dartInOwnComponent d).edge :=
                Set.mem_singleton_iff.mp hEq

              have hAmbientEq :
                  s((x : A), (y : A)) =
                    d.edge :=
                (component_pair_eq_dart_edge_iff
                  d x y).2 hComponentEq

              simpa only [
                connectedComponentSumEquiv_inl
              ] using hAmbientEq

            · rintro ⟨hxy, hne⟩

              refine ⟨hxy, ?_⟩

              intro hEq

              apply hne

              apply Set.mem_singleton_iff.mpr

              have hMappedEq :
                  s(
                      (connectedComponentSumEquiv
                        G (DartConnectedComponent d))
                        (Sum.inl x),
                      (connectedComponentSumEquiv
                        G (DartConnectedComponent d))
                        (Sum.inl y)
                    ) =
                    d.edge :=
                Set.mem_singleton_iff.mp hEq

              have hAmbientEq :
                  s((x : A), (y : A)) =
                    d.edge := by
                simpa only [
                  connectedComponentSumEquiv_inl
                ] using hMappedEq

              exact
                (component_pair_eq_dart_edge_iff
                  d x y).1 hAmbientEq

        | inr y =>
            simp only [
              SimpleGraph.sum_adj
            ]

            constructor

            · intro h

              have hOld :
                  G.Adj x.1 y.1 :=
                (SimpleGraph.deleteEdges_adj.mp h).1

              exact False.elim
                (not_adj_component_complement
                  (DartConnectedComponent d)
                  x y hOld)

            · intro h
              cases h

    | inr x =>
        cases y with
        | inl y =>
            simp only [
              SimpleGraph.sum_adj
            ]

            constructor

            · intro h

              have hOld :
                  G.Adj x.1 y.1 :=
                (SimpleGraph.deleteEdges_adj.mp h).1

              exact False.elim
                (not_adj_component_complement
                  (DartConnectedComponent d)
                  y x hOld.symm)

            · intro h
              cases h

        | inr y =>
            simp only [
              SimpleGraph.sum_adj,
              OneEdgeTreeCotree.DeletedHostGraph,
              SimpleGraph.deleteEdges_adj
            ]

            constructor

            · intro h
              exact h.1

            · intro h
              exact
                ⟨h,
                  complement_pair_ne_dart_edge
                    d x y⟩

/-! ### The connected component containing the dart has a cellular embedding -/

/-- A connected plane embedding of a graph containing a dart cannot use the
isolated constructor. -/
noncomputable def cellularDataOfConnectedEmbeddingWithDart
    {A : Type u}
    {G : SimpleGraph A}
    (P : ConnectedPlaneEmbedding G)
    (d : G.Dart) :
    Σ R : RotationSystem G, R.TreeCotreeCertificate := by
  cases P with
  | isolated e hbot =>
      exfalso
      have hfalse : (⊥ : SimpleGraph A).Adj d.fst d.snd := by
        rw [← hbot]
        exact d.adj
      simp at hfalse
  | cellular R T =>
      exact ⟨R, T⟩

/-- Deleting the dart edge inside a connected plane component preserves
componentwise planarity. -/
theorem componentwisePlane_delete_dart_in_connected_embedding
    {A : Type u}
    [Fintype A] [DecidableEq A]
    {G : SimpleGraph A} [DecidableRel G.Adj]
    (P : ConnectedPlaneEmbedding G)
    (d : G.Dart) :
    ComponentwisePlane
      (OneEdgeTreeCotree.DeletedHostGraph G d) := by
  classical
  let D := cellularDataOfConnectedEmbeddingWithDart P d
  exact OneEdgeTreeCotree.componentwisePlane_after_cellularDeletion
    D.1 D.2 d

/-! ### Deletion of a dart edge or an unordered pair -/

/-- Deleting the edge of a dart preserves componentwise planarity. -/
theorem actualDartDeletionComponentwise :
    FiveColorFiniteSubgraph.ActualDartDeletionComponentwisePrinciple.{u} := by
  intro A instFA instDA G instAdj d hG
  classical

  let c0 : G.ConnectedComponent := DartConnectedComponent d
  let G0 : SimpleGraph c0 := c0.toSimpleGraph
  let Grest : SimpleGraph (ConnectedComponentComplement G c0) :=
    connectedComponentComplementGraph G c0
  let d0 : G0.Dart := dartInOwnComponent d

  have hP0 : IsConnectedPlanar G0 := hG c0
  let P0 : ConnectedPlaneEmbedding G0 := Classical.choice hP0

  have hLeft :
      ComponentwisePlane
        (OneEdgeTreeCotree.DeletedHostGraph G0 d0) :=
    componentwisePlane_delete_dart_in_connected_embedding P0 d0

  have hOriginalSum : ComponentwisePlane (G0 ⊕g Grest) := by
    exact
      (componentwisePlane_iso_iff
        (connectedComponentSumGraphIso G c0)).mpr hG

  have hRight : ComponentwisePlane Grest :=
    FiveColorFiniteSubgraph.componentwisePlane_of_sum_right
      G0 Grest hOriginalSum

  have hDeletedSum :
      ComponentwisePlane
        (OneEdgeTreeCotree.DeletedHostGraph G0 d0 ⊕g Grest) :=
    componentwisePlane_sum
      (OneEdgeTreeCotree.DeletedHostGraph G0 d0)
      Grest hLeft hRight

  exact
    (componentwisePlane_iso_iff
      (deletedGraphComponentSumIso G d)).mp hDeletedSum

/-- Deleting one edge preserves componentwise planarity. -/
theorem singleEdgeDeletionComponentwise :
    FiveColorFiniteSubgraph.SingleEdgeDeletionComponentwisePrinciple.{u} :=
  FiveColorFiniteSubgraph.singleEdgeDeletionComponentwise_of_actualDart
    actualDartDeletionComponentwise

end FiveColor
end GraphFormalization

/-!
## Five-colorability from a single face orbit

With edge deletion established, the reduction uses a tree with two additional chords
and a rotation having one face orbit.
-/

namespace GraphFormalization

universe u

open SimpleGraph

namespace FiveColor

/-- Once the two-chord orbit theorem is supplied, no deletion or component
bookkeeping remains in the finite five-colour theorem. -/
theorem componentwisePlane_fiveColorable_of_singleFaceOrbit
    (hOrbit :
      CyclicFiveNeighbors.InterlacedHostPathTwoChordSingleFaceOrbitPrinciple.{u})
    {V : Type u}
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : ComponentwisePlane G) :
    FiveColorable G :=
  componentwisePlane_fiveColorable_of_singleEdgeDeletion_and_singleFaceOrbit
    singleEdgeDeletionComponentwise
    hOrbit
    hG

/-- A coloring obtained from the single-face hypothesis. -/
noncomputable def fiveColoring_of_componentwisePlane_and_singleFaceOrbit
    (hOrbit :
      CyclicFiveNeighbors.InterlacedHostPathTwoChordSingleFaceOrbitPrinciple.{u})
    {V : Type u}
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : ComponentwisePlane G) :
    G.Coloring (Fin 5) :=
  Classical.choice
    (componentwisePlane_fiveColorable_of_singleFaceOrbit
      hOrbit hG)

end FiveColor
end GraphFormalization

/-!
## Opening the two chords

Opening the chord pairs gives a contour on the tree. Interlacing of the four ports
ensures that closing both pairs produces a single face orbit.
-/

namespace GraphFormalization

universe u

open SimpleGraph

namespace FiveColor
namespace OneEdgeRotation

/-! ### Pure interlaced double-splice theorem -/

namespace PermDoubleSplice

variable {α : Type*}

/--
Let `p` have one orbit.  Splitting that orbit at `a,b` gives
`swap a b * p`.  If `c` lies in the new `a`-orbit and `d` lies in the new
`b`-orbit, then cross-splicing at `c,d` joins the two pieces again.  Hence the
double-spliced permutation has one orbit.
-/
theorem all_sameCycle_after_interlaced_double_splice
    [Fintype α] [DecidableEq α]
    (p : Equiv.Perm α)
    (a b c d : α)
    (hab : a ≠ b)
    (hac : a ≠ c)
    (hbd : b ≠ d)
    (hall : ∀ x y : α, p.SameCycle x y)
    (hleft :
      (Equiv.swap a b * p).SameCycle a c)
    (hright :
      (Equiv.swap a b * p).SameCycle b d) :
    ∀ x y : α,
      (Equiv.swap c d * (Equiv.swap a b * p)).SameCycle x y := by
  classical

  let q : Equiv.Perm α := Equiv.swap a b * p
  let r : Equiv.Perm α := Equiv.swap c d * q

  have habCycle : p.SameCycle a b := hall a b

  have habSplit : ¬ q.SameCycle a b := by
    dsimp [q]
    exact
      PermCrossSplit.swap_mul_not_sameCycle_left_right
        p a b hab habCycle

  have hcdSplit : ¬ q.SameCycle c d := by
    intro hcd
    apply habSplit
    exact hleft.trans (hcd.trans hright.symm)

  have hca : c ≠ a := hac.symm
  have hdb : d ≠ b := hbd.symm

  have hcMove : q c ≠ c :=
    PermCrossSplit.apply_ne_self_of_sameCycle_of_ne
      q hleft.symm hca

  have hdMove : q d ≠ d :=
    PermCrossSplit.apply_ne_self_of_sameCycle_of_ne
      q hright.symm hdb

  have preserve
      {x y : α}
      (hxy : q.SameCycle x y) :
      r.SameCycle x y := by
    dsimp [r]
    exact
      PermCrossSplice.swap_mul_preserves_sameCycle
        q c d hcdSplit hcMove hdMove hxy

  have hbridge : r.SameCycle c d := by
    dsimp [r]
    exact
      PermCrossSplice.swap_mul_sameCycle_left_right
        q c d hcdSplit hcMove

  have habJoined : r.SameCycle a b :=
    (preserve hleft).trans
      (hbridge.trans (preserve hright).symm)

  have hroot (z : α) : r.SameCycle a z := by
    have haz : p.SameCycle a z := hall a z

    rcases
        PermCrossSplit.swap_mul_sameCycle_left_or_right
          p a b z hab habCycle haz with
      hazLeft | hbzRight

    · exact preserve hazLeft

    · exact habJoined.trans (preserve hbzRight)

  intro x y
  exact (hroot x).symm.trans (hroot y)


/-- An interlaced double splice of a single contour. Finiteness is needed only when
proving that the resulting permutation has one orbit. -/
structure InterlacedDoubleSpliceFactorization
    {α : Type u}
    [DecidableEq α]
    (target : Equiv.Perm α) where
  base : Equiv.Perm α

  a : α
  b : α
  c : α
  d : α

  a_ne_b : a ≠ b
  a_ne_c : a ≠ c
  b_ne_d : b ≠ d

  base_all_sameCycle :
    ∀ x y : α, base.SameCycle x y

  left_arc :
    ((Equiv.swap a b : Equiv.Perm α) * base).SameCycle a c

  right_arc :
    ((Equiv.swap a b : Equiv.Perm α) * base).SameCycle b d

  target_eq :
    target =
      (Equiv.swap c d : Equiv.Perm α) *
        ((Equiv.swap a b : Equiv.Perm α) * base)

namespace InterlacedDoubleSpliceFactorization

/-- An interlaced double-splice factorization immediately proves that the
target permutation has one orbit. -/
theorem target_all_sameCycle
    [Fintype α] [DecidableEq α]
    {target : Equiv.Perm α}
    (F : InterlacedDoubleSpliceFactorization target) :
    ∀ x y : α, target.SameCycle x y := by
  rw [F.target_eq]
  exact
    all_sameCycle_after_interlaced_double_splice
      F.base F.a F.b F.c F.d
      F.a_ne_b F.a_ne_c F.b_ne_d
      F.base_all_sameCycle
      F.left_arc F.right_arc

end InterlacedDoubleSpliceFactorization
end PermDoubleSplice
end OneEdgeRotation

namespace CyclicFiveNeighbors

variable {W : Type u} {H : SimpleGraph W}

/-! ### The two actual chord darts in the target graph -/

namespace InterlacedHostPathTwoChordTreeData

variable
    [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {R : RotationSystem H}
    {x : W}
    {hdeg : H.degree x = 5}
    {P : InterlacedHostPathPairData
      (cyclicFiveNeighborsOfDegreeEqFive R x hdeg)}

private noncomputable abbrev O
    (_D : InterlacedHostPathTwoChordTreeData R x hdeg P) :
    CyclicFiveNeighbors R x :=
  cyclicFiveNeighborsOfDegreeEqFive R x hdeg

/-- The oriented target dart on the reinserted spoke at cyclic position `0`. -/
noncomputable def spokeZeroDart
    (D : InterlacedHostPathTwoChordTreeData R x hdeg P) :
    D.targetGraph.Dart := by
  classical
  let O := cyclicFiveNeighborsOfDegreeEqFive R x hdeg

  refine ⟨(x, (O.order 0).1), ?_⟩

  change
    (twoChordExtension
      D.spanningTree
      x (O.order 0).1
      x (O.order 1).1).Adj
        x (O.order 0).1

  unfold twoChordExtension
  rw [SimpleGraph.sup_adj]
  apply Or.inl
  rw [SimpleGraph.sup_adj]
  apply Or.inr
  rw [SimpleGraph.edge_adj]
  exact ⟨Or.inl ⟨rfl, rfl⟩, (O.order 0).2.ne⟩

/-- The oriented target dart on the reinserted spoke at cyclic position `1`. -/
noncomputable def spokeOneDart
    (D : InterlacedHostPathTwoChordTreeData R x hdeg P) :
    D.targetGraph.Dart := by
  classical
  let O := cyclicFiveNeighborsOfDegreeEqFive R x hdeg

  refine ⟨(x, (O.order 1).1), ?_⟩

  change
    (twoChordExtension
      D.spanningTree
      x (O.order 0).1
      x (O.order 1).1).Adj
        x (O.order 1).1

  unfold twoChordExtension
  rw [SimpleGraph.sup_adj]
  apply Or.inr
  rw [SimpleGraph.edge_adj]
  exact ⟨Or.inl ⟨rfl, rfl⟩, (O.order 1).2.ne⟩

@[simp]
theorem spokeZeroDart_fst
    (D : InterlacedHostPathTwoChordTreeData R x hdeg P) :
    D.spokeZeroDart.fst = x :=
  rfl

@[simp]
theorem spokeZeroDart_snd
    (D : InterlacedHostPathTwoChordTreeData R x hdeg P) :
    D.spokeZeroDart.snd =
      ((cyclicFiveNeighborsOfDegreeEqFive R x hdeg).order 0).1 :=
  rfl

@[simp]
theorem spokeOneDart_fst
    (D : InterlacedHostPathTwoChordTreeData R x hdeg P) :
    D.spokeOneDart.fst = x :=
  rfl

@[simp]
theorem spokeOneDart_snd
    (D : InterlacedHostPathTwoChordTreeData R x hdeg P) :
    D.spokeOneDart.snd =
      ((cyclicFiveNeighborsOfDegreeEqFive R x hdeg).order 1).1 :=
  rfl

/-- Each chord dart is different from its reverse orientation. -/
theorem spokeZeroDart_ne_symm
    (D : InterlacedHostPathTwoChordTreeData R x hdeg P) :
    D.spokeZeroDart ≠ D.spokeZeroDart.symm := by
  intro hEq

  have hfst :
      D.spokeZeroDart.fst =
        D.spokeZeroDart.symm.fst :=
    congrArg
      (fun q : D.targetGraph.Dart => q.fst)
      hEq

  change
    x =
      ((cyclicFiveNeighborsOfDegreeEqFive R x hdeg).order 0).1
    at hfst

  exact
    ((cyclicFiveNeighborsOfDegreeEqFive R x hdeg).order 0).2.ne
      hfst


/-- The second chord dart is different from its reverse orientation. -/
theorem spokeOneDart_ne_symm
    (D : InterlacedHostPathTwoChordTreeData R x hdeg P) :
    D.spokeOneDart ≠ D.spokeOneDart.symm := by
  intro hEq

  have hfst :
      D.spokeOneDart.fst =
        D.spokeOneDart.symm.fst :=
    congrArg
      (fun q : D.targetGraph.Dart => q.fst)
      hEq

  change
    x =
      ((cyclicFiveNeighborsOfDegreeEqFive R x hdeg).order 1).1
    at hfst

  exact
    ((cyclicFiveNeighborsOfDegreeEqFive R x hdeg).order 1).2.ne
      hfst


/-- The two forward chord darts are distinct because cyclic positions `0` and
`1` contain distinct neighbours. -/
theorem spokeZeroDart_ne_spokeOneDart
    (D : InterlacedHostPathTwoChordTreeData R x hdeg P) :
    D.spokeZeroDart ≠ D.spokeOneDart := by
  intro hEq

  have hsnd :
      D.spokeZeroDart.snd =
        D.spokeOneDart.snd :=
    congrArg
      (fun q : D.targetGraph.Dart => q.snd)
      hEq

  change
    ((cyclicFiveNeighborsOfDegreeEqFive R x hdeg).order 0).1 =
      ((cyclicFiveNeighborsOfDegreeEqFive R x hdeg).order 1).1
    at hsnd

  exact
    InterlacedHostPathPairData.order_val_ne_of_ne
      (cyclicFiveNeighborsOfDegreeEqFive R x hdeg)
      (i := 0)
      (j := 1)
      (by decide)
      hsnd


/-- The two reverse chord darts are distinct. -/
theorem spokeZeroDart_symm_ne_spokeOneDart_symm
    (D : InterlacedHostPathTwoChordTreeData R x hdeg P) :
    D.spokeZeroDart.symm ≠ D.spokeOneDart.symm := by
  intro hEq

  have hfst :
      D.spokeZeroDart.symm.fst =
        D.spokeOneDart.symm.fst :=
    congrArg
      (fun q : D.targetGraph.Dart => q.fst)
      hEq

  change
    ((cyclicFiveNeighborsOfDegreeEqFive R x hdeg).order 0).1 =
      ((cyclicFiveNeighborsOfDegreeEqFive R x hdeg).order 1).1
    at hfst

  exact
    InterlacedHostPathPairData.order_val_ne_of_ne
      (cyclicFiveNeighborsOfDegreeEqFive R x hdeg)
      (i := 0)
      (j := 1)
      (by decide)
      hfst

/-! ### Open both chords in the target face permutation -/

/-- Cross-swap both chord orientations.  Conceptually this opens the two
reinserted spokes and exposes the contour of the underlying spanning tree. -/
noncomputable def openedFacePerm
    (D : InterlacedHostPathTwoChordTreeData R x hdeg P) :
    Equiv.Perm D.targetGraph.Dart :=
  Equiv.swap D.spokeZeroDart D.spokeZeroDart.symm *
    (Equiv.swap D.spokeOneDart D.spokeOneDart.symm *
      D.targetRotation.facePerm)

/-- The target face permutation is recovered by applying the two splices in
the reverse order.  No commutation of the two swaps is needed. -/
theorem targetFacePerm_eq_doubleSplice_openedFacePerm
    (D : InterlacedHostPathTwoChordTreeData R x hdeg P) :
    D.targetRotation.facePerm =
      Equiv.swap D.spokeOneDart D.spokeOneDart.symm *
        (Equiv.swap D.spokeZeroDart D.spokeZeroDart.symm *
          D.openedFacePerm) := by
  classical
  change
    D.targetRotation.facePerm =
      Equiv.swap D.spokeOneDart D.spokeOneDart.symm *
        (Equiv.swap D.spokeZeroDart D.spokeZeroDart.symm *
          (Equiv.swap D.spokeZeroDart D.spokeZeroDart.symm *
            (Equiv.swap D.spokeOneDart D.spokeOneDart.symm *
              D.targetRotation.facePerm)))
  rw [Equiv.swap_mul_self_mul]
  rw [Equiv.swap_mul_self_mul]

end InterlacedHostPathTwoChordTreeData

/-! ### Opening the chords in the graph -/

/-- Opening both pairs of chord darts on a suitable spanning tree yields one
face-permutation orbit. -/
def InterlacedHostPathOpenedContourOrbitPrinciple : Prop :=
  ∀ {W : Type u}
      [Fintype W] [DecidableEq W]
      {H : SimpleGraph W} [DecidableRel H.Adj]
      (R : RotationSystem H)
      (x : W) (hdeg : H.degree x = 5)
      (P : InterlacedHostPathPairData
        (cyclicFiveNeighborsOfDegreeEqFive R x hdeg)),
    H.Preconnected →
      ∃ D : InterlacedHostPathTwoChordTreeData R x hdeg P,
        ∀ q r : D.targetGraph.Dart,
          D.openedFacePerm.SameCycle q r

/--
The exact interlacing statement after the first chord pair is split.

The forward position-`1` chord dart must lie on the position-`0` forward arc,
while its reverse must lie on the position-`0` reverse arc.
-/
def InterlacedHostPathOpenedContourArcPrinciple : Prop :=
  ∀ {W : Type u}
      [Fintype W] [DecidableEq W]
      {H : SimpleGraph W} [DecidableRel H.Adj]
      (R : RotationSystem H)
      (x : W) (hdeg : H.degree x = 5)
      (P : InterlacedHostPathPairData
        (cyclicFiveNeighborsOfDegreeEqFive R x hdeg))
      (D : InterlacedHostPathTwoChordTreeData R x hdeg P),
    (∀ q r : D.targetGraph.Dart,
      D.openedFacePerm.SameCycle q r) →
      (Equiv.swap D.spokeZeroDart D.spokeZeroDart.symm *
          D.openedFacePerm).SameCycle
        D.spokeZeroDart D.spokeOneDart ∧
      (Equiv.swap D.spokeZeroDart D.spokeZeroDart.symm *
          D.openedFacePerm).SameCycle
        D.spokeZeroDart.symm D.spokeOneDart.symm



/-- The two opened-contour facts supply the double-splice
factorization of the target face permutation. -/
noncomputable def interlacedDoubleSpliceFactorization_of_openedContour
    (hArc : InterlacedHostPathOpenedContourArcPrinciple.{u})
    [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (R : RotationSystem H)
    (x : W) (hdeg : H.degree x = 5)
    (P : InterlacedHostPathPairData
      (cyclicFiveNeighborsOfDegreeEqFive R x hdeg))
    (D : InterlacedHostPathTwoChordTreeData R x hdeg P)
    (hOrbit :
      ∀ q r : D.targetGraph.Dart,
        D.openedFacePerm.SameCycle q r) :
    OneEdgeRotation.PermDoubleSplice.InterlacedDoubleSpliceFactorization
      D.targetRotation.facePerm := by
  classical

  obtain ⟨hleft, hright⟩ :=
    hArc R x hdeg P D hOrbit

  refine
    { base := D.openedFacePerm
      a := D.spokeZeroDart
      b := D.spokeZeroDart.symm
      c := D.spokeOneDart
      d := D.spokeOneDart.symm
      a_ne_b := ?_
      a_ne_c := ?_
      b_ne_d := ?_
      base_all_sameCycle := ?_
      left_arc := ?_
      right_arc := ?_
      target_eq := ?_ }

  · exact D.spokeZeroDart_ne_symm
  · exact D.spokeZeroDart_ne_spokeOneDart
  · exact D.spokeZeroDart_symm_ne_spokeOneDart_symm
  · exact hOrbit
  · exact hleft
  · exact hright
  · exact D.targetFacePerm_eq_doubleSplice_openedFacePerm

/-- The contour orbit and the two arc locations imply the single-face condition. -/
theorem interlacedHostPathTwoChordSingleFaceOrbit_of_openedContour
    (hContour :
      InterlacedHostPathOpenedContourOrbitPrinciple.{u})
    (hArc :
      InterlacedHostPathOpenedContourArcPrinciple.{u}) :
    InterlacedHostPathTwoChordSingleFaceOrbitPrinciple.{u} := by
  intro W instFW instDW H instAdj R x hdeg P hconn

  obtain ⟨D, hOpened⟩ :=
    hContour (W := W) (H := H)
      R x hdeg P hconn

  refine ⟨D, ?_⟩

  classical

  -- Finiteness is needed only when the finite-permutation splice theorem is
  -- applied, not while the factorization data itself is constructed.
  letI : Fintype D.targetGraph.Dart :=
    Fintype.ofFinite D.targetGraph.Dart

  let F :=
    interlacedDoubleSpliceFactorization_of_openedContour
      hArc R x hdeg P D hOpened

  exact F.target_all_sameCycle

end CyclicFiveNeighbors

/-! ### Five-colorability from the opened contour -/

/-- The opened contour and its interlaced arcs imply five-colorability. -/
theorem componentwisePlane_fiveColorable_of_openedContour
    (hContour :
      CyclicFiveNeighbors.InterlacedHostPathOpenedContourOrbitPrinciple.{u})
    (hArc :
      CyclicFiveNeighbors.InterlacedHostPathOpenedContourArcPrinciple.{u})
    {V : Type u}
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : ComponentwisePlane G) :
    FiveColorable G :=
  componentwisePlane_fiveColorable_of_singleFaceOrbit
    (CyclicFiveNeighbors.interlacedHostPathTwoChordSingleFaceOrbit_of_openedContour
      hContour hArc)
    hG

end FiveColor
end GraphFormalization

/-!
## A tree containing the opened paths

Extend the acyclic union of the return paths to a spanning tree after deleting both
spokes. The chosen tree retains the paths needed to locate the ports.
-/

namespace GraphFormalization

universe u

open SimpleGraph

namespace FiveColor
namespace CyclicFiveNeighbors
namespace InterlacedHostPathPairData

variable {W : Type u} {H : SimpleGraph W}
variable {R : RotationSystem H} {x : W}

/-! ### The opened ribbon spine -/

/--
The simple path left after opening the two distinguished spokes.  It follows
`return02Path` from position `0` to the centre and then follows
`return13Path` backwards from the centre to position `1`.
-/
def openedRibbonSpineWalk
    (O : CyclicFiveNeighbors R x)
    (P : InterlacedHostPathPairData O) :
    H.Walk (O.order 0).1 (O.order 1).1 :=
  ((P.return02Path O : H.Path (O.order 0).1 x) :
      H.Walk (O.order 0).1 x).append
    (((P.return13Path O : H.Path (O.order 1).1 x) :
        H.Walk (O.order 1).1 x).reverse)

/-- Exact support list of the opened ribbon spine. -/
theorem openedRibbonSpineWalk_support
    (O : CyclicFiveNeighbors R x)
    (P : InterlacedHostPathPairData O) :
    (P.openedRibbonSpineWalk O).support =
      P.path02.support ++ x :: P.path13.support.reverse := by
  simp only [openedRibbonSpineWalk, SimpleGraph.Walk.support_append,
    SimpleGraph.Walk.support_concat, SimpleGraph.Walk.support_reverse, return02Path, return13Path,
    List.reverse_concat, List.tail_cons]
  simp

/-- The two disjoint host paths, joined only through the centre, form a path. -/
theorem openedRibbonSpineWalk_isPath
    (O : CyclicFiveNeighbors R x)
    (P : InterlacedHostPathPairData O) :
    (P.openedRibbonSpineWalk O).IsPath := by
  apply SimpleGraph.Walk.IsPath.mk'

  rw [P.openedRibbonSpineWalk_support O]

  apply List.Nodup.append

  · exact P.path02_isPath.support_nodup

  · exact
      List.Nodup.cons
        (by
          simpa using P.center_not_mem_path13)
        (List.nodup_reverse.mpr
          P.path13_isPath.support_nodup)

  · rw [List.disjoint_left]
    intro z hz02 hzright

    simp only [List.mem_cons] at hzright

    rcases hzright with hzx | hz13

    · subst z
      exact P.center_not_mem_path02 hz02

    · have hz13' : z ∈ P.path13.support := by
        simpa using hz13

      exact
        Set.disjoint_left.mp
          P.supports_disjoint
          hz02
          hz13'

/-- The opened ribbon spine bundled as a path subtype. -/
def openedRibbonSpinePath
    (O : CyclicFiveNeighbors R x)
    (P : InterlacedHostPathPairData O) :
    H.Path (O.order 0).1 (O.order 1).1 :=
  ⟨P.openedRibbonSpineWalk O,
    P.openedRibbonSpineWalk_isPath O⟩

/-- The spanning support graph of the opened ribbon spine. -/
def openedRibbonSpineGraph
    (O : CyclicFiveNeighbors R x)
    (P : InterlacedHostPathPairData O) :
    SimpleGraph W :=
  (P.openedRibbonSpineWalk O).toSubgraph.spanningCoe

/-- The opened spine is a spanning subgraph of the host. -/
theorem openedRibbonSpineGraph_le_host
    (O : CyclicFiveNeighbors R x)
    (P : InterlacedHostPathPairData O) :
    P.openedRibbonSpineGraph O ≤ H := by
  intro a b hab
  exact (P.openedRibbonSpineWalk O).toSubgraph.adj_sub hab

/-- The position-`0` spoke is absent from the opened spine. -/
theorem spoke_zero_not_mem_openedRibbonSpineWalk_edges
    (O : CyclicFiveNeighbors R x)
    (P : InterlacedHostPathPairData O) :
    s(x, (O.order 0).1) ∉
      (P.openedRibbonSpineWalk O).edges := by
  simp [openedRibbonSpineWalk,
    P.first_spoke_not_mem_return02Path_edges O,
    P.spoke_zero_not_mem_return13Path_edges O]

/-- The position-`1` spoke is absent from the opened spine. -/
theorem spoke_one_not_mem_openedRibbonSpineWalk_edges
    (O : CyclicFiveNeighbors R x)
    (P : InterlacedHostPathPairData O) :
    s(x, (O.order 1).1) ∉
      (P.openedRibbonSpineWalk O).edges := by
  simp [openedRibbonSpineWalk,
    P.spoke_one_not_mem_return02Path_edges O,
    P.first_spoke_not_mem_return13Path_edges O]

/-! ### The spine lies in the twice-deleted host -/

/-- The host after opening both distinguished centre spokes. -/
def openedTwoSpokeHost
    (O : CyclicFiveNeighbors R x) :
    SimpleGraph W :=
  (H.deleteEdges
      ({s(x, (O.order 0).1)} : Set (Sym2 W))).deleteEdges
    ({s(x, (O.order 1).1)} : Set (Sym2 W))

/-- Every edge of the opened spine survives both spoke deletions. -/
theorem openedRibbonSpineGraph_le_openedTwoSpokeHost
    (O : CyclicFiveNeighbors R x)
    (P : InterlacedHostPathPairData O) :
    P.openedRibbonSpineGraph O ≤ openedTwoSpokeHost O := by
  intro a b hab

  have hSubAdj :
      (P.openedRibbonSpineWalk O).toSubgraph.Adj a b := hab

  have hHost : H.Adj a b :=
    (P.openedRibbonSpineWalk O).toSubgraph.adj_sub hSubAdj

  have hEdge :
      s(a, b) ∈ (P.openedRibbonSpineWalk O).edges := by
    exact
      (SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges).1 hSubAdj

  change
    ((H.deleteEdges
        ({s(x, (O.order 0).1)} : Set (Sym2 W))).deleteEdges
      ({s(x, (O.order 1).1)} : Set (Sym2 W))).Adj a b

  rw [SimpleGraph.deleteEdges_adj]
  refine ⟨?_, ?_⟩

  · rw [SimpleGraph.deleteEdges_adj]
    refine ⟨hHost, ?_⟩
    intro hMem
    have hEq : s(a, b) = s(x, (O.order 0).1) :=
      Set.mem_singleton_iff.mp hMem
    apply P.spoke_zero_not_mem_openedRibbonSpineWalk_edges O
    rw [← hEq]
    exact hEdge

  · intro hMem
    have hEq : s(a, b) = s(x, (O.order 1).1) :=
      Set.mem_singleton_iff.mp hMem
    apply P.spoke_one_not_mem_openedRibbonSpineWalk_edges O
    rw [← hEq]
    exact hEdge

/-! ### Preferred tree data -/

/--
A two-chord tree together with the extra fact that its tree contains the
concrete opened ribbon spine.  This is the tree choice required by the arc
proof; an arbitrary spanning tree does not retain enough order information.
-/
structure InterlacedHostPathPreferredTreeData
    [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (R : RotationSystem H)
    (x : W)
    (hdeg : H.degree x = 5)
    (P : InterlacedHostPathPairData
      (cyclicFiveNeighborsOfDegreeEqFive R x hdeg)) where
  treeData : InterlacedHostPathTwoChordTreeData R x hdeg P
  openedSpine_le :
    P.openedRibbonSpineGraph
        (cyclicFiveNeighborsOfDegreeEqFive R x hdeg) ≤
      treeData.spanningTree

/--
An acyclic opened spine extends inside the twice-deleted connected host to a
spanning tree that still contains the whole spine.
-/
theorem exists_interlacedHostPathPreferredTreeData_of_spine_isAcyclic
    [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (R : RotationSystem H)
    (x : W)
    (hdeg : H.degree x = 5)
    (P : InterlacedHostPathPairData
      (cyclicFiveNeighborsOfDegreeEqFive R x hdeg))
    (hconn : H.Preconnected)
    (hacyc :
      (P.openedRibbonSpineGraph
        (cyclicFiveNeighborsOfDegreeEqFive R x hdeg)).IsAcyclic) :
    Nonempty
      (InterlacedHostPathPreferredTreeData R x hdeg P) := by
  classical

  let O : CyclicFiveNeighbors R x :=
    cyclicFiveNeighborsOfDegreeEqFive R x hdeg

  let H₀ : SimpleGraph W :=
    H.deleteEdges
      ({s(x, (O.order 0).1)} : Set (Sym2 W))

  let H₀₁ : SimpleGraph W :=
    H₀.deleteEdges
      ({s(x, (O.order 1).1)} : Set (Sym2 W))

  have hConnected : H₀₁.Connected := by
    simpa [H₀, H₀₁, O] using
      P.connected_after_deleting_first_two_centerSpokes O hconn

  have hSpineLe :
      P.openedRibbonSpineGraph O ≤ H₀₁ := by
    simpa [H₀, H₀₁, O, openedTwoSpokeHost] using
      P.openedRibbonSpineGraph_le_openedTwoSpokeHost O

  have hSpineAcyclic :
      (P.openedRibbonSpineGraph O).IsAcyclic := by
    simpa [O] using hacyc

  obtain ⟨T, hSpineT, hTle, hTree⟩ :=
    hConnected.exists_isTree_le_of_le_of_isAcyclic
      hSpineLe hSpineAcyclic

  have hH₀₁_le_H₀ : H₀₁ ≤ H₀ := by
    dsimp [H₀₁]
    exact
      SimpleGraph.deleteEdges_le
        ({s(x, (O.order 1).1)} : Set (Sym2 W))

  have hH₀_le_H : H₀ ≤ H := by
    dsimp [H₀]
    exact
      SimpleGraph.deleteEdges_le
        ({s(x, (O.order 0).1)} : Set (Sym2 W))

  have hTleH : T ≤ H :=
    hTle.trans (hH₀₁_le_H₀.trans hH₀_le_H)

  have hTnotZero :
      ¬ T.Adj x (O.order 0).1 := by
    intro hAdj
    have hFinalAdj : H₀₁.Adj x (O.order 0).1 :=
      hTle hAdj
    have hFirstAdj : H₀.Adj x (O.order 0).1 :=
      (SimpleGraph.deleteEdges_adj.mp hFinalAdj).1
    have hAvoid :
        s(x, (O.order 0).1) ∉
          ({s(x, (O.order 0).1)} : Set (Sym2 W)) :=
      (SimpleGraph.deleteEdges_adj.mp hFirstAdj).2
    exact hAvoid (by simp)

  have hTnotOne :
      ¬ T.Adj x (O.order 1).1 := by
    intro hAdj
    have hFinalAdj : H₀₁.Adj x (O.order 1).1 :=
      hTle hAdj
    have hAvoid :
        s(x, (O.order 1).1) ∉
          ({s(x, (O.order 1).1)} : Set (Sym2 W)) :=
      (SimpleGraph.deleteEdges_adj.mp hFinalAdj).2
    exact hAvoid (by simp)

  let D : InterlacedHostPathTwoChordTreeData R x hdeg P :=
    { spanningTree := T
      spanningTreeAdj := Classical.decRel _
      spanningTree_le := hTleH
      spanningTree_isTree := hTree
      spoke0_not_mem := by
        simpa [O] using hTnotZero
      spoke1_not_mem := by
        simpa [O] using hTnotOne }

  refine ⟨{
    treeData := D
    openedSpine_le := ?_
  }⟩

  simpa [D, O] using hSpineT

/-! ### Acyclicity of path supports -/

/--
The spanning support graph of a simple path is acyclic.
This fact uses only the underlying graph.
-/
def SimplePathSpanningSupportAcyclicPrinciple : Prop :=
  ∀ {V : Type u}
      [DecidableEq V]
      {G : SimpleGraph V}
      {a b : V}
      (p : G.Walk a b),
    p.IsPath → p.toSubgraph.spanningCoe.IsAcyclic

/-- Acyclicity of the path support gives a spanning tree containing the prescribed
paths. -/
theorem interlacedHostPathPreferredTree_of_pathSupportAcyclic
    (hPathAcyclic :
      SimplePathSpanningSupportAcyclicPrinciple.{u})
    [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (R : RotationSystem H)
    (x : W)
    (hdeg : H.degree x = 5)
    (P : InterlacedHostPathPairData
      (cyclicFiveNeighborsOfDegreeEqFive R x hdeg))
    (hconn : H.Preconnected) :
    Nonempty
      (InterlacedHostPathPreferredTreeData R x hdeg P) := by
  let O : CyclicFiveNeighbors R x :=
    cyclicFiveNeighborsOfDegreeEqFive R x hdeg

  apply
    exists_interlacedHostPathPreferredTreeData_of_spine_isAcyclic
      R x hdeg P hconn

  exact
    hPathAcyclic
      (P.openedRibbonSpineWalk O)
      (P.openedRibbonSpineWalk_isPath O)

end InterlacedHostPathPairData
end CyclicFiveNeighbors
end FiveColor
end GraphFormalization


/-!
## Tree contours and deletion order

A simple path has acyclic support. The tree containing this support gives a single
contour, and the surviving darts inherit their relative order at the center.
-/

namespace GraphFormalization

universe u

open SimpleGraph

namespace FiveColor

/-! ### A simple path has acyclic spanning support -/

namespace CyclicFiveNeighbors
namespace InterlacedHostPathPairData

/-- The spanning support graph of a simple path is acyclic.  The proof adds
one edge at a time.  Nodup of the support says that the new initial vertex is
not reachable in the previous support graph. -/
theorem simplePath_spanningSupport_isAcyclic
    {V : Type u}
    [DecidableEq V]
    {G : SimpleGraph V}
    {a b : V}
    (p : G.Walk a b)
    (hp : p.IsPath) :
    p.toSubgraph.spanningCoe.IsAcyclic := by
  induction p with
  | nil =>
      apply SimpleGraph.IsAcyclic.anti
        (G' := (⊥ : SimpleGraph V))

      · intro y z hyz
        simp [SimpleGraph.Walk.toSubgraph] at hyz

      · exact SimpleGraph.isAcyclic_bot

  | @cons a c b hac p ih =>
      have hSupportNodup :
          (a :: p.support).Nodup := by
        simpa using hp.support_nodup

      have haNotMem :
          a ∉ p.support :=
        (List.nodup_cons.mp hSupportNodup).1

      have hpTailNodup :
          p.support.Nodup :=
        (List.nodup_cons.mp hSupportNodup).2

      have hpTail : p.IsPath := by
        apply SimpleGraph.Walk.IsPath.mk'
        exact hpTailNodup

      have hnotReach :
          ¬ p.toSubgraph.spanningCoe.Reachable a c := by
        intro hreach
        rcases hreach with ⟨q⟩

        cases q with
        | nil =>
            exact hac.ne rfl

        | @cons _ z _ haz q =>
            have hazSub :
                p.toSubgraph.Adj a z := by
              simpa using haz

            apply haNotMem

            exact
              (p.mem_verts_toSubgraph).mp
                hazSub.fst_mem

      have hTailAcyclic :
          p.toSubgraph.spanningCoe.IsAcyclic :=
        ih hpTail

      have hAdd :
          (p.toSubgraph.spanningCoe ⊔
              SimpleGraph.edge a c).IsAcyclic :=
        SimpleGraph.IsAcyclic.sup_edge_of_not_reachable
          hnotReach
          hTailAcyclic

      simpa only [
        SimpleGraph.Walk.toSubgraph,
        SimpleGraph.Subgraph.sup_spanningCoe,
        SimpleGraph.Subgraph.spanningCoe_subgraphOfAdj,
        SimpleGraph.edge,
        sup_comm
      ] using hAdd

/-- The path support of a simple path is acyclic. -/
theorem simplePathSpanningSupportAcyclicPrinciple :
    SimplePathSpanningSupportAcyclicPrinciple.{u} := by
  intro V instDV G a b p hp
  exact simplePath_spanningSupport_isAcyclic p hp

/-- A preferred spanning tree containing the opened paths exists. -/
theorem interlacedHostPathPreferredTree_unconditional
    [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (R : RotationSystem H)
    (x : W)
    (hdeg : H.degree x = 5)
    (P : InterlacedHostPathPairData
      (cyclicFiveNeighborsOfDegreeEqFive R x hdeg))
    (hconn : H.Preconnected) :
    Nonempty
      (InterlacedHostPathPreferredTreeData R x hdeg P) :=
  interlacedHostPathPreferredTree_of_pathSupportAcyclic
    simplePathSpanningSupportAcyclicPrinciple
    R x hdeg P hconn

end InterlacedHostPathPairData
end CyclicFiveNeighbors

/-! ### Every rotation system on a tree has one contour orbit -/

namespace TreeContour

variable {V : Type u}

/-- Every dart edge of a tree is a bridge. -/
theorem dart_isBridge_of_isTree
    {T : SimpleGraph V}
    (hT : T.IsTree)
    (d : T.Dart) :
    T.IsBridge d.edge := by
  exact
    (SimpleGraph.isAcyclic_iff_forall_adj_isBridge).1
      hT.isAcyclic
      d.adj

/-- In a tree, moving once in the local rotation does not change the face
class.  The face step from `d.symm` is `rotation d`, while the two orientations
of the bridge `d.edge` belong to the same face. -/
theorem faceOfDart_rotation_eq_of_isTree
    [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree)
    (S : RotationSystem T)
    (d : T.Dart) :
    S.faceOfDart (S.rotation d) = S.faceOfDart d := by
  calc
    S.faceOfDart (S.rotation d) =
        S.faceOfDart (S.facePerm d.symm) := by
      congr 1

    _ = S.faceOfDart d.symm :=
      S.faceOfDart_facePerm d.symm

    _ = S.faceOfDart d :=
      OneEdgeTreeCotree.incident_faces_eq_of_isBridge
        S d (dart_isBridge_of_isTree hT d)

/-- Every positive or zero power of the local rotation preserves the face
class in a tree. -/
theorem faceOfDart_rotation_pow_eq_of_isTree
    [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree)
    (S : RotationSystem T)
    (d : T.Dart)
    (n : ℕ) :
    S.faceOfDart ((S.rotation ^ n) d) =
      S.faceOfDart d := by
  induction n with
  | zero =>
      simp

  | succ n ih =>
      calc
        S.faceOfDart ((S.rotation ^ (n + 1)) d) =
            S.faceOfDart
              (S.rotation ((S.rotation ^ n) d)) := congrArg S.faceOfDart
            (OneEdgeRotation.PermCrossSplice.pow_succ_apply
              S.rotation n d).symm
        _ = S.faceOfDart ((S.rotation ^ n) d) :=
          faceOfDart_rotation_eq_of_isTree
            hT S ((S.rotation ^ n) d)
        _ = S.faceOfDart d := ih

/-- All darts leaving the same vertex determine the same face of a tree. -/
theorem faceOfDart_eq_of_fst_eq_of_isTree
    [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree)
    (S : RotationSystem T)
    (q r : T.Dart)
    (hfst : q.fst = r.fst) :
    S.faceOfDart q = S.faceOfDart r := by
  have hcycle : S.rotation.SameCycle q r :=
    (S.sameCycle_iff_fst_eq q r).2 hfst

  obtain ⟨n, hn⟩ := hcycle.exists_nat_pow_eq

  calc
    S.faceOfDart q =
        S.faceOfDart ((S.rotation ^ n) q) :=
      (faceOfDart_rotation_pow_eq_of_isTree
        hT S q n).symm
    _ = S.faceOfDart r :=
      congrArg S.faceOfDart hn

/-- Face equality propagates along an arbitrary tree walk. -/
theorem faceOfDart_eq_of_walk_of_isTree
    [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree)
    (S : RotationSystem T)
    {a b : V}
    (p : T.Walk a b)
    (q : T.Dart)
    (hq : q.fst = a)
    (r : T.Dart)
    (hr : r.fst = b) :
    S.faceOfDart q = S.faceOfDart r := by
  induction p generalizing q with
  | nil =>
      exact
        faceOfDart_eq_of_fst_eq_of_isTree
          hT S q r (hq.trans hr.symm)

  | @cons a c b hac p ih =>
      let d : T.Dart := ⟨(a, c), hac⟩

      have hqd :
          S.faceOfDart q = S.faceOfDart d := by
        apply faceOfDart_eq_of_fst_eq_of_isTree hT S
        simpa [d] using hq

      have hreverse :
          S.faceOfDart d = S.faceOfDart d.symm := by
        exact
          (OneEdgeTreeCotree.incident_faces_eq_of_isBridge
            S d (dart_isBridge_of_isTree hT d)).symm

      have htail :
          S.faceOfDart d.symm = S.faceOfDart r := by
        apply ih
        · simp [d]
        · exact hr

      exact hqd.trans (hreverse.trans htail)

/-- The face permutation of every finite tree rotation has a single orbit. -/
theorem treeContour_all_sameCycle
    [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree)
    (S : RotationSystem T) :
    ∀ q r : T.Dart,
      S.facePerm.SameCycle q r := by
  intro q r

  obtain ⟨p⟩ :=
    hT.preconnected q.fst r.fst

  have hFace :
      S.faceOfDart q = S.faceOfDart r := by
    exact
      faceOfDart_eq_of_walk_of_isTree
        hT S p q rfl r rfl

  exact Quotient.exact hFace

end TreeContour

/-! ### A deletion chain preserves every surviving local successor -/

namespace OneEdgeRotation

variable {V : Type u}

/-- Regard a dart of a spanning subgraph as a dart of the ambient graph. -/
def liftDartOfLE
    {G K : SimpleGraph V}
    (hKG : K ≤ G)
    (q : K.Dart) : G.Dart :=
  ⟨q.toProd, hKG q.adj⟩

@[simp]
theorem liftDartOfLE_toProd
    {G K : SimpleGraph V}
    (hKG : K ≤ G)
    (q : K.Dart) :
    (liftDartOfLE hKG q).toProd = q.toProd :=
  rfl

@[simp]
theorem liftDartOfLE_fst
    {G K : SimpleGraph V}
    (hKG : K ≤ G)
    (q : K.Dart) :
    (liftDartOfLE hKG q).fst = q.fst :=
  rfl

@[simp]
theorem liftDartOfLE_snd
    {G K : SimpleGraph V}
    (hKG : K ≤ G)
    (q : K.Dart) :
    (liftDartOfLE hKG q).snd = q.snd :=
  rfl

@[simp]
theorem liftDartOfLE_symm
    {G K : SimpleGraph V}
    (hKG : K ≤ G)
    (q : K.Dart) :
    liftDartOfLE hKG q.symm =
      (liftDartOfLE hKG q).symm := by
  apply SimpleGraph.Dart.toProd_injective
  rfl

/-- If two final darts survive an entire canonical deletion chain and were
successive in the source rotation, they remain successive in the final
rotation. -/
theorem RotationDeletionReach.rotation_apply_of_source_apply
    [Fintype V] [DecidableEq V]
    {G K : SimpleGraph V}
    {R : RotationSystem G}
    {S : RotationSystem K}
    (hReach : RotationDeletionReach G R K S)
    (q r : K.Dart)
    (hSource :
      R.rotation
          (liftDartOfLE hReach.target_le_source q) =
        liftDartOfLE hReach.target_le_source r) :
    S.rotation q = r := by
  induction hReach with
  | refl _ =>
      apply SimpleGraph.Dart.toProd_injective

      simpa [liftDartOfLE] using
        congrArg SimpleGraph.Dart.toProd hSource

  | @delete H R₀ S₀ instH hPrev d ih =>
      let E :=
        deleteDartEdgeDartEquiv H d

      let qOld : H.Dart :=
        (E q).1

      let rOld : H.Dart :=
        (E r).1

      /-
      Lifting a surviving new dart directly to the original source graph is
      equal to first viewing it as an old dart and then lifting along hPrev.
      -/
      have hqLift :
          liftDartOfLE
              (RotationDeletionReach.delete hPrev d).target_le_source
              q =
            liftDartOfLE
              hPrev.target_le_source
              qOld := by
        apply SimpleGraph.Dart.toProd_injective
        rfl

      have hrLift :
          liftDartOfLE
              (RotationDeletionReach.delete hPrev d).target_le_source
              r =
            liftDartOfLE
              hPrev.target_le_source
              rOld := by
        apply SimpleGraph.Dart.toProd_injective
        rfl

      have hSourceOld :
          R₀.rotation
              (liftDartOfLE
                hPrev.target_le_source
                qOld) =
            liftDartOfLE
              hPrev.target_le_source
              rOld := by
        rw [← hqLift, ← hrLift]
        exact hSource

      have hOldRotation :
          S₀.rotation qOld = rOld :=
        ih qOld rOld hSourceOld

      apply E.injective

      change
        deleteDartEdgeDartEquiv H d
            (deletedRotationPerm S₀ d q) =
          deleteDartEdgeDartEquiv H d r

      rw [
        deleteDartEdgeDartEquiv_deletedRotationPerm
          S₀ d q
      ]

      apply Subtype.ext

      rw [
        eraseDartPairPerm_rotation_apply_val
          S₀ d (E q)
      ]

      have hrNeD :
          rOld ≠ d := by
        dsimp [rOld]
        exact (E r).2.1

      have hrNeSymm :
          rOld ≠ d.symm := by
        dsimp [rOld]
        exact (E r).2.2

      change
        (if S₀.rotation qOld = d then
            S₀.rotation d
          else if S₀.rotation qOld = d.symm then
            S₀.rotation d.symm
          else
            S₀.rotation qOld) =
          rOld

      rw [hOldRotation]
      simp only [if_neg hrNeD, if_neg hrNeSymm]

end OneEdgeRotation

/-! ### Port placement in the preferred tree -/

namespace CyclicFiveNeighbors

variable {W : Type u}

/-- Opening the two chords gives one orbit. After the first splice the two other
ports must lie on the specified arcs. -/
def InterlacedPreferredTreePortPlacementPrinciple : Prop :=
  ∀ {W : Type u}
      [Fintype W] [DecidableEq W]
      {H : SimpleGraph W} [DecidableRel H.Adj]
      (R : RotationSystem H)
      (x : W)
      (hdeg : H.degree x = 5)
      (P : InterlacedHostPathPairData
        (cyclicFiveNeighborsOfDegreeEqFive R x hdeg))
      (E :
        InterlacedHostPathPairData.InterlacedHostPathPreferredTreeData
          R x hdeg P),
    let D : InterlacedHostPathTwoChordTreeData R x hdeg P :=
      E.treeData
    (∀ q r : D.targetGraph.Dart,
        D.openedFacePerm.SameCycle q r) ∧
      (Equiv.swap D.spokeZeroDart D.spokeZeroDart.symm *
          D.openedFacePerm).SameCycle
        D.spokeZeroDart D.spokeOneDart ∧
      (Equiv.swap D.spokeZeroDart D.spokeZeroDart.symm *
          D.openedFacePerm).SameCycle
        D.spokeZeroDart.symm D.spokeOneDart.symm

/-- The preferred-tree port-placement theorem supplies the opened
contour orbit principle. -/
theorem openedContourOrbit_of_preferredTreePortPlacement
    (hPlacement :
      InterlacedPreferredTreePortPlacementPrinciple.{u}) :
    InterlacedHostPathOpenedContourOrbitPrinciple.{u} := by
  intro W instFW instDW H instAdj R x hdeg P hconn

  obtain ⟨E⟩ :=
    InterlacedHostPathPairData.interlacedHostPathPreferredTree_unconditional
      R x hdeg P hconn

  refine ⟨E.treeData, ?_⟩

  exact (hPlacement R x hdeg P E).1

/-- Port placement in the preferred tree yields a single face orbit. -/
theorem interlacedHostPathTwoChordSingleFaceOrbit_of_preferredTreePortPlacement
    (hPlacement :
      InterlacedPreferredTreePortPlacementPrinciple.{u}) :
    InterlacedHostPathTwoChordSingleFaceOrbitPrinciple.{u} := by
  intro W instFW instDW H instAdj R x hdeg P hconn

  obtain ⟨E⟩ :=
    InterlacedHostPathPairData.interlacedHostPathPreferredTree_unconditional
      R x hdeg P hconn

  classical

  let D := E.treeData
  have hAll := hPlacement R x hdeg P E

  refine ⟨D, ?_⟩

  classical

  let F :
      OneEdgeRotation.PermDoubleSplice.InterlacedDoubleSpliceFactorization
        D.targetRotation.facePerm :=
    { base := D.openedFacePerm
      a := D.spokeZeroDart
      b := D.spokeZeroDart.symm
      c := D.spokeOneDart
      d := D.spokeOneDart.symm
      a_ne_b := D.spokeZeroDart_ne_symm
      a_ne_c := D.spokeZeroDart_ne_spokeOneDart
      b_ne_d := D.spokeZeroDart_symm_ne_spokeOneDart_symm
      base_all_sameCycle := hAll.1
      left_arc := hAll.2.1
      right_arc := hAll.2.2
      target_eq :=
        D.targetFacePerm_eq_doubleSplice_openedFacePerm }

  letI : DecidableRel D.targetGraph.Adj := Classical.decRel _
  letI : Fintype D.targetGraph.Dart := Fintype.ofFinite _

  exact F.target_all_sameCycle

end CyclicFiveNeighbors

/-! ### Reduction to port placement -/

/-- Port placement in the preferred tree suffices for five-colorability. -/
theorem componentwisePlane_fiveColorable_of_preferredTreePortPlacement
    (hPlacement :
      CyclicFiveNeighbors.InterlacedPreferredTreePortPlacementPrinciple.{u})
    {V : Type u}
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : ComponentwisePlane G) :
    FiveColorable G :=
  componentwisePlane_fiveColorable_of_singleFaceOrbit
    (CyclicFiveNeighbors.interlacedHostPathTwoChordSingleFaceOrbit_of_preferredTreePortPlacement
      hPlacement)
    hG

end FiveColor
end GraphFormalization
/-!
## Order of the four ports

Compare each face step after deletion with its image in the opened permutation.
Applying the comparison twice identifies the surviving contour and preserves the
relative order at the center.
-/

namespace GraphFormalization

universe u

open SimpleGraph

namespace FiveColor

/-! ### Generic cross-erasure algebra -/

namespace OneEdgeRotation
namespace PermPortOpening

variable {α : Type u}

/-- The old-dart value of one face step after cross-erasing the two orientations
`a` and `b` of an edge. -/
def crossEraseStep
    [DecidableEq α]
    (p : Equiv.Perm α)
    (a b x : α) : α :=
  if p x = a then p b
  else if p x = b then p a
  else p x

/-- A cross-erased step is contained in the orbit of the opened permutation.
The two erased ports themselves are traversed when the old successor is one of
those ports. -/
@[deprecated_arg hx _hx (since := "2026-12-07")]
theorem openedPair_sameCycle_crossEraseStep
    [Fintype α] [DecidableEq α]
    (p : Equiv.Perm α)
    (a b x y : α)
    (hab : a ≠ b)
    (_hx : x ≠ a ∧ x ≠ b)
    (hy : y ≠ a ∧ y ≠ b)
    (hxy : crossEraseStep p a b x = y) :
    (Equiv.swap a b * p).SameCycle x y := by
  let q : Equiv.Perm α := Equiv.swap a b * p

  by_cases hpa : p x = a
  · have hqx : q x = b := by
      simp [q, Equiv.Perm.mul_apply, hpa]

    have hpy : p b = y := by
      simpa [crossEraseStep, hpa] using hxy

    have hqb : q b = y := by
      calc
        q b = Equiv.swap a b (p b) := rfl
        _ = Equiv.swap a b y := by rw [hpy]
        _ = y := Equiv.swap_apply_of_ne_of_ne hy.1 hy.2

    apply PermCrossSplice.sameCycle_of_nat_pow_eq q (n := 2)
    calc
      (q ^ 2) x = q (q x) := by
        simp [pow_two, Equiv.Perm.mul_apply]
      _ = q b := by rw [hqx]
      _ = y := hqb

  · by_cases hpb : p x = b
    · have hqx : q x = a := by
        simp [q, Equiv.Perm.mul_apply, hpb]

      have hpy : p a = y := by
        simpa [crossEraseStep, hpa, hpb, hab.symm] using hxy

      have hqa : q a = y := by
        calc
          q a = Equiv.swap a b (p a) := rfl
          _ = Equiv.swap a b y := by rw [hpy]
          _ = y := Equiv.swap_apply_of_ne_of_ne hy.1 hy.2

      apply PermCrossSplice.sameCycle_of_nat_pow_eq q (n := 2)
      calc
        (q ^ 2) x = q (q x) := by
          simp [pow_two, Equiv.Perm.mul_apply]
        _ = q a := by rw [hqx]
        _ = y := hqa

    · have hpy : p x = y := by
        simpa [crossEraseStep, hpa, hpb] using hxy

      apply PermCrossSplice.sameCycle_of_nat_pow_eq q (n := 1)
      calc
        (q ^ 1) x = q x := by simp
        _ = Equiv.swap a b (p x) := rfl
        _ = Equiv.swap a b y := by rw [hpy]
        _ = y := Equiv.swap_apply_of_ne_of_ne hy.1 hy.2

/-- Cross-erasure commutes with a second output swap whose two points are
separate from the erased pair. -/
@[deprecated_arg hab _hab (since := "2026-12-07")]
theorem crossEraseStep_swap_left
    [DecidableEq α]
    (p : Equiv.Perm α)
    (a b c d x : α)
    (_hab : a ≠ b)
    (hca : c ≠ a)
    (hda : d ≠ a)
    (hcb : c ≠ b)
    (hdb : d ≠ b) :
    crossEraseStep (Equiv.swap c d * p) a b x =
      Equiv.swap c d (crossEraseStep p a b x) := by
  let s : Equiv.Perm α := Equiv.swap c d
  let t : Equiv.Perm α := s * p

  have hsa : s a = a := Equiv.swap_apply_of_ne_of_ne hca.symm hda.symm

  have hsb : s b = b := Equiv.swap_apply_of_ne_of_ne hcb.symm hdb.symm

  by_cases hpa : p x = a
  · have htxa : t x = a := by
      change s (p x) = a
      rw [hpa, hsa]

    rw [crossEraseStep, if_pos htxa]
    rw [crossEraseStep, if_pos hpa]
    rfl

  · by_cases hpb : p x = b
    · have htxa : t x ≠ a := by
        intro h
        apply hpa
        apply s.injective
        calc
          s (p x) = t x := rfl
          _ = a := h
          _ = s a := hsa.symm

      have htxb : t x = b := by
        change s (p x) = b
        rw [hpb, hsb]

      rw [crossEraseStep, if_neg htxa, if_pos htxb]
      rw [crossEraseStep, if_neg hpa, if_pos hpb]
      rfl

    · have htxa : t x ≠ a := by
        intro h
        apply hpa
        apply s.injective
        calc
          s (p x) = t x := rfl
          _ = a := h
          _ = s a := hsa.symm

      have htxb : t x ≠ b := by
        intro h
        apply hpb
        apply s.injective
        calc
          s (p x) = t x := rfl
          _ = b := h
          _ = s b := hsb.symm

      rw [crossEraseStep, if_neg htxa, if_neg htxb]
      rw [crossEraseStep, if_neg hpa, if_neg hpb]
      rfl

/-- If every step of a permutation on `β` maps into a single `p`-orbit step,
then every `q`-cycle maps into a `p`-cycle. -/
theorem sameCycle_map_of_step_sameCycle
    {β : Type*}
    [Finite β]
    (p : Equiv.Perm α)
    (q : Equiv.Perm β)
    (f : β → α)
    (hstep : ∀ z : β, p.SameCycle (f z) (f (q z)))
    {x y : β}
    (hxy : q.SameCycle x y) :
    p.SameCycle (f x) (f y) := by
  obtain ⟨n, hn⟩ := hxy.exists_nat_pow_eq

  have hpow :
      ∀ (m : ℕ) (z : β),
        p.SameCycle (f z) (f ((q ^ m) z)) := by
    intro m
    induction m with
    | zero =>
        intro z
        simpa using Equiv.Perm.SameCycle.refl p (f z)

    | succ m ih =>
        intro z
        have h₁ := ih z
        have h₂ := hstep ((q ^ m) z)
        have ht := h₁.trans h₂
        simpa [pow_succ', Equiv.Perm.mul_apply] using ht

  have h := hpow n x
  rw [hn] at h
  exact h

/-- The exact one-edge deletion formula is a special case of the generic
cross-erasure step, hence every new face step is contained in the opened old
permutation orbit. -/
theorem openedPair_sameCycle_deletedFaceStep
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (q : (G.deleteEdges ({d.edge} : Set (Sym2 V))).Dart) :
    (Equiv.swap d d.symm * R.facePerm).SameCycle
      (deleteDartEdgeDartEquiv G d q).1
      (deleteDartEdgeDartEquiv G d
        ((rotationSystemAfterDartDeletion R d).facePerm q)).1 := by
  classical

  let E := deleteDartEdgeDartEquiv G d
  let x : G.Dart := (E q).1
  let y : G.Dart :=
    (E ((rotationSystemAfterDartDeletion R d).facePerm q)).1

  have hx : x ≠ d ∧ x ≠ d.symm := (E q).2
  have hy : y ≠ d ∧ y ≠ d.symm :=
    (E ((rotationSystemAfterDartDeletion R d).facePerm q)).2

  have hcross : crossEraseStep R.facePerm d d.symm x = y := by
    simpa [crossEraseStep, E, x, y] using
      (deletedFacePerm_host_apply R d q).symm

  exact
    openedPair_sameCycle_crossEraseStep
      R.facePerm d d.symm x y d.symm_ne.symm hx hy hcross

end PermPortOpening
end OneEdgeRotation

/-! ### Deleting the two distinguished chords -/

namespace CyclicFiveNeighbors
namespace InterlacedHostPathTwoChordTreeData

variable
    {W : Type u}
    [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {R : RotationSystem H}
    {x : W}
    {hdeg : H.degree x = 5}
    {P : InterlacedHostPathPairData
      (cyclicFiveNeighborsOfDegreeEqFive R x hdeg)}

private noncomputable abbrev O46
    (_D : InterlacedHostPathTwoChordTreeData R x hdeg P) :
    CyclicFiveNeighbors R x :=
  cyclicFiveNeighborsOfDegreeEqFive R x hdeg

@[simp]
theorem spokeZeroDart_edge
    (D : InterlacedHostPathTwoChordTreeData R x hdeg P) :
    D.spokeZeroDart.edge =
      s(x, ((O46 D).order 0).1) :=
  rfl

@[simp]
theorem spokeOneDart_edge
    (D : InterlacedHostPathTwoChordTreeData R x hdeg P) :
    D.spokeOneDart.edge =
      s(x, ((O46 D).order 1).1) :=
  rfl

/-- The two distinguished chord edges are different. -/
theorem spokeOneDart_edge_ne_spokeZeroDart_edge
    (D : InterlacedHostPathTwoChordTreeData R x hdeg P) :
    D.spokeOneDart.edge ≠ D.spokeZeroDart.edge := by
  simpa [O46] using
    (centerSpoke_edge_ne_of_ne
      (cyclicFiveNeighborsOfDegreeEqFive R x hdeg)
      (i := 1) (j := 0) (by decide))

/-- The forward position-`0` port differs from the reverse position-`1` port. -/
theorem spokeZeroDart_ne_spokeOneDart_symm
    (D : InterlacedHostPathTwoChordTreeData R x hdeg P) :
    D.spokeZeroDart ≠ D.spokeOneDart.symm := by
  intro h
  have hfst := congrArg
    (fun q : D.targetGraph.Dart => q.fst) h
  change x = ((O46 D).order 1).1 at hfst
  exact ((O46 D).order 1).2.ne hfst

/-- The reverse position-`0` port differs from the forward position-`1` port. -/
theorem spokeZeroDart_symm_ne_spokeOneDart
    (D : InterlacedHostPathTwoChordTreeData R x hdeg P) :
    D.spokeZeroDart.symm ≠ D.spokeOneDart := by
  intro h
  have hfst := congrArg
    (fun q : D.targetGraph.Dart => q.fst) h
  change ((O46 D).order 0).1 = x at hfst
  exact ((O46 D).order 0).2.ne' hfst

/-- The graph after removing the position-`0` chord. -/
noncomputable abbrev afterZeroGraph
    (D : InterlacedHostPathTwoChordTreeData R x hdeg P) :
    SimpleGraph W :=
  D.targetGraph.deleteEdges ({D.spokeZeroDart.edge} : Set (Sym2 W))

/-- The position-`1` dart survives the first deletion. -/
noncomputable def spokeOneAfterZero
    (D : InterlacedHostPathTwoChordTreeData R x hdeg P) :
    D.afterZeroGraph.Dart := by
  classical
  refine ⟨D.spokeOneDart.toProd, ?_⟩
  rw [SimpleGraph.deleteEdges_adj]
  refine ⟨D.spokeOneDart.adj, ?_⟩
  simp only [Set.mem_singleton_iff]
  exact D.spokeOneDart_edge_ne_spokeZeroDart_edge

@[simp]
theorem spokeOneAfterZero_toProd
    (D : InterlacedHostPathTwoChordTreeData R x hdeg P) :
    D.spokeOneAfterZero.toProd = D.spokeOneDart.toProd :=
  rfl

@[simp]
theorem spokeOneAfterZero_edge
    (D : InterlacedHostPathTwoChordTreeData R x hdeg P) :
    D.spokeOneAfterZero.edge = D.spokeOneDart.edge :=
  rfl

/-- The inherited rotation after deleting the first chord. -/
noncomputable def afterZeroRotation
    (D : InterlacedHostPathTwoChordTreeData R x hdeg P) :
    RotationSystem D.afterZeroGraph := by
  classical
  letI : DecidableRel D.targetGraph.Adj := Classical.decRel _
  exact
    OneEdgeRotation.rotationSystemAfterDartDeletion
      D.targetRotation D.spokeZeroDart

/-- Delete the second chord as well. -/
noncomputable abbrev afterBothGraph
    (D : InterlacedHostPathTwoChordTreeData R x hdeg P) :
    SimpleGraph W :=
  D.afterZeroGraph.deleteEdges
    ({D.spokeOneAfterZero.edge} : Set (Sym2 W))

/-- The inherited rotation after both chord deletions. -/
noncomputable def afterBothRotation
    (D : InterlacedHostPathTwoChordTreeData R x hdeg P) :
    RotationSystem D.afterBothGraph := by
  classical
  letI : DecidableRel D.targetGraph.Adj := Classical.decRel _
  letI : DecidableRel D.afterZeroGraph.Adj := inferInstance
  exact
    OneEdgeRotation.rotationSystemAfterDartDeletion
      D.afterZeroRotation D.spokeOneAfterZero

/-- Concrete equivalence for the first deletion. -/
noncomputable def zeroDeletionEquiv
    (D : InterlacedHostPathTwoChordTreeData R x hdeg P) :
    D.afterZeroGraph.Dart ≃
      OneEdgeRotation.SurvivingDartPair D.spokeZeroDart :=
  OneEdgeRotation.deleteDartEdgeDartEquiv
    D.targetGraph D.spokeZeroDart

/-- Concrete equivalence for the second deletion. -/
noncomputable def oneDeletionEquiv
    (D : InterlacedHostPathTwoChordTreeData R x hdeg P) :
    D.afterBothGraph.Dart ≃
      OneEdgeRotation.SurvivingDartPair D.spokeOneAfterZero :=
  OneEdgeRotation.deleteDartEdgeDartEquiv
    D.afterZeroGraph D.spokeOneAfterZero

@[simp]
theorem zeroDeletionEquiv_spokeOneAfterZero_val
    (D : InterlacedHostPathTwoChordTreeData R x hdeg P) :
    (D.zeroDeletionEquiv D.spokeOneAfterZero).1 = D.spokeOneDart := by
  apply SimpleGraph.Dart.toProd_injective
  rfl

@[simp]
theorem zeroDeletionEquiv_spokeOneAfterZero_symm_val
    (D : InterlacedHostPathTwoChordTreeData R x hdeg P) :
    (D.zeroDeletionEquiv D.spokeOneAfterZero.symm).1 =
      D.spokeOneDart.symm := by
  simpa using
    (OneEdgeRotation.deleteDartEdgeDartEquiv_symm_val
      D.spokeZeroDart D.spokeOneAfterZero)

/-- Opening the second chord in the once-deleted graph. -/
noncomputable def openedAfterZeroPerm
    (D : InterlacedHostPathTwoChordTreeData R x hdeg P) :
    Equiv.Perm D.afterZeroGraph.Dart :=
  Equiv.swap D.spokeOneAfterZero D.spokeOneAfterZero.symm *
    D.afterZeroRotation.facePerm

/-- After both deletions the graph is exactly the selected spanning tree. -/
theorem afterBothGraph_eq_spanningTree
    (D : InterlacedHostPathTwoChordTreeData R x hdeg P) :
    D.afterBothGraph = D.spanningTree := by
  classical

  let O :=
    cyclicFiveNeighborsOfDegreeEqFive R x hdeg

  have h0not :
      s(x, (O.order 0).1) ∉ D.spanningTree.edgeSet := by
    simpa [SimpleGraph.mem_edgeSet] using
      D.spoke0_not_mem

  have h1not :
      s(x, (O.order 1).1) ∉ D.spanningTree.edgeSet := by
    simpa [SimpleGraph.mem_edgeSet] using
      D.spoke1_not_mem

  have hx0 :
      x ≠ (O.order 0).1 :=
    (O.order 0).2.ne

  have hx1 :
      x ≠ (O.order 1).1 :=
    (O.order 1).2.ne

  have hZeroEdge :
      D.spokeZeroDart.edge =
        s(x, (O.order 0).1) := by
    simp [O46, O]

  have hOneEdge :
      D.spokeOneAfterZero.edge =
        s(x, (O.order 1).1) := by
    calc
      D.spokeOneAfterZero.edge =
          D.spokeOneDart.edge :=
        D.spokeOneAfterZero_edge
      _ = s(x, (O.order 1).1) := by
        simp [O46, O]

  apply SimpleGraph.edgeSet_injective
  ext e

  simp [
    afterBothGraph,
    afterZeroGraph,
    InterlacedHostPathTwoChordTreeData.targetGraph,
    twoChordExtension
  ]

  constructor

  · intro he

    rcases he with hFirst | hOneChord

    · rcases hFirst with hTree | hZeroChord

      · exact hTree.1

      · exfalso

        apply hZeroChord.2.2

        have heZero :
            e = s(x, (O.order 0).1) := by
          simpa [O] using hZeroChord.1.1

        exact heZero.trans hZeroEdge.symm

    · exfalso

      apply hOneChord.2.1

      have heOne :
          e = s(x, (O.order 1).1) := by
        simpa [O] using hOneChord.1.1

      exact heOne.trans hOneEdge.symm

  · intro heTree

    have heNeZero :
        e ≠ D.spokeZeroDart.edge := by
      intro heq

      apply h0not

      have hmem :
          D.spokeZeroDart.edge ∈
            D.spanningTree.edgeSet := by
        simpa [heq] using heTree

      simpa [hZeroEdge] using hmem

    have heNeOne :
        e ≠ D.spokeOneAfterZero.edge := by
      intro heq

      apply h1not

      have hmem :
          D.spokeOneAfterZero.edge ∈
            D.spanningTree.edgeSet := by
        simpa [heq] using heTree

      simpa [hOneEdge] using hmem

    exact
      Or.inl
        (Or.inl
          ⟨heTree, heNeOne, heNeZero⟩)

/-- The twice-deleted target is a tree. -/
theorem afterBothGraph_isTree
    (D : InterlacedHostPathTwoChordTreeData R x hdeg P) :
    D.afterBothGraph.IsTree := by
  rw [D.afterBothGraph_eq_spanningTree]
  exact D.spanningTree_isTree

/-- Map a twice-surviving dart all the way back to the original target dart. -/
noncomputable def afterBothDartToTarget
    (D : InterlacedHostPathTwoChordTreeData R x hdeg P)
    (q : D.afterBothGraph.Dart) :
    D.targetGraph.Dart :=
  (D.zeroDeletionEquiv (D.oneDeletionEquiv q).1).1

@[simp]
theorem afterBothDartToTarget_toProd
    (D : InterlacedHostPathTwoChordTreeData R x hdeg P)
    (q : D.afterBothGraph.Dart) :
    (D.afterBothDartToTarget q).toProd = q.toProd :=
  rfl

/-- A second-deletion face step lies inside one orbit of the once-opened
permutation. -/
theorem openedAfterZero_sameCycle_of_afterBothFaceStep
    (D : InterlacedHostPathTwoChordTreeData R x hdeg P)
    (q : D.afterBothGraph.Dart) :
    D.openedAfterZeroPerm.SameCycle
      (D.oneDeletionEquiv q).1
      (D.oneDeletionEquiv (D.afterBothRotation.facePerm q)).1 := by
  classical
  letI : DecidableRel D.targetGraph.Adj := Classical.decRel _
  letI : DecidableRel D.afterZeroGraph.Adj := inferInstance

  simpa [openedAfterZeroPerm, afterBothRotation,
    oneDeletionEquiv] using
    (OneEdgeRotation.PermPortOpening.openedPair_sameCycle_deletedFaceStep
      D.afterZeroRotation D.spokeOneAfterZero q)

/-- Mapping the once-opened permutation through the first deletion equivalence
is the same as applying the position-`1` output swap in the target dart type. -/
theorem zeroDeletionEquiv_openedAfterZero_apply_val
    (D : InterlacedHostPathTwoChordTreeData R x hdeg P)
    (q : D.afterZeroGraph.Dart) :
    (D.zeroDeletionEquiv (D.openedAfterZeroPerm q)).1 =
      Equiv.swap D.spokeOneDart D.spokeOneDart.symm
        (D.zeroDeletionEquiv
          (D.afterZeroRotation.facePerm q)).1 := by
  classical

  let y : D.afterZeroGraph.Dart :=
    D.afterZeroRotation.facePerm q

  change
    (D.zeroDeletionEquiv
        ((Equiv.swap D.spokeOneAfterZero
            D.spokeOneAfterZero.symm) y)).1 =
      Equiv.swap D.spokeOneDart D.spokeOneDart.symm
        (D.zeroDeletionEquiv y).1

  by_cases hy : y = D.spokeOneAfterZero

  · rw [hy]
    simp

  · by_cases hys : y = D.spokeOneAfterZero.symm

    · rw [hys]
      simp

    · have hyTarget :
          (D.zeroDeletionEquiv y).1 ≠
            D.spokeOneDart := by
        intro h

        apply hy
        apply D.zeroDeletionEquiv.injective
        apply Subtype.ext
        exact h

      have hyTargetSymm :
          (D.zeroDeletionEquiv y).1 ≠
            D.spokeOneDart.symm := by
        intro h

        apply hys
        apply D.zeroDeletionEquiv.injective
        apply Subtype.ext
        exact h

      rw [
        Equiv.swap_apply_of_ne_of_ne
          hy hys
      ]

      rw [
        Equiv.swap_apply_of_ne_of_ne
          hyTarget hyTargetSymm
      ]

/-- The first deletion formula, written as the generic cross-erasure value. -/
theorem zeroDeletionEquiv_afterZeroFace_eq_crossEraseStep
    (D : InterlacedHostPathTwoChordTreeData R x hdeg P)
    (q : D.afterZeroGraph.Dart) :
    (D.zeroDeletionEquiv (D.afterZeroRotation.facePerm q)).1 =
      OneEdgeRotation.PermPortOpening.crossEraseStep
        D.targetRotation.facePerm
        D.spokeZeroDart D.spokeZeroDart.symm
        (D.zeroDeletionEquiv q).1 := by
  classical
  letI : DecidableRel D.targetGraph.Adj := Classical.decRel _

  simpa [afterZeroRotation, zeroDeletionEquiv,
    OneEdgeRotation.PermPortOpening.crossEraseStep] using
    (OneEdgeRotation.deletedFacePerm_host_apply
      D.targetRotation D.spokeZeroDart q)

/-- Every once-opened face step maps into one orbit of the fully opened target
permutation. -/
theorem openedAfterZero_step_maps_to_openedFacePerm
    (D : InterlacedHostPathTwoChordTreeData R x hdeg P)
    (q : D.afterZeroGraph.Dart) :
    D.openedFacePerm.SameCycle
      (D.zeroDeletionEquiv q).1
      (D.zeroDeletionEquiv (D.openedAfterZeroPerm q)).1 := by
  classical

  let a := D.spokeZeroDart
  let b := D.spokeZeroDart.symm
  let c := D.spokeOneDart
  let d := D.spokeOneDart.symm
  let p := D.targetRotation.facePerm
  let t : Equiv.Perm D.targetGraph.Dart := Equiv.swap c d * p
  let X : D.targetGraph.Dart := (D.zeroDeletionEquiv q).1
  let Y : D.targetGraph.Dart :=
    (D.zeroDeletionEquiv (D.openedAfterZeroPerm q)).1

  have hX : X ≠ a ∧ X ≠ b := (D.zeroDeletionEquiv q).2
  have hY : Y ≠ a ∧ Y ≠ b :=
    (D.zeroDeletionEquiv (D.openedAfterZeroPerm q)).2

  have hca : c ≠ a := D.spokeZeroDart_ne_spokeOneDart.symm
  have hda : d ≠ a := D.spokeZeroDart_ne_spokeOneDart_symm.symm
  have hcb : c ≠ b := D.spokeZeroDart_symm_ne_spokeOneDart.symm
  have hdb : d ≠ b := D.spokeZeroDart_symm_ne_spokeOneDart_symm.symm

  have hcross :
      OneEdgeRotation.PermPortOpening.crossEraseStep
          t a b X = Y := by
    calc
      OneEdgeRotation.PermPortOpening.crossEraseStep t a b X =
          Equiv.swap c d
            (OneEdgeRotation.PermPortOpening.crossEraseStep
              p a b X) := by
        exact
          OneEdgeRotation.PermPortOpening.crossEraseStep_swap_left
            p a b c d X D.spokeZeroDart_ne_symm
            hca hda hcb hdb

      _ = Equiv.swap c d
            (D.zeroDeletionEquiv
              (D.afterZeroRotation.facePerm q)).1 := by
        rw [D.zeroDeletionEquiv_afterZeroFace_eq_crossEraseStep q]

      _ = Y := by
        exact
          (D.zeroDeletionEquiv_openedAfterZero_apply_val q).symm

  have hCycle :=
    OneEdgeRotation.PermPortOpening.openedPair_sameCycle_crossEraseStep
      t a b X Y D.spokeZeroDart_ne_symm hX hY hcross

  simpa [InterlacedHostPathTwoChordTreeData.openedFacePerm,
    a, b, c, d, p, t, X, Y] using hCycle

/-- A whole cycle of the once-opened permutation maps into one fully opened
orbit. -/
theorem openedAfterZero_sameCycle_maps_to_openedFacePerm
    (D : InterlacedHostPathTwoChordTreeData R x hdeg P)
    {q r : D.afterZeroGraph.Dart}
    (hqr : D.openedAfterZeroPerm.SameCycle q r) :
    D.openedFacePerm.SameCycle
      (D.zeroDeletionEquiv q).1
      (D.zeroDeletionEquiv r).1 := by
  classical

  exact
    OneEdgeRotation.PermPortOpening.sameCycle_map_of_step_sameCycle
      D.openedFacePerm D.openedAfterZeroPerm
      (fun z : D.afterZeroGraph.Dart =>
        (D.zeroDeletionEquiv z).1)
      D.openedAfterZero_step_maps_to_openedFacePerm
      hqr

/-- A face cycle of the twice-deleted tree maps into one fully opened target
orbit. -/
theorem afterBoth_sameCycle_maps_to_openedFacePerm
    (D : InterlacedHostPathTwoChordTreeData R x hdeg P)
    {q r : D.afterBothGraph.Dart}
    (hqr : D.afterBothRotation.facePerm.SameCycle q r) :
    D.openedFacePerm.SameCycle
      (D.afterBothDartToTarget q)
      (D.afterBothDartToTarget r) := by
  classical

  have hOnce :
      D.openedAfterZeroPerm.SameCycle
        (D.oneDeletionEquiv q).1
        (D.oneDeletionEquiv r).1 := by
    exact
      OneEdgeRotation.PermPortOpening.sameCycle_map_of_step_sameCycle
        D.openedAfterZeroPerm D.afterBothRotation.facePerm
        (fun z : D.afterBothGraph.Dart =>
          (D.oneDeletionEquiv z).1)
        D.openedAfterZero_sameCycle_of_afterBothFaceStep
        hqr

  exact D.openedAfterZero_sameCycle_maps_to_openedFacePerm hOnce

/-- All twice-surviving darts lie in one fully opened orbit because the final
rotation is a rotation of a tree. -/
theorem afterBothDarts_all_sameCycle_openedFacePerm
    (D : InterlacedHostPathTwoChordTreeData R x hdeg P) :
    ∀ q r : D.afterBothGraph.Dart,
      D.openedFacePerm.SameCycle
        (D.afterBothDartToTarget q)
        (D.afterBothDartToTarget r) := by
  classical
  intro q r

  letI : DecidableRel D.targetGraph.Adj := Classical.decRel _
  letI : DecidableRel D.afterZeroGraph.Adj := inferInstance
  letI : DecidableRel D.afterBothGraph.Adj := inferInstance

  have hTreeCycle :
      D.afterBothRotation.facePerm.SameCycle q r :=
    TreeContour.treeContour_all_sameCycle
      D.afterBothGraph_isTree D.afterBothRotation q r

  exact D.afterBoth_sameCycle_maps_to_openedFacePerm hTreeCycle

end InterlacedHostPathTwoChordTreeData

/-! ### The preferred spine inside the selected tree -/

namespace InterlacedHostPathPairData
namespace InterlacedHostPathPreferredTreeData

variable
    {W : Type u}
    [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {R : RotationSystem H}
    {x : W}
    {hdeg : H.degree x = 5}
    {P : InterlacedHostPathPairData
      (cyclicFiveNeighborsOfDegreeEqFive R x hdeg)}

private noncomputable abbrev O46p
    (_E : InterlacedHostPathPreferredTreeData R x hdeg P) :
    CyclicFiveNeighbors R x :=
  cyclicFiveNeighborsOfDegreeEqFive R x hdeg

/-- The opened ribbon spine transferred to the selected spanning tree. -/
noncomputable def openedSpineWalkInTree
    (E : InterlacedHostPathPreferredTreeData R x hdeg P) :
    E.treeData.spanningTree.Walk
      ((O46p E).order 0).1
      ((O46p E).order 1).1 := by
  classical
  let O := cyclicFiveNeighborsOfDegreeEqFive R x hdeg
  let w := P.openedRibbonSpineWalk O

  exact w.transfer E.treeData.spanningTree (by
    intro e he
    induction e using Sym2.inductionOn with
    | _ a b =>
        apply E.openedSpine_le
        change w.toSubgraph.Adj a b
        rw [SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges]
        exact he)

/-- A walk between distinct endpoints has an outgoing dart at its start. -/
theorem exists_dart_fst_of_walk_of_ne
    {W : Type u} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W}
    {a b : W}
    (w : T.Walk a b)
    (hab : a ≠ b) :
    ∃ q : T.Dart, q.fst = a := by
  induction w with
  | nil =>
      exact (hab rfl).elim

  | @cons a c b hac p ih =>
      exact ⟨⟨(a, c), hac⟩, rfl⟩

/-- There is a selected tree dart leaving cyclic position `0`. -/
theorem exists_treeDart_fst_zero
    (E : InterlacedHostPathPreferredTreeData R x hdeg P) :
    ∃ q : E.treeData.spanningTree.Dart,
      q.fst = ((O46p E).order 0).1 := by
  let w := E.openedSpineWalkInTree

  have hne :
      ((O46p E).order 0).1 ≠
        ((O46p E).order 1).1 := by
    exact
      order_val_ne_of_ne
        (O46p E)
        (i := 0)
        (j := 1)
        (by decide)

  exact exists_dart_fst_of_walk_of_ne w hne

/-- There is a selected tree dart leaving cyclic position `1`. -/
theorem exists_treeDart_fst_one
    (E : InterlacedHostPathPreferredTreeData R x hdeg P) :
    ∃ q : E.treeData.spanningTree.Dart,
      q.fst = ((O46p E).order 1).1 := by
  let w := E.openedSpineWalkInTree.reverse

  have hne :
      ((O46p E).order 1).1 ≠
        ((O46p E).order 0).1 := by
    exact
      order_val_ne_of_ne
        (O46p E)
        (i := 1)
        (j := 0)
        (by decide)

  exact exists_dart_fst_of_walk_of_ne w hne

/-- A tree dart regarded as a target dart. -/
def treeDartToTarget
    (E : InterlacedHostPathPreferredTreeData R x hdeg P)
    (q : E.treeData.spanningTree.Dart) :
    E.treeData.targetGraph.Dart := by
  refine ⟨q.toProd, ?_⟩
  change
    ((E.treeData.spanningTree ⊔
        SimpleGraph.edge x ((O46p E).order 0).1) ⊔
      SimpleGraph.edge x ((O46p E).order 1).1).Adj
      q.fst q.snd
  rw [SimpleGraph.sup_adj, SimpleGraph.sup_adj]
  exact Or.inl (Or.inl q.adj)

@[simp]
theorem treeDartToTarget_toProd
    (E : InterlacedHostPathPreferredTreeData R x hdeg P)
    (q : E.treeData.spanningTree.Dart) :
    (E.treeDartToTarget q).toProd = q.toProd :=
  rfl

/-- Chosen tree exits at the two endpoints of the opened spine. -/
noncomputable def zeroTreeExit
    (E : InterlacedHostPathPreferredTreeData R x hdeg P) :
    E.treeData.spanningTree.Dart :=
  Classical.choose E.exists_treeDart_fst_zero

noncomputable def oneTreeExit
    (E : InterlacedHostPathPreferredTreeData R x hdeg P) :
    E.treeData.spanningTree.Dart :=
  Classical.choose E.exists_treeDart_fst_one

@[simp]
theorem zeroTreeExit_fst
    (E : InterlacedHostPathPreferredTreeData R x hdeg P) :
    E.zeroTreeExit.fst = ((O46p E).order 0).1 :=
  Classical.choose_spec E.exists_treeDart_fst_zero

@[simp]
theorem oneTreeExit_fst
    (E : InterlacedHostPathPreferredTreeData R x hdeg P) :
    E.oneTreeExit.fst = ((O46p E).order 1).1 :=
  Classical.choose_spec E.exists_treeDart_fst_one

/-- The opened spine contains the centre--position-`2` tree edge. -/
theorem spanningTree_adj_center_two
    (E : InterlacedHostPathPreferredTreeData R x hdeg P) :
    E.treeData.spanningTree.Adj
      x ((O46p E).order 2).1 := by
  apply E.openedSpine_le
  change
    (P.openedRibbonSpineWalk (O46p E)).toSubgraph.Adj
      x ((O46p E).order 2).1
  rw [SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges]
  simp [openedRibbonSpineWalk, return02Path]

/-- The opened spine contains the centre--position-`3` tree edge. -/
theorem spanningTree_adj_center_three
    (E : InterlacedHostPathPreferredTreeData R x hdeg P) :
    E.treeData.spanningTree.Adj
      x ((O46p E).order 3).1 := by
  apply E.openedSpine_le
  change
    (P.openedRibbonSpineWalk (O46p E)).toSubgraph.Adj
      x ((O46p E).order 3).1
  rw [SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges]
  simp [openedRibbonSpineWalk, return13Path]

/-- The target dart at cyclic position `2`. -/
noncomputable def centerTwoTargetDart
    (E : InterlacedHostPathPreferredTreeData R x hdeg P) :
    E.treeData.targetGraph.Dart :=
  E.treeDartToTarget
    ⟨(x, ((O46p E).order 2).1), E.spanningTree_adj_center_two⟩

/-- The target dart at cyclic position `3`. -/
noncomputable def centerThreeTargetDart
    (E : InterlacedHostPathPreferredTreeData R x hdeg P) :
    E.treeData.targetGraph.Dart :=
  E.treeDartToTarget
    ⟨(x, ((O46p E).order 3).1), E.spanningTree_adj_center_three⟩

@[simp]
theorem centerTwoTargetDart_fst
    (E : InterlacedHostPathPreferredTreeData R x hdeg P) :
    E.centerTwoTargetDart.fst = x :=
  rfl

@[simp]
theorem centerTwoTargetDart_snd
    (E : InterlacedHostPathPreferredTreeData R x hdeg P) :
    E.centerTwoTargetDart.snd = ((O46p E).order 2).1 :=
  rfl

@[simp]
theorem centerThreeTargetDart_fst
    (E : InterlacedHostPathPreferredTreeData R x hdeg P) :
    E.centerThreeTargetDart.fst = x :=
  rfl

@[simp]
theorem centerThreeTargetDart_snd
    (E : InterlacedHostPathPreferredTreeData R x hdeg P) :
    E.centerThreeTargetDart.snd = ((O46p E).order 3).1 :=
  rfl

/-! ### The inherited centre successor chain -/

/-- Position `0` is followed by position `1` in the target rotation. -/
theorem targetRotation_zero_to_one
    (E : InterlacedHostPathPreferredTreeData R x hdeg P) :
    E.treeData.targetRotation.rotation E.treeData.spokeZeroDart =
      E.treeData.spokeOneDart := by
  classical
  letI : DecidableRel E.treeData.targetGraph.Adj := Classical.decRel _

  apply
    E.treeData.targetRotation_reachable.rotation_apply_of_source_apply

  apply SimpleGraph.Dart.toProd_injective
  simpa [OneEdgeRotation.liftDartOfLE,
    InterlacedHostPathTwoChordTreeData.spokeZeroDart,
    InterlacedHostPathTwoChordTreeData.spokeOneDart,
    SimpleGraph.dartOfNeighborSet_toProd] using
    congrArg SimpleGraph.Dart.toProd
      ((O46p E).rotation_succ 0)

/-- Position `1` is followed by the surviving position `2` dart. -/
theorem targetRotation_one_to_two
    (E : InterlacedHostPathPreferredTreeData R x hdeg P) :
    E.treeData.targetRotation.rotation E.treeData.spokeOneDart =
      E.centerTwoTargetDart := by
  classical
  letI : DecidableRel E.treeData.targetGraph.Adj := Classical.decRel _

  apply
    E.treeData.targetRotation_reachable.rotation_apply_of_source_apply

  apply SimpleGraph.Dart.toProd_injective
  simpa [OneEdgeRotation.liftDartOfLE,
    InterlacedHostPathTwoChordTreeData.spokeOneDart,
    centerTwoTargetDart, treeDartToTarget,
    SimpleGraph.dartOfNeighborSet_toProd] using
    congrArg SimpleGraph.Dart.toProd
      ((O46p E).rotation_succ 1)

/-- The two surviving centre darts at positions `2` and `3` remain successive. -/
theorem targetRotation_two_to_three
    (E : InterlacedHostPathPreferredTreeData R x hdeg P) :
    E.treeData.targetRotation.rotation E.centerTwoTargetDart =
      E.centerThreeTargetDart := by
  classical
  letI : DecidableRel E.treeData.targetGraph.Adj := Classical.decRel _

  apply
    E.treeData.targetRotation_reachable.rotation_apply_of_source_apply

  apply SimpleGraph.Dart.toProd_injective
  simpa [OneEdgeRotation.liftDartOfLE,
    centerTwoTargetDart, centerThreeTargetDart,
    treeDartToTarget,
    SimpleGraph.dartOfNeighborSet_toProd] using
    congrArg SimpleGraph.Dart.toProd
      ((O46p E).rotation_succ 2)

/-- The target face step from the reverse position-`0` dart reaches the forward
position-`1` dart. -/
theorem targetFacePerm_spokeZero_symm
    (E : InterlacedHostPathPreferredTreeData R x hdeg P) :
    E.treeData.targetRotation.facePerm E.treeData.spokeZeroDart.symm =
      E.treeData.spokeOneDart := by
  rw [E.treeData.targetRotation.facePerm_apply]
  simpa using E.targetRotation_zero_to_one

/-- The target face step from the reverse position-`1` dart reaches the
position-`2` tree dart. -/
theorem targetFacePerm_spokeOne_symm
    (E : InterlacedHostPathPreferredTreeData R x hdeg P) :
    E.treeData.targetRotation.facePerm E.treeData.spokeOneDart.symm =
      E.centerTwoTargetDart := by
  rw [E.treeData.targetRotation.facePerm_apply]
  simpa using E.targetRotation_one_to_two

/-- In the fully opened permutation the two reverse ports are consecutive. -/
theorem openedFacePerm_spokeZero_symm
    (E : InterlacedHostPathPreferredTreeData R x hdeg P) :
    E.treeData.openedFacePerm E.treeData.spokeZeroDart.symm =
      E.treeData.spokeOneDart.symm := by
  classical

  change
    Equiv.swap E.treeData.spokeZeroDart
        E.treeData.spokeZeroDart.symm
      (Equiv.swap E.treeData.spokeOneDart
          E.treeData.spokeOneDart.symm
        (E.treeData.targetRotation.facePerm
          E.treeData.spokeZeroDart.symm)) =
      E.treeData.spokeOneDart.symm

  rw [E.targetFacePerm_spokeZero_symm]
  rw [Equiv.swap_apply_left]

  exact
    Equiv.swap_apply_of_ne_of_ne
      E.treeData.spokeZeroDart_ne_spokeOneDart_symm.symm
      E.treeData.spokeZeroDart_symm_ne_spokeOneDart_symm.symm

/-- The reverse position-`1` port is followed by the position-`2` tree dart in
the fully opened permutation. -/
theorem openedFacePerm_spokeOne_symm
    (E : InterlacedHostPathPreferredTreeData R x hdeg P) :
    E.treeData.openedFacePerm E.treeData.spokeOneDart.symm =
      E.centerTwoTargetDart := by
  classical

  change
    Equiv.swap E.treeData.spokeZeroDart
        E.treeData.spokeZeroDart.symm
      (Equiv.swap E.treeData.spokeOneDart
          E.treeData.spokeOneDart.symm
        (E.treeData.targetRotation.facePerm
          E.treeData.spokeOneDart.symm)) =
      E.centerTwoTargetDart

  rw [E.targetFacePerm_spokeOne_symm]

  have h20 :
      E.centerTwoTargetDart ≠
        E.treeData.spokeZeroDart := by
    intro h

    have hs :=
      congrArg
        (fun q : E.treeData.targetGraph.Dart => q.snd)
        h

    exact
      order_val_ne_of_ne
        (O46p E)
        (i := 2)
        (j := 0)
        (by decide)
        hs

  have h20s :
      E.centerTwoTargetDart ≠
        E.treeData.spokeZeroDart.symm := by
    intro h

    have hf :=
      congrArg
        (fun q : E.treeData.targetGraph.Dart => q.fst)
        h

    change
      x = ((O46p E).order 0).1
      at hf

    exact
      ((O46p E).order 0).2.ne hf

  have h21 :
      E.centerTwoTargetDart ≠
        E.treeData.spokeOneDart := by
    intro h

    have hs :=
      congrArg
        (fun q : E.treeData.targetGraph.Dart => q.snd)
        h

    exact
      order_val_ne_of_ne
        (O46p E)
        (i := 2)
        (j := 1)
        (by decide)
        hs

  have h21s :
      E.centerTwoTargetDart ≠
        E.treeData.spokeOneDart.symm := by
    intro h

    have hf :=
      congrArg
        (fun q : E.treeData.targetGraph.Dart => q.fst)
        h

    change
      x = ((O46p E).order 1).1
      at hf

    exact
      ((O46p E).order 1).2.ne hf

  exact
    OneEdgeRotation.PermCrossSplice.swap_apply_swap_apply_of_ne
      E.treeData.spokeZeroDart
      E.treeData.spokeZeroDart.symm
      E.treeData.spokeOneDart
      E.treeData.spokeOneDart.symm
      E.centerTwoTargetDart
      h20
      h20s
      h21
      h21s

/-- After the first split, the two reverse ports are already in the same arc. -/
theorem spokeOneSymm_on_reverse_zero_arc
    (E : InterlacedHostPathPreferredTreeData R x hdeg P) :
    (Equiv.swap E.treeData.spokeZeroDart
          E.treeData.spokeZeroDart.symm *
        E.treeData.openedFacePerm).SameCycle
      E.treeData.spokeZeroDart.symm
      E.treeData.spokeOneDart.symm := by
  let q : Equiv.Perm E.treeData.targetGraph.Dart :=
    Equiv.swap E.treeData.spokeZeroDart
        E.treeData.spokeZeroDart.symm *
      E.treeData.openedFacePerm

  have hstep :
      q E.treeData.spokeZeroDart.symm =
        E.treeData.spokeOneDart.symm := by
    dsimp [q]
    rw [E.openedFacePerm_spokeZero_symm]
    exact
      Equiv.swap_apply_of_ne_of_ne
        E.treeData.spokeZeroDart_ne_spokeOneDart_symm.symm
        E.treeData.spokeZeroDart_symm_ne_spokeOneDart_symm.symm

  apply OneEdgeRotation.PermCrossSplice.sameCycle_of_nat_pow_eq q (n := 1)
  simpa using hstep

/-! ### Order on the contour -/

/-- The numerical contour-order assertion isolated from the opened spine: the
forward position-`1` port is reached from the forward position-`0` port before
the reverse position-`0` port is reached. -/
noncomputable def PreferredTreeForwardPortOrder
    (E : InterlacedHostPathPreferredTreeData R x hdeg P)
    (hAll :
      ∀ q r : E.treeData.targetGraph.Dart,
        E.treeData.openedFacePerm.SameCycle q r) : Prop := by
  classical
  letI : DecidableRel E.treeData.targetGraph.Adj := Classical.decRel _
  letI : Fintype E.treeData.targetGraph.Dart := Fintype.ofFinite _

  exact
    OneEdgeRotation.PermCrossSplit.firstPowIndex
        E.treeData.openedFacePerm
        E.treeData.spokeZeroDart
        E.treeData.spokeOneDart
        (hAll E.treeData.spokeZeroDart E.treeData.spokeOneDart) <
      OneEdgeRotation.PermCrossSplit.firstPowIndex
        E.treeData.openedFacePerm
        E.treeData.spokeZeroDart
        E.treeData.spokeZeroDart.symm
        (hAll E.treeData.spokeZeroDart E.treeData.spokeZeroDart.symm)

/-- The strict first-hit inequality gives the forward arc conclusion. -/
theorem spokeOne_on_forward_zero_arc_of_order
    (E : InterlacedHostPathPreferredTreeData R x hdeg P)
    (hAll :
      ∀ q r : E.treeData.targetGraph.Dart,
        E.treeData.openedFacePerm.SameCycle q r)
    (hOrder : PreferredTreeForwardPortOrder E hAll) :
    (Equiv.swap E.treeData.spokeZeroDart
          E.treeData.spokeZeroDart.symm *
        E.treeData.openedFacePerm).SameCycle
      E.treeData.spokeZeroDart
      E.treeData.spokeOneDart := by
  classical

  letI : DecidableRel E.treeData.targetGraph.Adj :=
    Classical.decRel _

  letI : Fintype E.treeData.targetGraph.Dart :=
    Fintype.ofFinite _

  let p : Equiv.Perm E.treeData.targetGraph.Dart :=
    E.treeData.openedFacePerm

  let a : E.treeData.targetGraph.Dart :=
    E.treeData.spokeZeroDart

  let b : E.treeData.targetGraph.Dart :=
    E.treeData.spokeZeroDart.symm

  let c : E.treeData.targetGraph.Dart :=
    E.treeData.spokeOneDart

  have hab : p.SameCycle a b := hAll a b

  have hac : p.SameCycle a c := hAll a c

  let k : ℕ :=
    _root_.GraphFormalization.FiveColor.OneEdgeRotation.PermCrossSplit.firstPowIndex
      p a c hac

  have hOrder' :
      k <
        _root_.GraphFormalization.FiveColor.OneEdgeRotation.PermCrossSplit.firstPowIndex
          p a b hab := by
    simpa only [
      PreferredTreeForwardPortOrder,
      p,
      a,
      b,
      c,
      k
    ] using hOrder

  have hBefore :
      ((Equiv.swap a b * p) ^ k) a =
        (p ^ k) a := by
    exact
      _root_.GraphFormalization.FiveColor.OneEdgeRotation.PermCrossSplit.swap_mul_pow_apply_eq_before_first
        p
        a
        b
        E.treeData.spokeZeroDart_ne_symm
        hab
        (k := k)
        hOrder'

  have hHit :
      (p ^ k) a = c := by
    dsimp only [k]

    exact
      _root_.GraphFormalization.FiveColor.OneEdgeRotation.PermCrossSplit.firstPowIndex_spec
        p a c hac

  have hPow :
      ((Equiv.swap a b * p) ^ k) a = c := hBefore.trans hHit

  apply
    _root_.GraphFormalization.FiveColor.OneEdgeRotation.PermCrossSplice.sameCycle_of_nat_pow_eq
      (Equiv.swap a b * p)
      (n := k)

  simpa only [p, a, b, c] using hPow

end InterlacedHostPathPreferredTreeData
end InterlacedHostPathPairData

end CyclicFiveNeighbors
end FiveColor
end GraphFormalization

/-! ### The opened orbit including the four ports -/

namespace GraphFormalization

universe u

open SimpleGraph

namespace FiveColor
namespace CyclicFiveNeighbors
namespace InterlacedHostPathPairData
namespace InterlacedHostPathPreferredTreeData

variable
    {W : Type u}
    [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {R : RotationSystem H}
    {x : W}
    {hdeg : H.degree x = 5}
    {P : InterlacedHostPathPairData
      (cyclicFiveNeighborsOfDegreeEqFive R x hdeg)}

private noncomputable abbrev O46q
    (_E : InterlacedHostPathPreferredTreeData R x hdeg P) :
    CyclicFiveNeighbors R x :=
  cyclicFiveNeighborsOfDegreeEqFive R x hdeg

/-- A target dart avoiding all four chord orientations determines a dart after
both deletions. -/
noncomputable def afterBothDartOfTarget
    (E : InterlacedHostPathPreferredTreeData R x hdeg P)
    (q : E.treeData.targetGraph.Dart)
    (hqa : q ≠ E.treeData.spokeZeroDart)
    (hqb : q ≠ E.treeData.spokeZeroDart.symm)
    (hqc : q ≠ E.treeData.spokeOneDart)
    (hqd : q ≠ E.treeData.spokeOneDart.symm) :
    E.treeData.afterBothGraph.Dart := by
  classical

  let q0 : E.treeData.afterZeroGraph.Dart :=
    E.treeData.zeroDeletionEquiv.symm ⟨q, hqa, hqb⟩

  have hq0c : q0 ≠ E.treeData.spokeOneAfterZero := by
    intro h
    apply hqc
    have hmap := congrArg
      (fun z : E.treeData.afterZeroGraph.Dart =>
        (E.treeData.zeroDeletionEquiv z).1) h
    simpa [q0] using hmap

  have hq0d : q0 ≠ E.treeData.spokeOneAfterZero.symm := by
    intro h
    apply hqd
    have hmap := congrArg
      (fun z : E.treeData.afterZeroGraph.Dart =>
        (E.treeData.zeroDeletionEquiv z).1) h
    simpa [q0] using hmap

  exact
    E.treeData.oneDeletionEquiv.symm
      ⟨q0, hq0c, hq0d⟩

/-- Mapping the preceding dart back to the target recovers the original dart. -/
theorem afterBothDartToTarget_afterBothDartOfTarget
    (E : InterlacedHostPathPreferredTreeData R x hdeg P)
    (q : E.treeData.targetGraph.Dart)
    (hqa : q ≠ E.treeData.spokeZeroDart)
    (hqb : q ≠ E.treeData.spokeZeroDart.symm)
    (hqc : q ≠ E.treeData.spokeOneDart)
    (hqd : q ≠ E.treeData.spokeOneDart.symm) :
    E.treeData.afterBothDartToTarget
        (E.afterBothDartOfTarget q hqa hqb hqc hqd) = q := by
  classical
  apply SimpleGraph.Dart.toProd_injective
  rfl

/-- Any two non-port target darts lie in the same fully opened orbit. -/
theorem nonPort_sameCycle_openedFacePerm
    (E : InterlacedHostPathPreferredTreeData R x hdeg P)
    (q r : E.treeData.targetGraph.Dart)
    (hqa : q ≠ E.treeData.spokeZeroDart)
    (hqb : q ≠ E.treeData.spokeZeroDart.symm)
    (hqc : q ≠ E.treeData.spokeOneDart)
    (hqd : q ≠ E.treeData.spokeOneDart.symm)
    (hra : r ≠ E.treeData.spokeZeroDart)
    (hrb : r ≠ E.treeData.spokeZeroDart.symm)
    (hrc : r ≠ E.treeData.spokeOneDart)
    (hrd : r ≠ E.treeData.spokeOneDart.symm) :
    E.treeData.openedFacePerm.SameCycle q r := by
  classical

  let q' := E.afterBothDartOfTarget q hqa hqb hqc hqd
  let r' := E.afterBothDartOfTarget r hra hrb hrc hrd

  have h :=
    E.treeData.afterBothDarts_all_sameCycle_openedFacePerm q' r'

  rw [E.afterBothDartToTarget_afterBothDartOfTarget
        q hqa hqb hqc hqd] at h
  rw [E.afterBothDartToTarget_afterBothDartOfTarget
        r hra hrb hrc hrd] at h
  exact h

/-- The position-`2` target dart is not one of the four chord ports. -/
theorem centerTwoTargetDart_nonPort
    (E : InterlacedHostPathPreferredTreeData R x hdeg P) :
    E.centerTwoTargetDart ≠ E.treeData.spokeZeroDart ∧
    E.centerTwoTargetDart ≠ E.treeData.spokeZeroDart.symm ∧
    E.centerTwoTargetDart ≠ E.treeData.spokeOneDart ∧
    E.centerTwoTargetDart ≠ E.treeData.spokeOneDart.symm := by
  constructor
  · intro h
    have hs := congrArg
      (fun q : E.treeData.targetGraph.Dart => q.snd) h
    exact order_val_ne_of_ne (O46q E)
      (i := 2) (j := 0) (by decide) hs

  constructor
  · intro h
    have hf := congrArg
      (fun q : E.treeData.targetGraph.Dart => q.fst) h
    change x = ((O46q E).order 0).1 at hf
    exact ((O46q E).order 0).2.ne hf

  constructor
  · intro h
    have hs := congrArg
      (fun q : E.treeData.targetGraph.Dart => q.snd) h
    exact order_val_ne_of_ne (O46q E)
      (i := 2) (j := 1) (by decide) hs

  · intro h
    have hf := congrArg
      (fun q : E.treeData.targetGraph.Dart => q.fst) h
    change x = ((O46q E).order 1).1 at hf
    exact ((O46q E).order 1).2.ne hf

/-- The reverse position-`1` port reaches the non-port position-`2` dart. -/
theorem spokeOneSymm_sameCycle_centerTwo
    (E : InterlacedHostPathPreferredTreeData R x hdeg P) :
    E.treeData.openedFacePerm.SameCycle
      E.treeData.spokeOneDart.symm
      E.centerTwoTargetDart := by
  apply OneEdgeRotation.PermCrossSplice.sameCycle_of_nat_pow_eq
    E.treeData.openedFacePerm (n := 1)
  simpa using E.openedFacePerm_spokeOne_symm

/-- The reverse position-`0` port reaches the position-`2` tree dart in two
opened face steps. -/
theorem spokeZeroSymm_sameCycle_centerTwo
    (E : InterlacedHostPathPreferredTreeData R x hdeg P) :
    E.treeData.openedFacePerm.SameCycle
      E.treeData.spokeZeroDart.symm
      E.centerTwoTargetDart := by
  apply OneEdgeRotation.PermCrossSplice.sameCycle_of_nat_pow_eq
    E.treeData.openedFacePerm (n := 2)

  calc
    (E.treeData.openedFacePerm ^ 2)
        E.treeData.spokeZeroDart.symm =
      E.treeData.openedFacePerm
        (E.treeData.openedFacePerm
          E.treeData.spokeZeroDart.symm) := by
            simp [pow_two, Equiv.Perm.mul_apply]
    _ = E.treeData.openedFacePerm
          E.treeData.spokeOneDart.symm := by
            rw [E.openedFacePerm_spokeZero_symm]
    _ = E.centerTwoTargetDart :=
      E.openedFacePerm_spokeOne_symm

/-- The chosen target tree exit at position `0` is not the reverse position-`0`
port. -/
theorem zeroTreeExitTarget_ne_spokeZeroSymm
    (E : InterlacedHostPathPreferredTreeData R x hdeg P) :
    E.treeDartToTarget E.zeroTreeExit ≠
      E.treeData.spokeZeroDart.symm := by
  intro h

  have hs :
      E.zeroTreeExit.snd = x := by
    have hs' :=
      congrArg
        (fun q : E.treeData.targetGraph.Dart => q.snd)
        h

    simpa [
      treeDartToTarget,
      InterlacedHostPathTwoChordTreeData.spokeZeroDart
    ] using hs'

  have hadj :
      E.treeData.spanningTree.Adj
        E.zeroTreeExit.fst
        E.zeroTreeExit.snd :=
    E.zeroTreeExit.adj

  have hadjToCenter :
      E.treeData.spanningTree.Adj
        E.zeroTreeExit.fst
        x := by
    simpa [hs] using hadj

  apply E.treeData.spoke0_not_mem

  have hrev :
      E.treeData.spanningTree.Adj
        x
        E.zeroTreeExit.fst :=
    hadjToCenter.symm

  simpa only [
    E.zeroTreeExit_fst,
    O46p
  ] using hrev

/-- The target rotation does not fix the reverse position-`0` port. -/
theorem targetRotation_spokeZeroSymm_ne_self
    (E : InterlacedHostPathPreferredTreeData R x hdeg P) :
    E.treeData.targetRotation.rotation
        E.treeData.spokeZeroDart.symm ≠
      E.treeData.spokeZeroDart.symm := by
  classical

  let z := E.treeDartToTarget E.zeroTreeExit

  have hsameFst :
      E.treeData.spokeZeroDart.symm.fst = z.fst := by
    change ((O46q E).order 0).1 = E.zeroTreeExit.fst
    simp

  have hcycle :
      E.treeData.targetRotation.rotation.SameCycle
        E.treeData.spokeZeroDart.symm z :=
    (E.treeData.targetRotation.sameCycle_iff_fst_eq _ _).2 hsameFst

  have hne : E.treeData.spokeZeroDart.symm ≠ z :=
    E.zeroTreeExitTarget_ne_spokeZeroSymm.symm

  exact
    OneEdgeRotation.PermCrossSplit.apply_ne_self_of_sameCycle_of_ne
      E.treeData.targetRotation.rotation hcycle hne

/-- The chosen target tree exit at position `1` is not the reverse position-`1`
port. -/
theorem oneTreeExitTarget_ne_spokeOneSymm
    (E : InterlacedHostPathPreferredTreeData R x hdeg P) :
    E.treeDartToTarget E.oneTreeExit ≠
      E.treeData.spokeOneDart.symm := by
  intro h

  have hs :
      E.oneTreeExit.snd = x := by
    have hs' :=
      congrArg
        (fun q : E.treeData.targetGraph.Dart => q.snd)
        h

    simpa [
      treeDartToTarget,
      InterlacedHostPathTwoChordTreeData.spokeOneDart
    ] using hs'

  have hadj :
      E.treeData.spanningTree.Adj
        E.oneTreeExit.fst
        E.oneTreeExit.snd :=
    E.oneTreeExit.adj

  have hadjToCenter :
      E.treeData.spanningTree.Adj
        E.oneTreeExit.fst
        x := by
    simpa [hs] using hadj

  have hrev :
      E.treeData.spanningTree.Adj
        x
        E.oneTreeExit.fst :=
    hadjToCenter.symm

  apply E.treeData.spoke1_not_mem

  simpa only [
    E.oneTreeExit_fst,
    O46p
  ] using hrev

/-- The target rotation does not fix the reverse position-`1` port. -/
theorem targetRotation_spokeOneSymm_ne_self
    (E : InterlacedHostPathPreferredTreeData R x hdeg P) :
    E.treeData.targetRotation.rotation
        E.treeData.spokeOneDart.symm ≠
      E.treeData.spokeOneDart.symm := by
  classical

  let z := E.treeDartToTarget E.oneTreeExit

  have hsameFst :
      E.treeData.spokeOneDart.symm.fst = z.fst := by
    change ((O46q E).order 1).1 = E.oneTreeExit.fst
    simp

  have hcycle :
      E.treeData.targetRotation.rotation.SameCycle
        E.treeData.spokeOneDart.symm z :=
    (E.treeData.targetRotation.sameCycle_iff_fst_eq _ _).2 hsameFst

  have hne : E.treeData.spokeOneDart.symm ≠ z :=
    E.oneTreeExitTarget_ne_spokeOneSymm.symm

  exact
    OneEdgeRotation.PermCrossSplit.apply_ne_self_of_sameCycle_of_ne
      E.treeData.targetRotation.rotation hcycle hne

/-- The target-rotation successor of the reverse position-`0` port is a
non-port dart. -/
theorem rotation_spokeZeroSymm_nonPort
    (E : InterlacedHostPathPreferredTreeData R x hdeg P) :
    let y :=
      E.treeData.targetRotation.rotation
        E.treeData.spokeZeroDart.symm
    y ≠ E.treeData.spokeZeroDart ∧
    y ≠ E.treeData.spokeZeroDart.symm ∧
    y ≠ E.treeData.spokeOneDart ∧
    y ≠ E.treeData.spokeOneDart.symm := by
  dsimp

  constructor

  · simpa using
      (OneEdgeRotation.rotation_apply_ne_reverse
        E.treeData.targetRotation
        E.treeData.spokeZeroDart.symm)

  constructor

  · exact E.targetRotation_spokeZeroSymm_ne_self

  constructor

  · intro h

    have hf :=
      congrArg
        (fun q : E.treeData.targetGraph.Dart => q.fst)
        h

    change
      (E.treeData.targetRotation.rotation
          E.treeData.spokeZeroDart.symm).fst =
        E.treeData.spokeOneDart.fst
      at hf

    rw [
      E.treeData.targetRotation.rotation_fst
    ] at hf

    change
      ((O46q E).order 0).1 = x
      at hf

    exact
      ((O46q E).order 0).2.ne' hf

  · intro h

    have hf :=
      congrArg
        (fun q : E.treeData.targetGraph.Dart => q.fst)
        h

    change
      (E.treeData.targetRotation.rotation
          E.treeData.spokeZeroDart.symm).fst =
        E.treeData.spokeOneDart.symm.fst
      at hf

    rw [
      E.treeData.targetRotation.rotation_fst
    ] at hf

    change
      ((O46q E).order 0).1 =
        ((O46q E).order 1).1
      at hf

    exact
      order_val_ne_of_ne
        (O46q E)
        (i := 0)
        (j := 1)
        (by decide)
        hf

/-- The target-rotation successor of the reverse position-`1` port is a
non-port dart. -/
theorem rotation_spokeOneSymm_nonPort
    (E : InterlacedHostPathPreferredTreeData R x hdeg P) :
    let y :=
      E.treeData.targetRotation.rotation
        E.treeData.spokeOneDart.symm
    y ≠ E.treeData.spokeZeroDart ∧
    y ≠ E.treeData.spokeZeroDart.symm ∧
    y ≠ E.treeData.spokeOneDart ∧
    y ≠ E.treeData.spokeOneDart.symm := by
  dsimp

  constructor

  · intro h

    have hf :=
      congrArg
        (fun q : E.treeData.targetGraph.Dart => q.fst)
        h

    change
      (E.treeData.targetRotation.rotation
          E.treeData.spokeOneDart.symm).fst =
        E.treeData.spokeZeroDart.fst
      at hf

    rw [
      E.treeData.targetRotation.rotation_fst
    ] at hf

    change
      ((O46q E).order 1).1 = x
      at hf

    exact
      ((O46q E).order 1).2.ne' hf

  constructor

  · intro h

    have hf :=
      congrArg
        (fun q : E.treeData.targetGraph.Dart => q.fst)
        h

    change
      (E.treeData.targetRotation.rotation
          E.treeData.spokeOneDart.symm).fst =
        E.treeData.spokeZeroDart.symm.fst
      at hf

    rw [
      E.treeData.targetRotation.rotation_fst
    ] at hf

    change
      ((O46q E).order 1).1 =
        ((O46q E).order 0).1
      at hf

    exact
      order_val_ne_of_ne
        (O46q E)
        (i := 1)
        (j := 0)
        (by decide)
        hf

  constructor

  · simpa using
      (_root_.GraphFormalization.FiveColor.OneEdgeRotation.rotation_apply_ne_reverse
        E.treeData.targetRotation
        E.treeData.spokeOneDart.symm)

  · exact
      E.targetRotation_spokeOneSymm_ne_self

/-- The forward position-`0` port enters the non-port target-rotation successor
at its endpoint. -/
theorem openedFacePerm_spokeZero
    (E : InterlacedHostPathPreferredTreeData R x hdeg P) :
    E.treeData.openedFacePerm E.treeData.spokeZeroDart =
      E.treeData.targetRotation.rotation
        E.treeData.spokeZeroDart.symm := by
  classical

  let y : E.treeData.targetGraph.Dart :=
    E.treeData.targetRotation.rotation
      E.treeData.spokeZeroDart.symm

  have hy :
      y ≠ E.treeData.spokeZeroDart ∧
      y ≠ E.treeData.spokeZeroDart.symm ∧
      y ≠ E.treeData.spokeOneDart ∧
      y ≠ E.treeData.spokeOneDart.symm := by
    simpa only [y] using
      E.rotation_spokeZeroSymm_nonPort

  change
    Equiv.swap E.treeData.spokeZeroDart
        E.treeData.spokeZeroDart.symm
      (Equiv.swap E.treeData.spokeOneDart
          E.treeData.spokeOneDart.symm
        (E.treeData.targetRotation.facePerm
          E.treeData.spokeZeroDart)) =
      E.treeData.targetRotation.rotation
        E.treeData.spokeZeroDart.symm

  rw [E.treeData.targetRotation.facePerm_apply]

  change
    Equiv.swap E.treeData.spokeZeroDart
        E.treeData.spokeZeroDart.symm
      (Equiv.swap E.treeData.spokeOneDart
          E.treeData.spokeOneDart.symm y) =
      y

  exact
    OneEdgeRotation.PermCrossSplice.swap_apply_swap_apply_of_ne
      E.treeData.spokeZeroDart
      E.treeData.spokeZeroDart.symm
      E.treeData.spokeOneDart
      E.treeData.spokeOneDart.symm
      y
      hy.1
      hy.2.1
      hy.2.2.1
      hy.2.2.2

/-- The forward position-`1` port enters a non-port target-rotation successor
at its endpoint. -/
theorem openedFacePerm_spokeOne
    (E : InterlacedHostPathPreferredTreeData R x hdeg P) :
    E.treeData.openedFacePerm E.treeData.spokeOneDart =
      E.treeData.targetRotation.rotation
        E.treeData.spokeOneDart.symm := by
  classical

  let y : E.treeData.targetGraph.Dart :=
    E.treeData.targetRotation.rotation
      E.treeData.spokeOneDart.symm

  have hy :
      y ≠ E.treeData.spokeZeroDart ∧
      y ≠ E.treeData.spokeZeroDart.symm ∧
      y ≠ E.treeData.spokeOneDart ∧
      y ≠ E.treeData.spokeOneDart.symm := by
    simpa only [y] using
      E.rotation_spokeOneSymm_nonPort

  change
    Equiv.swap E.treeData.spokeZeroDart
        E.treeData.spokeZeroDart.symm
      (Equiv.swap E.treeData.spokeOneDart
          E.treeData.spokeOneDart.symm
        (E.treeData.targetRotation.facePerm
          E.treeData.spokeOneDart)) =
      E.treeData.targetRotation.rotation
        E.treeData.spokeOneDart.symm

  rw [E.treeData.targetRotation.facePerm_apply]

  change
    Equiv.swap E.treeData.spokeZeroDart
        E.treeData.spokeZeroDart.symm
      (Equiv.swap E.treeData.spokeOneDart
          E.treeData.spokeOneDart.symm y) =
      y

  exact
    OneEdgeRotation.PermCrossSplice.swap_apply_swap_apply_of_ne
      E.treeData.spokeZeroDart
      E.treeData.spokeZeroDart.symm
      E.treeData.spokeOneDart
      E.treeData.spokeOneDart.symm
      y
      hy.1
      hy.2.1
      hy.2.2.1
      hy.2.2.2

/-- The forward position-`0` port belongs to the common non-port orbit. -/
theorem spokeZero_sameCycle_centerTwo
    (E : InterlacedHostPathPreferredTreeData R x hdeg P) :
    E.treeData.openedFacePerm.SameCycle
      E.treeData.spokeZeroDart E.centerTwoTargetDart := by
  let y := E.treeData.targetRotation.rotation
    E.treeData.spokeZeroDart.symm
  have hy := E.rotation_spokeZeroSymm_nonPort
  have h2 := E.centerTwoTargetDart_nonPort

  have hstep :
      E.treeData.openedFacePerm.SameCycle
        E.treeData.spokeZeroDart y := by
    apply OneEdgeRotation.PermCrossSplice.sameCycle_of_nat_pow_eq
      E.treeData.openedFacePerm (n := 1)
    simpa [y] using E.openedFacePerm_spokeZero

  exact hstep.trans
    (E.nonPort_sameCycle_openedFacePerm
      y E.centerTwoTargetDart
      hy.1 hy.2.1 hy.2.2.1 hy.2.2.2
      h2.1 h2.2.1 h2.2.2.1 h2.2.2.2)

/-- The forward position-`1` port belongs to the common non-port orbit. -/
theorem spokeOne_sameCycle_centerTwo
    (E : InterlacedHostPathPreferredTreeData R x hdeg P) :
    E.treeData.openedFacePerm.SameCycle
      E.treeData.spokeOneDart E.centerTwoTargetDart := by
  let y := E.treeData.targetRotation.rotation
    E.treeData.spokeOneDart.symm
  have hy := E.rotation_spokeOneSymm_nonPort
  have h2 := E.centerTwoTargetDart_nonPort

  have hstep :
      E.treeData.openedFacePerm.SameCycle
        E.treeData.spokeOneDart y := by
    apply OneEdgeRotation.PermCrossSplice.sameCycle_of_nat_pow_eq
      E.treeData.openedFacePerm (n := 1)
    simpa [y] using E.openedFacePerm_spokeOne

  exact hstep.trans
    (E.nonPort_sameCycle_openedFacePerm
      y E.centerTwoTargetDart
      hy.1 hy.2.1 hy.2.2.1 hy.2.2.2
      h2.1 h2.2.1 h2.2.2.1 h2.2.2.2)

/-- The fully opened target permutation has one orbit.  The tree contour gives
one orbit on the non-port darts and each of the four ports has just been
attached to that orbit. -/
theorem preferredTree_openedFacePerm_all_sameCycle
    (E : InterlacedHostPathPreferredTreeData R x hdeg P) :
    ∀ q r : E.treeData.targetGraph.Dart,
      E.treeData.openedFacePerm.SameCycle q r := by
  classical

  have h2 := E.centerTwoTargetDart_nonPort

  have hroot :
      ∀ q : E.treeData.targetGraph.Dart,
        E.treeData.openedFacePerm.SameCycle
          q E.centerTwoTargetDart := by
    intro q

    by_cases hqa : q = E.treeData.spokeZeroDart
    · subst q
      exact E.spokeZero_sameCycle_centerTwo

    by_cases hqb : q = E.treeData.spokeZeroDart.symm
    · subst q
      exact E.spokeZeroSymm_sameCycle_centerTwo

    by_cases hqc : q = E.treeData.spokeOneDart
    · subst q
      exact E.spokeOne_sameCycle_centerTwo

    by_cases hqd : q = E.treeData.spokeOneDart.symm
    · subst q
      exact E.spokeOneSymm_sameCycle_centerTwo

    exact
      E.nonPort_sameCycle_openedFacePerm
        q E.centerTwoTargetDart
        hqa hqb hqc hqd
        h2.1 h2.2.1 h2.2.2.1 h2.2.2.2

  intro q r
  exact (hroot q).trans (hroot r).symm

/-- The first-hit inequality places the forward port on the required arc. -/
theorem preferredTreePortPlacement_of_forwardPortOrder
    (hOrder :
      ∀ {W : Type u}
          [Fintype W] [DecidableEq W]
          {H : SimpleGraph W} [DecidableRel H.Adj]
          (R : RotationSystem H)
          (x : W)
          (hdeg : H.degree x = 5)
          (P : InterlacedHostPathPairData
            (cyclicFiveNeighborsOfDegreeEqFive R x hdeg))
          (E : InterlacedHostPathPreferredTreeData R x hdeg P),
        let hAll := E.preferredTree_openedFacePerm_all_sameCycle
        PreferredTreeForwardPortOrder E hAll) :
    CyclicFiveNeighbors.InterlacedPreferredTreePortPlacementPrinciple.{u} := by
  intro W instFW instDW H instAdj R x hdeg P E

  let hAll := E.preferredTree_openedFacePerm_all_sameCycle
  have hOrd : PreferredTreeForwardPortOrder E hAll :=
    hOrder R x hdeg P E

  exact
    ⟨hAll,
      E.spokeOne_on_forward_zero_arc_of_order hAll hOrd,
      E.spokeOneSymm_on_reverse_zero_arc⟩

end InterlacedHostPathPreferredTreeData
end InterlacedHostPathPairData
end CyclicFiveNeighbors
end FiveColor
end GraphFormalization

/-!
## The forward arc

After splitting at the position-`0` ports, the forward position-`1` port must lie in
the cycle of the forward position-`0` port. This cycle condition is equivalent to the
strict `firstPowIndex` inequality.
-/

namespace GraphFormalization

universe u

open SimpleGraph

namespace FiveColor
namespace OneEdgeRotation
namespace PermCrossSplit

variable {α : Type*}

/-- If the first hit of `x` from `a` occurs no earlier than the first hit of
`b`, then `x` belongs to the `b`-cycle after splitting the old cycle at
`a,b`. -/
theorem swap_mul_sameCycle_right_of_firstPowIndex_le
    [Fintype α] [DecidableEq α]
    (p : Equiv.Perm α)
    (a b x : α)
    (hab : a ≠ b)
    (habCycle : p.SameCycle a b)
    (hax : p.SameCycle a x)
    (hle :
      firstPowIndex p a b habCycle ≤
        firstPowIndex p a x hax) :
    (Equiv.swap a b * p).SameCycle b x := by
  let n := firstPowIndex p a b habCycle
  let i := firstPowIndex p a x hax

  have hn : (p ^ n) a = b := by
    simp [n]

  have hi : (p ^ i) a = x := by
    simp [i]

  have hni : n ≤ i := by
    simpa [n, i] using hle

  have hba : b ≠ a :=
    hab.symm

  have hbaCycle : p.SameCycle b a :=
    habCycle.symm

  let m := firstPowIndex p b a hbaCycle
  let j := i - n

  have hij : n + j = i := by
    dsimp [j]
    omega

  have hjbx : (p ^ j) b = x := by
    calc
      (p ^ j) b =
          (p ^ j) ((p ^ n) a) := by
            rw [hn]
      _ = (p ^ (j + n)) a := by
            rw [pow_add, Equiv.Perm.mul_apply]
      _ = (p ^ i) a := by
            congr 2
            omega
      _ = x := hi

  have hjm : j < m := by
    by_contra hnot

    have hmj : m ≤ j := by
      omega

    let k := j - m

    have hm : (p ^ m) b = a := by
      simp [m]

    have hkj : k + m = j := by
      dsimp [k]
      omega

    have hkax : (p ^ k) a = x := by
      calc
        (p ^ k) a =
            (p ^ k) ((p ^ m) b) := by
              rw [hm]
        _ = (p ^ (k + m)) b := by
              rw [pow_add, Equiv.Perm.mul_apply]
        _ = (p ^ j) b := by
              rw [hkj]
        _ = x := hjbx

    have hnpos : 0 < n := by
      by_contra hnpos

      have hn0 : n = 0 := by
        omega

      have habEq : a = b := by
        rw [hn0] at hn
        simpa using hn

      exact hab habEq

    have hki : k < i := by
      dsimp [k, j]
      omega

    exact
      (firstPowIndex_min p a x hax hki) hkax

  have hfollow :
      ((Equiv.swap b a * p) ^ j) b =
        (p ^ j) b :=
    swap_mul_pow_apply_eq_before_first
      p b a hba hbaCycle hjm

  apply
    PermCrossSplice.sameCycle_of_nat_pow_eq

  simpa [Equiv.swap_comm] using
    hfollow.trans hjbx

/-- Exact cycle-theoretic characterization of the strict first-hit
inequality. -/
theorem firstPowIndex_lt_iff_swap_mul_sameCycle_left
    [Fintype α] [DecidableEq α]
    (p : Equiv.Perm α)
    (a b x : α)
    (hab : a ≠ b)
    (habCycle : p.SameCycle a b)
    (hax : p.SameCycle a x) :
    firstPowIndex p a x hax <
        firstPowIndex p a b habCycle ↔
      (Equiv.swap a b * p).SameCycle a x := by
  constructor

  · intro hlt

    apply PermCrossSplice.sameCycle_of_nat_pow_eq

    exact
      (swap_mul_pow_apply_eq_before_first
        p a b hab habCycle hlt).trans
      (firstPowIndex_spec p a x hax)

  · intro hleft

    by_contra hnot

    have hle :
        firstPowIndex p a b habCycle ≤
          firstPowIndex p a x hax := by
      omega

    have hright :
        (Equiv.swap a b * p).SameCycle b x :=
      swap_mul_sameCycle_right_of_firstPowIndex_le
        p a b x hab habCycle hax hle

    have habNew :
        (Equiv.swap a b * p).SameCycle a b :=
      hleft.trans hright.symm

    exact
      (swap_mul_not_sameCycle_left_right
        p a b hab habCycle) habNew

end PermCrossSplit
end OneEdgeRotation

namespace CyclicFiveNeighbors
namespace InterlacedHostPathPairData
namespace InterlacedHostPathPreferredTreeData

variable
    {W : Type u}
    [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {R : RotationSystem H}
    {x : W}
    {hdeg : H.degree x = 5}
    {P : InterlacedHostPathPairData
      (cyclicFiveNeighborsOfDegreeEqFive R x hdeg)}

/-- The forward port lies in the specified cycle after the split. -/
def PreferredTreeForwardArc
    (E : InterlacedHostPathPreferredTreeData R x hdeg P) : Prop :=
  (Equiv.swap E.treeData.spokeZeroDart
        E.treeData.spokeZeroDart.symm *
      E.treeData.openedFacePerm).SameCycle
    E.treeData.spokeZeroDart
    E.treeData.spokeOneDart

/-- The numerical order predicate and the direct forward-arc
statement are equivalent. -/
theorem preferredTreeForwardPortOrder_iff_forwardArc
    (E : InterlacedHostPathPreferredTreeData R x hdeg P)
    (hAll :
      ∀ q r : E.treeData.targetGraph.Dart,
        E.treeData.openedFacePerm.SameCycle q r) :
    PreferredTreeForwardPortOrder E hAll ↔
      PreferredTreeForwardArc E := by
  classical

  letI : DecidableRel E.treeData.targetGraph.Adj :=
    Classical.decRel _

  letI : Fintype E.treeData.targetGraph.Dart :=
    Fintype.ofFinite _

  change
    OneEdgeRotation.PermCrossSplit.firstPowIndex
          E.treeData.openedFacePerm
          E.treeData.spokeZeroDart
          E.treeData.spokeOneDart
          (hAll
            E.treeData.spokeZeroDart
            E.treeData.spokeOneDart) <
        OneEdgeRotation.PermCrossSplit.firstPowIndex
          E.treeData.openedFacePerm
          E.treeData.spokeZeroDart
          E.treeData.spokeZeroDart.symm
          (hAll
            E.treeData.spokeZeroDart
            E.treeData.spokeZeroDart.symm) ↔
      (Equiv.swap E.treeData.spokeZeroDart
            E.treeData.spokeZeroDart.symm *
          E.treeData.openedFacePerm).SameCycle
        E.treeData.spokeZeroDart
        E.treeData.spokeOneDart

  exact
    OneEdgeRotation.PermCrossSplit.firstPowIndex_lt_iff_swap_mul_sameCycle_left
        E.treeData.openedFacePerm
        E.treeData.spokeZeroDart
        E.treeData.spokeZeroDart.symm
        E.treeData.spokeOneDart
        E.treeData.spokeZeroDart_ne_symm
        (hAll
          E.treeData.spokeZeroDart
          E.treeData.spokeZeroDart.symm)
        (hAll
          E.treeData.spokeZeroDart
          E.treeData.spokeOneDart)

/-- A universal proof of the direct forward-arc statement supplies the complete
preferred-tree port-placement principle. -/
theorem preferredTreePortPlacement_of_forwardArc
    (hArc :
      ∀ {W : Type u}
          [Fintype W] [DecidableEq W]
          {H : SimpleGraph W} [DecidableRel H.Adj]
          (R : RotationSystem H)
          (x : W)
          (hdeg : H.degree x = 5)
          (P : InterlacedHostPathPairData
            (cyclicFiveNeighborsOfDegreeEqFive R x hdeg))
          (E : InterlacedHostPathPreferredTreeData R x hdeg P),
        PreferredTreeForwardArc E) :
    CyclicFiveNeighbors.InterlacedPreferredTreePortPlacementPrinciple.{u} := by
  apply preferredTreePortPlacement_of_forwardPortOrder

  intro W instFW instDW H instAdj R x hdeg P E

  let hAll := E.preferredTree_openedFacePerm_all_sameCycle

  exact
    (E.preferredTreeForwardPortOrder_iff_forwardArc hAll).2
      (hArc R x hdeg P E)

end InterlacedHostPathPreferredTreeData
end InterlacedHostPathPairData
end CyclicFiveNeighbors

/-- Final five-colour closure from the exact direct forward-arc statement. -/
theorem componentwisePlane_fiveColorable_of_preferredTreeForwardArc
    (hArc :
      ∀ {W : Type u}
          [Fintype W] [DecidableEq W]
          {H : SimpleGraph W} [DecidableRel H.Adj]
          (R : RotationSystem H)
          (x : W)
          (hdeg : H.degree x = 5)
          (P :
            CyclicFiveNeighbors.InterlacedHostPathPairData
              (cyclicFiveNeighborsOfDegreeEqFive R x hdeg))
          (E :
            CyclicFiveNeighbors.InterlacedHostPathPairData.InterlacedHostPathPreferredTreeData
                R x hdeg P),
        CyclicFiveNeighbors.InterlacedHostPathPairData.InterlacedHostPathPreferredTreeData.PreferredTreeForwardArc E)
    {V : Type u}
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : ComponentwisePlane G) :
    FiveColorable G :=
  componentwisePlane_fiveColorable_of_preferredTreePortPlacement
    (CyclicFiveNeighbors.InterlacedHostPathPairData.InterlacedHostPathPreferredTreeData.preferredTreePortPlacement_of_forwardArc hArc)
    hG

/-- A coloring obtained from the forward-arc hypothesis. -/
noncomputable def fiveColoring_of_componentwisePlane_and_preferredTreeForwardArc
    (hArc :
      ∀ {W : Type u}
          [Fintype W] [DecidableEq W]
          {H : SimpleGraph W} [DecidableRel H.Adj]
          (R : RotationSystem H)
          (x : W)
          (hdeg : H.degree x = 5)
          (P :
            CyclicFiveNeighbors.InterlacedHostPathPairData
              (cyclicFiveNeighborsOfDegreeEqFive R x hdeg))
          (E :
            CyclicFiveNeighbors.InterlacedHostPathPairData.InterlacedHostPathPreferredTreeData
                R x hdeg P),
        CyclicFiveNeighbors.InterlacedHostPathPairData.InterlacedHostPathPreferredTreeData.PreferredTreeForwardArc E)
    {V : Type u}
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : ComponentwisePlane G) :
    G.Coloring (Fin 5) :=
  Classical.choice
    (componentwisePlane_fiveColorable_of_preferredTreeForwardArc
      hArc hG)

end FiveColor
end GraphFormalization


/-!
## Propagating the contour along bridges

Delete the position-`1` chord first. The tree with the position-`0` chord has one
fundamental cycle. The branch away from this cycle consists of bridges, along which
the contour order propagates.
-/

namespace GraphFormalization

universe u

open SimpleGraph

namespace FiveColor

/-! ### Generic bridge-contour lemmas -/

namespace TreeContour

variable {V : Type u}

/-- A single rotation step preserves the represented face whenever the dart
edge is a bridge. -/
theorem faceOfDart_rotation_eq_of_isBridge
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (S : RotationSystem G)
    (d : G.Dart)
    (hd : G.IsBridge d.edge) :
    S.faceOfDart (S.rotation d) = S.faceOfDart d := by
  calc
    S.faceOfDart (S.rotation d) =
        S.faceOfDart (S.facePerm d.symm) := by
      congr 1
    _ = S.faceOfDart d.symm :=
      S.faceOfDart_facePerm d.symm
    _ = S.faceOfDart d :=
      OneEdgeTreeCotree.incident_faces_eq_of_isBridge S d hd

/-- Every local-rotation power keeps the first endpoint fixed. -/
theorem rotation_pow_fst
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (S : RotationSystem G)
    (d : G.Dart)
    (n : ℕ) :
    ((S.rotation ^ n) d).fst = d.fst := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      calc
        ((S.rotation ^ (n + 1)) d).fst =
            (S.rotation ((S.rotation ^ n) d)).fst := by
          rw [OneEdgeRotation.PermCrossSplice.pow_succ_apply]
        _ = ((S.rotation ^ n) d).fst := by
          rw [S.rotation_fst]
        _ = d.fst := ih

/-- A bounded rotation segment preserves the represented face when every dart
encountered before the endpoint is a bridge. -/
theorem faceOfDart_rotation_pow_eq_of_bridges_before
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (S : RotationSystem G)
    (d : G.Dart)
    (n : ℕ)
    (hbridge :
      ∀ k : ℕ, k < n →
        G.IsBridge (((S.rotation ^ k) d).edge)) :
    S.faceOfDart ((S.rotation ^ n) d) =
      S.faceOfDart d := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      have hprefix :
          ∀ k : ℕ, k < n →
            G.IsBridge (((S.rotation ^ k) d).edge) := by
        intro k hk
        exact hbridge k (by omega)

      have hlast :
          G.IsBridge (((S.rotation ^ n) d).edge) :=
        hbridge n (by omega)

      calc
        S.faceOfDart ((S.rotation ^ (n + 1)) d) =
            S.faceOfDart
              (S.rotation ((S.rotation ^ n) d)) := congrArg S.faceOfDart
            (OneEdgeRotation.PermCrossSplice.pow_succ_apply
              S.rotation n d).symm
        _ = S.faceOfDart ((S.rotation ^ n) d) :=
          faceOfDart_rotation_eq_of_isBridge
            S ((S.rotation ^ n) d) hlast
        _ = S.faceOfDart d :=
          ih hprefix

/-- If every edge incident with one vertex is a bridge, all outgoing darts at
that vertex represent the same face. -/
theorem faceOfDart_eq_of_fst_eq_of_all_incident_isBridge
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (S : RotationSystem G)
    (q r : G.Dart)
    (hfst : q.fst = r.fst)
    (hbridge :
      ∀ d : G.Dart, d.fst = q.fst →
        G.IsBridge d.edge) :
    S.faceOfDart q = S.faceOfDart r := by
  have hcycle : S.rotation.SameCycle q r :=
    (S.sameCycle_iff_fst_eq q r).2 hfst

  obtain ⟨n, hn⟩ := hcycle.exists_nat_pow_eq

  have hsegment :
      ∀ k : ℕ, k < n →
        G.IsBridge (((S.rotation ^ k) q).edge) := by
    intro k hk
    apply hbridge
    exact rotation_pow_fst S q k

  calc
    S.faceOfDart q =
        S.faceOfDart ((S.rotation ^ n) q) :=
      (faceOfDart_rotation_pow_eq_of_bridges_before
        S q n hsegment).symm
    _ = S.faceOfDart r :=
      congrArg S.faceOfDart hn

/-- Face equality propagates along a walk when every edge incident with every
visited vertex is a bridge. -/
theorem faceOfDart_eq_of_walk_of_all_incident_isBridge
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (S : RotationSystem G)
    {a b : V}
    (p : G.Walk a b)
    (hbridge :
      ∀ (z : V), z ∈ p.support →
        ∀ d : G.Dart, d.fst = z →
          G.IsBridge d.edge)
    (q : G.Dart)
    (hq : q.fst = a)
    (r : G.Dart)
    (hr : r.fst = b) :
    S.faceOfDart q = S.faceOfDart r := by
  induction p generalizing q with
  | nil =>
      apply
        faceOfDart_eq_of_fst_eq_of_all_incident_isBridge
          S q r

      · exact hq.trans hr.symm

      · intro d hd

        apply hbridge q.fst

        · simp [hq]

        · exact hd

  | @cons a c b hac p ih =>
      let d : G.Dart := ⟨(a, c), hac⟩

      have haSupport :
          a ∈ (SimpleGraph.Walk.cons hac p).support := by
        simp

      have hqd :
          S.faceOfDart q = S.faceOfDart d := by
        apply
          faceOfDart_eq_of_fst_eq_of_all_incident_isBridge
            S q d

        · simpa [d] using hq

        · intro e he
          apply hbridge a haSupport

          exact he.trans hq

      have hdBridge :
          G.IsBridge d.edge := by
        apply hbridge a haSupport d
        simp [d]

      have hreverse :
          S.faceOfDart d =
            S.faceOfDart d.symm := by
        exact
          (OneEdgeTreeCotree.incident_faces_eq_of_isBridge
            S d hdBridge).symm

      have htailBridge :
          ∀ (z : V), z ∈ p.support →
            ∀ e : G.Dart, e.fst = z →
              G.IsBridge e.edge := by
        intro z hz e he

        apply hbridge z

        · simp only [SimpleGraph.Walk.support_cons,
            List.mem_cons]
          exact Or.inr hz

        · exact he

      have htail :
          S.faceOfDart d.symm =
            S.faceOfDart r := by
        apply ih htailBridge

        · simp [d]

        · exact hr

      exact hqd.trans (hreverse.trans htail)

end TreeContour

/-! ### Generic graph and permutation lemmas used by the single-chord model -/

namespace OneEdgeRotation
namespace PermCrossSplit

variable {α : Type*}

/-- If `p b = y`, then, when starting at `y`, every other point `a ≠ b`
in the same nontrivial cycle is reached before returning to `b`. -/
theorem firstPowIndex_lt_return_predecessor
    [Fintype α] [DecidableEq α]
    (p : Equiv.Perm α)
    (a b y : α)
    (hby : p b = y)
    (hab : a ≠ b)
    (hyb : p.SameCycle y b)
    (hya : p.SameCycle y a) :
    firstPowIndex p y a hya <
      firstPowIndex p y b hyb := by
  let n := firstPowIndex p y b hyb
  let m := firstPowIndex p y a hya

  have hn : (p ^ n) y = b := by
    simp [n]

  have hm : (p ^ m) y = a := by
    simp [m]

  have hybNe : y ≠ b := by
    intro hybEq

    have hfix : p b = b := by
      calc
        p b = y := hby
        _ = b := hybEq

    have hbaCycle : p.SameCycle b a := by
      simpa only [hybEq] using hya

    obtain ⟨k, hk⟩ :=
      hbaCycle.exists_nat_pow_eq

    have hpow :
        (p ^ k) b = b :=
      pow_apply_eq_self_of_apply_eq_self
        p hfix k

    have hba : b = a := hpow.symm.trans hk

    exact hab hba.symm

  have hyMove : p y ≠ y :=
    apply_ne_self_of_sameCycle_of_ne
      p hyb hybNe

  have hyMem :
      y ∈ (p.cycleOf y).support := by
    exact
      (Equiv.Perm.mem_support_cycleOf_iff' hyMove).2
        (Equiv.Perm.SameCycle.refl p y)

  have hreturn :
      (p ^ (n + 1)) y = y := by
    calc
      (p ^ (n + 1)) y =
          p ((p ^ n) y) := by
            rw [
              OneEdgeRotation.PermCrossSplice.pow_succ_apply
            ]
      _ = p b := by
            rw [hn]
      _ = y := hby

  have hdiv :
      (p.cycleOf y).support.card ∣ n + 1 :=
    ((p.isCycleOn_support_cycleOf y).pow_apply_eq hyMem).1
      hreturn

  have hcardPos :
      0 < (p.cycleOf y).support.card :=
    Finset.card_pos.mpr ⟨y, hyMem⟩

  have hcardLe :
      (p.cycleOf y).support.card ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) hdiv

  have hnCard :
      n < (p.cycleOf y).support.card :=
    firstPowIndex_lt_cycleCard
      p hyb hyMove

  have hcardEq :
      (p.cycleOf y).support.card = n + 1 := by
    omega

  have hmCard :
      m < (p.cycleOf y).support.card :=
    firstPowIndex_lt_cycleCard
      p hya hyMove

  have hmn : m ≤ n := by
    rw [hcardEq] at hmCard
    omega

  have hmne : m ≠ n := by
    intro hmnEq

    have habEq : a = b := by
      calc
        a = (p ^ m) y := hm.symm
        _ = (p ^ n) y := by
              rw [hmnEq]
        _ = b := hn

    exact hab habEq

  have hmnLt : m < n := by
    omega

  simpa only [m, n] using hmnLt

end PermCrossSplit
end OneEdgeRotation

namespace TreeContour

variable {V : Type u}

/-- A local sector bounded by `a,u,v` has one face when `a → u → v`
in the local rotation and every other outgoing dart in that sector is a
bridge. -/
theorem faceOfDart_reverse_eq_of_two_rotation_steps
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (S : RotationSystem G)
    (a u v : G.Dart)
    (hau : S.rotation a = u)
    (huv : S.rotation u = v)
    (hab : a ≠ u)
    (hav : a ≠ v)
    (huvNe : u ≠ v)
    (hbridge :
      ∀ q : G.Dart,
        q.fst = a.fst →
        q ≠ a →
        q ≠ u →
        G.IsBridge q.edge) :
    S.faceOfDart v.symm = S.faceOfDart a := by
  classical

  have hufst : u.fst = a.fst := by
    rw [← hau, S.rotation_fst]

  have hvfst : v.fst = a.fst := by
    rw [← huv, S.rotation_fst, hufst]

  have hvaCycle : S.rotation.SameCycle v a :=
    (S.sameCycle_iff_fst_eq v a).2 hvfst

  have hvuCycle : S.rotation.SameCycle v u :=
    (S.sameCycle_iff_fst_eq v u).2
      (hvfst.trans hufst.symm)

  have horder :
      _root_.GraphFormalization.FiveColor.OneEdgeRotation.PermCrossSplit.firstPowIndex
          S.rotation v a hvaCycle <
        _root_.GraphFormalization.FiveColor.OneEdgeRotation.PermCrossSplit.firstPowIndex
          S.rotation v u hvuCycle := by
    exact
      _root_.GraphFormalization.FiveColor.OneEdgeRotation.PermCrossSplit.firstPowIndex_lt_return_predecessor
        S.rotation
        a
        u
        v
        huv
        hab
        hvuCycle
        hvaCycle

  let n :=
    _root_.GraphFormalization.FiveColor.OneEdgeRotation.PermCrossSplit.firstPowIndex
      S.rotation v a hvaCycle

  have hn :
      (S.rotation ^ n) v = a := by
    simp [n]

  have hsegment :
      ∀ k : ℕ, k < n →
        G.IsBridge (((S.rotation ^ k) v).edge) := by
    intro k hk

    have hneA :
        (S.rotation ^ k) v ≠ a :=
      _root_.GraphFormalization.FiveColor.OneEdgeRotation.PermCrossSplit.firstPowIndex_min
        S.rotation
        v
        a
        hvaCycle
        (by simpa [n] using hk)

    have hneU :
        (S.rotation ^ k) v ≠ u := by
      apply
        _root_.GraphFormalization.FiveColor.OneEdgeRotation.PermCrossSplit.firstPowIndex_min
          S.rotation
          v
          u
          hvuCycle

      have hk' :
          k <
            _root_.GraphFormalization.FiveColor.OneEdgeRotation.PermCrossSplit.firstPowIndex
              S.rotation v a hvaCycle := by
        simpa [n] using hk

      exact lt_trans hk' horder

    apply hbridge

    · exact
        (rotation_pow_fst S v k).trans hvfst

    · exact hneA

    · exact hneU

  have hvBridge : G.IsBridge v.edge := by
    apply hbridge v hvfst

    · exact hav.symm

    · exact huvNe.symm

  calc
    S.faceOfDart v.symm =
        S.faceOfDart v := by
      exact
        OneEdgeTreeCotree.incident_faces_eq_of_isBridge
          S v hvBridge

    _ = S.faceOfDart ((S.rotation ^ n) v) := by
      exact
        (faceOfDart_rotation_pow_eq_of_bridges_before
          S v n hsegment).symm

    _ = S.faceOfDart a := congrArg S.faceOfDart hn

end TreeContour

/-! ### Delete the position-`1` chord and identify the single-chord graph -/

namespace CyclicFiveNeighbors
namespace InterlacedHostPathPairData
namespace InterlacedHostPathPreferredTreeData

variable
    {W : Type u}
    [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {R : RotationSystem H}
    {x : W}
    {hdeg : H.degree x = 5}
    {P : InterlacedHostPathPairData
      (cyclicFiveNeighborsOfDegreeEqFive R x hdeg)}

private noncomputable abbrev O49
    (_E : InterlacedHostPathPreferredTreeData R x hdeg P) :
    CyclicFiveNeighbors R x :=
  cyclicFiveNeighborsOfDegreeEqFive R x hdeg

/-- The target after deleting only the position-`1` chord. -/
noncomputable abbrev afterOneGraph
    (E : InterlacedHostPathPreferredTreeData R x hdeg P) :
    SimpleGraph W :=
  E.treeData.targetGraph.deleteEdges
    ({E.treeData.spokeOneDart.edge} : Set (Sym2 W))

/-- The inherited rotation after deleting only the position-`1` chord. -/
noncomputable def afterOneRotation
    (E : InterlacedHostPathPreferredTreeData R x hdeg P) :
    RotationSystem E.afterOneGraph := by
  classical
  letI : DecidableRel E.treeData.targetGraph.Adj :=
    Classical.decRel _
  exact
    OneEdgeRotation.rotationSystemAfterDartDeletion
      E.treeData.targetRotation
      E.treeData.spokeOneDart

/-- A target dart avoiding the position-`1` chord, regarded as a dart after
that chord is deleted. -/
noncomputable def afterOneDartOfTarget
    (E : InterlacedHostPathPreferredTreeData R x hdeg P)
    (q : E.treeData.targetGraph.Dart)
    (hqc : q ≠ E.treeData.spokeOneDart)
    (hqd : q ≠ E.treeData.spokeOneDart.symm) :
    E.afterOneGraph.Dart :=
  (OneEdgeRotation.deleteDartEdgeDartEquiv
      E.treeData.targetGraph
      E.treeData.spokeOneDart).symm
    ⟨q, hqc, hqd⟩

@[simp]
theorem afterOneDartOfTarget_host
    (E : InterlacedHostPathPreferredTreeData R x hdeg P)
    (q : E.treeData.targetGraph.Dart)
    (hqc : q ≠ E.treeData.spokeOneDart)
    (hqd : q ≠ E.treeData.spokeOneDart.symm) :
    (OneEdgeRotation.deleteDartEdgeDartEquiv
        E.treeData.targetGraph
        E.treeData.spokeOneDart
        (E.afterOneDartOfTarget q hqc hqd)).1 = q := by
  change
    ((OneEdgeRotation.deleteDartEdgeDartEquiv
        E.treeData.targetGraph
        E.treeData.spokeOneDart)
      ((OneEdgeRotation.deleteDartEdgeDartEquiv
          E.treeData.targetGraph
          E.treeData.spokeOneDart).symm
        ⟨q, hqc, hqd⟩)).1 = q

  exact
    congrArg Subtype.val
      ((OneEdgeRotation.deleteDartEdgeDartEquiv
          E.treeData.targetGraph
          E.treeData.spokeOneDart).apply_symm_apply
        ⟨q, hqc, hqd⟩)

@[simp]
theorem afterOneDartOfTarget_fst
    (E : InterlacedHostPathPreferredTreeData R x hdeg P)
    (q : E.treeData.targetGraph.Dart)
    (hqc : q ≠ E.treeData.spokeOneDart)
    (hqd : q ≠ E.treeData.spokeOneDart.symm) :
    (E.afterOneDartOfTarget q hqc hqd).fst = q.fst := by
  have h :=
    OneEdgeRotation.deleteDartEdgeDartEquiv_fst
      E.treeData.targetGraph E.treeData.spokeOneDart
      (E.afterOneDartOfTarget q hqc hqd)
  simpa using h

@[simp]
theorem afterOneDartOfTarget_snd
    (E : InterlacedHostPathPreferredTreeData R x hdeg P)
    (q : E.treeData.targetGraph.Dart)
    (hqc : q ≠ E.treeData.spokeOneDart)
    (hqd : q ≠ E.treeData.spokeOneDart.symm) :
    (E.afterOneDartOfTarget q hqc hqd).snd = q.snd := by
  have h :=
    OneEdgeRotation.deleteDartEdgeDartEquiv_snd
      E.treeData.targetGraph E.treeData.spokeOneDart
      (E.afterOneDartOfTarget q hqc hqd)
  simpa using h

/-- The position-`0` dart survives deletion of the position-`1` chord. -/
noncomputable def spokeZeroAfterOne
    (E : InterlacedHostPathPreferredTreeData R x hdeg P) :
    E.afterOneGraph.Dart :=
  E.afterOneDartOfTarget
    E.treeData.spokeZeroDart
    E.treeData.spokeZeroDart_ne_spokeOneDart
    E.treeData.spokeZeroDart_ne_spokeOneDart_symm

/-- The position-`2` tree dart survives deletion of the position-`1` chord. -/
noncomputable def centerTwoAfterOne
    (E : InterlacedHostPathPreferredTreeData R x hdeg P) :
    E.afterOneGraph.Dart := by
  have h2 := E.centerTwoTargetDart_nonPort
  exact
    E.afterOneDartOfTarget E.centerTwoTargetDart
      h2.2.2.1 h2.2.2.2

/-- The position-`3` tree dart survives deletion of the position-`1` chord. -/
noncomputable def centerThreeAfterOne
    (E : InterlacedHostPathPreferredTreeData R x hdeg P) :
    E.afterOneGraph.Dart := by
  have hc :
      E.centerThreeTargetDart ≠
        E.treeData.spokeOneDart := by
    intro h
    have hs := congrArg
      (fun q : E.treeData.targetGraph.Dart => q.snd) h
    exact
      order_val_ne_of_ne (O49 E)
        (i := 3) (j := 1) (by decide) hs

  have hd :
      E.centerThreeTargetDart ≠
        E.treeData.spokeOneDart.symm := by
    intro h
    have hf := congrArg
      (fun q : E.treeData.targetGraph.Dart => q.fst) h
    change x = ((O49 E).order 1).1 at hf
    exact ((O49 E).order 1).2.ne hf

  exact
    E.afterOneDartOfTarget E.centerThreeTargetDart hc hd

/-- The old target-rotation successor at the position-`1` endpoint survives
deletion of the position-`1` chord. -/
noncomputable def oneEndpointSuccessorAfterOne
    (E : InterlacedHostPathPreferredTreeData R x hdeg P) :
    E.afterOneGraph.Dart := by
  let y :=
    E.treeData.targetRotation.rotation
      E.treeData.spokeOneDart.symm
  have hy := E.rotation_spokeOneSymm_nonPort
  exact
    E.afterOneDartOfTarget y hy.2.2.1 hy.2.2.2

@[simp]
theorem spokeZeroAfterOne_fst
    (E : InterlacedHostPathPreferredTreeData R x hdeg P) :
    E.spokeZeroAfterOne.fst = x := by
  simp [spokeZeroAfterOne]

@[simp]
theorem centerTwoAfterOne_fst
    (E : InterlacedHostPathPreferredTreeData R x hdeg P) :
    E.centerTwoAfterOne.fst = x := by
  simp [centerTwoAfterOne]

@[simp]
theorem centerThreeAfterOne_fst
    (E : InterlacedHostPathPreferredTreeData R x hdeg P) :
    E.centerThreeAfterOne.fst = x := by
  simp [centerThreeAfterOne]

@[simp]
theorem oneEndpointSuccessorAfterOne_fst
    (E : InterlacedHostPathPreferredTreeData R x hdeg P) :
    E.oneEndpointSuccessorAfterOne.fst =
      ((O49 E).order 1).1 := by
  simp [oneEndpointSuccessorAfterOne]


/-- Deleting the position-`1` chord leaves exactly the tree plus the
position-`0` chord. -/
theorem afterOneGraph_eq_spanningTree_sup_zeroEdge
    (E : InterlacedHostPathPreferredTreeData R x hdeg P) :
    E.afterOneGraph =
      E.treeData.spanningTree ⊔
        SimpleGraph.edge x ((O49 E).order 0).1 := by
  classical

  have h1not :
      E.treeData.spokeOneDart.edge ∉
        E.treeData.spanningTree.edgeSet := by
    simpa [SimpleGraph.mem_edgeSet] using
      E.treeData.spoke1_not_mem

  have h10 :
      E.treeData.spokeOneDart.edge ≠
        E.treeData.spokeZeroDart.edge :=
    E.treeData.spokeOneDart_edge_ne_spokeZeroDart_edge

  have hx0 : x ≠ ((O49 E).order 0).1 :=
    ((O49 E).order 0).2.ne

  apply SimpleGraph.edgeSet_injective
  ext e

  simp [afterOneGraph, InterlacedHostPathTwoChordTreeData.targetGraph, twoChordExtension]

  constructor

  · intro he

    rcases he with he01 | he1

    · rcases he01 with heTree | heZero

      · exact Or.inl heTree.1

      · exact Or.inr heZero.1

    · exfalso
      apply he1.2

      exact
        he1.1.1.trans
          E.treeData.spokeOneDart_edge.symm

  · intro he

    rcases he with heTree | heZero

    · apply Or.inl
      apply Or.inl
      refine ⟨heTree, ?_⟩

      intro heEq

      apply h1not

      simpa [heEq] using heTree

    · apply Or.inl
      apply Or.inr
      refine ⟨heZero, ?_⟩

      intro heEq

      apply h10

      calc
        E.treeData.spokeOneDart.edge = e :=
          heEq.symm
        _ =
            s(
              x,
              ((cyclicFiveNeighborsOfDegreeEqFive
                R x hdeg).order 0).1
            ) :=
          heZero.1
        _ = E.treeData.spokeZeroDart.edge :=
          E.treeData.spokeZeroDart_edge.symm

/-! ### Bridges in a tree with one added chord -/

/-- Adding an edge whose endpoints are already reachable does not change the
reachability relation. -/
theorem reachable_sup_edge_iff_of_reachable
    {W : Type u} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W}
    {u v a b : W}
    (huv : G.Reachable u v) :
    (G ⊔ SimpleGraph.edge u v).Reachable a b ↔
      G.Reachable a b := by
  constructor

  · rintro ⟨p⟩
    induction p with
    | nil =>
        exact SimpleGraph.Reachable.refl _

    | @cons a c b hac p ih =>
        have hacReach : G.Reachable a c := by
          rw [SimpleGraph.sup_adj] at hac
          rcases hac with hac | hac
          · exact hac.reachable
          · have horient :=
              (SimpleGraph.edge_adj u v a c).mp hac
            rcases horient.1 with
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact huv
            · exact huv.symm

        exact hacReach.trans ih

  · intro hab
    exact
      SimpleGraph.Reachable.mono
        (show G ≤ G ⊔ SimpleGraph.edge u v from le_sup_left)
        hab

/-- A bridge of `G` remains a bridge after adding an edge whose endpoints lie
in one component of the bridge-deleted graph. -/
theorem isBridge_sup_edge_of_isBridge_of_deleted_reachable
    {G : SimpleGraph W}
    {u v : W}
    {e : Sym2 W}
    (he : G.IsBridge e)
    (hne : s(u, v) ≠ e)
    (huv :
      (G.deleteEdges ({e} : Set (Sym2 W))).Reachable u v) :
    (G ⊔ SimpleGraph.edge u v).IsBridge e := by
  revert he hne huv
  refine Sym2.inductionOn e ?_

  intro a b he hne huv

  have hab : G.Adj a b :=
    (SimpleGraph.isBridge_iff.mp he).1

  apply SimpleGraph.isBridge_iff.mpr
  constructor

  · rw [SimpleGraph.sup_adj]
    exact Or.inl hab

  · have hdelete :
        (G ⊔ SimpleGraph.edge u v).deleteEdges
            ({s(a, b)} : Set (Sym2 W)) =
          (G.deleteEdges
              ({s(a, b)} : Set (Sym2 W))) ⊔
            SimpleGraph.edge u v := by
      ext r t

      simp only [
        SimpleGraph.deleteEdges_adj,
        SimpleGraph.sup_adj,
        Set.mem_singleton_iff
      ]

      constructor

      · rintro ⟨hAdj, hneRT⟩

        rcases hAdj with hG | hUV

        · exact Or.inl ⟨hG, hneRT⟩

        · exact Or.inr hUV

      · rintro (hG | hUV)

        · exact ⟨Or.inl hG.1, hG.2⟩

        · refine ⟨Or.inr hUV, ?_⟩
          intro hrtEq

          apply hne

          rw [SimpleGraph.edge_adj] at hUV

          rcases hUV with ⟨horient, _hrtNe⟩

          rcases horient with
            ⟨hr, ht⟩ | ⟨hr, ht⟩

          · subst r
            subst t
            exact hrtEq

          · subst r
            subst t

            calc
              s(u, v) = s(v, u) := Sym2.eq_swap
              _ = s(a, b) := hrtEq

    rw [hdelete]

    rw [reachable_sup_edge_iff_of_reachable huv]

    exact
      (SimpleGraph.isBridge_iff.mp he).2

/-- The first return path, transferred to the selected spanning tree. -/
noncomputable def return02WalkInTree
    (E : InterlacedHostPathPreferredTreeData R x hdeg P) :
    E.treeData.spanningTree.Walk
      ((O49 E).order 0).1 x := by
  classical

  let w : H.Walk ((O49 E).order 0).1 x :=
    (P.return02Path (O49 E) :
      H.Path ((O49 E).order 0).1 x)

  let t : H.Walk x ((O49 E).order 1).1 :=
    ((P.return13Path (O49 E) :
        H.Path ((O49 E).order 1).1 x) :
      H.Walk ((O49 E).order 1).1 x).reverse

  exact
    w.transfer E.treeData.spanningTree (by
      intro e he

      induction e using Sym2.inductionOn with
      | _ a b =>
          apply E.openedSpine_le

          change
            (P.openedRibbonSpineWalk
              (O49 E)).toSubgraph.Adj a b

          rw [
            SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges
          ]

          have hAppend :
              s(a, b) ∈ w.edges ∨
                s(a, b) ∈ t.edges := Or.inl he

          change
            s(a, b) ∈ (w.append t).edges

          simpa using hAppend)


/-- Every tree dart outside the first return path remains a bridge after the
position-`0` chord is added. -/
theorem singleChord_isBridge_of_treeDart_not_mem_return02
    (E : InterlacedHostPathPreferredTreeData R x hdeg P)
    (q : E.treeData.spanningTree.Dart)
    (hq :
      q.edge ∉
        ((P.return02Path (O49 E) :
            H.Path ((O49 E).order 0).1 x) :
          H.Walk ((O49 E).order 0).1 x).edges) :
    (E.treeData.spanningTree ⊔
        SimpleGraph.edge x ((O49 E).order 0).1).IsBridge
      q.edge := by
  classical

  have hTreeBridge :
      E.treeData.spanningTree.IsBridge q.edge :=
    TreeContour.dart_isBridge_of_isTree
      E.treeData.spanningTree_isTree
      q

  have hChordNe :
      s(x, ((O49 E).order 0).1) ≠ q.edge := by
    intro hEq

    apply E.treeData.spoke0_not_mem

    have hmem :
        q.edge ∈
          E.treeData.spanningTree.edgeSet := by
      simp

    have hzero :
        s(x, ((O49 E).order 0).1) ∈
          E.treeData.spanningTree.edgeSet := by
      rw [hEq]
      exact hmem

    simpa [SimpleGraph.mem_edgeSet] using hzero

  let w :
      E.treeData.spanningTree.Walk
        ((O49 E).order 0).1 x :=
    return02WalkInTree E

  have hwAvoid :
      q.edge ∉ w.edges := by
    simpa [
      w,
      return02WalkInTree
    ] using hq

  have hReach :
      (E.treeData.spanningTree.deleteEdges
          ({q.edge} : Set (Sym2 W))).Reachable
        x ((O49 E).order 0).1 := by
    exact
      ⟨(w.toDeleteEdge q.edge hwAvoid).reverse⟩

  exact
    isBridge_sup_edge_of_isBridge_of_deleted_reachable
      hTreeBridge
      hChordNe
      hReach



/-- A vertex of `path13` is outside the support of the first return path. -/
theorem not_mem_return02_support_of_mem_path13_support
    (E : InterlacedHostPathPreferredTreeData R x hdeg P)
    {z : W}
    (hz : z ∈ P.path13.support) :
    z ∉
      ((P.return02Path (O49 E) :
          H.Path ((O49 E).order 0).1 x) :
        H.Walk ((O49 E).order 0).1 x).support := by
  intro hzReturn

  have hzCases :
      z ∈ P.path02.support ∨ z = x := by
    simpa [return02Path] using hzReturn

  rcases hzCases with hz02 | hzx

  · exact
      Set.disjoint_left.mp P.supports_disjoint
        hz02 hz

  · subst z
    exact P.center_not_mem_path13 hz


/-- Every dart incident with the second internal path is a bridge in the
single-chord graph. -/
theorem singleChord_isBridge_of_mem_path13_support
    (E : InterlacedHostPathPreferredTreeData R x hdeg P)
    {z : W}
    (hz : z ∈ P.path13.support)
    (q :
      (E.treeData.spanningTree ⊔
        SimpleGraph.edge x ((O49 E).order 0).1).Dart)
    (hqfst : q.fst = z) :
    (E.treeData.spanningTree ⊔
        SimpleGraph.edge x ((O49 E).order 0).1).IsBridge
      q.edge := by
  classical

  have hAdj := q.adj
  rw [SimpleGraph.sup_adj] at hAdj

  rcases hAdj with hTree | hChord

  · let qt : E.treeData.spanningTree.Dart :=
      ⟨q.toProd, hTree⟩

    have hnot :
        qt.edge ∉
          ((P.return02Path (O49 E) :
              H.Path ((O49 E).order 0).1 x) :
            H.Walk ((O49 E).order 0).1 x).edges := by
      intro hedge

      have hzReturn :
          z ∈
            ((P.return02Path (O49 E) :
                H.Path ((O49 E).order 0).1 x) :
              H.Walk ((O49 E).order 0).1 x).support := by
        rw [
          SimpleGraph.Walk.mem_support_iff_exists_mem_edges
        ]

        refine Or.inr ⟨qt.edge, hedge, ?_⟩

        simp [
          qt,
          SimpleGraph.Dart.edge,
          hqfst
        ]

      exact
        (not_mem_return02_support_of_mem_path13_support
          E hz) hzReturn

    have hBridge :
        (E.treeData.spanningTree ⊔
            SimpleGraph.edge x ((O49 E).order 0).1).IsBridge
          qt.edge :=
      singleChord_isBridge_of_treeDart_not_mem_return02
        E qt hnot

    simpa [
      qt,
      SimpleGraph.Dart.edge
    ] using hBridge

  · have horient :=
      (SimpleGraph.edge_adj
        x
        ((O49 E).order 0).1
        q.fst
        q.snd).mp hChord

    rcases horient.1 with
      ⟨hqx, _⟩ | ⟨hq0, _⟩

    · have hzx : z = x :=
        hqfst.symm.trans hqx

      have hxSupport :
          x ∈ P.path13.support := by
        exact
          Eq.mp
            (congrArg
              (fun t : W =>
                t ∈ P.path13.support)
              hzx)
            hz

      exact
        (P.center_not_mem_path13 hxSupport).elim

    · have hz0 :
          z = ((O49 E).order 0).1 :=
        hqfst.symm.trans hq0

      have hzeroSupport :
          ((O49 E).order 0).1 ∈
            P.path02.support := by
        simp

      have hzeroNotPath13 :
          ((O49 E).order 0).1 ∉
            P.path13.support := by
        intro hbad

        exact
          Set.disjoint_left.mp P.supports_disjoint
            hzeroSupport hbad

      have hzeroInPath13 :
          ((O49 E).order 0).1 ∈
            P.path13.support := by
        exact
          Eq.mp
            (congrArg
              (fun t : W =>
                t ∈ P.path13.support)
              hz0)
            hz

      exact
        (hzeroNotPath13 hzeroInPath13).elim

/-- The second internal path, transferred to the single-chord graph. -/
noncomputable def path13WalkInSingleChord
    (E : InterlacedHostPathPreferredTreeData R x hdeg P) :
    (E.treeData.spanningTree ⊔
      SimpleGraph.edge x ((O49 E).order 0).1).Walk
        ((O49 E).order 1).1
        ((O49 E).order 3).1 := by
  classical

  exact
    P.path13.transfer
      (E.treeData.spanningTree ⊔
        SimpleGraph.edge x ((O49 E).order 0).1) (by
        intro e he

        induction e using Sym2.inductionOn with
        | _ a b =>
            rw [SimpleGraph.mem_edgeSet]
            rw [SimpleGraph.sup_adj]

            apply Or.inl

            apply E.openedSpine_le

            change
              (P.openedRibbonSpineWalk
                (O49 E)).toSubgraph.Adj a b

            rw [
              SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges
            ]

            let w02 :
                H.Walk ((O49 E).order 0).1 x :=
              (P.return02Path (O49 E) :
                H.Path ((O49 E).order 0).1 x)

            let w13 :
                H.Walk x ((O49 E).order 1).1 :=
              ((P.return13Path (O49 E) :
                  H.Path ((O49 E).order 1).1 x) :
                H.Walk
                  ((O49 E).order 1).1 x).reverse

            change
              s(a, b) ∈ (w02.append w13).edges

            have h13Expanded :
                s(a, b) ∈ P.path13.edges ∨
                  ((a = ((O49 E).order 3).1 ∧ b = x) ∨
                   (a = x ∧
                    b = ((O49 E).order 3).1)) := Or.inl he

            have h13 :
                s(a, b) ∈
                  ((P.return13Path (O49 E) :
                      H.Path ((O49 E).order 1).1 x) :
                    H.Walk
                      ((O49 E).order 1).1 x).edges := by
              simpa [return13Path] using h13Expanded

            have h13rev :
                s(a, b) ∈ w13.edges := by
              simpa [w13] using h13

            have hAppend :
                s(a, b) ∈ w02.edges ∨
                  s(a, b) ∈ w13.edges :=
              Or.inr h13rev

            simpa using hAppend)

/-- The single-chord bridge statement, transported to `afterOneGraph`. -/
theorem afterOne_isBridge_of_mem_path13_support
    (E : InterlacedHostPathPreferredTreeData R x hdeg P)
    {z : W}
    (hz : z ∈ P.path13.support)
    (q : E.afterOneGraph.Dart)
    (hqfst : q.fst = z) :
    E.afterOneGraph.IsBridge q.edge := by
  classical

  let K : SimpleGraph W :=
    E.treeData.spanningTree ⊔
      SimpleGraph.edge x ((O49 E).order 0).1

  have hK :
      E.afterOneGraph = K := by
    simpa [K] using
      afterOneGraph_eq_spanningTree_sup_zeroEdge E

  let qK : K.Dart :=
    ⟨q.toProd, by
      rw [← hK]
      exact q.adj⟩

  have hqKfst :
      qK.fst = z := by
    simpa [qK] using hqfst

  have hBridgeK :
      K.IsBridge qK.edge := by
    dsimp [K]
    exact
      singleChord_isBridge_of_mem_path13_support
        E hz qK hqKfst

  have hBridgeAfter :
      E.afterOneGraph.IsBridge qK.edge := by
    exact
      Eq.mpr
        (congrArg
          (fun G : SimpleGraph W =>
            G.IsBridge qK.edge)
          hK)
        hBridgeK

  simpa [qK] using hBridgeAfter

/-- The transferred `path13` in the actual once-deleted graph.

This definition transfers the original path directly to `afterOneGraph`,
rather than transporting a walk through an equality of graph indices.
Consequently, its support reduces directly to `P.path13.support`.
-/
noncomputable def path13WalkAfterOne
    (E : InterlacedHostPathPreferredTreeData R x hdeg P) :
    E.afterOneGraph.Walk
      ((O49 E).order 1).1
      ((O49 E).order 3).1 := by
  classical

  exact
    P.path13.transfer E.afterOneGraph (by
      intro e he

      induction e using Sym2.inductionOn with
      | _ a b =>
          rw [SimpleGraph.mem_edgeSet]

          rw [
            E.afterOneGraph_eq_spanningTree_sup_zeroEdge
          ]

          rw [SimpleGraph.sup_adj]

          apply Or.inl

          apply E.openedSpine_le

          change
            (P.openedRibbonSpineWalk
              (O49 E)).toSubgraph.Adj a b

          rw [
            SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges
          ]

          let w02 :
              H.Walk ((O49 E).order 0).1 x :=
            (P.return02Path (O49 E) :
              H.Path ((O49 E).order 0).1 x)

          let w13 :
              H.Walk x ((O49 E).order 1).1 :=
            ((P.return13Path (O49 E) :
                H.Path ((O49 E).order 1).1 x) :
              H.Walk
                ((O49 E).order 1).1 x).reverse

          change
            s(a, b) ∈ (w02.append w13).edges

          have h13Expanded :
              s(a, b) ∈ P.path13.edges ∨
                ((a = ((O49 E).order 3).1 ∧ b = x) ∨
                 (a = x ∧
                    b = ((O49 E).order 3).1)) := Or.inl he

          have h13 :
              s(a, b) ∈
                ((P.return13Path (O49 E) :
                    H.Path ((O49 E).order 1).1 x) :
                  H.Walk
                    ((O49 E).order 1).1 x).edges := by
            simpa [return13Path] using h13Expanded

          have h13rev :
              s(a, b) ∈ w13.edges := by
            simpa [w13] using h13

          have hAppend :
              s(a, b) ∈ w02.edges ∨
                s(a, b) ∈ w13.edges :=
            Or.inr h13rev

          simpa using hAppend)
/-! ### The two surviving centre steps -/

/-- In the once-deleted rotation, position `0` is followed directly by
position `2`. -/
theorem afterOneRotation_zero_to_two
    (E : InterlacedHostPathPreferredTreeData R x hdeg P) :
    E.afterOneRotation.rotation E.spokeZeroAfterOne =
      E.centerTwoAfterOne := by
  classical

  letI : DecidableRel E.treeData.targetGraph.Adj :=
    Classical.decRel _

  let F :=
    OneEdgeRotation.deleteDartEdgeDartEquiv
      E.treeData.targetGraph
      E.treeData.spokeOneDart

  apply F.injective
  apply Subtype.ext

  change
    (F
      (OneEdgeRotation.deletedRotationPerm
        E.treeData.targetRotation
        E.treeData.spokeOneDart
        E.spokeZeroAfterOne)).1 =
      (F E.centerTwoAfterOne).1

  rw [
    OneEdgeRotation.deleteDartEdgeDartEquiv_deletedRotationPerm
      E.treeData.targetRotation
      E.treeData.spokeOneDart
      E.spokeZeroAfterOne
  ]

  rw [
    OneEdgeRotation.eraseDartPairPerm_rotation_apply_val
      E.treeData.targetRotation
      E.treeData.spokeOneDart
      (F E.spokeZeroAfterOne)
  ]

  have hFzero :
      (F E.spokeZeroAfterOne).1 =
        E.treeData.spokeZeroDart := by
    simpa [
      F,
      spokeZeroAfterOne
    ] using
      (afterOneDartOfTarget_host
        E
        E.treeData.spokeZeroDart
        E.treeData.spokeZeroDart_ne_spokeOneDart
        E.treeData.spokeZeroDart_ne_spokeOneDart_symm)

  have h2 :=
    E.centerTwoTargetDart_nonPort

  have hFtwo :
      (F E.centerTwoAfterOne).1 =
        E.centerTwoTargetDart := by
    simpa [
      F,
      centerTwoAfterOne
    ] using
      (afterOneDartOfTarget_host
        E
        E.centerTwoTargetDart
        h2.2.2.1
        h2.2.2.2)

  rw [hFzero, hFtwo]

  rw [E.targetRotation_zero_to_one]

  simp only

  exact E.targetRotation_one_to_two

/-- The surviving positions `2` and `3` remain consecutive after deleting
position `1`. -/
theorem afterOneRotation_two_to_three
    (E : InterlacedHostPathPreferredTreeData R x hdeg P) :
    E.afterOneRotation.rotation E.centerTwoAfterOne =
      E.centerThreeAfterOne := by
  classical

  letI : DecidableRel E.treeData.targetGraph.Adj :=
    Classical.decRel _

  let F :=
    OneEdgeRotation.deleteDartEdgeDartEquiv
      E.treeData.targetGraph
      E.treeData.spokeOneDart

  have h2 := E.centerTwoTargetDart_nonPort

  have hc :
      E.centerThreeTargetDart ≠
        E.treeData.spokeOneDart := by
    intro h

    have hs :=
      congrArg
        (fun q : E.treeData.targetGraph.Dart =>
          q.snd)
        h

    exact
      order_val_ne_of_ne
        (O49 E)
        (i := 3)
        (j := 1)
        (by decide)
        hs

  have hd :
      E.centerThreeTargetDart ≠
        E.treeData.spokeOneDart.symm := by
    intro h

    have hf :=
      congrArg
        (fun q : E.treeData.targetGraph.Dart =>
          q.fst)
        h

    change
      x = ((O49 E).order 1).1 at hf

    exact
      ((O49 E).order 1).2.ne hf

  apply F.injective
  apply Subtype.ext

  change
    (F
      (OneEdgeRotation.deletedRotationPerm
        E.treeData.targetRotation
        E.treeData.spokeOneDart
        E.centerTwoAfterOne)).1 =
      (F E.centerThreeAfterOne).1

  rw [
    OneEdgeRotation.deleteDartEdgeDartEquiv_deletedRotationPerm
      E.treeData.targetRotation
      E.treeData.spokeOneDart
      E.centerTwoAfterOne
  ]

  rw [
    OneEdgeRotation.eraseDartPairPerm_rotation_apply_val
      E.treeData.targetRotation
      E.treeData.spokeOneDart
      (F E.centerTwoAfterOne)
  ]

  have hFtwo :
      (F E.centerTwoAfterOne).1 =
        E.centerTwoTargetDart := by
    simpa [
      F,
      centerTwoAfterOne
    ] using
      (afterOneDartOfTarget_host
        E
        E.centerTwoTargetDart
        h2.2.2.1
        h2.2.2.2)

  have hFthree :
      (F E.centerThreeAfterOne).1 =
        E.centerThreeTargetDart := by
    simpa [
      F,
      centerThreeAfterOne
    ] using
      (afterOneDartOfTarget_host
        E
        E.centerThreeTargetDart
        hc
        hd)

  rw [hFtwo, hFthree]

  rw [E.targetRotation_two_to_three]

  simp only [
    if_neg hc,
    if_neg hd
  ]

/-! ### All non-core centre darts are bridges -/

/-- A tree edge incident with the centre and different from the position-`2`
edge is absent from the first return path. -/
theorem treeDart_fst_center_not_mem_return02_of_ne_centerTwo
    (E : InterlacedHostPathPreferredTreeData R x hdeg P)
    (q : E.treeData.spanningTree.Dart)
    (hqfst : q.fst = x)
    (hqTwo :
      q ≠
        ⟨(x, ((O49 E).order 2).1),
          E.spanningTree_adj_center_two⟩) :
    q.edge ∉
      ((P.return02Path (O49 E) :
          H.Path ((O49 E).order 0).1 x) :
        H.Walk ((O49 E).order 0).1 x).edges := by
  classical
  intro hedge

  have hedgeCases :
      q.edge ∈ P.path02.edges ∨
        q.edge = s(((O49 E).order 2).1, x) := by
    simpa [return02Path] using hedge

  rcases hedgeCases with hedgePath | hedgeLast

  · apply P.center_not_mem_path02

    rw [
      SimpleGraph.Walk.mem_support_iff_exists_mem_edges
    ]

    refine Or.inr ⟨q.edge, hedgePath, ?_⟩

    simp [
      SimpleGraph.Dart.edge,
      hqfst
    ]

  · have horient :
        q.toProd =
            (x, ((O49 E).order 2).1) ∨
          q.toProd =
            (((O49 E).order 2).1, x) := by
      simpa [
        SimpleGraph.Dart.edge,
        Sym2.eq_swap
      ] using hedgeLast

    rcases horient with hforward | hreverse

    · apply hqTwo
      apply SimpleGraph.Dart.toProd_injective
      simpa using hforward

    · have hqfstTwo :
          q.fst = ((O49 E).order 2).1 := congrArg Prod.fst hreverse

      have hqsndX :
          q.snd = x := congrArg Prod.snd hreverse

      have hEqual :
          q.fst = q.snd := hqfst.trans hqsndX.symm

      exact (q.fst_ne_snd hEqual).elim

/-- Every once-deleted dart leaving the centre, except the position-`0` chord
and the position-`2` return edge, is a bridge. -/
theorem afterOne_center_isBridge_of_ne_zero_two
    (E : InterlacedHostPathPreferredTreeData R x hdeg P)
    (q : E.afterOneGraph.Dart)
    (hqfst : q.fst = x)
    (hqZero : q ≠ E.spokeZeroAfterOne)
    (hqTwo : q ≠ E.centerTwoAfterOne) :
    E.afterOneGraph.IsBridge q.edge := by
  classical

  let K : SimpleGraph W :=
    E.treeData.spanningTree ⊔
      SimpleGraph.edge x ((O49 E).order 0).1

  have hGraph :
      E.afterOneGraph = K := by
    simpa [K] using
      E.afterOneGraph_eq_spanningTree_sup_zeroEdge

  have hAdjK :
      K.Adj q.fst q.snd := by
    exact
      Eq.mp
        (congrArg
          (fun G : SimpleGraph W =>
            G.Adj q.fst q.snd)
          hGraph)
        q.adj

  dsimp [K] at hAdjK
  rw [SimpleGraph.sup_adj] at hAdjK

  rcases hAdjK with hTree | hChord

  · let qt : E.treeData.spanningTree.Dart :=
      ⟨q.toProd, hTree⟩

    have qtNeTwo :
        qt ≠
          ⟨(x, ((O49 E).order 2).1),
            E.spanningTree_adj_center_two⟩ := by
      intro hqt

      apply hqTwo
      apply SimpleGraph.Dart.toProd_injective

      have hprod :=
        congrArg
          SimpleGraph.Dart.toProd
          hqt

      simpa [
        qt,
        centerTwoAfterOne,
        afterOneDartOfTarget,
        treeDartToTarget
      ] using hprod

    have hnot :
        qt.edge ∉
          ((P.return02Path (O49 E) :
              H.Path ((O49 E).order 0).1 x) :
            H.Walk ((O49 E).order 0).1 x).edges :=
      treeDart_fst_center_not_mem_return02_of_ne_centerTwo
        E qt hqfst qtNeTwo

    have hBridgeSingle :
        (E.treeData.spanningTree ⊔
            SimpleGraph.edge x ((O49 E).order 0).1).IsBridge
          qt.edge :=
      singleChord_isBridge_of_treeDart_not_mem_return02
        E qt hnot

    let e : Sym2 W := q.edge

    have hBridgeK :
        K.IsBridge e := by
      simpa [
        K,
        e,
        qt,
        SimpleGraph.Dart.edge
      ] using hBridgeSingle

    have hBridgeAfter :
        E.afterOneGraph.IsBridge e := by
      simpa [hGraph] using hBridgeK

    simpa [e] using hBridgeAfter

  · exfalso
    apply hqZero
    apply SimpleGraph.Dart.toProd_injective

    have horient :=
      (SimpleGraph.edge_adj
        x
        ((O49 E).order 0).1
        q.fst
        q.snd).mp hChord

    rcases horient.1 with hforward | hreverse

    · have hqProd :
          q.toProd =
            (x, ((O49 E).order 0).1) := by
        apply Prod.ext

        · exact hforward.1

        · exact hforward.2

      have hZeroFst :
          E.spokeZeroAfterOne.fst = x := E.spokeZeroAfterOne_fst

      have hZeroSnd :
          E.spokeZeroAfterOne.snd =
            ((O49 E).order 0).1 := by
        simp [spokeZeroAfterOne]

      have hzeroProd :
          E.spokeZeroAfterOne.toProd =
            (x, ((O49 E).order 0).1) := by
        apply Prod.ext

        · exact hZeroFst

        · exact hZeroSnd

      exact hqProd.trans hzeroProd.symm

    · exfalso

      have hbad :
          x = ((O49 E).order 0).1 :=
        hqfst.symm.trans hreverse.1

      exact
        ((O49 E).order 0).2.ne hbad

/-! ### Face propagation along the bridge branch -/

/-- The position-`1` endpoint successor and the reverse position-`3` dart
represent the same face after the position-`1` chord is deleted. -/
theorem afterOneFace_oneSuccessor_eq_centerThreeSymm
    (E : InterlacedHostPathPreferredTreeData R x hdeg P) :
    E.afterOneRotation.faceOfDart E.oneEndpointSuccessorAfterOne =
      E.afterOneRotation.faceOfDart E.centerThreeAfterOne.symm := by
  classical
  letI : DecidableRel E.afterOneGraph.Adj :=
    Classical.decRel _

  let w := E.path13WalkAfterOne

  apply
    TreeContour.faceOfDart_eq_of_walk_of_all_incident_isBridge
      E.afterOneRotation w

  · intro z hz q hq

    have hz13 : z ∈ P.path13.support := by
      simpa [w, path13WalkAfterOne,
        path13WalkInSingleChord] using hz

    exact
      E.afterOne_isBridge_of_mem_path13_support
        hz13 q hq

  · exact E.oneEndpointSuccessorAfterOne_fst

  · simp [centerThreeAfterOne]

/-- The reverse position-`3` dart and the position-`0` chord represent the
same face in the once-deleted graph. -/
theorem afterOneFace_centerThreeSymm_eq_spokeZero
    (E : InterlacedHostPathPreferredTreeData R x hdeg P) :
    E.afterOneRotation.faceOfDart E.centerThreeAfterOne.symm =
      E.afterOneRotation.faceOfDart E.spokeZeroAfterOne := by
  classical
  letI : DecidableRel E.afterOneGraph.Adj :=
    Classical.decRel _

  apply
    TreeContour.faceOfDart_reverse_eq_of_two_rotation_steps
      E.afterOneRotation
      E.spokeZeroAfterOne
      E.centerTwoAfterOne
      E.centerThreeAfterOne

  · exact E.afterOneRotation_zero_to_two
  · exact E.afterOneRotation_two_to_three

  · intro h
    have hs := congrArg
      (fun q : E.afterOneGraph.Dart => q.snd) h
    change ((O49 E).order 0).1 =
      ((O49 E).order 2).1 at hs
    exact
      order_val_ne_of_ne (O49 E)
        (i := 0) (j := 2) (by decide) hs

  · intro h
    have hs := congrArg
      (fun q : E.afterOneGraph.Dart => q.snd) h
    change ((O49 E).order 0).1 =
      ((O49 E).order 3).1 at hs
    exact
      order_val_ne_of_ne (O49 E)
        (i := 0) (j := 3) (by decide) hs

  · intro h
    have hs := congrArg
      (fun q : E.afterOneGraph.Dart => q.snd) h
    change ((O49 E).order 2).1 =
      ((O49 E).order 3).1 at hs
    exact
      order_val_ne_of_ne (O49 E)
        (i := 2) (j := 3) (by decide) hs

  · intro q hqfst hqZero hqTwo
    exact
      E.afterOne_center_isBridge_of_ne_zero_two
        q hqfst hqZero hqTwo

/-- The two surviving darts needed for the forward arc lie in one face of the
once-deleted graph. -/
theorem afterOneFace_spokeZero_eq_oneSuccessor
    (E : InterlacedHostPathPreferredTreeData R x hdeg P) :
    E.afterOneRotation.faceOfDart E.spokeZeroAfterOne =
      E.afterOneRotation.faceOfDart E.oneEndpointSuccessorAfterOne := by
  exact
    E.afterOneFace_centerThreeSymm_eq_spokeZero.symm.trans
      E.afterOneFace_oneSuccessor_eq_centerThreeSymm.symm

/-! ### Return to the cross-swapped target permutation -/

/-- In the cross-swapped target permutation obtained by opening only the
position-`1` chord, the position-`1` dart is followed by its non-port endpoint
successor. -/
theorem crossSwappedOne_apply_spokeOne
    (E : InterlacedHostPathPreferredTreeData R x hdeg P) :
    OneEdgeRotation.crossSwappedOldFacePerm
        E.treeData.targetRotation
        E.treeData.spokeOneDart
        E.treeData.spokeOneDart =
      E.treeData.targetRotation.rotation
        E.treeData.spokeOneDart.symm := by
  classical

  rw [OneEdgeRotation.crossSwappedOldFacePerm_apply]
  rw [E.treeData.targetRotation.facePerm_apply]

  have hy := E.rotation_spokeOneSymm_nonPort

  exact
    Equiv.swap_apply_of_ne_of_ne
      hy.2.2.1 hy.2.2.2

/-- The position-`0` dart and the endpoint successor of position `1` lie in
one cross-swapped target cycle. -/
theorem crossSwappedOne_spokeZero_sameCycle_oneSuccessor
    (E : InterlacedHostPathPreferredTreeData R x hdeg P) :
    (OneEdgeRotation.crossSwappedOldFacePerm
        E.treeData.targetRotation
        E.treeData.spokeOneDart).SameCycle
      E.treeData.spokeZeroDart
      (E.treeData.targetRotation.rotation
        E.treeData.spokeOneDart.symm) := by
  classical
  letI : DecidableRel E.treeData.targetGraph.Adj :=
    Classical.decRel _
  letI : DecidableRel E.afterOneGraph.Adj :=
    Classical.decRel _

  have hDeleted :
      E.afterOneRotation.facePerm.SameCycle
        E.spokeZeroAfterOne
        E.oneEndpointSuccessorAfterOne := Quotient.exact
      E.afterOneFace_spokeZero_eq_oneSuccessor

  have hMapped :=
    (OneEdgeRotation.deletedFace_sameCycle_iff_crossSwappedOld
      E.treeData.targetRotation
      E.treeData.spokeOneDart
      E.spokeZeroAfterOne
      E.oneEndpointSuccessorAfterOne).1 hDeleted

  simpa [
    afterOneRotation,
    spokeZeroAfterOne,
    oneEndpointSuccessorAfterOne
  ] using hMapped

/-- The forward port lies on the required arc of the preferred tree. -/
theorem preferredTreeForwardArc
    (E : InterlacedHostPathPreferredTreeData R x hdeg P) :
    PreferredTreeForwardArc E := by
  classical
  letI : DecidableRel E.treeData.targetGraph.Adj :=
    Classical.decRel _
  letI : Fintype E.treeData.targetGraph.Dart :=
    Fintype.ofFinite _

  let q : Equiv.Perm E.treeData.targetGraph.Dart :=
    OneEdgeRotation.crossSwappedOldFacePerm
      E.treeData.targetRotation
      E.treeData.spokeOneDart

  let y : E.treeData.targetGraph.Dart :=
    E.treeData.targetRotation.rotation
      E.treeData.spokeOneDart.symm

  have hAY : q.SameCycle E.treeData.spokeZeroDart y := by
    simpa [q, y] using
      E.crossSwappedOne_spokeZero_sameCycle_oneSuccessor

  have hCY : q.SameCycle E.treeData.spokeOneDart y := by
    apply
      OneEdgeRotation.PermCrossSplice.sameCycle_of_nat_pow_eq
        q (n := 1)
    simpa [q, y] using E.crossSwappedOne_apply_spokeOne

  have hAC :
      q.SameCycle
        E.treeData.spokeZeroDart
        E.treeData.spokeOneDart :=
    hAY.trans hCY.symm

  change
    (Equiv.swap E.treeData.spokeZeroDart
          E.treeData.spokeZeroDart.symm *
        E.treeData.openedFacePerm).SameCycle
      E.treeData.spokeZeroDart
      E.treeData.spokeOneDart

  change
    (Equiv.swap E.treeData.spokeZeroDart
          E.treeData.spokeZeroDart.symm *
      (Equiv.swap E.treeData.spokeZeroDart
          E.treeData.spokeZeroDart.symm *
        (Equiv.swap E.treeData.spokeOneDart
            E.treeData.spokeOneDart.symm *
          E.treeData.targetRotation.facePerm))).SameCycle
      E.treeData.spokeZeroDart
      E.treeData.spokeOneDart

  simpa [q, OneEdgeRotation.crossSwappedOldFacePerm,
    mul_assoc] using hAC

end InterlacedHostPathPreferredTreeData
end InterlacedHostPathPairData

/-- The preferred tree satisfies the port-placement condition. -/
theorem interlacedPreferredTreePortPlacement :
    CyclicFiveNeighbors.InterlacedPreferredTreePortPlacementPrinciple.{u} := by
  apply
    _root_.GraphFormalization.FiveColor.CyclicFiveNeighbors.InterlacedHostPathPairData.InterlacedHostPathPreferredTreeData.preferredTreePortPlacement_of_forwardArc

  intro W instFW instDW H instAdj R x hdeg P E

  exact
    _root_.GraphFormalization.FiveColor.CyclicFiveNeighbors.InterlacedHostPathPairData.InterlacedHostPathPreferredTreeData.preferredTreeForwardArc E

end CyclicFiveNeighbors

/-- Every finite componentwise plane graph is five-colorable. -/
theorem componentwisePlane_fiveColorable
    {V : Type u}
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : ComponentwisePlane G) :
    FiveColorable G := by
  exact
    componentwisePlane_fiveColorable_of_preferredTreePortPlacement
      CyclicFiveNeighbors.interlacedPreferredTreePortPlacement
      hG

/-- A proper coloring with values in `Fin 5`. -/
noncomputable def fiveColoring_of_componentwisePlane
    {V : Type u}
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : ComponentwisePlane G) :
    G.Coloring (Fin 5) :=
  Classical.choice
    (componentwisePlane_fiveColorable hG)

end FiveColor

namespace IsPlanar

/--
Every finite planar simple graph is five-colourable.

This is the canonical public form of the project-level five-colour theorem.
-/
theorem fiveColorable
    {V : Type u}
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsPlanar G) :
    G.Colorable 5 := by
  exact
    FiveColor.componentwisePlane_fiveColorable hG

/-- Data-producing form of the finite five-colour theorem. -/
noncomputable def fiveColoring
    {V : Type u}
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsPlanar G) :
    G.Coloring (Fin 5) :=
  FiveColor.fiveColoring_of_componentwisePlane hG

end IsPlanar

/-
In the degree-five case, a failure of both Kempe interchanges would give disjoint
paths joining alternating pairs of neighbors. The Euler obstruction excludes
these paths. Apply the connected result separately to each component.
-/
theorem fiveColorable_of_isPlanar
    {V : Type u}
    [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : IsPlanar G) :
    G.Colorable 5 := IsPlanar.fiveColorable hG

/-- A five-colouring obtained by choosing a witness of five-colourability. -/
noncomputable def fiveColoring_of_isPlanar
    {V : Type u}
    [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : IsPlanar G) :
    G.Coloring (Fin 5) :=
  IsPlanar.fiveColoring hG

end GraphFormalization
