import GraphFormalization.Coloring.FiveColor.TreeCotree
import GraphFormalization.Embeddings.KuratowskiReduction

/-!
# Edge deletion and the five-color theorem

Planarity of a graph after edge deletion follows from monotonicity under
subgraphs. The port-placement argument also needs to track face orbits
for a specified rotation system.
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

/-! ### Graph sums and connected components -/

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

/-! ## Splitting a face orbit and locating bridges -/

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

/-! ### A bridge is incident with one face -/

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

end OneEdgeTreeCotree

/-! ## Planarity under edge deletion -/

/-- Removing an edge gives a spanning subgraph, so planarity follows
from the same monotonicity lemma for bridges and non-bridges. -/
theorem singleEdgeDeletionComponentwise :
    FiveColorFiniteSubgraph.SingleEdgeDeletionComponentwisePrinciple.{u} := by
  intro V _ _ G _ e h
  exact IsPlanar.mono h (SimpleGraph.deleteEdges_le _)

/-- Deleting the edge of a dart preserves componentwise planarity. -/
theorem actualDartDeletionComponentwise :
    FiveColorFiniteSubgraph.ActualDartDeletionComponentwisePrinciple.{u} :=
  FiveColorFiniteSubgraph.actualDartDeletionComponentwise_of_singleEdge
    singleEdgeDeletionComponentwise

/-- Delete the unoriented edge of a dart in a connected plane embedding. -/
theorem componentwisePlane_delete_dart_in_connected_embedding
    {A : Type u} [Fintype A] [DecidableEq A]
    {G : SimpleGraph A} [DecidableRel G.Adj]
    (P : ConnectedPlaneEmbedding G) (d : G.Dart) :
    ComponentwisePlane (OneEdgeTreeCotree.DeletedHostGraph G d) :=
  singleEdgeDeletionComponentwise G d.edge P.isPlanar

namespace OneEdgeTreeCotree
variable {V : Type u}

/-- Deleting an edge from a connected cellular embedding preserves componentwise
planarity. -/
theorem componentwisePlane_after_cellularDeletion
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart) :
    ComponentwisePlane (DeletedHostGraph G d) :=
  componentwisePlane_delete_dart_in_connected_embedding
    (ConnectedPlaneEmbedding.cellular R T) d

end OneEdgeTreeCotree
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
