import GraphFormalization.Embeddings.BridgeObstructions.OddChordObstructions
import GraphFormalization.Embeddings.RotationDeletion
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Option

/-!
# Edge insertion, minimal counterexamples, and cycle boundaries

Edge reinsertion and tree–cotree certificates reduce the converse to a connected minimal
counterexample. Bridge pieces, oriented facial boundaries, and longest cycles provide the
objects used for the final assembly in `BoundaryGluing`.
-/

/-! ## Reinserting edges and reducing to a minimal counterexample -/

section

namespace GraphFormalization
open SimpleGraph
universe u

namespace RotationSystem

theorem exists_transitive_perm (α : Type u) [Fintype α] :
    ∃ p : Equiv.Perm α, ∀ a b, p.SameCycle a b := by
  classical
  let e := Fintype.equivFin α
  refine ⟨Equiv.Perm.transport e.symm (finRotate (Fintype.card α)), ?_⟩
  intro a b
  have h : (finRotate (Fintype.card α)).SameCycle (e a) (e b) := by
    by_cases hn : 2 ≤ Fintype.card α
    · apply (isCycle_finRotate_of_le hn).sameCycle
      all_goals
        apply Equiv.Perm.mem_support.mp
        rw [support_finRotate_of_le hn]
        exact Finset.mem_univ _
    · have he : e a = e b := Fin.ext (by have := (e a).isLt; have := (e b).isLt; omega)
      rw [he]

  simpa using (Equiv.Perm.transport_sameCycle_iff e.symm
    (finRotate (Fintype.card α)) (e a) (e b)).mpr h

/-- Every finite graph admits a rotation system, with no genus assertion. -/
theorem exists_rotationSystem {V : Type u} [Fintype V] (G : SimpleGraph V) :
    Nonempty (RotationSystem G) := by
  classical
  let F := fun v : V => { d : G.Dart // d.fst = v }
  letI (v : V) : Fintype (F v) := Fintype.ofFinite _
  choose p hp using fun v => exists_transitive_perm (F v)
  let σ : Equiv.Perm (Σ v, F v) := Equiv.sigmaCongrRight p
  have hpow : ∀ (k : ℕ) (v : V) (d : F v),
      (σ ^ k) ⟨v, d⟩ = ⟨v, (p v ^ k) d⟩ := by
    intro k
    induction k with
    | zero => intros; rfl
    | succ k ih =>
      intro v d
      simp only [pow_succ', Equiv.Perm.mul_apply, ih]
      rfl
  have hcycle (a b : Σ v, F v) : σ.SameCycle a b ↔ a.1 = b.1 := by
    constructor
    · intro h
      obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
      rw [hpow] at hk
      simpa only using congrArg (fun x : (Σ v, F v) => x.1) hk
    · rcases a with ⟨v, a⟩
      rcases b with ⟨w, b⟩
      intro he
      change v = w at he
      subst w
      obtain ⟨k, hk⟩ := (hp v a b).exists_nat_pow_eq
      refine ⟨(k : ℤ), ?_⟩
      rw [zpow_natCast, hpow, hk]
  let E : (Σ v, F v) ≃ G.Dart := Equiv.sigmaFiberEquiv (fun d : G.Dart => d.fst)
  refine ⟨⟨Equiv.Perm.transport E σ, ?_⟩⟩
  intro d e
  have hh := Equiv.Perm.transport_sameCycle_iff E σ (E.symm d) (E.symm e)
  simpa [hcycle, E, Equiv.sigmaFiberEquiv] using hh

/-- In a nontrivial finite tree, every rotation has exactly one face. -/
theorem faceCard_eq_one_of_isTree {V : Type u} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj]
    (R : RotationSystem G) (hG : G.IsTree) : R.faceCard = 1 := by
  classical
  have hs := hG.connected.preconnected.support_eq_univ
  have he := R.euler_le_of_preconnectedOnSupport
    (preconnectedOnSupport_of_preconnected hG.connected.preconnected)
  rw [hs, Set.ncard_univ, Nat.card_eq_fintype_card] at he
  have hc := hG.card_edgeFinset
  have hn : Nonempty G.Dart := by
    obtain ⟨x, y, hxy⟩ := exists_pair_ne V
    have hx : x ∈ G.support := by rw [hs]; trivial
    obtain ⟨z, hz⟩ := (G.mem_support).mp hx
    exact ⟨⟨(x, z), hz⟩⟩
  letI : Nonempty G.Dart := hn
  letI : Nonempty R.Face := ⟨R.faceOfDart (Classical.choice hn)⟩
  have hface : 0 < Fintype.card R.Face := Fintype.card_pos
  change 0 < R.faceCard at hface
  omega

/-- A tree is its own primal tree; its sole face has the empty dual tree.
The edge partition and endpoint compatibility are constructed explicitly. -/
noncomputable def treeCotreeOfIsTree {V : Type u} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (R : RotationSystem G) (hG : G.IsTree) :
    R.TreeCotreeCertificate := by
  classical
  have hf := R.faceCard_eq_one_of_isTree hG
  letI : Subsingleton R.Face := Fintype.card_le_one_iff_subsingleton.mp (by
    change R.faceCard ≤ 1
    omega)
  letI : Nonempty R.Face := Fintype.card_pos_iff.mp (by
    change 0 < R.faceCard
    omega)
  let D : SimpleGraph R.Face := ⊥
  have hd : D.IsTree :=
    ⟨SimpleGraph.connected_bot_iff.mpr ⟨inferInstance, inferInstance⟩,
      SimpleGraph.isAcyclic_bot⟩
  letI : IsEmpty D.edgeSet := ⟨fun e => by simpa [D] using e.property⟩
  refine
    { primalTree := G
      primalTree_le := le_rfl
      primalTree_isTree := hG
      dualTree := D
      dualTree_isTree := hd
      edgePartition :=
        { toFun := Sum.inl
          invFun := Sum.elim id isEmptyElim
          left_inv := fun _ => rfl
          right_inv := ?_ }
      primal_part_preserves_edge := ?_
      dual_part_is_face_edge := ?_ }
  · rintro (e | e)
    · rfl
    · exact isEmptyElim e
  · intro e t h
    exact congrArg Subtype.val (Sum.inl.inj h)
  · intro e t
    exact isEmptyElim t

end RotationSystem
end GraphFormalization



/-!
## Insertion at specified corners

The construction inserts an edge at the given rotation corners. The face-count lemma
below requires both corners to lie on the same face.
-/

namespace GraphFormalization.EdgeInsertion
universe u v

private theorem sameCycle_map_of_step
    {α : Type u} {β : Type v} [Finite α]
    (p : Equiv.Perm α) (q : Equiv.Perm β) (f : α → β)
    (hstep : ∀ x, q.SameCycle (f x) (f (p x)))
    {a b : α} (h : p.SameCycle a b) : q.SameCycle (f a) (f b) := by
  obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction k with
  | zero => simpa using Equiv.Perm.SameCycle.refl q (f a)
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact ih.trans (hstep _)

/-- Insert the new point immediately after a specified old point. -/
noncomputable def insertAfter {α : Type u} (p : Equiv.Perm α) (r : α) :
    Equiv.Perm (Option α) := by
  classical
  exact Equiv.swap none (some (p r)) * Equiv.optionCongr p

@[simp] theorem insertAfter_none {α : Type u} (p : Equiv.Perm α) (r : α) :
    insertAfter p r none = some (p r) := by
  classical
  simp [insertAfter, Equiv.Perm.mul_apply]

@[simp] theorem insertAfter_pivot {α : Type u} (p : Equiv.Perm α) (r : α) :
    insertAfter p r (some r) = none := by
  classical
  simp [insertAfter, Equiv.Perm.mul_apply]

theorem insertAfter_other {α : Type u} (p : Equiv.Perm α) (r x : α)
    (hx : x ≠ r) : insertAfter p r (some x) = some (p x) := by
  classical
  simp [insertAfter, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne,
    p.injective.ne hx]

def collapse {α : Type u} (r : α) : Option α → α
  | none => r
  | some x => x

private theorem collapse_step {α : Type u} (p : Equiv.Perm α) (r : α)
    (z : Option α) : p.SameCycle (collapse r z) (collapse r (insertAfter p r z)) := by
  cases z with
  | none => simpa [collapse] using (Equiv.Perm.SameCycle.refl p r).apply_right
  | some x =>
    by_cases hx : x = r
    · subst x
      simpa [collapse] using Equiv.Perm.SameCycle.refl p r
    · simpa [collapse, insertAfter_other p r x hx] using
        (Equiv.Perm.SameCycle.refl p x).apply_right

/-- Inserting a point lengthens one orbit; it neither joins nor splits old orbits. -/
theorem insertAfter_sameCycle_iff {α : Type u} [Finite α]
    (p : Equiv.Perm α) (r : α) (x y : Option α) :
    (insertAfter p r).SameCycle x y ↔ p.SameCycle (collapse r x) (collapse r y) := by
  constructor
  · exact sameCycle_map_of_step _ _ _ (collapse_step p r)
  · intro h
    have hstep (a : α) :
        (insertAfter p r).SameCycle (some a) (some (p a)) := by
      by_cases ha : a = r
      · subst a
        have h₁ := (Equiv.Perm.SameCycle.refl (insertAfter p r) (some r)).apply_right
        have h₂ := (Equiv.Perm.SameCycle.refl (insertAfter p r) none).apply_right
        simp only [insertAfter_pivot] at h₁
        simp only [insertAfter_none] at h₂
        exact h₁.trans h₂
      · simpa [insertAfter_other p r a ha] using
          (Equiv.Perm.SameCycle.refl (insertAfter p r) (some a)).apply_right
    have hlink (z : Option α) :
        (insertAfter p r).SameCycle z (some (collapse r z)) := by
      cases z with
      | none =>
        have hh := (Equiv.Perm.SameCycle.refl (insertAfter p r) (some r)).apply_right
        simpa [collapse] using hh.symm
      | some a => exact Equiv.Perm.SameCycle.refl _ _
    exact (hlink x).trans ((sameCycle_map_of_step p _ some hstep h).trans (hlink y).symm)

/-- Inserting a point does not change the set of permutation orbits. -/
noncomputable def insertAfterOrbitEquiv {α : Type u} [Finite α]
    (p : Equiv.Perm α) (r : α) :
    Quotient (Equiv.Perm.SameCycle.setoid (insertAfter p r)) ≃
      Quotient (Equiv.Perm.SameCycle.setoid p) where
  toFun := Quotient.map (collapse r) (fun x y h => (insertAfter_sameCycle_iff p r x y).mp h)
  invFun := Quotient.map some (fun x y h =>
    (insertAfter_sameCycle_iff p r (some x) (some y)).mpr h)
  left_inv := by
    intro z
    induction z using Quotient.inductionOn with
    | _ z =>
      apply Quotient.sound
      apply (insertAfter_sameCycle_iff p r _ _).mpr
      exact Equiv.Perm.SameCycle.refl _ _
  right_inv := by
    intro z
    induction z using Quotient.inductionOn with
    | _ z => rfl

/-- Two new darts are inserted at separately specified old corners.
`some none` is the first new dart; `none` is the second. -/
noncomputable def insertTwo {α : Type u} (p : Equiv.Perm α) (r s : α) :
    Equiv.Perm (Option (Option α)) :=
  insertAfter (insertAfter p r) (some s)

noncomputable def insertTwoOrbitEquiv {α : Type u} [Finite α]
    (p : Equiv.Perm α) (r s : α) :
    Quotient (Equiv.Perm.SameCycle.setoid (insertTwo p r s)) ≃
      Quotient (Equiv.Perm.SameCycle.setoid p) :=
  (insertAfterOrbitEquiv (insertAfter p r) (some s)).trans (insertAfterOrbitEquiv p r)

/-- The initial vertex attached to each inserted dart. -/
def extendedLabel {α : Type u} {V : Type v} (f : α → V) (r s : α) :
    Option (Option α) → V
  | none => f s
  | some none => f r
  | some (some x) => f x

/-- The defining rotation-system orbit invariant survives corner insertion. -/
theorem insertTwo_sameCycle_iff {α : Type u} {V : Type v} [Finite α]
    (p : Equiv.Perm α) (f : α → V)
    (hp : ∀ x y, p.SameCycle x y ↔ f x = f y) (r s : α)
    (x y : Option (Option α)) :
    (insertTwo p r s).SameCycle x y ↔
      extendedLabel f r s x = extendedLabel f r s y := by
  rw [insertTwo, insertAfter_sameCycle_iff, insertAfter_sameCycle_iff, hp]
  rcases x with _ | (_ | x) <;> rcases y with _ | (_ | y) <;> rfl

@[simp] theorem insertTwo_none {α : Type u} (p : Equiv.Perm α) (r s : α)
    (hrs : r ≠ s) : insertTwo p r s none = some (some (p s)) := by
  simp [insertTwo, insertAfter_other, hrs.symm]

@[simp] theorem insertTwo_first {α : Type u} (p : Equiv.Perm α) (r s : α) :
    insertTwo p r s (some none) = some (some (p r)) := by
  simp [insertTwo, insertAfter_other]

@[simp] theorem insertTwo_at_first {α : Type u} (p : Equiv.Perm α) (r s : α)
    (hrs : r ≠ s) : insertTwo p r s (some (some r)) = some none := by
  simp [insertTwo, insertAfter_other, hrs]

@[simp] theorem insertTwo_at_second {α : Type u} (p : Equiv.Perm α) (r s : α) :
    insertTwo p r s (some (some s)) = none := by
  simp [insertTwo]

theorem insertTwo_old {α : Type u} (p : Equiv.Perm α) (r s x : α)
    (hxr : x ≠ r) (hxs : x ≠ s) :
    insertTwo p r s (some (some x)) = some (some (p x)) := by
  simp [insertTwo, insertAfter_other, hxr, hxs]

/-- The old face permutation with the two successors exchanged. Its two
cut points are the reversals of the selected rotation corners. -/
noncomputable def switchedFace {V : Type u} {G : SimpleGraph V}
    (R : RotationSystem G) (r s : G.Dart) : Equiv.Perm G.Dart := by
  classical
  exact Equiv.swap (R.rotation r) (R.rotation s) * R.facePerm

@[simp] theorem switchedFace_first {V : Type u} {G : SimpleGraph V}
    (R : RotationSystem G) (r s : G.Dart) :
    switchedFace R r s r.symm = R.rotation s := by
  classical
  simp [switchedFace, Equiv.Perm.mul_apply, RotationSystem.facePerm_apply]

@[simp] theorem switchedFace_second {V : Type u} {G : SimpleGraph V}
    (R : RotationSystem G) (r s : G.Dart) :
    switchedFace R r s s.symm = R.rotation r := by
  classical
  simp [switchedFace, Equiv.Perm.mul_apply, RotationSystem.facePerm_apply]

theorem switchedFace_ne_self {V : Type u} {G : SimpleGraph V}
    (R : RotationSystem G) (r s : G.Dart) (hmissing : ¬ G.Adj r.fst s.fst)
    (d : G.Dart) : switchedFace R r s d ≠ d := by
  classical
  by_cases hdr : d = r.symm
  · subst d
    rw [switchedFace_first]
    intro h
    have he : s.fst = r.snd := by
      simpa using congrArg (fun q : G.Dart => q.fst) h
    exact hmissing (he.symm ▸ r.adj)
  by_cases hds : d = s.symm
  · subst d
    rw [switchedFace_second]
    intro h
    have he : r.fst = s.snd := by
      simpa using congrArg (fun q : G.Dart => q.fst) h
    exact hmissing (he.symm ▸ s.adj.symm)
  have hdr' : d.symm ≠ r := fun h => hdr (by simpa using congrArg SimpleGraph.Dart.symm h)
  have hds' : d.symm ≠ s := fun h => hds (by simpa using congrArg SimpleGraph.Dart.symm h)
  simpa [switchedFace, Equiv.Perm.mul_apply, RotationSystem.facePerm_apply,
    Equiv.swap_apply_of_ne_of_ne, R.rotation.injective.ne hdr', R.rotation.injective.ne hds']
    using R.facePerm_apply_ne_self d

section RestoreDarts
open _root_.SimpleGraph

/-- Recover two removed points, in a fixed order. -/
noncomputable def twoPointEquiv {α : Type u} (r s : α) (hrs : r ≠ s) :
    Option (Option {z : α // z ≠ r ∧ z ≠ s}) ≃ α := by
  classical
  let e : {z : α // z ≠ r ∧ z ≠ s} ≃
      {z : {z : α // z ≠ s} // z ≠ ⟨r, hrs⟩} :=
    { toFun := fun z => ⟨⟨z, z.2.2⟩, fun h => z.2.1 (congrArg Subtype.val h)⟩
      invFun := fun z => ⟨z.1, ⟨fun h => z.2 (Subtype.ext h), z.1.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Equiv.optionCongr ((Equiv.optionCongr e).trans
    (Equiv.optionSubtypeNe (⟨r, hrs⟩ : {z : α // z ≠ s})))).trans
      (Equiv.optionSubtypeNe s)

@[simp] theorem twoPointEquiv_none {α : Type u} (r s : α) (h : r ≠ s) :
    twoPointEquiv r s h none = s := rfl

@[simp] theorem twoPointEquiv_some_none {α : Type u} (r s : α) (h : r ≠ s) :
    twoPointEquiv r s h (some none) = r := rfl

@[simp] theorem twoPointEquiv_old {α : Type u} (r s : α) (h : r ≠ s)
    (z : {z : α // z ≠ r ∧ z ≠ s}) :
    twoPointEquiv r s h (some (some z)) = z := rfl

/-- The deletion graph's darts plus the two new orientations are exactly
the darts of the original graph. -/
noncomputable def restoreDartEquiv {V : Type u} (G : SimpleGraph V) (e : G.edgeSet) :
    Option (Option (G.deleteEdges {(e : Sym2 V)}).Dart) ≃ G.Dart :=
  (Equiv.optionCongr (Equiv.optionCongr (SimpleGraph.dartEquivDeleteEdge G e))).trans
    (twoPointEquiv (SimpleGraph.dartOfEdge G e) (SimpleGraph.dartOfEdge G e).symm
      (SimpleGraph.dartOfEdge_symm_ne G e).symm)

@[simp] theorem restoreDartEquiv_none {V : Type u} (G : SimpleGraph V) (e : G.edgeSet) :
    restoreDartEquiv G e none = (SimpleGraph.dartOfEdge G e).symm := rfl

@[simp] theorem restoreDartEquiv_some_none {V : Type u} (G : SimpleGraph V) (e : G.edgeSet) :
    restoreDartEquiv G e (some none) = SimpleGraph.dartOfEdge G e := rfl

@[simp] theorem restoreDartEquiv_old {V : Type u} (G : SimpleGraph V) (e : G.edgeSet)
    (d : (G.deleteEdges {(e : Sym2 V)}).Dart) :
    restoreDartEquiv G e (some (some d)) = SimpleGraph.Dart.ofLE (G.deleteEdges_le _) d := rfl

/-- Restore an edge at two corners specified by its endpoints. -/
noncomputable def restoreRotation {V : Type u} [Fintype V]
    (G : SimpleGraph V) (e : G.edgeSet)
    (R : RotationSystem (G.deleteEdges {(e : Sym2 V)}))
    (r s : (G.deleteEdges {(e : Sym2 V)}).Dart)
    (hr : r.fst = (SimpleGraph.dartOfEdge G e).fst)
    (hs : s.fst = (SimpleGraph.dartOfEdge G e).snd) : RotationSystem G := by
  classical
  let E := restoreDartEquiv G e
  let p := insertTwo R.rotation r s
  have hlabel (x) : extendedLabel (fun d => d.fst) r s x = (E x).fst := by
    rcases x with _ | (_ | d)
    · exact hs
    · exact hr
    · rfl
  refine ⟨Equiv.Perm.transport E p, ?_⟩
  intro d f
  have h := Equiv.Perm.transport_sameCycle_iff E p (E.symm d) (E.symm f)
  rw [insertTwo_sameCycle_iff R.rotation (fun d => d.fst) R.sameCycle_iff_fst_eq] at h
  simpa only [Equiv.apply_symm_apply, hlabel] using h

/-- Reversal exchanges the two restored darts and reverses every old dart. -/
def restoredReverse {V : Type u} {G : SimpleGraph V} :
    Equiv.Perm (Option (Option G.Dart)) where
  toFun
    | none => some none
    | some none => none
    | some (some d) => some (some d.symm)
  invFun
    | none => some none
    | some none => none
    | some (some d) => some (some d.symm)
  left_inv := by
    rintro (_ | (_ | d)) <;> simp
  right_inv := by
    rintro (_ | (_ | d)) <;> simp

theorem restoreDartEquiv_reverse {V : Type u} (G : SimpleGraph V) (e : G.edgeSet)
    (x : Option (Option (G.deleteEdges {(e : Sym2 V)}).Dart)) :
    restoreDartEquiv G e (restoredReverse x) = (restoreDartEquiv G e x).symm := by
  rcases x with _ | (_ | d)
  · exact (SimpleGraph.Dart.symm_symm _).symm
  · rfl
  · rfl

/-- Edge insertion exchanges two old face successors, then subdivides
those two face steps by the new darts. This identity separates the orbit
split/join question from the irrelevant insertion of new points. -/
theorem faceInsertion_eq {V : Type u} {G : SimpleGraph V}
    (R : RotationSystem G) (r s : G.Dart) (hrs : r ≠ s)
    (x : Option (Option G.Dart)) :
    insertTwo R.rotation r s (restoredReverse x) =
      insertTwo (switchedFace R r s) r.symm s.symm x := by
  classical
  have hsym : r.symm ≠ s.symm := fun h => hrs (by simpa using congrArg SimpleGraph.Dart.symm h)
  rcases x with _ | (_ | d)
  · change insertTwo R.rotation r s (some none) = _
    simp [hsym]
  · change insertTwo R.rotation r s none = _
    simp [hrs]
  · change insertTwo R.rotation r s (some (some d.symm)) = _
    by_cases hdr : d = r.symm
    · subst d
      simp [hrs, hsym]
    by_cases hds : d = s.symm
    · subst d
      simp
    have hdr' : d.symm ≠ r := fun h => hdr (by simpa using congrArg SimpleGraph.Dart.symm h)
    have hds' : d.symm ≠ s := fun h => hds (by simpa using congrArg SimpleGraph.Dart.symm h)
    rw [insertTwo_old _ _ _ _ hdr' hds', insertTwo_old _ _ _ _ hdr hds]
    simp [switchedFace, Equiv.Perm.mul_apply, RotationSystem.facePerm_apply,
      Equiv.swap_apply_of_ne_of_ne, R.rotation.injective.ne hdr', R.rotation.injective.ne hds']

/-- The new face permutation is explicit, so subsequent face-splitting
proofs can be carried out on the old darts and two named new points. -/
theorem restoreRotation_facePerm {V : Type u} [Fintype V]
    (G : SimpleGraph V) (e : G.edgeSet)
    (R : RotationSystem (G.deleteEdges {(e : Sym2 V)}))
    (r s : (G.deleteEdges {(e : Sym2 V)}).Dart)
    (hr : r.fst = (SimpleGraph.dartOfEdge G e).fst)
    (hs : s.fst = (SimpleGraph.dartOfEdge G e).snd)
    (x : Option (Option (G.deleteEdges {(e : Sym2 V)}).Dart)) :
    (restoreRotation G e R r s hr hs).facePerm (restoreDartEquiv G e x) =
      restoreDartEquiv G e (insertTwo R.rotation r s (restoredReverse x)) := by
  rw [RotationSystem.facePerm_apply, ← restoreDartEquiv_reverse]
  exact Equiv.Perm.transport_apply _ _ _

/-- The new faces correspond exactly to the orbits of the old face
permutation after exchanging the two selected successors. -/
noncomputable def restoredFaceEquiv {V : Type u} [Fintype V]
    (G : SimpleGraph V) (e : G.edgeSet)
    (R : RotationSystem (G.deleteEdges {(e : Sym2 V)}))
    (r s : (G.deleteEdges {(e : Sym2 V)}).Dart)
    (hr : r.fst = (SimpleGraph.dartOfEdge G e).fst)
    (hs : s.fst = (SimpleGraph.dartOfEdge G e).snd) :
    (restoreRotation G e R r s hr hs).Face ≃
      Quotient (Equiv.Perm.SameCycle.setoid (switchedFace R r s)) := by
  classical
  have hrs : r ≠ s := by
    intro he
    have hends := hr.symm.trans ((congrArg (fun d : (G.deleteEdges {(e : Sym2 V)}).Dart => d.fst) he).trans hs)
    exact (SimpleGraph.dartOfEdge G e).adj.ne hends
  let P := insertTwo (switchedFace R r s) r.symm s.symm
  have hE (x) : restoreDartEquiv G e (P x) =
      (restoreRotation G e R r s hr hs).facePerm (restoreDartEquiv G e x) := by
    rw [restoreRotation_facePerm, faceInsertion_eq R r s hrs]
  exact (Equiv.Perm.sameCycleQuotientEquiv (restoreDartEquiv G e) P
    (restoreRotation G e R r s hr hs).facePerm hE).symm.trans
      (insertTwoOrbitEquiv (switchedFace R r s) r.symm s.symm)

/-- Insertion at two corners of the same face increases the face count by one. -/
theorem restoreRotation_faceCard_of_sameFace
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeSet)
    (R : RotationSystem (G.deleteEdges {(e : Sym2 V)}))
    (r s : (G.deleteEdges {(e : Sym2 V)}).Dart)
    (hr : r.fst = (SimpleGraph.dartOfEdge G e).fst)
    (hs : s.fst = (SimpleGraph.dartOfEdge G e).snd)
    (hface : R.facePerm.SameCycle r.symm s.symm) :
    (restoreRotation G e R r s hr hs).faceCard = R.faceCard + 1 := by
  classical
  have hrs : r ≠ s := by
    intro h
    exact (SimpleGraph.dartOfEdge G e).adj.ne
      (hr.symm.trans ((congrArg (fun d => d.fst) h).trans hs))
  have hm : ¬ (G.deleteEdges {(e : Sym2 V)}).Adj r.fst s.fst := by
    rw [hr, hs]
    intro h
    have hh := (SimpleGraph.deleteEdges_adj.mp h).2
    apply hh
    change (SimpleGraph.dartOfEdge G e).edge ∈ ({(e : Sym2 V)} : Set (Sym2 V))
    simp
  have hfix := switchedFace_ne_self R r s hm
  have hsame : R.facePerm.SameCycle (R.rotation r) (R.rotation s) := by
    simpa [RotationSystem.facePerm_apply] using hface.apply_left.apply_right
  have hsw : Equiv.swap (R.rotation r) (R.rotation s) * R.facePerm =
      switchedFace R r s := by
    apply Equiv.ext
    intro d
    simp [switchedFace, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  have hcount := Equiv.Perm.card_cycleFactors_add_one_swap_mul R.facePerm
    (R.facePerm_apply_ne_self (R.rotation r)) (R.facePerm_apply_ne_self (R.rotation s))
    (R.rotation.injective.ne hrs) hsame
    (by rw [hsw]; exact hfix (R.rotation r))
    (by rw [hsw]; exact hfix (R.rotation s))
  rw [hsw] at hcount
  have heq := Nat.card_congr (restoredFaceEquiv G e R r s hr hs)
  rw [Equiv.Perm.card_sameCycleQuotient_eq_cycleFactors _ hfix] at heq
  have hold := Equiv.Perm.card_sameCycleQuotient_eq_cycleFactors R.facePerm
    R.facePerm_apply_ne_self
  rw [Nat.card_eq_fintype_card] at heq hold
  change (restoreRotation G e R r s hr hs).faceCard = _ at heq
  change R.faceCard = _ at hold
  omega

end RestoreDarts
end GraphFormalization.EdgeInsertion








/-!
## Kuratowski's theorem

`KuratowskiStatement` expresses the exclusion of the two forbidden subdivisions. The
converse reduces to excluding a connected minimal counterexample, which is done in
`BoundaryGluing`.
-/

namespace GraphFormalization

universe u v
open SimpleGraph TopologicalMinor

/-- Kuratowski's characterization for finite simple graphs, expressed as a
proposition about the two forbidden topological minors. -/
def KuratowskiStatement : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
    IsPlanar G ↔
      ¬ HasTopologicalMinor G K33 ∧ ¬ HasTopologicalMinor G K5

namespace Kuratowski

/-- Exclusion of the two actual topological-minor models. -/
def ObstructionFree {V : Type u} (G : SimpleGraph V) : Prop :=
  (¬ HasTopologicalMinor G K5) ∧ (¬ HasTopologicalMinor G K33)

namespace ObstructionFree

variable {V : Type u} {W : Type v} {G H : SimpleGraph V} {F : SimpleGraph W}

/-- Virtual edges in a separation must be realized by actual paths before
exclusion can be inherited. Model composition supplies precisely this step. -/
theorem of_topologicalMinor (hG : ObstructionFree G)
    (hGF : HasTopologicalMinor G F) : ObstructionFree F :=
  ⟨fun h => hG.1 (hGF.trans h), fun h => hG.2 (hGF.trans h)⟩

/-- Subgraphs inherit exclusion, as needed for recursive bridge embeddings. -/
theorem mono (hG : ObstructionFree G) (hHG : H ≤ G) : ObstructionFree H :=
  ⟨fun h => hG.1 (hasTopologicalMinor_mono hHG h),
   fun h => hG.2 (hasTopologicalMinor_mono hHG h)⟩

/-- Pull exclusion back along any injective graph homomorphism. -/
theorem of_injectiveHom (hF : ObstructionFree F)
    (f : G →g F) (hf : Function.Injective f) : ObstructionFree G :=
  ⟨fun h => hF.1 (h.map f hf), fun h => hF.2 (h.map f hf)⟩

theorem induce (hG : ObstructionFree G) (s : Set V) :
    ObstructionFree (G.induce s) :=
  hG.of_injectiveHom (SimpleGraph.Embedding.induce s).toHom Subtype.val_injective

theorem connectedComponent (hG : ObstructionFree G) (c : G.ConnectedComponent) :
    ObstructionFree c.toSimpleGraph :=
  hG.induce c.supp

/-- Excluding both forbidden subdivisions gives a two-side assignment of the bridges. -/
theorem sideAssignment (hG : ObstructionFree G) (C : CycleBridge.Cycle G) :
    Nonempty C.SideAssignment :=
  C.sideAssignment_of_no_kuratowski hG.1 hG.2

/-- The same conclusion is available in every recursive subgraph. -/
theorem sideAssignment_of_le (hG : ObstructionFree G) (hHG : H ≤ G)
    (C : CycleBridge.Cycle H) : Nonempty C.SideAssignment :=
  (hG.mono hHG).sideAssignment C

/-- A chosen side has nonalternating attachment sets with fewer than three
common attachments, for any two distinct bridges on that side. -/
theorem exists_compatible_sides (hG : ObstructionFree G) (C : CycleBridge.Cycle G) :
    ∃ s : C.SideAssignment, ∀ B D : C.Bridge, B ≠ D → s B = s D →
      ¬ C.Alternates B.attachments D.attachments ∧
        ¬ CycleBridge.Cycle.ThreeCommon B.attachments D.attachments := by
  obtain ⟨s⟩ := hG.sideAssignment C
  exact ⟨s, fun _ _ hne heq => s.compatible_of_eq hne heq⟩

end ObstructionFree

/-- The completed necessary direction, using the canonical plane embedding. -/
theorem obstructionFree_of_isPlanar {V : Type u} [Fintype V]
    {G : SimpleGraph V} (hG : IsPlanar G) : ObstructionFree G :=
  ⟨hG.not_hasTopologicalMinor_K5, hG.not_hasTopologicalMinor_K33⟩

/-- The isolated connected case constructs the actual embedding constructor. -/
theorem isConnectedPlanar_of_connected_eq_bot {V : Type u}
    {G : SimpleGraph V} (hconn : G.Connected) (hbot : G = ⊥) :
    IsConnectedPlanar G := by
  have hb : (⊥ : SimpleGraph V).Connected := hbot ▸ hconn
  obtain ⟨hs, hn⟩ := SimpleGraph.connected_bot_iff.mp hb
  let e : V ≃ PUnit :=
    { toFun := fun _ => PUnit.unit
      invFun := fun _ => Classical.choice hn
      left_inv := fun _ => hs.elim _ _
      right_inv := fun x => by cases x; rfl }
  exact ⟨ConnectedPlaneEmbedding.isolated e hbot⟩

/-- The acyclic connected base case supplies an actual tree--cotree
certificate, rather than an Euler equation alone. -/
theorem isConnectedPlanar_of_isTree {V : Type u} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsTree) : IsConnectedPlanar G := by
  classical
  cases subsingleton_or_nontrivial V with
  | inl hs =>
    letI := hs
    apply isConnectedPlanar_of_connected_eq_bot hG.connected
    ext x y
    have he : x = y := Subsingleton.elim _ _
    simp [he]
  | inr hn =>
    letI := hn
    obtain ⟨R⟩ := RotationSystem.exists_rotationSystem G
    exact ⟨ConnectedPlaneEmbedding.cellular R (R.treeCotreeOfIsTree hG)⟩

/-- Forests are planar, including empty graphs and isolated components. -/
theorem isPlanar_of_isAcyclic {V : Type u} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsAcyclic) : IsPlanar G := by
  classical
  intro c
  letI : Fintype c := Fintype.ofFinite c
  exact isConnectedPlanar_of_isTree
    ⟨c.connected_toSimpleGraph, hG.induce c.supp⟩

/-- A finite nonplanar graph contains a simple cycle. -/
theorem exists_cycle_of_not_isPlanar {V : Type u} [Fintype V]
    {G : SimpleGraph V} (hn : ¬ IsPlanar G) : Nonempty (CycleBridge.Cycle G) := by
  classical
  have ha : ¬ G.IsAcyclic := fun h => hn (isPlanar_of_isAcyclic h)
  simp only [SimpleGraph.IsAcyclic, not_forall, not_not] at ha
  obtain ⟨v, p, hp⟩ := ha
  exact ⟨⟨v, p, hp⟩⟩

/-- Any failure of the converse occurs in a connected component with an edge;
the component still satisfies the full obstruction exclusion hypothesis. -/
theorem connected_counterexample_of_not_isPlanar
    {V : Type u} {G : SimpleGraph V}
    (hG : ObstructionFree G) (hn : ¬ IsPlanar G) :
    ∃ c : G.ConnectedComponent, c.toSimpleGraph ≠ ⊥ ∧
      ObstructionFree c.toSimpleGraph ∧ ¬ IsConnectedPlanar c.toSimpleGraph := by
  classical
  obtain ⟨c, hc⟩ := not_forall.mp hn
  refine ⟨c, ?_, hG.connectedComponent c, hc⟩
  intro he
  exact hc (isConnectedPlanar_of_connected_eq_bot c.connected_toSimpleGraph he)

/-- A finite counterexample reduces to a connected component with a genuine
cycle and a compatible bridge-side assignment. This records the input for
the remaining gluing construction, without assuming that construction. -/
theorem cyclic_component_of_counterexample
    {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hG : ObstructionFree G) (hn : ¬ IsPlanar G) :
    ∃ c : G.ConnectedComponent,
      ObstructionFree c.toSimpleGraph ∧ ¬ IsConnectedPlanar c.toSimpleGraph ∧
      ∃ C : CycleBridge.Cycle c.toSimpleGraph, Nonempty C.SideAssignment := by
  classical
  obtain ⟨c, _, hc, hnp⟩ := connected_counterexample_of_not_isPlanar hG hn
  letI : Fintype c := Fintype.ofFinite c
  have ha : ¬ c.toSimpleGraph.IsAcyclic := by
    intro ha
    exact hnp (isConnectedPlanar_of_isTree ⟨c.connected_toSimpleGraph, ha⟩)
  simp only [SimpleGraph.IsAcyclic, not_forall, not_not] at ha
  obtain ⟨v, p, hp⟩ := ha
  let C : CycleBridge.Cycle c.toSimpleGraph := ⟨v, p, hp⟩
  exact ⟨c, hc, hnp, C, hc.sideAssignment C⟩

/-- Minimality is a property of an actual graph, not an assumed obstruction
or embedding construction. -/
def EdgeMinimalNonplanar {V : Type u} (G : SimpleGraph V) : Prop :=
  ¬ IsPlanar G ∧ ∀ H : SimpleGraph V, H < G → IsPlanar H

/-- A counterexample contains a minimal counterexample, with obstruction
exclusion retained. Every proper spanning subgraph now has a real embedding. -/
theorem exists_edgeMinimal_counterexample
    {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hG : ObstructionFree G) (hn : ¬ IsPlanar G) :
    ∃ H : SimpleGraph V, H ≤ G ∧ ObstructionFree H ∧ EdgeMinimalNonplanar H := by
  classical
  let S : Set (SimpleGraph V) := {H | H ≤ G ∧ ¬ IsPlanar H}
  obtain ⟨H, hmin⟩ := (Set.toFinite S).exists_minimal (show S.Nonempty from ⟨G, le_rfl, hn⟩)
  have hmem : H ∈ S := (minimal_iff_forall_lt.mp hmin).1
  refine ⟨H, hmem.1, hG.mono hmem.1, hmem.2, ?_⟩
  intro K hKH
  by_contra hK
  exact hmin.not_prop_of_lt hKH ⟨le_trans hKH.le hmem.1, hK⟩

/-- Deleting any actual edge of a minimal counterexample gives a planar
graph. This is the strict descent used for reinsertion. -/
theorem EdgeMinimalNonplanar.isPlanar_deleteEdge
    {V : Type u} {G : SimpleGraph V} (hG : EdgeMinimalNonplanar G)
    (e : G.edgeSet) : IsPlanar (G.deleteEdges {(e : Sym2 V)}) := by
  apply hG.2
  apply lt_of_le_of_ne
  · exact G.deleteEdges_le _
  · intro he
    have hm : (e : Sym2 V) ∈ (G.deleteEdges {(e : Sym2 V)}).edgeSet := by
      rw [he]
      exact e.property
    simp at hm

/-- Choosing an edge of a genuine cycle preserves connectivity on deletion;
minimality supplies planarity of that smaller graph. -/
theorem EdgeMinimalNonplanar.planar_connected_delete_cycle_edge
    {V : Type u} {G : SimpleGraph V} (hG : EdgeMinimalNonplanar G)
    (hconn : G.Connected) (C : CycleBridge.Cycle G) (e : G.edgeSet)
    (he : (e : Sym2 V) ∈ C.walk.edges) :
    IsPlanar (G.deleteEdges {(e : Sym2 V)}) ∧
      (G.deleteEdges {(e : Sym2 V)}).Connected := by
  refine ⟨hG.isPlanar_deleteEdge e, ?_⟩
  have hb : ¬ G.IsBridge (e : Sym2 V) := by
    intro hb
    exact (SimpleGraph.isBridge_iff_mem_and_forall_cycle_notMem.mp hb).2
      C.walk C.isCycle he
  generalize (e : Sym2 V) = z at hb ⊢
  induction z using Sym2.ind with
  | _ a b => exact hconn.connected_delete_edge_of_not_isBridge hb

end Kuratowski

/-- The forward implication of Kuratowski's theorem. -/
theorem no_K5_no_K33_topologicalMinor_of_isPlanar {V : Type u} [Fintype V]
    {G : SimpleGraph V} (hG : IsPlanar G) :
    (¬ TopologicalMinor.HasTopologicalMinor G K5) ∧
      (¬ TopologicalMinor.HasTopologicalMinor G K33) :=
  Kuratowski.obstructionFree_of_isPlanar hG

end GraphFormalization




/-! ## Transport of complete embedding certificates

The componentwise definition of IsPlanar must supply an embedding on the
actual connected deletion graph, not only on a subtype of its vertices.
The following constructions transport every certificate field explicitly.
-/
namespace GraphFormalization
universe u v
open _root_.SimpleGraph

namespace RotationSystem.TreeCotreeCertificate
variable {V : Type u} {W : Type v} [Finite V] [Finite W]
variable {G : SimpleGraph V} {H : SimpleGraph W} {R : RotationSystem G}

noncomputable def mapIso (C : R.TreeCotreeCertificate) (F : G ≃g H) :
    (R.mapIso F).TreeCotreeCertificate := by
  classical
  let E := R.faceEquivMapIso F
  let P := C.primalTree.map F
  let D := C.dualTree.map E
  let p : C.primalTree.edgeSet ≃ P.edgeSet :=
    (SimpleGraph.Iso.map F.toEquiv C.primalTree).mapEdgeSet
  let d : C.dualTree.edgeSet ≃ D.edgeSet :=
    (SimpleGraph.Iso.map E C.dualTree).mapEdgeSet
  let A : H.edgeSet ≃ P.edgeSet ⊕ D.edgeSet :=
    F.mapEdgeSet.symm.trans (C.edgePartition.trans (Equiv.sumCongr p d))
  refine
    { primalTree := P
      primalTree_le := ?_
      primalTree_isTree := (SimpleGraph.Iso.map F.toEquiv C.primalTree).isTree_iff.mp
        C.primalTree_isTree
      dualTree := D
      dualTree_isTree := (SimpleGraph.Iso.map E C.dualTree).isTree_iff.mp C.dualTree_isTree
      edgePartition := A
      primal_part_preserves_edge := ?_
      dual_part_is_face_edge := ?_ }
  · apply (SimpleGraph.map_le_iff_le_comap F.toEquiv.toEmbedding C.primalTree H).mpr
    intro x y h
    exact F.map_adj_iff.mpr (C.primalTree_le h)
  · intro e t ht
    let e₀ := F.mapEdgeSet.symm e
    let t₀ := p.symm t
    have h₀ : C.edgePartition e₀ = Sum.inl t₀ := by
      have hh := congrArg (Equiv.sumCongr p d).symm ht
      simpa [A, e₀, t₀] using hh
    have hpres := C.primal_part_preserves_edge e₀ t₀ h₀
    have hh : (F.mapEdgeSet e₀ : Sym2 W) = (p t₀ : Sym2 W) :=
      congrArg (Sym2.map F) hpres
    simpa [e₀, t₀, Sym2.map_map, Function.comp_def, Sym2.map_id] using hh
  · intro e t ht
    let e₀ := F.mapEdgeSet.symm e
    let t₀ := d.symm t
    have h₀ : C.edgePartition e₀ = Sum.inr t₀ := by
      have hh := congrArg (Equiv.sumCongr p d).symm ht
      simpa [A, e₀, t₀] using hh
    obtain ⟨q, hq, hfaces⟩ := C.dual_part_is_face_edge e₀ t₀ h₀
    refine ⟨SimpleGraph.Iso.dartEquiv F q, ?_, ?_⟩
    · have hh : (SimpleGraph.Iso.dartEquiv F q).edge = (F.mapEdgeSet e₀ : Sym2 W) :=
        congrArg (Sym2.map F) hq
      simpa [e₀, Sym2.map_map, Function.comp_def, Sym2.map_id] using hh
    · have hh : (d t₀ : Sym2 (R.mapIso F).Face) =
          Sym2.map E s(R.faceOfDart q, R.faceOfDart q.symm) :=
        congrArg (Sym2.map E) hfaces
      simpa [t₀, E, ← SimpleGraph.Iso.dartEquiv_symm] using hh

end RotationSystem.TreeCotreeCertificate

namespace ConnectedPlaneEmbedding
variable {V : Type u} {W : Type v} [Finite V] [Finite W]
variable {G : SimpleGraph V} {H : SimpleGraph W}

/-- Graph isomorphisms transport the original embedding type, including
both the singleton constructor and the full cellular certificate. -/
noncomputable def mapIso (P : ConnectedPlaneEmbedding G) (F : G ≃g H) :
    ConnectedPlaneEmbedding H := by
  classical
  cases P with
  | isolated E hbot =>
    let E' : W ≃ PUnit.{v + 1} := (F.toEquiv.symm.trans E).trans Equiv.punitEquivPUnit
    refine .isolated E' ?_
    ext x y
    have he : x = y := E'.injective (Subsingleton.elim _ _)
    simp [he]
  | cellular R C => exact .cellular (R.mapIso F) (C.mapIso F)

end ConnectedPlaneEmbedding

namespace Kuratowski

/-- Extract the actual connected embedding from the componentwise planarity
predicate when the graph is connected. -/
theorem isConnectedPlanar_of_isPlanar_of_connected
    {V : Type u} [Finite V] {G : SimpleGraph V}
    (hG : IsPlanar G) (hc : G.Connected) : IsConnectedPlanar G := by
  classical
  let v := Classical.choice hc.nonempty
  let c := G.connectedComponentMk v
  have hmem (x : V) : x ∈ c.supp :=
    (c.mem_supp_iff x).mpr (ConnectedComponent.sound (hc x v))
  let F : c.toSimpleGraph ≃g G :=
    { toEquiv :=
        { toFun := Subtype.val
          invFun := fun x => ⟨x, hmem x⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      map_rel_iff' := Iff.rfl }
  obtain ⟨P⟩ := hG c
  exact ⟨P.mapIso F⟩

/-- A cycle-edge deletion in a connected minimal counterexample supplies
an embedding on precisely the vertex type used by the insertion operation. -/
theorem EdgeMinimalNonplanar.connectedEmbedding_delete_cycle_edge
    {V : Type u} [Finite V] {G : SimpleGraph V} (hG : EdgeMinimalNonplanar G)
    (hc : G.Connected) (C : CycleBridge.Cycle G) (e : G.edgeSet)
    (he : (e : Sym2 V) ∈ C.walk.edges) :
    Nonempty (ConnectedPlaneEmbedding (G.deleteEdges {(e : Sym2 V)})) := by
  obtain ⟨hp, hconn⟩ := hG.planar_connected_delete_cycle_edge hc C e he
  exact isConnectedPlanar_of_isPlanar_of_connected hp hconn

/-- The deletion embedding cannot be the singleton constructor: the host
already has the two distinct endpoints of the deleted cycle edge. -/
theorem EdgeMinimalNonplanar.cellular_delete_cycle_edge
    {V : Type u} [Finite V] {G : SimpleGraph V} (hG : EdgeMinimalNonplanar G)
    (hc : G.Connected) (C : CycleBridge.Cycle G) (e : G.edgeSet)
    (he : (e : Sym2 V) ∈ C.walk.edges) :
    ∃ R : RotationSystem (G.deleteEdges {(e : Sym2 V)}),
      Nonempty R.TreeCotreeCertificate := by
  obtain ⟨P⟩ := hG.connectedEmbedding_delete_cycle_edge hc C e he
  cases P with
  | isolated E _ =>
    exact False.elim ((SimpleGraph.dartOfEdge G e).adj.ne
      (E.injective (Subsingleton.elim _ _)))
  | cellular R K => exact ⟨R, ⟨K⟩⟩

/-- Each endpoint has a rotation corner. The two corners may lie on different faces. -/
theorem EdgeMinimalNonplanar.exists_deletion_corners
    {V : Type u} [Finite V] {G : SimpleGraph V} (hG : EdgeMinimalNonplanar G)
    (hc : G.Connected) (C : CycleBridge.Cycle G) (e : G.edgeSet)
    (he : (e : Sym2 V) ∈ C.walk.edges) :
    ∃ R : RotationSystem (G.deleteEdges {(e : Sym2 V)}),
      Nonempty R.TreeCotreeCertificate ∧
      ∃ r s : (G.deleteEdges {(e : Sym2 V)}).Dart,
        r.fst = (SimpleGraph.dartOfEdge G e).fst ∧
        s.fst = (SimpleGraph.dartOfEdge G e).snd := by
  classical
  obtain ⟨R, hR⟩ := hG.cellular_delete_cycle_edge hc C e he
  have hconn := (hG.planar_connected_delete_cycle_edge hc C e he).2
  let q := SimpleGraph.dartOfEdge G e
  letI : Nontrivial V := ⟨⟨q.fst, q.snd, q.adj.ne⟩⟩
  have hsupp := hconn.preconnected.support_eq_univ
  have h₁ : q.fst ∈ (G.deleteEdges {(e : Sym2 V)}).support := by rw [hsupp]; trivial
  have h₂ : q.snd ∈ (G.deleteEdges {(e : Sym2 V)}).support := by rw [hsupp]; trivial
  obtain ⟨a, ha⟩ := (SimpleGraph.mem_support _).mp h₁
  obtain ⟨b, hb⟩ := (SimpleGraph.mem_support _).mp h₂
  exact ⟨R, hR, ⟨(q.fst, a), ha⟩, ⟨(q.snd, b), hb⟩, rfl, rfl⟩

end Kuratowski
end GraphFormalization

/-! ## Relabeling and vertex-first minimal counterexamples

Minimizing edges on a fixed vertex type does not remove isolated vertices.
Minimize the vertex number first, using graphs on `Fin n`, and only then
minimize edges. Component certificates, rather than a subgraph-closure
assumption for planarity, suffice for this reduction.
-/
namespace GraphFormalization
universe u v
open _root_.SimpleGraph

/-- Relabel the actual connected-component certificates. -/
theorem IsPlanar.mapIso {V : Type u} {W : Type v} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : IsPlanar G) (F : G ≃g H) :
    IsPlanar H := by
  intro c
  obtain ⟨b, rfl⟩ := F.connectedComponentEquiv.surjective c
  let E : b.toSimpleGraph ≃g (F.connectedComponentEquiv b).toSimpleGraph :=
    { toEquiv := b.isoEquivSupp F
      map_rel_iff' := by intro x y; exact F.map_adj_iff }
  obtain ⟨P⟩ := hG b
  exact ⟨P.mapIso E⟩

theorem isPlanar_iff_of_iso {V : Type u} {W : Type v} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (F : G ≃g H) :
    IsPlanar G ↔ IsPlanar H :=
  ⟨fun h => h.mapIso F, fun h => h.mapIso F.symm⟩

namespace Kuratowski

/-- Normalize a finite counterexample without changing planarity or the
excluded subdivision models. This also handles different type universes. -/
theorem counterexample_on_fin {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hG : ObstructionFree G) (hn : ¬ IsPlanar G) :
    ∃ H : SimpleGraph (Fin (Fintype.card V)), ObstructionFree H ∧ ¬ IsPlanar H := by
  classical
  let E := Fintype.equivFin V
  let F := SimpleGraph.Iso.map E G
  exact ⟨G.map E, hG.of_injectiveHom F.symm.toHom F.symm.injective,
    fun hp => hn (hp.mapIso F.symm)⟩

/-- The vertex-minimality conclusion applies to smaller graphs in any
universe, including a separation piece with virtual edges realized as paths.
It gives the original componentwise planarity predicate. -/
theorem isPlanar_of_smaller_topologicalMinor {n : ℕ}
    {G : SimpleGraph (Fin n)} (hG : ObstructionFree G)
    (hsmall : ∀ m < n, ∀ K : SimpleGraph (Fin m), ObstructionFree K → IsPlanar K)
    {W : Type u} [Fintype W] {H : SimpleGraph W}
    (hGH : TopologicalMinor.HasTopologicalMinor G H) (hcard : Fintype.card W < n) :
    IsPlanar H := by
  by_contra hn
  obtain ⟨K, hK, hnp⟩ := counterexample_on_fin (hG.of_topologicalMinor hGH) hn
  exact hnp (hsmall _ hcard K hK)

/-- Every proper induced vertex subgraph of a vertex-minimal
counterexample is planar; the strict size decrease is proved explicitly. -/
theorem isPlanar_induce_of_vertexMinimal {n : ℕ}
    {G : SimpleGraph (Fin n)} (hG : ObstructionFree G)
    (hsmall : ∀ m < n, ∀ K : SimpleGraph (Fin m), ObstructionFree K → IsPlanar K)
    (s : Set (Fin n)) (hs : s ≠ Set.univ) : IsPlanar (G.induce s) := by
  classical
  letI : Fintype s := Fintype.ofFinite s
  have hex : ∃ x, x ∉ s := by
    by_contra h
    push Not at h
    exact hs (Set.eq_univ_of_forall h)
  obtain ⟨x, hx⟩ := hex
  have hlt : Fintype.card s < n := by
    simpa only [Fintype.card_fin] using Fintype.card_subtype_lt hx
  by_contra hn
  obtain ⟨K, hK, hnp⟩ := counterexample_on_fin (hG.induce s) hn
  exact hnp (hsmall _ hlt K hK)

/-- In a nonconnected finite graph, each actual connected component has
strictly fewer vertices. Empty graphs cause no exceptional component. -/
theorem card_component_lt_of_not_connected {V : Type u} [Fintype V]
    {G : SimpleGraph V} (hn : ¬ G.Connected) (c : G.ConnectedComponent) :
    Nat.card c < Fintype.card V := by
  classical
  letI : Fintype c := Fintype.ofFinite c
  rw [Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_injective_not_surjective (fun x : c => (x : V))
    Subtype.val_injective
  intro hs
  apply hn
  refine { preconnected := ?_, nonempty := ?_ }
  · intro x y
    obtain ⟨a, rfl⟩ := hs x
    obtain ⟨b, rfl⟩ := hs y
    exact c.reachable_of_mem_supp a.property b.property
  · obtain ⟨x, _⟩ := c.nonempty_supp
    exact ⟨x⟩

/-- A counterexample has a connected, vertex-minimal and then edge-minimal
counterexample. No planarity restriction theorem or gluing principle is
assumed: a smaller nonplanar component contradicts vertex minimality. -/
theorem exists_connected_edgeMinimal_counterexample
    {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hG : ObstructionFree G) (hn : ¬ IsPlanar G) :
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)),
      ObstructionFree H ∧ H.Connected ∧ EdgeMinimalNonplanar H ∧
      ∀ m < n, ∀ K : SimpleGraph (Fin m), ObstructionFree K → IsPlanar K := by
  classical
  let P (n : ℕ) := ∃ H : SimpleGraph (Fin n), ObstructionFree H ∧ ¬ IsPlanar H
  have hex : ∃ n, P n := ⟨Fintype.card V, counterexample_on_fin hG hn⟩
  let n := Nat.find hex
  have hsmall : ∀ m < n, ∀ K : SimpleGraph (Fin m), ObstructionFree K → IsPlanar K := by
    intro m hm K hK
    by_contra hnp
    exact Nat.find_min hex hm ⟨K, hK, hnp⟩
  obtain ⟨K, hK, hnp⟩ := Nat.find_spec hex
  obtain ⟨H, _, hH, hmin⟩ := exists_edgeMinimal_counterexample hK hnp
  have hc : H.Connected := by
    by_contra hnc
    obtain ⟨c, _, hfree, hbad⟩ := connected_counterexample_of_not_isPlanar hH hmin.1
    letI : Fintype c := Fintype.ofFinite c
    have hlt : Fintype.card c < n := by
      simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using
        card_component_lt_of_not_connected hnc c
    have hcp : IsPlanar c.toSimpleGraph := by
      by_contra hcp
      obtain ⟨L, hL, hnot⟩ := counterexample_on_fin hfree hcp
      exact hnot (hsmall _ hlt L hL)
    exact hbad (isConnectedPlanar_of_isPlanar_of_connected hcp c.connected_toSimpleGraph)
  exact ⟨n, H, hH, hc, hmin, hsmall⟩

end Kuratowski
end GraphFormalization


/-! ## The face projection needed for the updated dual tree

A face-count identity alone does not specify where old dual edges attach.
We first construct the map from the split faces to the old faces and prove
that it is onto. This map will control the dual-tree vertex split.
-/
namespace GraphFormalization.EdgeInsertion
universe u v
open _root_.SimpleGraph

/-- Each orbit after a same-face successor exchange lies in one old orbit. -/
theorem switchedFace_sameCycle_imp {V : Type u} [Finite V] {G : SimpleGraph V}
    (R : RotationSystem G) (r s : G.Dart)
    (hface : R.facePerm.SameCycle r.symm s.symm)
    {a b : G.Dart} (h : (switchedFace R r s).SameCycle a b) :
    R.facePerm.SameCycle a b := by
  classical
  have hsame : R.facePerm.SameCycle (R.rotation r) (R.rotation s) := by
    simpa [RotationSystem.facePerm_apply] using hface.apply_left.apply_right
  apply sameCycle_map_of_step (switchedFace R r s) R.facePerm id ?_ h
  intro x
  have hx := (Equiv.Perm.SameCycle.refl R.facePerm x).apply_right
  by_cases hr : R.facePerm x = R.rotation r
  · have hxr : R.facePerm.SameCycle x (R.rotation r) := hr ▸ hx
    simpa [switchedFace, Equiv.Perm.mul_apply, hr] using hxr.trans hsame
  by_cases hs : R.facePerm x = R.rotation s
  · have hxs : R.facePerm.SameCycle x (R.rotation s) := hs ▸ hx
    simpa [switchedFace, Equiv.Perm.mul_apply, hs] using hxs.trans hsame.symm
  simpa only [switchedFace, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hr hs] using hx

/-- Collapse the split old-face orbits back to their original face. -/
noncomputable def switchedFaceProjection {V : Type u} [Finite V] {G : SimpleGraph V}
    (R : RotationSystem G) (r s : G.Dart)
    (hface : R.facePerm.SameCycle r.symm s.symm) :
    Quotient (Equiv.Perm.SameCycle.setoid (switchedFace R r s)) → R.Face :=
  Quotient.map id (fun _ _ h => switchedFace_sameCycle_imp R r s hface h)

theorem switchedFaceProjection_surjective {V : Type u} [Finite V]
    {G : SimpleGraph V} (R : RotationSystem G) (r s : G.Dart)
    (hface : R.facePerm.SameCycle r.symm s.symm) :
    Function.Surjective (switchedFaceProjection R r s hface) := by
  intro z
  induction z using Quotient.inductionOn with
  | _ d => exact ⟨Quotient.mk _ d, rfl⟩

/-- The actual new-face to old-face map, after restoring an edge. -/
noncomputable def restoredFaceProjection {V : Type u} [Fintype V]
    (G : SimpleGraph V) (e : G.edgeSet)
    (R : RotationSystem (G.deleteEdges {(e : Sym2 V)}))
    (r s : (G.deleteEdges {(e : Sym2 V)}).Dart)
    (hr : r.fst = (SimpleGraph.dartOfEdge G e).fst)
    (hs : s.fst = (SimpleGraph.dartOfEdge G e).snd)
    (hface : R.facePerm.SameCycle r.symm s.symm) :
    (restoreRotation G e R r s hr hs).Face → R.Face :=
  switchedFaceProjection R r s hface ∘ restoredFaceEquiv G e R r s hr hs

theorem restoredFaceProjection_surjective {V : Type u} [Fintype V]
    (G : SimpleGraph V) (e : G.edgeSet)
    (R : RotationSystem (G.deleteEdges {(e : Sym2 V)}))
    (r s : (G.deleteEdges {(e : Sym2 V)}).Dart)
    (hr : r.fst = (SimpleGraph.dartOfEdge G e).fst)
    (hs : s.fst = (SimpleGraph.dartOfEdge G e).snd)
    (hface : R.facePerm.SameCycle r.symm s.symm) :
    Function.Surjective (restoredFaceProjection G e R r s hr hs hface) :=
  (switchedFaceProjection_surjective R r s hface).comp
    (restoredFaceEquiv G e R r s hr hs).surjective

/-- Old darts keep their old incident face after the new-face projection. -/
theorem restoredFaceProjection_old {V : Type u} [Fintype V]
    (G : SimpleGraph V) (e : G.edgeSet)
    (R : RotationSystem (G.deleteEdges {(e : Sym2 V)}))
    (r s : (G.deleteEdges {(e : Sym2 V)}).Dart)
    (hr : r.fst = (SimpleGraph.dartOfEdge G e).fst)
    (hs : s.fst = (SimpleGraph.dartOfEdge G e).snd)
    (hface : R.facePerm.SameCycle r.symm s.symm)
    (d : (G.deleteEdges {(e : Sym2 V)}).Dart) :
    restoredFaceProjection G e R r s hr hs hface
      ((restoreRotation G e R r s hr hs).faceOfDart
        (SimpleGraph.Dart.ofLE (G.deleteEdges_le _) d)) = R.faceOfDart d := by
  change Quotient.mk _ (collapse r.symm (collapse (some s.symm)
    ((restoreDartEquiv G e).symm (restoreDartEquiv G e (some (some d)))))) = _
  simp only [Equiv.symm_apply_apply, collapse, RotationSystem.faceOfDart]

/-- The first restored dart projects to the original face at the first cut. -/
theorem restoredFaceProjection_new {V : Type u} [Fintype V]
    (G : SimpleGraph V) (e : G.edgeSet)
    (R : RotationSystem (G.deleteEdges {(e : Sym2 V)}))
    (r s : (G.deleteEdges {(e : Sym2 V)}).Dart)
    (hr : r.fst = (SimpleGraph.dartOfEdge G e).fst)
    (hs : s.fst = (SimpleGraph.dartOfEdge G e).snd)
    (hface : R.facePerm.SameCycle r.symm s.symm) :
    restoredFaceProjection G e R r s hr hs hface
      ((restoreRotation G e R r s hr hs).faceOfDart (SimpleGraph.dartOfEdge G e)) =
        R.faceOfDart r.symm := by
  change Quotient.mk _ (collapse r.symm (collapse (some s.symm)
    ((restoreDartEquiv G e).symm (restoreDartEquiv G e (some none))))) = _
  simp only [Equiv.symm_apply_apply, collapse, RotationSystem.faceOfDart]

/-- The other restored dart projects to the same old face. -/
theorem restoredFaceProjection_new_symm {V : Type u} [Fintype V]
    (G : SimpleGraph V) (e : G.edgeSet)
    (R : RotationSystem (G.deleteEdges {(e : Sym2 V)}))
    (r s : (G.deleteEdges {(e : Sym2 V)}).Dart)
    (hr : r.fst = (SimpleGraph.dartOfEdge G e).fst)
    (hs : s.fst = (SimpleGraph.dartOfEdge G e).snd)
    (hface : R.facePerm.SameCycle r.symm s.symm) :
    restoredFaceProjection G e R r s hr hs hface
      ((restoreRotation G e R r s hr hs).faceOfDart (SimpleGraph.dartOfEdge G e).symm) =
        R.faceOfDart r.symm := by
  change Quotient.mk _ (collapse r.symm (collapse (some s.symm)
    ((restoreDartEquiv G e).symm (restoreDartEquiv G e none)))) = _
  simp only [Equiv.symm_apply_apply, collapse, RotationSystem.faceOfDart]
  exact Quotient.sound hface.symm

end GraphFormalization.EdgeInsertion


namespace GraphFormalization.EdgeInsertion
universe u v
open _root_.SimpleGraph

/-- The two cut positions belong to different orbits after a genuine split.
A second split would contradict the finite cycle count after undoing the swap. -/
theorem switchedFace_separates {V : Type u} [Fintype V] {G : SimpleGraph V}
    (R : RotationSystem G) (r s : G.Dart) (hrs : r ≠ s)
    (hmissing : ¬ G.Adj r.fst s.fst)
    (hface : R.facePerm.SameCycle r.symm s.symm) :
    ¬ (switchedFace R r s).SameCycle (R.rotation r) (R.rotation s) := by
  classical
  let x := R.rotation r
  let y := R.rotation s
  let τ := switchedFace R r s
  have hxy : x ≠ y := R.rotation.injective.ne hrs
  have hsame : R.facePerm.SameCycle x y := by
    simpa [x, y, RotationSystem.facePerm_apply] using hface.apply_left.apply_right
  have hfix := switchedFace_ne_self R r s hmissing
  have hτ : Equiv.swap x y * R.facePerm = τ := by
    apply Equiv.ext
    intro d
    simp [τ, switchedFace, x, y, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  have hback : Equiv.swap x y * τ = R.facePerm := by
    rw [← hτ]
    simp [← mul_assoc]
  have hcount := Equiv.Perm.card_cycleFactors_add_one_swap_mul R.facePerm
    (R.facePerm_apply_ne_self x) (R.facePerm_apply_ne_self y) hxy hsame
    (by rw [hτ]; exact hfix x) (by rw [hτ]; exact hfix y)
  rw [hτ] at hcount
  intro h
  have hcount' := Equiv.Perm.card_cycleFactors_add_one_swap_mul τ
    (hfix x) (hfix y) hxy h
    (by rw [hback]; exact R.facePerm_apply_ne_self x)
    (by rw [hback]; exact R.facePerm_apply_ne_self y)
  rw [hback] at hcount'
  omega

/-- The two sides of the restored edge are distinct new faces. This supplies
an actual nonloop edge of the new dual tree, not just a cardinality increase. -/
theorem restored_edge_faces_ne {V : Type u} [Fintype V]
    (G : SimpleGraph V) (e : G.edgeSet)
    (R : RotationSystem (G.deleteEdges {(e : Sym2 V)}))
    (r s : (G.deleteEdges {(e : Sym2 V)}).Dart)
    (hr : r.fst = (SimpleGraph.dartOfEdge G e).fst)
    (hs : s.fst = (SimpleGraph.dartOfEdge G e).snd)
    (hface : R.facePerm.SameCycle r.symm s.symm) :
    (restoreRotation G e R r s hr hs).faceOfDart (SimpleGraph.dartOfEdge G e) ≠
      (restoreRotation G e R r s hr hs).faceOfDart (SimpleGraph.dartOfEdge G e).symm := by
  classical
  have hrs : r ≠ s := by
    intro h
    exact (SimpleGraph.dartOfEdge G e).adj.ne
      (hr.symm.trans ((congrArg (fun d => d.fst) h).trans hs))
  have hm : ¬ (G.deleteEdges {(e : Sym2 V)}).Adj r.fst s.fst := by
    rw [hr, hs]
    intro h
    have hh := (SimpleGraph.deleteEdges_adj.mp h).2
    apply hh
    change (SimpleGraph.dartOfEdge G e).edge ∈ ({(e : Sym2 V)} : Set (Sym2 V))
    simp
  intro h
  have hh := congrArg (restoredFaceEquiv G e R r s hr hs) h
  change Quotient.mk _ (collapse r.symm (collapse (some s.symm)
      ((restoreDartEquiv G e).symm (restoreDartEquiv G e (some none))))) =
    Quotient.mk _ (collapse r.symm (collapse (some s.symm)
      ((restoreDartEquiv G e).symm (restoreDartEquiv G e none)))) at hh
  simp only [Equiv.symm_apply_apply, collapse] at hh
  have hcycle : (switchedFace R r s).SameCycle r.symm s.symm := Quotient.exact hh
  apply switchedFace_separates R r s hrs hm hface
  have hstep := hcycle.apply_left.apply_right
  simpa only [switchedFace_first, switchedFace_second] using hstep.symm

/-- A surjection with precisely one extra domain point and a known double
fiber is injective away from either of those two points. -/
theorem injective_off_double_fiber {A : Type u} {B : Type v}
    [Fintype A] [Fintype B] (f : A → B) (hf : Function.Surjective f)
    (hcard : Fintype.card A = Fintype.card B + 1)
    (a b : A) (hab : a ≠ b) (heq : f a = f b) :
    Function.Injective (fun x : {x : A // x ≠ b} => f x) := by
  classical
  have hs : Function.Surjective (fun x : {x : A // x ≠ b} => f x) := by
    intro y
    obtain ⟨x, hx⟩ := hf y
    by_cases hxb : x = b
    · subst x
      exact ⟨⟨a, hab⟩, heq.trans hx⟩
    · exact ⟨⟨x, hxb⟩, hx⟩
  have hc : Fintype.card {x : A // x ≠ b} = Fintype.card B := by
    have h := Fintype.card_compl_set ({b} : Set A)
    simp [hcard]
  exact ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨hs, hc⟩).1

end GraphFormalization.EdgeInsertion


namespace GraphFormalization.EdgeInsertion
universe u v
open _root_.SimpleGraph

/-- The only possible collision of a one-extra-point surjection is its
known double fiber. -/
theorem fiber_eq_or_pair {A : Type u} {B : Type v} [Fintype A] [Fintype B]
    (f : A → B) (hf : Function.Surjective f)
    (hcard : Fintype.card A = Fintype.card B + 1)
    (a b : A) (hab : a ≠ b) (heq : f a = f b)
    (x y : A) (hxy : f x = f y) :
    x = y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  classical
  have hi := injective_off_double_fiber f hf hcard a b hab heq
  by_cases hx : x = b
  · subst x
    by_cases hy : y = b
    · exact Or.inl hy.symm
    · have ha : a = y := congrArg Subtype.val (hi (a₁ := ⟨a, hab⟩) (a₂ := ⟨y, hy⟩)
        (heq.trans hxy))
      exact Or.inr (Or.inr ⟨rfl, ha.symm⟩)
  by_cases hy : y = b
  · subst y
    have ha : x = a := congrArg Subtype.val (hi (a₁ := ⟨x, hx⟩) (a₂ := ⟨a, hab⟩)
      (hxy.trans heq.symm))
    exact Or.inr (Or.inl ⟨ha, rfl⟩)
  exact Or.inl (congrArg Subtype.val (hi (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy))

/-- All unchanged faces have singleton fibers. Exactly the two sides of
new edge can have the same old face. -/
theorem restoredFaceProjection_fiber {V : Type u} [Fintype V]
    (G : SimpleGraph V) (e : G.edgeSet)
    (R : RotationSystem (G.deleteEdges {(e : Sym2 V)}))
    (r s : (G.deleteEdges {(e : Sym2 V)}).Dart)
    (hr : r.fst = (SimpleGraph.dartOfEdge G e).fst)
    (hs : s.fst = (SimpleGraph.dartOfEdge G e).snd)
    (hface : R.facePerm.SameCycle r.symm s.symm)
    (x y : (restoreRotation G e R r s hr hs).Face)
    (hxy : restoredFaceProjection G e R r s hr hs hface x =
      restoredFaceProjection G e R r s hr hs hface y) :
    x = y ∨
      (x = (restoreRotation G e R r s hr hs).faceOfDart (SimpleGraph.dartOfEdge G e) ∧
       y = (restoreRotation G e R r s hr hs).faceOfDart (SimpleGraph.dartOfEdge G e).symm) ∨
      (x = (restoreRotation G e R r s hr hs).faceOfDart (SimpleGraph.dartOfEdge G e).symm ∧
       y = (restoreRotation G e R r s hr hs).faceOfDart (SimpleGraph.dartOfEdge G e)) := by
  classical
  apply fiber_eq_or_pair _ (restoredFaceProjection_surjective G e R r s hr hs hface)
    (restoreRotation_faceCard_of_sameFace G e R r s hr hs hface) _ _
    (restored_edge_faces_ne G e R r s hr hs hface) _ x y hxy
  rw [restoredFaceProjection_new, restoredFaceProjection_new_symm]

/-- Connectivity lifts through a surjection when each fiber is connected
and each base edge has at least one lifted edge. -/
theorem connected_of_connected_fibers {A : Type u} {B : Type v}
    (U : SimpleGraph A) (T : SimpleGraph B) (f : A → B)
    (hf : Function.Surjective f) (hT : T.Connected)
    (hfiber : ∀ x y, f x = f y → U.Reachable x y)
    (hedge : ∀ a b, T.Adj a b →
      ∃ x y, f x = a ∧ f y = b ∧ U.Adj x y) : U.Connected := by
  have hlift : ∀ {a b : B} (p : T.Walk a b) (x y : A),
      f x = a → f y = b → U.Reachable x y := by
    intro a b p
    induction p with
    | nil =>
      intro x y hx hy
      exact hfiber x y (hx.trans hy.symm)
    | @cons a b c hab p ih =>
      intro x y hx hy
      obtain ⟨x₀, y₀, hx₀, hy₀, hxy₀⟩ := hedge a b hab
      exact (hfiber x x₀ (hx.trans hx₀.symm)).trans
        (hxy₀.reachable.trans (ih y₀ y hy₀ hy))
  have hne : Nonempty A := by
    obtain ⟨b⟩ := hT.nonempty
    obtain ⟨a, _⟩ := hf b
    exact ⟨a⟩
  exact { preconnected := fun x y => hlift (hT (f x) (f y)).some x y rfl rfl
          nonempty := hne }

end GraphFormalization.EdgeInsertion


namespace GraphFormalization.EdgeInsertion
universe u
open _root_.SimpleGraph

/-- The old certificate identifies the primal edge represented by each dual
edge, together with an oriented dart witnessing its two incident faces. -/
noncomputable def oldDualDart {V : Type u} {H : SimpleGraph V}
    {R : RotationSystem H} (C : R.TreeCotreeCertificate) (t : C.dualTree.edgeSet) : H.Dart :=
  Classical.choose (C.dual_part_is_face_edge
    (C.edgePartition.symm (Sum.inr t)) t (C.edgePartition.apply_symm_apply _))

theorem oldDualDart_faces {V : Type u} {H : SimpleGraph V}
    {R : RotationSystem H} (C : R.TreeCotreeCertificate) (t : C.dualTree.edgeSet) :
    (t : Sym2 R.Face) = s(R.faceOfDart (oldDualDart C t),
      R.faceOfDart (oldDualDart C t).symm) :=
  (Classical.choose_spec (C.dual_part_is_face_edge
    (C.edgePartition.symm (Sum.inr t)) t (C.edgePartition.apply_symm_apply _))).2

section DualTree
variable {V : Type u} [Fintype V]
variable (G : SimpleGraph V) (e : G.edgeSet)
variable (R : RotationSystem (G.deleteEdges {(e : Sym2 V)}))
variable (r s : (G.deleteEdges {(e : Sym2 V)}).Dart)
variable (hr : r.fst = (SimpleGraph.dartOfEdge G e).fst)
variable (hs : s.fst = (SimpleGraph.dartOfEdge G e).snd)
variable (C : R.TreeCotreeCertificate)

/-- Keep the primal edge representing an old dual edge, but read its faces
in the restored rotation system. -/
noncomputable def liftedDualEdge (t : C.dualTree.edgeSet) :
    Sym2 (restoreRotation G e R r s hr hs).Face :=
  s((restoreRotation G e R r s hr hs).faceOfDart
      (SimpleGraph.Dart.ofLE (G.deleteEdges_le _) (oldDualDart C t)),
    (restoreRotation G e R r s hr hs).faceOfDart
      (SimpleGraph.Dart.ofLE (G.deleteEdges_le _) (oldDualDart C t).symm))

/-- The dual-tree candidate contains all lifted old dual edges and the new
edge joining the two new faces. It is constructed from the original certificate. -/
noncomputable def restoredDualTree : SimpleGraph (restoreRotation G e R r s hr hs).Face :=
  SimpleGraph.fromEdgeSet
    (Set.range (liftedDualEdge G e R r s hr hs C) ∪
      {s((restoreRotation G e R r s hr hs).faceOfDart (SimpleGraph.dartOfEdge G e),
        (restoreRotation G e R r s hr hs).faceOfDart (SimpleGraph.dartOfEdge G e).symm)})

theorem liftedDualEdge_projection (hface : R.facePerm.SameCycle r.symm s.symm)
    (t : C.dualTree.edgeSet) :
    Sym2.map (restoredFaceProjection G e R r s hr hs hface)
      (liftedDualEdge G e R r s hr hs C t) = (t : Sym2 R.Face) := by
  unfold liftedDualEdge
  rw [Sym2.map_mk, restoredFaceProjection_old, restoredFaceProjection_old]
  exact (oldDualDart_faces C t).symm

theorem restoredDualTree_connected (hface : R.facePerm.SameCycle r.symm s.symm) :
    (restoredDualTree G e R r s hr hs C).Connected := by
  classical
  let N := restoreRotation G e R r s hr hs
  let U := restoredDualTree G e R r s hr hs C
  let f := restoredFaceProjection G e R r s hr hs hface
  let a := N.faceOfDart (SimpleGraph.dartOfEdge G e)
  let b := N.faceOfDart (SimpleGraph.dartOfEdge G e).symm
  have hab : U.Adj a b := by
    apply (SimpleGraph.fromEdgeSet_adj _).mpr
    exact ⟨Or.inr rfl, restored_edge_faces_ne G e R r s hr hs hface⟩
  apply connected_of_connected_fibers U C.dualTree f
    (restoredFaceProjection_surjective G e R r s hr hs hface) C.dualTree_isTree.connected
  · intro x y hxy
    rcases restoredFaceProjection_fiber G e R r s hr hs hface x y hxy with h | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · subst y
      exact SimpleGraph.Reachable.refl _
    · exact hx.symm ▸ hy.symm ▸ hab.reachable
    · exact hx.symm ▸ hy.symm ▸ hab.symm.reachable
  · intro x y hxy
    let t : C.dualTree.edgeSet := ⟨s(x, y), (C.dualTree.mem_edgeSet).mpr hxy⟩
    let d := oldDualDart C t
    let u := N.faceOfDart (SimpleGraph.Dart.ofLE (G.deleteEdges_le _) d)
    let v := N.faceOfDart (SimpleGraph.Dart.ofLE (G.deleteEdges_le _) d.symm)
    have hu : f u = R.faceOfDart d := restoredFaceProjection_old G e R r s hr hs hface d
    have hv : f v = R.faceOfDart d.symm := restoredFaceProjection_old G e R r s hr hs hface d.symm
    have ht : s(f u, f v) = s(x, y) := by
      rw [hu, hv]
      exact (oldDualDart_faces C t).symm
    have huv : U.Adj u v := by
      apply (SimpleGraph.fromEdgeSet_adj _).mpr
      refine ⟨Or.inl ⟨t, rfl⟩, ?_⟩
      intro he
      have hd : s(x, y).IsDiag := ht ▸ (he ▸ (by simp : s(f v, f v).IsDiag))
      exact hxy.ne (Sym2.mk_isDiag_iff.mp hd)
    rcases Sym2.eq_iff.mp ht with hh | hh
    · exact ⟨u, v, hh.1, hh.2, huv⟩
    · exact ⟨v, u, hh.2, hh.1, huv.symm⟩

end DualTree
end GraphFormalization.EdgeInsertion

namespace GraphFormalization.EdgeInsertion
universe u
open _root_.SimpleGraph
variable {V : Type u} [Fintype V]
variable (G : SimpleGraph V) (e : G.edgeSet)
variable (R : RotationSystem (G.deleteEdges {(e : Sym2 V)}))
variable (r s : (G.deleteEdges {(e : Sym2 V)}).Dart)
variable (hr : r.fst = (SimpleGraph.dartOfEdge G e).fst)
variable (hs : s.fst = (SimpleGraph.dartOfEdge G e).snd)
variable (C : R.TreeCotreeCertificate)

/-- The constructed dual graph is a tree. Connectivity comes from the
face projection; the old tree and the one extra face give the sharp edge bound. -/
theorem restoredDualTree_isTree (hface : R.facePerm.SameCycle r.symm s.symm) :
    (restoredDualTree G e R r s hr hs C).IsTree := by
  classical
  let N := restoreRotation G e R r s hr hs
  let U := restoredDualTree G e R r s hr hs C
  let q := s(N.faceOfDart (SimpleGraph.dartOfEdge G e),
    N.faceOfDart (SimpleGraph.dartOfEdge G e).symm)
  let L := liftedDualEdge G e R r s hr hs C
  let S := insert q (Finset.univ.image L)
  have hsub : U.edgeFinset ⊆ S := by
    intro z hz
    have hm : z ∈ U.edgeSet := by simpa using hz
    change z ∈ (SimpleGraph.fromEdgeSet (Set.range L ∪ {q})).edgeSet at hm
    rw [SimpleGraph.edgeSet_fromEdgeSet] at hm
    rcases hm.1 with ⟨t, rfl⟩ | heq
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩)
    · have he : z = q := heq
      exact he.symm ▸ Finset.mem_insert_self _ _
  have hupper : U.edgeFinset.card ≤ C.dualTree.edgeFinset.card + 1 := by
    calc
      U.edgeFinset.card ≤ S.card := Finset.card_le_card hsub
      _ ≤ (Finset.univ.image L).card + 1 := Finset.card_insert_le _ _
      _ ≤ Fintype.card C.dualTree.edgeSet + 1 := by
        simpa using Nat.add_le_add_right (Finset.card_image_le (s := Finset.univ) (f := L)) 1
      _ = C.dualTree.edgeFinset.card + 1 := by rw [SimpleGraph.card_edgeSet]
  have hconn := restoredDualTree_connected G e R r s hr hs C hface
  have hlower := hconn.card_vert_le_card_edgeSet_add_one
  have hold := C.dualTree_isTree.card_edgeFinset
  have hfaces := restoreRotation_faceCard_of_sameFace G e R r s hr hs hface
  change Fintype.card N.Face = Fintype.card R.Face + 1 at hfaces
  simp only [← SimpleGraph.card_edgeSet] at hupper hold
  simp only [Nat.card_eq_fintype_card] at hlower
  change Fintype.card N.Face ≤ Fintype.card U.edgeSet + 1 at hlower
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨hconn, ?_⟩
  simp only [Nat.card_eq_fintype_card]
  change Fintype.card U.edgeSet + 1 = Fintype.card N.Face
  omega

end GraphFormalization.EdgeInsertion

namespace GraphFormalization.EdgeInsertion
universe u v
open _root_.SimpleGraph

/-- The original edge set consists of the surviving edges and the one
restored edge. This equivalence preserves the actual unordered edges. -/
noncomputable def restoreHostEdgeEquiv {V : Type u} (G : SimpleGraph V) (e : G.edgeSet) :
    Option (G.deleteEdges {(e : Sym2 V)}).edgeSet ≃ G.edgeSet := by
  classical
  let E : (G.deleteEdges {(e : Sym2 V)}).edgeSet ≃ {z : G.edgeSet // z ≠ e} :=
    { toFun := fun z => ⟨⟨z, SimpleGraph.edgeSet_mono (G.deleteEdges_le _) z.property⟩, by
        intro he
        have hz : (z : Sym2 V) ∈ G.edgeSet ∧ (z : Sym2 V) ≠ e := by
          simpa using z.property
        exact hz.2 (congrArg Subtype.val he)⟩
      invFun := fun z => ⟨z.1, by
        have hn : (z.1 : Sym2 V) ≠ e := fun h => z.2 (Subtype.ext h)
        simpa using And.intro z.1.property hn⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Equiv.optionCongr E).trans (Equiv.optionSubtypeNe e)

@[simp] theorem restoreHostEdgeEquiv_none {V : Type u} (G : SimpleGraph V) (e : G.edgeSet) :
    restoreHostEdgeEquiv G e none = e := rfl

@[simp] theorem restoreHostEdgeEquiv_some_coe {V : Type u} (G : SimpleGraph V) (e : G.edgeSet)
    (z : (G.deleteEdges {(e : Sym2 V)}).edgeSet) :
    (restoreHostEdgeEquiv G e (some z) : Sym2 V) = z := rfl

/-- Adding a new dual edge leaves the primal summand unchanged. -/
def optionSumEquiv (A : Type u) (B : Type v) : Option (A ⊕ B) ≃ A ⊕ Option B where
  toFun
    | none => Sum.inr none
    | some (Sum.inl a) => Sum.inl a
    | some (Sum.inr b) => Sum.inr (some b)
  invFun
    | Sum.inl a => some (Sum.inl a)
    | Sum.inr none => none
    | Sum.inr (some b) => some (Sum.inr b)
  left_inv := by rintro (_ | (_ | _)) <;> rfl
  right_inv := by rintro (_ | (_ | _)) <;> rfl

section DualEdgeEquiv
variable {V : Type u} [Fintype V]
variable (G : SimpleGraph V) (e : G.edgeSet)
variable (R : RotationSystem (G.deleteEdges {(e : Sym2 V)}))
variable (r s : (G.deleteEdges {(e : Sym2 V)}).Dart)
variable (hr : r.fst = (SimpleGraph.dartOfEdge G e).fst)
variable (hs : s.fst = (SimpleGraph.dartOfEdge G e).snd)
variable (C : R.TreeCotreeCertificate)
variable (hface : R.facePerm.SameCycle r.symm s.symm)

/-- Map an old dual edge, or the new edge, to an edge of the constructed tree. -/
noncomputable def restoredDualEdge : Option C.dualTree.edgeSet →
    (restoredDualTree G e R r s hr hs C).edgeSet
  | none => ⟨s((restoreRotation G e R r s hr hs).faceOfDart (SimpleGraph.dartOfEdge G e),
      (restoreRotation G e R r s hr hs).faceOfDart (SimpleGraph.dartOfEdge G e).symm), by
        apply (SimpleGraph.mem_edgeSet _).mpr
        apply (SimpleGraph.fromEdgeSet_adj _).mpr
        exact ⟨Or.inr rfl, restored_edge_faces_ne G e R r s hr hs hface⟩⟩
  | some t => ⟨liftedDualEdge G e R r s hr hs C t, by
      rw [restoredDualTree, SimpleGraph.edgeSet_fromEdgeSet]
      refine ⟨Or.inl ⟨t, rfl⟩, ?_⟩
      intro hd
      have hm := Sym2.IsDiag.map (f := restoredFaceProjection G e R r s hr hs hface) hd
      rw [liftedDualEdge_projection G e R r s hr hs C hface t] at hm
      exact C.dualTree.not_isDiag_of_mem_edgeSet t.property hm⟩

/-- The dual-edge map is onto by the construction of the new dual graph. -/
theorem restoredDualEdge_surjective :
    Function.Surjective (restoredDualEdge G e R r s hr hs C hface) := by
  intro z
  have hz : (z : Sym2 _) ∈ (restoredDualTree G e R r s hr hs C).edgeSet := z.property
  change (z : Sym2 _) ∈ (SimpleGraph.fromEdgeSet
    (Set.range (liftedDualEdge G e R r s hr hs C) ∪
      {s((restoreRotation G e R r s hr hs).faceOfDart (SimpleGraph.dartOfEdge G e),
        (restoreRotation G e R r s hr hs).faceOfDart (SimpleGraph.dartOfEdge G e).symm)})).edgeSet at hz
  rw [SimpleGraph.edgeSet_fromEdgeSet] at hz
  rcases hz.1 with ⟨t, ht⟩ | ht
  · exact ⟨some t, Subtype.ext ht⟩
  · exact ⟨none, Subtype.ext ht.symm⟩

/-- There are no identifications among the old dual edges or with the new
edge: surjectivity and the two tree cardinalities prove bijectivity. -/
noncomputable def restoredDualEdgeEquiv : Option C.dualTree.edgeSet ≃
    (restoredDualTree G e R r s hr hs C).edgeSet := by
  classical
  apply Equiv.ofBijective (restoredDualEdge G e R r s hr hs C hface)
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  refine ⟨restoredDualEdge_surjective G e R r s hr hs C hface, ?_⟩
  have ho := C.dualTree_isTree.card_edgeFinset
  have hn := (restoredDualTree_isTree G e R r s hr hs C hface).card_edgeFinset
  have hf := restoreRotation_faceCard_of_sameFace G e R r s hr hs hface
  simp only [← SimpleGraph.card_edgeSet] at ho hn
  change Fintype.card (restoreRotation G e R r s hr hs).Face = Fintype.card R.Face + 1 at hf
  simp only [Fintype.card_option]
  omega

/-- The complete updated edge partition, before its incidence fields are
assembled into a certificate. -/
noncomputable def restoredEdgePartition : G.edgeSet ≃
    C.primalTree.edgeSet ⊕ (restoredDualTree G e R r s hr hs C).edgeSet :=
  (restoreHostEdgeEquiv G e).symm.trans
    ((Equiv.optionCongr C.edgePartition).trans
      ((optionSumEquiv _ _).trans
        (Equiv.sumCongr (Equiv.refl _) (restoredDualEdgeEquiv G e R r s hr hs C hface))))

end DualEdgeEquiv
end GraphFormalization.EdgeInsertion

namespace GraphFormalization.EdgeInsertion
universe u
open _root_.SimpleGraph
variable {V : Type u} [Fintype V]
variable (G : SimpleGraph V) (e : G.edgeSet)
variable (R : RotationSystem (G.deleteEdges {(e : Sym2 V)}))
variable (r s : (G.deleteEdges {(e : Sym2 V)}).Dart)
variable (hr : r.fst = (SimpleGraph.dartOfEdge G e).fst)
variable (hs : s.fst = (SimpleGraph.dartOfEdge G e).snd)
variable (C : R.TreeCotreeCertificate)
variable (hface : R.facePerm.SameCycle r.symm s.symm)

private theorem restoredEdgePartition_source
    (z : Option (G.deleteEdges {(e : Sym2 V)}).edgeSet) :
    restoredEdgePartition G e R r s hr hs C hface (restoreHostEdgeEquiv G e z) =
      (Equiv.sumCongr (Equiv.refl _) (restoredDualEdgeEquiv G e R r s hr hs C hface))
        (optionSumEquiv _ _ (Option.map C.edgePartition z)) := by
  simp only [restoredEdgePartition, Equiv.trans_apply, Equiv.symm_apply_apply,
    Equiv.optionCongr_apply]

/-- The full tree--cotree certificate after same-face edge insertion.
The old primal tree is retained, the dual tree is explicitly split, and
both incidence conditions are proved using the old edge representatives. -/
noncomputable def restoreTreeCotreeCertificate :
    (restoreRotation G e R r s hr hs).TreeCotreeCertificate := by
  classical
  let P := restoredEdgePartition G e R r s hr hs C hface
  let D := restoredDualEdgeEquiv G e R r s hr hs C hface
  refine
    { primalTree := C.primalTree
      primalTree_le := le_trans C.primalTree_le (G.deleteEdges_le _)
      primalTree_isTree := C.primalTree_isTree
      dualTree := restoredDualTree G e R r s hr hs C
      dualTree_isTree := restoredDualTree_isTree G e R r s hr hs C hface
      edgePartition := P
      primal_part_preserves_edge := ?_
      dual_part_is_face_edge := ?_ }
  · intro z t hz
    let z₀ := C.edgePartition.symm (Sum.inl t)
    have hp : P (restoreHostEdgeEquiv G e (some z₀)) = Sum.inl t := by
      rw [restoredEdgePartition_source]
      simp [z₀, optionSumEquiv]
    have he : z = restoreHostEdgeEquiv G e (some z₀) := P.injective (hz.trans hp.symm)
    rw [he, restoreHostEdgeEquiv_some_coe]
    exact C.primal_part_preserves_edge z₀ t (C.edgePartition.apply_symm_apply _)
  · intro z t hz
    obtain ⟨o, ho⟩ := D.surjective t
    subst t
    cases o with
    | none =>
      have hp : P (restoreHostEdgeEquiv G e none) = Sum.inr (D none) := by
        rw [restoredEdgePartition_source]
        rfl
      have he : z = e := P.injective (hz.trans hp.symm)
      refine ⟨SimpleGraph.dartOfEdge G e, ?_, ?_⟩
      · simp [he]
      · rfl
    | some t =>
      let z₀ := C.edgePartition.symm (Sum.inr t)
      have hp : P (restoreHostEdgeEquiv G e (some z₀)) = Sum.inr (D (some t)) := by
        rw [restoredEdgePartition_source]
        simp [z₀, optionSumEquiv, D]
      have he : z = restoreHostEdgeEquiv G e (some z₀) := P.injective (hz.trans hp.symm)
      let d := oldDualDart C t
      refine ⟨SimpleGraph.Dart.ofLE (G.deleteEdges_le _) d, ?_, ?_⟩
      · rw [he, restoreHostEdgeEquiv_some_coe]
        exact (Classical.choose_spec (C.dual_part_is_face_edge
          (C.edgePartition.symm (Sum.inr t)) t (C.edgePartition.apply_symm_apply _))).1
      · rfl

/-- Same-face insertion yields a connected plane embedding of the restored graph. -/
noncomputable def restoreConnectedPlaneEmbedding : ConnectedPlaneEmbedding G :=
  .cellular (restoreRotation G e R r s hr hs)
    (restoreTreeCotreeCertificate G e R r s hr hs C hface)

end GraphFormalization.EdgeInsertion

namespace GraphFormalization
universe u
open _root_.SimpleGraph

/-- Every component of a connected graph is isomorphic to the whole graph. -/
noncomputable def connectedComponentIso {V : Type u} {G : SimpleGraph V}
    (hc : G.Connected) (c : G.ConnectedComponent) : c.toSimpleGraph ≃g G := by
  classical
  let v := Classical.choose c.nonempty_supp
  have hv := Classical.choose_spec c.nonempty_supp
  have hmem (x : V) : x ∈ c.supp :=
    (c.mem_supp_iff x).mpr ((ConnectedComponent.sound (hc x v)).trans ((c.mem_supp_iff v).mp hv))
  exact
    { toEquiv :=
        { toFun := Subtype.val
          invFun := fun x => ⟨x, hmem x⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      map_rel_iff' := Iff.rfl }

namespace ConnectedPlaneEmbedding

theorem connected {V : Type u} {G : SimpleGraph V} (P : ConnectedPlaneEmbedding G) :
    G.Connected := by
  cases P with
  | isolated E _ =>
    have hn : Nonempty V := ⟨E.symm PUnit.unit⟩
    refine { preconnected := ?_, nonempty := hn }
    intro x y
    have he : x = y := E.injective (Subsingleton.elim _ _)
    subst y
    exact SimpleGraph.Reachable.refl _
  | cellular R C => exact C.primalTree_isTree.connected.mono C.primalTree_le

/-- A connected plane embedding gives a plane embedding on each component. -/
theorem isPlanar {V : Type u} [Finite V] {G : SimpleGraph V}
    (P : ConnectedPlaneEmbedding G) : IsPlanar G := by
  intro c
  exact ⟨P.mapIso (connectedComponentIso P.connected c).symm⟩

end ConnectedPlaneEmbedding

namespace Kuratowski

/-- In a minimal nonplanar graph, no certified embedding of a cycle-edge
 deletion can place the two selected endpoint corners on one face. This is
 the precise obstruction to be contradicted by the re-embedding argument. -/
theorem EdgeMinimalNonplanar.not_sameFace_of_deletion_certificate
    {V : Type u} [Fintype V] {G : SimpleGraph V} (hG : EdgeMinimalNonplanar G)
    (e : G.edgeSet) (R : RotationSystem (G.deleteEdges {(e : Sym2 V)}))
    (C : R.TreeCotreeCertificate)
    (r s : (G.deleteEdges {(e : Sym2 V)}).Dart)
    (hr : r.fst = (SimpleGraph.dartOfEdge G e).fst)
    (hs : s.fst = (SimpleGraph.dartOfEdge G e).snd) :
    ¬ R.facePerm.SameCycle r.symm s.symm := by
  intro hface
  exact hG.1 (EdgeInsertion.restoreConnectedPlaneEmbedding G e R r s hr hs C hface).isPlanar

end Kuratowski
end GraphFormalization

/-! ## Recovering a tree–cotree certificate from a spherical rotation -/

namespace GraphFormalization.EdgeInsertion
universe u
open _root_.SimpleGraph

private theorem erasePair_apply_cases {α : Type u} [DecidableEq α]
    (p : Equiv.Perm α) (x y z : α) (hzx : z ≠ x) (hzy : z ≠ y)
    (hpxy : p x ≠ y) (hpyx : p y ≠ x) :
    Equiv.Perm.erasePair p x y z =
      if p z = x then p x else if p z = y then p y else p z := by
  unfold Equiv.Perm.erasePair
  by_cases hx : p z = x
  · rw [if_pos hx]
    have hz := Equiv.Perm.erasePoint_apply_of_apply_eq p hx
    rw [Equiv.Perm.erasePoint_apply_of_ne _ hzy (hz ▸ hpxy), hz]
  · rw [if_neg hx]
    have hz := Equiv.Perm.erasePoint_apply_of_ne p hzx hx
    by_cases hy : p z = y
    · rw [if_pos hy]
      have he : Equiv.Perm.erasePoint p x y = p y :=
        Equiv.Perm.erasePoint_apply_of_ne p (by
          intro h; exact hx (hy.trans h)) hpyx
      rw [Equiv.Perm.erasePoint_apply_of_apply_eq _ (hz.trans hy), he]
    · rw [if_neg hy, Equiv.Perm.erasePoint_apply_of_ne _ hzy (hz ▸ hy), hz]

section InverseDeletion
variable {V : Type u} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Deleting an edge and reinserting it immediately after its old
predecessors recovers the original rotation, not just its Euler count. -/
theorem restoreRotation_deleteEdge (R : RotationSystem G) (e : G.edgeSet)
    (r s : (G.deleteEdges {(e : Sym2 V)}).Dart)
    (hr : r.fst = (SimpleGraph.dartOfEdge G e).fst)
    (hs : s.fst = (SimpleGraph.dartOfEdge G e).snd)
    (hpr : R.rotation (SimpleGraph.Dart.ofLE (G.deleteEdges_le _) r) =
      SimpleGraph.dartOfEdge G e)
    (hps : R.rotation (SimpleGraph.Dart.ofLE (G.deleteEdges_le _) s) =
      (SimpleGraph.dartOfEdge G e).symm) :
    restoreRotation G e (R.deleteEdge e) r s hr hs = R := by
  classical
  let q := SimpleGraph.dartOfEdge G e
  let i := SimpleGraph.Dart.ofLE (G.deleteEdges_le {(e : Sym2 V)})
  have hq : q ≠ q.symm := (SimpleGraph.dartOfEdge_symm_ne G e).symm
  have hrs : r ≠ s := fun h => hq (hpr.symm.trans ((congrArg (fun d => R.rotation (i d)) h).trans hps))
  have hcross : R.rotation q ≠ q.symm := by
    intro h
    exact q.adj.ne ((R.rotation_fst q).symm.trans (congrArg (fun d => d.fst) h))
  have hcross' : R.rotation q.symm ≠ q := by
    intro h
    exact q.adj.ne ((congrArg (fun d => d.fst) h).symm.trans (R.rotation_fst q.symm))
  have hd (d : (G.deleteEdges {(e : Sym2 V)}).Dart) :
      i ((R.deleteEdge e).rotation d) =
        if R.rotation (i d) = q then R.rotation q
        else if R.rotation (i d) = q.symm then R.rotation q.symm
        else R.rotation (i d) := by
    have h := congrArg Subtype.val (RotationSystem.dartEquivDeleteEdge_rotationPermDeleteEdge R e d)
    change i ((R.deleteEdge e).rotation d) =
      Equiv.Perm.erasePair R.rotation q q.symm (i d) at h
    exact h.trans (erasePair_apply_cases R.rotation q q.symm (i d)
      (SimpleGraph.dartEquivDeleteEdge G e d).property.1
      (SimpleGraph.dartEquivDeleteEdge G e d).property.2 hcross hcross')
  have hdr : i ((R.deleteEdge e).rotation r) = R.rotation q := by
    rw [hd, hpr, if_pos rfl]
  have hds : i ((R.deleteEdge e).rotation s) = R.rotation q.symm := by
    rw [hd, hps, if_neg hq.symm, if_pos rfl]
  have hrot : (restoreRotation G e (R.deleteEdge e) r s hr hs).rotation = R.rotation := by
    apply Equiv.ext
    intro d
    obtain ⟨d, rfl⟩ := (restoreDartEquiv G e).surjective d
    change (Equiv.Perm.transport (restoreDartEquiv G e)
      (insertTwo (R.deleteEdge e).rotation r s)) (restoreDartEquiv G e d) = _
    rw [Equiv.Perm.transport_apply]
    rcases d with _ | (_ | d)
    · rw [insertTwo_none _ _ _ hrs]
      exact hds
    · rw [insertTwo_first]
      exact hdr
    · by_cases hdr' : d = r
      · subst d
        rw [insertTwo_at_first _ _ _ hrs]
        exact hpr.symm
      by_cases hds' : d = s
      · subst d
        rw [insertTwo_at_second]
        exact hps.symm
      rw [insertTwo_old _ _ _ _ hdr' hds']
      change i ((R.deleteEdge e).rotation d) = R.rotation (i d)
      have hn₁ : R.rotation (i d) ≠ q := by
        intro h
        have hh := R.rotation.injective (h.trans hpr.symm)
        apply hdr'
        apply SimpleGraph.Dart.toProd_injective
        exact congrArg (fun z : G.Dart => z.toProd) hh
      have hn₂ : R.rotation (i d) ≠ q.symm := by
        intro h
        have hh := R.rotation.injective (h.trans hps.symm)
        apply hds'
        apply SimpleGraph.Dart.toProd_injective
        exact congrArg (fun z : G.Dart => z.toProd) hh
      rw [hd, if_neg hn₁, if_neg hn₂]
  have hext {A B : RotationSystem G} (h : A.rotation = B.rotation) : A = B := by
    cases A
    cases B
    cases h
    rfl
  exact hext hrot

end InverseDeletion
end GraphFormalization.EdgeInsertion

namespace GraphFormalization.EdgeInsertion
open _root_.Equiv.Perm
universe u
variable {α : Type u} [Finite α] [DecidableEq α]
private theorem swap_mul_sameCycle_of_not_sameCycle (p : Equiv.Perm α) (x y : α)
    (hxy : ¬ p.SameCycle x y) :
    (Equiv.swap x y * p).SameCycle x y := by
  classical
  let q := Equiv.swap x y * p
  have hex : ∃ k : ℕ, 0 < k ∧ (p ^ k) x = x := by
    obtain ⟨k, hk⟩ := ((SameCycle.refl p x).apply_left).exists_nat_pow_eq
    exact ⟨k + 1, by omega, by simpa only [pow_succ, mul_apply] using hk⟩
  let k := Nat.find hex
  have hk : 0 < k ∧ (p ^ k) x = x := Nat.find_spec hex
  have hpow : ∀ i < k, (q ^ i) x = (p ^ i) x := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      have hp : (p ^ (i + 1)) x ≠ x := by
        intro he
        exact Nat.find_min hex hi ⟨by omega, he⟩
      have hy : (p ^ (i + 1)) x ≠ y := by
        intro he
        exact hxy ⟨(i + 1 : ℕ), by simpa only [zpow_natCast] using he⟩
      rw [pow_succ', mul_apply, ih (by omega)]
      change Equiv.swap x y (p ((p ^ i) x)) = _
      have hpi : p ((p ^ i) x) = (p ^ (i + 1)) x := by rw [pow_succ', mul_apply]
      rw [hpi]
      exact Equiv.swap_apply_of_ne_of_ne hp hy
  have hlast : (q ^ k) x = y := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk.1)
    have hjlt : j < k := by omega
    rw [hj, pow_succ', mul_apply, hpow j hjlt]
    change Equiv.swap x y (p ((p ^ j) x)) = y
    have hreturn : p ((p ^ j) x) = x := by
      simpa only [hj, pow_succ', mul_apply] using hk.2
    simp [hreturn]
  exact ⟨(k : ℤ), by simpa only [zpow_natCast] using hlast⟩

end GraphFormalization.EdgeInsertion
namespace GraphFormalization.EdgeInsertion
universe u
open _root_.SimpleGraph
variable {V : Type u} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The two corners left by deleting a face-separating edge lie on the
merged face, and reinserting there recovers the given rotation exactly. -/
theorem exists_restore_corners (R : RotationSystem G) (e : G.edgeSet)
    (hface : ¬ R.facePerm.SameCycle (SimpleGraph.dartOfEdge G e)
      (SimpleGraph.dartOfEdge G e).symm) :
    ∃ (r s : (G.deleteEdges {(e : Sym2 V)}).Dart)
      (hr : r.fst = (SimpleGraph.dartOfEdge G e).fst)
      (hs : s.fst = (SimpleGraph.dartOfEdge G e).snd),
      (R.deleteEdge e).facePerm.SameCycle r.symm s.symm ∧
      restoreRotation G e (R.deleteEdge e) r s hr hs = R := by
  classical
  let q := SimpleGraph.dartOfEdge G e
  have hpred (d : G.Dart)
      (hf : ¬ R.facePerm.SameCycle d d.symm) :
      R.rotation.symm d ≠ d ∧ R.rotation.symm d ≠ d.symm := by
    constructor
    · intro h
      have hp : R.rotation d = d := by
        simpa only [h] using R.rotation.apply_symm_apply d
      have hstep : R.facePerm d.symm = d := by
        simpa only [RotationSystem.facePerm_apply, SimpleGraph.Dart.symm_symm] using hp
      exact hf (((Equiv.Perm.SameCycle.refl R.facePerm d.symm).apply_right.trans
        (hstep.sameCycle R.facePerm)).symm)
    · intro h
      have he : R.rotation d.symm = d := by
        simpa only [h] using R.rotation.apply_symm_apply d
      exact d.adj.ne ((congrArg (fun a => a.fst) he).symm.trans (R.rotation_fst d.symm))
  have ha := hpred q hface
  have hb := hpred q.symm (by simpa using fun h => hface h.symm)
  let E := SimpleGraph.dartEquivDeleteEdge G e
  let r := E.symm ⟨R.rotation.symm q, ha⟩
  let s := E.symm ⟨R.rotation.symm q.symm, by simpa using And.intro hb.2 hb.1⟩
  let i := SimpleGraph.Dart.ofLE (G.deleteEdges_le {(e : Sym2 V)})
  have hir : i r = R.rotation.symm q := congrArg Subtype.val (E.apply_symm_apply _)
  have his : i s = R.rotation.symm q.symm := congrArg Subtype.val (E.apply_symm_apply _)
  have hpr : R.rotation (i r) = q := by rw [hir]; exact R.rotation.apply_symm_apply _
  have hps : R.rotation (i s) = q.symm := by rw [his]; exact R.rotation.apply_symm_apply _
  have hr : r.fst = q.fst :=
    (R.rotation_fst (i r)).symm.trans (congrArg (fun d => d.fst) hpr)
  have hs : s.fst = q.snd :=
    (R.rotation_fst (i s)).symm.trans (congrArg (fun d => d.fst) hps)
  refine ⟨r, s, hr, hs, ?_, restoreRotation_deleteEdge R e r s hr hs hpr hps⟩
  rw [RotationSystem.deleteEdge_facePerm_sameCycle_iff,
    RotationSystem.facePermDeleteEdge_eq_erasePairSubtype,
    Equiv.Perm.sameCycle_erasePairSubtype]
  change (R.faceSplicePerm e).SameCycle (i r.symm) (i s.symm)
  have hstep₁ : R.faceSplicePerm e (i r.symm) = q.symm := by
    change Equiv.swap q q.symm (R.rotation (i r.symm).symm) = q.symm
    change Equiv.swap q q.symm (R.rotation (i r)) = q.symm
    rw [hpr, Equiv.swap_apply_left]
  have hstep₂ : R.faceSplicePerm e (i s.symm) = q := by
    change Equiv.swap q q.symm (R.rotation (i s.symm).symm) = q
    change Equiv.swap q q.symm (R.rotation (i s)) = q
    rw [hps, Equiv.swap_apply_right]
  have hj : (R.faceSplicePerm e).SameCycle q q.symm :=
    swap_mul_sameCycle_of_not_sameCycle R.facePerm q q.symm hface
  have h₁ := (Equiv.Perm.SameCycle.refl (R.faceSplicePerm e) (i r.symm)).apply_right
  have h₂ := (Equiv.Perm.SameCycle.refl (R.faceSplicePerm e) (i s.symm)).apply_right
  rw [hstep₁] at h₁
  rw [hstep₂] at h₂
  exact (h₁.trans hj.symm).trans h₂.symm

end GraphFormalization.EdgeInsertion

namespace GraphFormalization.RotationSystem
universe u
open _root_.SimpleGraph

/-- For a finite connected graph with at least two vertices, the spherical
Euler equation supplies the full tree--cotree certificate for this rotation.
The proof deletes an edge outside a spanning tree, constructs the smaller
certificate recursively, and restores the edge in its original corners. -/
theorem nonempty_treeCotreeCertificate_of_euler
    {V : Type u} [Fintype V] [Nontrivial V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G) (hc : G.Connected)
    (heuler : G.edgeFinset.card + 2 = Fintype.card V + R.faceCard) :
    Nonempty R.TreeCotreeCertificate := by
  classical
  have hall : ∀ n : ℕ, ∀ (K : SimpleGraph V) [DecidableRel K.Adj],
      K.edgeFinset.card = n → ∀ (T : RotationSystem K), K.Connected →
      K.edgeFinset.card + 2 = Fintype.card V + T.faceCard →
      Nonempty T.TreeCotreeCertificate := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro K _ hKn T hconn hEuler
      by_cases ha : K.IsAcyclic
      · exact ⟨T.treeCotreeOfIsTree ⟨hconn, ha⟩⟩
      obtain ⟨P, hPK, hP⟩ := hconn.exists_isTree_le
      have hne : P ≠ K := fun h => ha (h ▸ hP.isAcyclic)
      obtain ⟨e, heP⟩ := SimpleGraph.exists_edge_not_mem_of_le_of_ne hPK hne
      have hPdel := SimpleGraph.le_deleteEdge_of_le_of_not_mem hPK e heP
      have hconnDel := hP.connected.mono hPdel
      have hsupp : P.support = K.support := by
        rw [hP.connected.preconnected.support_eq_univ, hconn.preconnected.support_eq_univ]
      have hEdge := SimpleGraph.card_edgeFinset_deleteEdge_add_one K e
      have hfaces : ¬ T.facePerm.SameCycle (SimpleGraph.dartOfEdge K e)
          (SimpleGraph.dartOfEdge K e).symm := by
        intro hsame
        have hf := faceCard_add_one_eq_deleteEdge_of_sameFace T hPK hsupp e heP hsame
        have hbound := (T.deleteEdge e).euler_le_of_preconnectedOnSupport
          (preconnectedOnSupport_of_preconnected hconnDel.preconnected)
        rw [hconnDel.preconnected.support_eq_univ, Set.ncard_univ,
          Nat.card_eq_fintype_card] at hbound
        omega
      have hf := faceCard_deleteEdge_add_one T e hfaces
      have hEulerDel : (K.deleteEdges {(e : Sym2 V)}).edgeFinset.card + 2 =
          Fintype.card V + (T.deleteEdge e).faceCard := by omega
      obtain ⟨C⟩ := ih _ (by omega) _ rfl (T.deleteEdge e) hconnDel hEulerDel
      obtain ⟨r, s, hr, hs, hsame, hrestore⟩ := EdgeInsertion.exists_restore_corners T e hfaces
      have Cnew := EdgeInsertion.restoreTreeCotreeCertificate K e (T.deleteEdge e) r s hr hs C hsame
      rw [hrestore] at Cnew
      exact ⟨Cnew⟩
  exact hall _ G rfl R hc heuler

/-- The Euler equation characterizes the existence of an actual certificate
for a specified rotation on a nontrivial finite connected graph. -/
theorem nonempty_treeCotreeCertificate_iff_euler
    {V : Type u} [Fintype V] [Nontrivial V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G) (hc : G.Connected) :
    Nonempty R.TreeCotreeCertificate ↔
      G.edgeFinset.card + 2 = Fintype.card V + R.faceCard :=
  ⟨fun ⟨C⟩ => C.euler_nat, R.nonempty_treeCotreeCertificate_of_euler hc⟩

end GraphFormalization.RotationSystem

namespace GraphFormalization.SphericalRotationSystem
universe u
open _root_.SimpleGraph

/-- Recover the original planarity predicate from a spherical rotation of
a connected graph, retaining its rotation and constructing every certificate
field rather than changing the definition of planarity. -/
theorem isPlanar {V : Type u} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (S : SphericalRotationSystem G) (hc : G.Connected) :
    IsPlanar G := by
  classical
  have he := S.euler_edgeFinset
  rw [hc.preconnected.support_eq_univ, Set.ncard_univ, Nat.card_eq_fintype_card] at he
  obtain ⟨C⟩ := S.rotation.nonempty_treeCotreeCertificate_of_euler hc he
  exact (ConnectedPlaneEmbedding.cellular S.rotation C).isPlanar

end GraphFormalization.SphericalRotationSystem

namespace GraphFormalization.IsPlanar
universe u v
open _root_.SimpleGraph

/-- Planarity in the original certificate-based definition descends along
actual topological-minor models. This includes virtual edges only when
they have been realized by internally disjoint paths in the host graph. -/
theorem of_topologicalMinor {V : Type u} {W : Type v}
    [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : IsPlanar G) (hGH : TopologicalMinor.HasTopologicalMinor G H) :
    IsPlanar H := by
  classical
  obtain ⟨M⟩ := hGH
  intro c
  letI : Fintype c := Fintype.ofFinite c
  by_cases hsize : 3 ≤ Fintype.card c
  · letI : Nontrivial c := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    let N : TopologicalMinor.Model c.toSimpleGraph G :=
      M.comp (TopologicalMinor.Model.ofInjectiveHom
        (SimpleGraph.Embedding.induce c.supp).toHom Subtype.val_injective)
    have hsupport : 3 ≤ c.toSimpleGraph.support.ncard := by
      rw [c.connected_toSimpleGraph.preconnected.support_eq_univ,
        Set.ncard_univ, Nat.card_eq_fintype_card]
      exact hsize
    obtain ⟨S⟩ := N.exists_sphericalRotationSystem_of_isPlanar hG
      c.connected_toSimpleGraph.preconnected hsupport
    exact Kuratowski.isConnectedPlanar_of_isPlanar_of_connected
      (S.isPlanar c.connected_toSimpleGraph) c.connected_toSimpleGraph
  · apply Kuratowski.isConnectedPlanar_of_isTree
    refine ⟨c.connected_toSimpleGraph, SimpleGraph.IsAcyclic.of_card_le_two ?_⟩
    rw [ENat.card_eq_coe_fintype_card]
    exact_mod_cast (show Fintype.card c ≤ 2 by omega)

/-- Every spanning subgraph of a finite planar graph is planar. -/
theorem mono {V : Type u} [Fintype V] {G H : SimpleGraph V}
    (hG : IsPlanar G) (hHG : H ≤ G) : IsPlanar H :=
  hG.of_topologicalMinor (TopologicalMinor.hasTopologicalMinor_of_le hHG)

end GraphFormalization.IsPlanar

namespace GraphFormalization

universe u

/-- It suffices to exclude connected counterexamples on `Fin n`, minimizing the
number of vertices first and then the number of edges. -/
theorem kuratowski_of_no_minimal_counterexample
    (hexclude : ∀ (n : ℕ) (H : SimpleGraph (Fin n)),
      Kuratowski.ObstructionFree H → H.Connected →
      Kuratowski.EdgeMinimalNonplanar H →
      (∀ m < n, ∀ K : SimpleGraph (Fin m),
        Kuratowski.ObstructionFree K → IsPlanar K) → False) :
    KuratowskiStatement.{u} := by
  intro V _ G
  constructor
  · intro hp
    exact ⟨(no_K5_no_K33_topologicalMinor_of_isPlanar hp).2, (no_K5_no_K33_topologicalMinor_of_isPlanar hp).1⟩
  · intro hfree
    by_contra hn
    obtain ⟨n, H, hH, hc, hmin, hsmall⟩ :=
      Kuratowski.exists_connected_edgeMinimal_counterexample ⟨hfree.2, hfree.1⟩ hn
    exact hexclude n H hH hc hmin hsmall

end GraphFormalization

end

/-! ## Subgraphs carried by bridge families -/

section

/-! The subgraph carried by a bridge family has a prescribed edge set.
Intersection, coverage, and strict inclusion are used below in the minimality arguments. -/

namespace GraphFormalization.CycleBridge.Cycle

universe u
open SimpleGraph
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- The actual host edges in a cycle together with selected bridges. -/
def pieceEdges (S : Set C.Bridge) : Set (Sym2 V) :=
  C.edges ∪ ⋃ B ∈ S, B.edges

/-- A spanning subgraph; vertices of omitted bridges may become isolated. -/
def pieceGraph (S : Set C.Bridge) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (C.pieceEdges S)

lemma mem_pieceEdges {S : Set C.Bridge} {e : Sym2 V} :
    e ∈ C.pieceEdges S ↔ e ∈ C.edges ∨ ∃ B ∈ S, e ∈ B.edges := by
  simp [pieceEdges]

lemma pieceEdges_subset (S : Set C.Bridge) : C.pieceEdges S ⊆ G.edgeSet := by
  intro e he
  rcases C.mem_pieceEdges.mp he with hc | ⟨B, _, hB⟩
  · exact C.edges_subset hc
  · exact B.edges_subset hB

@[simp] theorem edgeSet_pieceGraph (S : Set C.Bridge) :
    (C.pieceGraph S).edgeSet = C.pieceEdges S := by
  rw [pieceGraph, SimpleGraph.edgeSet_fromEdgeSet]
  ext e
  constructor
  · exact fun h => h.1
  · exact fun he => ⟨he, G.not_isDiag_of_mem_edgeSet (C.pieceEdges_subset S he)⟩

theorem pieceGraph_le (S : Set C.Bridge) : C.pieceGraph S ≤ G := by
  rw [← SimpleGraph.edgeSet_subset_edgeSet, C.edgeSet_pieceGraph]
  exact C.pieceEdges_subset S

lemma cycle_edges_mem_pieceGraph (S : Set C.Bridge) {e : Sym2 V}
    (he : e ∈ C.walk.edges) : e ∈ (C.pieceGraph S).edgeSet := by
  rw [C.edgeSet_pieceGraph]
  exact C.mem_pieceEdges.mpr (Or.inl he)

/-- Preserve the specified cycle itself, not merely the existence of a cycle. -/
def pieceCycle (S : Set C.Bridge) : Cycle (C.pieceGraph S) where
  base := C.base
  walk := C.walk.transfer _ (fun _ he => C.cycle_edges_mem_pieceGraph S he)
  isCycle := C.isCycle.transfer _

@[simp] theorem pieceCycle_vertices (S : Set C.Bridge) :
    (C.pieceCycle S).vertices = C.vertices := by
  simp [Cycle.vertices, pieceCycle]

@[simp] theorem pieceCycle_edges (S : Set C.Bridge) :
    (C.pieceCycle S).edges = C.edges := by
  simp [Cycle.edges, pieceCycle]

theorem pieceGraph_mono {S T : Set C.Bridge} (hST : S ⊆ T) :
    C.pieceGraph S ≤ C.pieceGraph T := by
  rw [← SimpleGraph.edgeSet_subset_edgeSet, C.edgeSet_pieceGraph, C.edgeSet_pieceGraph]
  intro e he
  rcases C.mem_pieceEdges.mp he with hc | ⟨B, hB, he⟩
  · exact C.mem_pieceEdges.mpr (Or.inl hc)
  · exact C.mem_pieceEdges.mpr (Or.inr ⟨B, hST hB, he⟩)

@[simp] theorem pieceGraph_univ : C.pieceGraph Set.univ = G := by
  apply SimpleGraph.edgeSet_injective
  rw [C.edgeSet_pieceGraph, C.edge_decomposition]
  simp [pieceEdges]

/-- Every non-cycle edge remembers exactly which bridge selected it. -/
theorem bridge_edge_mem_pieceGraph_iff {S : Set C.Bridge} {B : C.Bridge}
    {e : Sym2 V} (he : e ∈ B.edges) :
    e ∈ (C.pieceGraph S).edgeSet ↔ B ∈ S := by
  rw [C.edgeSet_pieceGraph, C.mem_pieceEdges]
  constructor
  · rintro (hc | ⟨D, hD, hd⟩)
    · exact (B.edge_not_on_cycle he hc).elim
    · exact (Bridge.eq_of_common_edge hd he) ▸ hD
  · intro hB
    exact Or.inr ⟨B, hB, he⟩

theorem pieceGraph_union (S T : Set C.Bridge) :
    C.pieceGraph (S ∪ T) = C.pieceGraph S ⊔ C.pieceGraph T := by
  apply SimpleGraph.edgeSet_injective
  ext e
  simp only [SimpleGraph.edgeSet_sup, C.edgeSet_pieceGraph, Set.mem_union,
    C.mem_pieceEdges]
  constructor
  · rintro (hc | ⟨B, hB | hB, he⟩)
    · exact Or.inl (Or.inl hc)
    · exact Or.inl (Or.inr ⟨B, hB, he⟩)
    · exact Or.inr (Or.inr ⟨B, hB, he⟩)
  · rintro ((hc | ⟨B, hB, he⟩) | (hc | ⟨B, hB, he⟩))
    · exact Or.inl hc
    · exact Or.inr ⟨B, Or.inl hB, he⟩
    · exact Or.inl hc
    · exact Or.inr ⟨B, Or.inr hB, he⟩

/-- Distinct pieces overlap only in the cycle and their common bridges. -/
theorem pieceGraph_inter (S T : Set C.Bridge) :
    C.pieceGraph (S ∩ T) = C.pieceGraph S ⊓ C.pieceGraph T := by
  apply le_antisymm
  · exact le_inf (C.pieceGraph_mono Set.inter_subset_left)
      (C.pieceGraph_mono Set.inter_subset_right)
  · rw [← SimpleGraph.edgeSet_subset_edgeSet]
    intro e he
    rw [SimpleGraph.edgeSet_inf] at he
    have hS : e ∈ (C.pieceGraph S).edgeSet := he.1
    have hT : e ∈ (C.pieceGraph T).edgeSet := he.2
    rw [C.edgeSet_pieceGraph, C.mem_pieceEdges] at hS hT ⊢
    rcases hS with hc | ⟨B, hB, heB⟩
    · exact Or.inl hc
    rcases hT with hc | ⟨D, hD, heD⟩
    · exact Or.inl hc
    have hDB : D = B := Bridge.eq_of_common_edge heD heB
    subst D
    exact Or.inr ⟨B, ⟨hB, hD⟩, heB⟩

theorem pieceGraph_sup_compl (S : Set C.Bridge) :
    C.pieceGraph S ⊔ C.pieceGraph Sᶜ = G := by
  rw [← C.pieceGraph_union, Set.union_compl_self, C.pieceGraph_univ]

theorem pieceGraph_inf_compl (S : Set C.Bridge) :
    C.pieceGraph S ⊓ C.pieceGraph Sᶜ = C.pieceGraph ∅ := by
  rw [← C.pieceGraph_inter, Set.inter_compl_self]

/-- Connectivity rules out an off-cycle component with no bridge edges. -/
theorem Bridge.edges_nonempty {C : Cycle G} (B : C.Bridge) (hc : G.Preconnected) :
    B.edges.Nonempty := by
  cases B with
  | inl e => exact ⟨e.val, rfl⟩
  | inr c =>
    obtain ⟨x, hx⟩ := Bridge.attachments_nonempty (C := C) (.inr c) hc
    obtain ⟨_, y, hy, hxy⟩ := hx
    exact ⟨s(x, y), hxy, y, Sym2.mem_mk_right x y, hy⟩

/-- Omitting any bridge in a connected host deletes an actual host edge. -/
theorem pieceGraph_lt_of_omitted (hc : G.Preconnected)
    {S : Set C.Bridge} {B : C.Bridge} (hB : B ∉ S) :
    C.pieceGraph S < G := by
  obtain ⟨e, he⟩ := B.edges_nonempty hc
  apply lt_of_le_of_ne (C.pieceGraph_le S)
  intro hEq
  have hmem : e ∈ (C.pieceGraph S).edgeSet := hEq.symm ▸ B.edges_subset he
  exact hB ((C.bridge_edge_mem_pieceGraph_iff he).mp hmem)

/-- In a connected host this is the exact strict-descent condition. -/
theorem pieceGraph_lt_iff (hc : G.Preconnected) (S : Set C.Bridge) :
    C.pieceGraph S < G ↔ S ≠ Set.univ := by
  constructor
  · intro h hS
    subst S
    rw [C.pieceGraph_univ] at h
    exact (lt_irrefl G) h
  · intro hS
    have hex : ∃ B, B ∉ S := by
      classical
      by_contra h
      apply hS
      exact Set.eq_univ_of_forall (fun B => by
        by_contra hB
        exact h ⟨B, hB⟩)
    obtain ⟨B, hB⟩ := hex
    exact C.pieceGraph_lt_of_omitted hc hB

/-- Minimality gives planarity of the proper piece. -/
theorem isPlanar_pieceGraph (hmin : Kuratowski.EdgeMinimalNonplanar G)
    (hc : G.Preconnected) (S : Set C.Bridge) (hS : S ≠ Set.univ) :
    IsPlanar (C.pieceGraph S) :=
  hmin.2 _ ((C.pieceGraph_lt_iff hc S).mpr hS)

theorem isPlanar_single_bridge_piece (hmin : Kuratowski.EdgeMinimalNonplanar G)
    (hc : G.Preconnected) (B D : C.Bridge) (hne : D ≠ B) :
    IsPlanar (C.pieceGraph {B}) := by
  apply hmin.2
  exact C.pieceGraph_lt_of_omitted hc (by simpa using hne : D ∉ ({B} : Set C.Bridge))

/-- Obstruction exclusion is inherited by every piece, including the whole graph. -/
theorem obstructionFree_pieceGraph (hfree : Kuratowski.ObstructionFree G)
    (S : Set C.Bridge) : Kuratowski.ObstructionFree (C.pieceGraph S) :=
  hfree.mono (C.pieceGraph_le S)

/-- The routing theorem can be reused on the actual preserved cycle of a piece. -/
theorem sideAssignment_pieceCycle (hfree : Kuratowski.ObstructionFree G)
    (S : Set C.Bridge) : Nonempty (C.pieceCycle S).SideAssignment :=
  (C.obstructionFree_pieceGraph hfree S).sideAssignment (C.pieceCycle S)

/-- With at least two bridges, every individual bridge piece is strictly
smaller and planar. The specified cycle is retained by `pieceCycle`. -/
theorem all_single_bridge_pieces_planar [Nontrivial C.Bridge]
    (hmin : Kuratowski.EdgeMinimalNonplanar G) (hc : G.Preconnected) :
    ∀ B : C.Bridge, IsPlanar (C.pieceGraph {B}) := by
  intro B
  obtain ⟨D, hD⟩ := exists_ne B
  exact C.isPlanar_single_bridge_piece hmin hc B D hD

/-- A concrete split supplies two planar graphs with exactly the cycle as
their common edge set. This is the input to, not a substitute for, gluing. -/
theorem planar_split_of_minimal (hmin : Kuratowski.EdgeMinimalNonplanar G)
    (hc : G.Preconnected) (S : Set C.Bridge) (hS : S.Nonempty)
    (hSc : Sᶜ.Nonempty) :
    IsPlanar (C.pieceGraph S) ∧ IsPlanar (C.pieceGraph Sᶜ) ∧
    C.pieceGraph S ⊔ C.pieceGraph Sᶜ = G ∧
    C.pieceGraph S ⊓ C.pieceGraph Sᶜ = C.pieceGraph ∅ := by
  obtain ⟨B, hB⟩ := hS
  obtain ⟨D, hD⟩ := hSc
  exact ⟨hmin.2 _ (C.pieceGraph_lt_of_omitted hc hD),
    hmin.2 _ (C.pieceGraph_lt_of_omitted hc (by simpa using hB : B ∉ Sᶜ)),
    C.pieceGraph_sup_compl S, C.pieceGraph_inf_compl S⟩

/-- The actual bridges assigned to a chosen side by routing. -/
def sideBridges (s : C.SideAssignment) (i : Fin 2) : Set C.Bridge :=
  {B | s B = i}

theorem sideBridges_compl (s : C.SideAssignment) :
    (C.sideBridges s 0)ᶜ = C.sideBridges s 1 := by
  ext B
  change s B ≠ 0 ↔ s B = 1
  omega

theorem compatible_sideBridges (s : C.SideAssignment) (i : Fin 2)
    {B D : C.Bridge} (hB : B ∈ C.sideBridges s i)
    (hD : D ∈ C.sideBridges s i) (hne : B ≠ D) :
    ¬ C.Alternates B.attachments D.attachments ∧
      ¬ ThreeCommon B.attachments D.attachments :=
  s.compatible_of_eq hne (hB.trans hD.symm)

/-- Both side subgraphs together recover the host, sharing exactly the cycle. -/
theorem side_piece_cover (s : C.SideAssignment) :
    C.pieceGraph (C.sideBridges s 0) ⊔ C.pieceGraph (C.sideBridges s 1) = G ∧
    C.pieceGraph (C.sideBridges s 0) ⊓ C.pieceGraph (C.sideBridges s 1) =
      C.pieceGraph ∅ := by
  rw [← C.sideBridges_compl s]
  exact ⟨C.pieceGraph_sup_compl _, C.pieceGraph_inf_compl _⟩

/-- If both colors occur, each side has a plane embedding. Making the common cycle
facial is a separate step. -/
theorem planar_side_pieces (hmin : Kuratowski.EdgeMinimalNonplanar G)
    (hc : G.Preconnected) (s : C.SideAssignment)
    (hzero : (C.sideBridges s 0).Nonempty) (hone : (C.sideBridges s 1).Nonempty) :
    IsPlanar (C.pieceGraph (C.sideBridges s 0)) ∧
      IsPlanar (C.pieceGraph (C.sideBridges s 1)) := by
  rw [← C.sideBridges_compl s] at hone ⊢
  have h := C.planar_split_of_minimal hmin hc _ hzero hone
  exact ⟨h.1, h.2.1⟩

/-- The preserved cycle gives a path to its base inside every piece. -/
theorem reachable_base_of_on_cycle (S : Set C.Bridge) {x : V}
    (hx : x ∈ C.vertices) : (C.pieceGraph S).Reachable x C.base := by
  classical
  let p := (C.pieceCycle S).walk
  have hxp : x ∈ p.support := by
    simpa [p, pieceCycle, Cycle.vertices] using hx
  exact (p.takeUntil x hxp).reachable.symm

/-- A selected bridge interior reaches an attachment using only bridge
edges, then reaches the cycle base using only cycle edges. -/
theorem reachable_base_of_interior (hc : G.Preconnected)
    {S : Set C.Bridge} {B : C.Bridge} (hB : B ∈ S) {x : V}
    (hx : x ∈ B.interior) : (C.pieceGraph S).Reachable x C.base := by
  classical
  cases B with
  | inl e => exact hx.elim
  | inr c =>
    obtain ⟨a, ha⟩ := Bridge.attachments_nonempty (C := C) (.inr c) hc
    obtain ⟨haC, y, hy, hay⟩ := ha
    obtain ⟨q, hq⟩ := Bridge.exists_interior_walk (C := C) (.inr c) hx hy
    have hqEdges : ∀ e ∈ q.edges, e ∈ (C.pieceGraph S).edgeSet := by
      intro e he
      rw [C.edgeSet_pieceGraph, C.mem_pieceEdges]
      apply Or.inr
      refine ⟨.inr c, hB, ?_⟩
      induction e using Sym2.inductionOn with
      | hf u v =>
        exact ⟨q.edges_subset_edgeSet he, u, Sym2.mem_mk_left u v,
          hq u (q.fst_mem_support_of_mem_edges he)⟩
    have hya : (C.pieceGraph S).Adj y a := by
      change s(y, a) ∈ (C.pieceGraph S).edgeSet
      rw [C.edgeSet_pieceGraph, C.mem_pieceEdges]
      exact Or.inr ⟨.inr c, hB, hay.symm, y, Sym2.mem_mk_left y a, hy⟩
    exact (q.transfer _ hqEdges).reachable.trans
      (hya.reachable.trans (C.reachable_base_of_on_cycle S haC))

/-- Every vertex incident to an edge of a piece reaches the same cycle base. -/
theorem reachable_base_of_mem_support (hc : G.Preconnected)
    (S : Set C.Bridge) {x : V} (hx : x ∈ (C.pieceGraph S).support) :
    (C.pieceGraph S).Reachable x C.base := by
  obtain ⟨y, hxy⟩ := hx
  have he : s(x, y) ∈ (C.pieceGraph S).edgeSet := hxy
  rw [C.edgeSet_pieceGraph, C.mem_pieceEdges] at he
  rcases he with heC | ⟨B, hB, heB⟩
  · exact C.reachable_base_of_on_cycle S
      (C.vertex_mem_of_mem_edge heC (Sym2.mem_mk_left x y))
  · rcases B.endpoint_mem heB (Sym2.mem_mk_left x y) with hi | ha
    · exact C.reachable_base_of_interior hc hB hi
    · exact C.reachable_base_of_on_cycle S (B.attachments_subset ha)

/-- Omitted bridges may leave isolated ambient vertices, but the part
carrying edges is connected. This is the connectivity used by rotations. -/
theorem pieceGraph_preconnectedOnSupport (hc : G.Preconnected)
    (S : Set C.Bridge) : PreconnectedOnSupport (C.pieceGraph S) := by
  intro x y hx hy
  exact (C.reachable_base_of_mem_support hc S hx).trans
    (C.reachable_base_of_mem_support hc S hy).symm

/-- The actual connected component containing the retained cycle. -/
def pieceComponent (S : Set C.Bridge) : (C.pieceGraph S).ConnectedComponent :=
  (C.pieceGraph S).connectedComponentMk C.base

theorem mem_pieceComponent_of_on_cycle (S : Set C.Bridge) {x : V}
    (hx : x ∈ C.vertices) : x ∈ (C.pieceComponent S).supp :=
  ((C.pieceComponent S).mem_supp_iff x).mpr
    (_root_.SimpleGraph.ConnectedComponent.sound (C.reachable_base_of_on_cycle S hx))

theorem mem_pieceComponent_of_mem_support (hc : G.Preconnected)
    (S : Set C.Bridge) {x : V} (hx : x ∈ (C.pieceGraph S).support) :
    x ∈ (C.pieceComponent S).supp :=
  ((C.pieceComponent S).mem_supp_iff x).mpr
    (_root_.SimpleGraph.ConnectedComponent.sound (C.reachable_base_of_mem_support hc S hx))

/-- Extract a rotation and the full tree--cotree certificate on the component
carrying all piece edges. The cycle rules out the isolated constructor.
The certificate still has no prescribed facial boundary. -/
theorem cellular_pieceComponent (hmin : Kuratowski.EdgeMinimalNonplanar G)
    (hc : G.Preconnected) (S : Set C.Bridge) (hS : S ≠ Set.univ) :
    ∃ R : RotationSystem (C.pieceComponent S).toSimpleGraph,
      Nonempty R.TreeCotreeCertificate := by
  obtain ⟨P⟩ := C.isPlanar_pieceGraph hmin hc S hS (C.pieceComponent S)
  cases P with
  | isolated E _ =>
    obtain ⟨y, hy, hne⟩ := C.exists_vertex_ne C.base
    let a : C.pieceComponent S := ⟨C.base, C.mem_pieceComponent_of_on_cycle S C.base_mem⟩
    let b : C.pieceComponent S := ⟨y, C.mem_pieceComponent_of_on_cycle S hy⟩
    have hab : b = a := E.injective (Subsingleton.elim _ _)
    exact (hne (congrArg Subtype.val hab)).elim
  | cellular R K => exact ⟨R, ⟨K⟩⟩

end GraphFormalization.CycleBridge.Cycle

end

/-! ## Oriented facial boundaries -/

section

/-!
Transport the prescribed cycle to the component carrying the bridge piece. The
successor condition on its oriented darts identifies one face orbit.
-/

namespace GraphFormalization.CycleBridge.Cycle

universe u
open _root_.SimpleGraph
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

lemma pieceCycle_support_mem_component (S : Set C.Bridge) :
    ∀ x ∈ (C.pieceCycle S).walk.support, x ∈ (C.pieceComponent S).supp := by
  intro x hx
  apply C.mem_pieceComponent_of_on_cycle S
  simpa [pieceCycle, Cycle.vertices] using hx

/-- The original oriented cycle on the actual component vertex type. -/
def componentCycle (S : Set C.Bridge) : Cycle (C.pieceComponent S).toSimpleGraph where
  base := ⟨C.base, C.mem_pieceComponent_of_on_cycle S C.base_mem⟩
  walk := (C.pieceCycle S).walk.induce _ (C.pieceCycle_support_mem_component S)
  isCycle := by
    apply (Walk.map_isCycle_iff_of_injective
      (f := (Embedding.induce (C.pieceComponent S).supp).toHom)
      Subtype.val_injective).mp
    exact (Walk.map_induce (C.pieceCycle S).walk
      (C.pieceCycle_support_mem_component S)).symm ▸ (C.pieceCycle S).isCycle

@[simp] theorem map_componentCycle_walk (S : Set C.Bridge) :
    (C.componentCycle S).walk.map
      (Embedding.induce (C.pieceComponent S).supp).toHom = (C.pieceCycle S).walk :=
        Walk.map_induce (C.pieceCycle S).walk _

@[simp] theorem componentCycle_length (S : Set C.Bridge) :
    (C.componentCycle S).walk.length = C.walk.length := by
  have h := congrArg Walk.length (C.map_componentCycle_walk S)
  simp only [Walk.length_map] at h
  exact h.trans (Walk.length_transfer C.walk _)

@[simp] theorem componentCycle_vertices (S : Set C.Bridge) :
    Subtype.val '' (C.componentCycle S).vertices = C.vertices := by
  ext x
  have h := congrArg Walk.support (C.map_componentCycle_walk S)
  simp only [Walk.support_map] at h
  change List.map Subtype.val (C.componentCycle S).walk.support = _ at h
  change (∃ y, y ∈ (C.componentCycle S).walk.support ∧ y.val = x) ↔ x ∈ C.vertices
  rw [← List.mem_map, h]
  exact Set.ext_iff.mp (C.pieceCycle_vertices S) x

theorem darts_nodup : C.walk.darts.Nodup :=
  List.Nodup.of_map Dart.edge C.isCycle.isTrail.edges_nodup

theorem darts_nonempty : C.walk.darts ≠ [] := by
  intro h
  have hl := congrArg List.length h
  have hthree := C.isCycle.three_le_length
  simp only [Walk.length_darts, List.length_nil] at hl
  omega

/-- Advance in the oriented cycle, fixing darts outside the cycle. -/
noncomputable def boundaryPerm : Equiv.Perm G.Dart := by
  classical
  exact C.walk.darts.formPerm

theorem boundaryPerm_isCycleOn :
    C.boundaryPerm.IsCycleOn {d | d ∈ C.walk.darts} := by
  classical
  exact C.darts_nodup.isCycleOn_formPerm

theorem boundaryPerm_mem_iff (d : G.Dart) :
    C.boundaryPerm d ∈ C.walk.darts ↔ d ∈ C.walk.darts :=
  C.boundaryPerm_isCycleOn.apply_mem_iff

/-- A facial cycle follows the face permutation at every successive dart,
including the last-to-first step. This specifies order, not just membership
of its darts in a possibly larger face. -/
def IsFacial (R : RotationSystem G) : Prop :=
  ∀ d ∈ C.walk.darts, R.facePerm d = C.boundaryPerm d

namespace IsFacial
variable {C} {R : RotationSystem G} (h : C.IsFacial R)
include h

theorem pow_eq_boundaryPerm {d : G.Dart} (hd : d ∈ C.walk.darts) (n : ℕ) :
    (R.facePerm ^ n) d = (C.boundaryPerm ^ n) d := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
    exact h _ (C.boundaryPerm_isCycleOn.1.mapsTo.perm_pow n hd)

/-- Local successor equations make the cycle darts exactly one face orbit. -/
theorem isCycleOn : R.facePerm.IsCycleOn {d | d ∈ C.walk.darts} := by
  have hb := C.boundaryPerm_isCycleOn
  refine ⟨⟨?_, R.facePerm.injective.injOn, ?_⟩, ?_⟩
  · intro d hd
    change R.facePerm d ∈ C.walk.darts
    rw [h d hd]
    exact hb.1.mapsTo hd
  · intro e he
    obtain ⟨d, hd, hde⟩ := hb.1.surjOn he
    exact ⟨d, hd, (h d hd).trans hde⟩
  · intro d hd e he
    obtain ⟨n, hn⟩ := hb.exists_pow_eq' C.walk.darts.finite_toSet hd he
    exact ⟨(n : ℤ), by simpa using (h.pow_eq_boundaryPerm hd n).trans hn⟩

theorem sameCycle_iff_mem {d e : G.Dart} (hd : d ∈ C.walk.darts) :
    R.facePerm.SameCycle d e ↔ e ∈ C.walk.darts := by
  constructor
  · intro he
    change e ∈ {d | d ∈ C.walk.darts}
    rw [← h.isCycleOn.range_zpow hd]
    exact he
  · intro he
    exact h.isCycleOn.2 hd he

theorem faceOfDart_eq_iff_mem {d e : G.Dart} (hd : d ∈ C.walk.darts) :
    R.faceOfDart e = R.faceOfDart d ↔ e ∈ C.walk.darts := by
  change Quotient.mk _ e = Quotient.mk _ d ↔ _
  rw [Quotient.eq]
  exact ⟨fun he => (h.sameCycle_iff_mem hd).mp he.symm,
    fun he => ((h.sameCycle_iff_mem hd).mpr he).symm⟩

end IsFacial

/-- A simple cycle cannot traverse both orientations of one edge. -/
theorem symm_not_mem_darts {d : G.Dart} (hd : d ∈ C.walk.darts) :
    d.symm ∉ C.walk.darts := by
  intro hs
  have heq : d = d.symm := List.inj_on_of_nodup_map
    C.isCycle.isTrail.edges_nodup hd hs (by simp)
  exact d.adj.ne (congrArg (fun q : G.Dart => q.fst) heq)

theorem IsFacial.not_sameCycle_symm {C : Cycle G} {R : RotationSystem G} (h : C.IsFacial R)
    {d : G.Dart} (hd : d ∈ C.walk.darts) : ¬ R.facePerm.SameCycle d d.symm := by
  rw [h.sameCycle_iff_mem hd]
  exact C.symm_not_mem_darts hd

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle

universe u
open _root_.SimpleGraph
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- A simple directed cycle has at most one outgoing cycle dart at a vertex. -/
theorem dart_eq_of_fst_eq {d e : G.Dart} (hd : d ∈ C.walk.darts)
    (he : e ∈ C.walk.darts) (hfst : d.fst = e.fst) : d = e := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
  have hi' : i < C.walk.length := by simpa only [Walk.length_darts] using hi
  have hj' : j < C.walk.length := by simpa only [Walk.length_darts] using hj
  have hv : C.vertexAt ⟨i, hi'⟩ = C.vertexAt ⟨j, hj'⟩ := by
    simpa only [Walk.darts_getElem_eq_getVert] using hfst
  have hij := congrArg Fin.val (C.vertexAt.injective hv)
  change i = j at hij
  subst j
  rfl

/-- The cycle successor leaves the vertex at which the current dart arrives. -/
theorem boundaryPerm_fst {d : G.Dart} (hd : d ∈ C.walk.darts) :
    (C.boundaryPerm d).fst = d.snd := by
  classical
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
  change (C.walk.darts.formPerm C.walk.darts[i]).fst = C.walk.darts[i].snd
  rw [List.formPerm_apply_getElem _ C.darts_nodup]
  simp only [Walk.darts_getElem_eq_getVert]
  rw [Walk.length_darts]
  have hi' : i < C.walk.length := by simpa only [Walk.length_darts] using hi
  by_cases hn : i + 1 < C.walk.length
  · rw [Nat.mod_eq_of_lt hn]
  · have heq : i + 1 = C.walk.length := by omega
    rw [heq, Nat.mod_self, Walk.getVert_zero, Walk.getVert_length]

/-- When there are no edges off the cycle, every dart has one of its two orientations. -/
theorem mem_darts_or_symm_mem (hedges : G.edgeSet = C.edges) (d : G.Dart) :
    d ∈ C.walk.darts ∨ d.symm ∈ C.walk.darts := by
  have he : d.edge ∈ C.edges := hedges ▸ d.edge_mem
  change d.edge ∈ C.walk.darts.map Dart.edge at he
  obtain ⟨e, heD, heq⟩ := List.mem_map.mp he
  rcases (dart_edge_eq_iff e d).mp heq with heq | heq
  · exact Or.inl (heq ▸ heD)
  · exact Or.inr (heq ▸ heD)

/-- Every rotation on a pure cycle follows that cycle as a face boundary. -/
theorem isFacial_of_edgeSet_eq (hedges : G.edgeSet = C.edges)
    (R : RotationSystem G) : C.IsFacial R := by
  intro d hd
  let q := C.boundaryPerm d
  have hq : q ∈ C.walk.darts := (C.boundaryPerm_mem_iff d).mpr hd
  have hqfst : q.fst = d.symm.fst := C.boundaryPerm_fst hd
  have hsame : R.rotation.SameCycle d.symm q :=
    (R.sameCycle_iff_fst_eq _ _).mpr hqfst.symm
  have hne : R.rotation d.symm ≠ d.symm := by
    intro heq
    have h := hsame.eq_of_left heq
    exact C.symm_not_mem_darts hd (h.symm ▸ hq)
  have hfst : (R.rotation d.symm).fst = q.fst :=
    (R.rotation_fst _).trans hqfst.symm
  rcases C.mem_darts_or_symm_mem hedges (R.rotation d.symm) with hf | hb
  · exact C.dart_eq_of_fst_eq hf hq hfst
  · have hrev : (R.rotation d.symm).symm = d := by
      have hnext := C.boundaryPerm_fst hb
      have heq : C.boundaryPerm (R.rotation d.symm).symm = q :=
        C.dart_eq_of_fst_eq ((C.boundaryPerm_mem_iff _).mpr hb) hq
          (hnext.trans hfst)
      exact C.boundaryPerm.injective heq
    have hbad := congrArg Dart.symm hrev
    exact (hne (by simpa only [Dart.symm_symm] using hbad)).elim

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.RotationSystem

universe u
open _root_.SimpleGraph
variable {V : Type u} {G : SimpleGraph V}

/-- Reverse the cyclic order at every vertex. -/
def mirror (R : RotationSystem G) : RotationSystem G where
  rotation := R.rotation⁻¹
  sameCycle_iff_fst_eq := by
    intro d e
    rw [Equiv.Perm.sameCycle_inv]
    exact R.sameCycle_iff_fst_eq d e

@[simp] theorem mirror_mirror (R : RotationSystem G) : R.mirror.mirror = R := by
  cases R
  simp [mirror]

theorem mirror_facePerm_symm (R : RotationSystem G) (d : G.Dart) :
    R.mirror.facePerm d.symm = (R.facePerm.symm d).symm := by
  change (R.rotation⁻¹) d.symm.symm =
    ((R.rotation * reversePerm G)⁻¹ d).symm
  rw [mul_inv_rev, Equiv.Perm.mul_apply, Dart.symm_symm]
  exact (Dart.symm_symm _).symm

theorem mirror_facePerm_sameCycle_iff [Finite V] (R : RotationSystem G)
    (d e : G.Dart) : R.mirror.facePerm.SameCycle d.symm e.symm ↔
      R.facePerm.SameCycle d e := by
  classical
  have h := Equiv.Perm.sameCycle_equiv_iff (reversePerm G)
    R.facePerm⁻¹ R.mirror.facePerm
    (fun q => (R.mirror_facePerm_symm q).symm) d e
  simpa only [reversePerm_apply, Equiv.Perm.sameCycle_inv] using h.symm

/-- Reflection reverses face orientation but preserves the face set. -/
noncomputable def faceEquivMirror [Finite V] (R : RotationSystem G) :
    R.Face ≃ R.mirror.Face where
  toFun := Quotient.map Dart.symm (fun d e h =>
    (R.mirror_facePerm_sameCycle_iff d e).mpr h)
  invFun := Quotient.map Dart.symm (fun d e h => by
    have hh := (R.mirror_facePerm_sameCycle_iff d.symm e.symm).mp
      (by simpa only [Dart.symm_symm] using h)
    exact hh)
  left_inv q := by
    refine Quotient.inductionOn q ?_
    intro d
    change Quotient.mk _ d.symm.symm = Quotient.mk _ d
    rw [Dart.symm_symm]
  right_inv q := by
    refine Quotient.inductionOn q ?_
    intro d
    change Quotient.mk _ d.symm.symm = Quotient.mk _ d
    rw [Dart.symm_symm]

@[simp] theorem mirror_faceCard [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (R : RotationSystem G) : R.mirror.faceCard = R.faceCard :=
  Fintype.card_congr R.faceEquivMirror.symm

/-- Mirroring retains a full certificate, via the proved Euler converse. -/
theorem nonempty_mirror_treeCotreeCertificate [Fintype V] [Nontrivial V]
    [DecidableEq V] [DecidableRel G.Adj] {R : RotationSystem G}
    (K : R.TreeCotreeCertificate) : Nonempty R.mirror.TreeCotreeCertificate := by
  apply R.mirror.nonempty_treeCotreeCertificate_of_euler
    (K.primalTree_isTree.connected.mono K.primalTree_le)
  rw [R.mirror_faceCard]
  exact K.euler_nat

end GraphFormalization.RotationSystem

namespace GraphFormalization.CycleBridge.Cycle

universe u
open _root_.SimpleGraph
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

private theorem formPerm_map_equiv_apply {α β : Type*} [DecidableEq α] [DecidableEq β]
    (E : α ≃ β) (l : List α) (x : α) :
    (l.map E).formPerm (E x) = E (l.formPerm x) := by
  have hswap (a b z : α) : Equiv.swap (E a) (E b) (E z) = E (Equiv.swap a b z) := by
    by_cases hza : z = a
    · subst z
      simp
    by_cases hzb : z = b
    · subst z
      simp
    simp [Equiv.swap_apply_def, hza, hzb]
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      simp only [List.map_cons, List.formPerm_cons_cons, Equiv.Perm.mul_apply]
      simp only [List.map_cons] at ih
      rw [ih]
      exact hswap _ _ _

private theorem formPerm_map_equiv_symm_apply
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (E : α ≃ β) (l : List α) (x : α) :
    (l.map E).formPerm.symm (E x) = E (l.formPerm.symm x) := by
  apply (l.map E).formPerm.injective
  rw [Equiv.apply_symm_apply, formPerm_map_equiv_apply, Equiv.apply_symm_apply]

/-- Reverse the chosen orientation while keeping the same undirected cycle. -/
def reverse : Cycle G where
  base := C.base
  walk := C.walk.reverse
  isCycle := C.isCycle.reverse

@[simp] theorem reverse_vertices : C.reverse.vertices = C.vertices := by
  ext x
  simp [reverse, Cycle.vertices]

@[simp] theorem reverse_edges : C.reverse.edges = C.edges := by
  ext e
  simp [reverse, Cycle.edges]

theorem reverse_boundaryPerm_symm (d : G.Dart) :
    C.reverse.boundaryPerm d.symm = (C.boundaryPerm.symm d).symm := by
  classical
  change C.walk.reverse.darts.formPerm d.symm = (C.walk.darts.formPerm.symm d).symm
  rw [Walk.darts_reverse, List.formPerm_reverse]
  exact formPerm_map_equiv_symm_apply (RotationSystem.reversePerm G) C.walk.darts d

/-- Reflecting an embedding reverses the orientation of each facial boundary. -/
theorem IsFacial.reverse_mirror {R : RotationSystem G} (h : C.IsFacial R) :
    C.reverse.IsFacial R.mirror := by
  intro e he
  have hd : e.symm ∈ C.walk.darts := Walk.mem_darts_reverse.mp he
  have hp : C.boundaryPerm.symm e.symm ∈ C.walk.darts :=
    (C.boundaryPerm_mem_iff _).mp (by simpa using hd)
  have hf : R.facePerm.symm e.symm = C.boundaryPerm.symm e.symm := by
    apply R.facePerm.injective
    rw [Equiv.apply_symm_apply, h _ hp, Equiv.apply_symm_apply]
  have hm := R.mirror_facePerm_symm e.symm
  have hb := C.reverse_boundaryPerm_symm e.symm
  rw [hf] at hm
  simpa only [Dart.symm_symm] using hm.trans hb.symm

/-- A full embedding certificate together with the prescribed oriented face. -/
structure BoundaryEmbedding where
  rotation : RotationSystem G
  certificate : rotation.TreeCotreeCertificate
  facial : C.IsFacial rotation

/-- Boundary embeddings can be flipped to the other side, retaining an
actual certificate and the exact reversed boundary order. -/
noncomputable def BoundaryEmbedding.mirror [Fintype V] [Nontrivial V]
    (P : C.BoundaryEmbedding) : C.reverse.BoundaryEmbedding := by
  classical
  exact ⟨P.rotation.mirror,
    Classical.choice (RotationSystem.nonempty_mirror_treeCotreeCertificate P.certificate),
    P.facial.reverse_mirror⟩

/-- A rotation of a pure cycle has exactly the two directed boundary faces. -/
theorem faceCard_eq_two_of_edgeSet_eq [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (hedges : G.edgeSet = C.edges) (R : RotationSystem G) :
    R.faceCard = 2 := by
  classical
  obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ C.darts_nonempty
  have hf := C.isFacial_of_edgeSet_eq hedges R
  have hr := C.reverse.isFacial_of_edgeSet_eq (hedges.trans C.reverse_edges.symm) R
  have hdr : d.symm ∈ C.reverse.walk.darts := Walk.mem_darts_reverse.mpr (by simpa using hd)
  have hne : R.faceOfDart d ≠ R.faceOfDart d.symm := by
    intro h
    exact hf.not_sameCycle_symm hd (Quotient.exact h)
  have hall : (Set.univ : Set R.Face) = {R.faceOfDart d, R.faceOfDart d.symm} := by
    ext f
    simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, true_iff]
    refine Quotient.inductionOn f ?_
    intro e
    rcases C.mem_darts_or_symm_mem hedges e with he | he
    · exact Or.inl ((hf.faceOfDart_eq_iff_mem hd).mpr he)
    · exact Or.inr ((hr.faceOfDart_eq_iff_mem hdr).mpr (Walk.mem_darts_reverse.mpr he))
  have hcard := congrArg Set.ncard hall
  simpa [Set.ncard_univ, Set.ncard_pair hne, Nat.card_eq_fintype_card,
    RotationSystem.faceCard] using hcard

theorem vertices_eq_univ_of_edgeSet_eq (hc : G.Connected)
    (hedges : G.edgeSet = C.edges) : C.vertices = Set.univ := by
  obtain ⟨y, _, hne⟩ := C.exists_vertex_ne C.base
  letI : Nontrivial V := ⟨⟨y, C.base, hne⟩⟩
  apply Set.eq_univ_of_forall
  intro x
  have hx : x ∈ G.support := by rw [hc.preconnected.support_eq_univ]; trivial
  obtain ⟨z, hxz⟩ := hx
  have he : s(x, z) ∈ C.edges := hedges ▸ (show s(x, z) ∈ G.edgeSet from hxz)
  exact C.vertex_mem_of_mem_edge he (Sym2.mem_mk_left x z)

theorem card_vertices_eq_length [Fintype V] (hvertices : C.vertices = Set.univ) :
    Fintype.card V = C.walk.length := by
  have hsurj : Function.Surjective C.vertexAt := by
    rw [← Set.range_eq_univ, C.range_vertexAt, hvertices]
  simpa using (Fintype.card_congr (Equiv.ofBijective C.vertexAt
    ⟨C.vertexAt.injective, hsurj⟩)).symm

theorem card_edges_eq_length [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hedges : G.edgeSet = C.edges) : G.edgeFinset.card = C.walk.length := by
  have heq : G.edgeFinset = C.walk.edges.toFinset := by
    ext e
    simpa using Set.ext_iff.mp hedges e
  rw [heq, List.toFinset_card_of_nodup C.isCycle.isTrail.edges_nodup, Walk.length_edges]

/-- The base boundary embedding is constructed, including every certificate field,
from a connected graph whose edges are exactly the specified cycle. -/
noncomputable def boundaryEmbeddingOfEdgeSetEq [Fintype V] (hc : G.Connected)
    (hedges : G.edgeSet = C.edges) : C.BoundaryEmbedding := by
  classical
  have hn : Nontrivial V := by
    obtain ⟨y, _, hne⟩ := C.exists_vertex_ne C.base
    exact ⟨⟨y, C.base, hne⟩⟩
  letI := hn
  let R := Classical.choice (RotationSystem.exists_rotationSystem G)
  have heuler : G.edgeFinset.card + 2 = Fintype.card V + R.faceCard := by
    rw [C.card_edges_eq_length hedges,
      C.card_vertices_eq_length (C.vertices_eq_univ_of_edgeSet_eq hc hedges),
      C.faceCard_eq_two_of_edgeSet_eq hedges R]
  exact ⟨R, Classical.choice (R.nonempty_treeCotreeCertificate_of_euler hc heuler),
    C.isFacial_of_edgeSet_eq hedges R⟩

theorem exists_dart_fst {x : V} (hx : x ∈ C.vertices) :
    ∃ d ∈ C.walk.darts, d.fst = x := by
  rw [← C.range_vertexAt] at hx
  obtain ⟨i, rfl⟩ := hx
  have hi : i.val < C.walk.darts.length := by simpa only [Walk.length_darts] using i.isLt
  refine ⟨C.walk.darts[i.val], List.getElem_mem hi, ?_⟩
  simp only [Walk.darts_getElem_eq_getVert]
  rfl

theorem exists_dart_snd {x : V} (hx : x ∈ C.vertices) :
    ∃ d ∈ C.walk.darts, d.snd = x := by
  obtain ⟨q, hq, hqx⟩ := C.exists_dart_fst hx
  have hd : C.boundaryPerm.symm q ∈ C.walk.darts :=
    (C.boundaryPerm_mem_iff _).mp (by simpa using hq)
  refine ⟨C.boundaryPerm.symm q, hd, ?_⟩
  have hs := C.boundaryPerm_fst hd
  rw [Equiv.apply_symm_apply] at hs
  exact hs.symm.trans hqx

/-- Any two cycle vertices have concrete insertion corners on the boundary face. -/
theorem IsFacial.exists_sameFace_corners {C : Cycle G} {R : RotationSystem G} (h : C.IsFacial R)
    {a b : V} (ha : a ∈ C.vertices) (hb : b ∈ C.vertices) :
    ∃ r s : G.Dart, r.fst = a ∧ s.fst = b ∧
      R.facePerm.SameCycle r.symm s.symm := by
  obtain ⟨d, hd, hda⟩ := C.exists_dart_snd ha
  obtain ⟨e, he, heb⟩ := C.exists_dart_snd hb
  exact ⟨d.symm, e.symm, hda, heb,
    by simpa only [Dart.symm_symm] using h.isCycleOn.2 hd he⟩

/-- Cycle-edge membership is preserved by the actual component inclusion. -/
theorem mem_componentCycle_edges_iff (S : Set C.Bridge)
    (e : Sym2 (C.pieceComponent S)) :
    e ∈ (C.componentCycle S).edges ↔ Sym2.map Subtype.val e ∈ C.edges := by
  have h := congrArg Walk.edges (C.map_componentCycle_walk S)
  simp only [Walk.edges_map] at h
  change (C.componentCycle S).walk.edges.map (Sym2.map Subtype.val) =
    (C.pieceCycle S).walk.edges at h
  have hmem := List.mem_map_of_injective (Sym2.map.injective Subtype.val_injective)
    (a := e) (l := (C.componentCycle S).walk.edges)
  rw [h] at hmem
  change e ∈ (C.componentCycle S).edges ↔ _
  rw [← C.pieceCycle_edges S]
  exact hmem.symm

theorem componentCycle_empty_edgeSet :
    (C.pieceComponent ∅).toSimpleGraph.edgeSet = (C.componentCycle ∅).edges := by
  ext e
  have hmem : e ∈ (C.pieceComponent ∅).toSimpleGraph.edgeSet ↔
      Sym2.map Subtype.val e ∈ (C.pieceGraph ∅).edgeSet := by
    induction e using Sym2.inductionOn with
    | hf x y => rfl
  rw [hmem, C.mem_componentCycle_edges_iff, C.edgeSet_pieceGraph]
  simp [pieceEdges]

/-- The actual empty bridge piece has a constructed boundary embedding,
even when the original ambient graph has vertices outside the cycle. -/
noncomputable def emptyPieceBoundaryEmbedding [Fintype V] :
    (C.componentCycle ∅).BoundaryEmbedding := by
  classical
  letI : Fintype (C.pieceComponent ∅) := Fintype.ofFinite _
  exact (C.componentCycle ∅).boundaryEmbeddingOfEdgeSetEq
    (C.pieceComponent ∅).connected_toSimpleGraph C.componentCycle_empty_edgeSet

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.Kuratowski

universe u
open _root_.SimpleGraph
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- Insert an actual deleted edge using a specified facial cycle and its
full certificate. Both endpoint corners are constructed from cycle darts. -/
theorem isPlanar_of_facial_cycle_deletion (e : G.edgeSet)
    (C : CycleBridge.Cycle (G.deleteEdges {(e : Sym2 V)}))
    (P : C.BoundaryEmbedding)
    (ha : (SimpleGraph.dartOfEdge G e).fst ∈ C.vertices)
    (hb : (SimpleGraph.dartOfEdge G e).snd ∈ C.vertices) : IsPlanar G := by
  obtain ⟨r, s, hr, hs, hsame⟩ := P.facial.exists_sameFace_corners ha hb
  exact (EdgeInsertion.restoreConnectedPlaneEmbedding G e P.rotation r s hr hs
    P.certificate hsame).isPlanar

/-- A connected cycle with one additional actual edge is planar. No boundary
embedding is assumed: it is constructed from the pure-cycle deletion. -/
theorem isPlanar_of_cycle_deletion (e : G.edgeSet)
    (C : CycleBridge.Cycle (G.deleteEdges {(e : Sym2 V)}))
    (hc : (G.deleteEdges {(e : Sym2 V)}).Connected)
    (hedges : (G.deleteEdges {(e : Sym2 V)}).edgeSet = C.edges) : IsPlanar G := by
  have hv := C.vertices_eq_univ_of_edgeSet_eq hc hedges
  exact isPlanar_of_facial_cycle_deletion e C (C.boundaryEmbeddingOfEdgeSetEq hc hedges)
    (by rw [hv]; trivial) (by rw [hv]; trivial)

/-- Excludes the pure-cycle deletion case in the minimal-counterexample proof. -/
theorem EdgeMinimalNonplanar.not_cycle_deletion (hmin : EdgeMinimalNonplanar G)
    (e : G.edgeSet) (C : CycleBridge.Cycle (G.deleteEdges {(e : Sym2 V)}))
    (hc : (G.deleteEdges {(e : Sym2 V)}).Connected) :
    (G.deleteEdges {(e : Sym2 V)}).edgeSet ≠ C.edges :=
  fun he => hmin.1 (isPlanar_of_cycle_deletion e C hc he)

/-- The exceptional case of exactly one bridge which is a chord is planar.
This supplies a concrete base case for choosing a cycle with several bridges. -/
theorem isPlanar_of_unique_chord_bridge (C : CycleBridge.Cycle G) (b : C.Chord)
    (hunique : ∀ B : C.Bridge, B = Sum.inl b) : IsPlanar G := by
  classical
  let e : G.edgeSet := ⟨b.val, b.property.1⟩
  have hv : C.vertices = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    by_contra hx
    have hbad := hunique (.inr (C.outsideGraph.connectedComponentMk ⟨x, hx⟩))
    cases hbad
  have hdelEdges : (G.deleteEdges {(e : Sym2 V)}).edgeSet = C.edges := by
    ext z
    rw [edgeSet_deleteEdges]
    change (z ∈ G.edgeSet ∧ z ∉ ({b.val} : Set (Sym2 V))) ↔ z ∈ C.edges
    constructor
    · rintro ⟨hz, hzb⟩
      by_contra hzc
      obtain ⟨B, hB, _⟩ := C.existsUnique_bridge_of_edge hz hzc
      rw [hunique B] at hB
      exact hzb hB
    · intro hz
      refine ⟨C.edges_subset hz, ?_⟩
      intro heq
      have heq' : z = b.val := heq
      exact b.property.2.1 (heq' ▸ hz)
  have hcycleEdges : ∀ z ∈ C.walk.edges, z ∈ (G.deleteEdges {(e : Sym2 V)}).edgeSet := by
    intro z hz
    rw [hdelEdges]
    exact hz
  let D : CycleBridge.Cycle (G.deleteEdges {(e : Sym2 V)}) :=
    ⟨C.base, C.walk.transfer _ hcycleEdges, C.isCycle.transfer hcycleEdges⟩
  have hD : D.edges = C.edges :=
    congrArg (fun l : List (Sym2 V) => {z | z ∈ l}) (Walk.edges_transfer C.walk hcycleEdges)
  have hdel : G.deleteEdges {(e : Sym2 V)} = C.pieceGraph ∅ := by
    apply SimpleGraph.edgeSet_injective
    rw [hdelEdges, C.edgeSet_pieceGraph]
    simp [CycleBridge.Cycle.pieceEdges]
  have hc : (G.deleteEdges {(e : Sym2 V)}).Connected := by
    rw [hdel]
    refine { preconnected := ?_, nonempty := ⟨C.base⟩ }
    intro x y
    have hx : x ∈ C.vertices := by rw [hv]; trivial
    have hy : y ∈ C.vertices := by rw [hv]; trivial
    exact (C.reachable_base_of_on_cycle ∅ hx).trans (C.reachable_base_of_on_cycle ∅ hy).symm
  exact isPlanar_of_cycle_deletion e D hc (hdelEdges.trans hD.symm)

theorem EdgeMinimalNonplanar.not_unique_chord_bridge (hmin : EdgeMinimalNonplanar G)
    (C : CycleBridge.Cycle G) (b : C.Chord) :
    ¬ (∀ B : C.Bridge, B = Sum.inl b) :=
  fun h => hmin.1 (isPlanar_of_unique_chord_bridge C b h)

end GraphFormalization.Kuratowski

end

/-! ## Longest cycles and distinct bridges -/

section

/-!
A detour through a bridge constrains its attachments to a longest cycle. These
constraints yield two distinct bridges under the minimum-degree hypothesis.
-/

namespace GraphFormalization.CycleBridge.Cycle

universe u
open _root_.SimpleGraph
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

def IsLongest : Prop := ∀ D : Cycle G, D.walk.length ≤ C.walk.length

theorem exists_longest [Fintype V] (hcycle : Nonempty (Cycle G)) :
    ∃ C : Cycle G, C.IsLongest := by
  classical
  let s := (Finset.range (Fintype.card V + 1)).filter
    (fun n => ∃ D : Cycle G, D.walk.length = n)
  have hmem (D : Cycle G) : D.walk.length ∈ s := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr ?_, D, rfl⟩
    have hle := Fintype.card_le_of_injective D.vertexAt D.vertexAt.injective
    simp only [Fintype.card_fin] at hle
    omega
  obtain ⟨C⟩ := hcycle
  have hs : s.Nonempty := ⟨C.walk.length, hmem C⟩
  obtain ⟨D, hD⟩ := (Finset.mem_filter.mp (s.max'_mem hs)).2
  refine ⟨D, ?_⟩
  intro E
  rw [hD]
  exact s.le_max' E.walk.length (hmem E)

/-- Replacing the initial edge of a cycle by an actual bridge route makes
a longer simple cycle whenever both endpoints attach to that bridge. -/
theorem exists_longer_of_all_attachments (B : C.Bridge)
    (hattach : C.vertices ⊆ B.attachments) :
    ∃ D : Cycle G, C.walk.length < D.walk.length := by
  classical
  rcases C with ⟨a, p, hp⟩
  cases p with
  | nil => exact (hp.ne_nil rfl).elim
  | @cons a b a hab p =>
    let C : Cycle G := ⟨a, Walk.cons hab p, hp⟩
    have ha : a ∈ B.attachments := hattach (by exact Walk.start_mem_support _)
    have hb : b ∈ B.attachments := hattach (by
      exact List.mem_cons_of_mem _ p.start_mem_support)
    obtain ⟨Q⟩ := B.exists_route ha hb hab.ne
    have hQlen : 1 < Q.walk.length := by
      cases hq : Q.walk with
      | nil => exact (hab.ne rfl).elim
      | @cons a c b hac q =>
        cases q with
        | nil =>
          have hbridge : s(a, b) ∈ B.edges := Q.edges_subset _ (by simp [hq])
          exact (B.edge_not_on_cycle hbridge (by simp [Cycle.edges])).elim
        | cons hcd q => simp
    have hpath : p.IsPath := (Walk.cons_isCycle_iff p hab).mp hp |>.1
    have hmeet : ∀ x, x ∈ Q.walk.support → x ∈ p.support → x = a ∨ x = b := by
      intro x hx hxp
      by_cases hxa : x = a
      · exact Or.inl hxa
      by_cases hxb : x = b
      · exact Or.inr hxb
      have hi := Q.internal_mem x hx hxa hxb
      exact (B.interior_not_on_cycle hi (List.mem_cons_of_mem a hxp)).elim
    have hnew := Walk.IsPath.isCycle_append_of_endpoint_intersection
      Q.walk p Q.isPath hpath hmeet (Or.inl hQlen)
    refine ⟨⟨a, Q.walk.append p, hnew⟩, ?_⟩
    simp only [Walk.length_append, Walk.length_cons]
    omega

/-- Every bridge of a longest cycle misses a cycle vertex. -/
theorem IsLongest.exists_vertex_not_attachment {C : Cycle G} (h : C.IsLongest)
    (B : C.Bridge) : ∃ x ∈ C.vertices, x ∉ B.attachments := by
  classical
  by_contra hn
  have ha : C.vertices ⊆ B.attachments := by
    intro x hx
    by_contra hb
    exact hn ⟨x, hx, hb⟩
  obtain ⟨D, hD⟩ := C.exists_longer_of_all_attachments B ha
  exact (not_lt_of_ge (h D)) hD

/-- A cycle edge is traversed in one of its two orientations. -/
theorem darts_cover_cycle_edges {d : G.Dart} (he : d.edge ∈ C.edges) :
    d ∈ C.walk.darts ∨ d.symm ∈ C.walk.darts := by
  change d.edge ∈ C.walk.darts.map Dart.edge at he
  obtain ⟨e, heD, heq⟩ := List.mem_map.mp he
  rcases (dart_edge_eq_iff e d).mp heq with heq | heq
  · exact Or.inl (heq ▸ heD)
  · exact Or.inr (heq ▸ heD)

theorem dart_eq_of_snd_eq {d e : G.Dart} (hd : d ∈ C.walk.darts)
    (he : e ∈ C.walk.darts) (hsnd : d.snd = e.snd) : d = e := by
  apply C.boundaryPerm.injective
  apply C.dart_eq_of_fst_eq ((C.boundaryPerm_mem_iff d).mpr hd)
    ((C.boundaryPerm_mem_iff e).mpr he)
  rw [C.boundaryPerm_fst hd, C.boundaryPerm_fst he, hsnd]

/-- A cycle vertex with no incident off-cycle edge has degree at most two. -/
theorem degree_le_two_of_incident_edges_on_cycle [Fintype V] [DecidableRel G.Adj]
    {x : V} (hx : x ∈ C.vertices)
    (hinc : ∀ y, G.Adj x y → s(x, y) ∈ C.edges) : G.degree x ≤ 2 := by
  classical
  obtain ⟨d, hd, hdx⟩ := C.exists_dart_fst hx
  obtain ⟨e, he, hex⟩ := C.exists_dart_snd hx
  have hsub : G.neighborFinset x ⊆ {d.snd, e.fst} := by
    intro y hy
    have hxy : G.Adj x y := by simpa using hy
    let q : G.Dart := ⟨(x, y), hxy⟩
    rcases C.darts_cover_cycle_edges (d := q) (hinc y hxy) with hq | hq
    · have hqd : q = d := C.dart_eq_of_fst_eq hq hd hdx.symm
      exact Finset.mem_insert.mpr (Or.inl (congrArg (fun z : G.Dart => z.snd) hqd))
    · have hqe : q.symm = e := C.dart_eq_of_snd_eq hq he hex.symm
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
        (congrArg (fun z : G.Dart => z.fst) hqe)))
  have hcard : ({d.snd, e.fst} : Finset V).card ≤ 2 := by
    calc
      _ ≤ ({e.fst} : Finset V).card + 1 := Finset.card_insert_le _ _
      _ = 2 := by simp
  exact (Finset.card_le_card hsub).trans hcard

/-- A longest cycle in a graph of minimum degree at least three has two
distinct bridges. The proof uses a genuine longer-cycle detour, not a
planarity criterion for bridge colorings. -/
theorem IsLongest.exists_distinct_bridges_of_min_degree [Fintype V]
    [DecidableRel G.Adj] {C : Cycle G} (h : C.IsLongest)
    (hdegree : ∀ x, 3 ≤ G.degree x) : ∃ B D : C.Bridge, B ≠ D := by
  classical
  by_contra hn
  have heq (B D : C.Bridge) : B = D := by
    by_contra hBD
    exact hn ⟨B, D, hBD⟩
  by_cases hnon : Nonempty C.Bridge
  · obtain ⟨B⟩ := hnon
    obtain ⟨x, hx, hxB⟩ := h.exists_vertex_not_attachment B
    have hinc : ∀ y, G.Adj x y → s(x, y) ∈ C.edges := by
      intro y hxy
      by_contra he
      obtain ⟨D, hD, _⟩ := C.existsUnique_bridge_of_edge hxy he
      rw [heq D B] at hD
      rcases B.endpoint_mem hD (Sym2.mem_mk_left x y) with hi | ha
      · exact B.interior_not_on_cycle hi hx
      · exact hxB ha
    have hlo := hdegree x
    have hhi := C.degree_le_two_of_incident_edges_on_cycle hx hinc
    omega
  · have hinc : ∀ y, G.Adj C.base y → s(C.base, y) ∈ C.edges := by
      intro y hxy
      by_contra he
      obtain ⟨B, _, _⟩ := C.existsUnique_bridge_of_edge hxy he
      exact hnon ⟨B⟩
    have hlo := hdegree C.base
    have hhi := C.degree_le_two_of_incident_edges_on_cycle C.base_mem hinc
    omega

end GraphFormalization.CycleBridge.Cycle

end
