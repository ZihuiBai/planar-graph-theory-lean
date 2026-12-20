import GraphFormalization.Embeddings.SphericalRotation
import GraphFormalization.Embeddings.RotationDeletion
import Mathlib.GroupTheory.Perm.Fin

/-!
# Tutte's characterization of facial cycles

For a finite three-vertex-connected graph with a spherical rotation system, the
peripheral cycles are precisely the face boundaries.
-/

/-! ## Peripheral cycles -/

section

/-!
A peripheral cycle is induced and leaves a preconnected graph when its vertices
are deleted. The complement may be empty.
-/

namespace GraphFormalization
namespace Whitney

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The graph on the vertices not deleted by `s`. -/
def deleteVertices (G : SimpleGraph V) (s : Finset V) :
    SimpleGraph {v : V // v ∉ s} :=
  SimpleGraph.induce {v : V | v ∉ s} G

/-- Three-vertex connectivity requires at least four vertices and connectivity after
the deletion of any set of at most two vertices. -/
def ThreeVertexConnected (G : SimpleGraph V) : Prop :=
  4 ≤ Fintype.card V ∧
    ∀ s : Finset V, s.card ≤ 2 →
      (deleteVertices G s).Connected

namespace ThreeVertexConnected

variable {G : SimpleGraph V}

/-- A three-vertex-connected graph has at least four vertices. -/
theorem card_ge_four
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hG : ThreeVertexConnected G) :
    4 ≤ Fintype.card V :=
  hG.1

/-- Deleting at most two vertices preserves connectivity. -/
theorem delete_at_most_two
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hG : ThreeVertexConnected G)
    (s : Finset V) (hs : s.card ≤ 2) :
    (deleteVertices G s).Connected :=
  hG.2 s hs

/-- Deleting no vertices leaves a connected induced graph. -/
theorem delete_empty (hG : ThreeVertexConnected G) :
    (deleteVertices G ∅).Connected :=
  hG.delete_at_most_two ∅ (by simp)

/-- Deleting any one vertex preserves connectedness. -/
theorem delete_singleton (hG : ThreeVertexConnected G) (v : V) :
    (deleteVertices G {v}).Connected :=
  hG.delete_at_most_two {v} (by simp)

/-- Deleting any two vertices preserves connectedness. -/
theorem delete_pair (hG : ThreeVertexConnected G) (u v : V) :
    (deleteVertices G {u, v}).Connected :=
  hG.delete_at_most_two {u, v} Finset.card_le_two

end ThreeVertexConnected

/-- An induced cycle uses every ambient edge whose two endpoints lie on its vertex
set. -/
def IsInducedCycleWalk (G : SimpleGraph V) {v : V}
    (p : G.Walk v v) : Prop :=
  p.IsCycle ∧
    ∀ x y : V,
      x ∈ p.support → y ∈ p.support →
        G.Adj x y → s(x, y) ∈ p.edges

/-- A peripheral cycle is induced and has a preconnected complement after vertex
deletion. This includes the empty complement. -/
def IsPeripheralWalk (G : SimpleGraph V) {v : V}
    (p : G.Walk v v) : Prop :=
  IsInducedCycleWalk G p ∧
    (SimpleGraph.induce {x : V | x ∉ p.support} G).Preconnected

namespace IsPeripheralWalk

variable {G : SimpleGraph V} {v : V} {p : G.Walk v v}

/-- A peripheral walk is a simple cycle. -/
theorem isCycle
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {v : V} {p : G.Walk v v} (hp : IsPeripheralWalk G p) : p.IsCycle :=
  hp.1.1

/-- No edge joins two of the cycle vertices without belonging
to the cycle itself. -/
theorem edge_of_adj
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {v : V} {p : G.Walk v v} (hp : IsPeripheralWalk G p)
    (x y : V) (hx : x ∈ p.support) (hy : y ∈ p.support)
    (hxy : G.Adj x y) : s(x, y) ∈ p.edges :=
  hp.1.2 x y hx hy hxy

/-- Removing the vertices of a peripheral cycle leaves a
preconnected induced graph. -/
theorem complement_preconnected
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {v : V} {p : G.Walk v v} (hp : IsPeripheralWalk G p) :
    (SimpleGraph.induce {x : V | x ∉ p.support} G).Preconnected :=
  hp.2

end IsPeripheralWalk

end Whitney
end GraphFormalization

end

/-! ## Face orbits and cyclic successors -/

section

/-! The face permutation restricts to a cyclic permutation of the darts of each face. -/

/-! ## Face representatives, boundary vertices and boundary edges -/

namespace GraphFormalization
namespace Whitney

universe u

open SimpleGraph

variable {V : Type u} {G : SimpleGraph V}

namespace FaceOrbit

/-- Equality of face classes is exactly membership in the same
face-permutation orbit. -/
theorem sameCycle_iff_faceOfDart_eq
    (R : RotationSystem G) (d e : G.Dart) :
    R.facePerm.SameCycle d e ↔
      R.faceOfDart d = R.faceOfDart e := by
  constructor
  · intro h
    exact R.faceOfDart_eq_of_sameCycle h
  · intro h
    exact Quotient.exact h

/-- Taking one step backwards along a face permutation does not
change its face class. -/
@[simp] theorem faceOfDart_facePerm_symm
    (R : RotationSystem G) (d : G.Dart) :
    R.faceOfDart (R.facePerm.symm d) = R.faceOfDart d := by
  have h := R.faceOfDart_facePerm (R.facePerm.symm d)
  simpa using h.symm

/-- Each face class has a representing boundary dart. -/
theorem boundaryDart_nonempty
    (R : RotationSystem G) (f : R.Face) :
    Nonempty (R.BoundaryDart f) := by
  refine Quotient.inductionOn f ?_
  intro d
  exact ⟨⟨d, rfl⟩⟩

/-- The next dart in the same face boundary, represented as a
permutation of the fiber of `faceOfDart`. -/

def boundaryNext (R : RotationSystem G) (f : R.Face) :
    Equiv.Perm (R.BoundaryDart f) where
  toFun d :=
    ⟨R.facePerm d.1, (R.faceOfDart_facePerm d.1).trans d.2⟩
  invFun d :=
    ⟨R.facePerm.symm d.1,
      (faceOfDart_facePerm_symm R d.1).trans d.2⟩
  left_inv := by
    intro d
    apply Subtype.ext
    change R.facePerm.symm (R.facePerm d.1) = d.1
    exact R.facePerm.left_inv d.1
  right_inv := by
    intro d
    apply Subtype.ext
    change R.facePerm (R.facePerm.symm d.1) = d.1
    exact R.facePerm.right_inv d.1

@[simp] theorem boundaryNext_val
    (R : RotationSystem G) (f : R.Face)
    (d : R.BoundaryDart f) :
    ((boundaryNext R f) d).1 = R.facePerm d.1 := rfl

/-- Consecutive boundary darts meet end to end. -/
theorem boundaryNext_fst
    (R : RotationSystem G) (f : R.Face)
    (d : R.BoundaryDart f) :
    ((boundaryNext R f) d).1.fst = d.1.snd := R.facePerm_fst d.1

/-- All first endpoints of darts representing this face. -/
def boundaryVertices (R : RotationSystem G) (f : R.Face) : Set V :=
  {v | ∃ d : R.BoundaryDart f, d.1.fst = v}

/-- Undirected graph edges traversed by darts representing this face. -/
def boundaryEdges (R : RotationSystem G) (f : R.Face) :
    Set (Sym2 V) :=
  {e | ∃ d : R.BoundaryDart f, d.1.edge = e}

/-- Every boundary dart contributes its initial vertex. -/
theorem fst_mem_boundaryVertices
    (R : RotationSystem G) (f : R.Face)
    (d : R.BoundaryDart f) :
    d.1.fst ∈ boundaryVertices R f := ⟨d, rfl⟩

/-- Every boundary dart also contributes its terminal vertex:
it is the initial vertex of the next dart. -/
theorem snd_mem_boundaryVertices
    (R : RotationSystem G) (f : R.Face)
    (d : R.BoundaryDart f) :
    d.1.snd ∈ boundaryVertices R f := by
  refine ⟨(boundaryNext R f) d, ?_⟩
  exact boundaryNext_fst R f d

/-- Every dart in a face contributes its underlying undirected edge. -/
theorem edge_mem_boundaryEdges
    (R : RotationSystem G) (f : R.Face)
    (d : R.BoundaryDart f) :
    d.1.edge ∈ boundaryEdges R f := ⟨d, rfl⟩

/-- A face boundary edge has both endpoints in its boundary vertex set. -/
theorem boundaryEdges_endpoints
    (R : RotationSystem G) (f : R.Face)
    {e : Sym2 V} (he : e ∈ boundaryEdges R f) :
    ∃ d : G.Dart,
      R.faceOfDart d = f ∧ d.edge = e ∧
      d.fst ∈ boundaryVertices R f ∧
      d.snd ∈ boundaryVertices R f := by
  rcases he with ⟨d, hd⟩
  exact ⟨d.1, d.2, hd,
    fst_mem_boundaryVertices R f d,
    snd_mem_boundaryVertices R f d⟩

/-- Each face has at least one vertex on its boundary. -/
theorem boundaryVertices_nonempty
    (R : RotationSystem G) (f : R.Face) :
    (boundaryVertices R f).Nonempty := by
  obtain ⟨d⟩ := boundaryDart_nonempty R f
  exact ⟨d.1.fst, fst_mem_boundaryVertices R f d⟩

/-- Each face has at least one undirected edge on its boundary. -/
theorem boundaryEdges_nonempty
    (R : RotationSystem G) (f : R.Face) :
    (boundaryEdges R f).Nonempty := by
  obtain ⟨d⟩ := boundaryDart_nonempty R f
  exact ⟨d.1.edge, edge_mem_boundaryEdges R f d⟩

end FaceOrbit
end Whitney
end GraphFormalization

/-! ## Cyclicity and finite iteration of the boundary successor -/

namespace GraphFormalization
namespace Whitney

universe u
open SimpleGraph

variable {V : Type u} {G : SimpleGraph V}

namespace FaceOrbit

/-- `boundaryNext` is the restriction of the original face
permutation to the darts representing the fixed face. -/
theorem boundaryNext_eq_subtypePerm
    (R : RotationSystem G) (f : R.Face) :
    boundaryNext R f =
      R.facePerm.subtypePerm (by
        intro d
        simp only [R.faceOfDart_facePerm]) := by
  apply Equiv.ext
  intro d
  apply Subtype.ext
  rfl

/-- The same-cycle relation on a face fiber is exactly the same-cycle
relation of the ambient face permutation. -/
theorem boundaryNext_sameCycle_iff
    (R : RotationSystem G) (f : R.Face)
    (d e : R.BoundaryDart f) :
    (boundaryNext R f).SameCycle d e ↔
      R.facePerm.SameCycle d.1 e.1 := by
  rw [boundaryNext_eq_subtypePerm R f]
  exact Equiv.Perm.sameCycle_subtypePerm

/-- Any two darts representing the same face are reached from one
another by iterating its boundary successor. -/
theorem boundaryNext_sameCycle
    (R : RotationSystem G) (f : R.Face)
    (d e : R.BoundaryDart f) :
    (boundaryNext R f).SameCycle d e := by
  apply (boundaryNext_sameCycle_iff R f d e).2
  apply (sameCycle_iff_faceOfDart_eq R d.1 e.1).2
  exact d.2.trans e.2.symm

/-- A boundary step cannot fix a dart in a simple graph. -/
theorem boundaryNext_ne_self
    (R : RotationSystem G) (f : R.Face)
    (d : R.BoundaryDart f) :
    boundaryNext R f d ≠ d := by
  intro h
  apply R.facePerm_apply_ne_self d.1
  calc
    R.facePerm d.1 = ((boundaryNext R f) d).1 :=
      (boundaryNext_val R f d).symm
    _ = d.1 := congrArg Subtype.val h

/-- The permutation of darts in a face is one nontrivial cycle. -/
theorem boundaryNext_isCycle
    (R : RotationSystem G) (f : R.Face) :
    (boundaryNext R f).IsCycle := by
  obtain ⟨d⟩ := boundaryDart_nonempty R f
  refine ⟨d, boundaryNext_ne_self R f d, ?_⟩
  intro e _he
  exact boundaryNext_sameCycle R f d e

/-- In the finite case, every face dart occurs at a finite iterate
of any chosen starting dart. -/
theorem boundaryNext_exists_nat_pow_eq
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (R : RotationSystem G) (f : R.Face)
    (d e : R.BoundaryDart f) :
    ∃ n : ℕ, ((boundaryNext R f) ^ n) d = e := (boundaryNext_sameCycle R f d e).exists_nat_pow_eq

/-- We can choose the iterate below the order of the boundary
permutation, a useful bound for constructing a finite boundary list. -/
theorem boundaryNext_exists_pow_lt_orderOf
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (R : RotationSystem G) (f : R.Face)
    (d e : R.BoundaryDart f) :
    ∃ n < orderOf (boundaryNext R f),
      ((boundaryNext R f) ^ n) d = e := (boundaryNext_sameCycle R f d e).exists_pow_eq'

end FaceOrbit
end Whitney
end GraphFormalization

end

/-! ## Simple facial boundaries -/

section

/-!
The orbit of a dart gives a closed boundary walk. Simplicity requires distinct
initial vertices within the orbit.
-/

/-! ## Constructing a closed walk from the face permutation -/

namespace GraphFormalization
namespace Whitney

universe u

open _root_.SimpleGraph

variable {V : Type u} {G : SimpleGraph V}

namespace FaceOrbit

/-- An oriented boundary dart is itself a one-edge walk from its
initial vertex to the initial vertex of its face successor. -/
def boundaryStepWalk (R : RotationSystem G) (f : R.Face)
    (d : R.BoundaryDart f) :
    G.Walk d.1.fst (((boundaryNext R f) d).1.fst) :=
  d.1.adj.toWalk.copy rfl (boundaryNext_fst R f d).symm

/-- Each single boundary step traverses exactly one edge. -/
@[simp] theorem boundaryStepWalk_length
    (R : RotationSystem G) (f : R.Face)
    (d : R.BoundaryDart f) :
    (boundaryStepWalk R f d).length = 1 := by
  simp [boundaryStepWalk]

/-- The boundary dart reached after `n` forward steps, starting at `d`.
This recursive form is useful for dependently typed walk construction. -/
def boundaryDartAt (R : RotationSystem G) (f : R.Face)
    (d : R.BoundaryDart f) : ℕ → R.BoundaryDart f
  | 0 => d
  | n + 1 => (boundaryNext R f) (boundaryDartAt R f d n)

@[simp] theorem boundaryDartAt_zero
    (R : RotationSystem G) (f : R.Face)
    (d : R.BoundaryDart f) :
    boundaryDartAt R f d 0 = d := rfl

@[simp] theorem boundaryDartAt_succ
    (R : RotationSystem G) (f : R.Face)
    (d : R.BoundaryDart f) (n : ℕ) :
    boundaryDartAt R f d (n + 1) =
      (boundaryNext R f) (boundaryDartAt R f d n) := rfl

/-- The recursive boundary sequence agrees with powers of its permutation. -/
theorem boundaryDartAt_eq_pow
    (R : RotationSystem G) (f : R.Face)
    (d : R.BoundaryDart f) (n : ℕ) :
    boundaryDartAt R f d n = ((boundaryNext R f) ^ n) d := by
  induction n with
  | zero => simp
  | succ n ih =>
      calc
        boundaryDartAt R f d (n + 1) =
            (boundaryNext R f) (boundaryDartAt R f d n) := rfl
        _ = (boundaryNext R f) (((boundaryNext R f) ^ n) d) := by rw [ih]
        _ = ((boundaryNext R f) ^ (n + 1)) d := by
          rw [pow_succ', Equiv.Perm.mul_apply]

/-- The walk following the first `n` darts of the chosen face. -/
def boundaryPrefix (R : RotationSystem G) (f : R.Face)
    (d : R.BoundaryDart f) :
    (n : ℕ) → G.Walk d.1.fst ((boundaryDartAt R f d n).1.fst)
  | 0 => Walk.nil
  | n + 1 =>
      (boundaryPrefix R f d n).append
        (boundaryStepWalk R f (boundaryDartAt R f d n))

/-- The number of edges of a boundary prefix is its iteration length. -/

@[simp] theorem boundaryPrefix_length
    (R : RotationSystem G) (f : R.Face)
    (d : R.BoundaryDart f) (n : ℕ) :
    (boundaryPrefix R f d n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change ((boundaryPrefix R f d n).append
        (boundaryStepWalk R f (boundaryDartAt R f d n))).length = n + 1
      rw [Walk.length_append, ih]
      exact congrArg (fun k : ℕ => n + k)
        (boundaryStepWalk_length R f (boundaryDartAt R f d n))

/-- After the order of the boundary permutation, the initial dart returns.
(The identity `pow_orderOf_eq_one` is valid for permutations.) -/
theorem boundaryDartAt_order
    (R : RotationSystem G) (f : R.Face)
    (d : R.BoundaryDart f) :
    boundaryDartAt R f d (orderOf (boundaryNext R f)) = d := by
  calc
    boundaryDartAt R f d (orderOf (boundaryNext R f)) =
        ((boundaryNext R f) ^ orderOf (boundaryNext R f)) d :=
      boundaryDartAt_eq_pow R f d _
    _ = d := by simp

/-- A closed facial walk based at a chosen dart. Simplicity is proved separately. -/
noncomputable def faceBoundaryWalk
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (R : RotationSystem G) (f : R.Face) (d : R.BoundaryDart f) :
    G.Walk d.1.fst d.1.fst := by
  have hend :
      (boundaryDartAt R f d (orderOf (boundaryNext R f))).1.fst =
        d.1.fst :=
    congrArg (fun e : R.BoundaryDart f => e.1.fst)
      (boundaryDartAt_order R f d)
  exact (boundaryPrefix R f d (orderOf (boundaryNext R f))).copy rfl hend

/-- The constructed face boundary has the order of the boundary permutation
as its number of traversed edges. -/
theorem faceBoundaryWalk_length
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (R : RotationSystem G) (f : R.Face) (d : R.BoundaryDart f) :
    (faceBoundaryWalk R f d).length = orderOf (boundaryNext R f) := by
  unfold faceBoundaryWalk
  simp [boundaryPrefix_length]

/-- Every dart of a given face is reached by the recursive sequence. -/
theorem boundaryDartAt_reaches
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (R : RotationSystem G) (f : R.Face)
    (d e : R.BoundaryDart f) :
    ∃ n : ℕ, boundaryDartAt R f d n = e := by
  obtain ⟨n, hn⟩ := boundaryNext_exists_nat_pow_eq R f d e
  exact ⟨n, (boundaryDartAt_eq_pow R f d n).trans hn⟩

/-- Every face dart is reached before the full boundary rotation completes. -/
theorem boundaryDartAt_reaches_before_order
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (R : RotationSystem G) (f : R.Face)
    (d e : R.BoundaryDart f) :
    ∃ n < orderOf (boundaryNext R f), boundaryDartAt R f d n = e := by
  obtain ⟨n, hn, he⟩ := boundaryNext_exists_pow_lt_orderOf R f d e
  exact ⟨n, hn, (boundaryDartAt_eq_pow R f d n).trans he⟩

end FaceOrbit
end Whitney
end GraphFormalization

/-! ## Coverage of darts, edges and vertices -/

namespace GraphFormalization
namespace Whitney

universe u
open _root_.SimpleGraph

variable {V : Type u} {G : SimpleGraph V}

namespace FaceOrbit

/-- A single boundary step traverses precisely its starting dart. -/

theorem boundaryStepWalk_darts
    (R : RotationSystem G) (f : R.Face)
    (d : R.BoundaryDart f) :
    (boundaryStepWalk R f d).darts = [d.1] := by
  simp only [boundaryStepWalk, Walk.darts_copy]
  change (Walk.cons d.1.adj Walk.nil).darts = [d.1]
  simp only [Walk.darts_cons, Walk.darts_nil]

/-- Darts of the first `n` boundary steps, in their traversal order. -/
theorem boundaryPrefix_darts
    (R : RotationSystem G) (f : R.Face)
    (d : R.BoundaryDart f) (n : ℕ) :
    (boundaryPrefix R f d n).darts =
      (List.range n).map (fun i => (boundaryDartAt R f d i).1) := by
  induction n with
  | zero =>
      rfl
  | succ n ih =>
      change ((boundaryPrefix R f d n).append
        (boundaryStepWalk R f (boundaryDartAt R f d n))).darts =
          (List.range (n + 1)).map
            (fun i => (boundaryDartAt R f d i).1)
      rw [Walk.darts_append, ih, boundaryStepWalk_darts, List.range_succ,
        List.map_append]
      rfl

/-- An explicit enumeration of all the oriented edges in a face walk. -/
theorem faceBoundaryWalk_darts
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (R : RotationSystem G) (f : R.Face)
    (d : R.BoundaryDart f) :
    (faceBoundaryWalk R f d).darts =
      (List.range (orderOf (boundaryNext R f))).map
        (fun i => (boundaryDartAt R f d i).1) := by
  unfold faceBoundaryWalk
  simp only [Walk.darts_copy, boundaryPrefix_darts]

/-- A dart occurs in the closed face boundary walk exactly when it
belongs to the chosen face orbit. -/
theorem mem_faceBoundaryWalk_darts_iff
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (R : RotationSystem G) (f : R.Face)
    (d : R.BoundaryDart f) (e : G.Dart) :
    e ∈ (faceBoundaryWalk R f d).darts ↔ R.faceOfDart e = f := by
  rw [faceBoundaryWalk_darts]
  constructor
  · intro he
    rcases List.mem_map.mp he with ⟨n, _hn, heq⟩
    rw [← heq]
    exact (boundaryDartAt R f d n).2
  · intro he
    obtain ⟨n, hn, hne⟩ :=
      boundaryDartAt_reaches_before_order R f d ⟨e, he⟩
    apply List.mem_map.mpr
    exact ⟨n, List.mem_range.mpr hn, congrArg Subtype.val hne⟩

/-- Forgetting orientations gives precisely the face's undirected
boundary edge set. -/

theorem faceBoundaryWalk_edgeSet_eq
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (R : RotationSystem G) (f : R.Face)
    (d : R.BoundaryDart f) :
    (faceBoundaryWalk R f d).edgeSet = boundaryEdges R f := by
  ext e
  change
    e ∈ List.map (fun q : G.Dart => q.edge)
      (faceBoundaryWalk R f d).darts ↔
    ∃ q : R.BoundaryDart f, q.1.edge = e
  constructor
  · intro he
    rcases List.mem_map.mp he with ⟨q, hq, hqe⟩
    exact
      ⟨⟨q, (mem_faceBoundaryWalk_darts_iff R f d q).mp hq⟩, hqe⟩
  · rintro ⟨q, hqe⟩
    apply List.mem_map.mpr
    exact
      ⟨q.1,
       (mem_faceBoundaryWalk_darts_iff R f d q.1).mpr q.2,
       hqe⟩

/-- The vertex support of the boundary walk agrees with the set of
initial vertices of all darts representing that face. -/

theorem faceBoundaryWalk_support_eq
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (R : RotationSystem G) (f : R.Face)
    (d : R.BoundaryDart f) :
    {v : V | v ∈ (faceBoundaryWalk R f d).support} =
      boundaryVertices R f := by
  ext v
  change
    v ∈ (faceBoundaryWalk R f d).support ↔
      ∃ q : R.BoundaryDart f, q.1.fst = v
  rw [← Walk.map_fst_darts_append (faceBoundaryWalk R f d)]
  simp only [List.mem_append, List.mem_map, List.mem_singleton]
  constructor
  · rintro (⟨q, hq, hv⟩ | hv)
    · exact
        ⟨⟨q, (mem_faceBoundaryWalk_darts_iff R f d q).mp hq⟩,
         hv⟩
    · exact ⟨d, hv.symm⟩
  · rintro ⟨q, hq⟩
    left
    exact
      ⟨q.1,
       (mem_faceBoundaryWalk_darts_iff R f d q.1).mpr q.2,
       hq⟩

end FaceOrbit
end Whitney
end GraphFormalization

/-! ## Repeated vertices and simplicity of a facial walk -/

namespace GraphFormalization
namespace Whitney

universe u
open _root_.SimpleGraph

variable {V : Type u} {G : SimpleGraph V}

namespace FaceOrbit

/-- Distinct iteration indices strictly below the period of a facial
boundary yield distinct boundary darts. -/
theorem boundaryDartAt_injOn
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (R : RotationSystem G) (f : R.Face) (d : R.BoundaryDart f) :
    Set.InjOn (boundaryDartAt R f d)
      (Set.Iio (orderOf (boundaryNext R f))) := by
  intro i hi j hj hij
  have hpow :
      ((boundaryNext R f) ^ i) d =
        ((boundaryNext R f) ^ j) d := by
    calc
      ((boundaryNext R f) ^ i) d =
          boundaryDartAt R f d i :=
        (boundaryDartAt_eq_pow R f d i).symm
      _ = boundaryDartAt R f d j := hij
      _ = ((boundaryNext R f) ^ j) d :=
        boundaryDartAt_eq_pow R f d j
  have heq :
      (boundaryNext R f) ^ i = (boundaryNext R f) ^ j :=
    ((boundaryNext_isCycle R f).pow_eq_pow_iff).2
      ⟨d, boundaryNext_ne_self R f d, hpow⟩
  exact pow_injOn_Iio_orderOf hi hj heq

/-- The boundary walk has no repeated dart. Vertices and undirected edges may still
repeat. -/
theorem faceBoundaryWalk_darts_nodup
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (R : RotationSystem G) (f : R.Face)
    (d : R.BoundaryDart f) :
    (faceBoundaryWalk R f d).darts.Nodup := by
  rw [faceBoundaryWalk_darts]
  have hrange :
      (List.range (orderOf (boundaryNext R f))).Nodup := List.nodup_range
  apply (List.nodup_map_iff_inj_on hrange).2
  intro i hi j hj hij
  apply boundaryDartAt_injOn R f d
    (List.mem_range.mp hi) (List.mem_range.mp hj)
  exact Subtype.ext hij

/-- A closed walk's initial vertices of its darts are exactly its
vertex-support list with the final repeated endpoint removed. -/
theorem faceBoundaryWalk_dropLast_support
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (R : RotationSystem G) (f : R.Face) (d : R.BoundaryDart f) :
    (faceBoundaryWalk R f d).support.dropLast =
      (faceBoundaryWalk R f d).darts.map (fun q => q.fst) := by
  rw [← Walk.map_fst_darts_append]
  simp

/-- There is no repetition of initial vertices in a face boundary
exactly when the first-endpoint map is injective on its face fiber. -/

theorem faceBoundaryWalk_vertices_nodup_iff
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (R : RotationSystem G) (f : R.Face) (d : R.BoundaryDart f) :
    ((faceBoundaryWalk R f d).darts.map (fun q => q.fst)).Nodup ↔
      Function.Injective (fun q : R.BoundaryDart f => q.1.fst) := by
  rw [List.nodup_map_iff_inj_on
    (faceBoundaryWalk_darts_nodup R f d)]
  constructor
  · intro h p q hpq
    apply Subtype.ext
    exact h p.1
      ((mem_faceBoundaryWalk_darts_iff R f d p.1).2 p.2)
      q.1 ((mem_faceBoundaryWalk_darts_iff R f d q.1).2 q.2)
      hpq
  · intro h p hp q hq hpq
    have hp' := (mem_faceBoundaryWalk_darts_iff R f d p).1 hp
    have hq' := (mem_faceBoundaryWalk_darts_iff R f d q).1 hq
    have heq :
        (⟨p, hp'⟩ : R.BoundaryDart f) =
          (⟨q, hq'⟩ : R.BoundaryDart f) := by
      apply h
      exact hpq
    exact congrArg Subtype.val heq

/-- Every simple facial boundary has a unique outgoing boundary dart
at each of its vertices.  This direction does not need three-connectivity. -/
theorem firstEndpoint_injective_of_faceBoundaryWalk_isCycle
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (R : RotationSystem G) (f : R.Face)
    (d : R.BoundaryDart f)
    (hc : (faceBoundaryWalk R f d).IsCycle) :
    Function.Injective
      (fun q : R.BoundaryDart f => q.1.fst) := by
  have hn := hc.reverse.support_nodup
  rw [Walk.support_reverse, List.tail_reverse] at hn
  have hn' :
      (faceBoundaryWalk R f d).support.dropLast.Nodup := by
    simpa only [List.nodup_reverse] using hn
  rw [faceBoundaryWalk_dropLast_support R f d] at hn'
  exact (faceBoundaryWalk_vertices_nodup_iff R f d).mp hn'

/-- If two genuinely different darts of the same face originate at the
same vertex, the facial boundary cannot be a simple graph cycle. -/
theorem not_isCycle_of_repeated_boundary_vertex
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (R : RotationSystem G) (f : R.Face) (d p q : R.BoundaryDart f)
    (hpq : p ≠ q) (hv : p.1.fst = q.1.fst) :
    ¬(faceBoundaryWalk R f d).IsCycle := by
  intro hc
  exact hpq ((firstEndpoint_injective_of_faceBoundaryWalk_isCycle
    R f d hc) hv)

/-- To prove the boundary is a cycle, check its length and show that removing the
last edge gives a simple path. -/
theorem faceBoundaryWalk_isCycle_iff
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (R : RotationSystem G) (f : R.Face) (d : R.BoundaryDart f) :
    (faceBoundaryWalk R f d).IsCycle ↔
      (faceBoundaryWalk R f d).dropLast.IsPath ∧
        3 ≤ orderOf (boundaryNext R f) := by
  have hshort :
      ∀ {a b : V} (p : G.Walk a b), p.IsPath →
        s(a, b) ∈ p.edges → p.length = 1 := by
    intro a b p hp he
    cases p with
    | nil => simp at he
    | @cons a c b hac q =>
      obtain ⟨hq, ha⟩ := (Walk.cons_isPath_iff hac q).mp hp
      simp only [Walk.edges_cons, List.mem_cons] at he
      rcases he with he | he
      · have hbc : b = c := by
          rcases Sym2.eq_iff.mp he with h | h
          · exact h.2
          · exact h.2.trans h.1
        subst c
        have hqnil := (Walk.isPath_iff_eq_nil q).mp hq
        simp [hqnil]
      · exact (ha (q.fst_mem_support_of_mem_edges he)).elim
  have hcycle :
      ∀ {a : V} (p : G.Walk a a),
        p.support.tail.Nodup → 3 ≤ p.length → p.IsCycle := by
    intro a p hn hl
    cases p with
    | nil => simp at hl
    | cons hab q =>
      have hq : q.IsPath := Walk.IsPath.mk' (by simpa using hn)
      apply (Walk.cons_isCycle_iff q hab).mpr
      refine ⟨hq, ?_⟩
      intro he
      have hlen := hshort q hq (by rwa [Sym2.eq_swap])
      simp only [Walk.length_cons] at hl
      omega
  constructor
  · intro hc
    refine ⟨?_, ?_⟩
    · apply Walk.IsPath.mk'
      rw [Walk.support_dropLast hc.not_nil]
      simpa only [Walk.support_reverse, List.tail_reverse,
        List.nodup_reverse] using hc.reverse.support_nodup
    · simpa only [faceBoundaryWalk_length] using hc.three_le_length
  · rintro ⟨hp, hl⟩
    have hl' : 3 ≤ (faceBoundaryWalk R f d).length := by
      simpa only [faceBoundaryWalk_length] using hl
    have hne : ¬(faceBoundaryWalk R f d).Nil :=
      Walk.not_nil_iff_lt_length.mpr (by omega)
    have hd := hp.support_nodup
    rw [Walk.support_dropLast hne] at hd
    have hr :
        (faceBoundaryWalk R f d).reverse.support.tail.Nodup := by
      simpa only [Walk.support_reverse, List.tail_reverse,
        List.nodup_reverse] using hd
    exact hcycle (faceBoundaryWalk R f d)
      (Walk.nodup_tail_support_reverse.mp hr) hl'
end FaceOrbit
end Whitney
end GraphFormalization

end

/-! ## Splitting a vertex -/

section

/-!
Cutting the rotation at two corners creates a vertex for each resulting rotation
orbit and preserves the dart set up to bijection.
-/

namespace GraphFormalization
namespace Whitney
namespace FaceOrbit

open SimpleGraph

universe u w
variable {V : Type u} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A facial successor cannot move from one outgoing dart at a vertex
    to another outgoing dart at that same vertex: it changes endpoints. -/
theorem facePerm_ne_other_of_same_fst
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G) (p q : G.Dart)
    (hv : p.fst = q.fst) :
    R.facePerm p ≠ q ∧ R.facePerm q ≠ p := by
  constructor
  · intro h
    have he : q.fst = p.snd := by
      simpa only [h] using R.facePerm_fst p
    exact p.snd_ne_fst (he.symm.trans hv.symm)
  · intro h
    have he : p.fst = q.snd := by
      simpa only [h] using R.facePerm_fst q
    exact q.snd_ne_fst (he.symm.trans hv)

/-- Candidate rotation after cutting a vertex at two corners.  This is
    deliberately a permutation rather than a `RotationSystem` on `G`:
    the split requires a new vertex type. -/
def splitRotationPerm (R : RotationSystem G)
    (p q : G.Dart) : Equiv.Perm G.Dart :=
  Equiv.swap p q * R.rotation

/-- The split rotation preserves each dart's initial vertex but can have two cycles
at one old vertex. -/
theorem splitRotationPerm_fst
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G) (p q : G.Dart)
    (hv : p.fst = q.fst) (d : G.Dart) :
    (splitRotationPerm R p q d).fst = d.fst := by
  have hswap : ∀ e : G.Dart,
      (Equiv.swap p q e).fst = e.fst := by
    intro e
    by_cases hep : e = p
    · subst e
      simp [hv]
    by_cases heq : e = q
    · subst e
      simp [hv]
    rw [Equiv.swap_apply_of_ne_of_ne hep heq]
  change (Equiv.swap p q (R.rotation d)).fst = d.fst
  exact (hswap (R.rotation d)).trans (R.rotation_fst d)

/-- The face permutation associated to the cut rotation is the swap
    of the two chosen outputs of the original face permutation. -/
theorem splitRotation_facePerm_formula
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G) (p q : G.Dart) :
    splitRotationPerm R p q * RotationSystem.reversePerm G =
      Equiv.swap p q * R.facePerm := by
  dsimp only [splitRotationPerm, RotationSystem.facePerm]
  group

/-- Swapping two outputs of the facial permutation at a common source
    vertex does not create a fixed dart. -/
theorem swap_facePerm_apply_ne_self
    (R : RotationSystem G) (p q : G.Dart)
    (hv : p.fst = q.fst) (d : G.Dart) :
    (Equiv.swap p q * R.facePerm) d ≠ d := by
  obtain ⟨hpq, hqp⟩ := facePerm_ne_other_of_same_fst R p q hv
  intro h
  change Equiv.swap p q (R.facePerm d) = d at h
  by_cases hdp : R.facePerm d = p
  · rw [hdp, Equiv.swap_apply_left] at h
    subst d
    exact hqp hdp
  by_cases hdq : R.facePerm d = q
  · rw [hdq, Equiv.swap_apply_right] at h
    subst d
    exact hpq hdq
  rw [Equiv.swap_apply_of_ne_of_ne hdp hdq] at h
  exact R.facePerm_apply_ne_self d h

/-- Splitting the orbit at a repeated facial vertex increases the total number of
face orbits by one, including singleton orbits. -/
theorem swap_facePerm_orbit_card_add_one
    (R : RotationSystem G) (p q : G.Dart)
    (hpq : p ≠ q)
    (hv : p.fst = q.fst)
    (hsame : R.facePerm.SameCycle p q) :
    Nat.card R.Face + 1 =
      Nat.card
        (Quotient (Equiv.Perm.SameCycle.setoid
          (Equiv.swap p q * R.facePerm))) := by
  classical
  have hcount :
      R.facePerm.cycleFactorsFinset.card + 1 =
        (Equiv.swap p q * R.facePerm).cycleFactorsFinset.card :=
    Equiv.Perm.card_cycleFactors_add_one_swap_mul
      R.facePerm
      (R.facePerm_apply_ne_self p)
      (R.facePerm_apply_ne_self q)
      hpq hsame
      (swap_facePerm_apply_ne_self R p q hv p)
      (swap_facePerm_apply_ne_self R p q hv q)
  calc
    Nat.card R.Face + 1 =
        R.facePerm.cycleFactorsFinset.card + 1 := by
      congr 1
      exact Equiv.Perm.card_sameCycleQuotient_eq_cycleFactors
        R.facePerm R.facePerm_apply_ne_self
    _ = (Equiv.swap p q * R.facePerm).cycleFactorsFinset.card := hcount
    _ = Nat.card
          (Quotient (Equiv.Perm.SameCycle.setoid
            (Equiv.swap p q * R.facePerm))) :=
      (Equiv.Perm.card_sameCycleQuotient_eq_cycleFactors
        (Equiv.swap p q * R.facePerm)
        (swap_facePerm_apply_ne_self R p q hv)).symm

/-- A version directly usable with two members of a face fiber. -/
theorem swap_sameFace_orbit_card_add_one
    (R : RotationSystem G) (f : R.Face)
    (p q : R.BoundaryDart f)
    (hpq : p ≠ q)
    (hv : p.1.fst = q.1.fst) :
    Nat.card R.Face + 1 =
      Nat.card
        (Quotient (Equiv.Perm.SameCycle.setoid
          (Equiv.swap p.1 q.1 * R.facePerm))) := by
  have hpqval : p.1 ≠ q.1 := by
    intro h
    exact hpq (Subtype.ext h)
  apply swap_facePerm_orbit_card_add_one R p.1 q.1
    hpqval hv
  exact (sameCycle_iff_faceOfDart_eq R p.1 q.1).2
    (p.2.trans q.2.symm)

/-- Euler's bound rules out a connected split increasing both the vertex count and
the face count by one with the same edges. -/
theorem no_connected_vertex_split
    {W : Type w} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (S : SphericalRotationSystem G)
    (T : RotationSystem H)
    (hconn : PreconnectedOnSupport H)
    (hvertices : H.support.ncard = G.support.ncard + 1)
    (hedges : H.edgeFinset.card = G.edgeFinset.card)
    (hfaces : T.faceCard = S.rotation.faceCard + 1) :
    False := by
  have hOld := S.euler_edgeFinset
  have hNew := T.euler_le_of_preconnectedOnSupport hconn
  omega

/-- 3-connectivity immediately supplies the deletion-connectivity
    needed to show that a putative vertex split is still connected. -/
theorem preconnected_delete_singleton
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : ThreeVertexConnected G) (v : V) :
    (deleteVertices G {v}).Preconnected :=
  (hG.delete_singleton v).preconnected

/-- If a repeated initial vertex would disconnect the graph on deletion, three-vertex
connectivity forces injectivity on the face. -/
theorem firstEndpoint_injective_of_cut_vertex_obstruction
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : ThreeVertexConnected G)
    (R : RotationSystem G)
    (hcut : ∀ (f : R.Face) (p q : R.BoundaryDart f),
      p ≠ q → p.1.fst = q.1.fst →
        ¬(deleteVertices G {p.1.fst}).Connected)
    (f : R.Face) :
    Function.Injective (fun d : R.BoundaryDart f => d.1.fst) := by
  intro p q hv
  by_contra hpq
  exact (hcut f p q hpq hv) (hG.delete_singleton p.1.fst)

/-- The boundary-permutation period is exactly its number of face darts.
    This bridges the permutation and graph-walk notions of length. -/
theorem boundaryNext_order_eq_faceDegree
    (R : RotationSystem G) (f : R.Face) :
    orderOf (boundaryNext R f) = R.faceDegree f := by
  classical
  let σ : Equiv.Perm (R.BoundaryDart f) := boundaryNext R f
  have hsupp : σ.support = Finset.univ := by
    ext d
    simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true]
    exact boundaryNext_ne_self R f d
  calc
    orderOf (boundaryNext R f) = σ.support.card := (boundaryNext_isCycle R f).orderOf
    _ = Fintype.card (R.BoundaryDart f) := by
      rw [hsupp]
      simp
    _ = R.faceDegree f := rfl

/-- The spherical-system field excluding digons gives three edges in
    every face boundary. -/
theorem boundaryNext_order_ge_three
    (S : SphericalRotationSystem G)
    (f : S.rotation.Face) :
    3 ≤ orderOf (boundaryNext S.rotation f) := by
  rw [boundaryNext_order_eq_faceDegree]
  exact S.faceLengthAtLeastThree f

/-- For faces with at least three darts, injectivity of initial vertices implies
simplicity of the boundary. -/
theorem faceBoundaryWalk_isCycle_of_firstEndpoint_injective
    (R : RotationSystem G) (f : R.Face)
    (d : R.BoundaryDart f)
    (hinj : Function.Injective
      (fun q : R.BoundaryDart f => q.1.fst))
    (hthree : 3 ≤ orderOf (boundaryNext R f)) :
    (faceBoundaryWalk R f d).IsCycle := by

  have hn :
      ((faceBoundaryWalk R f d).darts.map
        (fun q : G.Dart => q.fst)).Nodup :=
    (faceBoundaryWalk_vertices_nodup_iff R f d).2 hinj

  have hn' :
      (faceBoundaryWalk R f d).support.dropLast.Nodup := by
    rw [faceBoundaryWalk_dropLast_support R f d]
    exact hn

  have hnonempty :
      ¬ (faceBoundaryWalk R f d).Nil := by
        apply (SimpleGraph.Walk.not_nil_iff_lt_length).2
        rw [faceBoundaryWalk_length]
        omega

  have hpath :
      (faceBoundaryWalk R f d).dropLast.IsPath := by
    apply (SimpleGraph.Walk.isPath_def _).2
    simpa only [
      SimpleGraph.Walk.support_dropLast hnonempty
    ] using hn'

  exact (faceBoundaryWalk_isCycle_iff R f d).2
    ⟨hpath, hthree⟩

/-- Excluding cut vertices rules out repeated vertices in a facial boundary. -/
theorem faceBoundaryWalk_isCycle_of_cut_vertex_obstruction
    (hG : ThreeVertexConnected G)
    (S : SphericalRotationSystem G)
    (hcut : ∀ (f : S.rotation.Face)
      (p q : S.rotation.BoundaryDart f),
      p ≠ q → p.1.fst = q.1.fst →
        ¬(deleteVertices G {p.1.fst}).Connected)
    (f : S.rotation.Face) (d : S.rotation.BoundaryDart f) :
    (faceBoundaryWalk S.rotation f d).IsCycle := by
  apply faceBoundaryWalk_isCycle_of_firstEndpoint_injective
    S.rotation f d
  · exact firstEndpoint_injective_of_cut_vertex_obstruction
      hG S.rotation hcut f
  · exact boundaryNext_order_ge_three S f

/-! ## The graph of the split rotation -/

/-- The new vertex set is the set of orbits of the cut rotation. -/
abbrev SplitVertex (R : RotationSystem G) (p q : G.Dart) : Type u :=
  Quotient (Equiv.Perm.SameCycle.setoid (splitRotationPerm R p q))

/-- Associate each old dart with its new source vertex. -/
def splitVertexOfDart (R : RotationSystem G) (p q d : G.Dart) :
    SplitVertex R p q :=
  Quotient.mk _ d

/-- A cut rotation can only connect darts with equal old source vertices. -/
theorem splitRotation_sameCycle_fst
    (R : RotationSystem G) (p q : G.Dart)
    (hv : p.fst = q.fst)
    {d e : G.Dart}
    (h : (splitRotationPerm R p q).SameCycle d e) :
    d.fst = e.fst := by
  let τ := splitRotationPerm R p q
  change τ.SameCycle d e at h
  have hτ : ∀ t : G.Dart, (τ t).fst = t.fst := by
    intro t
    exact splitRotationPerm_fst R p q hv t
  have hpow : ∀ n : ℕ, ((τ ^ n) d).fst = d.fst := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact (hτ ((τ ^ n) d)).trans ih
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  calc
    d.fst = ((τ ^ n) d).fst := (hpow n).symm
    _ = e.fst := congrArg (fun t : G.Dart => t.fst) hn

/-- The two ends of an edge do not collapse into a loop in the cut graph. -/
theorem splitVertexOfDart_ne_symm
    (R : RotationSystem G) (p q : G.Dart)
    (hv : p.fst = q.fst) (d : G.Dart) :
    splitVertexOfDart R p q d ≠
      splitVertexOfDart R p q d.symm := by
  intro h
  have hcyc :
      (splitRotationPerm R p q).SameCycle d d.symm :=
    Quotient.exact h
  have heq := splitRotation_sameCycle_fst R p q hv hcyc
  change d.fst = d.snd at heq
  exact d.fst_ne_snd heq

/-- The cut-rotation orbit quotient carries a simple graph structure. -/
def splitVertexGraph
    (R : RotationSystem G) (p q : G.Dart)
    (hv : p.fst = q.fst) :
    SimpleGraph (SplitVertex R p q) where
  Adj x y :=
    ∃ d : G.Dart,
      splitVertexOfDart R p q d = x ∧
      splitVertexOfDart R p q d.symm = y
  symm := by

    intro x y h
    rcases h with ⟨d, hdx, hdy⟩
    refine ⟨d.symm, hdy, ?_⟩
    simpa only [SimpleGraph.Dart.symm_symm] using hdx
  loopless := by
    constructor
    intro x h
    rcases h with ⟨d, hdx, hdy⟩
    exact (splitVertexOfDart_ne_symm R p q hv d)
      (hdx.trans hdy.symm)
/-- Every original directed edge yields an edge of the new graph. -/
theorem splitVertexGraph_adj
    (R : RotationSystem G) (p q : G.Dart)
    (hv : p.fst = q.fst) (d : G.Dart) :
    (splitVertexGraph R p q hv).Adj
      (splitVertexOfDart R p q d)
      (splitVertexOfDart R p q d.symm) := ⟨d, rfl, rfl⟩

/-- Preserve the set of oriented edges under the split. -/
def splitDartMap
    (R : RotationSystem G) (p q : G.Dart)
    (hv : p.fst = q.fst) (d : G.Dart) :
    (splitVertexGraph R p q hv).Dart :=
  { toProd :=
      (splitVertexOfDart R p q d,
       splitVertexOfDart R p q d.symm)
    adj := splitVertexGraph_adj R p q hv d }

/-- No two old darts become one new dart. -/
theorem splitDartMap_injective
    (R : RotationSystem G) (p q : G.Dart)
    (hv : p.fst = q.fst) :
    Function.Injective (splitDartMap R p q hv) := by
  intro d e h
  have hx : splitVertexOfDart R p q d =
      splitVertexOfDart R p q e :=
    congrArg (fun t : (splitVertexGraph R p q hv).Dart => t.fst) h
  have hy : splitVertexOfDart R p q d.symm =
      splitVertexOfDart R p q e.symm :=
    congrArg (fun t : (splitVertexGraph R p q hv).Dart => t.snd) h
  have hfst : d.fst = e.fst :=
    splitRotation_sameCycle_fst R p q hv (Quotient.exact hx)
  have hsnd : d.snd = e.snd := by
    have h := splitRotation_sameCycle_fst R p q hv
      (Quotient.exact hy)
    change d.snd = e.snd at h
    exact h
  apply SimpleGraph.Dart.ext
  exact Prod.ext hfst hsnd

/-- Every new dart is inherited from an old dart. -/
theorem splitDartMap_surjective
    (R : RotationSystem G) (p q : G.Dart)
    (hv : p.fst = q.fst) :
    Function.Surjective (splitDartMap R p q hv) := by
  intro e
  rcases e.adj with ⟨d, hd₁, hd₂⟩
  refine ⟨d, ?_⟩
  apply SimpleGraph.Dart.ext
  exact Prod.ext hd₁ hd₂

/-- The vertex split preserves directed edges bijectively. -/
noncomputable def splitDartEquiv
    (R : RotationSystem G) (p q : G.Dart)
    (hv : p.fst = q.fst) :
    G.Dart ≃ (splitVertexGraph R p q hv).Dart :=
  Equiv.ofBijective (splitDartMap R p q hv)
    ⟨splitDartMap_injective R p q hv,
     splitDartMap_surjective R p q hv⟩

end FaceOrbit
end Whitney
end GraphFormalization

end

/-! ## Transport of rotations under vertex splitting -/

section

/-! Splitting two distinct darts on the same face gives a rotation on the split graph and increases the face count by one. -/

namespace GraphFormalization
namespace Whitney
namespace FaceOrbit

open SimpleGraph

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The dart equivalence commutes with reversing a directed edge. -/
theorem splitDartMap_symm
    (R : RotationSystem G) (p q : G.Dart)
    (hv : p.fst = q.fst) (d : G.Dart) :
    splitDartMap R p q hv d.symm =
      (splitDartMap R p q hv d).symm := by
  apply SimpleGraph.Dart.ext
  rfl

/-- Conjugate the cut permutation along the dart equivalence. -/
noncomputable def splitRotationTransport
    (R : RotationSystem G) (p q : G.Dart)
    (hv : p.fst = q.fst) :
    Equiv.Perm (splitVertexGraph R p q hv).Dart :=
  let E := splitDartEquiv R p q hv
  E.symm.trans ((splitRotationPerm R p q).trans E)

/-- Transport intertwines the cut permutation on old darts. -/
theorem splitRotationTransport_apply
    (R : RotationSystem G) (p q : G.Dart)
    (hv : p.fst = q.fst) (d : G.Dart) :
    splitRotationTransport R p q hv (splitDartMap R p q hv d) =
      splitDartMap R p q hv (splitRotationPerm R p q d) := by
  let E := splitDartEquiv R p q hv
  change E (splitRotationPerm R p q (E.symm (E d))) =
    E (splitRotationPerm R p q d)
  simp

/-- Same-cycle equivalence transports from old to new darts. -/
theorem splitRotationTransport_sameCycle_iff
    (R : RotationSystem G) (p q : G.Dart)
    (hv : p.fst = q.fst) (d e : G.Dart) :
    (splitRotationTransport R p q hv).SameCycle
        (splitDartMap R p q hv d) (splitDartMap R p q hv e) ↔
      (splitRotationPerm R p q).SameCycle d e := by
  classical
  symm
  exact Equiv.Perm.sameCycle_equiv_iff
    (splitDartEquiv R p q hv)
    (splitRotationPerm R p q)
    (splitRotationTransport R p q hv)
    (fun x => (splitRotationTransport_apply R p q hv x).symm)
    d e

/-- The cut rotation is a legitimate rotation system on the new graph. -/
noncomputable def splitRotationSystem
    (R : RotationSystem G) (p q : G.Dart)
    (hv : p.fst = q.fst) :
    RotationSystem (splitVertexGraph R p q hv) where
  rotation := splitRotationTransport R p q hv
  sameCycle_iff_fst_eq := by
    classical
    intro a b
    let E := splitDartEquiv R p q hv
    let d : G.Dart := E.symm a
    let e : G.Dart := E.symm b
    have ha : splitDartMap R p q hv d = a := by
      change E (E.symm a) = a
      exact E.apply_symm_apply a
    have hb : splitDartMap R p q hv e = b := by
      change E (E.symm b) = b
      exact E.apply_symm_apply b
    have hcycle :
        (splitRotationTransport R p q hv).SameCycle a b ↔
          (splitRotationPerm R p q).SameCycle d e := by
      simpa only [ha, hb] using
        (splitRotationTransport_sameCycle_iff R p q hv d e)
    have hquot :
        (splitRotationPerm R p q).SameCycle d e ↔
          splitVertexOfDart R p q d =
            splitVertexOfDart R p q e := by
      constructor
      · intro h
        exact Quotient.sound h
      · intro h
        exact Quotient.exact h
    have hda : splitVertexOfDart R p q d = a.fst := by
      change (splitDartMap R p q hv d).fst = a.fst
      exact congrArg (fun z : (splitVertexGraph R p q hv).Dart => z.fst) ha
    have hdb : splitVertexOfDart R p q e = b.fst := by
      change (splitDartMap R p q hv e).fst = b.fst
      exact congrArg (fun z : (splitVertexGraph R p q hv).Dart => z.fst) hb
    exact hcycle.trans (hquot.trans (by rw [hda, hdb]))

/-- Its face permutation is the old one with the output swap. -/
theorem splitRotationSystem_facePerm_apply
    (R : RotationSystem G) (p q : G.Dart)
    (hv : p.fst = q.fst) (d : G.Dart) :
    (splitRotationSystem R p q hv).facePerm
        (splitDartMap R p q hv d) =
      splitDartMap R p q hv
        ((Equiv.swap p q * R.facePerm) d) := by
  calc
    (splitRotationSystem R p q hv).facePerm
        (splitDartMap R p q hv d) =
      (splitRotationTransport R p q hv)
        (splitDartMap R p q hv d.symm) := by
        rw [RotationSystem.facePerm_apply]
        rw [splitDartMap_symm]
        rfl
    _ = splitDartMap R p q hv
          (splitRotationPerm R p q d.symm) :=
      splitRotationTransport_apply R p q hv d.symm
    _ = splitDartMap R p q hv
          ((Equiv.swap p q * R.facePerm) d) := by
      congr 1

/-- The new face type is equivalent to the orbit quotient of the swapped
    original face permutation. -/
noncomputable def splitFaceEquiv
    (R : RotationSystem G) (p q : G.Dart)
    (hv : p.fst = q.fst) :
    Quotient (Equiv.Perm.SameCycle.setoid
      (Equiv.swap p q * R.facePerm)) ≃
      (splitRotationSystem R p q hv).Face := by
  classical
  letI : Finite (splitVertexGraph R p q hv).Dart :=
    Finite.of_equiv G.Dart (splitDartEquiv R p q hv)
  exact Equiv.Perm.sameCycleQuotientEquiv
    (splitDartEquiv R p q hv)
    (Equiv.swap p q * R.facePerm)
    (splitRotationSystem R p q hv).facePerm
    (fun d =>
      (splitRotationSystem_facePerm_apply R p q hv d).symm)

/-- Splitting two corners of one face raises the number of faces by one. -/
theorem splitRotationSystem_faceNatCard_add_one
    (R : RotationSystem G) (f : R.Face)
    (p q : R.BoundaryDart f)
    (hpq : p ≠ q)
    (hv : p.1.fst = q.1.fst) :
    Nat.card ((splitRotationSystem R p.1 q.1 hv).Face) =
      Nat.card R.Face + 1 := by
  have hswap :=
    swap_sameFace_orbit_card_add_one R f p q hpq hv

  have hequiv :=
    Nat.card_congr (splitFaceEquiv R p.1 q.1 hv)

  omega

/-- Every orbit-vertex of the split graph is incident with an edge. -/
theorem splitVertexGraph_support_eq_univ
    (R : RotationSystem G) (p q : G.Dart)
    (hv : p.fst = q.fst) :
    (splitVertexGraph R p q hv).support = Set.univ := by
  ext x
  simp only [Set.mem_univ, iff_true]
  refine Quotient.inductionOn x ?_
  intro d
  change splitVertexOfDart R p q d ∈
    (splitVertexGraph R p q hv).support
  rw [SimpleGraph.mem_support]
  exact ⟨splitVertexOfDart R p q d.symm,
    splitVertexGraph_adj R p q hv d⟩

/-- The dart bijection proves the edge count is unchanged. -/
theorem splitVertexGraph_edgeFinset_card
    (R : RotationSystem G) (p q : G.Dart)
    (hv : p.fst = q.fst) :
    (splitVertexGraph R p q hv).edgeFinset.card =
      G.edgeFinset.card := by
  classical

  have hdarts :
      Nat.card (splitVertexGraph R p q hv).Dart =
        Nat.card G.Dart := (Nat.card_congr
      (splitDartEquiv R p q hv)).symm

  have hOld :
      Nat.card G.Dart =
        2 * Nat.card G.edgeSet := by
    simpa only [
      SimpleGraph.edgeFinset_card,
      Fintype.card_eq_nat_card
    ] using
      (SimpleGraph.dart_card_eq_twice_card_edges G)

  have hNew :
      Nat.card (splitVertexGraph R p q hv).Dart =
        2 * Nat.card
          (splitVertexGraph R p q hv).edgeSet := by
    simpa only [
      SimpleGraph.edgeFinset_card,
      Fintype.card_eq_nat_card
    ] using
      (SimpleGraph.dart_card_eq_twice_card_edges
        (splitVertexGraph R p q hv))

  have hEdges :
      Nat.card (splitVertexGraph R p q hv).edgeSet =
        Nat.card G.edgeSet := by
    omega

  simpa only [
    SimpleGraph.edgeFinset_card,
    Fintype.card_eq_nat_card
  ] using hEdges

/-- Once connectedness and the vertex-count increment are established,
    Euler contradicts the repeated boundary vertex. -/
theorem no_repeated_face_vertex_of_split_data
    (S : SphericalRotationSystem G)
    (f : S.rotation.Face)
    (p q : S.rotation.BoundaryDart f)
    (hpq : p ≠ q)
    (hv : p.1.fst = q.1.fst)
    (hconn : PreconnectedOnSupport
      (splitVertexGraph S.rotation p.1 q.1 hv))
    (hvertices :
      (splitVertexGraph S.rotation p.1 q.1 hv).support.ncard =
        G.support.ncard + 1) : False := by
  classical

  have hEdgesNat :
      Nat.card
          (splitVertexGraph S.rotation p.1 q.1 hv).edgeSet =
        Nat.card G.edgeSet := by
    have h :=
      splitVertexGraph_edgeFinset_card
        S.rotation p.1 q.1 hv
    simpa only [
      SimpleGraph.edgeFinset_card,
      Fintype.card_eq_nat_card
    ] using h

  have hswap :=
    swap_sameFace_orbit_card_add_one
      S.rotation f p q hpq hv

  have hequiv :
      Nat.card
        (Quotient (Equiv.Perm.SameCycle.setoid
          (Equiv.swap p.1 q.1 * S.rotation.facePerm))) =
      Nat.card
        ((splitRotationSystem
          S.rotation p.1 q.1 hv).Face) :=
    Nat.card_congr
      (splitFaceEquiv S.rotation p.1 q.1 hv)

  have hFacesNat :
      Nat.card
          ((splitRotationSystem
            S.rotation p.1 q.1 hv).Face) =
        Nat.card S.rotation.Face + 1 := by
    omega

  refine no_connected_vertex_split
    S
    (splitRotationSystem S.rotation p.1 q.1 hv)
    hconn hvertices ?_ ?_

  · simpa only [
      SimpleGraph.edgeFinset_card,
      Fintype.card_eq_nat_card
    ] using hEdgesNat

  · simpa only [
      RotationSystem.faceCard,
      Fintype.card_eq_nat_card
    ] using hFacesNat

/-! The surjection on supports supplies the vertex-count inequality. -/

/-- Every new orbit vertex has an underlying vertex in the old graph's support. -/
def splitVertexToOldSupport
    (R : RotationSystem G) (p q : G.Dart)
    (hv : p.fst = q.fst) :
    SplitVertex R p q → G.support := by
  refine Quotient.lift (fun d : G.Dart => ⟨d.fst, ?_⟩) ?_
  · rw [SimpleGraph.mem_support]
    exact ⟨d.snd, d.adj⟩
  · intro d e h
    apply Subtype.ext
    exact splitRotation_sameCycle_fst R p q hv h

/-- No old active vertex disappears under splitting. -/
theorem splitVertexToOldSupport_surjective
    (R : RotationSystem G) (p q : G.Dart)
    (hv : p.fst = q.fst) :
    Function.Surjective (splitVertexToOldSupport R p q hv) := by
  rintro ⟨v, hvG⟩
  rw [SimpleGraph.mem_support] at hvG
  obtain ⟨w, hw⟩ := hvG
  let d : G.Dart := ⟨(v, w), hw⟩
  refine ⟨splitVertexOfDart R p q d, ?_⟩
  apply Subtype.ext
  rfl

/-- The weak inequality sufficient for the Euler contradiction. -/
theorem splitVertexGraph_support_ncard_ge
    (R : RotationSystem G) (p q : G.Dart)
    (hv : p.fst = q.fst) :
    G.support.ncard ≤
      (splitVertexGraph R p q hv).support.ncard := by
  classical

  have hc :
      Fintype.card G.support ≤
        Fintype.card (SplitVertex R p q) :=
    Fintype.card_le_of_surjective
      (splitVertexToOldSupport R p q hv)
      (splitVertexToOldSupport_surjective R p q hv)

  have hc' :
      G.support.ncard ≤ Nat.card (SplitVertex R p q) := by
    simpa only [
      Fintype.card_eq_nat_card,
      Nat.card_coe_set_eq
    ] using hc

  have hsupport :
      (splitVertexGraph R p q hv).support.ncard =
        Nat.card (SplitVertex R p q) := by
    rw [
      splitVertexGraph_support_eq_univ R p q hv,
      Set.ncard_univ
      ]
  rw [hsupport]
  exact hc'
/-- Euler contradiction needs only nondecrease, not an exact +1 count. -/
theorem no_connected_vertex_split_of_support_le
    {W : Type u} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (S : SphericalRotationSystem G)
    (T : RotationSystem H)
    (hconn : PreconnectedOnSupport H)
    (hvertices : G.support.ncard ≤ H.support.ncard)
    (hedges : Nat.card H.edgeSet = Nat.card G.edgeSet)
    (hfaces : Nat.card T.Face = Nat.card S.rotation.Face + 1) :
    False := by
  have hOld :
      Nat.card G.edgeSet + 2 =
        G.support.ncard + Nat.card S.rotation.Face := by
    simpa only [SimpleGraph.edgeFinset_card,
      Fintype.card_eq_nat_card, RotationSystem.faceCard]
      using S.euler_edgeFinset
  have hNew :
      H.support.ncard + Nat.card T.Face ≤
        Nat.card H.edgeSet + 2 := by
    simpa only [SimpleGraph.edgeFinset_card,
      Fintype.card_eq_nat_card, RotationSystem.faceCard]
      using T.euler_le_of_preconnectedOnSupport hconn
  omega

/-- A connected split of a repeated facial vertex is impossible.
    No exact new-vertex formula is needed. -/
theorem no_repeated_face_vertex_of_split_preconnected
    (S : SphericalRotationSystem G)
    (f : S.rotation.Face)
    (p q : S.rotation.BoundaryDart f)
    (hpq : p ≠ q)
    (hv : p.1.fst = q.1.fst)
    (hconn : PreconnectedOnSupport
      (splitVertexGraph S.rotation p.1 q.1 hv)) : False := by
  classical

  letI : Finite (SplitVertex S.rotation p.1 q.1) := by
    unfold SplitVertex
    infer_instance

  letI : Fintype (SplitVertex S.rotation p.1 q.1) :=
    Fintype.ofFinite _

  have hvertices :
      G.support.ncard ≤
        (splitVertexGraph S.rotation p.1 q.1 hv).support.ncard :=
    splitVertexGraph_support_ncard_ge
      S.rotation p.1 q.1 hv

  have hedges :
      Nat.card
        (splitVertexGraph S.rotation p.1 q.1 hv).edgeSet =
      Nat.card G.edgeSet := by
    have he :=
      splitVertexGraph_edgeFinset_card
        S.rotation p.1 q.1 hv
    simpa only [
      SimpleGraph.edgeFinset_card,
      Fintype.card_eq_nat_card
    ] using he

  have hfaces :
      Nat.card
        ((splitRotationSystem S.rotation p.1 q.1 hv).Face) =
      Nat.card S.rotation.Face + 1 :=
    splitRotationSystem_faceNatCard_add_one
      S.rotation f p q hpq hv

  exact no_connected_vertex_split_of_support_le
    (W := SplitVertex S.rotation p.1 q.1)
    (H := splitVertexGraph S.rotation p.1 q.1 hv)
    S
    (splitRotationSystem S.rotation p.1 q.1 hv)
    hconn
    hvertices
    hedges
    hfaces

theorem splitRotationPerm_apply_eq_of_fst_ne
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G) (p q d : G.Dart)
    (hv : p.fst = q.fst)
    (hd : d.fst ≠ p.fst) :
    splitRotationPerm R p q d = R.rotation d := by
  have hr : (R.rotation d).fst = d.fst := R.rotation_fst d
  have hnp : R.rotation d ≠ p := by
    intro h
    apply hd
    calc
      d.fst = (R.rotation d).fst := hr.symm
      _ = p.fst := congrArg (fun t : G.Dart => t.fst) h
  have hnq : R.rotation d ≠ q := by
    intro h
    apply hd
    calc
      d.fst = (R.rotation d).fst := hr.symm
      _ = q.fst := congrArg (fun t : G.Dart => t.fst) h
      _ = p.fst := hv.symm
  change Equiv.swap p q (R.rotation d) = R.rotation d
  exact Equiv.swap_apply_of_ne_of_ne hnp hnq

theorem splitRotationPerm_pow_eq_of_fst_ne
    (R : RotationSystem G) (p q d : G.Dart)
    (hv : p.fst = q.fst)
    (hd : d.fst ≠ p.fst) (n : ℕ) :
    ((splitRotationPerm R p q) ^ n) d =
      (R.rotation ^ n) d := by
  have hsource :
      ∀ m : ℕ, ((R.rotation ^ m) d).fst = d.fst := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        calc
          ((R.rotation ^ (m + 1)) d).fst =
              (R.rotation ((R.rotation ^ m) d)).fst := by
                rw [pow_succ', Equiv.Perm.mul_apply]
          _ = ((R.rotation ^ m) d).fst := R.rotation_fst _
          _ = d.fst := ih
  induction n with
  | zero => rfl
  | succ n ih =>
      calc
        ((splitRotationPerm R p q) ^ (n + 1)) d =
            splitRotationPerm R p q
              (((splitRotationPerm R p q) ^ n) d) := by
                rw [pow_succ', Equiv.Perm.mul_apply]
        _ = splitRotationPerm R p q
              ((R.rotation ^ n) d) := by
                rw [ih]
        _ = R.rotation ((R.rotation ^ n) d) := by
              apply splitRotationPerm_apply_eq_of_fst_ne
                R p q _ hv
              simpa only [hsource n] using hd
        _ = (R.rotation ^ (n + 1)) d := by
              rw [pow_succ', Equiv.Perm.mul_apply]

theorem splitVertexOfDart_eq_of_fst_ne
    (R : RotationSystem G) (p q d e : G.Dart)
    (hv : p.fst = q.fst)
    (hde : d.fst = e.fst)
    (hd : d.fst ≠ p.fst) :
    splitVertexOfDart R p q d =
      splitVertexOfDart R p q e := by
  have hcycle : R.rotation.SameCycle d e :=
    (R.sameCycle_iff_fst_eq d e).2 hde
  obtain ⟨n, hn⟩ := hcycle.exists_nat_pow_eq
  have hpow :
      ((splitRotationPerm R p q) ^ n) d = e := by
    rw [splitRotationPerm_pow_eq_of_fst_ne R p q d hv hd n]
    exact hn
  apply Quotient.sound
  change (splitRotationPerm R p q).SameCycle d e
  refine ⟨(n : ℤ), ?_⟩
  simpa only [zpow_natCast] using hpow

/-- Lift reachability in the vertex-deleted graph between two old darts whose
    initial vertices are not the split vertex. -/
theorem splitVertexGraph_reachable_of_delete_connected_away
    (R : RotationSystem G) (p q : G.Dart)
    (hv : p.fst = q.fst)
    (hconn : (deleteVertices G {p.fst}).Connected)
    (d e : G.Dart)
    (hd : d.fst ≠ p.fst) (he : e.fst ≠ p.fst) :
    (splitVertexGraph R p q hv).Reachable
      (splitVertexOfDart R p q d)
      (splitVertexOfDart R p q e) := by
  let H := splitVertexGraph R p q hv
  let D := deleteVertices G ({p.fst} : Finset V)
  let x : {w : V // w ∉ ({p.fst} : Finset V)} :=
    ⟨d.fst, by simpa using hd⟩
  let y : {w : V // w ∉ ({p.fst} : Finset V)} :=
    ⟨e.fst, by simpa using he⟩
  have hxy : Relation.ReflTransGen D.Adj x y :=
    (D.reachable_iff_reflTransGen x y).1 (hconn x y)
  have hlift :
      ∀ {a b : {w : V // w ∉ ({p.fst} : Finset V)}},
        Relation.ReflTransGen D.Adj a b →
        ∀ (s t : G.Dart), s.fst = a.1 → t.fst = b.1 →
          H.Reachable
            (splitVertexOfDart R p q s)
            (splitVertexOfDart R p q t) := by
    intro a b hab
    induction hab with
    | refl =>
        intro s t hs ht
        have hst : s.fst = t.fst := hs.trans ht.symm
        have hsne : s.fst ≠ p.fst := by
          rw [hs]
          simpa using a.property
        have hEq := splitVertexOfDart_eq_of_fst_ne
          R p q s t hv hst hsne
        rw [hEq]

    | @tail b c hab hbc ih =>
        intro s t hs ht
        have hbcG : G.Adj b.1 c.1 := by
          change G.Adj b.1 c.1 at hbc
          exact hbc
        let z : G.Dart := ⟨(b.1, c.1), hbcG⟩
        have hfirst :
            H.Reachable
              (splitVertexOfDart R p q s)
              (splitVertexOfDart R p q z) :=
          ih s z hs rfl
        have hsource : z.symm.fst = t.fst := by
          change c.1 = t.fst
          exact ht.symm
        have haway : z.symm.fst ≠ p.fst := by
          change c.1 ≠ p.fst
          simpa using c.property
        have hlast :
            splitVertexOfDart R p q z.symm =
              splitVertexOfDart R p q t :=
          splitVertexOfDart_eq_of_fst_ne
            R p q z.symm t hv hsource haway
        have hsecond :
            H.Reachable
              (splitVertexOfDart R p q z)
              (splitVertexOfDart R p q t) := by
          rw [← hlast]
          exact (splitVertexGraph_adj R p q hv z).reachable
        exact hfirst.trans hsecond
  exact hlift hxy d e rfl rfl

/-- Every vertex of the split graph can reach a vertex above an old
    vertex distinct from the split vertex, using at most one edge. -/
theorem splitVertexGraph_reachable_to_away
    (R : RotationSystem G) (p q d : G.Dart)
    (hv : p.fst = q.fst) :
    ∃ e : G.Dart, e.fst ≠ p.fst ∧
      (splitVertexGraph R p q hv).Reachable
        (splitVertexOfDart R p q d)
        (splitVertexOfDart R p q e) := by
  by_cases hd : d.fst = p.fst
  · refine ⟨d.symm, ?_, ?_⟩
    · change d.snd ≠ p.fst
      intro h
      exact d.snd_ne_fst (h.trans hd.symm)
    · exact (splitVertexGraph_adj R p q hv d).reachable
  · exact ⟨d, hd, SimpleGraph.Reachable.refl _⟩

/-- Deleting the old vertex leaves a connected graph, hence the vertex-split
    graph is connected on its active vertices. -/
theorem splitVertexGraph_preconnected_of_delete_connected
    (R : RotationSystem G) (p q : G.Dart)
    (hv : p.fst = q.fst)
    (hconn : (deleteVertices G {p.fst}).Connected) :
    PreconnectedOnSupport (splitVertexGraph R p q hv) := by
  intro x y _hx _hy
  refine Quotient.inductionOn₂ x y ?_
  intro d e
  change (splitVertexGraph R p q hv).Reachable
    (splitVertexOfDart R p q d)
    (splitVertexOfDart R p q e)
  obtain ⟨d', hd', hdd'⟩ :=
    splitVertexGraph_reachable_to_away R p q d hv
  obtain ⟨e', he', hee'⟩ :=
    splitVertexGraph_reachable_to_away R p q e hv
  have hmid := splitVertexGraph_reachable_of_delete_connected_away
    R p q hv hconn d' e' hd' he'
  exact hdd'.trans (hmid.trans hee'.symm)

/-- No face has two different darts with the same first endpoint in a
    three-vertex-connected spherical rotation system. -/
theorem firstEndpoint_injective_of_threeVertexConnected
    (hG : ThreeVertexConnected G)
    (S : SphericalRotationSystem G)
    (f : S.rotation.Face) :
    Function.Injective
      (fun d : S.rotation.BoundaryDart f => d.1.fst) := by
  intro p q hv
  by_contra hpq
  have hconn : PreconnectedOnSupport
      (splitVertexGraph S.rotation p.1 q.1 hv) :=
    splitVertexGraph_preconnected_of_delete_connected
      S.rotation p.1 q.1 hv
      (hG.delete_singleton p.1.fst)
  exact no_repeated_face_vertex_of_split_preconnected
    S f p q hpq hv hconn

/-- A face boundary is a simple graph cycle under three-vertex connectivity. -/
theorem faceBoundaryWalk_isCycle_of_threeVertexConnected
    (hG : ThreeVertexConnected G)
    (S : SphericalRotationSystem G)
    (f : S.rotation.Face) (d : S.rotation.BoundaryDart f) :
    (faceBoundaryWalk S.rotation f d).IsCycle := faceBoundaryWalk_isCycle_of_firstEndpoint_injective
    S.rotation f d
    (firstEndpoint_injective_of_threeVertexConnected hG S f)
    (boundaryNext_order_ge_three S f)

/-- Connectivity after deleting any single vertex implies
    injectivity of initial vertices on every facial orbit. -/
theorem firstEndpoint_injective_of_delete_singleton_connected
    (S : SphericalRotationSystem G)
    (hdel : ∀ v : V, (deleteVertices G {v}).Connected)
    (f : S.rotation.Face) :
    Function.Injective
      (fun d : S.rotation.BoundaryDart f => d.1.fst) := by
  intro p q hv
  by_contra hpq
  have hconn :
      PreconnectedOnSupport
        (splitVertexGraph S.rotation p.1 q.1 hv) :=
    splitVertexGraph_preconnected_of_delete_connected
      S.rotation p.1 q.1 hv
      (hdel p.1.fst)
  exact no_repeated_face_vertex_of_split_preconnected
    S f p q hpq hv hconn

/-- Facial boundaries are simple cycles under
    single-vertex-deletion connectivity. -/
theorem faceBoundaryWalk_isCycle_of_delete_singleton_connected
    (S : SphericalRotationSystem G)
    (hdel : ∀ v : V, (deleteVertices G {v}).Connected)
    (f : S.rotation.Face)
    (d : S.rotation.BoundaryDart f) :
    (faceBoundaryWalk S.rotation f d).IsCycle := faceBoundaryWalk_isCycle_of_firstEndpoint_injective
    S.rotation f d
    (firstEndpoint_injective_of_delete_singleton_connected
      S hdel f)
    (boundaryNext_order_ge_three S f)

/-- A facial chord is an edge joining two vertices of a face boundary,
without itself being a boundary edge. Keeping an oriented dart is useful
for expressing the two face incidences. -/
def IsFacialChord (R : RotationSystem G) (f : R.Face)
    (e : G.Dart) : Prop :=
  e.fst ∈ boundaryVertices R f ∧
  e.snd ∈ boundaryVertices R f ∧
  e.edge ∉ boundaryEdges R f

/-- Exact incidence characterization: an undirected edge is on the boundary
of a face iff at least one of its two directed orientations represents that
face. This uses only the quotient/dart interface, not Jordan separation. -/
theorem edge_mem_boundaryEdges_iff_faceOfDart
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G) (f : R.Face) (e : G.Dart) :
    e.edge ∈ boundaryEdges R f ↔
      R.faceOfDart e = f ∨ R.faceOfDart e.symm = f := by
  change (∃ q : R.BoundaryDart f, q.1.edge = e.edge) ↔ _
  constructor
  · rintro ⟨q, hqe⟩
    have hcase : q.1 = e ∨ q.1 = e.symm :=
      (SimpleGraph.dart_edge_eq_iff q.1 e).1 hqe
    rcases hcase with h | h
    · left
      simpa only [h] using q.2
    · right
      simpa only [h] using q.2
  · rintro (he | he)
    · exact ⟨⟨e, he⟩, rfl⟩
    · exact ⟨⟨e.symm, he⟩, SimpleGraph.Dart.edge_symm e⟩

/-- A directed edge in the face is necessarily traversed by its boundary walk. -/
theorem faceDart_edge_mem_boundaryWalk
    (R : RotationSystem G) (f : R.Face)
    (d : R.BoundaryDart f) (e : G.Dart)
    (he : R.faceOfDart e = f) :
    e.edge ∈ (faceBoundaryWalk R f d).edgeSet := by
  rw [faceBoundaryWalk_edgeSet_eq]
  exact ⟨⟨e, he⟩, rfl⟩

/-- Both sides of a facial chord belong to faces other than the chosen face.
This is a genuine face-incidence fact needed when setting up two bridges. -/
theorem facialChord_ne_boundaryFace
    (R : RotationSystem G) (f : R.Face)
    (d : R.BoundaryDart f) (e : G.Dart)
    (hc : IsFacialChord R f e) :
    R.faceOfDart e ≠ f ∧ R.faceOfDart e.symm ≠ f := by
  have hnot : e.edge ∉ (faceBoundaryWalk R f d).edgeSet := by
    rw [faceBoundaryWalk_edgeSet_eq]
    exact hc.2.2
  constructor
  · intro he
    exact hnot (faceDart_edge_mem_boundaryWalk R f d e he)
  · intro he
    have hmem := faceDart_edge_mem_boundaryWalk R f d e.symm he
    exact hnot (by
      simpa only [SimpleGraph.Dart.edge_symm] using hmem)

/-- Every vertex on a facial boundary has a unique outgoing dart of that
face in a three-connected spherical rotation system. -/
theorem existsUnique_boundaryDart_of_boundaryVertex
    (hG : ThreeVertexConnected G)
    (S : SphericalRotationSystem G)
    (f : S.rotation.Face) (v : V)
    (hv : v ∈ boundaryVertices S.rotation f) :
    ∃! d : S.rotation.BoundaryDart f, d.1.fst = v := by
  rcases hv with ⟨d, hd⟩
  refine ⟨d, hd, ?_⟩
  intro e he
  exact (firstEndpoint_injective_of_threeVertexConnected hG S f)
    (he.trans hd.symm)

/-- Three-vertex connectivity gives a simple path in the original graph avoiding the
two specified vertices. -/
theorem exists_host_path_avoiding_pair
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : ThreeVertexConnected G)
    (x y a b : V)
    (hax : a ≠ x) (hay : a ≠ y)
    (hbx : b ≠ x) (hby : b ≠ y) :
    ∃ w : G.Walk a b,
      w.IsPath ∧ x ∉ w.support ∧ y ∉ w.support := by
  classical

  let s : Finset V := {x, y}
  let D := deleteVertices G s

  have ha : a ∉ s := by
    simp only [s, Finset.mem_insert, Finset.mem_singleton]
    exact not_or.mpr ⟨hax, hay⟩

  have hb : b ∉ s := by
    simp only [s, Finset.mem_insert, Finset.mem_singleton]
    exact not_or.mpr ⟨hbx, hby⟩

  let aa : {z : V // z ∉ s} := ⟨a, ha⟩
  let bb : {z : V // z ∉ s} := ⟨b, hb⟩

  -- Three-vertex-connectivity keeps the graph connected after deleting x and y.
  obtain ⟨w, hw⟩ :=
    (hG.delete_pair x y).exists_isPath aa bb

  let i : D →g G :=
    { toFun := fun z => z.1
      map_rel' := by
        intro u v huv
        exact huv }

  let t : G.Walk a b := w.map i

  have hi :
      Function.Injective
        (fun z : {v : V // v ∉ s} => (z : V)) := by
    intro u v huv
    exact Subtype.ext huv

  refine ⟨t, ?_, ?_, ?_⟩
  · change (w.map i).IsPath
    apply (SimpleGraph.Walk.isPath_def _).2
    rw [SimpleGraph.Walk.support_map]
    change
      (List.map
        (fun z : {v : V // v ∉ s} => (z : V))
        w.support).Nodup
    exact hw.support_nodup.map hi

  · intro hx
    change x ∈ (w.map i).support at hx
    rw [SimpleGraph.Walk.support_map] at hx

    obtain ⟨z, hz, hzx⟩ := List.mem_map.mp hx

    have hval : (z : V) = x := hzx

    have hmem : (z : V) ∈ s := by
      rw [hval]
      simp [s]

    exact z.property hmem
  · intro hy
    change y ∈ (w.map i).support at hy
    rw [SimpleGraph.Walk.support_map] at hy

    obtain ⟨z, hz, hzy⟩ := List.mem_map.mp hy

    have hval : (z : V) = y := hzy

    have hmem : (z : V) ∈ s := by
      rw [hval]
      simp [s]

    exact z.property hmem

/-- Specialized form: for a chord of a facial boundary, any two other
vertices can be joined by a simple path avoiding both chord endpoints. -/
theorem facialChord_exists_avoiding_path
    (hG : ThreeVertexConnected G)
    (S : SphericalRotationSystem G)
    (f : S.rotation.Face)
    (e : G.Dart)
    (_hc : IsFacialChord S.rotation f e)
    (a b : V)
    (hax : a ≠ e.fst) (hay : a ≠ e.snd)
    (hbx : b ≠ e.fst) (hby : b ≠ e.snd) :
    ∃ w : G.Walk a b,
      w.IsPath ∧ e.fst ∉ w.support ∧ e.snd ∉ w.support := exists_host_path_avoiding_pair
    hG e.fst e.snd a b hax hay hbx hby

/-- A simple facial boundary is induced exactly when no ambient edge joining two
boundary vertices is absent from the boundary. -/
theorem faceBoundaryWalk_isInduced_iff_noFacialChords
    (hG : ThreeVertexConnected G)
    (S : SphericalRotationSystem G)
    (f : S.rotation.Face)
    (d : S.rotation.BoundaryDart f) :
    IsInducedCycleWalk G (faceBoundaryWalk S.rotation f d) ↔
      ∀ e : G.Dart, ¬ IsFacialChord S.rotation f e := by
  let w := faceBoundaryWalk S.rotation f d
  have hsupport :
      ∀ z : V, z ∈ w.support ↔
        z ∈ boundaryVertices S.rotation f := by
    intro z
    change z ∈ {v : V | v ∈ w.support} ↔
      z ∈ boundaryVertices S.rotation f
    exact Set.ext_iff.mp (faceBoundaryWalk_support_eq S.rotation f d) z
  constructor
  · intro hind e he
    have hstart : e.fst ∈ w.support :=
      (hsupport e.fst).2 he.1
    have hend : e.snd ∈ w.support :=
      (hsupport e.snd).2 he.2.1
    have hedge : e.edge ∈ w.edgeSet :=
      hind.2 e.fst e.snd hstart hend e.adj
    have hboundary : e.edge ∈ boundaryEdges S.rotation f := by
      rw [← faceBoundaryWalk_edgeSet_eq S.rotation f d]
      exact hedge
    exact he.2.2 hboundary
  · intro hno
    constructor
    · exact faceBoundaryWalk_isCycle_of_threeVertexConnected hG S f d
    · intro x y hx hy hxy
      by_contra hnot
      let e : G.Dart := ⟨(x, y), hxy⟩
      have hc : IsFacialChord S.rotation f e := by
        refine ⟨(hsupport x).1 hx, (hsupport y).1 hy, ?_⟩
        intro he
        have hwalk : e.edge ∈ w.edgeSet := by
          rw [faceBoundaryWalk_edgeSet_eq]
          exact he
        exact hnot hwalk
      exact hno e hc

/-- A walk between adjacent vertices which omits that particular edge
must traverse at least two edges. -/
theorem walk_length_ge_two_of_edge_not_mem
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (e : G.Dart) (w : G.Walk e.fst e.snd)
    (hn : e.edge ∉ w.edges) :
    2 ≤ w.length := by
  by_contra h
  have hshort : w.length ≤ 1 := by
    omega

  have hne : e.fst ≠ e.snd := e.snd_ne_fst.symm

  obtain ⟨z, hz, q, hw⟩ :=
    SimpleGraph.Walk.exists_eq_cons_of_ne hne w

  have hq0 : q.length = 0 := by
    rw [hw, SimpleGraph.Walk.length_cons] at hshort
    omega

  have hze : z = e.snd :=
    SimpleGraph.Walk.eq_of_length_eq_zero hq0

  subst z

  apply hn
  rw [hw]
  simp only [SimpleGraph.Walk.edges_cons, List.mem_cons]
  left
  rfl

/-- A facial chord determines two oriented boundary arcs. Each has length at least
two and avoids the chord edge. -/
theorem facialChord_two_long_boundary_arcs
    (hG : ThreeVertexConnected G)
    (S : SphericalRotationSystem G)
    (f : S.rotation.Face)
    (d : S.rotation.BoundaryDart f)
    (e : G.Dart)
    (hc : IsFacialChord S.rotation f e) :
    ∃ (P : G.Walk e.fst e.snd) (Q : G.Walk e.snd e.fst),
      P.IsPath ∧ Q.IsPath ∧
      e.edge ∉ P.edges ∧ e.edge ∉ Q.edges ∧
      2 ≤ P.length ∧ 2 ≤ Q.length := by
  classical
  let C := faceBoundaryWalk S.rotation f d
  have hC : C.IsCycle :=
    faceBoundaryWalk_isCycle_of_threeVertexConnected hG S f d

  have hx : e.fst ∈ C.support := ((Set.ext_iff.mp
      (faceBoundaryWalk_support_eq S.rotation f d)) e.fst).2 hc.1
  have hy : e.snd ∈ C.support := ((Set.ext_iff.mp
      (faceBoundaryWalk_support_eq S.rotation f d)) e.snd).2 hc.2.1

  let Cx : G.Walk e.fst e.fst := C.rotate e.fst hx
  let Cy : G.Walk e.snd e.snd := C.rotate e.snd hy
  have hCx : Cx.IsCycle := hC.rotate hx
  have hCy : Cy.IsCycle := hC.rotate hy
  have hyCx : e.snd ∈ Cx.support :=
    (SimpleGraph.Walk.mem_support_rotate_iff C e.fst hx).2 hy
  have hxCy : e.fst ∈ Cy.support :=
    (SimpleGraph.Walk.mem_support_rotate_iff C e.snd hy).2 hx

  let P : G.Walk e.fst e.snd := Cx.takeUntil e.snd hyCx
  let Q : G.Walk e.snd e.fst := Cy.takeUntil e.fst hxCy
  have hP : P.IsPath := hCx.isPath_takeUntil hyCx
  have hQ : Q.IsPath := hCy.isPath_takeUntil hxCy

  have hnotC : e.edge ∉ C.edges := by
    intro he
    apply hc.2.2
    have hm : e.edge ∈ (faceBoundaryWalk S.rotation f d).edgeSet := he
    rw [faceBoundaryWalk_edgeSet_eq S.rotation f d] at hm
    exact hm

  have hnotCx : e.edge ∉ Cx.edges := by
    intro he
    exact hnotC
      ((SimpleGraph.Walk.rotate_edges C e.fst hx).mem_iff.mp he)
  have hnotCy : e.edge ∉ Cy.edges := by
    intro he
    exact hnotC
      ((SimpleGraph.Walk.rotate_edges C e.snd hy).mem_iff.mp he)

  have hnotP : e.edge ∉ P.edges := by
    intro he
    exact hnotCx
      (SimpleGraph.Walk.edges_takeUntil_subset Cx hyCx he)
  have hnotQ : e.edge ∉ Q.edges := by
    intro he
    exact hnotCy
      (SimpleGraph.Walk.edges_takeUntil_subset Cy hxCy he)

  have hlongP : 2 ≤ P.length :=
    walk_length_ge_two_of_edge_not_mem e P hnotP
  have hlongQ : 2 ≤ Q.length := by
    apply walk_length_ge_two_of_edge_not_mem e.symm Q
    simpa only [SimpleGraph.Dart.edge_symm] using hnotQ
  exact ⟨P, Q, hP, hQ, hnotP, hnotQ, hlongP, hlongQ⟩

/-- Splitting a simple cycle at a second vertex gives two simple paths.
Their support tails are disjoint, which expresses disjoint interiors while
allowing the two common endpoints of the original cycle. -/
theorem cycle_split_into_disjoint_paths
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {x y : V} (C : G.Walk x x)
    (hC : C.IsCycle) (hxy : x ≠ y)
    (hy : y ∈ C.support) :
    ∃ (P : G.Walk x y) (Q : G.Walk y x),
      P.append Q = C ∧ P.IsPath ∧ Q.IsPath ∧
      P.support.tail.Disjoint Q.support.tail := by
  classical
  let P : G.Walk x y := C.takeUntil y hy
  let Q : G.Walk y x := C.dropUntil y hy
  have hPQ : P.append Q = C :=
    SimpleGraph.Walk.take_spec C hy
  have hP : P.IsPath := hC.isPath_takeUntil hy
  have hnodup :
      (P.support.tail ++ Q.support.tail).Nodup := by
    rw [← SimpleGraph.Walk.tail_support_append P Q]
    rw [hPQ]
    exact hC.support_nodup
  have hdis : P.support.tail.Disjoint Q.support.tail :=
    List.disjoint_of_nodup_append hnodup
  have hyP : y ∈ P.support.tail :=
    SimpleGraph.Walk.end_mem_tail_support_of_ne hxy P
  have hyNotQ : y ∉ Q.support.tail := by
    intro hyQ
    exact hdis hyP hyQ
  have hqTail : Q.support.tail.Nodup :=
    List.Nodup.of_append_right hnodup
  have hqSupport : Q.support.Nodup := by
    rw [← SimpleGraph.Walk.cons_tail_support Q]
    exact List.nodup_cons.mpr ⟨hyNotQ, hqTail⟩
  have hQ : Q.IsPath :=
    (SimpleGraph.Walk.isPath_def Q).2 hqSupport
  exact ⟨P, Q, hPQ, hP, hQ, hdis⟩

/-- Every simple path of length at least two has a genuine internal vertex. -/
theorem path_internal_vertex_of_length_ge_two
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : V} (p : G.Walk a b)
    (hp : p.IsPath) (hl : 2 ≤ p.length) :
    ∃ z : V, z ∈ p.support ∧ z ≠ a ∧ z ≠ b := by
  have hle : 1 ≤ p.length := by
    omega

  refine ⟨p.getVert 1, ?_, ?_, ?_⟩
  ·
    exact SimpleGraph.Walk.getVert_mem_support p 1
  ·
    intro h
    have hindex : (1 : ℕ) = 0 :=
      (hp.getVert_eq_start_iff hle).mp h
    omega

  ·
    intro h
    have hindex : (1 : ℕ) = p.length :=
      (hp.getVert_eq_end_iff hle).mp h
    omega
/-- The two arcs have disjoint support tails and lie on the facial boundary. -/
theorem facialChord_two_disjoint_long_arcs
    (hG : ThreeVertexConnected G)
    (S : SphericalRotationSystem G)
    (f : S.rotation.Face)
    (d : S.rotation.BoundaryDart f)
    (e : G.Dart)
    (hc : IsFacialChord S.rotation f e) :
    ∃ (P : G.Walk e.fst e.snd) (Q : G.Walk e.snd e.fst),
      P.IsPath ∧ Q.IsPath ∧
      P.support.tail.Disjoint Q.support.tail ∧
      (∀ z : V, z ∈ P.support → z ∈ boundaryVertices S.rotation f) ∧
      (∀ z : V, z ∈ Q.support → z ∈ boundaryVertices S.rotation f) ∧
      e.edge ∉ P.edges ∧ e.edge ∉ Q.edges ∧
      2 ≤ P.length ∧ 2 ≤ Q.length := by
  classical
  let C := faceBoundaryWalk S.rotation f d
  have hC : C.IsCycle :=
    faceBoundaryWalk_isCycle_of_threeVertexConnected hG S f d
  have hx : e.fst ∈ C.support :=
    ((Set.ext_iff.mp
      (faceBoundaryWalk_support_eq S.rotation f d)) e.fst).2 hc.1
  have hy : e.snd ∈ C.support :=
    ((Set.ext_iff.mp
      (faceBoundaryWalk_support_eq S.rotation f d)) e.snd).2 hc.2.1
  let Cx : G.Walk e.fst e.fst := C.rotate e.fst hx
  have hCx : Cx.IsCycle := hC.rotate hx
  have hyCx : e.snd ∈ Cx.support :=
    (SimpleGraph.Walk.mem_support_rotate_iff C e.fst hx).2 hy
  have hxy : e.fst ≠ e.snd := e.snd_ne_fst.symm
  obtain ⟨P, Q, hPQ, hP, hQ, hdis⟩ :=
    cycle_split_into_disjoint_paths Cx hCx hxy hyCx
  have hnotC : e.edge ∉ C.edges := by
    intro he
    apply hc.2.2
    have hm : e.edge ∈ (faceBoundaryWalk S.rotation f d).edgeSet := he
    rw [faceBoundaryWalk_edgeSet_eq S.rotation f d] at hm
    exact hm
  have hnotCx : e.edge ∉ Cx.edges := by
    intro he
    exact hnotC
      ((SimpleGraph.Walk.rotate_edges C e.fst hx).mem_iff.mp he)
  have hnotP : e.edge ∉ P.edges := by
    intro he
    have h : e.edge ∈ (P.append Q).edges := by
      rw [SimpleGraph.Walk.edges_append]
      exact List.mem_append.mpr (Or.inl he)
    rw [hPQ] at h
    exact hnotCx h
  have hnotQ : e.edge ∉ Q.edges := by
    intro he
    have h : e.edge ∈ (P.append Q).edges := by
      rw [SimpleGraph.Walk.edges_append]
      exact List.mem_append.mpr (Or.inr he)
    rw [hPQ] at h
    exact hnotCx h
  have hPbound : ∀ z : V, z ∈ P.support →
      z ∈ boundaryVertices S.rotation f := by
    intro z hz
    have hzCx : z ∈ Cx.support := by
      rw [← hPQ]
      exact (SimpleGraph.Walk.mem_support_append_iff P Q).2 (Or.inl hz)
    have hzC : z ∈ C.support :=
      (SimpleGraph.Walk.mem_support_rotate_iff C e.fst hx).1 hzCx
    exact ((Set.ext_iff.mp
      (faceBoundaryWalk_support_eq S.rotation f d)) z).1 hzC
  have hQbound : ∀ z : V, z ∈ Q.support →
      z ∈ boundaryVertices S.rotation f := by
    intro z hz
    have hzCx : z ∈ Cx.support := by
      rw [← hPQ]
      exact (SimpleGraph.Walk.mem_support_append_iff P Q).2 (Or.inr hz)
    have hzC : z ∈ C.support :=
      (SimpleGraph.Walk.mem_support_rotate_iff C e.fst hx).1 hzCx
    exact ((Set.ext_iff.mp
      (faceBoundaryWalk_support_eq S.rotation f d)) z).1 hzC
  have hlongP : 2 ≤ P.length :=
    walk_length_ge_two_of_edge_not_mem e P hnotP
  have hlongQ : 2 ≤ Q.length := by
    apply walk_length_ge_two_of_edge_not_mem e.symm Q
    simpa only [SimpleGraph.Dart.edge_symm] using hnotQ
  exact ⟨P, Q, hP, hQ, hdis, hPbound, hQbound,
    hnotP, hnotQ, hlongP, hlongQ⟩

/-- A chord yields two *distinct* facial-boundary vertices on opposite
arcs, joined by a simple host path avoiding both chord endpoints.
This is the complete graph-theoretic configuration preceding the
rotation-system separation argument. -/
theorem facialChord_distinct_sides_with_avoiding_path
    (hG : ThreeVertexConnected G)
    (S : SphericalRotationSystem G)
    (f : S.rotation.Face)
    (d : S.rotation.BoundaryDart f)
    (e : G.Dart)
    (hc : IsFacialChord S.rotation f e) :
    ∃ (a b : V),
      a ≠ b ∧
      a ∈ boundaryVertices S.rotation f ∧
      b ∈ boundaryVertices S.rotation f ∧
      a ≠ e.fst ∧ a ≠ e.snd ∧
      b ≠ e.fst ∧ b ≠ e.snd ∧
      ∃ W : G.Walk a b,
        W.IsPath ∧ e.fst ∉ W.support ∧ e.snd ∉ W.support := by
  obtain ⟨P, Q, hP, hQ, hdis, hPb, hQb,
      _hnotP, _hnotQ, hlenP, hlenQ⟩ :=
    facialChord_two_disjoint_long_arcs hG S f d e hc
  obtain ⟨a, ha, hax, hay⟩ :=
    path_internal_vertex_of_length_ge_two P hP hlenP
  obtain ⟨b, hb, hby, hbx⟩ :=
    path_internal_vertex_of_length_ge_two Q hQ hlenQ
  have haTail : a ∈ P.support.tail := by
    rcases (SimpleGraph.Walk.mem_support_iff P).1 ha with heq | htail
    · exact (hax heq).elim
    · exact htail
  have hbTail : b ∈ Q.support.tail := by
    rcases (SimpleGraph.Walk.mem_support_iff Q).1 hb with heq | htail
    · exact (hby heq).elim
    · exact htail
  have hab : a ≠ b := by
    intro heq
    apply hdis haTail
    simpa only [heq] using hbTail
  obtain ⟨W, hW, hWx, hWy⟩ :=
    facialChord_exists_avoiding_path hG S f e hc
      a b hax hay hbx hby
  exact ⟨a, b, hab, hPb a ha, hQb b hb,
    hax, hay, hbx, hby, W, hW, hWx, hWy⟩

theorem facialChord_boundary_partition
    (hG : ThreeVertexConnected G)
    (S : SphericalRotationSystem G)
    (f : S.rotation.Face)
    (d : S.rotation.BoundaryDart f)
    (e : G.Dart)
    (hc : IsFacialChord S.rotation f e) :
    ∃ (P : G.Walk e.fst e.snd)
      (Q : G.Walk e.snd e.fst),
      P.IsPath ∧ Q.IsPath ∧
      P.support.tail.Disjoint Q.support.tail ∧
      ∀ z : V, z ≠ e.fst → z ≠ e.snd →
        (z ∈ boundaryVertices S.rotation f ↔
          z ∈ P.support.tail ∨
          z ∈ Q.support.tail) := by
  classical

  let C := faceBoundaryWalk S.rotation f d

  have hC : C.IsCycle :=
    faceBoundaryWalk_isCycle_of_threeVertexConnected hG S f d

  have hx : e.fst ∈ C.support :=
    ((Set.ext_iff.mp
      (faceBoundaryWalk_support_eq S.rotation f d))
      e.fst).2 hc.1

  have hy : e.snd ∈ C.support :=
    ((Set.ext_iff.mp
      (faceBoundaryWalk_support_eq S.rotation f d))
      e.snd).2 hc.2.1

  let Cx : G.Walk e.fst e.fst := C.rotate e.fst hx

  have hCx : Cx.IsCycle := hC.rotate hx

  have hyCx : e.snd ∈ Cx.support :=
    (SimpleGraph.Walk.mem_support_rotate_iff
      C e.fst hx).2 hy

  have hxy : e.fst ≠ e.snd :=
    e.snd_ne_fst.symm

  obtain ⟨P, Q, hPQ, hP, hQ, hdis⟩ :=
    cycle_split_into_disjoint_paths Cx hCx hxy hyCx

  have hcover :
      ∀ z : V,
        z ∈ boundaryVertices S.rotation f ↔
          z ∈ P.support ∨ z ∈ Q.support := by
    intro z
    calc
      z ∈ boundaryVertices S.rotation f ↔
          z ∈ C.support :=
        ((Set.ext_iff.mp
          (faceBoundaryWalk_support_eq S.rotation f d))
          z).symm
      _ ↔ z ∈ Cx.support :=
        (SimpleGraph.Walk.mem_support_rotate_iff
          C e.fst hx).symm
      _ ↔ z ∈ P.support ∨ z ∈ Q.support := by
        rw [← hPQ]
        exact SimpleGraph.Walk.mem_support_append_iff P Q

  have htP :
      ∀ z : V, z ≠ e.fst →
        (z ∈ P.support ↔ z ∈ P.support.tail) := by
    intro z hz
    constructor
    · intro hzP
      rcases (SimpleGraph.Walk.mem_support_iff P).1 hzP with
        heq | htail
      · exact (hz heq).elim
      · exact htail
    · intro htail
      exact (SimpleGraph.Walk.mem_support_iff P).2
        (Or.inr htail)

  have htQ :
      ∀ z : V, z ≠ e.snd →
        (z ∈ Q.support ↔ z ∈ Q.support.tail) := by
    intro z hz
    constructor
    · intro hzQ
      rcases (SimpleGraph.Walk.mem_support_iff Q).1 hzQ with
        heq | htail
      · exact (hz heq).elim
      · exact htail
    · intro htail
      exact (SimpleGraph.Walk.mem_support_iff Q).2
        (Or.inr htail)

  refine ⟨P, Q, hP, hQ, hdis, ?_⟩

  intro z hzx hzy
  rw [hcover z, htP z hzx, htQ z hzy]

/-- Among all paths starting in A and ending in B that avoid F, choose a
shortest one. Its internal vertices lie in neither A nor B. -/
theorem exists_shortest_crossing_path
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (A B F : Set V) (a b : V)
    (ha : a ∈ A) (hb : b ∈ B)
    (W : G.Walk a b) (hW : W.IsPath)
    (hWF : ∀ z : V, z ∈ W.support → z ∉ F) :
    ∃ (u v : V) (T : G.Walk u v),
      u ∈ A ∧ v ∈ B ∧ T.IsPath ∧
      (∀ z : V, z ∈ T.support → z ∉ F) ∧
      (∀ z : V, z ∈ T.support → z ≠ u → z ≠ v →
        z ∉ A ∧ z ∉ B) := by
  classical
  let admissible : ℕ → Prop := fun n =>
    ∃ (u v : V) (T : G.Walk u v),
      u ∈ A ∧ v ∈ B ∧ T.IsPath ∧
      (∀ z : V, z ∈ T.support → z ∉ F) ∧
      T.length = n

  have hex : ∃ n : ℕ, admissible n :=
    ⟨W.length, a, b, W, ha, hb, hW, hWF, rfl⟩

  obtain ⟨u, v, T, hu, hv, hT, hTF, hlen⟩ :
      admissible (Nat.find hex) := Nat.find_spec hex

  refine ⟨u, v, T, hu, hv, hT, hTF, ?_⟩
  intro z hz hzu hzv

  have hsplit :
      (T.takeUntil z hz).length +
        (T.dropUntil z hz).length = T.length := by
    have h :=
      congrArg
        (fun q : G.Walk u v => q.length)
        (SimpleGraph.Walk.take_spec T hz)
    simpa only [SimpleGraph.Walk.length_append] using h

  constructor
  · -- If z belongs to A, the suffix gives a shorter admissible path.
    intro hzA

    have hFdrop :
        ∀ t : V,
          t ∈ (T.dropUntil z hz).support → t ∉ F := by
      intro t ht
      exact hTF t
        (SimpleGraph.Walk.support_dropUntil_subset T hz ht)

    have hshort :
        admissible (T.dropUntil z hz).length :=
      ⟨z, v, T.dropUntil z hz, hzA, hv,
        hT.dropUntil hz, hFdrop, rfl⟩

    have hmin :
        Nat.find hex ≤ (T.dropUntil z hz).length :=
      Nat.find_min' hex hshort

    have hpos :
        0 < (T.takeUntil z hz).length := by
      by_contra hn
      have hzero :
          (T.takeUntil z hz).length = 0 := by
        omega
      have huz : u = z :=
        SimpleGraph.Walk.eq_of_length_eq_zero hzero
      exact hzu huz.symm

    have hlt :
        (T.dropUntil z hz).length < T.length := by
      omega

    omega

  · -- If z belongs to B, the prefix gives a shorter admissible path.
    intro hzB

    have hFtake :
        ∀ t : V,
          t ∈ (T.takeUntil z hz).support → t ∉ F := by
      intro t ht
      exact hTF t
        (SimpleGraph.Walk.support_takeUntil_subset T hz ht)

    have hshort :
        admissible (T.takeUntil z hz).length :=
      ⟨u, z, T.takeUntil z hz, hu, hzB,
        hT.takeUntil hz, hFtake, rfl⟩

    have hmin :
        Nat.find hex ≤ (T.takeUntil z hz).length :=
      Nat.find_min' hex hshort

    have hpos :
        0 < (T.dropUntil z hz).length := by
      by_contra hn
      have hzero :
          (T.dropUntil z hz).length = 0 := by
        omega
      have hzv' : z = v :=
        SimpleGraph.Walk.eq_of_length_eq_zero hzero
      exact hzv hzv'

    have hlt :
        (T.takeUntil z hz).length < T.length := by
      omega

    omega

/-- Each of the two arcs in the boundary partition has an internal vertex. -/
theorem facialChord_long_arc_partition
    (hG : ThreeVertexConnected G)
    (S : SphericalRotationSystem G)
    (f : S.rotation.Face)
    (d : S.rotation.BoundaryDart f)
    (e : G.Dart)
    (hc : IsFacialChord S.rotation f e) :
    ∃ (P : G.Walk e.fst e.snd) (Q : G.Walk e.snd e.fst),
      P.IsPath ∧ Q.IsPath ∧
      P.support.tail.Disjoint Q.support.tail ∧
      2 ≤ P.length ∧ 2 ≤ Q.length ∧
      (∀ z : V, z ≠ e.fst → z ≠ e.snd →
        (z ∈ boundaryVertices S.rotation f ↔
          z ∈ P.support.tail ∨ z ∈ Q.support.tail)) := by
  classical
  let C := faceBoundaryWalk S.rotation f d
  have hC : C.IsCycle :=
    faceBoundaryWalk_isCycle_of_threeVertexConnected hG S f d
  have hx : e.fst ∈ C.support :=
    ((Set.ext_iff.mp
      (faceBoundaryWalk_support_eq S.rotation f d)) e.fst).2 hc.1
  have hy : e.snd ∈ C.support :=
    ((Set.ext_iff.mp
      (faceBoundaryWalk_support_eq S.rotation f d)) e.snd).2 hc.2.1
  let Cx : G.Walk e.fst e.fst := C.rotate e.fst hx
  have hCx : Cx.IsCycle := hC.rotate hx
  have hyCx : e.snd ∈ Cx.support :=
    (SimpleGraph.Walk.mem_support_rotate_iff C e.fst hx).2 hy
  have hxy : e.fst ≠ e.snd := e.snd_ne_fst.symm
  obtain ⟨P, Q, hPQ, hP, hQ, hdis⟩ :=
    cycle_split_into_disjoint_paths Cx hCx hxy hyCx
  have hnotC : e.edge ∉ C.edges := by
    intro he
    apply hc.2.2
    have hm : e.edge ∈ (faceBoundaryWalk S.rotation f d).edgeSet := he
    rw [faceBoundaryWalk_edgeSet_eq S.rotation f d] at hm
    exact hm
  have hnotCx : e.edge ∉ Cx.edges := by
    intro he
    exact hnotC
      ((SimpleGraph.Walk.rotate_edges C e.fst hx).mem_iff.mp he)
  have hnotP : e.edge ∉ P.edges := by
    intro he
    have h : e.edge ∈ (P.append Q).edges := by
      rw [SimpleGraph.Walk.edges_append]
      exact List.mem_append.mpr (Or.inl he)
    rw [hPQ] at h
    exact hnotCx h
  have hnotQ : e.edge ∉ Q.edges := by
    intro he
    have h : e.edge ∈ (P.append Q).edges := by
      rw [SimpleGraph.Walk.edges_append]
      exact List.mem_append.mpr (Or.inr he)
    rw [hPQ] at h
    exact hnotCx h
  have hlongP : 2 ≤ P.length :=
    walk_length_ge_two_of_edge_not_mem e P hnotP
  have hlongQ : 2 ≤ Q.length := by
    apply walk_length_ge_two_of_edge_not_mem e.symm Q
    simpa only [SimpleGraph.Dart.edge_symm] using hnotQ
  have hcover :
      ∀ z : V,
        z ∈ boundaryVertices S.rotation f ↔
          z ∈ P.support ∨ z ∈ Q.support := by
    intro z
    calc
      z ∈ boundaryVertices S.rotation f ↔
          z ∈ C.support :=
        ((Set.ext_iff.mp
          (faceBoundaryWalk_support_eq S.rotation f d)) z).symm
      _ ↔ z ∈ Cx.support :=
        (SimpleGraph.Walk.mem_support_rotate_iff C e.fst hx).symm
      _ ↔ z ∈ P.support ∨ z ∈ Q.support := by
        rw [← hPQ]
        exact SimpleGraph.Walk.mem_support_append_iff P Q
  have htP :
      ∀ z : V, z ≠ e.fst →
        (z ∈ P.support ↔ z ∈ P.support.tail) := by
    intro z hz
    constructor
    · intro hzP
      rcases (SimpleGraph.Walk.mem_support_iff P).1 hzP with
        heq | htail
      · exact (hz heq).elim
      · exact htail
    · intro htail
      exact (SimpleGraph.Walk.mem_support_iff P).2
        (Or.inr htail)
  have htQ :
      ∀ z : V, z ≠ e.snd →
        (z ∈ Q.support ↔ z ∈ Q.support.tail) := by
    intro z hz
    constructor
    · intro hzQ
      rcases (SimpleGraph.Walk.mem_support_iff Q).1 hzQ with
        heq | htail
      · exact (hz heq).elim
      · exact htail
    · intro htail
      exact (SimpleGraph.Walk.mem_support_iff Q).2
        (Or.inr htail)
  refine ⟨P, Q, hP, hQ, hdis, hlongP, hlongQ, ?_⟩
  intro z hzx hzy
  rw [hcover z, htP z hzx, htQ z hzy]

/-- A chord gives a simple path between the two arcs with all internal vertices
outside the facial boundary. -/
theorem facialChord_boundary_clean_crossing_path
    (hG : ThreeVertexConnected G)
    (S : SphericalRotationSystem G)
    (f : S.rotation.Face)
    (d : S.rotation.BoundaryDart f)
    (e : G.Dart)
    (hc : IsFacialChord S.rotation f e) :
    ∃ (P : G.Walk e.fst e.snd) (Q : G.Walk e.snd e.fst)
      (u v : V) (T : G.Walk u v),
      P.IsPath ∧ Q.IsPath ∧
      P.support.tail.Disjoint Q.support.tail ∧
      u ∈ P.support.tail ∧ v ∈ Q.support.tail ∧
      u ≠ v ∧ T.IsPath ∧
      e.fst ∉ T.support ∧ e.snd ∉ T.support ∧
      (∀ z : V, z ∈ T.support → z ≠ u → z ≠ v →
        z ∉ boundaryVertices S.rotation f) := by
  classical
  obtain ⟨P, Q, hP, hQ, hdis, hlenP, hlenQ, hpart⟩ :=
    facialChord_long_arc_partition hG S f d e hc
  obtain ⟨a, ha, hax, hay⟩ :=
    path_internal_vertex_of_length_ge_two P hP hlenP
  obtain ⟨b, hb, hby, hbx⟩ :=
    path_internal_vertex_of_length_ge_two Q hQ hlenQ
  have haTail : a ∈ P.support.tail := by
    rcases (SimpleGraph.Walk.mem_support_iff P).1 ha with heq | htail
    · exact (hax heq).elim
    · exact htail
  have hbTail : b ∈ Q.support.tail := by
    rcases (SimpleGraph.Walk.mem_support_iff Q).1 hb with heq | htail
    · exact (hby heq).elim
    · exact htail
  obtain ⟨W, hW, hWx, hWy⟩ :=
    facialChord_exists_avoiding_path hG S f e hc
      a b hax hay hbx hby
  let A : Set V := {z | z ∈ P.support.tail}
  let B : Set V := {z | z ∈ Q.support.tail}
  let F : Set V := {e.fst, e.snd}
  have hWF : ∀ z : V, z ∈ W.support → z ∉ F := by
    intro z hz
    change z ∉ ({e.fst, e.snd} : Set V)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    constructor
    · intro he
      exact hWx (he ▸ hz)
    · intro he
      exact hWy (he ▸ hz)
  obtain ⟨u, v, T, hu, hv, hT, hTF, hinner⟩ :=
    exists_shortest_crossing_path A B F a b haTail hbTail W hW hWF
  have huv : u ≠ v := by
    intro he
    apply hdis hu
    simpa only [he] using hv
  have hTx : e.fst ∉ T.support := by
    intro hx
    exact hTF e.fst hx (by simp [F])
  have hTy : e.snd ∉ T.support := by
    intro hy
    exact hTF e.snd hy (by simp [F])
  refine ⟨P, Q, u, v, T, hP, hQ, hdis, hu, hv,
    huv, hT, hTx, hTy, ?_⟩
  intro z hz hzu hzv hzb
  have hzxf : z ≠ e.fst := by
    intro he
    exact hTx (he ▸ hz)
  have hzyf : z ≠ e.snd := by
    intro he
    exact hTy (he ▸ hz)
  have hside : z ∈ P.support.tail ∨ z ∈ Q.support.tail :=
    (hpart z hzxf hzyf).1 hzb
  have hn : z ∉ P.support.tail ∧ z ∉ Q.support.tail :=
    hinner z hz hzu hzv
  exact hside.elim hn.1 hn.2

open scoped BigOperators

/-- A spherical map has an Euler degree budget: if one particular face has
    degree `d`, the remaining `F - 1` faces still contribute at least three
    darts each. This refines the usual inequality `3 F ≤ 2 E`. -/
theorem faceDegree_euler_surplus_bound
    (S : SphericalRotationSystem G)
    (f : S.rotation.Face) :
    3 * S.rotation.faceCard + S.rotation.faceDegree f ≤
      2 * G.edgeFinset.card + 3 := by
  classical
  let R := S.rotation
  have hthree : ∀ g : R.Face, 3 ≤ R.faceDegree g :=
    S.faceLengthAtLeastThree
  have hf : 3 ≤ R.faceDegree f := hthree f
  have hwise :
      ∀ g : R.Face,
        3 + (if g = f then R.faceDegree f - 3 else 0) ≤
          R.faceDegree g := by
    intro g
    by_cases hgf : g = f
    · subst g
      simp only [ite_true]
      omega
    · simp only [if_neg hgf, add_zero]
      exact hthree g
  have hsum :
      (∑ g : R.Face,
         (3 + if g = f then R.faceDegree f - 3 else 0)) ≤
        ∑ g : R.Face, R.faceDegree g := Finset.sum_le_sum (fun g _ => hwise g)
  have hweighted :
      (∑ g : R.Face,
        (3 + if g = f then R.faceDegree f - 3 else 0)) =
        3 * R.faceCard + (R.faceDegree f - 3) := by
    simp [Finset.sum_add_distrib, RotationSystem.faceCard,
      Nat.mul_comm]
  have htotal :
      (∑ g : R.Face, R.faceDegree g) =
        2 * G.edgeFinset.card :=
    R.sum_faceDegree_eq_twice_card_edges
  rw [hweighted, htotal] at hsum
  dsimp [R] at hsum hf
  omega

/-- An Euler-tight connected six-edge/four-vertex spherical embedding
    cannot have a facial boundary of length at least four.
    In particular, this is the facial-4-cycle obstruction for K₄. -/
theorem no_four_dart_face_of_four_vertices_six_edges
    (S : SphericalRotationSystem G)
    (hV : G.support.ncard = 4)
    (hE : G.edgeFinset.card = 6)
    (f : S.rotation.Face) :
    S.rotation.faceDegree f = 3 := by
  have hEuler := S.euler_edgeFinset
  have hF : S.rotation.faceCard = 4 := by
    omega
  have hThree := S.faceLengthAtLeastThree f
  have hUpper := faceDegree_euler_surplus_bound S f
  omega

/-- A spherical rotation with four active vertices and six edges has no four-dart
face. -/
theorem no_facial_quadrilateral_of_four_vertices_six_edges
    (S : SphericalRotationSystem G)
    (hV : G.support.ncard = 4)
    (hE : G.edgeFinset.card = 6)
    (f : S.rotation.Face)
    (hFace : 4 ≤ S.rotation.faceDegree f) : False := by
  have hdeg :=
    no_four_dart_face_of_four_vertices_six_edges S hV hE f
  omega

/-- Deleting an edge whose two darts lie outside a chosen face does not
change the face-permutation successor of any dart of that face.
This is the local invariance needed to transport the selected face through
a sequence of off-boundary edge deletions. -/
theorem facePermDeleteEdge_agrees_on_untouched_face
    (R : RotationSystem G) (f : R.Face)
    (ed : G.edgeSet)
    (hdis :
      R.faceOfDart (SimpleGraph.dartOfEdge G ed) ≠ f ∧
      R.faceOfDart (SimpleGraph.dartOfEdge G ed).symm ≠ f)
    (q : R.BoundaryDart f) :
    ∃ (hq :
        q.1 ≠ SimpleGraph.dartOfEdge G ed ∧
        q.1 ≠ (SimpleGraph.dartOfEdge G ed).symm),
      (R.facePermDeleteEdge ed ⟨q.1, hq⟩ : G.Dart) =
        R.facePerm q.1 := by
  classical
  let a : G.Dart := SimpleGraph.dartOfEdge G ed
  let b : G.Dart := a.symm

  have hqa : q.1 ≠ a := by
    intro h
    have h' : R.faceOfDart a = f := by
      simpa only [h] using q.2
    exact hdis.1 h'
  have hqb : q.1 ≠ b := by
    intro h
    have h' : R.faceOfDart b = f := by
      simpa only [h] using q.2
    exact hdis.2 h'

  have hqsa : q.1.symm ≠ a := by
    intro h
    apply hqb
    have h' := congrArg (fun d : G.Dart => d.symm) h
    simpa only [SimpleGraph.Dart.symm_symm] using h'
  have hqsb : q.1.symm ≠ b := by
    intro h
    apply hqa
    have h' := congrArg (fun d : G.Dart => d.symm) h
    simpa only [SimpleGraph.Dart.symm_symm] using h'

  have hface : R.faceOfDart (R.facePerm q.1) = f :=
    (RotationSystem.faceOfDart_facePerm R q.1).trans q.2
  have hrot : R.rotation q.1.symm = R.facePerm q.1 :=
    (RotationSystem.facePerm_apply R q.1).symm

  have hrota : R.rotation q.1.symm ≠ a := by
    intro h
    apply hdis.1
    calc
      R.faceOfDart a = R.faceOfDart (R.rotation q.1.symm) :=
        congrArg R.faceOfDart h.symm
      _ = f := by rw [hrot]; exact hface
  have hrotb : R.rotation q.1.symm ≠ b := by
    intro h
    apply hdis.2
    calc
      R.faceOfDart b = R.faceOfDart (R.rotation q.1.symm) :=
        congrArg R.faceOfDart h.symm
      _ = f := by rw [hrot]; exact hface

  have hfirst :
      Equiv.Perm.erasePoint R.rotation a q.1.symm =
        R.rotation q.1.symm :=
    Equiv.Perm.erasePoint_apply_of_ne R.rotation hqsa hrota

  have hsecond :
      (Equiv.Perm.erasePoint
         (Equiv.Perm.erasePoint R.rotation a) b) q.1.symm =
        R.rotation q.1.symm := by
    have hh :
        (Equiv.Perm.erasePoint R.rotation a) q.1.symm ≠ b := by
      rw [hfirst]
      exact hrotb
    rw [Equiv.Perm.erasePoint_apply_of_ne
      (Equiv.Perm.erasePoint R.rotation a) hqsb hh]
    exact hfirst

  refine ⟨⟨hqa, hqb⟩, ?_⟩
  rw [RotationSystem.coe_facePermDeleteEdge]
  change Equiv.Perm.erasePair R.rotation a b q.1.symm =
    R.facePerm q.1
  exact hsecond.trans hrot

/-! The two boundary arcs concatenate to the rotated facial cycle. The crossing path meets each arc at one endpoint. -/

theorem facialChord_ordered_long_arc_partition
    (hG : ThreeVertexConnected G)
    (S : SphericalRotationSystem G)
    (f : S.rotation.Face)
    (d : S.rotation.BoundaryDart f)
    (e : G.Dart)
    (hc : IsFacialChord S.rotation f e) :
    ∃ (hx : e.fst ∈ (faceBoundaryWalk S.rotation f d).support)
      (P : G.Walk e.fst e.snd) (Q : G.Walk e.snd e.fst),
      P.append Q = (faceBoundaryWalk S.rotation f d).rotate e.fst hx ∧
      P.IsPath ∧ Q.IsPath ∧
      P.support.tail.Disjoint Q.support.tail ∧
      2 ≤ P.length ∧ 2 ≤ Q.length ∧
      (∀ z : V, z ≠ e.fst → z ≠ e.snd →
        (z ∈ boundaryVertices S.rotation f ↔
          z ∈ P.support.tail ∨ z ∈ Q.support.tail)) := by
  classical
  let C := faceBoundaryWalk S.rotation f d
  have hC : C.IsCycle :=
    faceBoundaryWalk_isCycle_of_threeVertexConnected hG S f d
  have hx : e.fst ∈ C.support :=
    ((Set.ext_iff.mp
      (faceBoundaryWalk_support_eq S.rotation f d)) e.fst).2 hc.1
  have hy : e.snd ∈ C.support :=
    ((Set.ext_iff.mp
      (faceBoundaryWalk_support_eq S.rotation f d)) e.snd).2 hc.2.1
  let Cx : G.Walk e.fst e.fst := C.rotate e.fst hx
  have hCx : Cx.IsCycle := hC.rotate hx
  have hyCx : e.snd ∈ Cx.support :=
    (SimpleGraph.Walk.mem_support_rotate_iff C e.fst hx).2 hy
  have hxy : e.fst ≠ e.snd := e.snd_ne_fst.symm
  obtain ⟨P, Q, hPQ, hP, hQ, hdis⟩ :=
    cycle_split_into_disjoint_paths Cx hCx hxy hyCx
  have hnotC : e.edge ∉ C.edges := by
    intro he
    apply hc.2.2
    have hm : e.edge ∈ (faceBoundaryWalk S.rotation f d).edgeSet := he
    rw [faceBoundaryWalk_edgeSet_eq S.rotation f d] at hm
    exact hm
  have hnotCx : e.edge ∉ Cx.edges := by
    intro he
    exact hnotC
      ((SimpleGraph.Walk.rotate_edges C e.fst hx).mem_iff.mp he)
  have hnotP : e.edge ∉ P.edges := by
    intro he
    have h : e.edge ∈ (P.append Q).edges := by
      rw [SimpleGraph.Walk.edges_append]
      exact List.mem_append.mpr (Or.inl he)
    rw [hPQ] at h
    exact hnotCx h
  have hnotQ : e.edge ∉ Q.edges := by
    intro he
    have h : e.edge ∈ (P.append Q).edges := by
      rw [SimpleGraph.Walk.edges_append]
      exact List.mem_append.mpr (Or.inr he)
    rw [hPQ] at h
    exact hnotCx h
  have hlongP : 2 ≤ P.length :=
    walk_length_ge_two_of_edge_not_mem e P hnotP
  have hlongQ : 2 ≤ Q.length := by
    apply walk_length_ge_two_of_edge_not_mem e.symm Q
    simpa only [SimpleGraph.Dart.edge_symm] using hnotQ
  have hcover :
      ∀ z : V,
        z ∈ boundaryVertices S.rotation f ↔
          z ∈ P.support ∨ z ∈ Q.support := by
    intro z
    calc
      z ∈ boundaryVertices S.rotation f ↔
          z ∈ C.support :=
        ((Set.ext_iff.mp
          (faceBoundaryWalk_support_eq S.rotation f d)) z).symm
      _ ↔ z ∈ Cx.support :=
        (SimpleGraph.Walk.mem_support_rotate_iff C e.fst hx).symm
      _ ↔ z ∈ P.support ∨ z ∈ Q.support := by
        rw [← hPQ]
        exact SimpleGraph.Walk.mem_support_append_iff P Q
  have htP :
      ∀ z : V, z ≠ e.fst →
        (z ∈ P.support ↔ z ∈ P.support.tail) := by
    intro z hz
    constructor
    · intro hzP
      rcases (SimpleGraph.Walk.mem_support_iff P).1 hzP with
        heq | htail
      · exact (hz heq).elim
      · exact htail
    · intro htail
      exact (SimpleGraph.Walk.mem_support_iff P).2
        (Or.inr htail)
  have htQ :
      ∀ z : V, z ≠ e.snd →
        (z ∈ Q.support ↔ z ∈ Q.support.tail) := by
    intro z hz
    constructor
    · intro hzQ
      rcases (SimpleGraph.Walk.mem_support_iff Q).1 hzQ with
        heq | htail
      · exact (hz heq).elim
      · exact htail
    · intro htail
      exact (SimpleGraph.Walk.mem_support_iff Q).2
        (Or.inr htail)
  refine ⟨hx, P, Q, hPQ, hP, hQ, hdis, hlongP, hlongQ, ?_⟩
  intro z hzx hzy
  rw [hcover z, htP z hzx, htQ z hzy]

theorem facialChord_ordered_clean_crossing_path
    (hG : ThreeVertexConnected G)
    (S : SphericalRotationSystem G)
    (f : S.rotation.Face)
    (d : S.rotation.BoundaryDart f)
    (e : G.Dart)
    (hc : IsFacialChord S.rotation f e) :
    ∃ (hx : e.fst ∈ (faceBoundaryWalk S.rotation f d).support)
      (P : G.Walk e.fst e.snd) (Q : G.Walk e.snd e.fst)
      (u v : V) (T : G.Walk u v),
      P.append Q = (faceBoundaryWalk S.rotation f d).rotate e.fst hx ∧
      P.IsPath ∧ Q.IsPath ∧
      P.support.tail.Disjoint Q.support.tail ∧
      u ∈ P.support.tail ∧ v ∈ Q.support.tail ∧
      u ≠ v ∧ T.IsPath ∧
      e.fst ∉ T.support ∧ e.snd ∉ T.support ∧
      (∀ z : V, z ∈ T.support → z ≠ u → z ≠ v →
        z ∉ boundaryVertices S.rotation f) := by
  classical
  obtain ⟨hx, P, Q, hPQ, hP, hQ, hdis, hlenP, hlenQ, hpart⟩ :=
    facialChord_ordered_long_arc_partition hG S f d e hc
  obtain ⟨a, ha, hax, hay⟩ :=
    path_internal_vertex_of_length_ge_two P hP hlenP
  obtain ⟨b, hb, hby, hbx⟩ :=
    path_internal_vertex_of_length_ge_two Q hQ hlenQ
  have haTail : a ∈ P.support.tail := by
    rcases (SimpleGraph.Walk.mem_support_iff P).1 ha with heq | htail
    · exact (hax heq).elim
    · exact htail
  have hbTail : b ∈ Q.support.tail := by
    rcases (SimpleGraph.Walk.mem_support_iff Q).1 hb with heq | htail
    · exact (hby heq).elim
    · exact htail
  obtain ⟨W, hW, hWx, hWy⟩ :=
    facialChord_exists_avoiding_path hG S f e hc
      a b hax hay hbx hby
  let A : Set V := {z | z ∈ P.support.tail}
  let B : Set V := {z | z ∈ Q.support.tail}
  let F : Set V := {e.fst, e.snd}
  have hWF : ∀ z : V, z ∈ W.support → z ∉ F := by
    intro z hz
    change z ∉ ({e.fst, e.snd} : Set V)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    constructor
    · intro he
      exact hWx (he ▸ hz)
    · intro he
      exact hWy (he ▸ hz)
  obtain ⟨u, v, T, hu, hv, hT, hTF, hinner⟩ :=
    exists_shortest_crossing_path A B F a b haTail hbTail W hW hWF
  have huv : u ≠ v := by
    intro he
    apply hdis hu
    simpa only [he] using hv
  have hTx : e.fst ∉ T.support := by
    intro hx
    exact hTF e.fst hx (by simp [F])
  have hTy : e.snd ∉ T.support := by
    intro hy
    exact hTF e.snd hy (by simp [F])
  refine ⟨hx, P, Q, u, v, T, hPQ, hP, hQ, hdis, hu, hv,
    huv, hT, hTx, hTy, ?_⟩
  intro z hz hzu hzv hzb
  have hzxf : z ≠ e.fst := by
    intro he
    exact hTx (he ▸ hz)
  have hzyf : z ≠ e.snd := by
    intro he
    exact hTy (he ▸ hz)
  have hside : z ∈ P.support.tail ∨ z ∈ Q.support.tail :=
    (hpart z hzxf hzyf).1 hzb
  have hn : z ∉ P.support.tail ∧ z ∉ Q.support.tail :=
    hinner z hz hzu hzv
  exact hside.elim hn.1 hn.2

/-- A clean path from opposite facial arcs has precisely the prescribed
attachments to each arc.  The proof is entirely graph-theoretic: it uses
support tails, endpoint avoidance and no contact with the other face vertices. -/
theorem clean_crossing_meets_arcs_exactly
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G) (f : R.Face)
    {x y u v : V}
    (P : G.Walk x y) (Q : G.Walk y x) (T : G.Walk u v)
    (hdis : P.support.tail.Disjoint Q.support.tail)
    (hu : u ∈ P.support.tail) (hv : v ∈ Q.support.tail)
    (huv : u ≠ v)
    (hx : x ∉ T.support) (hy : y ∉ T.support)
    (hPb : ∀ z : V, z ∈ P.support → z ∈ boundaryVertices R f)
    (hQb : ∀ z : V, z ∈ Q.support → z ∈ boundaryVertices R f)
    (hinner : ∀ z : V, z ∈ T.support → z ≠ u → z ≠ v →
      z ∉ boundaryVertices R f) :
    ∀ z : V, z ∈ T.support →
      (z ∈ P.support ↔ z = u) ∧
      (z ∈ Q.support ↔ z = v) := by
  have hTu : u ∈ T.support :=
    (SimpleGraph.Walk.mem_support_iff T).2 (Or.inl rfl)
  have hTv : v ∈ T.support :=
    (SimpleGraph.Walk.mem_support_iff T).2
      (Or.inr (SimpleGraph.Walk.end_mem_tail_support_of_ne huv T))
  have hvnotP : v ∉ P.support := by
    intro hvP
    rcases (SimpleGraph.Walk.mem_support_iff P).1 hvP with h | h
    · exact hx (h ▸ hTv)
    · exact hdis h hv
  have hunotQ : u ∉ Q.support := by
    intro huQ
    rcases (SimpleGraph.Walk.mem_support_iff Q).1 huQ with h | h
    · exact hy (h ▸ hTu)
    · exact hdis hu h
  intro z hzT
  constructor
  · constructor
    · intro hzP
      by_cases hzu : z = u
      · exact hzu
      · by_cases hzv : z = v
        · exact False.elim (hvnotP (hzv ▸ hzP))
        · exact False.elim ((hinner z hzT hzu hzv) (hPb z hzP))
    · intro hzu
      subst z
      exact (SimpleGraph.Walk.mem_support_iff P).2 (Or.inr hu)
  · constructor
    · intro hzQ
      by_cases hzv : z = v
      · exact hzv
      · by_cases hzu : z = u
        · exact False.elim (hunotQ (hzu ▸ hzQ))
        · exact False.elim ((hinner z hzT hzu hzv) (hQb z hzQ))
    · intro hzv
      subst z
      exact (SimpleGraph.Walk.mem_support_iff Q).2 (Or.inr hv)

/-- The interlaced bridge meets the two boundary arcs at the specified attachments. -/
theorem facialChord_ordered_exact_crossing_path
    (hG : ThreeVertexConnected G)
    (S : SphericalRotationSystem G)
    (f : S.rotation.Face)
    (d : S.rotation.BoundaryDart f)
    (e : G.Dart)
    (hc : IsFacialChord S.rotation f e) :
    ∃ (hx : e.fst ∈ (faceBoundaryWalk S.rotation f d).support)
      (P : G.Walk e.fst e.snd) (Q : G.Walk e.snd e.fst)
      (u v : V) (T : G.Walk u v),
      P.append Q = (faceBoundaryWalk S.rotation f d).rotate e.fst hx ∧
      P.IsPath ∧ Q.IsPath ∧ T.IsPath ∧
      P.support.tail.Disjoint Q.support.tail ∧
      u ∈ P.support.tail ∧ v ∈ Q.support.tail ∧ u ≠ v ∧
      e.fst ∉ T.support ∧ e.snd ∉ T.support ∧
      u ≠ e.fst ∧ u ≠ e.snd ∧
      v ≠ e.fst ∧ v ≠ e.snd ∧
      (∀ z : V, z ∈ T.support →
        (z ∈ P.support ↔ z = u) ∧
        (z ∈ Q.support ↔ z = v)) := by
  classical
  obtain ⟨hx, P, Q, u, v, T, hPQ, hP, hQ,
      hdis, hu, hv, huv, hT, hTx, hTy, hinner⟩ :=
    facialChord_ordered_clean_crossing_path hG S f d e hc
  let C := faceBoundaryWalk S.rotation f d
  have hPb :
      ∀ z : V, z ∈ P.support →
        z ∈ boundaryVertices S.rotation f := by
    intro z hz
    have hzPQ : z ∈ (P.append Q).support :=
      (SimpleGraph.Walk.mem_support_append_iff P Q).2 (Or.inl hz)
    have hzCx : z ∈ (C.rotate e.fst hx).support := by
      rw [← hPQ]
      exact hzPQ
    have hzC : z ∈ C.support :=
      (SimpleGraph.Walk.mem_support_rotate_iff C e.fst hx).1 hzCx
    exact ((Set.ext_iff.mp
      (faceBoundaryWalk_support_eq S.rotation f d)) z).1 hzC
  have hQb :
      ∀ z : V, z ∈ Q.support →
        z ∈ boundaryVertices S.rotation f := by
    intro z hz
    have hzPQ : z ∈ (P.append Q).support :=
      (SimpleGraph.Walk.mem_support_append_iff P Q).2 (Or.inr hz)
    have hzCx : z ∈ (C.rotate e.fst hx).support := by
      rw [← hPQ]
      exact hzPQ
    have hzC : z ∈ C.support :=
      (SimpleGraph.Walk.mem_support_rotate_iff C e.fst hx).1 hzCx
    exact ((Set.ext_iff.mp
      (faceBoundaryWalk_support_eq S.rotation f d)) z).1 hzC
  have hTu : u ∈ T.support :=
    (SimpleGraph.Walk.mem_support_iff T).2 (Or.inl rfl)
  have hTv : v ∈ T.support :=
    (SimpleGraph.Walk.mem_support_iff T).2
      (Or.inr (SimpleGraph.Walk.end_mem_tail_support_of_ne huv T))
  have hux : u ≠ e.fst := by
    intro h
    exact hTx (h ▸ hTu)
  have huy : u ≠ e.snd := by
    intro h
    exact hTy (h ▸ hTu)
  have hvx : v ≠ e.fst := by
    intro h
    exact hTx (h ▸ hTv)
  have hvy : v ≠ e.snd := by
    intro h
    exact hTy (h ▸ hTv)
  refine ⟨hx, P, Q, u, v, T, hPQ, hP, hQ, hT,
    hdis, hu, hv, huv, hTx, hTy, hux, huy, hvx, hvy, ?_⟩
  exact clean_crossing_meets_arcs_exactly S.rotation f
    P Q T hdis hu hv huv hTx hTy hPb hQb hinner

theorem twoChord_euler_contradiction
    (S : SphericalRotationSystem G)
    (hEdges :
      G.edgeFinset.card = G.support.ncard + 1)
    (hOne : S.rotation.faceCard = 1) :
    False := by
  have hEuler := S.euler_edgeFinset
  omega

/-- A label on darts which is constant along a face and unchanged by
reversing an edge must be constant on all darts of a connected rotation
system. This is the precise form of 'face orientations propagate'. -/
theorem dart_label_constant_of_face_and_edge
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (S : SphericalRotationSystem G)
    {A : Type*} (label : G.Dart → A)
    (hFace : ∀ d : G.Dart,
      label (S.rotation.facePerm d) = label d)
    (hEdge : ∀ d : G.Dart, label d.symm = label d) :
    ∀ d e : G.Dart, label d = label e := by
  let R := S.rotation
  have hRotation : ∀ d : G.Dart,
      label (R.rotation d) = label d := by
    intro d
    calc
      label (R.rotation d) = label d.symm := by
        simpa only [RotationSystem.facePerm_apply,
          SimpleGraph.Dart.symm_symm] using hFace d.symm
      _ = label d := hEdge d
  have hPow : ∀ (n : ℕ) (d : G.Dart),
      label ((R.rotation ^ n) d) = label d := by
    intro n
    induction n with
    | zero =>
        intro d
        simp
    | succ n ih =>
        intro d
        calc
          label ((R.rotation ^ (n + 1)) d) =
              label ((R.rotation ^ n) (R.rotation d)) := by
                rw [pow_succ, Equiv.Perm.mul_apply]
          _ = label (R.rotation d) := ih (R.rotation d)
          _ = label d := hRotation d
  have hAtVertex : ∀ (d e : G.Dart),
      d.fst = e.fst → label d = label e := by
    intro d e h
    have hc : R.rotation.SameCycle d e :=
      (R.sameCycle_iff_fst_eq d e).2 h
    obtain ⟨n, hn⟩ := hc.exists_nat_pow_eq
    calc
      label d = label ((R.rotation ^ n) d) := (hPow n d).symm
      _ = label e := congrArg label hn
  have hAlongWalk : ∀ {x y : V},
      Relation.ReflTransGen G.Adj x y →
      ∀ d e : G.Dart, d.fst = x → e.fst = y →
        label d = label e := by
    intro x y hxy
    induction hxy with
    | refl =>
        intro d e hd he
        exact hAtVertex d e (hd.trans he.symm)
    | @tail y z hxy hyz ih =>
        intro d e hd he
        let a : G.Dart := ⟨(y, z), hyz⟩
        calc
          label d = label a := ih d a hd rfl
          _ = label a.symm := (hEdge a).symm
          _ = label e := hAtVertex a.symm e (by
            change z = e.fst
            exact he.symm)
  intro d e
  have hd : d.fst ∈ G.support := by
    rw [SimpleGraph.mem_support]
    exact ⟨d.snd, d.adj⟩
  have he : e.fst ∈ G.support := by
    rw [SimpleGraph.mem_support]
    exact ⟨e.snd, e.adj⟩
  have hReach : Relation.ReflTransGen G.Adj d.fst e.fst :=
    (G.reachable_iff_reflTransGen d.fst e.fst).1
      (S.preconnectedOnSupport d.fst e.fst hd he)
  exact hAlongWalk hReach d e rfl rfl

/-- A sign assigned separately to each face becomes a single global sign
as soon as opposite sides of every graph edge have the same sign. -/
theorem face_orientation_choice_is_global
    (S : SphericalRotationSystem G)
    (sign : S.rotation.Face → Bool)
    (hEdge : ∀ d : G.Dart,
      sign (S.rotation.faceOfDart d.symm) =
        sign (S.rotation.faceOfDart d)) :
    ∀ f g : S.rotation.Face, sign f = sign g := by
  have hConstant :=
    dart_label_constant_of_face_and_edge S
      (fun d : G.Dart => sign (S.rotation.faceOfDart d))
      (by
        intro d
        simpa only using
          congrArg sign (S.rotation.faceOfDart_facePerm d))
      hEdge
  intro f g
  obtain ⟨d⟩ := boundaryDart_nonempty S.rotation f
  obtain ⟨e⟩ := boundaryDart_nonempty S.rotation g
  have h := hConstant d.1 e.1
  simpa only [d.2, e.2] using h

theorem facialChord_crossing_ear_exact_boundary
    (hG : ThreeVertexConnected G)
    (S : SphericalRotationSystem G)
    (f : S.rotation.Face)
    (d : S.rotation.BoundaryDart f)
    (e : G.Dart)
    (hc : IsFacialChord S.rotation f e) :
    ∃ (u v : V) (T : G.Walk u v),
      u ≠ v ∧ T.IsPath ∧
      u ∈ boundaryVertices S.rotation f ∧
      v ∈ boundaryVertices S.rotation f ∧
      e.fst ∉ T.support ∧ e.snd ∉ T.support ∧
      e.edge ∉ T.edges ∧
      e.edge ∉ (faceBoundaryWalk S.rotation f d).edges ∧
      (∀ z : V, z ∈ T.support →
        (z ∈ boundaryVertices S.rotation f ↔ z = u ∨ z = v)) := by
  classical
  obtain ⟨hx, P, Q, u, v, T,
      hPQ, _hP, _hQ, hT, _hDisj, hu, hv, huv,
      hTx, hTy, _hux, _huy, _hvx, _hvy, hMeet⟩ :=
    facialChord_ordered_exact_crossing_path hG S f d e hc

  have hBoundary : ∀ z : V,
    z ∈ boundaryVertices S.rotation f ↔
      z ∈ P.support ∨ z ∈ Q.support := by
    intro z
    calc
    z ∈ boundaryVertices S.rotation f ↔
        z ∈ (faceBoundaryWalk S.rotation f d).support :=
      ((Set.ext_iff.mp
        (faceBoundaryWalk_support_eq S.rotation f d)) z).symm
    _ ↔ z ∈
        ((faceBoundaryWalk S.rotation f d).rotate e.fst hx).support :=
      (SimpleGraph.Walk.mem_support_rotate_iff
        (faceBoundaryWalk S.rotation f d) e.fst hx).symm
    _ ↔ z ∈ (P.append Q).support := by
      rw [hPQ]
    _ ↔ z ∈ P.support ∨ z ∈ Q.support :=
      SimpleGraph.Walk.mem_support_append_iff P Q

  have huBound : u ∈ boundaryVertices S.rotation f :=
    (hBoundary u).2
      (Or.inl ((SimpleGraph.Walk.mem_support_iff P).2 (Or.inr hu)))
  have hvBound : v ∈ boundaryVertices S.rotation f :=
    (hBoundary v).2
      (Or.inr ((SimpleGraph.Walk.mem_support_iff Q).2 (Or.inr hv)))

  have hChordOutsideT : e.edge ∉ T.edges := by
    intro he
    have he' : s(e.fst, e.snd) ∈ T.edges := by
      simpa [SimpleGraph.Dart.edge] using he
    exact hTx (T.fst_mem_support_of_mem_edges he')

  have hChordOutsideC :
      e.edge ∉ (faceBoundaryWalk S.rotation f d).edges := by
    intro he
    apply hc.2.2
    have hm : e.edge ∈ (faceBoundaryWalk S.rotation f d).edgeSet := he
    rw [faceBoundaryWalk_edgeSet_eq S.rotation f d] at hm
    exact hm

  refine ⟨u, v, T, huv, hT, huBound, hvBound, hTx, hTy,
    hChordOutsideT, hChordOutsideC, ?_⟩
  intro z hz
  exact (hBoundary z).trans
    (or_congr (hMeet z hz).1 (hMeet z hz).2)

/-- If two walks have at most one common support vertex, they cannot
share an edge of a simple graph. -/
theorem walk_edges_disjoint_of_unique_meeting
    {V : Type*} {G : SimpleGraph V}
    {a b u v : V}
    (P : G.Walk a b) (T : G.Walk u v) (w : V)
    (hMeet : ∀ z : V, z ∈ T.support → z ∈ P.support → z = w) :
    ∀ edge : Sym2 V, edge ∈ T.edges → edge ∉ P.edges := by
  classical
  intro edge hT hP
  revert hT hP
  refine Sym2.inductionOn edge ?_
  intro x y hT hP
  have hxT : x ∈ T.support := by
    rw [SimpleGraph.Walk.mem_support_iff_exists_mem_edges]
    exact Or.inr ⟨s(x, y), hT, by simp⟩
  have hyT : y ∈ T.support := by
    rw [SimpleGraph.Walk.mem_support_iff_exists_mem_edges]
    exact Or.inr ⟨s(x, y), hT, by simp⟩
  have hxP : x ∈ P.support := by
    rw [SimpleGraph.Walk.mem_support_iff_exists_mem_edges]
    exact Or.inr ⟨s(x, y), hP, by simp⟩
  have hyP : y ∈ P.support := by
    rw [SimpleGraph.Walk.mem_support_iff_exists_mem_edges]
    exact Or.inr ⟨s(x, y), hP, by simp⟩
  have hxu : x = w := hMeet x hxT hxP
  have hyu : y = w := hMeet y hyT hyP
  have hGraphEdge : s(x, y) ∈ G.edgeSet :=
    P.edges_subset_edgeSet hP
  have hNotDiag : s(x, y) ∉ Sym2.diagSet := by
    simpa only [Sym2.mem_diagSet] using
      G.not_isDiag_of_mem_edgeSet hGraphEdge
  apply hNotDiag
  rw [hxu, hyu]
  simp

/-- A facial chord in a three-connected spherical graph yields a crossing
path with edges wholly disjoint from the original facial boundary. Both
the crossing path and the facial boundary also avoid the chord edge.
These are the three edge-disjoint pieces of the K4-subdivision core. -/
theorem facialChord_crossing_ear_edge_disjoint
    (hG : ThreeVertexConnected G)
    (S : SphericalRotationSystem G)
    (f : S.rotation.Face)
    (d : S.rotation.BoundaryDart f)
    (e : G.Dart)
    (hc : IsFacialChord S.rotation f e) :
    ∃ (u v : V) (T : G.Walk u v),
      T.IsPath ∧ u ≠ v ∧
      Disjoint T.edgeSet (faceBoundaryWalk S.rotation f d).edgeSet ∧
      e.edge ∉ T.edgeSet ∧
      e.edge ∉ (faceBoundaryWalk S.rotation f d).edgeSet := by
  classical
  obtain ⟨hx, P, Q, u, v, T,
      hPQ, _hP, _hQ, hT, _hDisj, _hu, _hv, huv,
      hTx, _hTy, _hux, _huy, _hvx, _hvy, hMeet⟩ :=
    facialChord_ordered_exact_crossing_path hG S f d e hc
  let C : G.Walk d.1.fst d.1.fst := faceBoundaryWalk S.rotation f d
  have hNoP : ∀ edge : Sym2 V,
      edge ∈ T.edges → edge ∉ P.edges := by
    apply walk_edges_disjoint_of_unique_meeting P T u
    intro z hz hzP
    exact (hMeet z hz).1.mp hzP
  have hNoQ : ∀ edge : Sym2 V,
      edge ∈ T.edges → edge ∉ Q.edges := by
    apply walk_edges_disjoint_of_unique_meeting Q T v
    intro z hz hzQ
    exact (hMeet z hz).2.mp hzQ
  have hNoC : ∀ edge : Sym2 V,
      edge ∈ T.edges → edge ∉ C.edges := by
    intro edge heT heC
    have heRot : edge ∈ (C.rotate e.fst hx).edges :=
      (SimpleGraph.Walk.rotate_edges C e.fst hx).mem_iff.mpr heC
    rw [← hPQ, SimpleGraph.Walk.edges_append] at heRot
    rcases List.mem_append.mp heRot with hp | hq
    · exact hNoP edge heT hp
    · exact hNoQ edge heT hq
  have hDisjoint : Disjoint T.edgeSet C.edgeSet := by
    apply Set.disjoint_left.mpr
    intro edge heT heC
    exact hNoC edge
      (SimpleGraph.Walk.mem_edgeSet.mp heT)
      (SimpleGraph.Walk.mem_edgeSet.mp heC)
  have hChordT : e.edge ∉ T.edgeSet := by
    intro he
    apply hTx
    rw [SimpleGraph.Walk.mem_support_iff_exists_mem_edges]
    exact Or.inr ⟨e.edge, (SimpleGraph.Walk.mem_edgeSet.mp he), by
      simp [SimpleGraph.Dart.edge]⟩
  have hChordC : e.edge ∉ C.edgeSet := by
    intro he
    apply hc.2.2
    change e.edge ∈ (faceBoundaryWalk S.rotation f d).edgeSet at he
    rw [faceBoundaryWalk_edgeSet_eq S.rotation f d] at he
    exact he
  exact ⟨u, v, T, hT, huv, hDisjoint, hChordT, hChordC⟩

end FaceOrbit
end Whitney
end GraphFormalization

end

/-! ## Matching facial orbits -/

section

/-!
The directed face orbits determine the rotation because initial vertices are
distinct within each face. Reversing every orbit gives the inverse rotation.
-/

namespace GraphFormalization
namespace Whitney
namespace FaceOrbit

open SimpleGraph

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- In a three-connected spherical rotation, distinct darts on the same
face also have distinct terminal vertices. -/
theorem lastEndpoint_injective_of_threeVertexConnected
    (hG : ThreeVertexConnected G)
    (S : SphericalRotationSystem G)
    (f : S.rotation.Face) :
    Function.Injective
      (fun d : S.rotation.BoundaryDart f => d.1.snd) := by
  intro p q h
  apply (boundaryNext S.rotation f).injective
  apply firstEndpoint_injective_of_threeVertexConnected hG S f
  calc
    ((boundaryNext S.rotation f) p).1.fst = p.1.snd :=
      boundaryNext_fst S.rotation f p
    _ = q.1.snd := h
    _ = ((boundaryNext S.rotation f) q).1.fst :=
      (boundaryNext_fst S.rotation f q).symm

/-- Same partition of directed darts into facial orbits forces the
vertex rotations to be identical. -/
theorem rotation_eq_of_same_oriented_face_orbits
    (hG : ThreeVertexConnected G)
    (S T : SphericalRotationSystem G)
    (hOrbit : ∀ a b : G.Dart,
      (S.rotation.faceOfDart a = S.rotation.faceOfDart b) ↔
      (T.rotation.faceOfDart a = T.rotation.faceOfDart b)) :
    S.rotation.rotation = T.rotation.rotation := by
  have hnext : ∀ d : G.Dart,
      S.rotation.facePerm d = T.rotation.facePerm d := by
    intro d
    let f := T.rotation.faceOfDart d
    let p : T.rotation.BoundaryDart f :=
      ⟨S.rotation.facePerm d,
        (hOrbit (S.rotation.facePerm d) d).mp
          (S.rotation.faceOfDart_facePerm d)⟩
    let q : T.rotation.BoundaryDart f :=
      ⟨T.rotation.facePerm d,
        T.rotation.faceOfDart_facePerm d⟩
    have hfirst : p.1.fst = q.1.fst := by
      change (S.rotation.facePerm d).fst =
        (T.rotation.facePerm d).fst
      exact (S.rotation.facePerm_fst d).trans
        (T.rotation.facePerm_fst d).symm
    have heq :=
      firstEndpoint_injective_of_threeVertexConnected hG T f hfirst
    exact congrArg Subtype.val heq
  apply Equiv.ext
  intro d
  have hd := hnext d.symm
  simpa only [RotationSystem.facePerm_apply,
    SimpleGraph.Dart.symm_symm] using hd

/-- The inverse vertex rotation preserves every dart's initial vertex. -/
theorem inverse_rotation_fst
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G) (d : G.Dart) :
    (R.rotation⁻¹ d).fst = d.fst := by
  have h := R.rotation_fst (R.rotation⁻¹ d)
  simpa using h.symm

/-- Global reversal of oriented face orbits forces the second vertex
rotation to be the inverse of the first one. -/
theorem rotation_eq_inverse_of_reversed_face_orbits
    (hG : ThreeVertexConnected G)
    (S T : SphericalRotationSystem G)
    (hOrbit : ∀ a b : G.Dart,
      (T.rotation.faceOfDart a = T.rotation.faceOfDart b) ↔
      (S.rotation.faceOfDart a.symm =
       S.rotation.faceOfDart b.symm)) :
    T.rotation.rotation = S.rotation.rotation⁻¹ := by
  have hnext : ∀ d : G.Dart,
      T.rotation.facePerm d = S.rotation.rotation⁻¹ d.symm := by
    intro d
    let r : G.Dart := S.rotation.rotation⁻¹ d.symm
    let t : G.Dart := T.rotation.facePerm d
    let f := S.rotation.faceOfDart d.symm
    have hr : S.rotation.faceOfDart r.symm = f := by
      calc
        S.rotation.faceOfDart r.symm =
            S.rotation.faceOfDart (S.rotation.facePerm r.symm) :=
              (S.rotation.faceOfDart_facePerm r.symm).symm
        _ = S.rotation.faceOfDart d.symm := by
          simp [r, RotationSystem.facePerm_apply]
    have ht : S.rotation.faceOfDart t.symm = f :=
      (hOrbit t d).mp (T.rotation.faceOfDart_facePerm d)
    let p : S.rotation.BoundaryDart f := ⟨r.symm, hr⟩
    let q : S.rotation.BoundaryDart f := ⟨t.symm, ht⟩
    have hfirst : r.fst = t.fst := by
      calc
        r.fst = d.snd := by
          simpa [r] using inverse_rotation_fst S.rotation d.symm
        _ = t.fst := (T.rotation.facePerm_fst d).symm
    have hlast : p.1.snd = q.1.snd := by
      change r.symm.snd = t.symm.snd
      simpa using hfirst
    have heq :=
      lastEndpoint_injective_of_threeVertexConnected hG S f hlast
    have hv : r.symm = t.symm := congrArg Subtype.val heq
    have hrt : r = t := by
      have := congrArg (fun a : G.Dart => a.symm) hv
      simpa using this
    exact hrt.symm
  apply Equiv.ext
  intro d
  have hd := hnext d.symm
  simpa only [RotationSystem.facePerm_apply,
    SimpleGraph.Dart.symm_symm] using hd

/-- A direct Whitney reduction: the dichotomy on directed facial
orbits implies uniqueness up to global reversal of vertex rotations. -/
theorem whitney_unique_of_face_orbit_dichotomy
    (hG : ThreeVertexConnected G)
    (S T : SphericalRotationSystem G)
    (h :
      (∀ a b : G.Dart,
        (S.rotation.faceOfDart a = S.rotation.faceOfDart b) ↔
        (T.rotation.faceOfDart a = T.rotation.faceOfDart b)) ∨
      (∀ a b : G.Dart,
        (T.rotation.faceOfDart a = T.rotation.faceOfDart b) ↔
        (S.rotation.faceOfDart a.symm =
         S.rotation.faceOfDart b.symm))) :
    T.rotation.rotation = S.rotation.rotation ∨
      T.rotation.rotation = S.rotation.rotation⁻¹ := by
  rcases h with hs | hr
  · exact Or.inl (rotation_eq_of_same_oriented_face_orbits
      hG S T hs).symm
  · exact Or.inr (rotation_eq_inverse_of_reversed_face_orbits
      hG S T hr)

/-! ## Matching unoriented facial boundaries -/

/-- An edge cannot traverse both directions within one facial boundary
    of a three-connected spherical embedding. -/
theorem faceOfDart_ne_symm_of_threeVertexConnected
    (hG : ThreeVertexConnected G)
    (S : SphericalRotationSystem G) (d : G.Dart) :
    S.rotation.faceOfDart d ≠ S.rotation.faceOfDart d.symm := by
  intro h
  let f := S.rotation.faceOfDart d
  let p : S.rotation.BoundaryDart f := ⟨d, rfl⟩
  let q : S.rotation.BoundaryDart f := ⟨d.symm, h.symm⟩
  have hp : (boundaryNext S.rotation f p) = q :=
    firstEndpoint_injective_of_threeVertexConnected hG S f (by
      change (S.rotation.facePerm d).fst = d.symm.fst
      exact S.rotation.facePerm_fst d)
  have hq : (boundaryNext S.rotation f q) = p :=
    firstEndpoint_injective_of_threeVertexConnected hG S f (by
      change (S.rotation.facePerm d.symm).fst = d.fst
      exact S.rotation.facePerm_fst d.symm)
  have hd1 : S.rotation.facePerm d = d.symm :=
    congrArg Subtype.val hp
  have hd2 : S.rotation.facePerm d.symm = d :=
    congrArg Subtype.val hq
  exact S.facePerm_sq_ne_self d (by
    rw [hd1]
    exact hd2)

/-- A facial boundary contains at most one orientation of each
    undirected edge. -/
theorem boundaryDart_edge_injective_of_threeVertexConnected
    (hG : ThreeVertexConnected G)
    (S : SphericalRotationSystem G)
    (f : S.rotation.Face) :
    Function.Injective
      (fun p : S.rotation.BoundaryDart f => p.1.edge) := by
  intro p q he
  apply Subtype.ext
  rcases (SimpleGraph.dart_edge_eq_iff p.1 q.1).1 he with h | h
  · exact h
  · exfalso
    have hboth :
        S.rotation.faceOfDart q.1 =
          S.rotation.faceOfDart q.1.symm := by
      calc
        S.rotation.faceOfDart q.1 = f := q.2
        _ = S.rotation.faceOfDart p.1 := p.2.symm
        _ = S.rotation.faceOfDart q.1.symm :=
          congrArg S.rotation.faceOfDart h
    exact (faceOfDart_ne_symm_of_threeVertexConnected hG S q.1) hboth

/-- Two faces with equal boundary edge sets have the same successor at any dart they
share. -/
theorem facePerm_eq_of_same_boundaryEdges_and_dart
    (hG : ThreeVertexConnected G)
    (S T : SphericalRotationSystem G)
    (f : S.rotation.Face) (g : T.rotation.Face)
    (hEdges : boundaryEdges S.rotation f = boundaryEdges T.rotation g)
    (d : G.Dart)
    (hdS : S.rotation.faceOfDart d = f)
    (hdT : T.rotation.faceOfDart d = g) :
    S.rotation.facePerm d = T.rotation.facePerm d := by
  let nd : G.Dart := S.rotation.facePerm d
  have hndS : S.rotation.faceOfDart nd = f :=
    (S.rotation.faceOfDart_facePerm d).trans hdS
  have hndT : nd.edge ∈ boundaryEdges T.rotation g := by
    rw [← hEdges]
    exact (edge_mem_boundaryEdges_iff_faceOfDart S.rotation f nd).2
      (Or.inl hndS)
  obtain ⟨p, hp⟩ := hndT
  have hcases : p.1 = nd ∨ p.1 = nd.symm :=
    (SimpleGraph.dart_edge_eq_iff p.1 nd).1 hp
  rcases hcases with hpos | hneg
  · let q : T.rotation.BoundaryDart g :=
      ⟨T.rotation.facePerm d,
        (T.rotation.faceOfDart_facePerm d).trans hdT⟩
    have hfst : p.1.fst = q.1.fst := by
      change p.1.fst = (T.rotation.facePerm d).fst
      calc
        p.1.fst = nd.fst :=
          congrArg (fun a : G.Dart => a.fst) hpos
        _ = d.snd := S.rotation.facePerm_fst d
        _ = (T.rotation.facePerm d).fst :=
          (T.rotation.facePerm_fst d).symm
    have peq : p = q :=
      firstEndpoint_injective_of_threeVertexConnected hG T g hfst
    calc
      nd = p.1 := hpos.symm
      _ = q.1 := congrArg Subtype.val peq
      _ = T.rotation.facePerm d := rfl
  · let q : T.rotation.BoundaryDart g := ⟨d, hdT⟩
    have hsnd : p.1.snd = q.1.snd := by
      change p.1.snd = d.snd
      calc
        p.1.snd = nd.symm.snd :=
          congrArg (fun a : G.Dart => a.snd) hneg
        _ = nd.fst := rfl
        _ = d.snd := S.rotation.facePerm_fst d
    have peq : p = q :=
      lastEndpoint_injective_of_threeVertexConnected hG T g hsnd
    have hnegD : nd.symm = d := by
      calc
        nd.symm = p.1 := hneg.symm
        _ = q.1 := congrArg Subtype.val peq
        _ = d := rfl
    have bad : nd = d.symm := by
      have h := congrArg (fun a : G.Dart => a.symm) hnegD
      simpa using h
    have hOppFace : S.rotation.faceOfDart d.symm = f :=
      (congrArg S.rotation.faceOfDart bad.symm).trans hndS
    exact False.elim
      ((faceOfDart_ne_symm_of_threeVertexConnected hG S d)
        (hdS.trans hOppFace.symm))

/-- If two faces have the same boundary edges and traverse one edge in the same
direction, their directed dart classes coincide. -/
theorem same_oriented_face_of_same_boundaryEdges_and_dart
    (hG : ThreeVertexConnected G)
    (S T : SphericalRotationSystem G)
    (f : S.rotation.Face) (g : T.rotation.Face)
    (hEdges : boundaryEdges S.rotation f = boundaryEdges T.rotation g)
    (d : G.Dart)
    (hdS : S.rotation.faceOfDart d = f)
    (hdT : T.rotation.faceOfDart d = g) :
    ∀ e : G.Dart,
      (S.rotation.faceOfDart e = f ↔ T.rotation.faceOfDart e = g) := by
  let RS := S.rotation.facePerm
  let RT := T.rotation.facePerm
  have hS : ∀ n : ℕ, S.rotation.faceOfDart ((RS ^ n) d) = f := by
    intro n
    induction n with
    | zero => simpa [RS] using hdS
    | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact (S.rotation.faceOfDart_facePerm _).trans ih
  have hT : ∀ n : ℕ, T.rotation.faceOfDart ((RT ^ n) d) = g := by
    intro n
    induction n with
    | zero => simpa [RT] using hdT
    | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact (T.rotation.faceOfDart_facePerm _).trans ih
  have hIter : ∀ n : ℕ, (RS ^ n) d = (RT ^ n) d := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
        have hTd : T.rotation.faceOfDart ((RS ^ n) d) = g := by
          rw [ih]
          exact hT n
        calc
          (RS ^ (n+1)) d = RS ((RS ^ n) d) := by
            rw [pow_succ', Equiv.Perm.mul_apply]
          _ = RT ((RS ^ n) d) :=
            facePerm_eq_of_same_boundaryEdges_and_dart
              hG S T f g hEdges _ (hS n) hTd
          _ = (RT ^ (n+1)) d := by
            rw [pow_succ', Equiv.Perm.mul_apply, ← ih]
  intro e
  constructor
  · intro he
    have hc : S.rotation.facePerm.SameCycle d e :=
      (sameCycle_iff_faceOfDart_eq S.rotation d e).2
        (hdS.trans he.symm)
    obtain ⟨n, hn⟩ := hc.exists_nat_pow_eq
    have heq : e = (RT ^ n) d := hn.symm.trans (hIter n)
    exact (congrArg T.rotation.faceOfDart heq).trans (hT n)
  · intro he
    have hc : T.rotation.facePerm.SameCycle d e :=
      (sameCycle_iff_faceOfDart_eq T.rotation d e).2
        (hdT.trans he.symm)
    obtain ⟨n, hn⟩ := hc.exists_nat_pow_eq
    have heq : e = (RS ^ n) d := hn.symm.trans (hIter n).symm
    exact (congrArg S.rotation.faceOfDart heq).trans (hS n)

/-- With matching boundary edges, opposite traversal of one edge forces opposite
traversal of the next. -/
theorem reversed_next_mem_of_same_boundaryEdges
    (hG : ThreeVertexConnected G)
    (S T : SphericalRotationSystem G)
    (f : S.rotation.Face) (g : T.rotation.Face)
    (hEdges : boundaryEdges S.rotation f = boundaryEdges T.rotation g)
    (d : G.Dart)
    (hdS : S.rotation.faceOfDart d = f)
    (hdT : T.rotation.faceOfDart d.symm = g) :
    T.rotation.faceOfDart (S.rotation.facePerm d).symm = g := by
  let nd : G.Dart := S.rotation.facePerm d
  have hndS : S.rotation.faceOfDart nd = f :=
    (S.rotation.faceOfDart_facePerm d).trans hdS
  have hndT : nd.edge ∈ boundaryEdges T.rotation g := by
    rw [← hEdges]
    exact (edge_mem_boundaryEdges_iff_faceOfDart S.rotation f nd).2
      (Or.inl hndS)
  obtain ⟨p, hp⟩ := hndT
  rcases (SimpleGraph.dart_edge_eq_iff p.1 nd).1 hp with hpos | hneg
  · let q : T.rotation.BoundaryDart g := ⟨d.symm, hdT⟩
    have hfst : p.1.fst = q.1.fst := by
      change p.1.fst = d.symm.fst
      calc
        p.1.fst = nd.fst := congrArg (fun a : G.Dart => a.fst) hpos
        _ = d.snd := S.rotation.facePerm_fst d
        _ = d.symm.fst := rfl
    have peq : p = q :=
      firstEndpoint_injective_of_threeVertexConnected hG T g hfst
    have bad : nd = d.symm := by
      calc
        nd = p.1 := hpos.symm
        _ = q.1 := congrArg Subtype.val peq
        _ = d.symm := rfl
    have hOppFace : S.rotation.faceOfDart d.symm = f :=
      (congrArg S.rotation.faceOfDart bad.symm).trans hndS
    exact False.elim
      ((faceOfDart_ne_symm_of_threeVertexConnected hG S d)
        (hdS.trans hOppFace.symm))
  · have hv : T.rotation.faceOfDart p.1 = g := p.2
    simpa only [hneg] using hv

/-- If faces with the same edge set traverse one edge in opposite directions, their
oriented face classes are reverses. -/
theorem reversed_oriented_face_of_same_boundaryEdges_and_dart
    (hG : ThreeVertexConnected G)
    (S T : SphericalRotationSystem G)
    (f : S.rotation.Face) (g : T.rotation.Face)
    (hEdges : boundaryEdges S.rotation f = boundaryEdges T.rotation g)
    (d : G.Dart)
    (hdS : S.rotation.faceOfDart d = f)
    (hdT : T.rotation.faceOfDart d.symm = g) :
    ∀ e : G.Dart,
      (S.rotation.faceOfDart e = f ↔
        T.rotation.faceOfDart e.symm = g) := by
  let RS := S.rotation.facePerm
  have hS : ∀ n : ℕ, S.rotation.faceOfDart ((RS ^ n) d) = f := by
    intro n
    induction n with
    | zero => simpa [RS] using hdS
    | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact (S.rotation.faceOfDart_facePerm _).trans ih
  have hTR : ∀ n : ℕ,
      T.rotation.faceOfDart (((RS ^ n) d).symm) = g := by
    intro n
    induction n with
    | zero => simpa [RS] using hdT
    | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact reversed_next_mem_of_same_boundaryEdges
          hG S T f g hEdges _ (hS n) ih
  have hforward : ∀ e : G.Dart,
      S.rotation.faceOfDart e = f →
        T.rotation.faceOfDart e.symm = g := by
    intro e he
    have hc : S.rotation.facePerm.SameCycle d e :=
      (sameCycle_iff_faceOfDart_eq S.rotation d e).2
        (hdS.trans he.symm)
    obtain ⟨n, hn⟩ := hc.exists_nat_pow_eq
    have heq : e = (RS ^ n) d := hn.symm
    exact (congrArg
      (fun a : G.Dart => T.rotation.faceOfDart a.symm) heq).trans
        (hTR n)
  intro e
  constructor
  · exact hforward e
  · intro he
    have heEdge : e.edge ∈ boundaryEdges S.rotation f := by
      rw [hEdges]
      exact (edge_mem_boundaryEdges_iff_faceOfDart T.rotation g e).2
        (Or.inr he)
    obtain ⟨p, hp⟩ := heEdge
    rcases (SimpleGraph.dart_edge_eq_iff p.1 e).1 hp with hpos | hneg
    · exact (congrArg S.rotation.faceOfDart hpos.symm).trans p.2
    · have hSE : S.rotation.faceOfDart e.symm = f :=
        (congrArg S.rotation.faceOfDart hneg.symm).trans p.2
      have htBoth : T.rotation.faceOfDart e = g := by
        simpa only [SimpleGraph.Dart.symm_symm] using
          hforward e.symm hSE
      have hBad : T.rotation.faceOfDart e =
          T.rotation.faceOfDart e.symm := htBoth.trans he.symm
      exact False.elim
        ((faceOfDart_ne_symm_of_threeVertexConnected hG T e) hBad)

/-- Equal boundary edge sets determine the facial orientation up to reversal. -/
theorem face_orbit_dichotomy_of_same_boundaryEdges
    (hG : ThreeVertexConnected G)
    (S T : SphericalRotationSystem G)
    (f : S.rotation.Face) (g : T.rotation.Face)
    (hEdges : boundaryEdges S.rotation f = boundaryEdges T.rotation g) :
    (∀ e : G.Dart,
      S.rotation.faceOfDart e = f ↔ T.rotation.faceOfDart e = g) ∨
    (∀ e : G.Dart,
      S.rotation.faceOfDart e = f ↔
        T.rotation.faceOfDart e.symm = g) := by
  obtain ⟨d⟩ := boundaryDart_nonempty S.rotation f
  have hEd : d.1.edge ∈ boundaryEdges T.rotation g := by
    rw [← hEdges]
    exact edge_mem_boundaryEdges S.rotation f d
  rcases (edge_mem_boundaryEdges_iff_faceOfDart T.rotation g d.1).1 hEd
      with hd | hd
  · exact Or.inl
      (same_oriented_face_of_same_boundaryEdges_and_dart
        hG S T f g hEdges d.1 d.2 hd)
  · exact Or.inr
      (reversed_oriented_face_of_same_boundaryEdges_and_dart
        hG S T f g hEdges d.1 d.2 hd)

/-- If the faces on the two sides of an edge had the same undirected
    boundary, the local vertex rotation would contain a two-cycle.
    Three-vertex connectivity will ultimately rule this out. -/
theorem equal_opposite_boundaryEdges_forces_rotation_pair
    (hG : ThreeVertexConnected G)
    (S : SphericalRotationSystem G) (d : G.Dart)
    (hEdges :
      boundaryEdges S.rotation (S.rotation.faceOfDart d) =
        boundaryEdges S.rotation (S.rotation.faceOfDart d.symm)) :
    S.rotation.rotation (S.rotation.facePerm d) = d.symm ∧
      S.rotation.rotation d.symm = S.rotation.facePerm d := by
  let R := S.rotation
  let f := R.faceOfDart d
  let g := R.faceOfDart d.symm
  have hfg : f ≠ g :=
    faceOfDart_ne_symm_of_threeVertexConnected hG S d
  have hReverse : ∀ e : G.Dart,
      (R.faceOfDart e = f ↔ R.faceOfDart e.symm = g) := by
    rcases face_orbit_dichotomy_of_same_boundaryEdges
        hG S S f g hEdges with h | h
    · have hbad : f = g := (h d).mp rfl
      exact False.elim (hfg hbad)
    · exact h
  have hn : R.faceOfDart (R.facePerm d).symm = g :=
    (hReverse (R.facePerm d)).mp (R.faceOfDart_facePerm d)
  let p : R.BoundaryDart g :=
    ⟨R.facePerm (R.facePerm d).symm,
      (R.faceOfDart_facePerm (R.facePerm d).symm).trans hn⟩
  let q : R.BoundaryDart g := ⟨d.symm, rfl⟩
  have hpq : p.1.fst = q.1.fst := by
    change (R.facePerm (R.facePerm d).symm).fst = d.symm.fst
    calc
      (R.facePerm (R.facePerm d).symm).fst =
          (R.facePerm d).symm.snd := R.facePerm_fst _
      _ = (R.facePerm d).fst := rfl
      _ = d.snd := R.facePerm_fst d
      _ = d.symm.fst := rfl
  have heq : R.facePerm (R.facePerm d).symm = d.symm :=
    congrArg Subtype.val
      (firstEndpoint_injective_of_threeVertexConnected hG S g hpq)
  constructor
  · simpa only [RotationSystem.facePerm_apply,
        SimpleGraph.Dart.symm_symm] using heq
  · exact (RotationSystem.facePerm_apply R d).symm

/-- Excluding two-cycles in the vertex rotation distinguishes the two sides of each
edge. -/
theorem opposite_boundaryEdges_ne_of_rotation_no_two_cycle
    (hG : ThreeVertexConnected G)
    (S : SphericalRotationSystem G)
    (hNoTwo : ∀ d : G.Dart,
      S.rotation.rotation (S.rotation.rotation d) ≠ d) :
    ∀ d : G.Dart,
      boundaryEdges S.rotation (S.rotation.faceOfDart d) ≠
        boundaryEdges S.rotation (S.rotation.faceOfDart d.symm) := by
  intro d hEq
  obtain ⟨h1, h2⟩ :=
    equal_opposite_boundaryEdges_forces_rotation_pair hG S d hEq
  apply hNoTwo d.symm
  calc
    S.rotation.rotation (S.rotation.rotation d.symm) =
        S.rotation.rotation (S.rotation.facePerm d) := by rw [h2]
    _ = d.symm := h1

/-- Once every face of `S` has a matching unoriented boundary in `T`,
    opposite-side distinctness makes the choices of orientation global. -/
theorem whitney_unique_of_boundary_matching_and_opposite_distinct
    (hG : ThreeVertexConnected G)
    (S T : SphericalRotationSystem G)
    (hMatch : ∀ f : S.rotation.Face,
      ∃ g : T.rotation.Face,
        boundaryEdges S.rotation f = boundaryEdges T.rotation g)
    (hOpp : ∀ d : G.Dart,
      boundaryEdges S.rotation (S.rotation.faceOfDart d) ≠
        boundaryEdges S.rotation (S.rotation.faceOfDart d.symm)) :
    T.rotation.rotation = S.rotation.rotation ∨
      T.rotation.rotation = S.rotation.rotation⁻¹ := by
  classical
  let m : S.rotation.Face → T.rotation.Face :=
    fun f => Classical.choose (hMatch f)
  have hm : ∀ f : S.rotation.Face,
      boundaryEdges S.rotation f = boundaryEdges T.rotation (m f) := by
    intro f
    exact Classical.choose_spec (hMatch f)
  let same (f : S.rotation.Face) : Prop :=
    ∀ e : G.Dart,
      (S.rotation.faceOfDart e = f ↔ T.rotation.faceOfDart e = m f)
  let sign : S.rotation.Face → Bool := fun f => if same f then true else false
  have hSame (f : S.rotation.Face) (hf : sign f = true) :
      ∀ e : G.Dart,
        (S.rotation.faceOfDart e = f ↔ T.rotation.faceOfDart e = m f) := by
    by_cases hp : same f
    · exact hp
    · have hfalse : sign f = false := by simp [sign, hp]
      simp [hfalse] at hf
  have hRev (f : S.rotation.Face) (hf : sign f = false) :
      ∀ e : G.Dart,
        (S.rotation.faceOfDart e = f ↔
          T.rotation.faceOfDart e.symm = m f) := by
    rcases face_orbit_dichotomy_of_same_boundaryEdges hG S T f (m f) (hm f)
      with h | h
    · have hs : same f := h
      have ht : sign f = true := by simp [sign, hs]
      simp [ht] at hf
    · exact h
  have hSignEdge : ∀ d : G.Dart,
      sign (S.rotation.faceOfDart d.symm) =
        sign (S.rotation.faceOfDart d) := by
    intro d
    let f := S.rotation.faceOfDart d
    let g := S.rotation.faceOfDart d.symm
    change sign g = sign f
    have hfg : boundaryEdges S.rotation f ≠ boundaryEdges S.rotation g :=
      hOpp d
    have hE (h : m f = m g) : False := by
      apply hfg
      calc
        boundaryEdges S.rotation f = boundaryEdges T.rotation (m f) := hm f
        _ = boundaryEdges T.rotation (m g) := congrArg (boundaryEdges T.rotation) h
        _ = boundaryEdges S.rotation g := (hm g).symm
    cases hf : sign f with
    | false =>
      cases hg : sign g with
      | false => rfl
      | true =>
        have h1 : T.rotation.faceOfDart d.symm = m f :=
          ((hRev f hf) d).mp rfl
        have h2 : T.rotation.faceOfDart d.symm = m g :=
          ((hSame g hg) d.symm).mp rfl
        exact False.elim (hE (h1.symm.trans h2))
    | true =>
      cases hg : sign g with
      | false =>
        have h1 : T.rotation.faceOfDart d = m f :=
          ((hSame f hf) d).mp rfl
        have h2 : T.rotation.faceOfDart d = m g := by
          simpa only [SimpleGraph.Dart.symm_symm] using
            ((hRev g hg) d.symm).mp rfl
        exact False.elim (hE (h1.symm.trans h2))
      | true => rfl
  have hGlobal : ∀ f g : S.rotation.Face, sign f = sign g :=
    face_orientation_choice_is_global S sign hSignEdge
  have hDichotomy :
      (∀ a b : G.Dart,
        (S.rotation.faceOfDart a = S.rotation.faceOfDart b) ↔
        (T.rotation.faceOfDart a = T.rotation.faceOfDart b)) ∨
      (∀ a b : G.Dart,
        (T.rotation.faceOfDart a = T.rotation.faceOfDart b) ↔
        (S.rotation.faceOfDart a.symm =
          S.rotation.faceOfDart b.symm)) := by
    by_cases hExists : ∃ f : S.rotation.Face, sign f = true
    · obtain ⟨f0, hf0⟩ := hExists
      have hAll : ∀ f : S.rotation.Face, sign f = true := by
        intro f
        exact (hGlobal f f0).trans hf0
      left
      intro a b
      constructor
      · intro hab
        let f := S.rotation.faceOfDart a
        have ha : T.rotation.faceOfDart a = m f :=
          ((hSame f (hAll f)) a).mp rfl
        have hb : T.rotation.faceOfDart b = m f :=
          ((hSame f (hAll f)) b).mp hab.symm
        exact ha.trans hb.symm
      · intro hab
        let f := S.rotation.faceOfDart a
        have ha : T.rotation.faceOfDart a = m f :=
          ((hSame f (hAll f)) a).mp rfl
        have hb : T.rotation.faceOfDart b = m f := hab.symm.trans ha
        have hsb : S.rotation.faceOfDart b = f :=
          ((hSame f (hAll f)) b).mpr hb
        exact hsb.symm
    · have hAll : ∀ f : S.rotation.Face, sign f = false := by
        intro f
        cases hf : sign f with
        | false => rfl
        | true => exact False.elim (hExists ⟨f, hf⟩)
      right
      intro a b
      constructor
      · intro hab
        let f := S.rotation.faceOfDart a.symm
        have ha : T.rotation.faceOfDart a = m f := by
          simpa only [SimpleGraph.Dart.symm_symm] using
            ((hRev f (hAll f)) a.symm).mp rfl
        have hb : T.rotation.faceOfDart b = m f := hab.symm.trans ha
        have hbb : S.rotation.faceOfDart b.symm = f :=
          ((hRev f (hAll f)) b.symm).mpr (by
            simpa only [SimpleGraph.Dart.symm_symm] using hb)
        exact hbb.symm
      · intro hab
        let f := S.rotation.faceOfDart a.symm
        have ha : T.rotation.faceOfDart a = m f := by
          simpa only [SimpleGraph.Dart.symm_symm] using
            ((hRev f (hAll f)) a.symm).mp rfl
        have hb : T.rotation.faceOfDart b = m f := by
          have hbS : S.rotation.faceOfDart b.symm = f := hab.symm
          simpa only [SimpleGraph.Dart.symm_symm] using
            ((hRev f (hAll f)) b.symm).mp hbS
        exact ha.trans hb.symm
  exact whitney_unique_of_face_orbit_dichotomy hG S T hDichotomy

/-- Matching boundary edge sets and the exclusion of two-cycles give uniqueness up to
reversal. -/
theorem whitney_unique_of_boundary_matching_and_no_two_cycle
    (hG : ThreeVertexConnected G)
    (S T : SphericalRotationSystem G)
    (hMatch : ∀ f : S.rotation.Face,
      ∃ g : T.rotation.Face,
        boundaryEdges S.rotation f = boundaryEdges T.rotation g)
    (hNoTwo : ∀ d : G.Dart,
      S.rotation.rotation (S.rotation.rotation d) ≠ d) :
    T.rotation.rotation = S.rotation.rotation ∨
      T.rotation.rotation = S.rotation.rotation⁻¹ :=
        whitney_unique_of_boundary_matching_and_opposite_distinct
    hG S T hMatch
    (opposite_boundaryEdges_ne_of_rotation_no_two_cycle hG S hNoTwo)

/-- After deleting any two vertices other than `x`, a three-connected graph
still has a neighbour of `x`. -/
theorem exists_adj_avoiding_pair_of_threeVertexConnected
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : ThreeVertexConnected G)
    (x a b : V) (hxa : x ≠ a) (hxb : x ≠ b) :
    ∃ y : V, G.Adj x y ∧ y ≠ a ∧ y ≠ b := by
  classical
  let s : Finset V := {a, b}
  have hs : s.card ≤ 2 := by
    simpa [s] using (Finset.card_le_two (a := a) (b := b))
  have hx : x ∉ s := by
    simp [s, hxa, hxb]
  have hex : ∃ y : V, y ∉ insert x s := by
    by_contra h
    push Not at h
    have hu : insert x s = Finset.univ :=
      Finset.eq_univ_of_forall h
    have hsmall : (insert x s).card ≤ 3 := by
      have hi := Finset.card_insert_le x s
      omega
    have hcard : Fintype.card V ≤ 3 := by
      simpa [hu] using hsmall
    have hfour := hG.card_ge_four
    omega
  obtain ⟨y, hy⟩ := hex
  have hyx : y ≠ x := by
    intro h
    apply hy
    simp [h]
  have hys : y ∉ s := by
    intro h
    exact hy (Finset.mem_insert_of_mem h)
  let xx : {v : V // v ∉ s} := ⟨x, hx⟩
  let yy : {v : V // v ∉ s} := ⟨y, hys⟩
  have hxy : xx ≠ yy := by
    intro h
    exact hyx (congrArg Subtype.val h).symm
  have hr : (deleteVertices G s).Reachable xx yy :=
    (hG.delete_at_most_two s hs) xx yy
  obtain ⟨z, hz⟩ :=
    (SimpleGraph.Reachable.nonempty_neighborSet_left hxy hr)
  have hadj : G.Adj x z.1 := hz
  have hza : z.1 ≠ a := by
    intro h
    exact z.2 (by simp [s, h])
  have hzb : z.1 ≠ b := by
    intro h
    exact z.2 (by simp [s, h])
  exact ⟨z.1, hadj, hza, hzb⟩

/-- Three-vertex connectivity excludes one- and two-dart vertex rotations. -/
theorem rotation_no_two_cycle_of_threeVertexConnected
    (hG : ThreeVertexConnected G)
    (S : SphericalRotationSystem G) :
    ∀ d : G.Dart,
      S.rotation.rotation (S.rotation.rotation d) ≠ d := by
  intro d htwo
  let r := S.rotation.rotation
  have hxa : d.fst ≠ d.snd := d.snd_ne_fst.symm
  have hxb : d.fst ≠ (r d).snd := by
    have hr : (r d).fst = d.fst :=
      S.rotation.rotation_fst d
    rw [← hr]
    exact (r d).snd_ne_fst.symm
  obtain ⟨z, hz, hza, hzb⟩ :=
    exists_adj_avoiding_pair_of_threeVertexConnected hG
      d.fst d.snd (r d).snd hxa hxb
  let e : G.Dart := ⟨(d.fst, z), hz⟩
  have hcyc : r.SameCycle d e :=
    S.rotation.sameCycle_rotation_of_fst_eq (by rfl)
  obtain ⟨n, hn⟩ := hcyc.exists_nat_pow_eq
  have hperiod (k : ℕ) :
      (r ^ k) d = d ∨ (r ^ k) d = r d := by
    induction k with
    | zero =>
        left
        simp
    | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        rcases ih with ih | ih
        · right
          rw [ih]
        · left
          rw [ih]
          exact htwo
  rcases hperiod n with h | h
  · have heq : d = e := h.symm.trans hn
    have hze : z = d.snd := by
      have he := congrArg (fun q : G.Dart => q.snd) heq
      simpa [e] using he.symm
    exact hza hze
  · have heq : r d = e := h.symm.trans hn
    have hze : z = (r d).snd := by
      have he := congrArg (fun q : G.Dart => q.snd) heq
      simpa [e] using he.symm
    exact hzb hze

/-- The opposite facial boundaries of an edge are distinct without an
additional no-two-cycle hypothesis. -/
theorem opposite_boundaryEdges_ne_of_threeVertexConnected
    (hG : ThreeVertexConnected G)
    (S : SphericalRotationSystem G) :
    ∀ d : G.Dart,
      boundaryEdges S.rotation (S.rotation.faceOfDart d) ≠
        boundaryEdges S.rotation (S.rotation.faceOfDart d.symm) :=
          opposite_boundaryEdges_ne_of_rotation_no_two_cycle hG S
    (rotation_no_two_cycle_of_threeVertexConnected hG S)

/-- Whitney uniqueness follows if every face of `S` has a face of `T` with the same
undirected boundary. -/
theorem whitney_unique_of_boundary_matching
    (hG : ThreeVertexConnected G)
    (S T : SphericalRotationSystem G)
    (hMatch : ∀ f : S.rotation.Face,
      ∃ g : T.rotation.Face,
        boundaryEdges S.rotation f = boundaryEdges T.rotation g) :
    T.rotation.rotation = S.rotation.rotation ∨
      T.rotation.rotation = S.rotation.rotation⁻¹ :=
        whitney_unique_of_boundary_matching_and_no_two_cycle hG S T hMatch
    (rotation_no_two_cycle_of_threeVertexConnected hG S)

/-- The unoriented boundary edge set determines a unique face of a
three-vertex-connected spherical embedding. -/
theorem boundaryEdges_injective_of_threeVertexConnected
    (hG : ThreeVertexConnected G)
    (S : SphericalRotationSystem G) :
    Function.Injective (boundaryEdges S.rotation) := by
  intro f g hEdges
  obtain ⟨d⟩ := boundaryDart_nonempty S.rotation f
  rcases face_orbit_dichotomy_of_same_boundaryEdges
      hG S S f g hEdges with hSame | hReverse
  · have hdg : S.rotation.faceOfDart d.1 = g :=
      (hSame d.1).mp d.2
    exact d.2.symm.trans hdg
  · have hdg : S.rotation.faceOfDart d.1.symm = g :=
      (hReverse d.1).mp d.2
    have hOpp := opposite_boundaryEdges_ne_of_threeVertexConnected
      hG S d.1
    have hBad :
        boundaryEdges S.rotation
            (S.rotation.faceOfDart d.1) =
          boundaryEdges S.rotation
            (S.rotation.faceOfDart d.1.symm) := by
      calc
        boundaryEdges S.rotation
            (S.rotation.faceOfDart d.1) =
              boundaryEdges S.rotation f := by rw [d.2]
        _ = boundaryEdges S.rotation g := hEdges
        _ = boundaryEdges S.rotation
              (S.rotation.faceOfDart d.1.symm) := by rw [hdg]
    exact False.elim (hOpp hBad)

/-- A face of the second rotation matching a given boundary is unique. -/
theorem existsUnique_matching_face_of_exists
    (hG : ThreeVertexConnected G)
    (S T : SphericalRotationSystem G)
    (f : S.rotation.Face)
    (h : ∃ g : T.rotation.Face,
      boundaryEdges S.rotation f = boundaryEdges T.rotation g) :
    ∃! g : T.rotation.Face,
      boundaryEdges S.rotation f = boundaryEdges T.rotation g := by
  obtain ⟨g, hg⟩ := h
  refine ⟨g, hg, ?_⟩
  intro g' hg'
  exact boundaryEdges_injective_of_threeVertexConnected hG T
    (hg'.symm.trans hg)

end FaceOrbit
end Whitney
end GraphFormalization

end

/-! ## Facial boundaries are induced -/

section

/-!
Split the two endpoints of a hypothetical facial chord and apply Euler's bound to
the resulting rotation.
-/

namespace GraphFormalization.Whitney.FaceOrbit

open _root_.SimpleGraph

theorem swap_separates {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) {a b : α} (hab : a ≠ b)
    (hs : σ.SameCycle a b) :
    ¬ (Equiv.swap a b * σ).SameCycle a b := by
  classical
  let τ := Equiv.swap a b * σ
  have ha : σ a ≠ a := fun h => hab (hs.eq_of_left h)
  have hb : σ b ≠ b := fun h => hab (hs.eq_of_right h)
  intro ht
  by_cases hta : τ a = a
  · exact hab (ht.eq_of_left hta)
  by_cases htb : τ b = b
  · exact hab (ht.eq_of_right htb)
  have hc := Equiv.Perm.card_cycleFactors_add_one_swap_mul σ ha hb hab hs hta htb
  have hd := Equiv.Perm.card_cycleFactors_add_one_swap_mul τ hta htb hab ht
    (by simpa [τ, ← mul_assoc] using ha)
    (by simpa [τ, ← mul_assoc] using hb)
  have hcancel : Equiv.swap a b * τ = σ := by simp [τ, ← mul_assoc]
  rw [hcancel] at hd
  change σ.cycleFactorsFinset.card + 1 = τ.cycleFactorsFinset.card at hc
  omega

theorem swap_joins {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) {a b : α} (ha : σ a ≠ a) (hb : σ b ≠ b)
    (hs : ¬ σ.SameCycle a b)
    (ht : ∀ x, (Equiv.swap a b * σ) x ≠ x) :
    (Equiv.swap a b * σ).SameCycle a b := by
  classical
  by_contra hn
  have hc := Equiv.Perm.card_cycleFactors_swap_mul_add_one σ ha hb hs
  have hd := Equiv.Perm.card_cycleFactors_swap_mul_add_one
    (Equiv.swap a b * σ) (ht a) (ht b) hn
  simp only [← mul_assoc, Equiv.swap_mul_self, one_mul] at hd
  omega

theorem swap_preserves_cycle {α : Type*} [Finite α] [DecidableEq α]
    (σ : Equiv.Perm α) {a b x y : α}
    (hs : (Equiv.swap a b * σ).SameCycle a b)
    (hxy : σ.SameCycle x y) : (Equiv.swap a b * σ).SameCycle x y := by
  let τ := Equiv.swap a b * σ
  have hstep : ∀ z, τ.SameCycle z (σ z) := by
    intro z
    have hnext := (Equiv.Perm.SameCycle.refl τ z).apply_right
    by_cases ha : σ z = a
    · have hn : τ.SameCycle z b := by simpa [τ, Equiv.Perm.mul_apply, ha] using hnext
      rw [ha]
      exact hn.trans hs.symm
    by_cases hb : σ z = b
    · have hn : τ.SameCycle z a := by simpa [τ, Equiv.Perm.mul_apply, hb] using hnext
      rw [hb]
      exact hn.trans hs
    · simpa [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne ha hb] using hnext
  obtain ⟨n, hn⟩ := hxy.exists_nat_pow_eq
  have hpow : ∀ n : ℕ, τ.SameCycle x ((σ ^ n) x) := by
    intro n
    induction n with
    | zero => exact Equiv.Perm.SameCycle.refl τ x
    | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact ih.trans (hstep _)
  simpa only [hn] using hpow n

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A genuine split strictly increases the number of active vertices,
including when one of the new rotation cycles is a singleton. -/
theorem splitVertexGraph_support_ncard_lt
    (R : RotationSystem G) (p q : G.Dart)
    (hv : p.fst = q.fst) (hpq : p ≠ q) :
    G.support.ncard < (splitVertexGraph R p q hv).support.ncard := by
  classical
  have hsep : splitVertexOfDart R p q p ≠ splitVertexOfDart R p q q := by
    intro h
    exact swap_separates R.rotation hpq ((R.sameCycle_iff_fst_eq p q).2 hv)
      (Quotient.exact h)
  have hcard := Fintype.card_lt_of_surjective_not_injective
    (splitVertexToOldSupport R p q hv)
    (splitVertexToOldSupport_surjective R p q hv) (by
      intro hi
      apply hsep
      apply hi
      exact Subtype.ext hv)
  rw [splitVertexGraph_support_eq_univ, Set.ncard_univ]
  simpa only [Fintype.card_eq_nat_card, Nat.card_coe_set_eq] using hcard

/-- The endpoints of a facial chord separate the remaining graph. -/
theorem facialChord_delete_pair_not_connected
    (S : SphericalRotationSystem G) (f : S.rotation.Face) (e : G.Dart)
    (hc : IsFacialChord S.rotation f e) :
    ¬ (deleteVertices G {e.fst, e.snd}).Connected := by
  classical
  intro hdelete
  obtain ⟨a, ha⟩ := hc.1
  obtain ⟨b, hb⟩ := hc.2.1
  let R := S.rotation
  have houtside := facialChord_ne_boundaryFace R f a e hc
  have hae : a.1 ≠ e := fun h => houtside.1 (h ▸ a.2)
  have hbs : b.1 ≠ e.symm := fun h => houtside.2 (h ▸ b.2)
  let c := R.facePerm e
  have hcsource : c.fst = e.snd := R.facePerm_fst e
  have hbc : b.1 ≠ c := by
    intro h
    apply houtside.1
    exact (R.faceOfDart_facePerm e).symm.trans
      ((congrArg R.faceOfDart h).symm.trans b.2)
  -- Cut the chord endpoints at the chosen facial corners.
  let H := splitVertexGraph R a.1 e ha
  let T := splitRotationSystem R a.1 e ha
  let E₁ := splitDartEquiv R a.1 e ha
  have hfst : ∀ d t : G.Dart, (E₁ d).fst = (E₁ t).fst → d.fst = t.fst := by
    intro d t h
    exact splitRotation_sameCycle_fst R a.1 e ha (Quotient.exact h)
  have hv : (E₁ b.1).fst = (E₁ c).fst :=
    splitVertexOfDart_eq_of_fst_ne R a.1 e b.1 c ha
      (hb.trans hcsource.symm) (by rw [hb, ha]; exact e.snd_ne_fst)
  let K := splitVertexGraph T (E₁ b.1) (E₁ c) hv
  let U := splitRotationSystem T (E₁ b.1) (E₁ c) hv
  let E₂ := splitDartEquiv T (E₁ b.1) (E₁ c) hv
  let E := E₁.trans E₂
  let D : G.Dart → SplitVertex T (E₁ b.1) (E₁ c) := fun d => (E d).fst
  have hEsymm : ∀ d, E d.symm = (E d).symm := by
    intro d
    exact (congrArg E₂ (splitDartMap_symm R a.1 e ha d)).trans
      (splitDartMap_symm T (E₁ b.1) (E₁ c) hv (E₁ d))
  have hAdj : ∀ d, K.Adj (D d) (D d.symm) := by
    intro d
    change K.Adj (E d).fst (E d.symm).fst
    rw [hEsymm]
    exact (E d).adj
  have haway : ∀ d t : G.Dart, d.fst = t.fst →
      d.fst ≠ e.fst → d.fst ≠ e.snd → D d = D t := by
    intro d t hdt hdx hdy
    apply splitVertexOfDart_eq_of_fst_ne T (E₁ b.1) (E₁ c) (E₁ d) (E₁ t) hv
    · exact splitVertexOfDart_eq_of_fst_ne R a.1 e d t ha hdt (by rwa [ha])
    · intro h
      exact hdy ((hfst d b.1 h).trans hb)
  let t := splitRotationPerm R a.1 e e
  have ht : t.fst = e.fst := splitRotationPerm_fst R a.1 e ha e
  have hte : t ≠ e := by
    intro h
    have hrot : R.rotation e = a.1 := by
      have hh := congrArg (Equiv.swap a.1 e) h
      simpa [t, splitRotationPerm, Equiv.Perm.mul_apply] using hh
    apply houtside.2
    exact (R.faceOfDart_facePerm e.symm).symm.trans
      ((congrArg R.faceOfDart (by
        simpa [RotationSystem.facePerm_apply] using hrot)).trans a.2)
  have hDt : D t = D e := by
    have htb : E₁ t ≠ E₁ b.1 := by
      intro h
      have hh : t.fst = b.1.fst :=
        congrArg (fun d : G.Dart => d.fst) (E₁.injective h)
      exact e.fst_ne_snd (ht.symm.trans (hh.trans hb))

    have htc : E₁ t ≠ E₁ c := by
      intro h
      have hh : t.fst = c.fst :=
        congrArg (fun d : G.Dart => d.fst) (E₁.injective h)
      exact e.fst_ne_snd (ht.symm.trans (hh.trans hcsource))
    have hrot : U.rotation (E e) = E t := by
      rw [show U.rotation (E e) = E₂ (splitRotationPerm T (E₁ b.1) (E₁ c) (E₁ e))
        from splitRotationTransport_apply T (E₁ b.1) (E₁ c) hv (E₁ e)]
      change E₂ (Equiv.swap (E₁ b.1) (E₁ c) (T.rotation (E₁ e))) = E₂ (E₁ t)
      rw [show T.rotation (E₁ e) = E₁ t from splitRotationTransport_apply R a.1 e ha e]
      rw [Equiv.swap_apply_of_ne_of_ne htb htc]
    exact (congrArg (fun d : K.Dart => d.fst) hrot).symm.trans (U.rotation_fst (E e))
  have hDb : D b.1 = D e.symm := by
    have hrot : U.rotation (E e.symm) = E b.1 := by
      rw [show U.rotation (E e.symm) = E₂ (splitRotationPerm T (E₁ b.1) (E₁ c) (E₁ e.symm))
        from splitRotationTransport_apply T (E₁ b.1) (E₁ c) hv (E₁ e.symm)]
      change E₂ (Equiv.swap (E₁ b.1) (E₁ c) (T.rotation (E₁ e.symm))) = E₂ (E₁ b.1)
      have hfirst : T.rotation (E₁ e.symm) = E₁ c := by
        rw [show T.rotation (E₁ e.symm) = E₁ (splitRotationPerm R a.1 e e.symm)
          from splitRotationTransport_apply R a.1 e ha e.symm]
        rw [splitRotationPerm_apply_eq_of_fst_ne R a.1 e e.symm ha
          (by change e.snd ≠ a.1.fst; rw [ha]; exact e.snd_ne_fst)]
        rfl
      rw [hfirst, Equiv.swap_apply_right]
    exact (congrArg (fun d : K.Dart => d.fst) hrot).symm.trans (U.rotation_fst (E e.symm))
  -- Even a new vertex incident with the chord has an edge to an unchanged vertex.
  have hreach : ∀ d : G.Dart, ∃ z : G.Dart,
      z.fst ≠ e.fst ∧ z.fst ≠ e.snd ∧ K.Reachable (D d) (D z) := by
    intro d
    by_cases hdx : d.fst = e.fst
    · by_cases hdy : d.snd = e.snd
      · have hde : d = e := Dart.ext _ _ (Prod.ext hdx hdy)
        subst d
        refine ⟨t.symm, ?_, ?_, ?_⟩
        · change t.snd ≠ e.fst
          rw [← ht]
          exact t.snd_ne_fst
        · intro h
          exact hte (Dart.ext _ _ (Prod.ext ht h))
        · rw [← hDt]
          exact (hAdj t).reachable
      · refine ⟨d.symm, ?_, hdy, (hAdj d).reachable⟩
        change d.snd ≠ e.fst
        rw [← hdx]
        exact d.snd_ne_fst
    · by_cases hdy : d.fst = e.snd
      · by_cases hds : d.snd = e.fst
        · have hde : d = e.symm := Dart.ext _ _ (Prod.ext hdy hds)
          subst d
          refine ⟨b.1.symm, ?_, ?_, ?_⟩
          · intro h
            exact hbs (Dart.ext _ _ (Prod.ext hb h))
          · change b.1.snd ≠ e.snd
            rw [← hb]
            exact b.1.snd_ne_fst
          · rw [← hDb]
            exact (hAdj b.1).reachable
        · refine ⟨d.symm, hds, ?_, (hAdj d).reachable⟩
          change d.snd ≠ e.snd
          rw [← hdy]
          exact d.snd_ne_fst
      · exact ⟨d, hdx, hdy, Reachable.refl _⟩
  have hmid : ∀ d z : G.Dart,
      d.fst ≠ e.fst → d.fst ≠ e.snd → z.fst ≠ e.fst → z.fst ≠ e.snd →
      K.Reachable (D d) (D z) := by
    intro d z hdx hdy hzx hzy
    let A := deleteVertices G {e.fst, e.snd}
    let x : {v : V // v ∉ ({e.fst, e.snd} : Finset V)} := ⟨d.fst, by simp [hdx, hdy]⟩
    let y : {v : V // v ∉ ({e.fst, e.snd} : Finset V)} := ⟨z.fst, by simp [hzx, hzy]⟩
    have hxy : Relation.ReflTransGen A.Adj x y :=
      (A.reachable_iff_reflTransGen x y).1 (hdelete x y)
    have hlift : ∀ {v w : {v : V // v ∉ ({e.fst, e.snd} : Finset V)}},
        Relation.ReflTransGen A.Adj v w → ∀ d z : G.Dart,
        d.fst = v.1 → z.fst = w.1 → K.Reachable (D d) (D z) := by
      intro v w h
      induction h with
      | refl =>
          intro d z hd hz
          have hn : v.1 ≠ e.fst ∧ v.1 ≠ e.snd := by simpa using v.2
          rw [haway d z (hd.trans hz.symm) (hd ▸ hn.1) (hd ▸ hn.2)]
      | @tail w w' hvw hww ih =>
          intro d z hd hz
          let r : G.Dart := ⟨(w.1, w'.1), hww⟩
          have hn : w'.1 ≠ e.fst ∧ w'.1 ≠ e.snd := by simpa using w'.2
          have heq : D r.symm = D z := haway r.symm z hz.symm hn.1 hn.2
          exact (ih d r hd rfl).trans (by rw [← heq]; exact (hAdj r).reachable)
    exact hlift hxy d z rfl rfl
  have hconn : PreconnectedOnSupport K := by
    intro x y hx hy
    obtain ⟨x', rfl⟩ := Quotient.exists_rep x
    obtain ⟨y', rfl⟩ := Quotient.exists_rep y
    obtain ⟨d, rfl⟩ := E₁.surjective x'
    obtain ⟨z, rfl⟩ := E₁.surjective y'
    obtain ⟨d', hdx, hdy, hd⟩ := hreach d
    obtain ⟨z', hzx, hzy, hz⟩ := hreach z
    exact hd.trans ((hmid d' z' hdx hdy hzx hzy).trans hz.symm)
  -- The first cut merges two faces; the second splits the merged face.
  have hsep : ¬ R.facePerm.SameCycle a.1 e := by
    intro h
    exact houtside.1 ((sameCycle_iff_faceOfDart_eq R a.1 e).1 h |>.symm.trans a.2)
  have hnofix := swap_facePerm_apply_ne_self R a.1 e ha
  have hmerge := swap_joins R.facePerm (R.facePerm_apply_ne_self a.1)
    (R.facePerm_apply_ne_self e) hsep hnofix
  have hsame : T.facePerm.SameCycle (E₁ b.1) (E₁ c) := by
    apply (Equiv.Perm.sameCycle_equiv_iff E₁ (Equiv.swap a.1 e * R.facePerm) T.facePerm
      (fun d => (splitRotationSystem_facePerm_apply R a.1 e ha d).symm) b.1 c).1
    have hab : R.facePerm.SameCycle a.1 b.1 :=
      (sameCycle_iff_faceOfDart_eq R a.1 b.1).2 (a.2.trans b.2.symm)
    have hec : R.facePerm.SameCycle e c := (Equiv.Perm.SameCycle.refl R.facePerm e).apply_right
    exact (swap_preserves_cycle R.facePerm hmerge hab).symm.trans
      (hmerge.trans (swap_preserves_cycle R.facePerm hmerge hec))
  have hfaces₁ : Nat.card T.Face + 1 = Nat.card R.Face := by
    rw [← Nat.card_congr (splitFaceEquiv R a.1 e ha)]
    rw [Equiv.Perm.card_sameCycleQuotient_eq_cycleFactors _ hnofix,
      Equiv.Perm.card_sameCycleQuotient_eq_cycleFactors _ R.facePerm_apply_ne_self]
    exact Equiv.Perm.card_cycleFactors_swap_mul_add_one R.facePerm
      (R.facePerm_apply_ne_self a.1) (R.facePerm_apply_ne_self e) hsep
  have hfaces₂ : Nat.card U.Face = Nat.card T.Face + 1 := by
    have hh := swap_facePerm_orbit_card_add_one T (E₁ b.1) (E₁ c)
      (fun h => hbc (E₁.injective h)) hv hsame
    exact (Nat.card_congr (splitFaceEquiv T (E₁ b.1) (E₁ c) hv)).symm.trans hh.symm
  -- More vertices, the same edges and faces, and connectedness contradict Euler.
  have hv₁ := splitVertexGraph_support_ncard_lt R a.1 e ha hae
  have hv₂ := splitVertexGraph_support_ncard_ge T (E₁ b.1) (E₁ c) hv
  have he₁ := splitVertexGraph_edgeFinset_card R a.1 e ha
  have he₂ := splitVertexGraph_edgeFinset_card T (E₁ b.1) (E₁ c) hv
  have hEuler := U.euler_le_of_preconnectedOnSupport hconn
  have hOld := S.euler_edgeFinset
  change G.support.ncard < H.support.ncard at hv₁
  change H.support.ncard ≤ K.support.ncard at hv₂
  simp only [SimpleGraph.edgeFinset_card,
    Fintype.card_eq_nat_card] at he₁ he₂
  change Nat.card H.edgeSet = Nat.card G.edgeSet at he₁
  change Nat.card K.edgeSet = Nat.card H.edgeSet at he₂

  simp only [SimpleGraph.edgeFinset_card,
    RotationSystem.faceCard,
    Fintype.card_eq_nat_card] at hEuler hOld
  change K.support.ncard + Nat.card U.Face ≤
    Nat.card K.edgeSet + 2 at hEuler
  change Nat.card G.edgeSet + 2 =
    G.support.ncard + Nat.card R.Face at hOld
  omega

/-- A face of a three-connected spherical rotation has no chord. -/
theorem not_isFacialChord_of_threeVertexConnected
    (hG : ThreeVertexConnected G) (S : SphericalRotationSystem G)
    (f : S.rotation.Face) (e : G.Dart) :
    ¬ IsFacialChord S.rotation f e := by
  intro hc
  exact facialChord_delete_pair_not_connected S f e hc (hG.delete_pair e.fst e.snd)

/-- Every facial boundary is an induced cycle. -/
theorem faceBoundaryWalk_isInduced_of_threeVertexConnected
    (hG : ThreeVertexConnected G) (S : SphericalRotationSystem G)
    (f : S.rotation.Face) (d : S.rotation.BoundaryDart f) :
    IsInducedCycleWalk G (faceBoundaryWalk S.rotation f d) :=
  (faceBoundaryWalk_isInduced_iff_noFacialChords hG S f d).2
    (not_isFacialChord_of_threeVertexConnected hG S f)

end GraphFormalization.Whitney.FaceOrbit

end

/-! ## Facial boundaries are nonseparating -/

section

/-!
Intersections of distinct faces constrain how vertices outside a fixed face
connect after deletion of its boundary.
-/

/-! ## Intersections of distinct faces -/

namespace GraphFormalization.Whitney.FaceOrbit
open _root_.SimpleGraph
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Two distinct common vertices of distinct faces must be adjacent. -/
theorem adj_of_mem_two_boundaryVertices
    (hG : ThreeVertexConnected G) (S : SphericalRotationSystem G)
    {f g : S.rotation.Face} (hfg : f ≠ g) {x y : V} (hxy : x ≠ y)
    (hxf : x ∈ boundaryVertices S.rotation f)
    (hxg : x ∈ boundaryVertices S.rotation g)
    (hyf : y ∈ boundaryVertices S.rotation f)
    (hyg : y ∈ boundaryVertices S.rotation g) : G.Adj x y := by
  classical
  by_contra hn
  obtain ⟨a, hax⟩ := hxf
  obtain ⟨e', hex⟩ := hxg
  obtain ⟨b, hb⟩ := hyf
  obtain ⟨c', hcsource⟩ := hyg
  let R := S.rotation
  let e := e'.1
  let c := c'.1
  have ha : a.1.fst = e.fst := hax.trans hex.symm
  have hae : a.1 ≠ e := by
    intro h
    exact hfg (a.2.symm.trans ((congrArg R.faceOfDart h).trans e'.2))
  have hbc : b.1 ≠ c := by
    intro h
    exact hfg (b.2.symm.trans ((congrArg R.faceOfDart h).trans c'.2))
  let H := splitVertexGraph R a.1 e ha
  let T := splitRotationSystem R a.1 e ha
  let E₁ := splitDartEquiv R a.1 e ha
  have hfst : ∀ d t : G.Dart, (E₁ d).fst = (E₁ t).fst → d.fst = t.fst := by
    intro d t h
    exact splitRotation_sameCycle_fst R a.1 e ha (Quotient.exact h)
  have hv : (E₁ b.1).fst = (E₁ c).fst :=
    splitVertexOfDart_eq_of_fst_ne R a.1 e b.1 c ha
      (hb.trans hcsource.symm) (by rw [hb, hax]; exact hxy.symm)
  let K := splitVertexGraph T (E₁ b.1) (E₁ c) hv
  let U := splitRotationSystem T (E₁ b.1) (E₁ c) hv
  let E₂ := splitDartEquiv T (E₁ b.1) (E₁ c) hv
  let E := E₁.trans E₂
  let D : G.Dart → SplitVertex T (E₁ b.1) (E₁ c) := fun d => (E d).fst
  have hEsymm : ∀ d, E d.symm = (E d).symm := by
    intro d
    exact (congrArg E₂ (splitDartMap_symm R a.1 e ha d)).trans
      (splitDartMap_symm T (E₁ b.1) (E₁ c) hv (E₁ d))
  have hAdj : ∀ d, K.Adj (D d) (D d.symm) := by
    intro d
    change K.Adj (E d).fst (E d.symm).fst
    rw [hEsymm]
    exact (E d).adj
  have haway : ∀ d t : G.Dart, d.fst = t.fst →
      d.fst ≠ x → d.fst ≠ y → D d = D t := by
    intro d t hdt hdx hdy
    apply splitVertexOfDart_eq_of_fst_ne T (E₁ b.1) (E₁ c) (E₁ d) (E₁ t) hv
    · exact splitVertexOfDart_eq_of_fst_ne R a.1 e d t ha hdt (by rwa [hax])
    · intro h
      exact hdy ((hfst d b.1 h).trans hb)
  -- No edge joins the two cut vertices, so every split vertex reaches an unchanged one.
  have hreach : ∀ d : G.Dart, ∃ z : G.Dart,
      z.fst ≠ x ∧ z.fst ≠ y ∧ K.Reachable (D d) (D z) := by
    intro d
    by_cases hdx : d.fst = x
    · refine ⟨d.symm, ?_, ?_, (hAdj d).reachable⟩
      · change d.snd ≠ x
        rw [← hdx]
        exact d.snd_ne_fst
      · intro hdy
        change d.snd = y at hdy
        exact hn (by simpa only [hdx, hdy] using d.adj)
    · by_cases hdy : d.fst = y
      · refine ⟨d.symm, ?_, ?_, (hAdj d).reachable⟩
        · intro hds
          change d.snd = x at hds
          exact hn (by simpa only [hdy, hds] using d.adj.symm)
        · change d.snd ≠ y
          rw [← hdy]
          exact d.snd_ne_fst
      · exact ⟨d, hdx, hdy, Reachable.refl _⟩
  have hmid : ∀ d z : G.Dart,
      d.fst ≠ x → d.fst ≠ y → z.fst ≠ x → z.fst ≠ y →
      K.Reachable (D d) (D z) := by
    intro d z hdx hdy hzx hzy
    let A := deleteVertices G {x, y}
    let xx : {v : V // v ∉ ({x, y} : Finset V)} := ⟨d.fst, by simp [hdx, hdy]⟩
    let yy : {v : V // v ∉ ({x, y} : Finset V)} := ⟨z.fst, by simp [hzx, hzy]⟩
    have hxy : Relation.ReflTransGen A.Adj xx yy :=
      (A.reachable_iff_reflTransGen xx yy).1 (hG.delete_pair x y xx yy)
    have hlift : ∀ {v w : {v : V // v ∉ ({x, y} : Finset V)}},
        Relation.ReflTransGen A.Adj v w → ∀ d z : G.Dart,
        d.fst = v.1 → z.fst = w.1 → K.Reachable (D d) (D z) := by
      intro v w h
      induction h with
      | refl =>
          intro d z hd hz
          have hn : v.1 ≠ x ∧ v.1 ≠ y := by simpa using v.2
          rw [haway d z (hd.trans hz.symm) (hd ▸ hn.1) (hd ▸ hn.2)]
      | @tail w w' hvw hww ih =>
          intro d z hd hz
          let r : G.Dart := ⟨(w.1, w'.1), hww⟩
          have hn : w'.1 ≠ x ∧ w'.1 ≠ y := by simpa using w'.2
          have heq : D r.symm = D z := haway r.symm z hz.symm hn.1 hn.2
          exact (ih d r hd rfl).trans (by rw [← heq]; exact (hAdj r).reachable)
    exact hlift hxy d z rfl rfl
  have hconn : PreconnectedOnSupport K := by
    intro x y hx hy
    obtain ⟨x', rfl⟩ := Quotient.exists_rep x
    obtain ⟨y', rfl⟩ := Quotient.exists_rep y
    obtain ⟨d, rfl⟩ := E₁.surjective x'
    obtain ⟨z, rfl⟩ := E₁.surjective y'
    obtain ⟨d', hdx, hdy, hd⟩ := hreach d
    obtain ⟨z', hzx, hzy, hz⟩ := hreach z
    exact hd.trans ((hmid d' z' hdx hdy hzx hzy).trans hz.symm)
  have hsep : ¬ R.facePerm.SameCycle a.1 e := by
    intro h
    exact hfg (a.2.symm.trans (((sameCycle_iff_faceOfDart_eq R a.1 e).1 h).trans e'.2))
  have hnofix := swap_facePerm_apply_ne_self R a.1 e ha
  have hmerge := swap_joins R.facePerm (R.facePerm_apply_ne_self a.1)
    (R.facePerm_apply_ne_self e) hsep hnofix
  have hsame : T.facePerm.SameCycle (E₁ b.1) (E₁ c) := by
    apply (Equiv.Perm.sameCycle_equiv_iff E₁ (Equiv.swap a.1 e * R.facePerm) T.facePerm
      (fun d => (splitRotationSystem_facePerm_apply R a.1 e ha d).symm) b.1 c).1
    have hab : R.facePerm.SameCycle a.1 b.1 :=
      (sameCycle_iff_faceOfDart_eq R a.1 b.1).2 (a.2.trans b.2.symm)
    have hec : R.facePerm.SameCycle e c :=
      (sameCycle_iff_faceOfDart_eq R e c).2 (e'.2.trans c'.2.symm)
    exact (swap_preserves_cycle R.facePerm hmerge hab).symm.trans
      (hmerge.trans (swap_preserves_cycle R.facePerm hmerge hec))
  have hfaces₁ : Nat.card T.Face + 1 = Nat.card R.Face := by
    rw [← Nat.card_congr (splitFaceEquiv R a.1 e ha)]
    rw [Equiv.Perm.card_sameCycleQuotient_eq_cycleFactors _ hnofix,
      Equiv.Perm.card_sameCycleQuotient_eq_cycleFactors _ R.facePerm_apply_ne_self]
    exact Equiv.Perm.card_cycleFactors_swap_mul_add_one R.facePerm
      (R.facePerm_apply_ne_self a.1) (R.facePerm_apply_ne_self e) hsep
  have hfaces₂ : Nat.card U.Face = Nat.card T.Face + 1 := by
    have hh := swap_facePerm_orbit_card_add_one T (E₁ b.1) (E₁ c)
      (fun h => hbc (E₁.injective h)) hv hsame
    exact (Nat.card_congr (splitFaceEquiv T (E₁ b.1) (E₁ c) hv)).symm.trans hh.symm
  -- More vertices, the same edges and faces, and connectedness contradict Euler.
  have hv₁ := splitVertexGraph_support_ncard_lt R a.1 e ha hae
  have hv₂ := splitVertexGraph_support_ncard_ge T (E₁ b.1) (E₁ c) hv
  have he₁ := splitVertexGraph_edgeFinset_card R a.1 e ha
  have he₂ := splitVertexGraph_edgeFinset_card T (E₁ b.1) (E₁ c) hv
  have hEuler := U.euler_le_of_preconnectedOnSupport hconn
  have hOld := S.euler_edgeFinset
  change G.support.ncard < H.support.ncard at hv₁
  change H.support.ncard ≤ K.support.ncard at hv₂
  simp only [SimpleGraph.edgeFinset_card, Fintype.card_eq_nat_card] at he₁ he₂
  change Nat.card H.edgeSet = Nat.card G.edgeSet at he₁
  change Nat.card K.edgeSet = Nat.card H.edgeSet at he₂
  simp only [SimpleGraph.edgeFinset_card, RotationSystem.faceCard,
    Fintype.card_eq_nat_card] at hEuler hOld
  change K.support.ncard + Nat.card U.Face ≤ Nat.card K.edgeSet + 2 at hEuler
  change Nat.card G.edgeSet + 2 = G.support.ncard + Nat.card R.Face at hOld
  omega

/-- Distinct faces cannot share two distinct edges incident with one vertex. -/
theorem eq_of_two_common_edges_at_vertex
    (hG : ThreeVertexConnected G) (S : SphericalRotationSystem G)
    {f g : S.rotation.Face} (hfg : f ≠ g)
    (d q : G.Dart) (hv : d.fst = q.fst)
    (hdf : d.edge ∈ boundaryEdges S.rotation f)
    (hdg : d.edge ∈ boundaryEdges S.rotation g)
    (hqf : q.edge ∈ boundaryEdges S.rotation f)
    (hqg : q.edge ∈ boundaryEdges S.rotation g) : d = q := by
  by_contra hdq
  let R := S.rotation
  have hcorner : ∀ (k : R.Face), R.faceOfDart d = k →
      R.faceOfDart q.symm = k → R.rotation q = d := by
    intro k hd hq
    have hnext : R.faceOfDart (R.rotation q) = k := by
      simpa only [RotationSystem.facePerm_apply, Dart.symm_symm] using
        (R.faceOfDart_facePerm q.symm).trans hq
    have he : (⟨R.rotation q, hnext⟩ : R.BoundaryDart k) = ⟨d, hd⟩ :=
      firstEndpoint_injective_of_threeVertexConnected hG S k
        ((R.rotation_fst q).trans hv.symm)
    exact congrArg Subtype.val he
  have hother : ∀ (k : R.Face), R.faceOfDart d = k →
      q.edge ∈ boundaryEdges R k → R.faceOfDart q.symm = k := by
    intro k hd hq
    rcases (edge_mem_boundaryEdges_iff_faceOfDart R k q).1 hq with hq | hq
    · have he : (⟨d, hd⟩ : R.BoundaryDart k) = ⟨q, hq⟩ :=
        firstEndpoint_injective_of_threeVertexConnected hG S k hv
      exact (hdq (congrArg Subtype.val he)).elim
    · exact hq
  have hfinish : ∀ (f g : R.Face), f ≠ g →
      R.faceOfDart d = f → R.faceOfDart d.symm = g →
      q.edge ∈ boundaryEdges R f → q.edge ∈ boundaryEdges R g → False := by
    intro f g hfg hd hds hqf hqg
    have hqs := hother f hd hqf
    have hq : R.faceOfDart q = g := by
      rcases (edge_mem_boundaryEdges_iff_faceOfDart R g q).1 hqg with h | h
      · exact h
      · exact (hfg (hqs.symm.trans h)).elim
    have hrotq := hcorner f hd hqs
    have hnext : R.faceOfDart (R.rotation d) = g := by
      simpa only [RotationSystem.facePerm_apply, Dart.symm_symm] using
        (R.faceOfDart_facePerm d.symm).trans hds
    have he : (⟨R.rotation d, hnext⟩ : R.BoundaryDart g) = ⟨q, hq⟩ :=
      firstEndpoint_injective_of_threeVertexConnected hG S g
        ((R.rotation_fst d).trans hv)
    have hrotd : R.rotation d = q := congrArg Subtype.val he
    exact rotation_no_two_cycle_of_threeVertexConnected hG S d
      ((congrArg R.rotation hrotd).trans hrotq)
  rcases (edge_mem_boundaryEdges_iff_faceOfDart R f d).1 hdf with hd | hd
  · have hds : R.faceOfDart d.symm = g := by
      rcases (edge_mem_boundaryEdges_iff_faceOfDart R g d).1 hdg with h | h
      · exact (hfg (hd.symm.trans h)).elim
      · exact h
    exact hfinish f g hfg hd hds hqf hqg
  · have hdg' : R.faceOfDart d = g := by
      rcases (edge_mem_boundaryEdges_iff_faceOfDart R g d).1 hdg with h | h
      · exact h
      · exact (hfg (hd.symm.trans h)).elim
    exact hfinish g f hfg.symm hdg' hd hqg hqf

/-- If two distinct faces share distinct vertices, their vertex intersection is
exactly the endpoints of a common edge. -/
theorem boundaryVertices_inter_eq_pair
    (hG : ThreeVertexConnected G) (S : SphericalRotationSystem G)
    {f g : S.rotation.Face} (hfg : f ≠ g) {x y : V} (hxy : x ≠ y)
    (hx : x ∈ boundaryVertices S.rotation f ∩ boundaryVertices S.rotation g)
    (hy : y ∈ boundaryVertices S.rotation f ∩ boundaryVertices S.rotation g) :
    boundaryVertices S.rotation f ∩ boundaryVertices S.rotation g = {x, y} ∧
      s(x, y) ∈ boundaryEdges S.rotation f ∩ boundaryEdges S.rotation g := by
  have hadj := adj_of_mem_two_boundaryVertices hG S hfg hxy hx.1 hx.2 hy.1 hy.2
  have hedge : ∀ {k : S.rotation.Face} {u v : V},
      u ∈ boundaryVertices S.rotation k → v ∈ boundaryVertices S.rotation k →
      G.Adj u v → s(u, v) ∈ boundaryEdges S.rotation k := by
    intro k u v hu hv huv
    by_contra hn
    exact not_isFacialChord_of_threeVertexConnected hG S k ⟨(u, v), huv⟩ ⟨hu, hv, hn⟩
  have hxyf := hedge hx.1 hy.1 hadj
  have hxyg := hedge hx.2 hy.2 hadj
  refine ⟨?_, hxyf, hxyg⟩
  ext z
  constructor
  · intro hz
    by_cases hzx : z = x
    · simp [hzx]
    have hxz := adj_of_mem_two_boundaryVertices hG S hfg (Ne.symm hzx) hx.1 hx.2 hz.1 hz.2
    let d : G.Dart := ⟨(x, y), hadj⟩
    let q : G.Dart := ⟨(x, z), hxz⟩
    have he := eq_of_two_common_edges_at_vertex hG S hfg d q rfl
      hxyf hxyg (hedge hx.1 hz.1 hxz) (hedge hx.2 hz.2 hxz)
    have hyz : y = z := congrArg (fun d : G.Dart => d.snd) he
    simp [hyz]
  · intro hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact hx
    · have hzy : z = y := Set.mem_singleton_iff.mp hz
      exact hzy ▸ hy

/-- Distinct faces meet in no vertex, one vertex, or the endpoints of one common edge. -/
theorem boundaryVertices_inter_trichotomy
    (hG : ThreeVertexConnected G) (S : SphericalRotationSystem G)
    {f g : S.rotation.Face} (hfg : f ≠ g) :
    (boundaryVertices S.rotation f ∩ boundaryVertices S.rotation g = ∅) ∨
    (∃ x, boundaryVertices S.rotation f ∩ boundaryVertices S.rotation g = {x}) ∨
    (∃ x y, x ≠ y ∧
      boundaryVertices S.rotation f ∩ boundaryVertices S.rotation g = {x, y} ∧
      s(x, y) ∈ boundaryEdges S.rotation f ∩ boundaryEdges S.rotation g) := by
  classical
  let A := boundaryVertices S.rotation f ∩ boundaryVertices S.rotation g
  by_cases hA : A = ∅
  · exact Or.inl hA
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hA
  by_cases hsingle : A = {x}
  · exact Or.inr (Or.inl ⟨x, hsingle⟩)
  have hex : ∃ y ∈ A, y ≠ x := by
    by_contra h
    push Not at h
    apply hsingle
    ext y
    constructor
    · intro hy
      exact Set.mem_singleton_iff.mpr (h y hy)
    · intro hy
      exact (Set.mem_singleton_iff.mp hy) ▸ hx
  obtain ⟨y, hy, hyx⟩ := hex
  exact Or.inr (Or.inr ⟨x, y, hyx.symm,
    boundaryVertices_inter_eq_pair hG S hfg hyx.symm hx hy⟩)

/-- The common edge in the two-vertex case is the entire edge intersection. -/
theorem boundaryEdges_inter_eq_singleton
    (hG : ThreeVertexConnected G) (S : SphericalRotationSystem G)
    {f g : S.rotation.Face} (hfg : f ≠ g) {x y : V} (hxy : x ≠ y)
    (hx : x ∈ boundaryVertices S.rotation f ∩ boundaryVertices S.rotation g)
    (hy : y ∈ boundaryVertices S.rotation f ∩ boundaryVertices S.rotation g) :
    boundaryEdges S.rotation f ∩ boundaryEdges S.rotation g = {s(x, y)} := by
  obtain ⟨hverts, hedge⟩ := boundaryVertices_inter_eq_pair hG S hfg hxy hx hy
  have hends : ∀ (k : S.rotation.Face) (d : G.Dart),
      d.edge ∈ boundaryEdges S.rotation k →
      d.fst ∈ boundaryVertices S.rotation k ∧ d.snd ∈ boundaryVertices S.rotation k := by
    intro k d hd
    rcases (edge_mem_boundaryEdges_iff_faceOfDart S.rotation k d).1 hd with h | h
    · exact ⟨fst_mem_boundaryVertices S.rotation k ⟨d, h⟩,
        snd_mem_boundaryVertices S.rotation k ⟨d, h⟩⟩
    · exact ⟨snd_mem_boundaryVertices S.rotation k ⟨d.symm, h⟩,
        fst_mem_boundaryVertices S.rotation k ⟨d.symm, h⟩⟩
  ext z
  constructor
  · rintro ⟨hzf, hzg⟩
    obtain ⟨d, hd, rfl, _, _⟩ := boundaryEdges_endpoints S.rotation f hzf
    have hf := hends f d hzf
    have hg := hends g d hzg
    have hfst : d.fst = x ∨ d.fst = y := by
      have h : d.fst ∈ boundaryVertices S.rotation f ∩ boundaryVertices S.rotation g := ⟨hf.1, hg.1⟩
      simpa only [hverts, Set.mem_insert_iff, Set.mem_singleton_iff] using h
    have hsnd : d.snd = x ∨ d.snd = y := by
      have h : d.snd ∈ boundaryVertices S.rotation f ∩ boundaryVertices S.rotation g := ⟨hf.2, hg.2⟩
      simpa only [hverts, Set.mem_insert_iff, Set.mem_singleton_iff] using h
    apply Set.mem_singleton_iff.mpr
    rcases hfst with hf | hf <;> rcases hsnd with hs | hs
    · exact (d.fst_ne_snd (hf.trans hs.symm)).elim
    · change s(d.fst, d.snd) = s(x, y)
      rw [hf, hs]
    · change s(d.fst, d.snd) = s(x, y)
      rw [hf, hs, Sym2.eq_swap]
    · exact (d.fst_ne_snd (hf.trans hs.symm)).elim
  · intro hz
    exact (Set.mem_singleton_iff.mp hz) ▸ hedge

/-- After removing one facial boundary, the remaining part of any other
facial boundary is preconnected. -/
theorem boundaryVertices_sdiff_preconnected
    (hG : ThreeVertexConnected G) (S : SphericalRotationSystem G)
    (f g : S.rotation.Face) :
    (SimpleGraph.induce (boundaryVertices S.rotation g \ boundaryVertices S.rotation f) G).Preconnected := by
  classical
  rintro ⟨u, hu⟩ ⟨v, hv⟩
  by_cases huv : u = v
  · subst v
    exact Reachable.refl _
  obtain ⟨d, hdu⟩ := hu.1
  subst u
  let C := faceBoundaryWalk S.rotation g d
  have hC := faceBoundaryWalk_isCycle_of_threeVertexConnected hG S g d
  have hsupport : ∀ z, z ∈ C.support ↔ z ∈ boundaryVertices S.rotation g := by
    intro z
    exact Set.ext_iff.mp (faceBoundaryWalk_support_eq S.rotation g d) z
  obtain ⟨P, Q, hPQ, hP, hQ, hdis⟩ :=
    cycle_split_into_disjoint_paths C hC huv ((hsupport v).2 hv.1)
  have hPbound : ∀ z, z ∈ P.support → z ∈ boundaryVertices S.rotation g := by
    intro z hz
    apply (hsupport z).1
    rw [← hPQ]
    exact (Walk.mem_support_append_iff P Q).2 (Or.inl hz)
  have hQbound : ∀ z, z ∈ Q.support → z ∈ boundaryVertices S.rotation g := by
    intro z hz
    apply (hsupport z).1
    rw [← hPQ]
    exact (Walk.mem_support_append_iff P Q).2 (Or.inr hz)
  have htailP : ∀ z, z ∈ P.support → z ∈ boundaryVertices S.rotation f → z ∈ P.support.tail := by
    intro z hz hf
    rcases (Walk.mem_support_iff P).1 hz with hz | hz
    · exact (hu.2 (hz ▸ hf)).elim
    · exact hz
  have htailQ : ∀ z, z ∈ Q.support → z ∈ boundaryVertices S.rotation f → z ∈ Q.support.tail := by
    intro z hz hf
    rcases (Walk.mem_support_iff Q).1 hz with hz | hz
    · exact (hv.2 (hz ▸ hf)).elim
    · exact hz
  have havoid : (∀ z, z ∈ P.support → z ∉ boundaryVertices S.rotation f) ∨
      (∀ z, z ∈ Q.support → z ∉ boundaryVertices S.rotation f) := by
    by_contra hn
    push Not at hn
    obtain ⟨⟨x, hxP, hxf⟩, y, hyQ, hyf⟩ := hn
    have hxTail := htailP x hxP hxf
    have hyTail := htailQ y hyQ hyf
    have hxy : x ≠ y := by
      intro h
      exact hdis hxTail (h ▸ hyTail)
    have hfg : f ≠ g := by
      intro h
      exact hu.2 (h ▸ hu.1)
    have hxyAdj := adj_of_mem_two_boundaryVertices hG S hfg hxy
      hxf (hPbound x hxP) hyf (hQbound y hyQ)
    have hedge : s(x, y) ∈ boundaryEdges S.rotation g := by
      by_contra hn
      exact not_isFacialChord_of_threeVertexConnected hG S g ⟨(x, y), hxyAdj⟩
        ⟨hPbound x hxP, hQbound y hyQ, hn⟩
    have hedgeC : s(x, y) ∈ C.edges := by
      change s(x, y) ∈ C.edgeSet
      rw [faceBoundaryWalk_edgeSet_eq]
      exact hedge
    rw [← hPQ, Walk.edges_append, List.mem_append] at hedgeC
    rcases hedgeC with he | he
    · have hyP := P.snd_mem_support_of_mem_edges he
      exact hdis (htailP y hyP hyf) hyTail
    · have hxQ := Q.fst_mem_support_of_mem_edges he
      exact hdis hxTail (htailQ x hxQ hxf)
  rcases havoid with h | h
  · exact (P.induce (boundaryVertices S.rotation g \ boundaryVertices S.rotation f) (fun z hz => ⟨hPbound z hz, h z hz⟩)).reachable
  · exact (Q.induce (boundaryVertices S.rotation g \ boundaryVertices S.rotation f) (fun z hz => ⟨hQbound z hz, h z hz⟩)).reachable.symm

end GraphFormalization.Whitney.FaceOrbit

/-! ## Connectivity outside a facial boundary -/

namespace GraphFormalization.Whitney.FaceOrbit
open _root_.SimpleGraph

/-- A permutation cannot change a label at exactly one input. -/
theorem invariant_of_invariant_except {α β : Type*} [Fintype α]
    (σ : Equiv.Perm α) (L : α → β) (a : α)
    (h : ∀ x, x ≠ a → L (σ x) = L x) : ∀ x, L (σ x) = L x := by
  classical
  have ha : L (σ a) = L a := by
    let F : α → ℕ := fun x => if L x = L a then 1 else 0
    have hsum := Equiv.sum_comp σ F
    have hrest : ∑ x ∈ Finset.univ.erase a, F (σ x) =
        ∑ x ∈ Finset.univ.erase a, F x := by
      apply Finset.sum_congr rfl
      intro x hx
      simp only [F, h x (Finset.mem_erase.mp hx).1]
    have h₁ := Finset.sum_erase_add Finset.univ (fun x => F (σ x)) (Finset.mem_univ a)
    have h₂ := Finset.sum_erase_add Finset.univ F (Finset.mem_univ a)
    have he : F (σ a) = F a := by
      have htotal :
          (∑ x ∈ Finset.univ.erase a, F x) + F (σ a) =
          (∑ x ∈ Finset.univ.erase a, F x) + F a := by
        calc
          (∑ x ∈ Finset.univ.erase a, F x) + F (σ a) =
              (∑ x ∈ Finset.univ.erase a, F (σ x)) + F (σ a) :=
            congrArg (fun n : ℕ => n + F (σ a)) hrest.symm
          _ = ∑ x, F (σ x) := h₁
          _ = ∑ x, F x := hsum
          _ = (∑ x ∈ Finset.univ.erase a, F x) + F a := h₂.symm
      exact Nat.add_left_cancel htotal
    simpa [F] using he
  intro x
  by_cases hx : x = a
  · simpa [hx] using ha
  · exact h x hx

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Only the two boundary darts at a vertex can end on the same face. -/
theorem dart_eq_or_rotation_eq_of_snd_mem_boundary
    (hG : ThreeVertexConnected G) (S : SphericalRotationSystem G)
    (f : S.rotation.Face) (a : S.rotation.BoundaryDart f) (d : G.Dart)
    (hv : d.fst = a.1.fst) (hd : d.snd ∈ boundaryVertices S.rotation f) :
    d = a.1 ∨ S.rotation.rotation d = a.1 := by
  have he : d.edge ∈ boundaryEdges S.rotation f := by
    by_contra hn
    exact not_isFacialChord_of_threeVertexConnected hG S f d
      ⟨hv ▸ fst_mem_boundaryVertices S.rotation f a, hd, hn⟩
  rcases (edge_mem_boundaryEdges_iff_faceOfDart S.rotation f d).1 he with he | he
  · left
    have hh : (⟨d, he⟩ : S.rotation.BoundaryDart f) = a :=
      firstEndpoint_injective_of_threeVertexConnected hG S f hv
    exact congrArg Subtype.val hh
  · right
    have hr : S.rotation.faceOfDart (S.rotation.rotation d) = f := by
      simpa only [RotationSystem.facePerm_apply, Dart.symm_symm] using
        (S.rotation.faceOfDart_facePerm d.symm).trans he
    have hh : (⟨S.rotation.rotation d, hr⟩ : S.rotation.BoundaryDart f) = a :=
      firstEndpoint_injective_of_threeVertexConnected hG S f
        ((S.rotation.rotation_fst d).trans hv)
    exact congrArg Subtype.val hh

/-- The next outgoing dart after a facial dart leaves that face's vertex set. -/
theorem rotation_snd_not_mem_boundaryVertices
    (hG : ThreeVertexConnected G) (S : SphericalRotationSystem G)
    (f : S.rotation.Face) (a : S.rotation.BoundaryDart f) :
    (S.rotation.rotation a.1).snd ∉ boundaryVertices S.rotation f := by
  intro h
  rcases dart_eq_or_rotation_eq_of_snd_mem_boundary hG S f a
    (S.rotation.rotation a.1) (S.rotation.rotation_fst a.1) h with he | he
  · exact rotation_no_two_cycle_of_threeVertexConnected hG S a.1
      ((congrArg S.rotation.rotation he).trans he)
  · exact rotation_no_two_cycle_of_threeVertexConnected hG S a.1 he

/-- Vertices of another face outside the deleted face lie in one component. -/
theorem reachable_outside_face_of_mem_boundary
    (hG : ThreeVertexConnected G) (S : SphericalRotationSystem G)
    (f g : S.rotation.Face) (x y : {v // v ∉ boundaryVertices S.rotation f})
    (hx : x.1 ∈ boundaryVertices S.rotation g)
    (hy : y.1 ∈ boundaryVertices S.rotation g) :
    (G.induce {v | v ∉ boundaryVertices S.rotation f}).Reachable x y := by
  let φ : (G.induce (boundaryVertices S.rotation g \ boundaryVertices S.rotation f)) →g
      (G.induce {v | v ∉ boundaryVertices S.rotation f}) :=
    ⟨fun v => ⟨v.1, v.2.2⟩, fun h => h⟩
  exact (boundaryVertices_sdiff_preconnected hG S f g
    ⟨x.1, hx, x.2⟩ ⟨y.1, hy, y.2⟩).map φ

/-- All neighbors outside a face of a fixed boundary vertex lie in one component. -/
theorem outside_neighbors_reachable
    (hG : ThreeVertexConnected G) (S : SphericalRotationSystem G)
    (f : S.rotation.Face) (a : S.rotation.BoundaryDart f)
    (d q : G.Dart) (hd : d.fst = a.1.fst) (hq : q.fst = a.1.fst)
    (hdout : d.snd ∉ boundaryVertices S.rotation f)
    (hqout : q.snd ∉ boundaryVertices S.rotation f) :
    (G.induce {v | v ∉ boundaryVertices S.rotation f}).Reachable
      ⟨d.snd, hdout⟩ ⟨q.snd, hqout⟩ := by
  classical
  let R := S.rotation
  let H := G.induce {v | v ∉ boundaryVertices R f}
  have hw := rotation_snd_not_mem_boundaryVertices hG S f a
  let w : {v // v ∉ boundaryVertices R f} := ⟨(R.rotation a.1).snd, hw⟩
  let L : G.Dart → H.ConnectedComponent := fun t =>
    if t.fst = a.1.fst then
      if ht : t.snd ∉ boundaryVertices R f then H.connectedComponentMk ⟨t.snd, ht⟩
      else H.connectedComponentMk w
    else H.connectedComponentMk w
  have ha := snd_mem_boundaryVertices R f a
  have hback : ∀ t : G.Dart, R.rotation t = a.1 → t.snd ∈ boundaryVertices R f := by
    intro t ht
    have hf : R.faceOfDart t.symm = f := by
      rw [← R.faceOfDart_facePerm t.symm]
      simpa only [RotationSystem.facePerm_apply, Dart.symm_symm, ht] using a.2
    exact fst_mem_boundaryVertices R f ⟨t.symm, hf⟩
  have hstep : ∀ t, L (R.rotation t) = L t := by
    apply invariant_of_invariant_except R.rotation L (R.rotation⁻¹ (R.rotation⁻¹ a.1))
    intro t ht
    by_cases hv : t.fst = a.1.fst
    · by_cases hb : t.snd ∈ boundaryVertices R f
      · rcases dart_eq_or_rotation_eq_of_snd_mem_boundary hG S f a t hv hb with he | he
        · subst t
          simp [L, R.rotation_fst, ha, w]
        · change R.rotation t = a.1 at he
          simp only [L, he, if_pos rfl, if_pos hv,
            dif_neg (not_not.mpr hb),
            dif_neg (not_not.mpr ha)]
      · by_cases hr : (R.rotation t).snd ∈ boundaryVertices R f
        · rcases dart_eq_or_rotation_eq_of_snd_mem_boundary hG S f a
            (R.rotation t) ((R.rotation_fst t).trans hv) hr with he | he
          · exact (hb (hback t he)).elim
          · apply (ht _).elim
            apply R.rotation.injective
            apply R.rotation.injective
            simpa using he
        · have hf : R.faceOfDart (R.rotation t) = R.faceOfDart t.symm := by
            simpa only [RotationSystem.facePerm_apply, Dart.symm_symm] using
              R.faceOfDart_facePerm t.symm
          have hp := reachable_outside_face_of_mem_boundary hG S f (R.faceOfDart t.symm)
            ⟨t.snd, hb⟩ ⟨(R.rotation t).snd, hr⟩
            (fst_mem_boundaryVertices R _ ⟨t.symm, rfl⟩)
            (snd_mem_boundaryVertices R _ ⟨R.rotation t, hf⟩)
          simpa only [L, R.rotation_fst, if_pos hv,
            dif_pos hb, dif_pos hr] using
            (ConnectedComponent.sound hp).symm
    · simp [L, R.rotation_fst, hv]
  have hsame : R.rotation.SameCycle d q := (R.sameCycle_iff_fst_eq d q).mpr (hd.trans hq.symm)
  obtain ⟨n, hn⟩ := hsame.exists_nat_pow_eq
  have hp : ∀ n : ℕ, L ((R.rotation ^ n) d) = L d := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, hstep]
        exact ih
  have he := hp n
  rw [hn] at he
  change d.snd ∉ boundaryVertices R f at hdout
  change q.snd ∉ boundaryVertices R f at hqout
  apply ConnectedComponent.exact
  simpa only [L, if_pos hd, if_pos hq, dif_pos hdout, dif_pos hqout] using he.symm

/-- Across a boundary edge, outside neighbors of its ends are connected. -/
theorem outside_neighbors_reachable_of_boundary_edge
    (hG : ThreeVertexConnected G) (S : SphericalRotationSystem G)
    (f : S.rotation.Face) (d : S.rotation.BoundaryDart f)
    (u v : {x // x ∉ boundaryVertices S.rotation f})
    (hu : G.Adj d.1.fst u.1) (hv : G.Adj d.1.snd v.1) :
    (G.induce {x | x ∉ boundaryVertices S.rotation f}).Reachable u v := by
  let R := S.rotation
  let b : R.BoundaryDart f := ⟨R.facePerm d.1, (R.faceOfDart_facePerm d.1).trans d.2⟩
  let q := R.rotation⁻¹ d.1.symm
  have hqfst : q.fst = d.1.snd := inverse_rotation_fst R d.1.symm
  have hqrot : R.rotation q = d.1.symm := by simp [q]
  have hb : b.1 = R.rotation d.1.symm := rfl
  have hq : q.snd ∉ boundaryVertices R f := by
    intro h
    rcases dart_eq_or_rotation_eq_of_snd_mem_boundary hG S f b q
      (hqfst.trans (R.facePerm_fst d.1).symm) h with he | he
    · apply rotation_no_two_cycle_of_threeVertexConnected hG S q
      rw [hqrot, ← hb, ← he]
    · have hh : R.rotation d.1.symm = d.1.symm := (he.symm.trans hqrot)
      exact rotation_no_two_cycle_of_threeVertexConnected hG S d.1.symm
        ((congrArg R.rotation hh).trans hh)
  have hr := rotation_snd_not_mem_boundaryVertices hG S f d
  have hrf : R.faceOfDart (R.rotation d.1) = R.faceOfDart d.1.symm := by
    simpa only [RotationSystem.facePerm_apply, Dart.symm_symm] using R.faceOfDart_facePerm d.1.symm
  have hqf : R.faceOfDart q.symm = R.faceOfDart d.1.symm := by
    rw [← R.faceOfDart_facePerm q.symm]
    simp only [RotationSystem.facePerm_apply, Dart.symm_symm, hqrot]
  have hmid := reachable_outside_face_of_mem_boundary hG S f (R.faceOfDart d.1.symm)
    ⟨(R.rotation d.1).snd, hr⟩ ⟨q.snd, hq⟩
    (snd_mem_boundaryVertices R _ ⟨R.rotation d.1, hrf⟩)
    (fst_mem_boundaryVertices R _ ⟨q.symm, hqf⟩)
  have hleft := outside_neighbors_reachable hG S f d
    ⟨(d.1.fst, u.1), hu⟩ (R.rotation d.1) rfl (R.rotation_fst d.1) u.2 hr
  have hright := outside_neighbors_reachable hG S f b q
    ⟨(d.1.snd, v.1), hv⟩ (hqfst.trans (R.facePerm_fst d.1).symm)
    (R.facePerm_fst d.1).symm hq v.2
  exact hleft.trans (hmid.trans hright)

/-- Deleting all vertices of a face leaves a preconnected graph. -/
theorem boundaryVertices_compl_preconnected
    (hG : ThreeVertexConnected G) (S : SphericalRotationSystem G)
    (f : S.rotation.Face) :
    (G.induce {x | x ∉ boundaryVertices S.rotation f}).Preconnected := by
  classical
  let B := boundaryVertices S.rotation f
  let H := G.induce {x | x ∉ B}
  have hex : ∀ x, x ∈ B → ∃ y, y ∉ B ∧ G.Adj x y := by
    intro x hx
    obtain ⟨a, ha⟩ := hx
    refine ⟨(S.rotation.rotation a.1).snd,
      rotation_snd_not_mem_boundaryVertices hG S f a, ?_⟩
    have hh := (S.rotation.rotation a.1).adj
    rwa [S.rotation.rotation_fst, ha] at hh
  choose w hwout hwadj using hex
  let N : V → {x // x ∉ B} := fun x =>
    if hx : x ∈ B then ⟨w x hx, hwout x hx⟩ else ⟨x, hx⟩
  have hN : ∀ x (hx : x ∉ B), N x = ⟨x, hx⟩ := by
    intro x hx
    simp [N, hx]
  have hNadj : ∀ x, x ∈ B → G.Adj x (N x).1 := by
    intro x hx
    simpa [N, hx] using hwadj x hx
  have hlocal : ∀ x, x ∈ B → ∀ u v : {x // x ∉ B},
      G.Adj x u.1 → G.Adj x v.1 → H.Reachable u v := by
    intro x hx u v hu hv
    obtain ⟨a, ha⟩ := hx
    exact outside_neighbors_reachable hG S f a
      ⟨(x, u.1), hu⟩ ⟨(x, v.1), hv⟩ ha.symm ha.symm u.2 v.2
  have hedge : ∀ x y, G.Adj x y → H.Reachable (N x) (N y) := by
    intro x y hxy
    by_cases hx : x ∈ B
    · by_cases hy : y ∈ B
      · let d : G.Dart := ⟨(x, y), hxy⟩
        have he : d.edge ∈ boundaryEdges S.rotation f := by
          by_contra hn
          exact not_isFacialChord_of_threeVertexConnected hG S f d ⟨hx, hy, hn⟩
        rcases (edge_mem_boundaryEdges_iff_faceOfDart S.rotation f d).1 he with he | he
        · exact outside_neighbors_reachable_of_boundary_edge hG S f ⟨d, he⟩
            (N x) (N y) (hNadj x hx) (hNadj y hy)
        · exact (outside_neighbors_reachable_of_boundary_edge hG S f ⟨d.symm, he⟩
            (N y) (N x) (hNadj y hy) (hNadj x hx)).symm
      · apply hlocal x hx (N x) (N y) (hNadj x hx)
        simpa [hN y hy] using hxy
    · by_cases hy : y ∈ B
      · apply Reachable.symm
        apply hlocal y hy (N y) (N x) (hNadj y hy)
        simpa [hN x hx] using hxy.symm
      · have hh : H.Adj (N x) (N y) := by
          simpa [H, hN x hx, hN y hy] using hxy
        exact hh.reachable
  intro u v
  have hp := hG.delete_empty ⟨u.1, by simp⟩ ⟨v.1, by simp⟩
  have hr := ((deleteVertices G ∅).reachable_iff_reflTransGen _ _).1 hp
  have lift : ∀ {x y : {z : V // z ∉ (∅ : Finset V)}},
      Relation.ReflTransGen (deleteVertices G ∅).Adj x y → H.Reachable (N x.1) (N y.1) := by
    intro x y h
    induction h with
    | refl => exact Reachable.refl _
    | tail h hxy ih => exact ih.trans (hedge _ _ hxy)
  have hh := lift hr
  rw [hN u.1 u.2, hN v.1 v.2] at hh
  exact hh

/-- Every facial boundary of a three-connected spherical rotation is peripheral. -/
theorem faceBoundaryWalk_isPeripheral_of_threeVertexConnected
    (hG : ThreeVertexConnected G) (S : SphericalRotationSystem G)
    (f : S.rotation.Face) (d : S.rotation.BoundaryDart f) :
    IsPeripheralWalk G (faceBoundaryWalk S.rotation f d) := by
  refine ⟨faceBoundaryWalk_isInduced_of_threeVertexConnected hG S f d, ?_⟩
  have hs : {x : V | x ∉ (faceBoundaryWalk S.rotation f d).support} =
      {x : V | x ∉ boundaryVertices S.rotation f} :=
        congrArg Set.compl (faceBoundaryWalk_support_eq S.rotation f d)
  rw [hs]
  exact boundaryVertices_compl_preconnected hG S f

end GraphFormalization.Whitney.FaceOrbit

end

/-! ## The peripheral cycle characterization -/

section

/-!
Restoring the deleted edges while preserving the prescribed face proves that
every peripheral cycle is facial.
-/

/-! ## Restoring edges while preserving a facial boundary -/

namespace GraphFormalization.Whitney.FaceOrbit
open _root_.SimpleGraph

private theorem sameCycle_swap_iff_away {α : Type*} [Finite α] [DecidableEq α]
    (σ : Equiv.Perm α) (a b x : α)
    (hm : (Equiv.swap a b * σ).SameCycle a b)
    (hx : ¬ (Equiv.swap a b * σ).SameCycle x a) (y : α) :
    (Equiv.swap a b * σ).SameCycle x y ↔ σ.SameCycle x y := by
  let τ := Equiv.swap a b * σ
  constructor
  · intro hy
    obtain ⟨n, hn⟩ := hy.exists_nat_pow_eq
    have step : ∀ z, τ.SameCycle x z → τ z = σ z := by
      intro z hz
      have hza : τ z ≠ a := fun h => hx (hz.apply_right.trans (h.sameCycle τ))
      have hzb : τ z ≠ b := fun h => hx ((hz.apply_right.trans (h.sameCycle τ)).trans hm.symm)
      have he : σ z = Equiv.swap a b (τ z) := by simp [τ]
      rw [Equiv.swap_apply_of_ne_of_ne hza hzb] at he
      exact he.symm
    have hp : ∀ n : ℕ, σ.SameCycle x ((τ ^ n) x) := by
      intro n
      induction n with
      | zero => exact Equiv.Perm.SameCycle.refl σ x
      | succ n ih =>
          rw [pow_succ', Equiv.Perm.mul_apply,
            step _ ((Equiv.Perm.SameCycle.refl τ x).pow_right)]
          exact ih.apply_right
    change (τ ^ n) x = y at hn
    simpa only [hn] using hp n
  · exact swap_preserves_cycle σ hm

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Face orbits after deletion are surviving orbits of the spliced permutation. -/
theorem deleteEdge_sameCycle_iff_splice (R : RotationSystem G) (e : G.edgeSet)
    (p q : (G.deleteEdges {(e : Sym2 V)}).Dart) :
    (R.deleteEdge e).facePerm.SameCycle p q ↔
      (R.faceSplicePerm e).SameCycle
        (SimpleGraph.Dart.ofLE (G.deleteEdges_le _) p)
        (SimpleGraph.Dart.ofLE (G.deleteEdges_le _) q) := by
  rw [RotationSystem.deleteEdge_facePerm_sameCycle_iff,
    RotationSystem.facePermDeleteEdge_eq_erasePairSubtype,
    Equiv.Perm.sameCycle_erasePairSubtype]
  rfl

/-- A face avoiding an endpoint of a deleted nonbridge edge lifts unchanged. -/
theorem exists_boundaryEdges_eq_of_deleteEdge
    (R : RotationSystem G) (e : G.edgeSet)
    (hfaces : ¬ R.facePerm.SameCycle (SimpleGraph.dartOfEdge G e)
      (SimpleGraph.dartOfEdge G e).symm)
    (hsupport : (G.deleteEdges {(e : Sym2 V)}).support = G.support)
    (f : (R.deleteEdge e).Face)
    (havoid : (SimpleGraph.dartOfEdge G e).fst ∉ boundaryVertices (R.deleteEdge e) f ∨
      (SimpleGraph.dartOfEdge G e).snd ∉ boundaryVertices (R.deleteEdge e) f) :
    ∃ g : R.Face, boundaryEdges R g = boundaryEdges (R.deleteEdge e) f := by
  classical
  let d := SimpleGraph.dartOfEdge G e
  let τ := R.faceSplicePerm e
  let E := SimpleGraph.dartEquivDeleteEdge G e
  have hmerge : τ.SameCycle d d.symm :=
    swap_joins R.facePerm (R.facePerm_apply_ne_self d)
      (R.facePerm_apply_ne_self d.symm) hfaces
      (RotationSystem.faceSplicePerm_apply_ne_self R e hfaces)
  obtain ⟨t, ht, havoid⟩ : ∃ t : G.Dart,
      (t = d ∨ t = d.symm) ∧ t.fst ∉ boundaryVertices (R.deleteEdge e) f := by
    rcases havoid with h | h
    · exact ⟨d, Or.inl rfl, h⟩
    · exact ⟨d.symm, Or.inr rfl, h⟩
  have hte : t.edge = (e : Sym2 V) := by
    rcases ht with rfl | rfl <;> simp [d, SimpleGraph.dartOfEdge_edge]
  have htrot : R.rotation t ≠ t := by
    apply RotationSystem.rotation_dart_ne_self_of_spanning_avoids R
      (G.deleteEdges_le _) hsupport e
    · simp
    · exact hte
  have htrots : R.rotation t ≠ t.symm := by
    intro h
    have hh := congrArg (fun q : G.Dart => q.fst) h
    exact t.fst_ne_snd ((R.rotation_fst t).symm.trans hh)
  have hdrot : R.rotation t ≠ d ∧ R.rotation t ≠ d.symm := by
    rcases ht with rfl | rfl
    · exact ⟨htrot, htrots⟩
    · exact ⟨by simpa using htrots, htrot⟩
  let p : (G.deleteEdges {(e : Sym2 V)}).Dart := E.symm ⟨R.rotation t, hdrot⟩
  have hp : (E p).1 = R.rotation t := congrArg Subtype.val (E.apply_symm_apply _)
  have hpfirst : p.fst = t.fst := by
    have hh := congrArg (fun q : G.Dart => q.fst) hp
    exact hh.trans (R.rotation_fst t)
  have hpcycle : τ.SameCycle d (E p).1 := by
    have hs : τ t.symm = R.rotation t := by
      change Equiv.swap d d.symm (R.rotation t) = R.rotation t
      exact Equiv.swap_apply_of_ne_of_ne hdrot.1 hdrot.2
    rw [hp, ← hs]
    apply Equiv.Perm.SameCycle.apply_right
    rcases ht with rfl | rfl
    · exact hmerge
    · simpa using Equiv.Perm.SameCycle.refl τ d
  have haway : ∀ q : (R.deleteEdge e).BoundaryDart f,
      ¬ τ.SameCycle (E q.1).1 d := by
    intro q hq
    have hqp : (R.deleteEdge e).facePerm.SameCycle q.1 p :=
      (deleteEdge_sameCycle_iff_splice R e q.1 p).2 (hq.trans hpcycle)
    have hpf : (R.deleteEdge e).faceOfDart p = f :=
      ((sameCycle_iff_faceOfDart_eq _ _ _).1 hqp).symm.trans q.2
    apply havoid
    rw [← hpfirst]
    exact fst_mem_boundaryVertices _ f ⟨p, hpf⟩
  obtain ⟨q, hq⟩ := Quotient.exists_rep f
  let a : (R.deleteEdge e).BoundaryDart f := ⟨q, hq⟩
  let g := R.faceOfDart (E q).1
  have hrel : ∀ z : G.Dart, R.faceOfDart z = g ↔ τ.SameCycle (E q).1 z := by
    intro z
    change R.faceOfDart z = g ↔
      (Equiv.swap d d.symm * R.facePerm).SameCycle (E q).1 z
    rw [sameCycle_swap_iff_away R.facePerm d d.symm (E q).1 hmerge (haway a) z]
    exact ((sameCycle_iff_faceOfDart_eq R _ _).trans eq_comm).symm
  have hsurvive : ∀ z : G.Dart, R.faceOfDart z = g → z ≠ d ∧ z ≠ d.symm := by
    intro z hz
    have hh := (hrel z).1 hz
    constructor
    · intro he
      exact haway a (he ▸ hh)
    · intro he
      exact haway a ((he ▸ hh).trans hmerge.symm)
  refine ⟨g, ?_⟩
  ext z
  constructor
  · rintro ⟨b, hb⟩
    let c := E.symm ⟨b.1, hsurvive b.1 b.2⟩
    have hc : (E c).1 = b.1 := congrArg Subtype.val (E.apply_symm_apply _)
    have hac : (R.deleteEdge e).facePerm.SameCycle q c := by
      apply (deleteEdge_sameCycle_iff_splice R e q c).2
      change τ.SameCycle (E q).1 (E c).1
      rw [hc]
      exact (hrel b.1).1 b.2
    have hcf : (R.deleteEdge e).faceOfDart c = f :=
      ((sameCycle_iff_faceOfDart_eq _ _ _).1 hac).symm.trans hq
    refine ⟨⟨c, hcf⟩, ?_⟩
    exact (congrArg Dart.edge hc).trans hb
  · rintro ⟨b, hb⟩
    have hab : (R.deleteEdge e).facePerm.SameCycle q b.1 :=
      (sameCycle_iff_faceOfDart_eq _ _ _).2 (hq.trans b.2.symm)
    have hbf : R.faceOfDart (E b.1).1 = g :=
      (hrel _).2 ((deleteEdge_sameCycle_iff_splice R e q b.1).1 hab)
    exact ⟨⟨(E b.1).1, hbf⟩, hb⟩

/-- A facial vertex is an endpoint of one of the facial edges. -/
theorem boundaryVertices_subset_of_edges
    {V : Type u} [Fintype V] [DecidableEq V] {K : SimpleGraph V} (R : RotationSystem K)
    (f : R.Face) (B : Set V)
    (h : ∀ x y, s(x, y) ∈ boundaryEdges R f → x ∈ B ∧ y ∈ B) :
    boundaryVertices R f ⊆ B := by
  rintro x ⟨d, rfl⟩
  exact (h d.1.fst d.1.snd ⟨d, rfl⟩).1

/-- Lift faces through spanning spherical extensions, restoring only edges
with an endpoint outside the prescribed boundary vertex set. -/
theorem exists_boundaryEdges_eq_of_spanning_subgraph
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (S : SphericalRotationSystem G) (H : SimpleGraph V)
    (hHG : H ≤ G) (hconn : PreconnectedOnSupport H)
    (hsupp : H.support = G.support) (hcard : 3 ≤ H.support.ncard)
    (B : Set V) (C : Set (Sym2 V))
    (hends : ∀ x y, s(x, y) ∈ C → x ∈ B ∧ y ∈ B)
    (hretain : ∀ x y, G.Adj x y → x ∈ B → y ∈ B → H.Adj x y)
    (hbase : ∀ R : SphericalRotationSystem H,
      ∃ f : R.rotation.Face, boundaryEdges R.rotation f = C) :
    ∃ f : S.rotation.Face, boundaryEdges S.rotation f = C := by
  classical
  have main : ∀ n : ℕ, ∀ K : SimpleGraph V, Nat.card K.edgeSet = n →
      ∀ T : SphericalRotationSystem K, H ≤ K → K ≤ G → H.support = K.support →
      ∃ f : T.rotation.Face, boundaryEdges T.rotation f = C := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro K hn T hHK hKG hsK
      by_cases heq : H = K
      · subst K
        exact hbase T
      obtain ⟨e, he⟩ := SimpleGraph.exists_edge_not_mem_of_le_of_ne hHK heq
      let K' := K.deleteEdges {(e : Sym2 V)}
      have hHK' : H ≤ K' := SimpleGraph.le_deleteEdge_of_le_of_not_mem hHK e he
      have hsK' : K'.support = K.support :=
        SimpleGraph.support_deleteEdges_eq_of_spanning_le hHK' hsK
      have hcK' : PreconnectedOnSupport K' :=
        SimpleGraph.preconnectedOnSupport_deleteEdges_of_spanning_le hHK' hsK hconn
      have hfaces := T.extraEdge_separatesFaces hHK hconn hsK e he
      let T' := T.deleteEdge e hcK' hsK' hfaces (by rwa [← hsK])
      have hlt : Nat.card K'.edgeSet < n := by
        have hh := SimpleGraph.card_edgeFinset_deleteEdge_add_one K e
        simp only [SimpleGraph.edgeFinset_card, Fintype.card_eq_nat_card] at hh
        change Nat.card K'.edgeSet + 1 = Nat.card K.edgeSet at hh
        omega
      obtain ⟨f, hf⟩ := ih _ hlt K' rfl T' hHK'
        (le_trans (K.deleteEdges_le _) hKG) (hsK.trans hsK'.symm)
      have hv : boundaryVertices T'.rotation f ⊆ B :=
        boundaryVertices_subset_of_edges T'.rotation f B (by simpa only [hf] using hends)
      have havoid : (SimpleGraph.dartOfEdge K e).fst ∉ boundaryVertices T'.rotation f ∨
          (SimpleGraph.dartOfEdge K e).snd ∉ boundaryVertices T'.rotation f := by
        by_contra hh
        push Not at hh
        apply he
        have hh' := hretain _ _ (hKG (SimpleGraph.dartOfEdge K e).adj) (hv hh.1) (hv hh.2)
        have he' : (SimpleGraph.dartOfEdge K e).edge ∈ H.edgeSet := hh'
        simpa only [SimpleGraph.dartOfEdge_edge] using he'
      obtain ⟨g, hg⟩ := exists_boundaryEdges_eq_of_deleteEdge T.rotation e hfaces hsK' f havoid
      exact ⟨g, hg.trans hf⟩
  exact main _ G rfl S hHG le_rfl hsupp

theorem exists_face_of_cyclic_map
    {V : Type u} [Fintype V] [DecidableEq V] {α : Type*} [Finite α] [Nonempty α]
    {K : SimpleGraph V} (R : RotationSystem K) (δ : Equiv.Perm α)
    (hδ : ∀ a b, δ.SameCycle a b) (I : α → K.Dart)
    (hI : ∀ a, R.facePerm (I a) = I (δ a)) :
    ∃ f : R.Face, boundaryEdges R f = Set.range (fun a => (I a).edge) := by
  classical
  let a : α := Classical.choice inferInstance
  have hp : ∀ n b, (R.facePerm ^ n) (I b) = I ((δ ^ n) b) := by
    intro n b
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply,
        Equiv.Perm.mul_apply, ih, hI]
  refine ⟨R.faceOfDart (I a), ?_⟩
  ext e
  constructor
  · rintro ⟨d, hd⟩
    have hs := (sameCycle_iff_faceOfDart_eq R (I a) d.1).2 d.2.symm
    obtain ⟨n, hn⟩ := hs.exists_nat_pow_eq
    exact ⟨(δ ^ n) a, (congrArg Dart.edge ((hp n a).symm.trans hn)).trans hd⟩
  · rintro ⟨b, rfl⟩
    obtain ⟨n, hn⟩ := (hδ a b).exists_nat_pow_eq
    have hs : R.facePerm.SameCycle (I a) (I b) := by
      rw [← hn, ← hp]
      exact (Equiv.Perm.SameCycle.refl _ _).pow_right
    exact ⟨⟨I b, ((sameCycle_iff_faceOfDart_eq R _ _).1 hs).symm⟩, rfl⟩

/-- A cyclic dart sequence with at most one extra outgoing dart at one vertex
bounds a face in either orientation. -/
theorem exists_face_of_one_attachment {α : Type*} [Finite α] [Nonempty α]
    {H : SimpleGraph V} (R : RotationSystem H) (δ : Equiv.Perm α)
    (hδ : ∀ p q, δ.SameCycle p q) (I : α → H.Dart) (a : α) (e : H.Dart)
    (hprev : ∀ p, (I (δ⁻¹ p)).snd = (I p).fst)
    (hne : ∀ p, I p ≠ (I (δ⁻¹ p)).symm)
    (hclass : ∀ p (t : H.Dart), t.fst = (I p).fst →
      t = I p ∨ t = (I (δ⁻¹ p)).symm ∨ (p = a ∧ t = e)) :
    ∃ g : R.Face, boundaryEdges R g = Set.range (fun p => (I p).edge) := by
  classical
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
  rcases hposneg a with hpos | hneg
  · have hall : ∀ p, R.rotation ((I (δ⁻¹ p)).symm) = I p := by
      intro p
      by_cases hp : p = a
      · simpa [hp] using hpos
      · exact (haway p hp).1
    obtain ⟨g, hg⟩ := exists_face_of_cyclic_map R δ hδ I (by
      intro p
      have hh := hall (δ p)
      simpa [RotationSystem.facePerm_apply] using hh)
    exact ⟨g, hg⟩
  · have hall : ∀ p, R.rotation (I p) = (I (δ⁻¹ p)).symm := by
      intro p
      by_cases hp : p = a
      · simpa [hp] using hneg
      · exact (haway p hp).2
    obtain ⟨g, hg⟩ := exists_face_of_cyclic_map R δ⁻¹
      (fun p q => Equiv.Perm.sameCycle_inv.mpr (hδ p q))
      (fun p => (I p).symm) (by
        intro p
        simpa only [RotationSystem.facePerm_apply, Dart.symm_symm] using hall p)
    exact ⟨g, by simpa only [Dart.edge_symm] using hg⟩

end GraphFormalization.Whitney.FaceOrbit

/-! ## From an arbitrary peripheral cycle to a face -/

namespace GraphFormalization.Whitney.FaceOrbit
open _root_.SimpleGraph
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem edge_getElem_darts_compat
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} {p : G.Walk u v} {i : ℕ}
    (hi : i < p.darts.length) :
    (p.darts[i]'hi).edge =
      p.edges[i]'(by simpa using hi) := (List.getElem_map ..).symm

def cycleDart {v : V} (p : G.Walk v v) (i : Fin p.length) : G.Dart :=
  ⟨⟨p.getVert i, p.getVert (i + 1)⟩, p.adj_getVert_succ i.isLt⟩

theorem cycleDart_fst_injective
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} {p : G.Walk v v} (hp : p.IsCycle) :
    Function.Injective (fun i => (cycleDart p i).fst) := by
  intro i j h
  apply Fin.ext
  exact hp.getVert_injOn' (by change i.val ≤ p.length - 1; omega)
    (by change j.val ≤ p.length - 1; omega) h

theorem cycleDart_next
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} {p : G.Walk v v} (hp : p.IsCycle)
    (i : Fin p.length) :
    (cycleDart p (finRotate p.length i)).fst = (cycleDart p i).snd := by
  have hl := hp.three_le_length
  letI : NeZero p.length := ⟨by omega⟩
  change p.getVert (finRotate p.length i).val = p.getVert (i.val + 1)
  have hv : (finRotate p.length i).val = (i.val + 1) % p.length := by
    rw [finRotate_apply, Fin.val_add]
    congr 1
    simp [Nat.mod_eq_of_lt (show 1 < p.length by omega)]
  rw [hv]
  by_cases hi : i.val + 1 < p.length
  · rw [Nat.mod_eq_of_lt hi]
  · have hi : i.val + 1 = p.length := by omega
    simp [hi]

theorem cycleDart_edge_range {v : V} (p : G.Walk v v) :
    Set.range (fun i => (cycleDart p i).edge) = p.edgeSet := by
  ext e
  constructor
  · rintro ⟨i, rfl⟩
    have hh := p.darts_getElem_eq_getVert i.val (by simp)
    have he := edge_getElem_darts_compat (p := p) (i := i.val) (by simp)
    change (cycleDart p i).edge ∈ p.edges
    dsimp only [cycleDart]
    rw [← hh, he]
    exact List.getElem_mem _
  · intro he
    obtain ⟨i, hi, hi'⟩ := List.mem_iff_getElem.mp he
    have hil : i < p.length := by simpa using hi
    refine ⟨⟨i, hil⟩, ?_⟩
    have hh := p.darts_getElem_eq_getVert i (by simpa using hil)
    change (cycleDart p ⟨i, hil⟩).edge = e
    dsimp only [cycleDart]
    rw [← hh, edge_getElem_darts_compat]
    exact hi'

private theorem cycleDart_fst_range
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} {p : G.Walk v v} (hp : p.IsCycle) :
    Set.range (fun i => (cycleDart p i).fst) = {x | x ∈ p.support} := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact Walk.getVert_mem_support p i
  · intro hx
    obtain ⟨i, hi, hil⟩ := Walk.mem_support_iff_exists_getVert.mp hx
    by_cases h : i < p.length
    · exact ⟨⟨i, h⟩, hi⟩
    · have hl := hp.three_le_length
      have hei : i = p.length := by omega
      refine ⟨⟨0, by omega⟩, ?_⟩
      simpa [hei, cycleDart] using hi

private theorem cycleDart_edge_injective {v : V} {p : G.Walk v v} (hp : p.IsCycle) :
    Function.Injective (fun i => (cycleDart p i).edge) := by
  intro i j h
  have he : ∀ k : Fin p.length, (cycleDart p k).edge =
      p.edges[k.val]'(by simp) := by
    intro k
    dsimp only [cycleDart]
    rw [← p.darts_getElem_eq_getVert k.val (by simp),
      edge_getElem_darts_compat]
  change (cycleDart p i).edge = (cycleDart p j).edge at h
  rw [he, he] at h
  exact Fin.ext ((List.Nodup.getElem_inj_iff hp.isTrail.edges_nodup).mp h)

private theorem cycleDart_classify {v : V} {p : G.Walk v v} (hp : p.IsCycle)
    (i : Fin p.length) (t : G.Dart) (ht : t.fst = (cycleDart p i).fst)
    (he : t.edge ∈ p.edgeSet) :
    t = cycleDart p i ∨ t = (cycleDart p ((finRotate p.length)⁻¹ i)).symm := by
  rw [← cycleDart_edge_range p] at he
  obtain ⟨j, hj⟩ := he
  rcases (SimpleGraph.dart_edge_eq_iff t (cycleDart p j)).mp hj.symm with h | h
  · have hji := cycleDart_fst_injective hp
      ((congrArg (fun d : G.Dart => d.fst) h).symm.trans ht)
    exact Or.inl (h.trans (congrArg (cycleDart p) hji))
  · have hji : finRotate p.length j = i := cycleDart_fst_injective hp
      ((cycleDart_next hp j).trans
        ((congrArg (fun d : G.Dart => d.fst) h).symm.trans ht))
    have hj : j = (finRotate p.length)⁻¹ i := ((finRotate p.length).symm_apply_apply j).symm.trans
        (congrArg (finRotate p.length).symm hji)
    exact Or.inr (by simpa only [hj] using h)

/-- One edge from the cycle into its connected complement suffices for
the facial direction. No vertex-connectivity assumption is needed. -/
theorem exists_face_of_peripheral_attachment
    (S : SphericalRotationSystem G) {v : V} (p : G.Walk v v)
    (hp : IsPeripheralWalk G p) (a : Fin p.length) {y : V}
    (hxy : G.Adj (cycleDart p a).fst y) (hy : y ∉ p.support) :
    ∃ f : S.rotation.Face, boundaryEdges S.rotation f = p.edgeSet := by
  classical
  have hl := hp.isCycle.three_le_length
  letI : NeZero p.length := ⟨by omega⟩
  let δ := finRotate p.length
  let D := cycleDart p
  let B : Set V := {x | x ∈ p.support}
  have hinj : Function.Injective (fun i => (D i).fst) := cycleDart_fst_injective hp.isCycle
  have hδ : ∀ i j, δ.SameCycle i j := by
    intro i j
    apply (isCycle_finRotate_of_le (by omega : 2 ≤ p.length)).sameCycle
    · have hh : i ∈ (finRotate p.length).support := by
        rw [support_finRotate_of_le (by omega)]; simp
      exact Equiv.Perm.mem_support.mp hh
    · have hh : j ∈ (finRotate p.length).support := by
        rw [support_finRotate_of_le (by omega)]; simp
      exact Equiv.Perm.mem_support.mp hh
  have hnext : ∀ i, (D (δ i)).fst = (D i).snd := cycleDart_next hp.isCycle
  have hprev : ∀ i, (D (δ⁻¹ i)).snd = (D i).fst := by
    intro i
    simpa using (hnext (δ⁻¹ i)).symm
  have hne : ∀ i, D i ≠ (D (δ⁻¹ i)).symm := by
    intro i hh
    have he : (D i).edge = (D (δ⁻¹ i)).edge := by
      rw [hh, Dart.edge_symm]
    have hi := cycleDart_edge_injective hp.isCycle he
    rw [← hi] at hh
    exact (D i).fst_ne_snd (congrArg (fun d : G.Dart => d.fst) hh)
  have hfstB : ∀ i, (D i).fst ∈ B := fun i => Walk.getVert_mem_support p i
  have hsndB : ∀ i, (D i).snd ∈ B := fun i => (hnext i) ▸ hfstB (δ i)
  let z : G.Dart := ⟨⟨(D a).fst, y⟩, hxy⟩
  have hzout : z.snd ∉ B := hy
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
  have hkeep : ∀ i, H.Adj (D i).fst (D i).snd := fun i =>
    ⟨(D i).adj, Or.inl ⟨fun _ => hsndB i, fun _ => hfstB i⟩⟩
  let I : Fin p.length → H.Dart := fun i => ⟨(D i).toProd, hkeep i⟩
  let e : H.Dart := ⟨z.toProd, z.adj, Or.inr rfl⟩
  have hclass : ∀ i (t : H.Dart), t.fst = (I i).fst →
      t = I i ∨ t = (I (δ⁻¹ i)).symm ∨ (i = a ∧ t = e) := by
    intro i t ht
    have htB : t.fst ∈ B := ht ▸ hfstB i
    rcases t.adj.2 with hh | hh
    · have he : (SimpleGraph.Dart.ofLE hHG t).edge ∈ p.edgeSet :=
        hp.edge_of_adj _ _ htB (hh.mp htB) t.adj.1
      rcases cycleDart_classify hp.isCycle i (SimpleGraph.Dart.ofLE hHG t) ht he
        with h | h
      · left
        apply Dart.ext
        exact congrArg (fun d : G.Dart => d.toProd) h
      · right; left
        apply Dart.ext
        exact congrArg (fun d : G.Dart => d.toProd) h
    · rcases (SimpleGraph.dart_edge_eq_iff t e).mp hh with h | h
      · refine Or.inr (Or.inr ⟨?_, h⟩)
        apply hinj
        exact ht.symm.trans (congrArg (fun t : H.Dart => t.fst) h)
      · have hfst : t.fst = z.snd := congrArg (fun t : H.Dart => t.fst) h
        exact (hzout (hfst ▸ htB)).elim
  have hboundary : ∀ i, H.Reachable (D a).fst (D i).fst := by
    intro i
    obtain ⟨n, hn⟩ := (hδ a i).exists_nat_pow_eq
    have hr : ∀ n : ℕ, H.Reachable (D a).fst (D ((δ ^ n) a)).fst := by
      intro n
      induction n with
      | zero => exact Reachable.refl _
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, hnext]
        exact ih.trans (hkeep _).reachable
    simpa only [hn] using hr n
  have hroot : ∀ x : V, H.Reachable (D a).fst x := by
    intro x
    by_cases hx : x ∈ B
    · have hx' : x ∈ Set.range (fun i => (D i).fst) := by
        rw [cycleDart_fst_range hp.isCycle]; exact hx
      obtain ⟨i, rfl⟩ := hx'
      exact hboundary i
    · let φ : (G.induce {x | x ∉ B}) →g H :=
        ⟨Subtype.val, fun {v w} h => ⟨h, Or.inl ⟨fun hv => (v.2 hv).elim,
          fun hw => (w.2 hw).elim⟩⟩⟩
      exact e.adj.reachable.trans ((hp.complement_preconnected
        ⟨z.snd, hzout⟩ ⟨x, hx⟩).map φ)
  have hconn : H.Preconnected := fun x y => (hroot x).symm.trans (hroot y)
  have hsH : H.support = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    by_cases hx : x = (D a).fst
    · exact hx ▸ ⟨z.snd, e.adj⟩
    · obtain ⟨y, hy⟩ := Reachable.nonempty_neighborSet_left hx ((hroot x).symm)
      exact ⟨y, hy⟩
  have hsupp : H.support = G.support := by
    apply Set.Subset.antisymm (SimpleGraph.support_mono hHG)
    rw [hsH]
    exact Set.subset_univ _
  have hcard : 3 ≤ H.support.ncard := by
    rw [hsH, Set.ncard_univ, Nat.card_eq_fintype_card]
    have hh := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin] at hh
    omega
  apply exists_boundaryEdges_eq_of_spanning_subgraph S H hHG
    (preconnectedOnSupport_of_preconnected hconn) hsupp hcard B p.edgeSet
  · intro x y hxy
    constructor
    · exact (Walk.mem_support_iff_exists_mem_edges_of_not_nil hp.isCycle.not_nil).mpr
        ⟨s(x,y), hxy, by simp⟩
    · exact (Walk.mem_support_iff_exists_mem_edges_of_not_nil hp.isCycle.not_nil).mpr
        ⟨s(x,y), hxy, by simp⟩
  · intro x y hxy hx hy
    exact ⟨hxy, Or.inl ⟨fun _ => hy, fun _ => hx⟩⟩
  · intro R
    obtain ⟨f, hf⟩ := exists_face_of_one_attachment R.rotation δ hδ I a e hprev
      (by intro i hh; exact hne i (congrArg (SimpleGraph.Dart.ofLE hHG) hh)) hclass
    exact ⟨f, hf.trans (cycleDart_edge_range p)⟩

/-- An arbitrary peripheral cycle is facial in every spherical rotation. -/
theorem exists_face_of_isPeripheralWalk
    (hG : ThreeVertexConnected G) (S : SphericalRotationSystem G)
    {v : V} (p : G.Walk v v) (hp : IsPeripheralWalk G p) :
    ∃ f : S.rotation.Face, boundaryEdges S.rotation f = p.edgeSet := by
  classical
  have hl := hp.isCycle.three_le_length
  let a : Fin p.length := ⟨0, by omega⟩
  let δ := finRotate p.length
  let D := cycleDart p
  have hprev : (D (δ⁻¹ a)).snd = (D a).fst := by
    have hnext (i) : (D (δ i)).fst = (D i).snd := cycleDart_next hp.isCycle i
    simpa only [Equiv.apply_symm_apply] using (hnext (δ.symm a)).symm
  obtain ⟨y, hxy, hy₁, hy₂⟩ := exists_adj_avoiding_pair_of_threeVertexConnected
    hG (D a).fst (D a).snd (D (δ⁻¹ a)).fst (D a).fst_ne_snd
    (by rw [← hprev]; exact (D (δ⁻¹ a)).snd_ne_fst)
  apply exists_face_of_peripheral_attachment S p hp a hxy
  intro hy
  let z : G.Dart := ⟨⟨(D a).fst, y⟩, hxy⟩
  have he : z.edge ∈ p.edgeSet :=
    hp.edge_of_adj _ _ (Walk.getVert_mem_support p a) hy hxy
  rcases cycleDart_classify hp.isCycle a z rfl he with he | he
  · exact hy₁ (congrArg (fun d : G.Dart => d.snd) he)
  · exact hy₂ (congrArg (fun d : G.Dart => d.snd) he)

/-- Peripherality depends only on the edge set of a simple cycle. -/
theorem isPeripheralWalk_of_edgeSet_eq
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {v w : V}
    {p : G.Walk v v} {q : G.Walk w w} (hpc : p.IsCycle)
    (hq : IsPeripheralWalk G q) (he : p.edgeSet = q.edgeSet) :
    IsPeripheralWalk G p := by
  have hs : {x | x ∈ p.support} = {x | x ∈ q.support} := by
    ext x
    change x ∈ p.support ↔ x ∈ q.support
    rw [Walk.mem_support_iff_exists_mem_edges_of_not_nil hpc.not_nil,
      Walk.mem_support_iff_exists_mem_edges_of_not_nil hq.isCycle.not_nil]
    change (∃ e ∈ p.edgeSet, x ∈ e) ↔ ∃ e ∈ q.edgeSet, x ∈ e
    rw [he]
  refine ⟨⟨hpc, ?_⟩, ?_⟩
  · intro x y hx hy hxy
    change s(x,y) ∈ p.edgeSet
    rw [he]
    exact hq.edge_of_adj x y (Set.ext_iff.mp hs x |>.mp hx)
      (Set.ext_iff.mp hs y |>.mp hy) hxy
  · have hc := congrArg Set.compl hs
    change {x | x ∉ p.support} = {x | x ∉ q.support} at hc
    rw [hc]
    exact hq.complement_preconnected

/-- A simple cycle is peripheral exactly when it is a facial boundary. -/
theorem isPeripheralWalk_iff_exists_face
    (hG : ThreeVertexConnected G) (S : SphericalRotationSystem G)
    {v : V} (p : G.Walk v v) (hpc : p.IsCycle) :
    IsPeripheralWalk G p ↔
      ∃ f : S.rotation.Face, boundaryEdges S.rotation f = p.edgeSet := by
  constructor
  · exact exists_face_of_isPeripheralWalk hG S p
  · rintro ⟨f, hf⟩
    obtain ⟨d⟩ := boundaryDart_nonempty S.rotation f
    exact isPeripheralWalk_of_edgeSet_eq hpc
      (faceBoundaryWalk_isPeripheral_of_threeVertexConnected hG S f d)
      (hf.symm.trans (faceBoundaryWalk_edgeSet_eq S.rotation f d).symm)

/-- In a three-connected spherical rotation, a peripheral cycle determines one face. -/
theorem isPeripheralWalk_iff_existsUnique_face
    (hG : ThreeVertexConnected G) (S : SphericalRotationSystem G)
    {v : V} (p : G.Walk v v) (hpc : p.IsCycle) :
    IsPeripheralWalk G p ↔
      ∃! f : S.rotation.Face, boundaryEdges S.rotation f = p.edgeSet := by
  rw [isPeripheralWalk_iff_exists_face hG S p hpc]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f, hf, fun g hg =>
      boundaryEdges_injective_of_threeVertexConnected hG S (hg.trans hf.symm)⟩
  · exact ExistsUnique.exists

end GraphFormalization.Whitney.FaceOrbit

end
