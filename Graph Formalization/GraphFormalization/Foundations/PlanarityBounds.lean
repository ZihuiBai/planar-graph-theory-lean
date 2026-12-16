import GraphFormalization.Foundations.Planarity

/-!
# A vertex of degree at most five

For at least three vertices, each face has length at least three. Counting darts and
applying Euler's formula bounds the average degree.
-/
namespace GraphFormalization

universe u

open SimpleGraph
open scoped BigOperators

namespace RotationSystem

variable {V : Type u} {G : SimpleGraph V}

/-- Darts belonging to the boundary orbit of the face `f`. -/
abbrev BoundaryDart (R : RotationSystem G) (f : R.Face) : Type u :=
  {d : G.Dart // R.faceOfDart d = f}

noncomputable instance boundaryDartFintype
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (R : RotationSystem G) (f : R.Face) : Fintype (R.BoundaryDart f) :=
  Fintype.ofFinite (R.BoundaryDart f)

/-- Length of the boundary walk of a combinatorial face. -/
noncomputable def faceDegree
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (R : RotationSystem G) (f : R.Face) : ℕ :=
  Fintype.card (R.BoundaryDart f)

/-- The disjoint union of all face-boundary dart fibers is the dart type. -/
def boundaryDartSigmaEquiv (R : RotationSystem G) :
    (Σ f : R.Face, R.BoundaryDart f) ≃ G.Dart :=
  Equiv.sigmaFiberEquiv R.faceOfDart

/-- Every dart occurs in exactly one face boundary. -/
theorem sum_faceDegree_eq_card_dart
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (R : RotationSystem G) :
    ∑ f : R.Face, R.faceDegree f = Fintype.card G.Dart := by
  unfold faceDegree
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr R.boundaryDartSigmaEquiv

/-- The sum of all face-boundary lengths is twice the number of edges. -/
theorem sum_faceDegree_eq_twice_card_edges
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (R : RotationSystem G) :
    ∑ f : R.Face, R.faceDegree f = 2 * G.edgeFinset.card := by
  rw [R.sum_faceDegree_eq_card_dart]
  exact SimpleGraph.dart_card_eq_twice_card_edges G

/-- Every face boundary has length at least three. -/
def FaceLengthAtLeastThree
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (R : RotationSystem G) : Prop :=
  ∀ f : R.Face, 3 ≤ R.faceDegree f

/-- If every face has boundary length at least three, then `3r ≤ 2e`. -/
theorem three_mul_faceCard_le_twice_card_edges
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (R : RotationSystem G)
    (hFace : R.FaceLengthAtLeastThree) :
    3 * R.faceCard ≤ 2 * G.edgeFinset.card := by
  calc
    3 * R.faceCard = ∑ _f : R.Face, 3 := by
      simp [RotationSystem.faceCard, Nat.mul_comm]
    _ ≤ ∑ f : R.Face, R.faceDegree f := Finset.sum_le_sum (fun f _hf => hFace f)
    _ = 2 * G.edgeFinset.card :=
      R.sum_faceDegree_eq_twice_card_edges

end RotationSystem

end GraphFormalization

namespace GraphFormalization

universe u

open SimpleGraph

namespace RotationSystem

variable {V : Type u} {G : SimpleGraph V}

/-- The source of the next face dart is the target of the current dart. -/
@[simp]
theorem facePerm_fst (R : RotationSystem G) (d : G.Dart) :
    (R.facePerm d).fst = d.snd := by
  simp

/-- A face step has no fixed dart in a simple graph. -/
theorem facePerm_apply_ne_self (R : RotationSystem G) (d : G.Dart) :
    R.facePerm d ≠ d := by
  intro h
  apply d.snd_ne_fst
  calc
    d.snd = (R.facePerm d).fst := (R.facePerm_fst d).symm
    _ = d.fst := congrArg (fun e : G.Dart => e.fst) h

/--
If the local rotation fixes one outgoing dart, then that vertex has at most one
neighbor.  Indeed, all outgoing darts at that vertex belong to one rotation
cycle, and a cycle containing a fixed point is a singleton.
-/
theorem neighborSet_subsingleton_of_rotation_fixed
    (R : RotationSystem G) (d : G.Dart)
    (hfix : R.rotation d = d) :
    (G.neighborSet d.fst).Subsingleton := by
  intro x hx y hy
  let dx : G.Dart := G.dartOfNeighborSet d.fst ⟨x, hx⟩
  let dy : G.Dart := G.dartOfNeighborSet d.fst ⟨y, hy⟩
  have hdxCycle : R.rotation.SameCycle dx d := by
    apply (R.sameCycle_iff_fst_eq dx d).2
    simp [dx]
  have hdyCycle : R.rotation.SameCycle dy d := by
    apply (R.sameCycle_iff_fst_eq dy d).2
    simp [dy]
  have hdx : dx = d := hdxCycle.eq_of_right hfix
  have hdy : dy = d := hdyCycle.eq_of_right hfix
  have hxy : (⟨x, hx⟩ : G.neighborSet d.fst) = ⟨y, hy⟩ := by
    apply G.dartOfNeighborSet_injective d.fst
    exact hdx.trans hdy.symm
  exact congrArg Subtype.val hxy

/--
A two-step face orbit forces the two endpoints of the first dart to have
subsingleton neighbor sets.
-/
theorem endpoint_neighborSets_subsingleton_of_facePerm_sq_eq
    (R : RotationSystem G) (d : G.Dart)
    (hsq : R.facePerm (R.facePerm d) = d) :
    (G.neighborSet d.fst).Subsingleton ∧
      (G.neighborSet d.snd).Subsingleton := by
  have heFst : (R.facePerm d).fst = d.snd := R.facePerm_fst d
  have heSnd : (R.facePerm d).snd = d.fst := by
    calc
      (R.facePerm d).snd = (R.facePerm (R.facePerm d)).fst :=
        (R.facePerm_fst (R.facePerm d)).symm
      _ = d.fst := congrArg (fun e : G.Dart => e.fst) hsq
  have he : R.facePerm d = d.symm := by
    apply SimpleGraph.Dart.toProd_injective
    apply Prod.ext
    · simp
    · simpa using heSnd
  have hfixSnd : R.rotation d.symm = d.symm := by
    simpa [facePerm_apply] using he
  have hsq' := hsq
  rw [he] at hsq'
  have hfixFst : R.rotation d = d := by
    simpa [facePerm_apply] using hsq'
  constructor
  · exact R.neighborSet_subsingleton_of_rotation_fixed d hfixFst
  · simpa using
      R.neighborSet_subsingleton_of_rotation_fixed d.symm hfixSnd

/--
In a preconnected graph with at least three vertices, a face orbit cannot have
length two.
-/
theorem facePerm_sq_ne_self_of_preconnected
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (R : RotationSystem G)
    (hconn : G.Preconnected)
    (hV : 3 ≤ Fintype.card V)
    (d : G.Dart) :
    R.facePerm (R.facePerm d) ≠ d := by
  intro hsq
  obtain ⟨hfstLeaf, hsndLeaf⟩ :=
    R.endpoint_neighborSets_subsingleton_of_facePerm_sq_eq d hsq
  have hsndMem : d.snd ∈ G.neighborSet d.fst := d.adj
  have hfstMem : d.fst ∈ G.neighborSet d.snd := G.symm d.adj
  have hall : ∀ z : V, z = d.fst ∨ z = d.snd := by
    intro z
    have hr : Relation.ReflTransGen G.Adj d.fst z :=
      (G.reachable_iff_reflTransGen d.fst z).1 (hconn d.fst z)
    induction hr with
    | refl => exact Or.inl rfl
    | tail hxy hyz ih =>
        rcases ih with rfl | rfl
        · exact Or.inr (hfstLeaf hyz hsndMem)
        · exact Or.inl (hsndLeaf hyz hfstMem)
  have hsubset :
      (Finset.univ : Finset V) ⊆ ({d.fst, d.snd} : Finset V) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact hall z
  have hcard : Fintype.card V ≤ 2 := by
    calc
      Fintype.card V = (Finset.univ : Finset V).card := by simp
      _ ≤ ({d.fst, d.snd} : Finset V).card :=
        Finset.card_le_card hsubset
      _ = 2 := by simp [d.fst_ne_snd]
  omega



/-- Every face orbit of a preconnected simple graph with at least three vertices
contains at least three darts. -/
theorem faceLengthAtLeastThree_of_preconnected
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (R : RotationSystem G)
    (hconn : G.Preconnected)
    (hV : 3 ≤ Fintype.card V) :
    R.FaceLengthAtLeastThree := by
  intro f
  refine Quotient.inductionOn f ?_
  intro d
  change 3 ≤ Fintype.card (R.BoundaryDart (R.faceOfDart d))
  let b0 : R.BoundaryDart (R.faceOfDart d) := ⟨d, rfl⟩
  let b1 : R.BoundaryDart (R.faceOfDart d) :=
    ⟨R.facePerm d, faceOfDart_facePerm R d⟩

  let b2 : R.BoundaryDart (R.faceOfDart d) :=
    ⟨R.facePerm (R.facePerm d), by
      calc
        R.faceOfDart (R.facePerm (R.facePerm d))
            = R.faceOfDart (R.facePerm d) :=
                faceOfDart_facePerm R (R.facePerm d)
      _ = R.faceOfDart d :=
              faceOfDart_facePerm R d⟩
  have hb01 : b0 ≠ b1 := by
    intro h
    apply R.facePerm_apply_ne_self d
    exact (congrArg Subtype.val h).symm
  have hb12 : b1 ≠ b2 := by
    intro h
    apply R.facePerm_apply_ne_self d
    have h' := R.facePerm.injective (congrArg Subtype.val h)
    exact h'.symm
  have hb02 : b0 ≠ b2 := by
    intro h
    apply R.facePerm_sq_ne_self_of_preconnected hconn hV d
    exact (congrArg Subtype.val h).symm
  have hb0not : b0 ∉ ({b1, b2} : Finset (R.BoundaryDart (R.faceOfDart d))) := by
    simp [hb01, hb02]
  have hb1not : b1 ∉ ({b2} : Finset (R.BoundaryDart (R.faceOfDart d))) := by
    simp [hb12]
  have hthree : ({b0, b1, b2} : Finset (R.BoundaryDart (R.faceOfDart d))).card = 3 := by
    rw [Finset.card_insert_of_notMem hb0not]
    rw [Finset.card_insert_of_notMem hb1not]
    simp
  calc
    3 = ({b0, b1, b2} : Finset (R.BoundaryDart (R.faceOfDart d))).card :=
      hthree.symm
    _ ≤ Fintype.card (R.BoundaryDart (R.faceOfDart d)) :=
      Finset.card_le_univ _

namespace TreeCotreeCertificate

variable {R : RotationSystem G}

/-- The tree part of a tree--cotree certificate supplies preconnectedness, so
all face boundaries have length at least three once the graph has at least
three vertices. -/
theorem faceLengthAtLeastThree
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (C : R.TreeCotreeCertificate)
    (hV : 3 ≤ Fintype.card V) :
    R.FaceLengthAtLeastThree := by
  apply R.faceLengthAtLeastThree_of_preconnected
  · exact C.primalTree_isTree.preconnected.mono C.primalTree_le
  · exact hV

end TreeCotreeCertificate

end RotationSystem

end GraphFormalization
namespace GraphFormalization

universe u

open SimpleGraph
open scoped BigOperators

/-- A strict average-degree bound below six yields a vertex of degree at most five. -/
theorem exists_degree_le_five_of_twice_edges_lt_six_vertices
    {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (havg : 2 * G.edgeFinset.card < 6 * Fintype.card V) :
    ∃ v : V, G.degree v ≤ 5 := by
  by_contra h
  push Not at h

  have hdeg : ∀ v : V, 6 ≤ G.degree v := by
    intro v
    have hv := h v
    omega

  have hsum : 6 * Fintype.card V ≤ ∑ v : V, G.degree v := by
    calc
      6 * Fintype.card V = ∑ _v : V, 6 := by
        simp [Nat.mul_comm]
      _ ≤ ∑ v : V, G.degree v := Finset.sum_le_sum (fun v _hv => hdeg v)

  rw [SimpleGraph.sum_degrees_eq_twice_card_edges] at hsum
  omega

/-- Euler plus `3r ≤ 2e` gives the usual planar edge bound. -/
theorem edgeCard_le_three_vertices_sub_six
    {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ)
    (hV : 3 ≤ Fintype.card V)
    (hEuler : G.edgeFinset.card + 2 = Fintype.card V + r)
    (hFaces : 3 * r ≤ 2 * G.edgeFinset.card) :
    G.edgeFinset.card ≤ 3 * Fintype.card V - 6 := by
  omega

/-- For at least three vertices, Euler and the face bound imply average degree `< 6`. -/
theorem twice_edges_lt_six_vertices_of_euler_and_faces
    {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ)
    (hV : 3 ≤ Fintype.card V)
    (hEuler : G.edgeFinset.card + 2 = Fintype.card V + r)
    (hFaces : 3 * r ≤ 2 * G.edgeFinset.card) :
    2 * G.edgeFinset.card < 6 * Fintype.card V := by
  have hEdge := edgeCard_le_three_vertices_sub_six G r hV hEuler hFaces
  omega

namespace ConnectedPlaneEmbedding

variable {V : Type u} {G : SimpleGraph V}

/-- The face-length condition applies to cellular embeddings with at least three
vertices. -/
noncomputable def HasFaceLengthAtLeastThreeWhenLarge
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (P : ConnectedPlaneEmbedding G) : Prop :=
  match P with
  | .isolated _ _ => True
  | .cellular R _ =>
      3 ≤ Fintype.card V → R.FaceLengthAtLeastThree

/-- A vertex of degree at most five, assuming the face-length bound. -/
theorem exists_degree_le_five
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (P : ConnectedPlaneEmbedding G)
    (hFace : P.HasFaceLengthAtLeastThreeWhenLarge) :
    ∃ v : V, G.degree v ≤ 5 := by
  classical
  cases P with
  | isolated e _hG =>
      let v : V := e.symm PUnit.unit
      refine ⟨v, ?_⟩

      have hcard : Fintype.card V = 1 := by
        simpa using Fintype.card_congr e

      have hdeg : G.degree v < Fintype.card V :=
        G.degree_lt_card_verts v

      omega

  | cellular R C =>
      by_cases hV : 3 ≤ Fintype.card V
      · have hFace3 : R.FaceLengthAtLeastThree :=
          hFace hV

        have hEuler := C.euler_nat

        have hFaces :=
          R.three_mul_faceCard_le_twice_card_edges hFace3

        have havg :
            2 * G.edgeFinset.card < 6 * Fintype.card V :=
          twice_edges_lt_six_vertices_of_euler_and_faces
            G R.faceCard hV hEuler hFaces

        exact
          exists_degree_le_five_of_twice_edges_lt_six_vertices
            G havg

      · let v : V := C.primalTree_isTree.nonempty.some
        refine ⟨v, ?_⟩
        have hdeg := G.degree_lt_card_verts v
        omega

end ConnectedPlaneEmbedding

end GraphFormalization

namespace GraphFormalization

universe u

open SimpleGraph

namespace ConnectedPlaneEmbedding

variable {V : Type u} {G : SimpleGraph V}

/-- Every connected plane embedding satisfies the face-length condition needed
by the degree argument. -/
theorem hasFaceLengthAtLeastThreeWhenLarge
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (P : ConnectedPlaneEmbedding G) :
    P.HasFaceLengthAtLeastThreeWhenLarge := by
  cases P with
  | isolated e hG =>
      trivial
  | cellular R C =>
      intro hV
      exact C.faceLengthAtLeastThree hV

/-
For three or more vertices, the sum of face lengths is twice the edge count.
Euler's formula then gives average degree below six. The smaller graphs are
handled directly.
-/
theorem exists_degree_le_five_unconditional
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (P : ConnectedPlaneEmbedding G) :
    ∃ v : V, G.degree v ≤ 5 :=
  P.exists_degree_le_five P.hasFaceLengthAtLeastThreeWhenLarge

end ConnectedPlaneEmbedding

namespace IsConnectedPlanar

variable {V : Type u} {G : SimpleGraph V}

/-- Propositional form of the low-degree vertex theorem. -/
theorem exists_degree_le_five
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hP : IsConnectedPlanar G) :
    ∃ v : V, G.degree v ≤ 5 := by
  change Nonempty (ConnectedPlaneEmbedding G) at hP
  rcases hP with ⟨P⟩
  exact P.exists_degree_le_five_unconditional

end IsConnectedPlanar

end GraphFormalization
