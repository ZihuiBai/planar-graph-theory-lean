import GraphFormalization.Foundations.Basic

/-!
# Componentwise planarity and Euler's formula

A tree–cotree certificate partitions the edges between a primal spanning tree and a
dual tree on the face orbits. An isolated vertex has one region.
-/

namespace GraphFormalization

universe u

open SimpleGraph

namespace RotationSystem

variable {V : Type u} {G : SimpleGraph V}

structure TreeCotreeCertificate (R : RotationSystem G) where
  primalTree : SimpleGraph V
  primalTree_le : primalTree ≤ G
  primalTree_isTree : primalTree.IsTree
  dualTree : SimpleGraph R.Face
  dualTree_isTree : dualTree.IsTree
  edgePartition :
    (↥G.edgeSet) ≃ (↥primalTree.edgeSet ⊕ ↥dualTree.edgeSet)
  primal_part_preserves_edge :
    ∀ (e : ↥G.edgeSet) (t : ↥primalTree.edgeSet),
      edgePartition e = Sum.inl t →
      (e : Sym2 V) = (t : Sym2 V)
  dual_part_is_face_edge :
    ∀ (e : ↥G.edgeSet) (t : ↥dualTree.edgeSet),
      edgePartition e = Sum.inr t →
      ∃ d : G.Dart,
        d.edge = (e : Sym2 V) ∧
        (t : Sym2 R.Face) =
          s(R.faceOfDart d, R.faceOfDart d.symm)

namespace TreeCotreeCertificate

variable {R : RotationSystem G}

/-- The edge set is partitioned into the primal-tree and dual-tree edge sets. -/
theorem edgeCard_eq_primal_add_dual
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (C : TreeCotreeCertificate R)
    [Fintype ↥C.primalTree.edgeSet]
    [Fintype ↥C.dualTree.edgeSet] :
    G.edgeFinset.card =
      C.primalTree.edgeFinset.card +
        C.dualTree.edgeFinset.card := by
  simpa only [Fintype.card_sum, SimpleGraph.card_edgeSet] using
    (Fintype.card_congr C.edgePartition)

end TreeCotreeCertificate

end RotationSystem

end GraphFormalization

namespace GraphFormalization

universe u

open SimpleGraph

/-- A connected combinatorial embedding in the sphere. -/
inductive ConnectedPlaneEmbedding {V : Type u} (G : SimpleGraph V) : Type u
  | isolated
      (vertexEquiv : V ≃ PUnit)
      (graph_eq_bot : G = ⊥) : ConnectedPlaneEmbedding G
  | cellular
      (rotation : RotationSystem G)
      (treeCotree : rotation.TreeCotreeCertificate) : ConnectedPlaneEmbedding G

namespace ConnectedPlaneEmbedding

variable {V : Type u} {G : SimpleGraph V}

/-- Number of regions of a connected plane embedding. -/
noncomputable def regionCard
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (P : ConnectedPlaneEmbedding G) : ℕ :=
  match P with
  | .isolated _ _ => 1
  | .cellular R _ => R.faceCard

/-- The rotation system, when the embedding has at least one edge. -/
def rotation? (P : ConnectedPlaneEmbedding G) : Option (RotationSystem G) :=
  match P with
  | .isolated _ _ => none
  | .cellular R _ => some R

end ConnectedPlaneEmbedding

/-- Connected planarity means existence of a connected plane embedding. -/
def IsConnectedPlanar {V : Type u} (G : SimpleGraph V) : Prop :=
  Nonempty (ConnectedPlaneEmbedding G)

/-- A graph is planar if each connected component admits a connected plane embedding. -/
def IsPlanar {V : Type u} (G : SimpleGraph V) : Prop :=
  ∀ c : G.ConnectedComponent,
    IsConnectedPlanar c.toSimpleGraph

namespace IsPlanar

variable {V : Type u} {G : SimpleGraph V}

/-- Access the connected plane embedding predicate of one component. -/
theorem connectedComponent
    (hG : IsPlanar G)
    (c : G.ConnectedComponent) :
    IsConnectedPlanar c.toSimpleGraph :=
  hG c

end IsPlanar

end GraphFormalization

namespace GraphFormalization

universe u

open SimpleGraph

namespace RotationSystem.TreeCotreeCertificate

variable {V : Type u} {G : SimpleGraph V}

variable {R : RotationSystem G}

/-- Natural-number form of Euler's formula for a cellular certificate. -/
theorem euler_nat
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (C : R.TreeCotreeCertificate) :
    G.edgeFinset.card + 2 = Fintype.card V + R.faceCard := by
  classical
  have hsplit := C.edgeCard_eq_primal_add_dual
  have hprimal := C.primalTree_isTree.card_edgeFinset
  have hdual := C.dualTree_isTree.card_edgeFinset
  unfold RotationSystem.faceCard
  omega

/-- Integer form `n - e + r = 2` for a cellular certificate. -/
theorem euler_int
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (C : R.TreeCotreeCertificate) :
    (Fintype.card V : ℤ) - (G.edgeFinset.card : ℤ) +
        (R.faceCard : ℤ) = 2 := by
  have h := C.euler_nat
  omega

end RotationSystem.TreeCotreeCertificate

namespace ConnectedPlaneEmbedding

variable {V : Type u} {G : SimpleGraph V}

/-- Natural-number form of Euler's formula. -/
theorem euler_nat
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (P : ConnectedPlaneEmbedding G) :
    G.edgeFinset.card + 2 = Fintype.card V + P.regionCard := by
  classical
  cases P with
  | isolated e hG =>
      subst G
      have hV : Fintype.card V = 1 := by
        simpa using Fintype.card_congr e
      simp [ConnectedPlaneEmbedding.regionCard, hV]
  | cellular R C =>
      simpa [ConnectedPlaneEmbedding.regionCard] using C.euler_nat

/-
The two tree counts give `|E| = (|V| - 1) + (|F| - 1)` in the cellular case. The
integer identity follows from `euler_nat`.
-/
theorem euler_int
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (P : ConnectedPlaneEmbedding G) :
    (Fintype.card V : ℤ) - (G.edgeFinset.card : ℤ) +
        (P.regionCard : ℤ) = 2 := by
  have h := P.euler_nat
  omega

end ConnectedPlaneEmbedding

end GraphFormalization
