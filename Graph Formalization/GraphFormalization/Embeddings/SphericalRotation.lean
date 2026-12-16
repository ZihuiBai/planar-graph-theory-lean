import GraphFormalization.Foundations.PlanarityBounds
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Set.Card
import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Operations

/-!
# Spherical rotations and subdivisions

The spherical edge bounds exclude K₅ and K₃,₃. A model of a subdivision assigns a
path to each oriented pattern edge.
-/

/-! ## Spherical rotations -/

section

/-!
The ambient graph may have isolated vertices. Connectivity and the Euler equation
refer to `G.support`. The condition on the square of the face permutation rules
out face orbits of length one or two.
-/

namespace GraphFormalization

universe u

open SimpleGraph
open scoped BigOperators

/-! ## Connectivity of the active part -/

/-- Any two vertices incident with edges of `G` are joined by a walk in `G`. Isolated
vertices impose no condition. -/
def PreconnectedOnSupport
    {V : Type u}
    (G : SimpleGraph V) : Prop :=
  ∀ x y : V,
    x ∈ G.support →
    y ∈ G.support →
    G.Reachable x y

/-- Ordinary preconnectedness implies connectivity on the active part. -/
theorem preconnectedOnSupport_of_preconnected
    {V : Type u}
    {G : SimpleGraph V}
    (hG : G.Preconnected) :
    PreconnectedOnSupport G := by
  intro x y _hx _hy
  exact hG x y

/-! ## Spherical rotation systems -/

/--
A rotation system on the active part of a finite graph satisfying the spherical
Euler relation and excluding two-dart face orbits.

The cardinalities are stated with `Nat.card`, so this structure is independent
of any chosen decidability instance for the adjacency relation.
-/
structure SphericalRotationSystem
    {V : Type u} [Finite V]
    (G : SimpleGraph V) where
  rotation : RotationSystem G
  preconnectedOnSupport : PreconnectedOnSupport G
  euler :
    Nat.card G.edgeSet + 2 =
      G.support.ncard + Nat.card rotation.Face
  facePerm_sq_ne_self :
    ∀ d : G.Dart,
      rotation.facePerm (rotation.facePerm d) ≠ d

namespace SphericalRotationSystem

variable {V : Type u} [Finite V]
variable {G : SimpleGraph V}

/-- Euler's relation in the finite `edgeFinset`/`faceCard` presentation. -/
theorem euler_edgeFinset
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (S : SphericalRotationSystem G) :
    G.edgeFinset.card + 2 =
      G.support.ncard + S.rotation.faceCard := by
  have hEdge :
      Nat.card G.edgeSet = G.edgeFinset.card := by
    rw [Nat.card_eq_fintype_card]
    exact SimpleGraph.card_edgeSet

  have hFace :
      Nat.card S.rotation.Face = S.rotation.faceCard := by
    rw [Nat.card_eq_fintype_card]
    rfl

  have hEuler := S.euler
  omega

end SphericalRotationSystem

/-! ## Three darts on every face -/

namespace SphericalRotationSystem

variable {V : Type u} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/--
The no-digon field of a spherical rotation system, together with the existing
no-fixed-dart theorem for `facePerm`, gives the usual lower bound three on every
face boundary.
-/
theorem faceLengthAtLeastThree
    (S : SphericalRotationSystem G) :
    S.rotation.FaceLengthAtLeastThree := by
  intro f
  refine Quotient.inductionOn f ?_
  intro d
  change
    3 ≤
      Fintype.card
        (S.rotation.BoundaryDart (S.rotation.faceOfDart d))

  let b0 :
      S.rotation.BoundaryDart (S.rotation.faceOfDart d) :=
    ⟨d, rfl⟩

  let b1 :
      S.rotation.BoundaryDart (S.rotation.faceOfDart d) :=
    ⟨S.rotation.facePerm d,
      RotationSystem.faceOfDart_facePerm S.rotation d⟩

  let b2 :
      S.rotation.BoundaryDart (S.rotation.faceOfDart d) :=
    ⟨S.rotation.facePerm (S.rotation.facePerm d), by
      calc
        S.rotation.faceOfDart
            (S.rotation.facePerm (S.rotation.facePerm d))
            =
          S.rotation.faceOfDart (S.rotation.facePerm d) :=
            RotationSystem.faceOfDart_facePerm
              S.rotation (S.rotation.facePerm d)
        _ = S.rotation.faceOfDart d :=
            RotationSystem.faceOfDart_facePerm S.rotation d⟩

  have hb01 : b0 ≠ b1 := by
    intro h
    apply S.rotation.facePerm_apply_ne_self d
    exact (congrArg Subtype.val h).symm

  have hb12 : b1 ≠ b2 := by
    intro h
    apply S.rotation.facePerm_apply_ne_self d
    have h' :=
      S.rotation.facePerm.injective
        (congrArg Subtype.val h)
    exact h'.symm

  have hb02 : b0 ≠ b2 := by
    intro h
    apply S.facePerm_sq_ne_self d
    exact (congrArg Subtype.val h).symm

  have hb0not :
      b0 ∉
        ({b1, b2} :
          Finset
            (S.rotation.BoundaryDart
              (S.rotation.faceOfDart d))) := by
    simp [hb01, hb02]

  have hb1not :
      b1 ∉
        ({b2} :
          Finset
            (S.rotation.BoundaryDart
              (S.rotation.faceOfDart d))) := by
    simp [hb12]

  have hthree :
      ({b0, b1, b2} :
        Finset
          (S.rotation.BoundaryDart
            (S.rotation.faceOfDart d))).card = 3 := by
    rw [Finset.card_insert_of_notMem hb0not]
    rw [Finset.card_insert_of_notMem hb1not]
    simp

  calc
    3 =
        ({b0, b1, b2} :
          Finset
            (S.rotation.BoundaryDart
              (S.rotation.faceOfDart d))).card :=
      hthree.symm
    _ ≤
        Fintype.card
          (S.rotation.BoundaryDart
            (S.rotation.faceOfDart d)) :=
      Finset.card_le_univ _

end SphericalRotationSystem

/-! ## Forgetting tree--cotree data -/

namespace RotationSystem.TreeCotreeCertificate

variable {V : Type u} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {R : RotationSystem G}

/-- A tree–cotree certificate induces a spherical rotation when all vertices are
active and there are at least three vertices. The size bound excludes two-dart
faces. -/
noncomputable def toSphericalRotationSystem
    (C : R.TreeCotreeCertificate)
    (hSupport : G.support = Set.univ)
    (hV : 3 ≤ Fintype.card V) :
    SphericalRotationSystem G where
  rotation := R

  preconnectedOnSupport :=
    preconnectedOnSupport_of_preconnected
      (C.primalTree_isTree.preconnected.mono C.primalTree_le)

  euler := by
    have hEdge :
        Nat.card G.edgeSet = G.edgeFinset.card := by
      rw [Nat.card_eq_fintype_card]
      exact SimpleGraph.card_edgeSet

    have hSupportCard :
        G.support.ncard = Fintype.card V := by
      rw [hSupport, Set.ncard_univ, Nat.card_eq_fintype_card]

    have hFace :
        Nat.card R.Face = R.faceCard := by
      rw [Nat.card_eq_fintype_card]
      rfl

    have hEuler :
        G.edgeFinset.card + 2 =
          Fintype.card V + R.faceCard :=
      C.euler_nat

    omega

  facePerm_sq_ne_self := by
    intro d
    exact
      R.facePerm_sq_ne_self_of_preconnected
        (C.primalTree_isTree.preconnected.mono C.primalTree_le)
        hV d

@[simp]
theorem toSphericalRotationSystem_rotation
    (C : R.TreeCotreeCertificate)
    (hSupport : G.support = Set.univ)
    (hV : 3 ≤ Fintype.card V) :
    (C.toSphericalRotationSystem hSupport hV).rotation = R :=
  rfl

end RotationSystem.TreeCotreeCertificate

/-! ## Four darts on bipartite faces -/

namespace RotationSystem

variable {V : Type u} {G : SimpleGraph V}

/-- Every face boundary has at least four darts. -/
def FaceLengthAtLeastFour
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (R : RotationSystem G) : Prop :=
  ∀ f : R.Face, 4 ≤ R.faceDegree f

/-- In `Fin 2`, two consecutive colour changes return to the first colour. -/
theorem finTwo_eq_of_ne_ne
    {a b c : Fin 2}
    (hab : a ≠ b)
    (hbc : b ≠ c) :
    a = c := by
  fin_cases a <;>
    fin_cases b <;>
    fin_cases c <;>
    simp_all

/-- A three-step face orbit is impossible in a proper two-colouring. -/
theorem facePerm_cube_ne_self_of_coloring
    (R : RotationSystem G)
    (C : G.Coloring (Fin 2))
    (d : G.Dart) :
    R.facePerm (R.facePerm (R.facePerm d)) ≠ d := by
  have h01 :
      C d.fst ≠ C (R.facePerm d).fst := by
    rw [R.facePerm_fst d]
    exact C.valid d.adj

  have h12 :
      C (R.facePerm d).fst ≠
        C (R.facePerm (R.facePerm d)).fst := by
    rw [R.facePerm_fst (R.facePerm d)]
    exact C.valid (R.facePerm d).adj

  have h23 :
      C (R.facePerm (R.facePerm d)).fst ≠
        C (R.facePerm (R.facePerm (R.facePerm d))).fst := by
    rw [R.facePerm_fst (R.facePerm (R.facePerm d))]
    exact C.valid (R.facePerm (R.facePerm d)).adj

  have h02 :
      C d.fst =
        C (R.facePerm (R.facePerm d)).fst :=
    finTwo_eq_of_ne_ne h01 h12

  have h03 :
      C d.fst ≠
        C (R.facePerm (R.facePerm (R.facePerm d))).fst := by
    intro h
    apply h23
    calc
      C (R.facePerm (R.facePerm d)).fst
          = C d.fst := h02.symm
      _ =
          C (R.facePerm (R.facePerm (R.facePerm d))).fst := h

  intro hcube
  apply h03
  exact
    (congrArg
      (fun e : G.Dart => C e.fst)
      hcube).symm

end RotationSystem

namespace RotationSystem

variable {V : Type u} {G : SimpleGraph V}

/-- If every face has length at least four, then `4F ≤ 2E`. -/
theorem four_mul_faceCard_le_twice_card_edges
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (R : RotationSystem G)
    (hFace : R.FaceLengthAtLeastFour) :
    4 * R.faceCard ≤ 2 * G.edgeFinset.card := by
  calc
    4 * R.faceCard =
        ∑ _f : R.Face, 4 := by
      simp [RotationSystem.faceCard, Nat.mul_comm]
    _ ≤
        ∑ f : R.Face, R.faceDegree f := Finset.sum_le_sum (fun f _hf => hFace f)
    _ =
        2 * G.edgeFinset.card :=
      R.sum_faceDegree_eq_twice_card_edges

end RotationSystem

namespace SphericalRotationSystem

variable {V : Type u} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A proper two-colouring raises the face-length bound from three to four. -/
theorem faceLengthAtLeastFour_of_coloring
    (S : SphericalRotationSystem G)
    (C : G.Coloring (Fin 2)) :
    S.rotation.FaceLengthAtLeastFour := by
  intro f
  refine Quotient.inductionOn f ?_
  intro d

  change
    4 ≤
      Fintype.card
        (S.rotation.BoundaryDart (S.rotation.faceOfDart d))

  let b0 :
      S.rotation.BoundaryDart (S.rotation.faceOfDart d) :=
    ⟨d, rfl⟩

  let b1 :
      S.rotation.BoundaryDart (S.rotation.faceOfDart d) :=
    ⟨S.rotation.facePerm d,
      RotationSystem.faceOfDart_facePerm S.rotation d⟩

  let b2 :
      S.rotation.BoundaryDart (S.rotation.faceOfDart d) :=
    ⟨S.rotation.facePerm (S.rotation.facePerm d), by
      calc
        S.rotation.faceOfDart
            (S.rotation.facePerm (S.rotation.facePerm d))
            =
          S.rotation.faceOfDart (S.rotation.facePerm d) :=
            RotationSystem.faceOfDart_facePerm
              S.rotation (S.rotation.facePerm d)
        _ = S.rotation.faceOfDart d :=
            RotationSystem.faceOfDart_facePerm S.rotation d⟩

  let b3 :
      S.rotation.BoundaryDart (S.rotation.faceOfDart d) :=
    ⟨S.rotation.facePerm
        (S.rotation.facePerm (S.rotation.facePerm d)), by
      calc
        S.rotation.faceOfDart
            (S.rotation.facePerm
              (S.rotation.facePerm (S.rotation.facePerm d)))
            =
          S.rotation.faceOfDart
            (S.rotation.facePerm (S.rotation.facePerm d)) :=
              RotationSystem.faceOfDart_facePerm
                S.rotation
                (S.rotation.facePerm (S.rotation.facePerm d))
        _ =
          S.rotation.faceOfDart (S.rotation.facePerm d) :=
            RotationSystem.faceOfDart_facePerm
              S.rotation (S.rotation.facePerm d)
        _ = S.rotation.faceOfDart d :=
            RotationSystem.faceOfDart_facePerm S.rotation d⟩

  have hb01 : b0 ≠ b1 := by
    intro h
    apply S.rotation.facePerm_apply_ne_self d
    exact (congrArg Subtype.val h).symm

  have hb12 : b1 ≠ b2 := by
    intro h
    apply S.rotation.facePerm_apply_ne_self
      (S.rotation.facePerm d)
    exact (congrArg Subtype.val h).symm

  have hb23 : b2 ≠ b3 := by
    intro h
    apply S.rotation.facePerm_apply_ne_self
      (S.rotation.facePerm (S.rotation.facePerm d))
    exact (congrArg Subtype.val h).symm

  have hb02 : b0 ≠ b2 := by
    intro h
    apply S.facePerm_sq_ne_self d
    exact (congrArg Subtype.val h).symm

  have hb13 : b1 ≠ b3 := by
    intro h
    have hvalue := congrArg Subtype.val h
    have hcancel :=
      S.rotation.facePerm.injective hvalue
    apply S.facePerm_sq_ne_self d
    exact hcancel.symm

  have hb03 : b0 ≠ b3 := by
    intro h
    exact
      (RotationSystem.facePerm_cube_ne_self_of_coloring S.rotation C d)
        ((congrArg Subtype.val h).symm)

  have hfour :
      ({b0, b1, b2, b3} :
        Finset
          (S.rotation.BoundaryDart
            (S.rotation.faceOfDart d))).card = 4 := by
    simp [hb01, hb02, hb03, hb12, hb13, hb23]

  calc
    4 =
        ({b0, b1, b2, b3} :
          Finset
            (S.rotation.BoundaryDart
              (S.rotation.faceOfDart d))).card :=
      hfour.symm
    _ ≤
        Fintype.card
          (S.rotation.BoundaryDart
            (S.rotation.faceOfDart d)) :=
      Finset.card_le_univ _

end SphericalRotationSystem

/-! ## The two Kuratowski graphs -/

/-- `K5` has ten edges. -/
theorem K5_edgeCard_spherical :
    K5.edgeFinset.card = 10 := by
  calc
    K5.edgeFinset.card =
        (Fintype.card (Fin 5)).choose 2 := by
      simpa [K5] using
        (SimpleGraph.card_edgeFinset_top_eq_card_choose_two
          (V := Fin 5))
    _ = 10 := by
      norm_num [Nat.choose]

/-- Every vertex of `K5` is active. -/
theorem K5_support_eq_univ_spherical :
    K5.support = Set.univ := by
  simp [K5]

/--
Fix the adjacency decision for `K3,3` so every use of `edgeFinset` below is
definitionally based on the same instance.
-/
noncomputable local instance k33DecidableAdj :
    DecidableRel K33.Adj :=
  Classical.decRel K33.Adj

/--
`K3,3` has nine edges.

The proof explicitly identifies its nine edges with `Fin 3 × Fin 3`.
-/
theorem K33_edgeCard_spherical :
    K33.edgeFinset.card = 9 := by
  classical

  let f : Fin 3 × Fin 3 → Sym2 (Fin 3 ⊕ Fin 3) :=
    fun p => s(Sum.inl p.1, Sum.inr p.2)

  have hf : Function.Injective f := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    change
      s(Sum.inl a, Sum.inr b) =
        s(Sum.inl c, Sum.inr d) at h

    have hrel := Sym2.exact h
    rw [Sym2.rel_iff] at hrel

    rcases hrel with hsame | hswap
    · cases hsame.1
      cases hsame.2
      rfl
    · cases hswap.1

  have hEdges :
      K33.edgeFinset =
        (Finset.univ : Finset (Fin 3 × Fin 3)).image f := by
    ext e
    refine Sym2.inductionOn e ?_
    intro x y
    constructor

    · intro he
      have hadj : K33.Adj x y := by
        simpa using he

      cases x with
      | inl a =>
          cases y with
          | inl b =>
              have : False := by
                simp [K33] at hadj
              exact this.elim
          | inr b =>
              exact
                Finset.mem_image.mpr
                  ⟨(a, b), Finset.mem_univ _, rfl⟩

      | inr b =>
          cases y with
          | inl a =>
              exact
                Finset.mem_image.mpr
                  ⟨(a, b), Finset.mem_univ _, by
                    simp [f, Sym2.eq]⟩
          | inr c =>
              have : False := by
                simp [K33] at hadj
              exact this.elim

    · intro he
      rcases Finset.mem_image.mp he with
        ⟨p, _hp, hpe⟩
      rw [← hpe]
      rcases p with ⟨a, b⟩
      simp [f, K33]

  calc
    K33.edgeFinset.card =
        ((Finset.univ :
          Finset (Fin 3 × Fin 3)).image f).card := by
      rw [hEdges]
    _ =
        (Finset.univ :
          Finset (Fin 3 × Fin 3)).card :=
      Finset.card_image_of_injective _ hf
    _ = 9 := by
      simp

/-- The canonical proper two-colouring of `K3,3`. -/
def K33Coloring_spherical :
    K33.Coloring (Fin 2) :=
  SimpleGraph.Coloring.mk
    (fun v =>
      match v with
      | Sum.inl _ => 0
      | Sum.inr _ => 1)
    (by
      intro x y hxy
      rcases x with a | a <;>
        rcases y with b | b <;>
        simp [K33] at hxy ⊢)

/-- Every vertex of `K3,3` is active. -/
theorem K33_support_eq_univ_spherical :
    K33.support = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  rw [SimpleGraph.mem_support]
  rcases x with a | b
  · exact
      ⟨Sum.inr 0, by
        simp [K33]⟩
  · exact
      ⟨Sum.inl 0, by
        simp [K33]⟩

/-! ## The obstruction graphs are not spherical -/

/-- `K5` admits no spherical rotation system. -/
theorem K5_not_sphericalRotationSystem :
    ¬ Nonempty (SphericalRotationSystem K5) := by
  rintro ⟨S⟩

  have hSupportCard :
      K5.support.ncard = 5 := by
    rw [K5_support_eq_univ_spherical]
    simp

  have hFace3 :
      S.rotation.FaceLengthAtLeastThree :=
    SphericalRotationSystem.faceLengthAtLeastThree S

  have hFaces :
      3 * S.rotation.faceCard ≤
        2 * K5.edgeFinset.card :=
    RotationSystem.three_mul_faceCard_le_twice_card_edges
      S.rotation hFace3

  have hEuler :
      K5.edgeFinset.card + 2 =
        K5.support.ncard + S.rotation.faceCard :=
    SphericalRotationSystem.euler_edgeFinset S

  have hEdges :
      K5.edgeFinset.card = 10 :=
    K5_edgeCard_spherical

  omega

/-- `K3,3` admits no spherical rotation system. -/
theorem K33_not_sphericalRotationSystem :
    ¬ Nonempty (SphericalRotationSystem K33) := by
  rintro ⟨S⟩

  have hSupportCard :
      K33.support.ncard = 6 := by
    rw [K33_support_eq_univ_spherical]
    simp

  have hFace4 :
      S.rotation.FaceLengthAtLeastFour :=
    SphericalRotationSystem.faceLengthAtLeastFour_of_coloring
      S K33Coloring_spherical

  have hFaces :
      4 * S.rotation.faceCard ≤
        2 * K33.edgeFinset.card :=
    RotationSystem.four_mul_faceCard_le_twice_card_edges
      S.rotation hFace4

  have hEuler :
      K33.edgeFinset.card + 2 =
        K33.support.ncard + S.rotation.faceCard :=
    SphericalRotationSystem.euler_edgeFinset S

  have hEdges :
      K33.edgeFinset.card = 9 :=
    K33_edgeCard_spherical

  omega

end GraphFormalization

end

/-! ## Subdivision models and suppression of internal vertices -/

section

/-!
In `Model H G`, the injection maps pattern vertices into the host. Reversing a
dart reverses its path. Internal vertices avoid the branch vertices, and paths
for distinct undirected edges have disjoint interiors. Restriction to the edges
used by the model makes each internal vertex eligible for suppression.
-/

set_option maxHeartbeats 10000000

namespace GraphFormalization

universe u v

open SimpleGraph

namespace TopologicalMinor

variable {V : Type u} {W : Type v}
variable {G : SimpleGraph V} {H : SimpleGraph W}

def internalVertexSet {a b : V} (p : G.Walk a b) : Set V :=
  {z | z ∈ p.support ∧ z ≠ a ∧ z ≠ b}

@[simp] theorem mem_internalVertexSet_iff {a b z : V} (p : G.Walk a b) :
    z ∈ internalVertexSet p ↔
      z ∈ p.support ∧ z ≠ a ∧ z ≠ b :=
  Iff.rfl

@[simp] theorem internalVertexSet_toWalk {a b : V} (h : G.Adj a b) :
    internalVertexSet h.toWalk = ∅ := by
  ext z
  simp [internalVertexSet, SimpleGraph.Adj.toWalk]
  intro hz hza
  rcases hz with hza' | hzb
  · exact False.elim (hza hza')
  · exact hzb

structure Model (H : SimpleGraph W) (G : SimpleGraph V) where
  branch : W ↪ V
  path :
    ∀ d : H.Dart,
      G.Walk (branch d.fst) (branch d.snd)
  path_isPath :
    ∀ d : H.Dart,
      (path d).IsPath
  path_reverse :
    ∀ d : H.Dart,
      path d.symm = (path d).reverse
  branch_avoids_internal :
    ∀ (d : H.Dart) (z : V),
      z ∈ internalVertexSet (path d) →
      z ∉ Set.range branch
  internally_disjoint :
    ∀ d e : H.Dart,
      d.edge ≠ e.edge →
      Disjoint
        (internalVertexSet (path d))
        (internalVertexSet (path e))

def HasTopologicalMinor (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  Nonempty (Model H G)

def Model.refl (H : SimpleGraph W) : Model H H where
  branch := Function.Embedding.refl W
  path := fun d => d.adj.toWalk
  path_isPath := fun d =>
    SimpleGraph.Walk.IsPath.of_adj d.adj
  path_reverse := by
    intro d
    simp
  branch_avoids_internal := by
    intro d z hz
    simp at hz
  internally_disjoint := by
    intro d e hde
    simp

theorem hasTopologicalMinor_refl (H : SimpleGraph W) :
    HasTopologicalMinor H H :=
  ⟨Model.refl H⟩

variable {V : Type u} {W : Type v}
variable {G G' : SimpleGraph V} {H : SimpleGraph W}

def Model.mono (M : Model H G) (hGG' : G ≤ G') : Model H G' where
  branch := M.branch
  path := fun d =>
    (M.path d).mapLe hGG'
  path_isPath := fun d =>
    (M.path_isPath d).mapLe hGG'
  path_reverse := by
    intro d
    rw [M.path_reverse d]
    change
      ((M.path d).reverse).map (SimpleGraph.Hom.ofLE hGG') =
        ((M.path d).map (SimpleGraph.Hom.ofLE hGG')).reverse
    exact
      (SimpleGraph.Walk.reverse_map
        (f := SimpleGraph.Hom.ofLE hGG')
        (p := M.path d)).symm
  branch_avoids_internal := by
    intro d z hz
    apply M.branch_avoids_internal d z
    simpa only [
      internalVertexSet,
      SimpleGraph.Walk.support_mapLe_eq_support
    ] using hz
  internally_disjoint := by
    intro d e hde
    simpa only [
      internalVertexSet,
      SimpleGraph.Walk.support_mapLe_eq_support
    ] using M.internally_disjoint d e hde

theorem hasTopologicalMinor_mono (hGG' : G ≤ G') (h : HasTopologicalMinor G H) :
    HasTopologicalMinor G' H := by
  rcases h with ⟨M⟩
  exact ⟨M.mono hGG'⟩

theorem hasTopologicalMinor_of_le {G H : SimpleGraph V} (hHG : H ≤ G) :
    HasTopologicalMinor G H :=
  ⟨(Model.refl H).mono hHG⟩

variable {V : Type u} {W : Type v}
variable {G G' : SimpleGraph V} {H : SimpleGraph W}

def Model.transferHost (M : Model H G) (G' : SimpleGraph V)
    (hEdges : ∀ d : H.Dart, ∀ e ∈ (M.path d).edges, e ∈ G'.edgeSet) :
    Model H G' where
  branch := M.branch
  path := fun d =>
    (M.path d).transfer G' (hEdges d)
  path_isPath := by
    intro d
    simpa only [
      SimpleGraph.Walk.isPath_def,
      SimpleGraph.Walk.support_transfer
    ] using M.path_isPath d
  path_reverse := by
    intro d
    simpa only [M.path_reverse d] using
      (SimpleGraph.Walk.reverse_transfer
        (M.path d) (hEdges d)).symm
  branch_avoids_internal := by
    intro d z hz
    apply M.branch_avoids_internal d z
    simpa only [
      internalVertexSet,
      SimpleGraph.Walk.support_transfer
    ] using hz
  internally_disjoint := by
    intro d e hde
    simpa only [
      internalVertexSet,
      SimpleGraph.Walk.support_transfer
    ] using M.internally_disjoint d e hde

def Model.edgeSupportGraph (M : Model H G) : SimpleGraph V where
  Adj a b :=
    ∃ d : H.Dart, s(a, b) ∈ (M.path d).edges
  symm := by
    rintro a b ⟨d, hd⟩
    exact ⟨d, by simpa only [Sym2.eq_swap] using hd⟩
  loopless := ⟨by
    intro a haa
    rcases haa with ⟨d, hd⟩
    have hedge : s(a, a) ∈ G.edgeSet :=
      (M.path d).edges_subset_edgeSet hd
    simp at hedge⟩

theorem Model.edgeSupportGraph_le (M : Model H G) :
    M.edgeSupportGraph ≤ G := by
  intro a b hab
  rcases hab with ⟨d, hd⟩
  have hedge : s(a, b) ∈ G.edgeSet :=
    (M.path d).edges_subset_edgeSet hd
  simpa using hedge

theorem Model.path_edges_subset_edgeSupportGraph (M : Model H G) (d : H.Dart) :
    ∀ e ∈ (M.path d).edges,
      e ∈ M.edgeSupportGraph.edgeSet := by
  intro e
  refine Sym2.inductionOn e ?_
  intro a b he
  change ∃ d' : H.Dart, s(a, b) ∈ (M.path d').edges
  exact ⟨d, he⟩

def Model.restrictToEdgeSupport (M : Model H G) :
    Model H M.edgeSupportGraph :=
  M.transferHost M.edgeSupportGraph
    (M.path_edges_subset_edgeSupportGraph)

theorem Model.hasTopologicalMinor_edgeSupportGraph (M : Model H G) :
    HasTopologicalMinor M.edgeSupportGraph H :=
  ⟨M.restrictToEdgeSupport⟩

theorem exists_model_edgeSupportGraph (h : HasTopologicalMinor G H) :
    ∃ M : Model H G,
      M.edgeSupportGraph ≤ G ∧
      HasTopologicalMinor M.edgeSupportGraph H := by
  rcases h with ⟨M⟩
  exact
    ⟨M,
      M.edgeSupportGraph_le,
      M.hasTopologicalMinor_edgeSupportGraph⟩

@[simp] theorem Model.edgeSupportGraph_adj (M : Model H G) (a b : V) :
    M.edgeSupportGraph.Adj a b ↔
      ∃ d : H.Dart, s(a, b) ∈ (M.path d).edges :=
  Iff.rfl

variable {V : Type u} {W : Type v}
variable {G : SimpleGraph V} {H : SimpleGraph W}

namespace Model

variable (M : Model H G)

noncomputable def usedVertexFinset [Fintype H.Dart] [DecidableEq V] : Finset V :=
  (Finset.univ : Finset H.Dart).biUnion
    (fun d => (M.path d).support.toFinset)

@[simp] theorem mem_usedVertexFinset_iff [Fintype H.Dart] [DecidableEq V] (z : V) :
    z ∈ M.usedVertexFinset ↔
      ∃ d : H.Dart, z ∈ (M.path d).support := by
  classical
  simp [usedVertexFinset]

theorem branch_fst_mem_usedVertexFinset_of_dart
    [Fintype H.Dart] [DecidableEq V] (d : H.Dart) :
    M.branch d.fst ∈ M.usedVertexFinset := by
  rw [mem_usedVertexFinset_iff]
  exact ⟨d, (M.path d).start_mem_support⟩

theorem branch_snd_mem_usedVertexFinset_of_dart
    [Fintype H.Dart] [DecidableEq V] (d : H.Dart) :
    M.branch d.snd ∈ M.usedVertexFinset := by
  rw [mem_usedVertexFinset_iff]
  exact ⟨d, (M.path d).end_mem_support⟩

theorem edgeSupportGraph_adj_endpoints_mem_usedVertexFinset
    [Fintype H.Dart] [DecidableEq V] {a b : V}
    (hab : M.edgeSupportGraph.Adj a b) :
    a ∈ M.usedVertexFinset ∧ b ∈ M.usedVertexFinset := by
  rcases hab with ⟨d, hd⟩
  constructor
  · rw [mem_usedVertexFinset_iff]
    refine ⟨d, ?_⟩
    rw [SimpleGraph.Walk.mem_support_iff_exists_mem_edges]
    exact Or.inr ⟨s(a, b), hd, by simp⟩
  · rw [mem_usedVertexFinset_iff]
    refine ⟨d, ?_⟩
    rw [SimpleGraph.Walk.mem_support_iff_exists_mem_edges]
    exact Or.inr ⟨s(a, b), hd, by simp⟩

noncomputable def internalUsedVertexFinset
    [Fintype W] [Fintype H.Dart] [DecidableEq V] : Finset V :=
  M.usedVertexFinset.filter
    (fun z => ∀ w : W, z ≠ M.branch w)

@[simp] theorem mem_internalUsedVertexFinset_iff
    [Fintype W] [Fintype H.Dart] [DecidableEq V] (z : V) :
    z ∈ M.internalUsedVertexFinset ↔
      (∃ d : H.Dart, z ∈ (M.path d).support) ∧
        ∀ w : W, z ≠ M.branch w := by
  classical
  simp [internalUsedVertexFinset]

theorem internalUsedVertexFinset_subset_usedVertexFinset
    [Fintype W] [Fintype H.Dart] [DecidableEq V] :
    M.internalUsedVertexFinset ⊆ M.usedVertexFinset := by
  classical
  exact Finset.filter_subset _ _

theorem branch_not_mem_internalUsedVertexFinset
    [Fintype W] [Fintype H.Dart] [DecidableEq V] (w : W) :
    M.branch w ∉ M.internalUsedVertexFinset := by
  classical
  rw [mem_internalUsedVertexFinset_iff]
  rintro ⟨_, hnot⟩
  exact hnot w rfl

theorem internalVertex_mem_internalUsedVertexFinset
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {d : H.Dart} {z : V}
    (hz : z ∈ internalVertexSet (M.path d)) :
    z ∈ M.internalUsedVertexFinset := by
  classical
  rw [mem_internalUsedVertexFinset_iff]
  refine ⟨⟨d, hz.1⟩, ?_⟩
  intro w hzw
  exact M.branch_avoids_internal d z hz ⟨w, hzw.symm⟩

structure InternalOccurrence (z : V) where
  dart : H.Dart
  mem : z ∈ internalVertexSet (M.path dart)

theorem internalOccurrence_exists
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    (z : V) (hz : z ∈ M.internalUsedVertexFinset) :
    Nonempty (M.InternalOccurrence z) := by
  classical
  rw [mem_internalUsedVertexFinset_iff] at hz
  rcases hz with ⟨⟨d, hzsupp⟩, hnotbranch⟩
  exact
    ⟨{
      dart := d
      mem := ⟨hzsupp, hnotbranch d.fst, hnotbranch d.snd⟩
    }⟩

theorem internalOccurrences_same_edge {z : V}
    (A B : M.InternalOccurrence z) :
    A.dart.edge = B.dart.edge := by
  by_contra hne
  have hdis := M.internally_disjoint A.dart B.dart hne
  exact Set.disjoint_left.1 hdis A.mem B.mem

noncomputable def canonicalInternalOccurrence
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    (z : V) (hz : z ∈ M.internalUsedVertexFinset) :
    M.InternalOccurrence z :=
  Classical.choice (M.internalOccurrence_exists z hz)

noncomputable def representedEdgeAt
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    (z : V) (hz : z ∈ M.internalUsedVertexFinset) : Sym2 W :=
  (M.canonicalInternalOccurrence z hz).dart.edge

theorem internalOccurrence_edge_eq_representedEdgeAt
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset)
    (A : M.InternalOccurrence z) :
    A.dart.edge = M.representedEdgeAt z hz := by
  exact
    M.internalOccurrences_same_edge A
      (M.canonicalInternalOccurrence z hz)

end Model

variable {V : Type u} {W : Type v}
variable {G : SimpleGraph V} {H : SimpleGraph W}

namespace Model

variable (M : Model H G)

noncomputable def canonicalInternalPath
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    (z : V) (hz : z ∈ M.internalUsedVertexFinset) :
    G.Walk
      (M.branch (M.canonicalInternalOccurrence z hz).dart.fst)
      (M.branch (M.canonicalInternalOccurrence z hz).dart.snd) :=
  M.path (M.canonicalInternalOccurrence z hz).dart

theorem mem_internalVertexSet_canonicalInternalPath
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset) :
    z ∈ internalVertexSet (M.canonicalInternalPath z hz) := (M.canonicalInternalOccurrence z hz).mem

theorem edgeSupportGraph_adj_iff_canonicalInternalPath_toSubgraph_adj
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z x : V} (hz : z ∈ M.internalUsedVertexFinset) :
    M.edgeSupportGraph.Adj z x ↔
      (M.canonicalInternalPath z hz).toSubgraph.Adj z x := by
  classical
  let A : M.InternalOccurrence z :=
    M.canonicalInternalOccurrence z hz
  have hzspec := (M.mem_internalUsedVertexFinset_iff z).1 hz
  constructor
  · rintro ⟨e, he⟩
    have hzsupp : z ∈ (M.path e).support := by
      rw [SimpleGraph.Walk.mem_support_iff_exists_mem_edges]
      exact Or.inr ⟨s(z, x), he, by simp⟩
    let B : M.InternalOccurrence z :=
      {
        dart := e
        mem := ⟨hzsupp, hzspec.2 e.fst, hzspec.2 e.snd⟩
      }
    have hedge : e.edge = A.dart.edge :=
      M.internalOccurrences_same_edge B A
    have hpath : s(z, x) ∈ (M.path A.dart).edges := by
      rcases (SimpleGraph.dart_edge_eq_iff e A.dart).mp hedge with
        hsame | hsymm
      · subst e
        exact he
      · subst e
        rw [M.path_reverse A.dart] at he
        change s(z, x) ∈ (M.path A.dart).reverse.edgeSet at he
        change s(z, x) ∈ (M.path A.dart).edgeSet
        simpa only [SimpleGraph.Walk.edgeSet_reverse] using he
    have hadj : (M.path A.dart).toSubgraph.Adj z x :=
      SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mpr hpath
    simpa [canonicalInternalPath, A] using hadj
  · intro hadj
    have hadj' : (M.path A.dart).toSubgraph.Adj z x := by
      simpa [canonicalInternalPath, A] using hadj
    have he : s(z, x) ∈ (M.path A.dart).edges :=
      SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mp hadj'
    exact ⟨A.dart, he⟩

theorem edgeSupportGraph_neighborSet_eq_canonicalInternalPath
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset) :
    M.edgeSupportGraph.neighborSet z =
      (M.canonicalInternalPath z hz).toSubgraph.neighborSet z := by
  ext x
  rw [M.edgeSupportGraph.mem_neighborSet,
      SimpleGraph.Subgraph.mem_neighborSet]
  exact M.edgeSupportGraph_adj_iff_canonicalInternalPath_toSubgraph_adj hz

noncomputable def canonicalInternalIndex
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    (z : V) (hz : z ∈ M.internalUsedVertexFinset) : ℕ :=
  (M.canonicalInternalPath z hz).support.idxOf z

theorem getVert_canonicalInternalIndex
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset) :
    (M.canonicalInternalPath z hz).getVert
        (M.canonicalInternalIndex z hz) = z := by
  apply SimpleGraph.Walk.getVert_support_idxOf
  exact (M.mem_internalVertexSet_canonicalInternalPath hz).1

theorem canonicalInternalIndex_ne_zero
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset) :
    M.canonicalInternalIndex z hz ≠ 0 := by
  intro hzero
  have hget := M.getVert_canonicalInternalIndex hz
  rw [hzero, SimpleGraph.Walk.getVert_zero] at hget
  exact (M.mem_internalVertexSet_canonicalInternalPath hz).2.1 hget.symm

theorem canonicalInternalIndex_lt_length
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset) :
    M.canonicalInternalIndex z hz <
      (M.canonicalInternalPath z hz).length := by
  have hle :
      M.canonicalInternalIndex z hz ≤
        (M.canonicalInternalPath z hz).length := by
    unfold canonicalInternalIndex
    have hlt :=
      List.idxOf_lt_length_of_mem
        (M.mem_internalVertexSet_canonicalInternalPath hz).1
    simpa [SimpleGraph.Walk.length_support] using hlt
  exact lt_of_le_of_ne hle (by
    intro heq
    have hget := M.getVert_canonicalInternalIndex hz
    rw [heq, SimpleGraph.Walk.getVert_length] at hget
    exact
      (M.mem_internalVertexSet_canonicalInternalPath hz).2.2 hget.symm)

theorem ncard_neighborSet_edgeSupportGraph_internal_eq_two
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset) :
    (M.edgeSupportGraph.neighborSet z).ncard = 2 := by
  rw [M.edgeSupportGraph_neighborSet_eq_canonicalInternalPath hz]
  have hp : (M.canonicalInternalPath z hz).IsPath := by
    simpa [canonicalInternalPath] using
      M.path_isPath
        (M.canonicalInternalOccurrence z hz).dart
  have hcard :=
    hp.ncard_neighborSet_toSubgraph_internal_eq_two
      (M.canonicalInternalIndex_ne_zero hz)
      (M.canonicalInternalIndex_lt_length hz)
  simpa only [M.getVert_canonicalInternalIndex hz] using hcard

end Model

variable {V : Type u} {W : Type v}
variable {G : SimpleGraph V} {H : SimpleGraph W}

def suppressVertexSpanning (G : SimpleGraph V) (z : V) : SimpleGraph V where
  Adj a b :=
    a ≠ z ∧ b ≠ z ∧ a ≠ b ∧
      (G.Adj a b ∨ (G.Adj a z ∧ G.Adj z b))
  symm := by
    intro a b h
    refine ⟨h.2.1, h.1, h.2.2.1.symm, ?_⟩
    rcases h.2.2.2 with hab | ⟨haz, hzb⟩
    · exact Or.inl hab.symm
    · exact Or.inr ⟨hzb.symm, haz.symm⟩
  loopless := ⟨by
    intro a h
    exact h.2.2.1 rfl⟩

@[simp] theorem suppressVertexSpanning_adj_iff
    (G : SimpleGraph V) (z a b : V) :
    (suppressVertexSpanning G z).Adj a b ↔
      a ≠ z ∧ b ≠ z ∧ a ≠ b ∧
        (G.Adj a b ∨ (G.Adj a z ∧ G.Adj z b)) :=
  Iff.rfl

@[simp] theorem not_suppressVertexSpanning_adj_left
    (G : SimpleGraph V) (z x : V) :
    ¬ (suppressVertexSpanning G z).Adj z x := by
  simp [suppressVertexSpanning]

@[simp] theorem not_suppressVertexSpanning_adj_right
    (G : SimpleGraph V) (z x : V) :
    ¬ (suppressVertexSpanning G z).Adj x z := by
  simp [suppressVertexSpanning]

theorem suppressVertexSpanning_adj_of_adj
    (G : SimpleGraph V) (z : V) {a b : V}
    (hab : G.Adj a b) (haz : a ≠ z) (hbz : b ≠ z) :
    (suppressVertexSpanning G z).Adj a b := ⟨haz, hbz, hab.ne, Or.inl hab⟩

theorem suppressVertexSpanning_adj_of_two_step
    (G : SimpleGraph V) (z : V) {a b : V}
    (haz : G.Adj a z) (hzb : G.Adj z b)
    (ha : a ≠ z) (hb : b ≠ z) (hab : a ≠ b) :
    (suppressVertexSpanning G z).Adj a b := ⟨ha, hb, hab, Or.inr ⟨haz, hzb⟩⟩

namespace Model

variable (M : Model H G)

noncomputable def canonicalInternalPred
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    (z : V) (hz : z ∈ M.internalUsedVertexFinset) : V :=
  (M.canonicalInternalPath z hz).getVert
    (M.canonicalInternalIndex z hz - 1)

noncomputable def canonicalInternalSucc
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    (z : V) (hz : z ∈ M.internalUsedVertexFinset) : V :=
  (M.canonicalInternalPath z hz).getVert
    (M.canonicalInternalIndex z hz + 1)

theorem canonicalInternalPath_isPath
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset) :
    (M.canonicalInternalPath z hz).IsPath := by
  simpa [canonicalInternalPath] using
    M.path_isPath (M.canonicalInternalOccurrence z hz).dart

theorem edgeSupportGraph_neighborSet_eq_pred_succ
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset) :
    M.edgeSupportGraph.neighborSet z =
      {M.canonicalInternalPred z hz,
       M.canonicalInternalSucc z hz} := by
  rw [M.edgeSupportGraph_neighborSet_eq_canonicalInternalPath hz]
  simpa only [
    canonicalInternalPred,
    canonicalInternalSucc,
    M.getVert_canonicalInternalIndex hz
  ] using
    (M.canonicalInternalPath_isPath hz).neighborSet_toSubgraph_internal
      (M.canonicalInternalIndex_ne_zero hz)
      (M.canonicalInternalIndex_lt_length hz)

theorem edgeSupportGraph_adj_canonicalInternalPred
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset) :
    M.edgeSupportGraph.Adj z (M.canonicalInternalPred z hz) := by
  have hmem :
      M.canonicalInternalPred z hz ∈
        M.edgeSupportGraph.neighborSet z := by
    rw [M.edgeSupportGraph_neighborSet_eq_pred_succ hz]
    simp
  exact (M.edgeSupportGraph.mem_neighborSet z _).mp hmem

theorem edgeSupportGraph_adj_canonicalInternalSucc
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset) :
    M.edgeSupportGraph.Adj z (M.canonicalInternalSucc z hz) := by
  have hmem :
      M.canonicalInternalSucc z hz ∈
        M.edgeSupportGraph.neighborSet z := by
    rw [M.edgeSupportGraph_neighborSet_eq_pred_succ hz]
    simp
  exact (M.edgeSupportGraph.mem_neighborSet z _).mp hmem

theorem canonicalInternalPred_ne_succ
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset) :
    M.canonicalInternalPred z hz ≠ M.canonicalInternalSucc z hz := by
  intro hEq
  have hcard :=
    M.ncard_neighborSet_edgeSupportGraph_internal_eq_two hz
  rw [M.edgeSupportGraph_neighborSet_eq_pred_succ hz, hEq] at hcard
  simp at hcard


theorem canonicalInternalPred_ne_vertex
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset) :
    M.canonicalInternalPred z hz ≠ z :=
  (M.edgeSupportGraph_adj_canonicalInternalPred hz).ne.symm

theorem canonicalInternalSucc_ne_vertex
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset) :
    M.canonicalInternalSucc z hz ≠ z :=
  (M.edgeSupportGraph_adj_canonicalInternalSucc hz).ne.symm

theorem suppressVertexSpanning_adj_canonicalInternalPred_succ
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset) :
    (suppressVertexSpanning M.edgeSupportGraph z).Adj
      (M.canonicalInternalPred z hz)
      (M.canonicalInternalSucc z hz) := by
  apply suppressVertexSpanning_adj_of_two_step M.edgeSupportGraph z
  · exact (M.edgeSupportGraph_adj_canonicalInternalPred hz).symm
  · exact M.edgeSupportGraph_adj_canonicalInternalSucc hz
  · exact M.canonicalInternalPred_ne_vertex hz
  · exact M.canonicalInternalSucc_ne_vertex hz
  · exact M.canonicalInternalPred_ne_succ hz

noncomputable def canonicalInternalShortcut
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    (z : V) (hz : z ∈ M.internalUsedVertexFinset) :
    (suppressVertexSpanning M.edgeSupportGraph z).Walk
      (M.canonicalInternalPred z hz)
      (M.canonicalInternalSucc z hz) :=
  (M.suppressVertexSpanning_adj_canonicalInternalPred_succ hz).toWalk

noncomputable def internalVerticesAfterSuppress
    [Fintype W] [Fintype H.Dart] [DecidableEq V] (z : V) : Finset V :=
  M.internalUsedVertexFinset.erase z

theorem card_internalVerticesAfterSuppress_lt
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset) :
    (M.internalVerticesAfterSuppress z).card <
      M.internalUsedVertexFinset.card := by
  classical
  rw [internalVerticesAfterSuppress, Finset.card_erase_of_mem hz]
  have hpos : 0 < M.internalUsedVertexFinset.card :=
    Finset.card_pos.mpr ⟨z, hz⟩
  omega

end Model

variable {V : Type u} {W : Type v}
variable {G : SimpleGraph V} {H : SimpleGraph W}

namespace Model

variable (M : Model H G)

theorem branch_ne_internalUsedVertex
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset) (w : W) :
    M.branch w ≠ z := (((M.mem_internalUsedVertexFinset_iff z).1 hz).2 w).symm

theorem mem_internalVertexSet_of_mem_path_support
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset)
    (d : H.Dart) (hzsupp : z ∈ (M.path d).support) :
    z ∈ internalVertexSet (M.path d) := by
  have hnotbranch := ((M.mem_internalUsedVertexFinset_iff z).1 hz).2
  exact ⟨hzsupp, hnotbranch d.fst, hnotbranch d.snd⟩

theorem mem_path_support_iff_edge_eq_representedEdgeAt
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset) (d : H.Dart) :
    z ∈ (M.path d).support ↔
      d.edge = M.representedEdgeAt z hz := by
  classical
  let A : M.InternalOccurrence z :=
    M.canonicalInternalOccurrence z hz
  constructor
  · intro hzsupp
    let B : M.InternalOccurrence z :=
      {
        dart := d
        mem := M.mem_internalVertexSet_of_mem_path_support hz d hzsupp
      }
    exact M.internalOccurrence_edge_eq_representedEdgeAt hz B
  · intro hedge
    have hedge' : d.edge = A.dart.edge := by
      simpa [representedEdgeAt, A] using hedge
    rcases
        (SimpleGraph.dart_edge_eq_iff d A.dart).mp hedge'
      with hsame | hsymm
    · subst d
      exact A.mem.1
    · subst d
      have hsupp :
          (M.path A.dart.symm).support =
            (M.path A.dart).support.reverse := by
        calc
          (M.path A.dart.symm).support =
              (M.path A.dart).reverse.support :=
            congrArg
              (fun p => p.support)
              (M.path_reverse A.dart)
          _ = (M.path A.dart).support.reverse :=
            SimpleGraph.Walk.support_reverse (M.path A.dart)
      exact hsupp.symm ▸ List.mem_reverse.mpr A.mem.1

theorem mem_path_support_iff_dart_eq_canonical_or_symm
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset) (d : H.Dart) :
    z ∈ (M.path d).support ↔
      d = (M.canonicalInternalOccurrence z hz).dart ∨
        d = (M.canonicalInternalOccurrence z hz).dart.symm := by
  rw [M.mem_path_support_iff_edge_eq_representedEdgeAt hz d]
  simpa [representedEdgeAt] using
    (SimpleGraph.dart_edge_eq_iff
      d (M.canonicalInternalOccurrence z hz).dart)

theorem not_mem_path_support_of_edge_ne_representedEdgeAt
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset)
    (d : H.Dart) (hde : d.edge ≠ M.representedEdgeAt z hz) :
    z ∉ (M.path d).support := by
  intro hzsupp
  exact
    hde
      ((M.mem_path_support_iff_edge_eq_representedEdgeAt hz d).1 hzsupp)

theorem symm_edge_ne_representedEdgeAt
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset)
    (d : H.Dart) (hde : d.edge ≠ M.representedEdgeAt z hz) :
    d.symm.edge ≠ M.representedEdgeAt z hz := by
  simpa using hde

theorem path_edges_subset_suppressVertexSpanning_of_edge_ne
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset)
    (d : H.Dart) (hde : d.edge ≠ M.representedEdgeAt z hz) :
    ∀ e ∈ (M.path d).edges,
      e ∈ (suppressVertexSpanning M.edgeSupportGraph z).edgeSet := by
  classical
  have hznot : z ∉ (M.path d).support :=
    M.not_mem_path_support_of_edge_ne_representedEdgeAt hz d hde
  intro e
  refine Sym2.inductionOn e ?_
  intro a b hab
  change (suppressVertexSpanning M.edgeSupportGraph z).Adj a b
  have ha_mem : a ∈ (M.path d).support :=
    (M.path d).fst_mem_support_of_mem_edges hab
  have hb_mem : b ∈ (M.path d).support :=
    (M.path d).snd_mem_support_of_mem_edges hab
  have haz : a ≠ z := by
    intro ha
    subst a
    exact hznot ha_mem
  have hbz : b ≠ z := by
    intro hb
    subst b
    exact hznot hb_mem
  exact
    suppressVertexSpanning_adj_of_adj
      M.edgeSupportGraph z ⟨d, hab⟩ haz hbz

noncomputable def unaffectedPath
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset)
    (d : H.Dart) (hde : d.edge ≠ M.representedEdgeAt z hz) :
    (suppressVertexSpanning M.edgeSupportGraph z).Walk
      (M.branch d.fst) (M.branch d.snd) :=
  (M.path d).transfer
    (suppressVertexSpanning M.edgeSupportGraph z)
    (M.path_edges_subset_suppressVertexSpanning_of_edge_ne hz d hde)

@[simp] theorem support_unaffectedPath
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset)
    (d : H.Dart) (hde : d.edge ≠ M.representedEdgeAt z hz) :
    (M.unaffectedPath hz d hde).support = (M.path d).support := by
  simp [unaffectedPath]

@[simp] theorem edges_unaffectedPath
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset)
    (d : H.Dart) (hde : d.edge ≠ M.representedEdgeAt z hz) :
    (M.unaffectedPath hz d hde).edges = (M.path d).edges := by
  simp [unaffectedPath]

theorem unaffectedPath_isPath
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset)
    (d : H.Dart) (hde : d.edge ≠ M.representedEdgeAt z hz) :
    (M.unaffectedPath hz d hde).IsPath := by
  simpa only [
    SimpleGraph.Walk.isPath_def,
    M.support_unaffectedPath hz d hde
  ] using M.path_isPath d

theorem not_mem_support_unaffectedPath
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset)
    (d : H.Dart) (hde : d.edge ≠ M.representedEdgeAt z hz) :
    z ∉ (M.unaffectedPath hz d hde).support := by
  rw [M.support_unaffectedPath hz d hde]
  exact M.not_mem_path_support_of_edge_ne_representedEdgeAt hz d hde

theorem internalVertexSet_unaffectedPath
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset)
    (d : H.Dart) (hde : d.edge ≠ M.representedEdgeAt z hz) :
    internalVertexSet (M.unaffectedPath hz d hde) =
      internalVertexSet (M.path d) := by
  ext x
  simp only [
    internalVertexSet,
    Set.mem_setOf_eq,
    M.support_unaffectedPath hz d hde
  ]

theorem branch_avoids_internal_unaffectedPath
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset)
    (d : H.Dart) (hde : d.edge ≠ M.representedEdgeAt z hz)
    (x : V)
    (hx : x ∈ internalVertexSet (M.unaffectedPath hz d hde)) :
    x ∉ Set.range M.branch := by
  apply M.branch_avoids_internal d x
  rw [← M.internalVertexSet_unaffectedPath hz d hde]
  exact hx

theorem unaffectedPaths_internally_disjoint
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset)
    (d e : H.Dart)
    (hd : d.edge ≠ M.representedEdgeAt z hz)
    (he : e.edge ≠ M.representedEdgeAt z hz)
    (hde : d.edge ≠ e.edge) :
    Disjoint
      (internalVertexSet (M.unaffectedPath hz d hd))
      (internalVertexSet (M.unaffectedPath hz e he)) := by
  rw [M.internalVertexSet_unaffectedPath hz d hd]
  rw [M.internalVertexSet_unaffectedPath hz e he]
  exact M.internally_disjoint d e hde

theorem unaffectedPath_reverse
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset)
    (d : H.Dart) (hde : d.edge ≠ M.representedEdgeAt z hz) :
    M.unaffectedPath hz d.symm
        (M.symm_edge_ne_representedEdgeAt hz d hde) =
      (M.unaffectedPath hz d hde).reverse := by
  simpa only [unaffectedPath, M.path_reverse d] using
    (SimpleGraph.Walk.reverse_transfer
      (M.path d)
      (M.path_edges_subset_suppressVertexSpanning_of_edge_ne hz d hde)).symm

end Model

variable {V : Type u} {W : Type v}
variable {G : SimpleGraph V} {H : SimpleGraph W}

namespace Model

variable (M : Model H G)

noncomputable def canonicalInternalPrefixOriginal
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    (z : V) (hz : z ∈ M.internalUsedVertexFinset) :
    G.Walk
      (M.branch (M.canonicalInternalOccurrence z hz).dart.fst)
      (M.canonicalInternalPred z hz) :=
  (M.canonicalInternalPath z hz).take
    (M.canonicalInternalIndex z hz - 1)

noncomputable def canonicalInternalSuffixOriginal
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    (z : V) (hz : z ∈ M.internalUsedVertexFinset) :
    G.Walk
      (M.canonicalInternalSucc z hz)
      (M.branch (M.canonicalInternalOccurrence z hz).dart.snd) :=
  (M.canonicalInternalPath z hz).drop
    (M.canonicalInternalIndex z hz + 1)

theorem canonicalInternalPrefixOriginal_isPath
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset) :
    (M.canonicalInternalPrefixOriginal z hz).IsPath := by
  simpa [canonicalInternalPrefixOriginal] using
    (M.canonicalInternalPath_isPath hz).take
      (M.canonicalInternalIndex z hz - 1)

theorem canonicalInternalSuffixOriginal_isPath
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset) :
    (M.canonicalInternalSuffixOriginal z hz).IsPath := by
  simpa [canonicalInternalSuffixOriginal] using
    (M.canonicalInternalPath_isPath hz).drop
      (M.canonicalInternalIndex z hz + 1)

theorem not_mem_support_canonicalInternalPrefixOriginal
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset) :
    z ∉ (M.canonicalInternalPrefixOriginal z hz).support := by
  classical
  intro hzmem
  let p := M.canonicalInternalPath z hz
  let i := M.canonicalInternalIndex z hz
  have hp : p.IsPath := by
    simpa [p] using M.canonicalInternalPath_isPath hz
  have hi0 : i ≠ 0 := by
    simpa [i] using M.canonicalInternalIndex_ne_zero hz
  have hil : i < p.length := by
    simpa [i, p] using M.canonicalInternalIndex_lt_length hz
  have hzi : p.getVert i = z := by
    simpa [i, p] using M.getVert_canonicalInternalIndex hz
  obtain ⟨n, ⟨hn, _hnle⟩⟩ :=
    SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hzmem
  have hn' : p.getVert ((i - 1) ⊓ n) = z := by
    have hn2 :
        ((M.canonicalInternalPath z hz).take
          (M.canonicalInternalIndex z hz - 1)).getVert n = z := hn
    rw [SimpleGraph.Walk.take_getVert] at hn2
    exact hn2
  have hEq : (i - 1) ⊓ n = i :=
    hp.getVert_injOn
      (by
        simp only [Set.mem_setOf_eq]
        exact le_trans (Nat.min_le_left _ _) (by omega))
      (by
        simp only [Set.mem_setOf_eq]
        omega)
      (hn'.trans hzi.symm)
  have hminle : (i - 1) ⊓ n ≤ i - 1 :=
    Nat.min_le_left _ _
  omega

theorem not_mem_support_canonicalInternalSuffixOriginal
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset) :
    z ∉ (M.canonicalInternalSuffixOriginal z hz).support := by
  classical
  intro hzmem
  let p := M.canonicalInternalPath z hz
  let i := M.canonicalInternalIndex z hz
  have hp : p.IsPath := by
    simpa [p] using M.canonicalInternalPath_isPath hz
  have hil : i < p.length := by
    simpa [i, p] using M.canonicalInternalIndex_lt_length hz
  have hzi : p.getVert i = z := by
    simpa [i, p] using M.getVert_canonicalInternalIndex hz
  obtain ⟨n, ⟨hn, hnle⟩⟩ :=
    SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hzmem
  have hn' : p.getVert (i + 1 + n) = z := by
    have hn2 :
        ((M.canonicalInternalPath z hz).drop
          (M.canonicalInternalIndex z hz + 1)).getVert n = z := hn
    rw [SimpleGraph.Walk.drop_getVert] at hn2
    exact hn2
  have hnle' : i + 1 + n ≤ p.length := by
    have hlen :
        (M.canonicalInternalSuffixOriginal z hz).length =
          p.length - (i + 1) :=
      SimpleGraph.Walk.drop_length
        (M.canonicalInternalPath z hz)
        (M.canonicalInternalIndex z hz + 1)
    rw [hlen] at hnle
    omega
  have hEq : i + 1 + n = i :=
    hp.getVert_injOn
      (by
        simp only [Set.mem_setOf_eq]
        exact hnle')
      (by
        simp only [Set.mem_setOf_eq]
        omega)
      (hn'.trans hzi.symm)
  omega

theorem canonicalInternalPrefixOriginal_edges_subset_suppressVertexSpanning
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset) :
    ∀ e ∈ (M.canonicalInternalPrefixOriginal z hz).edges,
      e ∈ (suppressVertexSpanning M.edgeSupportGraph z).edgeSet := by
  classical
  intro e
  refine Sym2.inductionOn e ?_
  intro a b hab
  change (suppressVertexSpanning M.edgeSupportGraph z).Adj a b
  have habPath :
      s(a, b) ∈ (M.canonicalInternalPath z hz).edges := by
    have hsub :
        (M.canonicalInternalPrefixOriginal z hz).IsSubwalk
          (M.canonicalInternalPath z hz) :=
      SimpleGraph.Walk.isSubwalk_take
        (M.canonicalInternalPath z hz)
        (M.canonicalInternalIndex z hz - 1)
    exact hsub.edges_subset hab
  have haMem :
      a ∈ (M.canonicalInternalPrefixOriginal z hz).support :=
    (M.canonicalInternalPrefixOriginal z hz).fst_mem_support_of_mem_edges hab
  have hbMem :
      b ∈ (M.canonicalInternalPrefixOriginal z hz).support :=
    (M.canonicalInternalPrefixOriginal z hz).snd_mem_support_of_mem_edges hab
  have haz : a ≠ z := by
    intro ha
    subst a
    exact M.not_mem_support_canonicalInternalPrefixOriginal hz haMem
  have hbz : b ≠ z := by
    intro hb
    subst b
    exact M.not_mem_support_canonicalInternalPrefixOriginal hz hbMem
  exact
    suppressVertexSpanning_adj_of_adj
      M.edgeSupportGraph z
      ⟨(M.canonicalInternalOccurrence z hz).dart, habPath⟩
      haz hbz

theorem canonicalInternalSuffixOriginal_edges_subset_suppressVertexSpanning
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset) :
    ∀ e ∈ (M.canonicalInternalSuffixOriginal z hz).edges,
      e ∈ (suppressVertexSpanning M.edgeSupportGraph z).edgeSet := by
  classical
  intro e
  refine Sym2.inductionOn e ?_
  intro a b hab
  change (suppressVertexSpanning M.edgeSupportGraph z).Adj a b
  have habPath :
      s(a, b) ∈ (M.canonicalInternalPath z hz).edges := by
    have hsub :
        (M.canonicalInternalSuffixOriginal z hz).IsSubwalk
          (M.canonicalInternalPath z hz) :=
      SimpleGraph.Walk.isSubwalk_drop
        (M.canonicalInternalPath z hz)
        (M.canonicalInternalIndex z hz + 1)
    exact hsub.edges_subset hab
  have haMem :
      a ∈ (M.canonicalInternalSuffixOriginal z hz).support :=
    (M.canonicalInternalSuffixOriginal z hz).fst_mem_support_of_mem_edges hab
  have hbMem :
      b ∈ (M.canonicalInternalSuffixOriginal z hz).support :=
    (M.canonicalInternalSuffixOriginal z hz).snd_mem_support_of_mem_edges hab
  have haz : a ≠ z := by
    intro ha
    subst a
    exact M.not_mem_support_canonicalInternalSuffixOriginal hz haMem
  have hbz : b ≠ z := by
    intro hb
    subst b
    exact M.not_mem_support_canonicalInternalSuffixOriginal hz hbMem
  exact
    suppressVertexSpanning_adj_of_adj
      M.edgeSupportGraph z
      ⟨(M.canonicalInternalOccurrence z hz).dart, habPath⟩
      haz hbz

noncomputable def canonicalInternalPrefix
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    (z : V) (hz : z ∈ M.internalUsedVertexFinset) :
    (suppressVertexSpanning M.edgeSupportGraph z).Walk
      (M.branch (M.canonicalInternalOccurrence z hz).dart.fst)
      (M.canonicalInternalPred z hz) :=
  (M.canonicalInternalPrefixOriginal z hz).transfer
    (suppressVertexSpanning M.edgeSupportGraph z)
    (M.canonicalInternalPrefixOriginal_edges_subset_suppressVertexSpanning hz)

noncomputable def canonicalInternalSuffix
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    (z : V) (hz : z ∈ M.internalUsedVertexFinset) :
    (suppressVertexSpanning M.edgeSupportGraph z).Walk
      (M.canonicalInternalSucc z hz)
      (M.branch (M.canonicalInternalOccurrence z hz).dart.snd) :=
  (M.canonicalInternalSuffixOriginal z hz).transfer
    (suppressVertexSpanning M.edgeSupportGraph z)
    (M.canonicalInternalSuffixOriginal_edges_subset_suppressVertexSpanning hz)

@[simp] theorem support_canonicalInternalPrefix
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset) :
    (M.canonicalInternalPrefix z hz).support =
      (M.canonicalInternalPath z hz).support.take
        (M.canonicalInternalIndex z hz) := by
  have hi0 := M.canonicalInternalIndex_ne_zero hz
  have hi1 : 1 ≤ M.canonicalInternalIndex z hz := by
    omega
  simp only [canonicalInternalPrefix, SimpleGraph.Walk.support_transfer]
  have hkey :=
    SimpleGraph.Walk.take_support_eq_support_take_succ
      (M.canonicalInternalPath z hz)
      (M.canonicalInternalIndex z hz - 1)
  rw [Nat.sub_add_cancel hi1] at hkey
  exact hkey

@[simp] theorem support_canonicalInternalSuffix
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset) :
    (M.canonicalInternalSuffix z hz).support =
      (M.canonicalInternalPath z hz).support.drop
        (M.canonicalInternalIndex z hz + 1) := by
  have hlt := M.canonicalInternalIndex_lt_length hz
  have hi :
      M.canonicalInternalIndex z hz + 1 ≤
        (M.canonicalInternalPath z hz).length := by
    omega
  simp only [canonicalInternalSuffix, SimpleGraph.Walk.support_transfer]
  have hkey :=
    SimpleGraph.Walk.drop_support_eq_support_drop_min
      (M.canonicalInternalPath z hz)
      (M.canonicalInternalIndex z hz + 1)
  have hmin :
      (M.canonicalInternalIndex z hz + 1) ⊓
          (M.canonicalInternalPath z hz).length =
        M.canonicalInternalIndex z hz + 1 := by
    omega
  rw [hmin] at hkey
  exact hkey

theorem canonicalInternalPrefix_isPath
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset) :
    (M.canonicalInternalPrefix z hz).IsPath := by
  exact
    (M.canonicalInternalPrefixOriginal_isPath hz).transfer
      (M.canonicalInternalPrefixOriginal_edges_subset_suppressVertexSpanning hz)

theorem canonicalInternalSuffix_isPath
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset) :
    (M.canonicalInternalSuffix z hz).IsPath := by
  exact
    (M.canonicalInternalSuffixOriginal_isPath hz).transfer
      (M.canonicalInternalSuffixOriginal_edges_subset_suppressVertexSpanning hz)

@[simp] theorem support_canonicalInternalShortcut
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset) :
    (M.canonicalInternalShortcut z hz).support =
      [M.canonicalInternalPred z hz,
       M.canonicalInternalSucc z hz] := by
  simp [canonicalInternalShortcut]

noncomputable def compressedCanonicalPath
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    (z : V) (hz : z ∈ M.internalUsedVertexFinset) :
    (suppressVertexSpanning M.edgeSupportGraph z).Walk
      (M.branch (M.canonicalInternalOccurrence z hz).dart.fst)
      (M.branch (M.canonicalInternalOccurrence z hz).dart.snd) :=
  (M.canonicalInternalPrefix z hz).append
    ((M.canonicalInternalShortcut z hz).append
      (M.canonicalInternalSuffix z hz))

theorem support_compressedCanonicalPath
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset) :
    (M.compressedCanonicalPath z hz).support =
      (M.canonicalInternalPath z hz).support.eraseIdx
        (M.canonicalInternalIndex z hz) := by
  rw [
    compressedCanonicalPath,
    SimpleGraph.Walk.support_append,
    SimpleGraph.Walk.support_append,
    M.support_canonicalInternalShortcut hz
  ]
  simp only [List.cons_append, List.nil_append, List.tail_cons]
  rw [
    SimpleGraph.Walk.cons_tail_support
      (M.canonicalInternalSuffix z hz),
    M.support_canonicalInternalPrefix hz,
    M.support_canonicalInternalSuffix hz,
    List.eraseIdx_eq_take_drop_succ
  ]

theorem compressedCanonicalPath_isPath
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset) :
    (M.compressedCanonicalPath z hz).IsPath := by
  apply SimpleGraph.Walk.IsPath.mk'
  rw [M.support_compressedCanonicalPath hz]
  exact
    (M.canonicalInternalPath_isPath hz).support_nodup.eraseIdx _

theorem not_mem_support_compressedCanonicalPath
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset) :
    z ∉ (M.compressedCanonicalPath z hz).support := by
  classical
  rw [M.support_compressedCanonicalPath hz]
  have herase :
      (M.canonicalInternalPath z hz).support.erase z =
        (M.canonicalInternalPath z hz).support.eraseIdx
          (M.canonicalInternalIndex z hz) := by
    apply List.erase_eq_eraseIdx_of_idxOf
    rfl
  rw [← herase]
  exact
    (M.canonicalInternalPath_isPath hz).support_nodup.not_mem_erase

theorem internalVertexSet_compressedCanonicalPath
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset) :
    internalVertexSet (M.compressedCanonicalPath z hz) =
      internalVertexSet (M.canonicalInternalPath z hz) \ {z} := by
  classical
  have hp := M.canonicalInternalPath_isPath hz
  have herase :
      (M.canonicalInternalPath z hz).support.eraseIdx
          (M.canonicalInternalIndex z hz) =
        (M.canonicalInternalPath z hz).support.erase z := by
    symm
    apply List.erase_eq_eraseIdx_of_idxOf
    rfl
  ext x
  simp only [
    internalVertexSet,
    Set.mem_setOf_eq,
    M.support_compressedCanonicalPath hz,
    herase,
    Set.mem_diff,
    Set.mem_singleton_iff
  ]
  rw [hp.support_nodup.mem_erase_iff]
  tauto

noncomputable def compressedCanonicalPathReverse
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    (z : V) (hz : z ∈ M.internalUsedVertexFinset) :
    (suppressVertexSpanning M.edgeSupportGraph z).Walk
      (M.branch (M.canonicalInternalOccurrence z hz).dart.snd)
      (M.branch (M.canonicalInternalOccurrence z hz).dart.fst) :=
  (M.compressedCanonicalPath z hz).reverse

theorem compressedCanonicalPathReverse_isPath
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset) :
    (M.compressedCanonicalPathReverse z hz).IsPath := by
  simpa [compressedCanonicalPathReverse] using
    (M.compressedCanonicalPath_isPath hz).reverse

end Model

variable {V : Type u} {W : Type v}
variable {G : SimpleGraph V} {H : SimpleGraph W}

@[simp] theorem internalVertexSet_reverse {a b : V} (p : G.Walk a b) :
    internalVertexSet p.reverse = internalVertexSet p := by
  ext x
  simp only [
    internalVertexSet,
    Set.mem_setOf_eq,
    SimpleGraph.Walk.support_reverse,
    List.mem_reverse
  ]
  tauto

namespace Model

variable (M : Model H G)

theorem edge_ne_representedEdgeAt_of_ne_canonical_of_ne_symm
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset)
    (d : H.Dart)
    (hd : d ≠ (M.canonicalInternalOccurrence z hz).dart)
    (hds : d ≠ (M.canonicalInternalOccurrence z hz).dart.symm) :
    d.edge ≠ M.representedEdgeAt z hz := by
  intro hedge
  have hcases :
      d = (M.canonicalInternalOccurrence z hz).dart ∨
        d = (M.canonicalInternalOccurrence z hz).dart.symm := by
    apply
      (SimpleGraph.dart_edge_eq_iff
        d (M.canonicalInternalOccurrence z hz).dart).mp
    simpa [representedEdgeAt] using hedge
  exact hcases.elim hd hds

noncomputable def suppressedPath
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset) (d : H.Dart) :
    (suppressVertexSpanning M.edgeSupportGraph z).Walk
      (M.branch d.fst) (M.branch d.snd) := by
  classical
  by_cases hd : d = (M.canonicalInternalOccurrence z hz).dart
  · subst d
    exact M.compressedCanonicalPath z hz
  · by_cases hds :
        d = (M.canonicalInternalOccurrence z hz).dart.symm
    · subst d
      exact M.compressedCanonicalPathReverse z hz
    · exact
        M.unaffectedPath hz d
          (M.edge_ne_representedEdgeAt_of_ne_canonical_of_ne_symm
            hz d hd hds)

@[simp] theorem suppressedPath_canonical
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset) :
    M.suppressedPath hz
        (M.canonicalInternalOccurrence z hz).dart =
      M.compressedCanonicalPath z hz := by
  classical
  simp [suppressedPath]

@[simp] theorem suppressedPath_canonical_symm
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset) :
    M.suppressedPath hz
        (M.canonicalInternalOccurrence z hz).dart.symm =
      M.compressedCanonicalPathReverse z hz := by
  classical
  simp [suppressedPath, SimpleGraph.Dart.symm_ne]

theorem suppressedPath_eq_unaffectedPath
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset)
    (d : H.Dart) (hde : d.edge ≠ M.representedEdgeAt z hz) :
    M.suppressedPath hz d = M.unaffectedPath hz d hde := by
  classical
  have hd : d ≠ (M.canonicalInternalOccurrence z hz).dart := by
    intro h
    subst d
    exact hde (by simp [representedEdgeAt])
  have hds : d ≠ (M.canonicalInternalOccurrence z hz).dart.symm := by
    intro h
    subst d
    exact hde (by simp [representedEdgeAt])
  simp [suppressedPath, hd, hds]

theorem suppressedPath_isPath
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset) (d : H.Dart) :
    (M.suppressedPath hz d).IsPath := by
  classical
  by_cases hde : d.edge = M.representedEdgeAt z hz
  · have hcases :
        d = (M.canonicalInternalOccurrence z hz).dart ∨
          d = (M.canonicalInternalOccurrence z hz).dart.symm := by
      apply
        (SimpleGraph.dart_edge_eq_iff
          d (M.canonicalInternalOccurrence z hz).dart).mp
      simpa [representedEdgeAt] using hde
    rcases hcases with hd | hds
    · subst d
      simpa using M.compressedCanonicalPath_isPath hz
    · subst d
      simpa using M.compressedCanonicalPathReverse_isPath hz
  · rw [M.suppressedPath_eq_unaffectedPath hz d hde]
    exact M.unaffectedPath_isPath hz d hde

theorem suppressedPath_reverse
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset) (d : H.Dart) :
    M.suppressedPath hz d.symm =
      (M.suppressedPath hz d).reverse := by
  classical
  by_cases hde : d.edge = M.representedEdgeAt z hz
  · have hcases :
        d = (M.canonicalInternalOccurrence z hz).dart ∨
          d = (M.canonicalInternalOccurrence z hz).dart.symm := by
      apply
        (SimpleGraph.dart_edge_eq_iff
          d (M.canonicalInternalOccurrence z hz).dart).mp
      simpa [representedEdgeAt] using hde
    rcases hcases with hd | hds
    · subst d
      simp [compressedCanonicalPathReverse]
    · subst d
      have hR :
          (M.suppressedPath hz
            (M.canonicalInternalOccurrence z hz).dart.symm).reverse =
              M.compressedCanonicalPath z hz := by
        rw [M.suppressedPath_canonical_symm hz]
        exact
          SimpleGraph.Walk.reverse_reverse
            (M.compressedCanonicalPath z hz)
      rw [hR]
      exact M.suppressedPath_canonical hz
  · have hde_symm :
        d.symm.edge ≠ M.representedEdgeAt z hz := by
      simpa using hde
    rw [
      M.suppressedPath_eq_unaffectedPath hz d.symm hde_symm,
      M.suppressedPath_eq_unaffectedPath hz d hde
    ]
    exact M.unaffectedPath_reverse hz d hde

theorem internalVertexSet_suppressedPath
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset) (d : H.Dart) :
    internalVertexSet (M.suppressedPath hz d) =
      internalVertexSet (M.path d) \ {z} := by
  classical
  by_cases hde : d.edge = M.representedEdgeAt z hz
  · have hcases :
        d = (M.canonicalInternalOccurrence z hz).dart ∨
          d = (M.canonicalInternalOccurrence z hz).dart.symm := by
      apply
        (SimpleGraph.dart_edge_eq_iff
          d (M.canonicalInternalOccurrence z hz).dart).mp
      simpa [representedEdgeAt] using hde
    rcases hcases with hd | hds
    · subst d
      simpa [canonicalInternalPath] using
        M.internalVertexSet_compressedCanonicalPath hz
    · subst d
      have hLHS :
          internalVertexSet
              (M.suppressedPath hz
                (M.canonicalInternalOccurrence z hz).dart.symm)
            =
          internalVertexSet
              (M.path (M.canonicalInternalOccurrence z hz).dart) \ {z} := by
        rw [M.suppressedPath_canonical_symm hz]
        calc
          internalVertexSet (M.compressedCanonicalPathReverse z hz)
              =
            internalVertexSet (M.compressedCanonicalPath z hz) :=
              internalVertexSet_reverse
                (M.compressedCanonicalPath z hz)
          _ =
            internalVertexSet (M.canonicalInternalPath z hz) \ {z} :=
              M.internalVertexSet_compressedCanonicalPath hz
      have hRHS :
          internalVertexSet
              (M.path (M.canonicalInternalOccurrence z hz).dart.symm)
            =
          internalVertexSet
              (M.path (M.canonicalInternalOccurrence z hz).dart) := by
        rw [M.path_reverse (M.canonicalInternalOccurrence z hz).dart]
        exact
          internalVertexSet_reverse
            (M.path (M.canonicalInternalOccurrence z hz).dart)
      rw [hLHS, hRHS]
  · rw [M.suppressedPath_eq_unaffectedPath hz d hde]
    rw [M.internalVertexSet_unaffectedPath hz d hde]
    ext x
    simp only [Set.mem_diff, Set.mem_singleton_iff]
    constructor
    · intro hx
      refine ⟨hx, ?_⟩
      intro hxz
      subst x
      exact
        M.not_mem_path_support_of_edge_ne_representedEdgeAt
          hz d hde hx.1
    · intro hx
      exact hx.1

noncomputable def suppressInternalVertex
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset) :
    Model H (suppressVertexSpanning M.edgeSupportGraph z) where
  branch := M.branch
  path := M.suppressedPath hz
  path_isPath := M.suppressedPath_isPath hz
  path_reverse := M.suppressedPath_reverse hz
  branch_avoids_internal := by
    intro d x hx
    apply M.branch_avoids_internal d x
    rw [M.internalVertexSet_suppressedPath hz d] at hx
    exact hx.1
  internally_disjoint := by
    intro d e hde
    apply Set.disjoint_left.2
    intro x hxd hxe
    rw [M.internalVertexSet_suppressedPath hz d] at hxd
    rw [M.internalVertexSet_suppressedPath hz e] at hxe
    exact
      Set.disjoint_left.1 (M.internally_disjoint d e hde)
        hxd.1 hxe.1

theorem hasTopologicalMinor_suppressVertexSpanning
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset) :
    HasTopologicalMinor
      (suppressVertexSpanning M.edgeSupportGraph z) H :=
  ⟨M.suppressInternalVertex hz⟩

theorem internalUsedVertexFinset_suppressInternalVertex_subset_erase
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset) :
    (M.suppressInternalVertex hz).internalUsedVertexFinset ⊆
      M.internalUsedVertexFinset.erase z := by
  classical
  intro x hx
  have hxspec :=
    ((M.suppressInternalVertex hz).mem_internalUsedVertexFinset_iff x).1 hx
  rcases hxspec with ⟨⟨d, hxsupp⟩, hxnotbranchNew⟩
  have hxnotbranch : ∀ w : W, x ≠ M.branch w := by
    simpa [suppressInternalVertex] using hxnotbranchNew
  have hxnewInternal :
      x ∈ internalVertexSet
        ((M.suppressInternalVertex hz).path d) :=
    ⟨hxsupp, hxnotbranch d.fst, hxnotbranch d.snd⟩
  change
    x ∈ internalVertexSet (M.suppressedPath hz d)
      at hxnewInternal
  rw [M.internalVertexSet_suppressedPath hz d] at hxnewInternal
  have hxne : x ≠ z := by
    simpa using hxnewInternal.2
  exact
    Finset.mem_erase.mpr
      ⟨hxne,
        M.internalVertex_mem_internalUsedVertexFinset hxnewInternal.1⟩

theorem card_internalUsedVertexFinset_suppressInternalVertex_lt
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset) :
    (M.suppressInternalVertex hz).internalUsedVertexFinset.card <
      M.internalUsedVertexFinset.card := by
  classical
  calc
    (M.suppressInternalVertex hz).internalUsedVertexFinset.card ≤
        (M.internalUsedVertexFinset.erase z).card :=
      Finset.card_le_card
        (M.internalUsedVertexFinset_suppressInternalVertex_subset_erase hz)
    _ < M.internalUsedVertexFinset.card := by
      simpa [internalVerticesAfterSuppress] using
        M.card_internalVerticesAfterSuppress_lt hz

end Model

namespace Model

variable {V : Type u} {W : Type v}
variable {G : SimpleGraph V} {H : SimpleGraph W}

abbrev SuppressionState (H : SimpleGraph W) (V : Type u) :=
  Σ G' : SimpleGraph V, Model H G'

noncomputable def suppressionMeasure
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    (S : SuppressionState H V) : ℕ :=
  S.2.internalUsedVertexFinset.card

def IsFullySuppressed
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    (S : SuppressionState H V) : Prop :=
  S.2.internalUsedVertexFinset = ∅

theorem exists_smaller_suppressionState
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    (S : SuppressionState H V) (hS : ¬ IsFullySuppressed S) :
    ∃ S' : SuppressionState H V,
      suppressionMeasure S' < suppressionMeasure S := by
  classical
  have hne : S.2.internalUsedVertexFinset.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr hS
  rcases hne with ⟨z, hz⟩
  let S' : SuppressionState H V :=
    ⟨suppressVertexSpanning S.2.edgeSupportGraph z,
      S.2.suppressInternalVertex hz⟩
  refine ⟨S', ?_⟩
  simpa [suppressionMeasure, S'] using
    S.2.card_internalUsedVertexFinset_suppressInternalVertex_lt hz

theorem exists_fullySuppressed_state
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    (M : Model H G) :
    ∃ S : SuppressionState H V,
      IsFullySuppressed S := by
  classical
  let μ : SuppressionState H V → ℕ :=
    fun S => suppressionMeasure S
  have hwf :
      WellFounded
        (fun A B : SuppressionState H V => μ A < μ B) := (measure μ).wf
  refine
    hwf.induction
      (C := fun _ =>
        ∃ S : SuppressionState H V, IsFullySuppressed S)
      (⟨G, M⟩ : SuppressionState H V) ?_
  intro S ih
  by_cases hS : IsFullySuppressed S
  · exact ⟨S, hS⟩
  · obtain ⟨T, hTS⟩ :=
      exists_smaller_suppressionState S hS
    exact
      ih T (by
        simpa [μ] using hTS)

theorem exists_model_without_internal_used_vertices
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    (M : Model H G) :
    ∃ (G' : SimpleGraph V) (M' : Model H G'),
      M'.internalUsedVertexFinset = ∅ := by
  obtain ⟨S, hS⟩ := M.exists_fullySuppressed_state
  exact ⟨S.1, S.2, hS⟩

end Model

namespace Model

variable {V : Type u} {W : Type v}
variable {G : SimpleGraph V} {H : SimpleGraph W}
variable (M : Model H G)

theorem support_vertex_eq_branch_endpoint_of_internal_free
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    (hzero : M.internalUsedVertexFinset = ∅)
    (d : H.Dart) {z : V}
    (hz : z ∈ (M.path d).support) :
    z = M.branch d.fst ∨ z = M.branch d.snd := by
  classical
  by_cases hfst : z = M.branch d.fst
  · exact Or.inl hfst
  by_cases hsnd : z = M.branch d.snd
  · exact Or.inr hsnd
  exfalso
  have hzInternal : z ∈ internalVertexSet (M.path d) :=
    ⟨hz, hfst, hsnd⟩
  have hzUsed : z ∈ M.internalUsedVertexFinset :=
    M.internalVertex_mem_internalUsedVertexFinset hzInternal
  rw [hzero] at hzUsed
  simp at hzUsed

theorem path_edge_eq_branch_edge_of_internal_free
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    (hzero : M.internalUsedVertexFinset = ∅)
    (d : H.Dart) {e : Sym2 V}
    (he : e ∈ (M.path d).edges) :
    e = s(M.branch d.fst, M.branch d.snd) := by
  classical
  revert he
  refine Sym2.inductionOn e ?_
  intro a b hab
  have haSupport : a ∈ (M.path d).support :=
    (M.path d).fst_mem_support_of_mem_edges hab
  have hbSupport : b ∈ (M.path d).support :=
    (M.path d).snd_mem_support_of_mem_edges hab
  have ha :=
    M.support_vertex_eq_branch_endpoint_of_internal_free
      hzero d haSupport
  have hb :=
    M.support_vertex_eq_branch_endpoint_of_internal_free
      hzero d hbSupport
  have habG : G.Adj a b :=
    (M.path d).adj_of_mem_edges hab
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · subst a
    subst b
    exact (habG.ne rfl).elim
  · subst a
    subst b
    rfl
  · subst a
    subst b
    exact Sym2.eq_swap
  · subst a
    subst b
    exact (habG.ne rfl).elim

theorem branch_edge_mem_path_edges_of_internal_free
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    (hzero : M.internalUsedVertexFinset = ∅)
    (d : H.Dart) :
    s(M.branch d.fst, M.branch d.snd) ∈ (M.path d).edges := by
  classical
  have hne : M.branch d.fst ≠ M.branch d.snd := by
    intro h
    exact d.adj.ne (M.branch.injective h)
  have hnotnil : ¬ (M.path d).Nil :=
    (M.path d).not_nil_of_ne hne
  have hstart : M.branch d.fst ∈ (M.path d).support :=
    (M.path d).start_mem_support
  obtain ⟨e, he, _⟩ :=
    (SimpleGraph.Walk.mem_support_iff_exists_mem_edges_of_not_nil hnotnil).1
      hstart
  have hexact :
      e = s(M.branch d.fst, M.branch d.snd) :=
    M.path_edge_eq_branch_edge_of_internal_free hzero d he
  simpa [hexact] using he

theorem edgeSupportGraph_adj_iff_exists_dart_branch_edge_of_internal_free
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    (hzero : M.internalUsedVertexFinset = ∅)
    (a b : V) :
    M.edgeSupportGraph.Adj a b ↔
      ∃ d : H.Dart,
        s(a, b) = s(M.branch d.fst, M.branch d.snd) := by
  constructor
  · rintro ⟨d, hd⟩
    exact
      ⟨d,
        M.path_edge_eq_branch_edge_of_internal_free
          hzero d hd⟩
  · rintro ⟨d, hd⟩
    refine ⟨d, ?_⟩
    rw [hd]
    exact M.branch_edge_mem_path_edges_of_internal_free hzero d

theorem edgeSupportGraph_adj_branch_iff_of_internal_free
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    (hzero : M.internalUsedVertexFinset = ∅)
    (x y : W) :
    M.edgeSupportGraph.Adj (M.branch x) (M.branch y) ↔
      H.Adj x y := by
  constructor
  · intro hxy
    obtain ⟨d, hedge⟩ :=
      (M.edgeSupportGraph_adj_iff_exists_dart_branch_edge_of_internal_free
        hzero (M.branch x) (M.branch y)).1 hxy
    rw [Sym2.eq_iff] at hedge
    rcases hedge with hsame | hswap
    · have hxfst : x = d.fst :=
        M.branch.injective hsame.1
      have hysnd : y = d.snd :=
        M.branch.injective hsame.2
      simp [hxfst, hysnd]
    · have hxsnd : x = d.snd :=
        M.branch.injective hswap.1
      have hyfst : y = d.fst :=
        M.branch.injective hswap.2
      simpa [hxsnd, hyfst] using d.adj.symm
  · intro hxy
    let d : H.Dart := ⟨(x, y), hxy⟩
    exact
      (M.edgeSupportGraph_adj_iff_exists_dart_branch_edge_of_internal_free
        hzero (M.branch x) (M.branch y)).2
        ⟨d, rfl⟩

theorem edgeSupportGraph_adj_endpoints_mem_branch_range_of_internal_free
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    (hzero : M.internalUsedVertexFinset = ∅)
    {a b : V}
    (hab : M.edgeSupportGraph.Adj a b) :
    a ∈ Set.range M.branch ∧ b ∈ Set.range M.branch := by
  classical
  have hused :=
    M.edgeSupportGraph_adj_endpoints_mem_usedVertexFinset hab
  constructor
  · by_contra haRange
    have haNotBranch : ∀ w : W, a ≠ M.branch w := by
      intro w haw
      exact haRange ⟨w, haw.symm⟩
    have haInternal : a ∈ M.internalUsedVertexFinset :=
      (M.mem_internalUsedVertexFinset_iff a).2
        ⟨(M.mem_usedVertexFinset_iff a).1 hused.1, haNotBranch⟩
    rw [hzero] at haInternal
    simp at haInternal
  · by_contra hbRange
    have hbNotBranch : ∀ w : W, b ≠ M.branch w := by
      intro w hbw
      exact hbRange ⟨w, hbw.symm⟩
    have hbInternal : b ∈ M.internalUsedVertexFinset :=
      (M.mem_internalUsedVertexFinset_iff b).2
        ⟨(M.mem_usedVertexFinset_iff b).1 hused.2, hbNotBranch⟩
    rw [hzero] at hbInternal
    simp at hbInternal

noncomputable def internalFreeBranchRangeIso
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    (hzero : M.internalUsedVertexFinset = ∅) :
    H ≃g
      SimpleGraph.induce (Set.range M.branch) M.edgeSupportGraph where
  toEquiv := Equiv.ofInjective M.branch M.branch.injective
  map_rel_iff' := by
    intro x y
    change
      M.edgeSupportGraph.Adj (M.branch x) (M.branch y) ↔
        H.Adj x y
    exact
      M.edgeSupportGraph_adj_branch_iff_of_internal_free hzero x y

/--
Complete combinatorial normal form: after finitely many suppressions, the
pattern graph is exactly the graph induced on the terminal branch range.
-/
theorem exists_fullySuppressed_branchRangeIso
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    (M : Model H G) :
    ∃ (G' : SimpleGraph V) (M' : Model H G'),
      M'.internalUsedVertexFinset = ∅ ∧
      Nonempty
        (H ≃g
          SimpleGraph.induce
            (Set.range M'.branch)
            M'.edgeSupportGraph) := by
  obtain ⟨G', M', hzero⟩ :=
    M.exists_model_without_internal_used_vertices
  refine ⟨G', M', hzero, ?_⟩
  exact
    ⟨M'.internalFreeBranchRangeIso hzero⟩

end Model

/-! ### Support -/

theorem suppressVertexSpanning_support_subset
    (G : SimpleGraph V) (z : V) :
    (suppressVertexSpanning G z).support ⊆ G.support := by
  intro x hx
  rw [SimpleGraph.mem_support] at hx ⊢
  rcases hx with ⟨y, hxy⟩
  rw [suppressVertexSpanning_adj_iff] at hxy
  rcases hxy.2.2.2 with hxyG | htwo
  · exact ⟨y, hxyG⟩
  · exact ⟨z, htwo.1⟩

theorem suppressVertexSpanning_vertex_not_mem_support
    (G : SimpleGraph V) (z : V) :
    z ∉ (suppressVertexSpanning G z).support := by
  rw [SimpleGraph.mem_support]
  rintro ⟨y, hzy⟩
  exact (not_suppressVertexSpanning_adj_left G z y) hzy

namespace Model

variable (M : Model H G)

theorem internalUsedVertex_mem_edgeSupportGraph_support
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V}
    (hz : z ∈ M.internalUsedVertexFinset) :
    z ∈ M.edgeSupportGraph.support := by
  rw [SimpleGraph.mem_support]
  refine ⟨M.canonicalInternalPred z hz, ?_⟩
  exact M.edgeSupportGraph_adj_canonicalInternalPred hz

theorem support_suppressInternalVertex_eq_diff
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V}
    (hz : z ∈ M.internalUsedVertexFinset) :
    (suppressVertexSpanning M.edgeSupportGraph z).support =
      M.edgeSupportGraph.support \ {z} := by
  ext x
  constructor
  · intro hx
    refine ⟨suppressVertexSpanning_support_subset _ _ hx, ?_⟩
    intro hxz
    have hxz' : x = z := Set.mem_singleton_iff.mp hxz
    subst x
    exact suppressVertexSpanning_vertex_not_mem_support
      M.edgeSupportGraph z hx

  · rintro ⟨hxOld, hxz⟩
    have hxne : x ≠ z := by simpa using hxz
    rw [SimpleGraph.mem_support] at hxOld ⊢
    rcases hxOld with ⟨y, hxy⟩
    by_cases hyz : y = z
    · subst y
      have hxN : x ∈ M.edgeSupportGraph.neighborSet z :=
        (M.edgeSupportGraph.mem_neighborSet z x).2 hxy.symm
      rw [M.edgeSupportGraph_neighborSet_eq_pred_succ hz] at hxN
      rcases (by simpa using hxN) with hxp | hxq
      · subst x
        exact
          ⟨_, M.suppressVertexSpanning_adj_canonicalInternalPred_succ hz⟩
      · subst x
        exact
          ⟨_,
            (M.suppressVertexSpanning_adj_canonicalInternalPred_succ hz).symm⟩
    · exact
        ⟨y, suppressVertexSpanning_adj_of_adj _ _ hxy hxne hyz⟩

end Model

end TopologicalMinor
end GraphFormalization

end
