import GraphFormalization.Foundations.PlanarityBounds
import GraphFormalization.Coloring.KempeInterchange
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.Data.ZMod.Basic
import Mathlib.Combinatorics.SimpleGraph.Dart
import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Extending a five-coloring across a deleted vertex

Work on the induced graph `G.induce {y | y ≠ x}`. If a color is missing from the
neighborhood, assign it to `x`. Otherwise a vertex of degree at most five has exactly
five neighbors of distinct colors. A Kempe interchange frees a color whenever an
alternating pair lies in different bichromatic components.
-/

namespace GraphFormalization

universe u v

open SimpleGraph

namespace FiveColor

variable {V : Type u} {α : Type v} {G : SimpleGraph V}

/-! ## Vertex deletion -/

/-- The set of vertices remaining after deleting `x`. -/
def deletedVertexSet (x : V) : Set V :=
  {y | y ≠ x}

@[simp]
theorem mem_deletedVertexSet (x y : V) :
    y ∈ deletedVertexSet x ↔ y ≠ x :=
  Iff.rfl

/-- The vertex type of the graph obtained by deleting `x`. -/
abbrev DeletedVertex (x : V) : Type u :=
  ↥(deletedVertexSet x)

/-- The graph obtained by deleting `x` and all edges incident with it. -/
abbrev deleteVertexGraph (G : SimpleGraph V) (x : V) :
    SimpleGraph (DeletedVertex x) :=
  SimpleGraph.induce (deletedVertexSet x) G

@[simp]
theorem deleteVertexGraph_adj
    (x : V) {y z : DeletedVertex x} :
    (deleteVertexGraph G x).Adj y z ↔ G.Adj (y : V) (z : V) :=
  SimpleGraph.induce_adj

/-- An endpoint adjacent to `x`, regarded as a vertex of `G - x`. -/
def deletedVertexOfAdj
    {x y : V} (hxy : G.Adj x y) : DeletedVertex x :=
  ⟨y, hxy.ne'⟩

@[simp]
theorem deletedVertexOfAdj_val
    {x y : V} (hxy : G.Adj x y) :
    (deletedVertexOfAdj hxy : V) = y :=
  rfl

/-! ## Extending across one deleted vertex -/

/--
A color `c` is free at `x` when no neighbor of `x` has color `c` in the
coloring of `G - x`.
-/
def FreeColorAt
    {x : V}
    (C : (deleteVertexGraph G x).Coloring α)
    (c : α) : Prop :=
  ∀ {y : V} (hxy : G.Adj x y),
    C (deletedVertexOfAdj hxy) ≠ c

/-- The vertex-color assignment obtained by assigning the free color to `x`. -/
def extensionAssignment
    [DecidableEq V]
    {x : V}
    (C : (deleteVertexGraph G x).Coloring α)
    (c : α) : V → α :=
  fun y =>
    if hy : y = x then
      c
    else
      C ⟨y, by
        change y ≠ x
        exact hy⟩

@[simp]
theorem extensionAssignment_self
    [DecidableEq V]
    {x : V}
    (C : (deleteVertexGraph G x).Coloring α)
    (c : α) :
    extensionAssignment C c x = c := by
  simp [extensionAssignment]

@[simp]
theorem extensionAssignment_of_ne
    [DecidableEq V]
    {x y : V}
    (C : (deleteVertexGraph G x).Coloring α)
    (c : α)
    (hy : y ≠ x) :
    extensionAssignment C c y = C (⟨y, hy⟩ : DeletedVertex x) := by
  simp [extensionAssignment, hy]

/--
A proper coloring of `G - x` extends to `G` as soon as a color is free at `x`.
-/
def extendColoringAtFreeColor
    [DecidableEq V]
    {x : V}
    (C : (deleteVertexGraph G x).Coloring α)
    (c : α)
    (hfree : FreeColorAt C c) :
    G.Coloring α := by
  refine SimpleGraph.Coloring.mk (extensionAssignment C c) ?_
  intro y z hyz
  by_cases hy : y = x
  · subst y
    have hz : z ≠ x := by
      intro hzx
      subst z
      exact hyz.ne rfl
    rw [extensionAssignment_self]
    rw [extensionAssignment_of_ne C c hz]
    intro hEq
    apply hfree hyz
    calc
      C (deletedVertexOfAdj hyz) =
          C (⟨z, hz⟩ : DeletedVertex x) := by
            apply congrArg C
            apply Subtype.ext
            rfl
      _ = c := hEq.symm
  · by_cases hz : z = x
    · subst z
      rw [extensionAssignment_of_ne C c hy]
      rw [extensionAssignment_self]
      intro hEq
      apply hfree (G.symm hyz)
      calc
        C (deletedVertexOfAdj (G.symm hyz)) =
            C (⟨y, hy⟩ : DeletedVertex x) := by
              apply congrArg C
              apply Subtype.ext
              rfl
        _ = c := hEq
    · rw [extensionAssignment_of_ne C c hy]
      rw [extensionAssignment_of_ne C c hz]
      exact C.valid (SimpleGraph.induce_adj.mpr hyz)

@[simp]
theorem extendColoringAtFreeColor_self
    [DecidableEq V]
    {x : V}
    (C : (deleteVertexGraph G x).Coloring α)
    (c : α)
    (hfree : FreeColorAt C c) :
    extendColoringAtFreeColor C c hfree x = c := by
  change extensionAssignment C c x = c
  exact extensionAssignment_self C c

@[simp]
theorem extendColoringAtFreeColor_of_ne
    [DecidableEq V]
    {x y : V}
    (C : (deleteVertexGraph G x).Coloring α)
    (c : α)
    (hfree : FreeColorAt C c)
    (hy : y ≠ x) :
    extendColoringAtFreeColor C c hfree y =
      C (⟨y, hy⟩ : DeletedVertex x) := by
  change extensionAssignment C c y = C (⟨y, hy⟩ : DeletedVertex x)
  exact extensionAssignment_of_ne C c hy

/-- Existential form of the free-color extension lemma. -/
theorem exists_coloring_of_freeColorAt
    [DecidableEq V]
    {x : V}
    (C : (deleteVertexGraph G x).Coloring α)
    (c : α)
    (hfree : FreeColorAt C c) :
    ∃ C' : G.Coloring α,
      C' x = c ∧
      ∀ (y : V) (hy : y ≠ x),
        C' y = C (⟨y, hy⟩ : DeletedVertex x) := by
  refine ⟨extendColoringAtFreeColor C c hfree, ?_, ?_⟩
  · exact extendColoringAtFreeColor_self C c hfree
  · intro y hy
    exact extendColoringAtFreeColor_of_ne C c hfree hy

/-! ## At most four neighbors: the easy induction case -/

/-- A neighbor of `x`, regarded canonically as a vertex of `G - x`. -/
def neighborAsDeleted
    {x : V}
    (y : G.neighborSet x) : DeletedVertex x :=
  ⟨y.1, by
    have hxy : G.Adj x y.1 := y.2
    exact hxy.ne'⟩

/-- The color of a neighbor in a coloring of the vertex-deleted graph. -/
def neighborColor
    {x : V}
    (C : (deleteVertexGraph G x).Coloring α)
    (y : G.neighborSet x) : α :=
  C (neighborAsDeleted y)

@[simp]
theorem neighborColor_mk
    {x y : V}
    (C : (deleteVertexGraph G x).Coloring α)
    (hxy : G.Adj x y) :
    neighborColor C (⟨y, hxy⟩ : G.neighborSet x) =
      C (deletedVertexOfAdj hxy) := by
  apply congrArg C
  apply Subtype.ext
  rfl

/-- The finite set of colors appearing on neighbors of `x`. -/
def neighborColorFinset
    [Fintype V] [DecidableRel G.Adj] [DecidableEq α]
    {x : V}
    (C : (deleteVertexGraph G x).Coloring α) : Finset α :=
  Finset.univ.image (neighborColor C)

/-- There are no more neighbor colors than neighbors. -/
theorem neighborColorFinset_card_le_degree
    [Fintype V] [DecidableRel G.Adj] [DecidableEq α]
    {x : V}
    (C : (deleteVertexGraph G x).Coloring α) :
    (neighborColorFinset C).card ≤ G.degree x := by
  calc
    (neighborColorFinset C).card ≤
        (Finset.univ : Finset (G.neighborSet x)).card := Finset.card_image_le
    _ = Fintype.card (G.neighborSet x) := by simp
    _ = G.degree x := G.card_neighborSet_eq_degree x

/-- A color absent from the neighbor-color finset is free at `x`. -/
theorem freeColorAt_of_not_mem_neighborColorFinset
    [Fintype V] [DecidableRel G.Adj] [DecidableEq α]
    {x : V}
    (C : (deleteVertexGraph G x).Coloring α)
    {c : α}
    (hc : c ∉ neighborColorFinset C) :
    FreeColorAt C c := by
  intro y hxy hEq
  apply hc
  simp only [neighborColorFinset, Finset.mem_image]
  refine ⟨(⟨y, hxy⟩ : G.neighborSet x), Finset.mem_univ _, ?_⟩
  simpa using hEq

/-- If `degree x < 5`, one of the five colors is absent from the neighborhood. -/
theorem exists_freeColorAt_of_degree_lt_five
    [Fintype V] [DecidableRel G.Adj]
    {x : V}
    (C : (deleteVertexGraph G x).Coloring (Fin 5))
    (hdeg : G.degree x < 5) :
    ∃ c : Fin 5, FreeColorAt C c := by
  classical
  let s : Finset (Fin 5) := neighborColorFinset C
  have hslt : s.card < 5 := by
    calc
      s.card ≤ G.degree x := by
        simpa [s] using neighborColorFinset_card_le_degree C
      _ < 5 := hdeg
  have hmissing : ∃ c : Fin 5, c ∉ s := by
    by_contra h
    have hall : ∀ c : Fin 5, c ∈ s := by
      intro c
      by_contra hc
      exact h ⟨c, hc⟩
    have hs : s = Finset.univ := by
      apply Finset.eq_univ_of_forall
      exact hall
    have hcard : s.card = 5 := by
      rw [hs]
      simp
    omega
  rcases hmissing with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  exact freeColorAt_of_not_mem_neighborColorFinset C (by simpa [s] using hc)

/-- If `degree x ≤ 4`, classical choice supplies a missing color for `x`. -/
noncomputable def coloring_of_deleteVertex_of_degree_le_four
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {x : V}
    (C : (deleteVertexGraph G x).Coloring (Fin 5))
    (hdeg : G.degree x ≤ 4) :
    G.Coloring (Fin 5) := by
  classical
  exact Classical.choice (show Nonempty (G.Coloring (Fin 5)) from by
    obtain ⟨c, hfree⟩ :=
      exists_freeColorAt_of_degree_lt_five C (by omega)
    exact ⟨extendColoringAtFreeColor C c hfree⟩)

/-- Proposition-level easy case. -/
theorem fiveColorable_of_deleteVertex_of_degree_le_four
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {x : V}
    (hdel : (deleteVertexGraph G x).Colorable 5)
    (hdeg : G.degree x ≤ 4) :
    FiveColorable G := by
  rcases hdel with ⟨C⟩
  exact ⟨coloring_of_deleteVertex_of_degree_le_four C hdeg⟩

/-! ## The Kempe interchange case -/

/--
`y` is the unique neighbor of `x` carrying color `c` in the coloring of
`G - x`.
-/
structure UniqueNeighborOfColor
    {x : V}
    (C : (deleteVertexGraph G x).Coloring α)
    (y : DeletedVertex x)
    (c : α) : Prop where
  adjacent : G.Adj x (y : V)
  color_eq : C y = c
  eq_of_adj_color_eq :
    ∀ z : DeletedVertex x,
      G.Adj x (z : V) → C z = c → z = y

/--
If the unique `a`-colored and `b`-colored neighbors lie in different
`a`--`b` Kempe components, swapping the component containing the `a`-colored
neighbor frees color `a` at `x`.
-/
theorem freeColorAt_after_kempeSwap_of_separated_unique
    [DecidableEq α]
    {x : V}
    (C : (deleteVertexGraph G x).Coloring α)
    {a b : α}
    (hab : a ≠ b)
    (K : Kempe.Component C a b)
    (ya yb : DeletedVertex x)
    (hya : UniqueNeighborOfColor C ya a)
    (hyb : UniqueNeighborOfColor C yb b)
    (hyaK : ya ∈ Kempe.componentCarrier C a b K)
    (hybK : yb ∉ Kempe.componentCarrier C a b K) :
    FreeColorAt (Kempe.swapColoring C a b K) a := by
  intro z hzx
  let z' : DeletedVertex x := deletedVertexOfAdj hzx
  change Kempe.swapColoring C a b K z' ≠ a
  have hzAdj : G.Adj x (z' : V) := by
    simpa [z'] using hzx
  by_cases hzK : z' ∈ Kempe.componentCarrier C a b K
  · rw [Kempe.swapColoring_apply_of_mem C a b K hzK]
    rcases Kempe.color_eq_left_or_right_of_mem_component C a b K hzK with
      hza | hzb
    · rw [hza]
      simpa using hab.symm
    · have hzyb : z' = yb :=
        hyb.eq_of_adj_color_eq z' hzAdj hzb
      exfalso
      apply hybK
      simpa [hzyb] using hzK
  · rw [Kempe.swapColoring_apply_of_not_mem C a b K hzK]
    intro hza
    have hzya : z' = ya :=
      hya.eq_of_adj_color_eq z' hzAdj hza
    apply hzK
    simpa [hzya] using hyaK

/--
A separated pair gives a coloring of `G`.

This is a data-producing construction and is therefore declared as a
`noncomputable def`.
-/
noncomputable def coloring_of_separated_unique_kempe_pair
    [DecidableEq V] [DecidableEq α]
    {x : V}
    (C : (deleteVertexGraph G x).Coloring α)
    {a b : α}
    (hab : a ≠ b)
    (K : Kempe.Component C a b)
    (ya yb : DeletedVertex x)
    (hya : UniqueNeighborOfColor C ya a)
    (hyb : UniqueNeighborOfColor C yb b)
    (hyaK : ya ∈ Kempe.componentCarrier C a b K)
    (hybK : yb ∉ Kempe.componentCarrier C a b K) :
    G.Coloring α :=
  extendColoringAtFreeColor
    (Kempe.swapColoring C a b K) a
    (freeColorAt_after_kempeSwap_of_separated_unique
      C hab K ya yb hya hyb hyaK hybK)

/-! ## Extending the coloring by Kempe interchange -/

/-- An extension uses either a free color at `x` or a Kempe interchange that frees
the color of a uniquely colored neighbor. -/
def KempeReducibleAt
    {x : V}
    (C : (deleteVertexGraph G x).Coloring (Fin 5)) : Prop :=
  (∃ c : Fin 5, FreeColorAt C c) ∨
  ∃ (a b : Fin 5)
    (K : Kempe.Component C a b)
    (ya yb : DeletedVertex x),
      a ≠ b ∧
      UniqueNeighborOfColor C ya a ∧
      UniqueNeighborOfColor C yb b ∧
      ya ∈ Kempe.componentCarrier C a b K ∧
      yb ∉ Kempe.componentCarrier C a b K

/-- A local Kempe reduction gives a coloring. Classical choice extracts it from the
existence proof. -/
noncomputable def coloring_of_kempeReducibleAt
    [DecidableEq V]
    {x : V}
    (C : (deleteVertexGraph G x).Coloring (Fin 5))
    (hred : KempeReducibleAt C) :
    G.Coloring (Fin 5) := by
  classical
  exact Classical.choice (show Nonempty (G.Coloring (Fin 5)) from by
    rcases hred with hfree | hswap
    · rcases hfree with ⟨c, hc⟩
      exact ⟨extendColoringAtFreeColor C c hc⟩
    · rcases hswap with
        ⟨a, b, K, ya, yb, hab, hya, hyb, hyaK, hybK⟩
      exact ⟨coloring_of_separated_unique_kempe_pair
        C hab K ya yb hya hyb hyaK hybK⟩)

/-- Degree at most four automatically satisfies the local reduction. -/
theorem kempeReducibleAt_of_degree_le_four
    [Fintype V] [DecidableRel G.Adj]
    {x : V}
    (C : (deleteVertexGraph G x).Coloring (Fin 5))
    (hdeg : G.degree x ≤ 4) :
    KempeReducibleAt C := by
  left
  exact exists_freeColorAt_of_degree_lt_five C (by omega)

/-- The induction step extends a coloring of the vertex-deleted graph using the local
Kempe condition. -/
theorem fiveColorable_of_deleteVertex_of_localReduction
    [DecidableEq V]
    {x : V}
    (hdel : (deleteVertexGraph G x).Colorable 5)
    (hlocal :
      ∀ C : (deleteVertexGraph G x).Coloring (Fin 5),
        KempeReducibleAt C) :
    FiveColorable G := by
  rcases hdel with ⟨C⟩
  exact ⟨coloring_of_kempeReducibleAt C (hlocal C)⟩

/--
The connected-planar induction step uses a vertex of degree at most five.

Two hypotheses are made explicit in this step of the
five-colour proof.

1. the induction hypothesis for every vertex-deleted planar graph;
2. the planar alternating-Kempe separation statement at a degree-five vertex.
-/
theorem connectedPlanar_fiveColorable_of_deletion_and_localReduction
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hP : IsConnectedPlanar G)
    (hdel :
      ∀ x : V, (deleteVertexGraph G x).Colorable 5)
    (hlocal :
      ∀ (x : V)
        (C : (deleteVertexGraph G x).Coloring (Fin 5)),
        G.degree x ≤ 5 → KempeReducibleAt C) :
    FiveColorable G := by
  obtain ⟨x, hxdeg⟩ := hP.exists_degree_le_five
  exact
    fiveColorable_of_deleteVertex_of_localReduction
      (hdel x) (fun C => hlocal x C hxdeg)

/-!
## Alternating pairs at a vertex of degree five

When every color occurs, each color determines a unique neighbor. Their cyclic order
specifies the two alternating pairs.
-/

/-! ### Neighbors indexed by color -/

/-- No colour from the five-colour palette is free at the deleted vertex. -/
def NoFreeFiveColorAt
    {x : V}
    (C : (deleteVertexGraph G x).Coloring (Fin 5)) : Prop :=
  ¬ ∃ c : Fin 5, FreeColorAt C c

/-- If no colour is free, the neighbour-colour map is surjective. -/
theorem neighborColor_surjective_of_noFree
    [Fintype V] [DecidableRel G.Adj]
    {x : V}
    (C : (deleteVertexGraph G x).Coloring (Fin 5))
    (hno : NoFreeFiveColorAt C) :
    Function.Surjective (neighborColor C) := by
  intro c
  by_contra hc
  have hfree : FreeColorAt C c := by
    intro y hxy hcy
    apply hc
    refine ⟨(⟨y, hxy⟩ : G.neighborSet x), ?_⟩
    simpa using hcy
  exact hno ⟨c, hfree⟩

/-- In the hard case, a vertex of degree at most five has degree exactly five. -/
theorem degree_eq_five_of_noFree_of_degree_le_five
    [Fintype V] [DecidableRel G.Adj]
    {x : V}
    (C : (deleteVertexGraph G x).Coloring (Fin 5))
    (hno : NoFreeFiveColorAt C)
    (hdeg : G.degree x ≤ 5) :
    G.degree x = 5 := by
  have hsurj : Function.Surjective (neighborColor C) :=
    neighborColor_surjective_of_noFree C hno
  have hcard : Fintype.card (Fin 5) ≤ Fintype.card (G.neighborSet x) :=
    Fintype.card_le_of_surjective (neighborColor C) hsurj
  have hfive : 5 ≤ G.degree x := by
    rw [G.card_neighborSet_eq_degree x] at hcard
    simpa using hcard
  omega

/-- In the hard case, two neighbours with the same colour are equal. -/
theorem neighborColor_injective_of_noFree_of_degree_le_five
    [Fintype V] [DecidableRel G.Adj]
    {x : V}
    (C : (deleteVertexGraph G x).Coloring (Fin 5))
    (hno : NoFreeFiveColorAt C)
    (hdeg : G.degree x ≤ 5) :
    Function.Injective (neighborColor C) := by
  have hsurj : Function.Surjective (neighborColor C) :=
    neighborColor_surjective_of_noFree C hno
  by_contra hinj
  have hlt :
      Fintype.card (Fin 5) < Fintype.card (G.neighborSet x) :=
    Fintype.card_lt_of_surjective_not_injective
      (neighborColor C) hsurj hinj
  have hdeg5 : G.degree x = 5 :=
    degree_eq_five_of_noFree_of_degree_le_five C hno hdeg
  have : 5 < G.degree x := by
    rw [G.card_neighborSet_eq_degree x] at hlt
    simpa using hlt
  omega

/-- The colour map on the five neighbours, bundled as an equivalence. -/
noncomputable def neighborColorEquiv
    [Fintype V] [DecidableRel G.Adj]
    {x : V}
    (C : (deleteVertexGraph G x).Coloring (Fin 5))
    (hno : NoFreeFiveColorAt C)
    (hdeg : G.degree x ≤ 5) :
    G.neighborSet x ≃ Fin 5 :=
  Equiv.ofBijective
    (neighborColor C)
    ⟨neighborColor_injective_of_noFree_of_degree_le_five C hno hdeg,
      neighborColor_surjective_of_noFree C hno⟩

@[simp]
theorem neighborColorEquiv_apply
    [Fintype V] [DecidableRel G.Adj]
    {x : V}
    (C : (deleteVertexGraph G x).Coloring (Fin 5))
    (hno : NoFreeFiveColorAt C)
    (hdeg : G.degree x ≤ 5)
    (y : G.neighborSet x) :
    neighborColorEquiv C hno hdeg y = neighborColor C y :=
  rfl

/-- The unique neighbour of `x` which has colour `c`. -/
noncomputable def neighborOfColor
    [Fintype V] [DecidableRel G.Adj]
    {x : V}
    (C : (deleteVertexGraph G x).Coloring (Fin 5))
    (hno : NoFreeFiveColorAt C)
    (hdeg : G.degree x ≤ 5)
    (c : Fin 5) :
    G.neighborSet x :=
  (neighborColorEquiv C hno hdeg).symm c

/-- The unique `c`-coloured neighbour, viewed as a vertex of `G - x`. -/
noncomputable def deletedNeighborOfColor
    [Fintype V] [DecidableRel G.Adj]
    {x : V}
    (C : (deleteVertexGraph G x).Coloring (Fin 5))
    (hno : NoFreeFiveColorAt C)
    (hdeg : G.degree x ≤ 5)
    (c : Fin 5) :
    DeletedVertex x :=
  neighborAsDeleted (neighborOfColor C hno hdeg c)

@[simp]
theorem neighborOfColor_color
    [Fintype V] [DecidableRel G.Adj]
    {x : V}
    (C : (deleteVertexGraph G x).Coloring (Fin 5))
    (hno : NoFreeFiveColorAt C)
    (hdeg : G.degree x ≤ 5)
    (c : Fin 5) :
    neighborColor C (neighborOfColor C hno hdeg c) = c :=
      (neighborColorEquiv C hno hdeg).apply_symm_apply c

@[simp]
theorem deletedNeighborOfColor_color
    [Fintype V] [DecidableRel G.Adj]
    {x : V}
    (C : (deleteVertexGraph G x).Coloring (Fin 5))
    (hno : NoFreeFiveColorAt C)
    (hdeg : G.degree x ≤ 5)
    (c : Fin 5) :
    C (deletedNeighborOfColor C hno hdeg c) = c := by
  change neighborColor C (neighborOfColor C hno hdeg c) = c
  exact neighborOfColor_color C hno hdeg c

@[simp]
theorem deletedNeighborOfColor_adj
    [Fintype V] [DecidableRel G.Adj]
    {x : V}
    (C : (deleteVertexGraph G x).Coloring (Fin 5))
    (hno : NoFreeFiveColorAt C)
    (hdeg : G.degree x ≤ 5)
    (c : Fin 5) :
    G.Adj x (deletedNeighborOfColor C hno hdeg c : V) := (neighborOfColor C hno hdeg c).2

/-- Every adjacent vertex of colour `c` is the canonical `c`-neighbour. -/

theorem deleted_eq_deletedNeighborOfColor_of_adj_of_color
    [Fintype V] [DecidableRel G.Adj]
    {x : V}
    (C : (deleteVertexGraph G x).Coloring (Fin 5))
    (hno : NoFreeFiveColorAt C)
    (hdeg : G.degree x ≤ 5)
    (c : Fin 5)
    (z : DeletedVertex x)
    (hzAdj : G.Adj x (z : V))
    (hzColor : C z = c) :
    z = deletedNeighborOfColor C hno hdeg c := by
  let nz : G.neighborSet x := ⟨(z : V), hzAdj⟩

  have hnzColor : neighborColor C nz = c := by
    change C (neighborAsDeleted nz) = c
    have hz' : neighborAsDeleted nz = z := by
      apply Subtype.ext
      rfl
    simpa [hz'] using hzColor

  have hEqNeighbor :
      nz = neighborOfColor C hno hdeg c := by
    apply neighborColor_injective_of_noFree_of_degree_le_five C hno hdeg
    calc
      neighborColor C nz = c := hnzColor
      _ = neighborColor C (neighborOfColor C hno hdeg c) :=
        (neighborOfColor_color C hno hdeg c).symm

  apply Subtype.ext
  simpa [nz, deletedNeighborOfColor, neighborAsDeleted] using
    congrArg Subtype.val hEqNeighbor

/-- The canonical colour-neighbour satisfies the uniqueness predicate. -/
noncomputable def canonicalUniqueNeighborOfColor
    [Fintype V] [DecidableRel G.Adj]
    {x : V}
    (C : (deleteVertexGraph G x).Coloring (Fin 5))
    (hno : NoFreeFiveColorAt C)
    (hdeg : G.degree x ≤ 5)
    (c : Fin 5) :
    UniqueNeighborOfColor C (deletedNeighborOfColor C hno hdeg c) c where
  adjacent := deletedNeighborOfColor_adj C hno hdeg c
  color_eq := deletedNeighborOfColor_color C hno hdeg c
  eq_of_adj_color_eq := by
    intro z hzAdj hzColor
    exact deleted_eq_deletedNeighborOfColor_of_adj_of_color
      C hno hdeg c z hzAdj hzColor

/-! ## Canonical Kempe pairs in the hard case -/

/-- The Kempe component containing the canonical neighbour of colour `a`. -/
noncomputable def canonicalKempeComponent
    [Fintype V] [DecidableRel G.Adj]
    {x : V}
    (C : (deleteVertexGraph G x).Coloring (Fin 5))
    (hno : NoFreeFiveColorAt C)
    (hdeg : G.degree x ≤ 5)
    (a b : Fin 5) :
    Kempe.Component C a b :=
  Kempe.componentOf C a b
    (deletedNeighborOfColor C hno hdeg a)
    (by
      exact Or.inl (deletedNeighborOfColor_color C hno hdeg a))

/-- The canonical `a`-neighbour belongs to its canonical `a`--`b` component. -/
@[simp]
theorem canonical_left_mem_component
    [Fintype V] [DecidableRel G.Adj]
    {x : V}
    (C : (deleteVertexGraph G x).Coloring (Fin 5))
    (hno : NoFreeFiveColorAt C)
    (hdeg : G.degree x ≤ 5)
    (a b : Fin 5) :
    deletedNeighborOfColor C hno hdeg a ∈
      Kempe.componentCarrier C a b
        (canonicalKempeComponent C hno hdeg a b) := Kempe.mem_componentCarrier_componentOf
    C a b
    (deletedNeighborOfColor C hno hdeg a)
    (Or.inl (deletedNeighborOfColor_color C hno hdeg a))

/--
The canonical pair `(a,b)` is separated when the unique `b`-neighbour is not
in the `a`--`b` Kempe component containing the unique `a`-neighbour.
-/
def CanonicalPairSeparated
    [Fintype V] [DecidableRel G.Adj]
    {x : V}
    (C : (deleteVertexGraph G x).Coloring (Fin 5))
    (hno : NoFreeFiveColorAt C)
    (hdeg : G.degree x ≤ 5)
    (a b : Fin 5) : Prop :=
  deletedNeighborOfColor C hno hdeg b ∉
    Kempe.componentCarrier C a b
      (canonicalKempeComponent C hno hdeg a b)

/-- A separated canonical pair supplies the Kempe reduction. -/
theorem kempeReducibleAt_of_canonicalPairSeparated
    [Fintype V] [DecidableRel G.Adj]
    {x : V}
    (C : (deleteVertexGraph G x).Coloring (Fin 5))
    (hno : NoFreeFiveColorAt C)
    (hdeg : G.degree x ≤ 5)
    {a b : Fin 5}
    (hab : a ≠ b)
    (hsep : CanonicalPairSeparated C hno hdeg a b) :
    KempeReducibleAt C := by
  right
  refine ⟨a, b,
    canonicalKempeComponent C hno hdeg a b,
    deletedNeighborOfColor C hno hdeg a,
    deletedNeighborOfColor C hno hdeg b,
    hab, ?_, ?_, ?_, hsep⟩
  · exact canonicalUniqueNeighborOfColor C hno hdeg a
  · exact canonicalUniqueNeighborOfColor C hno hdeg b
  · exact canonical_left_mem_component C hno hdeg a b

/-! ## The five neighbours listed in cyclic order -/

/--
A cyclic listing of the five neighbours of `x`.

The `rotation_succ` field says that the rotation system sends the dart from
`x` to the `i`-th neighbour to the dart from `x` to the next neighbour.  The
use of `Fin 5` records both exhaustiveness and pairwise distinctness.
-/
structure CyclicFiveNeighbors
    (R : RotationSystem G) (x : V) where
  order : Fin 5 ≃ G.neighborSet x
  rotation_succ :
    ∀ i : Fin 5,
      R.rotation (G.dartOfNeighborSet x (order i)) =
        G.dartOfNeighborSet x (order (i + 1))


/-!
### Cyclic order from the rotation

Enumerate the five outgoing darts by powers of the rotation, then transport this
enumeration to `G.neighborSet x`.
-/

/-- The subtype of darts whose first endpoint is `x`. -/
abbrev OutDartAt (G : SimpleGraph V) (x : V) : Type u :=
  {d : G.Dart // d.fst = x}



/-- Neighbours of `x` are equivalent to darts leaving `x`. -/
def neighborDartEquiv (G : SimpleGraph V) (x : V) :
    G.neighborSet x ≃ OutDartAt G x where
  toFun y := ⟨G.dartOfNeighborSet x y, rfl⟩
  invFun d :=
    ⟨d.1.snd, by
      have hd := d.1.adj
      simpa [d.2] using hd⟩
  left_inv y := by
    apply Subtype.ext
    rfl
  right_inv d := by
    apply Subtype.ext
    apply SimpleGraph.Dart.toProd_injective
    rw [SimpleGraph.dartOfNeighborSet_toProd]
    exact Prod.ext d.2.symm rfl

/-- Transport the finite enumeration of the neighbors along `neighborDartEquiv`. -/
noncomputable local instance outDartAtFintype
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (x : V) :
    Fintype (OutDartAt G x) := by
  letI : Fintype (G.neighborSet x) :=
    G.neighborSetFintype x
  exact
    Fintype.ofEquiv
      (G.neighborSet x)
      (neighborDartEquiv G x)


/-- The property `d.fst = x` is invariant under the local rotation. -/
theorem outgoingRotation_invariant
    (R : RotationSystem G) (x : V) (d : G.Dart) :
    (R.rotation d).fst = x ↔ d.fst = x := by
  rw [R.rotation_fst]

/-- The local rotation restricted to darts leaving `x`. -/
def outgoingRotation (R : RotationSystem G) (x : V) :
    Equiv.Perm (OutDartAt G x) :=
  R.rotation.subtypePerm (fun d => outgoingRotation_invariant R x d)

@[simp]
theorem outgoingRotation_coe
    (R : RotationSystem G) (x : V) (d : OutDartAt G x) :
    ((outgoingRotation R x d : OutDartAt G x) : G.Dart) =
      R.rotation (d : G.Dart) :=
  rfl

/-- Outgoing darts and neighbours have the same cardinality. -/
theorem card_outDartAt_eq_degree
    [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    Fintype.card (OutDartAt G x) = G.degree x := by
  classical

  -- The adjacency instance refers to the implicit graph `G`.
  letI : Fintype (G.neighborSet x) :=
    G.neighborSetFintype x

  letI : Fintype (OutDartAt G x) :=
    Fintype.ofEquiv
      (G.neighborSet x)
      (neighborDartEquiv G x)

  calc
    Fintype.card (OutDartAt G x) =
        Fintype.card (G.neighborSet x) :=
      Fintype.card_congr (neighborDartEquiv G x).symm
    _ = G.degree x :=
      G.card_neighborSet_eq_degree x

/-- The restricted rotation is one cycle on all outgoing darts. -/
theorem outgoingRotation_isCycleOn_univ
    [DecidableEq V]
    (R : RotationSystem G) (x : V) :
    (outgoingRotation R x).IsCycleOn Set.univ := by
  constructor
  · exact (outgoingRotation R x).bijective.bijOn_univ
  · intro d _ e _
    apply Equiv.Perm.SameCycle.subtypePerm
    apply (R.sameCycle_iff_fst_eq (d : G.Dart) (e : G.Dart)).2
    exact d.2.trans e.2.symm

/-- A fixed base dart in the five-element outgoing rotation orbit. -/
@[deprecated_arg R _R (since := "2026-12-07")]
noncomputable def outgoingBaseDart
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (_R : RotationSystem G) (x : V)
    (hdeg : G.degree x = 5) :
    OutDartAt G x := by
  classical
  have hpos : 0 < Fintype.card (OutDartAt G x) := by
    rw [card_outDartAt_eq_degree G x, hdeg]
    omega
  exact Classical.choice (Fintype.card_pos_iff.mp hpos)

/-- Enumerate the outgoing rotation orbit by the powers `0,1,2,3,4`. -/
noncomputable def outgoingCycleOrder
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (R : RotationSystem G) (x : V)
    (hdeg : G.degree x = 5) :
    Fin 5 ≃ OutDartAt G x := by
  classical
  let ρ : Equiv.Perm (OutDartAt G x) := outgoingRotation R x
  let d0 : OutDartAt G x := outgoingBaseDart R x hdeg
  let f : Fin 5 → OutDartAt G x :=
    fun i => (ρ ^ (i : ℕ)) d0

  have hcycle : ρ.IsCycleOn (Finset.univ : Finset (OutDartAt G x)) := by
    simpa [ρ] using outgoingRotation_isCycleOn_univ R x

  have hsurj : Function.Surjective f := by
    intro d
    obtain ⟨n, hnlt, hn⟩ :=
      hcycle.exists_pow_eq (a := d0) (b := d) (by simp) (by simp)
    refine ⟨⟨n, ?_⟩, ?_⟩
    · have hcard : Fintype.card (OutDartAt G x) = 5 := by
        rw [card_outDartAt_eq_degree G x, hdeg]
      simpa [hcard] using hnlt
    · exact hn

  have hcardEq :
      Fintype.card (Fin 5) = Fintype.card (OutDartAt G x) := by
    rw [Fintype.card_fin, card_outDartAt_eq_degree G x, hdeg]

  exact
    Equiv.ofBijective f
      ((Fintype.bijective_iff_surjective_and_card f).2
        ⟨hsurj, hcardEq⟩)

@[simp]
theorem outgoingCycleOrder_apply
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (R : RotationSystem G) (x : V)
    (hdeg : G.degree x = 5) (i : Fin 5) :
    outgoingCycleOrder R x hdeg i =
      (outgoingRotation R x ^ (i : ℕ))
        (outgoingBaseDart R x hdeg) :=
  rfl

/-- Moving once in the restricted rotation advances the `Fin 5` index. -/
theorem outgoingCycleOrder_succ
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (R : RotationSystem G) (x : V)
    (hdeg : G.degree x = 5) (i : Fin 5) :
    outgoingRotation R x (outgoingCycleOrder R x hdeg i) =
      outgoingCycleOrder R x hdeg (i + 1) := by
  classical
  let ρ : Equiv.Perm (OutDartAt G x) := outgoingRotation R x
  let d0 : OutDartAt G x := outgoingBaseDart R x hdeg

  have hcycle : ρ.IsCycleOn (Finset.univ : Finset (OutDartAt G x)) := by
    simpa [ρ] using outgoingRotation_isCycleOn_univ R x

  have hcard : (Finset.univ : Finset (OutDartAt G x)).card = 5 := by
    rw [Finset.card_univ, card_outDartAt_eq_degree G x, hdeg]

  have hwrap : (ρ ^ 5) d0 = d0 := by
    have h := hcycle.pow_card_apply (a := d0) (by simp)
    simpa [hcard] using h

  have hstep (n : ℕ) : ρ ((ρ ^ n) d0) = (ρ ^ (n + 1)) d0 := by
    simpa [Equiv.Perm.mul_apply] using
      congrArg (fun σ : Equiv.Perm (OutDartAt G x) => σ d0)
        (pow_succ' ρ n).symm

  change
    ρ ((ρ ^ (i : ℕ)) d0) =
      (ρ ^ (((i + 1 : Fin 5) : ℕ))) d0
  fin_cases i
  · simp
  · simpa using hstep 1
  · simpa using hstep 2
  · simpa using hstep 3
  · calc
      ρ ((ρ ^ 4) d0) = (ρ ^ 5) d0 := by simpa using hstep 4
      _ = d0 := hwrap
      _ = (ρ ^ 0) d0 := by simp

/--
The five neighbours of a degree-five vertex, listed in the cyclic order of the
rotation system.
-/
noncomputable def cyclicFiveNeighborsOfDegreeEqFive
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (R : RotationSystem G) (x : V)
    (hdeg : G.degree x = 5) :
    CyclicFiveNeighbors R x where
  order :=
    (outgoingCycleOrder R x hdeg).trans (neighborDartEquiv G x).symm
  rotation_succ := by
    intro i
    have hstep := outgoingCycleOrder_succ R x hdeg i
    change
      R.rotation
          (((neighborDartEquiv G x)
            ((neighborDartEquiv G x).symm
              (outgoingCycleOrder R x hdeg i)) : OutDartAt G x) : G.Dart) =
        (((neighborDartEquiv G x)
          ((neighborDartEquiv G x).symm
            (outgoingCycleOrder R x hdeg (i + 1))) : OutDartAt G x) : G.Dart)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    simpa [outgoingRotation] using congrArg Subtype.val hstep

/-- Existential form of the cyclic-neighbour construction. -/
theorem exists_cyclicFiveNeighbors_of_degree_eq_five
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (R : RotationSystem G) (x : V)
    (hdeg : G.degree x = 5) :
    Nonempty (CyclicFiveNeighbors R x) :=
  ⟨cyclicFiveNeighborsOfDegreeEqFive R x hdeg⟩

namespace CyclicFiveNeighbors

variable {R : RotationSystem G} {x : V}

/-- The colour encountered at cyclic position `i`. -/
def color
    (O : CyclicFiveNeighbors R x)
    (C : (deleteVertexGraph G x).Coloring (Fin 5))
    (i : Fin 5) : Fin 5 :=
  neighborColor C (O.order i)

/-- In the hard case, cyclic position and colour are related by an equivalence. -/
noncomputable def colorEquiv
    [Fintype V] [DecidableRel G.Adj]
    (O : CyclicFiveNeighbors R x)
    (C : (deleteVertexGraph G x).Coloring (Fin 5))
    (hno : NoFreeFiveColorAt C)
    (hdeg : G.degree x ≤ 5) :
    Fin 5 ≃ Fin 5 :=
  O.order.trans (neighborColorEquiv C hno hdeg)

@[simp]
theorem colorEquiv_apply
    [Fintype V] [DecidableRel G.Adj]
    (O : CyclicFiveNeighbors R x)
    (C : (deleteVertexGraph G x).Coloring (Fin 5))
    (hno : NoFreeFiveColorAt C)
    (hdeg : G.degree x ≤ 5)
    (i : Fin 5) :
    O.colorEquiv C hno hdeg i = O.color C i :=
  rfl

/-- Distinct cyclic positions carry distinct colours in the hard case. -/
theorem color_ne_of_ne
    [Fintype V] [DecidableRel G.Adj]
    (O : CyclicFiveNeighbors R x)
    (C : (deleteVertexGraph G x).Coloring (Fin 5))
    (hno : NoFreeFiveColorAt C)
    (hdeg : G.degree x ≤ 5)
    {i j : Fin 5}
    (hij : i ≠ j) :
    O.color C i ≠ O.color C j := by
  intro hEq
  apply hij
  exact (O.colorEquiv C hno hdeg).injective hEq

/-- The colours at positions `0` and `2` are distinct. -/
theorem color_zero_ne_two
    [Fintype V] [DecidableRel G.Adj]
    (O : CyclicFiveNeighbors R x)
    (C : (deleteVertexGraph G x).Coloring (Fin 5))
    (hno : NoFreeFiveColorAt C)
    (hdeg : G.degree x ≤ 5) :
    O.color C 0 ≠ O.color C 2 := by
  apply O.color_ne_of_ne C hno hdeg
  decide

/-- The colours at positions `1` and `3` are distinct. -/
theorem color_one_ne_three
    [Fintype V] [DecidableRel G.Adj]
    (O : CyclicFiveNeighbors R x)
    (C : (deleteVertexGraph G x).Coloring (Fin 5))
    (hno : NoFreeFiveColorAt C)
    (hdeg : G.degree x ≤ 5) :
    O.color C 1 ≠ O.color C 3 := by
  apply O.color_ne_of_ne C hno hdeg
  decide

/--
The alternating-pair conclusion supplied by Jordan separation in the
geometric proof of the five-colour theorem.
-/
def AlternatingPairSeparation
    [Fintype V] [DecidableRel G.Adj]
    (O : CyclicFiveNeighbors R x)
    (C : (deleteVertexGraph G x).Coloring (Fin 5))
    (hno : NoFreeFiveColorAt C)
    (hdeg : G.degree x ≤ 5) : Prop :=
  CanonicalPairSeparated C hno hdeg (O.color C 0) (O.color C 2) ∨
  CanonicalPairSeparated C hno hdeg (O.color C 1) (O.color C 3)

/-- Jordan separation immediately yields the local Kempe reduction. -/
theorem kempeReducibleAt_of_alternatingPairSeparation
    [Fintype V] [DecidableRel G.Adj]
    (O : CyclicFiveNeighbors R x)
    (C : (deleteVertexGraph G x).Coloring (Fin 5))
    (hno : NoFreeFiveColorAt C)
    (hdeg : G.degree x ≤ 5)
    (hsep : O.AlternatingPairSeparation C hno hdeg) :
    KempeReducibleAt C := by
  rcases hsep with h02 | h13
  · exact kempeReducibleAt_of_canonicalPairSeparated
      C hno hdeg (O.color_zero_ne_two C hno hdeg) h02
  · exact kempeReducibleAt_of_canonicalPairSeparated
      C hno hdeg (O.color_one_ne_three C hno hdeg) h13

end CyclicFiveNeighbors

/-! ## The local extension and the induction step -/

/--
At a vertex of degree at most five, either a colour is already free, or the
hard case is reduced to alternating-pair separation for a cyclic neighbour
listing.
-/
theorem kempeReducibleAt_of_cyclicSeparation
    [Fintype V] [DecidableRel G.Adj]
    {x : V}
    {R : RotationSystem G}
    (O : CyclicFiveNeighbors R x)
    (C : (deleteVertexGraph G x).Coloring (Fin 5))
    (hdeg : G.degree x ≤ 5)
    (hJordan :
      ∀ hno : NoFreeFiveColorAt C,
        O.AlternatingPairSeparation C hno hdeg) :
    KempeReducibleAt C := by
  by_cases hfree : ∃ c : Fin 5, FreeColorAt C c
  · exact Or.inl hfree
  · exact O.kempeReducibleAt_of_alternatingPairSeparation
      C hfree hdeg (hJordan hfree)

/--
A one-vertex extension theorem in the precise form needed by the induction:
cyclic order plus the alternating Jordan-separation conclusion imply that any
five-colouring of `G - x` extends to `G`.
-/
theorem fiveColorable_of_deleteVertex_of_cyclicSeparation
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {x : V}
    {R : RotationSystem G}
    (O : CyclicFiveNeighbors R x)
    (hdeg : G.degree x ≤ 5)
    (hdel : (deleteVertexGraph G x).Colorable 5)
    (hJordan :
      ∀ (C : (deleteVertexGraph G x).Coloring (Fin 5))
        (hno : NoFreeFiveColorAt C),
        O.AlternatingPairSeparation C hno hdeg) :
    FiveColorable G := by
  apply fiveColorable_of_deleteVertex_of_localReduction hdel
  intro C
  exact kempeReducibleAt_of_cyclicSeparation
    O C hdeg (fun hno => hJordan C hno)

/-- In the cellular case, each degree-five vertex needs a cyclic list of neighbors
and a separated alternating pair for that list. The isolated case is immediate. -/
def DegreeFiveJordanInterface
    [Fintype V] [DecidableRel G.Adj]
    (P : ConnectedPlaneEmbedding G) : Prop :=
  match P with
  | .isolated _ _ => True
  | .cellular R _ =>
      ∀ (x : V) (hdeg : G.degree x = 5),
        ∃ O : CyclicFiveNeighbors R x,
          ∀ (C : (deleteVertexGraph G x).Coloring (Fin 5))
            (hno : NoFreeFiveColorAt C),
            O.AlternatingPairSeparation C hno (by omega)

/-- The induction step at a vertex of degree at most five uses planarity after
deletion and separation of the alternating pairs. -/
theorem connectedPlaneEmbedding_fiveColorable_of_induction_and_jordan
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (P : ConnectedPlaneEmbedding G)
    (hdel : ∀ x : V, (deleteVertexGraph G x).Colorable 5)
    (hJordan : DegreeFiveJordanInterface P) :
    FiveColorable G := by
  cases P with
  | isolated e hG =>
      subst G
      refine ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 5)) ?_⟩
      intro y z hyz
      simp at hyz
  | cellular R T =>
      let Pcell : ConnectedPlaneEmbedding G :=
        ConnectedPlaneEmbedding.cellular R T
      obtain ⟨x, hxdeg⟩ := Pcell.exists_degree_le_five_unconditional
      by_cases hx4 : G.degree x ≤ 4
      · exact fiveColorable_of_deleteVertex_of_degree_le_four
          (hdel x) hx4
      · have hx5 : G.degree x = 5 := by omega
        obtain ⟨O, hsep⟩ := hJordan x hx5
        exact fiveColorable_of_deleteVertex_of_cyclicSeparation
          O hxdeg (hdel x) (fun C hno => hsep C hno)


/-! ## Strong induction using vertex deletion and path separation -/

/--
The discrete Jordan theorem needed in the degree-five Kempe argument, stated
for the canonical cyclic listing constructed from the rotation system.
-/
def TreeCotreeAlternatingSeparationPrinciple : Prop :=
  ∀ {W : Type u}
      [Fintype W] [DecidableEq W]
      {H : SimpleGraph W} [DecidableRel H.Adj]
      (R : RotationSystem H)
      (T : R.TreeCotreeCertificate)
      (x : W) (hdeg : H.degree x = 5)
      (C : (deleteVertexGraph H x).Coloring (Fin 5))
      (hno : NoFreeFiveColorAt C),
    (cyclicFiveNeighborsOfDegreeEqFive R x hdeg).AlternatingPairSeparation
      C hno (by omega)

/--
Deleting one vertex from a connected plane embedding leaves plane embeddings
on all connected components of the remaining induced graph.
-/
def VertexDeletionComponentEmbeddingPrinciple : Prop :=
  ∀ {W : Type u}
      [Fintype W] [DecidableEq W]
      {H : SimpleGraph W} [DecidableRel H.Adj]
      (_P : ConnectedPlaneEmbedding H)
      (x : W)
      (c : (deleteVertexGraph H x).ConnectedComponent),
    Nonempty (ConnectedPlaneEmbedding c.toSimpleGraph)

/-- The cyclic order from the rotation reduces the degree-five case to separation for
a tree–cotree certificate. -/
theorem degreeFiveJordanInterface_of_treeCotreeSeparation
    (hJordan : TreeCotreeAlternatingSeparationPrinciple.{u})
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (R : RotationSystem G) (T : R.TreeCotreeCertificate) :
    DegreeFiveJordanInterface (ConnectedPlaneEmbedding.cellular R T) := by
  intro x hx5
  refine ⟨cyclicFiveNeighborsOfDegreeEqFive R x hx5, ?_⟩
  intro C hno
  exact hJordan (H := G) R T x hx5 C hno

/--
Strong-induction form of the five-colour construction.

The induction parameter is the natural number `n`, while the induction motive
quantifies over every finite vertex type `W` of cardinality `n`.  This is
essential because recursive calls pass from `W` to the support type of a
connected component.
-/
theorem fiveColorableOfGeometricPrinciples_aux
    (hDelete : VertexDeletionComponentEmbeddingPrinciple.{u})
    (hJordan : TreeCotreeAlternatingSeparationPrinciple.{u})
    (n : ℕ) :
    ∀ {W : Type u}
      [Fintype W] [DecidableEq W]
      {H : SimpleGraph W} [DecidableRel H.Adj],
      Fintype.card W = n →
      ConnectedPlaneEmbedding H →
      FiveColorable H := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro W instFintype instDecidableEq H instDecidableAdj hcard P

      cases P with
      | isolated e hH =>
          subst H
          exact
            ⟨SimpleGraph.Coloring.mk
              (fun _ => (0 : Fin 5))
              (by
                intro y z hyz
                simp at hyz)⟩

      | cellular R T =>
          let Pcell : ConnectedPlaneEmbedding H :=
            ConnectedPlaneEmbedding.cellular R T

          have hdel :
              ∀ x : W,
                (deleteVertexGraph H x).Colorable 5 := by
            intro x

            rw [SimpleGraph.colorable_iff_forall_connectedComponents]
            intro c

            /-
            The recursive graph has vertex type `c.supp`.
            Install all instances needed by the polymorphic induction
            hypothesis explicitly.
            -/
            letI : Fintype c.supp :=
              Fintype.ofFinite _

            letI : DecidableEq c.supp :=
              Classical.decEq _

            letI : DecidableRel c.toSimpleGraph.Adj := by
              intro a b
              exact Classical.propDecidable (c.toSimpleGraph.Adj a b)


            let Pc : ConnectedPlaneEmbedding c.toSimpleGraph :=
              Classical.choice
                (hDelete (H := H) Pcell x c)

            /-
            The support of a component of `H - x` injects into `W`, but
            the deleted vertex `x` is not in the image.  Hence its cardinality
            is strictly smaller.
            -/
            have hltAmbient :
                Fintype.card c.supp < Fintype.card W := by
              let f : c.supp → W :=
                fun z => z.1.1

              have hf : Function.Injective f := by
                intro a b hab
                apply Subtype.ext
                apply Subtype.ext
                exact hab

              have hns : ¬ Function.Surjective f := by
                intro hs
                obtain ⟨z, hz⟩ := hs x
                exact z.1.2 hz

              exact
                Fintype.card_lt_of_injective_not_surjective
                  f hf hns

            have hlt :
                Fintype.card c.supp < n := by
              rw [← hcard]
              exact hltAmbient

            /-
            Apply the strong-induction hypothesis to the component graph.
            The explicit `W` and `H` arguments prevent Lean from retaining
            the ambient graph.
            -/
            exact
              ih
                (Fintype.card c.supp)
                hlt
                (W := c.supp)
                (H := c.toSimpleGraph)
                rfl
                Pc

          have hJ : DegreeFiveJordanInterface Pcell :=
            degreeFiveJordanInterface_of_treeCotreeSeparation
              hJordan R T

          exact
            connectedPlaneEmbedding_fiveColorable_of_induction_and_jordan
              Pcell hdel hJ


/--
Proposition-level strong-induction theorem from the two geometric kernels.
-/
theorem fiveColorable_of_geometric_principles
    (hDelete : VertexDeletionComponentEmbeddingPrinciple.{u})
    (hJordan : TreeCotreeAlternatingSeparationPrinciple.{u})
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (P : ConnectedPlaneEmbedding G) :
    FiveColorable G := by
  exact
    fiveColorableOfGeometricPrinciples_aux
      hDelete
      hJordan
      (Fintype.card V)
      (W := V)
      (H := G)
      rfl
      P


/--
Data-producing form of the strong-induction theorem.

The proposition-level theorem produces a nonempty colouring type; classical
choice selects one actual five-colouring.
-/
noncomputable def fiveColoringOfGeometricPrinciples
    (hDelete : VertexDeletionComponentEmbeddingPrinciple.{u})
    (hJordan : TreeCotreeAlternatingSeparationPrinciple.{u})
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (P : ConnectedPlaneEmbedding G) :
    G.Coloring (Fin 5) :=
  Classical.choice
    (fiveColorable_of_geometric_principles
      hDelete hJordan P)

/-!
## Kempe paths and finite subgraphs

If neither pair separates, the two bichromatic components supply simple paths between
alternating neighbors. Closure under finite subgraphs supplies planarity after vertex
deletion.
-/

/-- The positive counterpart of `CanonicalPairSeparated`. -/
def CanonicalPairConnected
    [Fintype V] [DecidableRel G.Adj]
    {x : V}
    (C : (deleteVertexGraph G x).Coloring (Fin 5))
    (hno : NoFreeFiveColorAt C)
    (hdeg : G.degree x ≤ 5)
    (a b : Fin 5) : Prop :=
  deletedNeighborOfColor C hno hdeg b ∈
    Kempe.componentCarrier C a b
      (canonicalKempeComponent C hno hdeg a b)

@[simp]
theorem canonicalPairSeparated_iff_not_connected
    [Fintype V] [DecidableRel G.Adj]
    {x : V}
    (C : (deleteVertexGraph G x).Coloring (Fin 5))
    (hno : NoFreeFiveColorAt C)
    (hdeg : G.degree x ≤ 5)
    (a b : Fin 5) :
    CanonicalPairSeparated C hno hdeg a b ↔
      ¬ CanonicalPairConnected C hno hdeg a b :=
  Iff.rfl

/-- A simple bichromatic path between the two canonical colour-neighbours. -/
def HasCanonicalKempePath
    [Fintype V] [DecidableRel G.Adj]
    {x : V}
    (C : (deleteVertexGraph G x).Coloring (Fin 5))
    (hno : NoFreeFiveColorAt C)
    (hdeg : G.degree x ≤ 5)
    (a b : Fin 5) : Prop :=
  ∃ (ha : deletedNeighborOfColor C hno hdeg a ∈
        Kempe.bichromaticVertices C a b)
    (hb : deletedNeighborOfColor C hno hdeg b ∈
        Kempe.bichromaticVertices C a b)
    (p : (Kempe.bichromaticGraph C a b).Walk
      (⟨deletedNeighborOfColor C hno hdeg a, ha⟩ :
        Kempe.BichromaticVertex C a b)
      (⟨deletedNeighborOfColor C hno hdeg b, hb⟩ :
        Kempe.BichromaticVertex C a b)),
    p.IsPath

/-- Connected canonical endpoints produce an actual simple Kempe path. -/
theorem hasCanonicalKempePath_of_connected
    [Fintype V] [DecidableRel G.Adj]
    {x : V}
    (C : (deleteVertexGraph G x).Coloring (Fin 5))
    (hno : NoFreeFiveColorAt C)
    (hdeg : G.degree x ≤ 5)
    (a b : Fin 5)
    (hconn : CanonicalPairConnected C hno hdeg a b) :
    HasCanonicalKempePath C hno hdeg a b := by
  rcases
      Kempe.exists_bichromaticPath_of_mem_componentCarrier
        C a b
        (canonicalKempeComponent C hno hdeg a b)
        (canonical_left_mem_component C hno hdeg a b)
        hconn with
    ⟨ha, hb, p, hp⟩
  exact ⟨ha, hb, p, hp⟩

namespace CyclicFiveNeighbors

variable {R : RotationSystem G} {x : V}

/-- The canonical neighbour of the colour at position `i` is the neighbour
actually occupying cyclic position `i`. -/
theorem deletedNeighborOfCyclicColor_eq
    [Fintype V] [DecidableRel G.Adj]
    (O : CyclicFiveNeighbors R x)
    (C : (deleteVertexGraph G x).Coloring (Fin 5))
    (hno : NoFreeFiveColorAt C)
    (hdeg : G.degree x ≤ 5)
    (i : Fin 5) :
    deletedNeighborOfColor C hno hdeg (O.color C i) =
      neighborAsDeleted (O.order i) := by
  symm
  apply deleted_eq_deletedNeighborOfColor_of_adj_of_color
  · exact (O.order i).2
  · rfl

/-- The two bichromatic vertex sets belonging to the alternating pairs are
vertex-disjoint, since the four cyclic positions carry four distinct colours. -/
theorem alternating_bichromaticVertices_disjoint
    [Fintype V] [DecidableRel G.Adj]
    (O : CyclicFiveNeighbors R x)
    (C : (deleteVertexGraph G x).Coloring (Fin 5))
    (hno : NoFreeFiveColorAt C)
    (hdeg : G.degree x ≤ 5) :
    Disjoint
      (Kempe.bichromaticVertices C (O.color C 0) (O.color C 2))
      (Kempe.bichromaticVertices C (O.color C 1) (O.color C 3)) := by
  rw [Set.disjoint_left]
  intro z hz02 hz13
  rcases hz02 with h0 | h2
  · rcases hz13 with h1 | h3
    · exact
        (O.color_ne_of_ne C hno hdeg (i := 0) (j := 1) (by decide))
          (h0.symm.trans h1)
    · exact
        (O.color_ne_of_ne C hno hdeg (i := 0) (j := 3) (by decide))
          (h0.symm.trans h3)
  · rcases hz13 with h1 | h3
    · exact
        (O.color_ne_of_ne C hno hdeg (i := 2) (j := 1) (by decide))
          (h2.symm.trans h1)
    · exact
        (O.color_ne_of_ne C hno hdeg (i := 2) (j := 3) (by decide))
          (h2.symm.trans h3)

/-- Two simple Kempe paths joining the alternating pairs around `x`. -/
def AlternatingKempePathPair
    [Fintype V] [DecidableRel G.Adj]
    (O : CyclicFiveNeighbors R x)
    (C : (deleteVertexGraph G x).Coloring (Fin 5))
    (hno : NoFreeFiveColorAt C)
    (hdeg : G.degree x ≤ 5) : Prop :=
  HasCanonicalKempePath C hno hdeg (O.color C 0) (O.color C 2) ∧
    HasCanonicalKempePath C hno hdeg (O.color C 1) (O.color C 3)

/-- If neither alternating canonical pair is separated, both alternating
simple Kempe paths exist. -/
theorem alternatingKempePathPair_of_not_separation
    [Fintype V] [DecidableRel G.Adj]
    (O : CyclicFiveNeighbors R x)
    (C : (deleteVertexGraph G x).Coloring (Fin 5))
    (hno : NoFreeFiveColorAt C)
    (hdeg : G.degree x ≤ 5)
    (hnot : ¬ O.AlternatingPairSeparation C hno hdeg) :
    O.AlternatingKempePathPair C hno hdeg := by
  classical
  have hboth :
      CanonicalPairConnected C hno hdeg (O.color C 0) (O.color C 2) ∧
        CanonicalPairConnected C hno hdeg (O.color C 1) (O.color C 3) := by
    simpa [AlternatingPairSeparation, CanonicalPairConnected,
      CanonicalPairSeparated] using hnot
  exact
    ⟨hasCanonicalKempePath_of_connected
        C hno hdeg (O.color C 0) (O.color C 2) hboth.1,
      hasCanonicalKempePath_of_connected
        C hno hdeg (O.color C 1) (O.color C 3) hboth.2⟩

end CyclicFiveNeighbors

/-- A tree–cotree certificate rules out simultaneous bichromatic paths between the
two alternating pairs. -/

def TreeCotreeAlternatingPathExclusionPrinciple : Prop :=
  ∀ {W : Type u}
      [Fintype W] [DecidableEq W]
      {H : SimpleGraph W} [DecidableRel H.Adj]
      (R : RotationSystem H)
      (T : R.TreeCotreeCertificate)
      (x : W) (hdeg : H.degree x = 5)
      (C : (deleteVertexGraph H x).Coloring (Fin 5))
      (hno : NoFreeFiveColorAt C),
    ¬ CyclicFiveNeighbors.AlternatingKempePathPair
        (cyclicFiveNeighborsOfDegreeEqFive R x hdeg)
        C hno (by omega)

/-- Excluding alternating paths gives the required separation of Kempe components. -/
theorem treeCotreeAlternatingSeparation_of_pathExclusion
    (hPath : TreeCotreeAlternatingPathExclusionPrinciple.{u}) :
    TreeCotreeAlternatingSeparationPrinciple.{u} := by
  intro W instFintype instDecidableEq H instAdj R T x hdeg C hno
  let O : CyclicFiveNeighbors R x :=
    cyclicFiveNeighborsOfDegreeEqFive R x hdeg
  change O.AlternatingPairSeparation C hno (by omega)
  by_contra hsep
  have hp : O.AlternatingKempePathPair C hno (by omega) :=
    O.alternatingKempePathPair_of_not_separation C hno (by omega) hsep
  exact
    (hPath (H := H) R T x hdeg C hno) (by
      simpa [O] using hp)

/--
Finite embedded-subgraph closure in the exact componentwise form needed here.
An adjacency-preserving vertex embedding of a finite graph `K` into a connected
plane graph `H` gives a connected plane embedding on every component of `K`.
-/
def FiniteEmbeddedSubgraphComponentEmbeddingPrinciple : Prop :=
  ∀ {W Z : Type u}
      [Fintype W] [DecidableEq W]
      [Fintype Z] [DecidableEq Z]
      {H : SimpleGraph W} [DecidableRel H.Adj]
      {K : SimpleGraph Z} [DecidableRel K.Adj]
      (_P : ConnectedPlaneEmbedding H)
      (f : Z ↪ W)
      (_hAdj : ∀ {a b : Z}, K.Adj a b → H.Adj (f a) (f b))
      (c : K.ConnectedComponent),
    Nonempty (ConnectedPlaneEmbedding c.toSimpleGraph)

/-- Finite embedded-subgraph closure immediately gives the vertex-deletion
component embeddings required by strong induction. -/
theorem vertexDeletionComponentEmbedding_of_finiteSubgraph
    (hSub : FiniteEmbeddedSubgraphComponentEmbeddingPrinciple.{u}) :
    VertexDeletionComponentEmbeddingPrinciple.{u} := by
  intro W instFintype instDecidableEq H instAdj P x c
  classical

  letI : Fintype (DeletedVertex x) :=
    Fintype.ofFinite _

  letI : DecidableEq (DeletedVertex x) :=
    Classical.decEq _

  letI : DecidableRel (deleteVertexGraph H x).Adj := by
    intro a b
    exact Classical.propDecidable ((deleteVertexGraph H x).Adj a b)

  let f : DeletedVertex x ↪ W :=
    { toFun := fun z => z.1
      inj' := by
        intro a b hab
        exact Subtype.ext hab }

  exact
    hSub (H := H) (K := deleteVertexGraph H x) P f
      (by
        intro a b hab
        exact SimpleGraph.induce_adj.mp hab)
      c

/-- Finite-subgraph closure and exclusion of alternating paths imply
five-colorability. -/
theorem fiveColorable_of_finiteSubgraph_and_alternatingPaths
    (hSub : FiniteEmbeddedSubgraphComponentEmbeddingPrinciple.{u})
    (hPath : TreeCotreeAlternatingPathExclusionPrinciple.{u})
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (P : ConnectedPlaneEmbedding G) :
    FiveColorable G := by
  exact
    fiveColorable_of_geometric_principles
      (vertexDeletionComponentEmbedding_of_finiteSubgraph hSub)
      (treeCotreeAlternatingSeparation_of_pathExclusion hPath)
      P

end FiveColor

end GraphFormalization

namespace GraphFormalization

universe u v

open SimpleGraph

namespace PlaneIsoTransport

variable {V : Type u} {W : Type v}
variable {G : SimpleGraph V} {H : SimpleGraph W}

/-- The dart equivalence induced by a graph isomorphism. -/
def dartEquiv (e : G ≃g H) : G.Dart ≃ H.Dart where
  toFun := e.toHom.mapDart
  invFun := e.symm.toHom.mapDart

  left_inv := by
    intro d
    apply SimpleGraph.Dart.toProd_injective
    simp only [SimpleGraph.Hom.mapDart_apply]
    apply Prod.ext <;> simp [Prod.map]

  right_inv := by
    intro d
    apply SimpleGraph.Dart.toProd_injective
    simp only [SimpleGraph.Hom.mapDart_apply]
    apply Prod.ext <;> simp [Prod.map]

@[simp]
theorem dartEquiv_fst (e : G ≃g H) (d : G.Dart) :
    (dartEquiv e d).fst = e d.fst := rfl
@[simp]
theorem dartEquiv_snd (e : G ≃g H) (d : G.Dart) :
    (dartEquiv e d).snd = e d.snd := rfl
@[simp]
theorem dartEquiv_symm (e : G ≃g H) (d : G.Dart) :
    dartEquiv e d.symm = (dartEquiv e d).symm := by
  apply SimpleGraph.Dart.toProd_injective
  rfl

/-- Conjugate a permutation through an equivalence. -/
def transportPerm {α β : Type*}
    (e : α ≃ β) (p : Equiv.Perm α) : Equiv.Perm β :=
  e.symm.trans (p.trans e)

@[simp]
theorem transportPerm_apply {α β : Type*}
    (e : α ≃ β) (p : Equiv.Perm α) (y : β) :
    transportPerm e p y = e (p (e.symm y)) :=
  rfl

/-- The generic same-cycle conjugacy statement used to transport rotations. -/
def SameCycleTransportPrinciple : Prop :=
  ∀ {α β : Type*} (e : α ≃ β) (p : Equiv.Perm α)
      (x y : α),
    (transportPerm e p).SameCycle (e x) (e y) ↔
      p.SameCycle x y

/-- Transport a rotation system once the generic cycle-conjugacy fact is
available. -/

def rotationSystemMap
    (hCycle : SameCycleTransportPrinciple)
    (e : G ≃g H) (R : RotationSystem G) : RotationSystem H where
  rotation := transportPerm (dartEquiv e) R.rotation

  sameCycle_iff_fst_eq := by
    intro d₁ d₂

    let x₁ : G.Dart := (dartEquiv e).symm d₁
    let x₂ : G.Dart := (dartEquiv e).symm d₂

    have htransport :
        (transportPerm (dartEquiv e) R.rotation).SameCycle d₁ d₂ ↔
          R.rotation.SameCycle x₁ x₂ := by
      simpa [x₁, x₂] using
        hCycle (dartEquiv e) R.rotation x₁ x₂

    rw [htransport]
    rw [R.sameCycle_iff_fst_eq]

    constructor
    · intro h
      have ht := congrArg e h
      simpa [
        x₁,
        x₂,
        dartEquiv,
        SimpleGraph.Hom.mapDart_apply
      ] using ht

    · intro h
      apply e.injective
      simpa [
        x₁,
        x₂,
        dartEquiv,
        SimpleGraph.Hom.mapDart_apply
      ] using h

/-- Full transport data for a tree--cotree certificate. -/
structure TreeCotreeIsoTransport
    (hCycle : SameCycleTransportPrinciple)
    (e : G ≃g H) (R : RotationSystem G)
    (C : R.TreeCotreeCertificate) where
  targetRotation : RotationSystem H := rotationSystemMap hCycle e R
  faceEquiv : R.Face ≃ targetRotation.Face
  targetCertificate : targetRotation.TreeCotreeCertificate

/-- Exact isomorphism-transport operation for connected plane embeddings. -/
def ConnectedPlaneEmbeddingIsoTransportPrinciple :
    Type (max (u + 1) (v + 1)) :=
  ∀ {V : Type u} {W : Type v}
      {G : SimpleGraph V} {H : SimpleGraph W},
    G ≃g H →
    ConnectedPlaneEmbedding G →
    ConnectedPlaneEmbedding H

/-- Conjugation by a type equivalence as a multiplicative equivalence of
permutation groups. -/
def permCongr {α β : Type*} (e : α ≃ β) :
    Equiv.Perm α ≃* Equiv.Perm β where
  toFun := transportPerm e
  invFun := transportPerm e.symm

  left_inv := by
    intro p
    ext x
    simp [transportPerm]

  right_inv := by
    intro p
    ext y
    simp [transportPerm]

  map_mul' := by
    intro p q
    ext y
    simp [transportPerm]

@[simp]
theorem permCongr_apply {α β : Type*}
    (e : α ≃ β) (p : Equiv.Perm α) (y : β) :
    permCongr e p y = e (p (e.symm y)) :=
  rfl

/-- Integer powers commute with permutation transport. -/
@[simp]
theorem transportPerm_zpow_apply {α β : Type*}
    (e : α ≃ β) (p : Equiv.Perm α) (n : ℤ) (x : α) :
    ((transportPerm e p) ^ n) (e x) =
      e ((p ^ n) x) := by
  have hpow :
      (permCongr e) (p ^ n) =
        ((permCongr e) p) ^ n :=
    map_zpow (permCongr e) p n

  have happ :=
    congrArg
      (fun q : Equiv.Perm β => q (e x))
      hpow

  simpa [permCongr, transportPerm] using happ.symm

/-- `SameCycle` is invariant under conjugation. -/
theorem sameCycle_transport {α β : Type*}
    (e : α ≃ β) (p : Equiv.Perm α) (x y : α) :
    (transportPerm e p).SameCycle (e x) (e y) ↔
      p.SameCycle x y := by
  change
    (∃ n : ℤ, ((transportPerm e p) ^ n) (e x) = e y) ↔
      ∃ n : ℤ, (p ^ n) x = y
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [transportPerm_zpow_apply] at hn
    exact e.injective hn
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [transportPerm_zpow_apply]
    exact congrArg e hn

/-- Transport of rotation cycles along a graph isomorphism. -/
theorem sameCycleTransportPrinciple :
    SameCycleTransportPrinciple := by
  intro α β e p x y
  exact sameCycle_transport e p x y

/-- Canonical transport of a rotation system. -/
def rotationSystemMapCanonical
    (e : G ≃g H) (R : RotationSystem G) : RotationSystem H :=
  rotationSystemMap sameCycleTransportPrinciple e R

theorem reversePerm_transport
    (e : G ≃g H) :
    transportPerm (dartEquiv e) (RotationSystem.reversePerm G) =
      RotationSystem.reversePerm H := by
  apply Equiv.ext
  intro d
  apply SimpleGraph.Dart.toProd_injective
  simp only [
    transportPerm,
    dartEquiv,
    RotationSystem.reversePerm
  ]
  change
    (e (e.symm d.toProd.2), e (e.symm d.toProd.1)) =
      (d.toProd.2, d.toProd.1)
  simp

/-- The transported face permutation is the face permutation of the transported
rotation system. -/
theorem facePerm_transport
    (e : G ≃g H) (R : RotationSystem G) :
    transportPerm (dartEquiv e) R.facePerm =
      (rotationSystemMapCanonical e R).facePerm := by
  change
    permCongr (dartEquiv e)
        (R.rotation * RotationSystem.reversePerm G) =
      transportPerm (dartEquiv e) R.rotation *
        RotationSystem.reversePerm H

  rw [(permCongr (dartEquiv e)).map_mul]

  change
    transportPerm (dartEquiv e) R.rotation *
        transportPerm (dartEquiv e) (RotationSystem.reversePerm G) =
      transportPerm (dartEquiv e) R.rotation *
        RotationSystem.reversePerm H

  rw [reversePerm_transport e]

/-- Canonical equivalence between the two face-orbit quotients. -/
noncomputable def faceEquivCanonical
    (e : G ≃g H) (R : RotationSystem G) :
    R.Face ≃ (rotationSystemMapCanonical e R).Face where
  toFun := Quotient.map (dartEquiv e) (by
    intro d₁ d₂ h
    have ht :=
      (sameCycle_transport (dartEquiv e) R.facePerm d₁ d₂).2 h
    simpa [facePerm_transport] using ht)
  invFun := Quotient.map (dartEquiv e).symm (by
    intro d₁ d₂ h
    let R' := rotationSystemMapCanonical e R

    have ht :=
      (sameCycle_transport
        (dartEquiv e).symm R'.facePerm d₁ d₂).2 h

    have hface :
        R'.facePerm =
          transportPerm (dartEquiv e) R.facePerm := by
      simpa [R'] using
        (facePerm_transport (e := e) (R := R)).symm

    rw [hface] at ht

    have hcancel :
        transportPerm (dartEquiv e).symm
            (transportPerm (dartEquiv e) R.facePerm) =
          R.facePerm := by
      apply Equiv.ext
      intro d
      simp only [
        transportPerm,
        Equiv.trans_apply,
        Equiv.symm_apply_apply,
        Equiv.apply_symm_apply
      ]

    rw [hcancel] at ht
    exact ht)
  left_inv := by
    intro f
    refine Quotient.inductionOn f ?_
    intro d
    simp only [
      Quotient.map_mk,
      Equiv.symm_apply_apply
    ]

  right_inv := by
    intro f
    refine Quotient.inductionOn f ?_
    intro d
    simp only [
      Quotient.map_mk,
      Equiv.apply_symm_apply
    ]
@[simp]
theorem faceEquivCanonical_faceOfDart
    (e : G ≃g H) (R : RotationSystem G) (d : G.Dart) :
    faceEquivCanonical e R (R.faceOfDart d) =
      (rotationSystemMapCanonical e R).faceOfDart (dartEquiv e d) :=
  rfl

/-- Existence of a transported tree–cotree certificate. -/
def TreeCotreeIsoTransportExistencePrinciple : Prop :=
  ∀ {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
      (e : G ≃g H) (R : RotationSystem G)
      (C : R.TreeCotreeCertificate),
    Nonempty
      (TreeCotreeIsoTransport
        sameCycleTransportPrinciple e R C)

/-- A transported certificate yields a cellular target embedding. -/
def TreeCotreeIsoTransport.toConnectedEmbedding
    (e : G ≃g H) (R : RotationSystem G)
    (C : R.TreeCotreeCertificate)
    (T : TreeCotreeIsoTransport
      sameCycleTransportPrinciple e R C) :
    ConnectedPlaneEmbedding H :=
  .cellular T.targetRotation T.targetCertificate

/-- Canonical image of the primal spanning tree. -/
abbrev mappedPrimalTree
    (e : G ≃g H) {R : RotationSystem G}
    (C : R.TreeCotreeCertificate) : SimpleGraph W :=
  C.primalTree.map e

/-- Canonical image of the dual spanning tree through the face equivalence. -/
noncomputable abbrev mappedDualTree
    (e : G ≃g H) (R : RotationSystem G)
    (C : R.TreeCotreeCertificate) :
    SimpleGraph (rotationSystemMapCanonical e R).Face :=
  C.dualTree.map (faceEquivCanonical e R)

/-- The mapped primal graph remains a subgraph of the target graph. -/
theorem mappedPrimalTree_le
    (e : G ≃g H) (R : RotationSystem G)
    (C : R.TreeCotreeCertificate) :
    mappedPrimalTree e C ≤ H := by
  unfold mappedPrimalTree
  change
    SimpleGraph.map (⇑e.toEquiv.toEmbedding) C.primalTree ≤ H
  refine
    (SimpleGraph.map_le_iff_le_comap
      e.toEquiv.toEmbedding C.primalTree H).2 ?_
  intro v w hv
  change H.Adj (e v) (e w)
  exact e.map_adj_iff.mpr (C.primalTree_le hv)

/-- Isomorphism preserves the primal tree property. -/
theorem mappedPrimalTree_isTree
    (e : G ≃g H) (R : RotationSystem G)
    (C : R.TreeCotreeCertificate) :
    (mappedPrimalTree e C).IsTree := by
  exact
    (SimpleGraph.Iso.map e.toEquiv C.primalTree).isTree_iff.mp
      C.primalTree_isTree

/-- The face equivalence preserves the dual tree property. -/
theorem mappedDualTree_isTree
    (e : G ≃g H) (R : RotationSystem G)
    (C : R.TreeCotreeCertificate) :
    (mappedDualTree e R C).IsTree := by
  exact
    (SimpleGraph.Iso.map (faceEquivCanonical e R) C.dualTree).isTree_iff.mp
      C.dualTree_isTree

/-- Edge equivalence for the mapped primal tree. -/
noncomputable def mappedPrimalEdgeEquiv
    (e : G ≃g H) (R : RotationSystem G)
    (C : R.TreeCotreeCertificate) :
    C.primalTree.edgeSet ≃ (mappedPrimalTree e C).edgeSet :=
  (SimpleGraph.Iso.map e.toEquiv C.primalTree).mapEdgeSet

/-- Edge equivalence for the mapped dual tree. -/
noncomputable def mappedDualEdgeEquiv
    (e : G ≃g H) (R : RotationSystem G)
    (C : R.TreeCotreeCertificate) :
    C.dualTree.edgeSet ≃ (mappedDualTree e R C).edgeSet :=
  (SimpleGraph.Iso.map (faceEquivCanonical e R) C.dualTree).mapEdgeSet

/-- Canonical transported edge partition. -/
noncomputable def mappedEdgePartition
    (e : G ≃g H) (R : RotationSystem G)
    (C : R.TreeCotreeCertificate) :
    H.edgeSet ≃
      ((mappedPrimalTree e C).edgeSet ⊕
        (mappedDualTree e R C).edgeSet) :=
  e.mapEdgeSet.symm |>.trans
    (C.edgePartition.trans
      (Equiv.sumCongr
        (mappedPrimalEdgeEquiv e R C)
        (mappedDualEdgeEquiv e R C)))

/-- The two incidence calculations required by the transported certificate. -/
structure MappedCertificateCompatibility
    (e : G ≃g H) (R : RotationSystem G)
    (C : R.TreeCotreeCertificate) : Prop where
  primal :
    ∀ (eh : H.edgeSet)
      (t : (mappedPrimalTree e C).edgeSet),
      mappedEdgePartition e R C eh = Sum.inl t →
      (eh : Sym2 W) = (t : Sym2 W)
  dual :
    ∀ (eh : H.edgeSet)
      (t : (mappedDualTree e R C).edgeSet),
      mappedEdgePartition e R C eh = Sum.inr t →
      ∃ d : H.Dart,
        d.edge = (eh : Sym2 W) ∧
        (t : Sym2 (rotationSystemMapCanonical e R).Face) =
          s((rotationSystemMapCanonical e R).faceOfDart d,
            (rotationSystemMapCanonical e R).faceOfDart d.symm)

/-- Construct the complete target certificate. -/
noncomputable def mappedTreeCotreeCertificate
    (e : G ≃g H) (R : RotationSystem G)
    (C : R.TreeCotreeCertificate)
    (h : MappedCertificateCompatibility e R C) :
    (rotationSystemMapCanonical e R).TreeCotreeCertificate where
  primalTree := mappedPrimalTree e C
  primalTree_le := mappedPrimalTree_le e R C
  primalTree_isTree := mappedPrimalTree_isTree e R C
  dualTree := mappedDualTree e R C
  dualTree_isTree := mappedDualTree_isTree e R C
  edgePartition := mappedEdgePartition e R C
  primal_part_preserves_edge := h.primal
  dual_part_is_face_edge := h.dual

/-- Uniform compatibility statement. -/
def MappedCertificateCompatibilityPrinciple : Prop :=
  ∀ {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
      (e : G ≃g H) (R : RotationSystem G)
      (C : R.TreeCotreeCertificate),
    MappedCertificateCompatibility e R C

/-- Compatibility of the transported edge partition gives a tree–cotree certificate. -/


theorem treeCotreeIsoTransport_of_mappedCompatibility
    (hCompat :
      MappedCertificateCompatibilityPrinciple.{u, v}) :
    TreeCotreeIsoTransportExistencePrinciple.{u, v} := by
  intro V W G H e R C
  let R' := rotationSystemMapCanonical e R
  let f : R.Face ≃ R'.Face := faceEquivCanonical e R
  refine ⟨{
    targetRotation := R'
    faceEquiv := f
    targetCertificate := ?_
  }⟩
  exact mappedTreeCotreeCertificate e R C
    (hCompat (e := e) (R := R) C)

@[simp]
theorem dartEquiv_edge (e : G ≃g H) (d : G.Dart) :
    (dartEquiv e d).edge = d.edge.map e := rfl
/-- The canonical mapped partition preserves the underlying primal edge. -/
theorem mappedEdgePartition_primal_compatibility
    (e : G ≃g H) (R : RotationSystem G)
    (C : R.TreeCotreeCertificate) :
    ∀ (eh : H.edgeSet)
      (t : (mappedPrimalTree e C).edgeSet),
      mappedEdgePartition e R C eh = Sum.inl t →
      (eh : Sym2 W) = (t : Sym2 W) := by
  classical
  intro eh t hpart
  let es : G.edgeSet := e.mapEdgeSet.symm eh

  change
    Sum.map
        (⇑(mappedPrimalEdgeEquiv e R C))
        (⇑(mappedDualEdgeEquiv e R C))
        (C.edgePartition es) =
      Sum.inl t at hpart

  cases hs : C.edgePartition es with
  | inl ts =>
      rw [hs] at hpart

      have ht : mappedPrimalEdgeEquiv e R C ts = t :=
        Sum.inl.inj hpart

      have hsource : (es : Sym2 V) = (ts : Sym2 V) :=
        C.primal_part_preserves_edge es ts hs

      calc
        (eh : Sym2 W) =
            (e.mapEdgeSet es : H.edgeSet) := by
              simpa [es] using
                congrArg Subtype.val
                  (e.mapEdgeSet.apply_symm_apply eh).symm
        _ = (es : Sym2 V).map e := rfl
        _ = (ts : Sym2 V).map e :=
          congrArg (fun q : Sym2 V => q.map e) hsource
        _ = (mappedPrimalEdgeEquiv e R C ts :
              (mappedPrimalTree e C).edgeSet) := rfl
        _ = (t : Sym2 W) :=
          congrArg Subtype.val ht

  | inr ts =>
      rw [hs] at hpart
      cases hpart

/-- The canonical mapped partition preserves the incident face pair of a dual
edge. -/
theorem mappedEdgePartition_dual_compatibility
    (e : G ≃g H) (R : RotationSystem G)
    (C : R.TreeCotreeCertificate) :
    ∀ (eh : H.edgeSet)
      (t : (mappedDualTree e R C).edgeSet),
      mappedEdgePartition e R C eh = Sum.inr t →
      ∃ d : H.Dart,
        d.edge = (eh : Sym2 W) ∧
        (t : Sym2 (rotationSystemMapCanonical e R).Face) =
          s((rotationSystemMapCanonical e R).faceOfDart d,
            (rotationSystemMapCanonical e R).faceOfDart d.symm) := by
  classical
  intro eh t hpart
  let es : G.edgeSet := e.mapEdgeSet.symm eh

  change
    Sum.map
        (⇑(mappedPrimalEdgeEquiv e R C))
        (⇑(mappedDualEdgeEquiv e R C))
        (C.edgePartition es) =
      Sum.inr t at hpart

  cases hs : C.edgePartition es with
  | inl ts =>
      rw [hs] at hpart
      cases hpart

  | inr ts =>
      rw [hs] at hpart

      have ht : mappedDualEdgeEquiv e R C ts = t :=
        Sum.inr.inj hpart

      obtain ⟨d, hdedge, hdface⟩ :=
        C.dual_part_is_face_edge es ts hs

      refine ⟨dartEquiv e d, ?_, ?_⟩
      · calc
          (dartEquiv e d).edge =
              d.edge.map e :=
            dartEquiv_edge e d
          _ = (es : Sym2 V).map e :=
            congrArg (fun q : Sym2 V => q.map e) hdedge
          _ = (e.mapEdgeSet es : H.edgeSet) := rfl
          _ = (eh : Sym2 W) := by
            simpa [es] using
              congrArg Subtype.val
                (e.mapEdgeSet.apply_symm_apply eh)

      · calc
          (t : Sym2 (rotationSystemMapCanonical e R).Face) =
              (mappedDualEdgeEquiv e R C ts :
                (mappedDualTree e R C).edgeSet) :=
            (congrArg Subtype.val ht).symm
          _ = (ts : Sym2 R.Face).map
                (faceEquivCanonical e R) := rfl
          _ =
              s(faceEquivCanonical e R (R.faceOfDart d),
                faceEquivCanonical e R (R.faceOfDart d.symm)) := by
            simpa using
              congrArg
                (fun q : Sym2 R.Face =>
                  q.map (faceEquivCanonical e R))
                hdface
          _ =
              s((rotationSystemMapCanonical e R).faceOfDart
                    (dartEquiv e d),
                (rotationSystemMapCanonical e R).faceOfDart
                    (dartEquiv e d).symm) := by
            simp [dartEquiv_symm]

/-- The transported certificate respects the primal edges and dual incidences. -/
theorem mappedCertificateCompatibility :
    MappedCertificateCompatibilityPrinciple := by
  intro V W G H e R C
  exact
    { primal := mappedEdgePartition_primal_compatibility e R C
      dual := mappedEdgePartition_dual_compatibility e R C }

/-- Full tree--cotree transport under graph isomorphism. -/
theorem treeCotreeIsoTransportExistencePrinciple :
    TreeCotreeIsoTransportExistencePrinciple :=
  treeCotreeIsoTransport_of_mappedCompatibility
    mappedCertificateCompatibility

noncomputable def connectedPlaneEmbedding_isolated_iso
    (e : G ≃g H)
    (vertexEquiv : V ≃ PUnit)
    (graph_eq_bot : G = ⊥) :
    ConnectedPlaneEmbedding H := by
  have hGle : G ≤ (⊥ : SimpleGraph V) :=
    le_of_eq graph_eq_bot

  have hH : H = ⊥ := by
    apply le_antisymm
    · intro x y hxy
      have hpre : G.Adj (e.symm x) (e.symm y) :=
        e.symm.toHom.map_rel' hxy

      have hbot :
          (⊥ : SimpleGraph V).Adj (e.symm x) (e.symm y) :=
        hGle hpre

      simp at hbot
    · exact bot_le

  exact .isolated (e.toEquiv.symm.trans vertexEquiv) hH



/-- Equivalence between `PUnit`s living in different universes. -/
def punitUniverseEquiv :
    PUnit.{u + 1} ≃ PUnit.{v + 1} where
  toFun := fun _ => PUnit.unit
  invFun := fun _ => PUnit.unit
  left_inv := by
    intro x
    cases x
    rfl
  right_inv := by
    intro x
    cases x
    rfl


/-- A graph isomorphism restricts to an isomorphism between corresponding
connected-component graphs. -/
noncomputable def connectedComponentToSimpleGraphIso
    (e : G ≃g H) (c : G.ConnectedComponent) :
    c.toSimpleGraph ≃g
      (e.connectedComponentEquiv c).toSimpleGraph where
  toEquiv := c.isoEquivSupp e
  map_rel_iff' := by
    intro x y
    exact e.map_adj_iff


/-- Connected plane embeddings are invariant under graph isomorphism. -/
noncomputable def connectedPlaneEmbeddingIsoTransport
    (e : G ≃g H)
    (P : ConnectedPlaneEmbedding G) :
    ConnectedPlaneEmbedding H := by
  cases P with
  | isolated vertexEquiv graph_eq_bot =>
      exact
        connectedPlaneEmbedding_isolated_iso
          e
          (vertexEquiv.trans punitUniverseEquiv)
          graph_eq_bot

  | cellular R C =>
      let T :=
        Classical.choice
          (treeCotreeIsoTransportExistencePrinciple e R C)
      exact T.toConnectedEmbedding e R C

/-- Global componentwise planarity transports along a graph isomorphism. -/

theorem isConnectedPlanar_iso_iff
    (e : G ≃g H) :
    IsConnectedPlanar G ↔ IsConnectedPlanar H := by
  constructor
  · rintro ⟨P⟩
    exact ⟨connectedPlaneEmbeddingIsoTransport e P⟩
  · rintro ⟨P⟩
    exact ⟨connectedPlaneEmbeddingIsoTransport e.symm P⟩

end PlaneIsoTransport

end GraphFormalization


/-!
## Edge deletion and the Euler bound

Reduce finite-subgraph closure to deletion of one edge. For the path obstruction,
compare the Euler equation of a plane embedding with the bound forced by alternating
paths.
-/

namespace GraphFormalization

universe u v

open SimpleGraph

namespace FiveColor

variable {V : Type u} {G : SimpleGraph V}

/-- A connected plane embedding always has a preconnected underlying graph. -/
theorem connectedPlaneEmbedding_preconnected_fc
    {V : Type u} {G : SimpleGraph V}
    (P : ConnectedPlaneEmbedding G) :
    G.Preconnected := by
  cases P with
  | isolated vertexEquiv graph_eq_bot =>
      subst G
      intro x y
      have hxy : x = y := by
        apply vertexEquiv.injective
        exact Subsingleton.elim _ _
      subst y
      exact SimpleGraph.Reachable.refl x
  | cellular R T =>
      exact T.primalTree_isTree.preconnected.mono T.primalTree_le

/-- Each component graph of a preconnected graph is isomorphic to the original graph. -/
noncomputable def connectedComponentIsoOfPreconnectedFC
    {V : Type u} {G : SimpleGraph V}
    (hconn : G.Preconnected)
    (c : G.ConnectedComponent) :
    c.toSimpleGraph ≃g G := by
  letI : Subsingleton G.ConnectedComponent :=
    hconn.subsingleton_connectedComponent
  exact
    { toEquiv :=
        { toFun := fun x => x.1
          invFun := fun x => ⟨x, Subsingleton.elim _ _⟩
          left_inv := by
            intro x
            exact Subtype.ext rfl
          right_inv := by
            intro x
            rfl }
      map_rel_iff' := by
        intro x y
        rfl }

/--
Compatibility name retained for the existing five-colour development.

The componentwise predicate is `GraphFormalization.IsPlanar`. Keeping
this abbreviation makes the naming change definitionally transparent and
avoids rewriting the established internal proof chain.
-/
abbrev ComponentwisePlane {V : Type u} (G : SimpleGraph V) : Prop :=
  _root_.GraphFormalization.IsPlanar G

@[simp]
theorem componentwisePlane_iff_isPlanar
    {V : Type u} {G : SimpleGraph V} :
    ComponentwisePlane G ↔ _root_.GraphFormalization.IsPlanar G :=
  Iff.rfl

/-- A connected plane embedding supplies the componentwise predicate. -/
theorem componentwisePlane_of_connectedPlaneEmbedding
    {V : Type u} {G : SimpleGraph V}
    (P : ConnectedPlaneEmbedding G) :
    ComponentwisePlane G := by
  intro c
  let e : c.toSimpleGraph ≃g G :=
    connectedComponentIsoOfPreconnectedFC
      (connectedPlaneEmbedding_preconnected_fc P) c
  exact
    ⟨PlaneIsoTransport.connectedPlaneEmbeddingIsoTransport
      e.symm P⟩

/-- Componentwise plane embeddings transport along a graph isomorphism. -/
theorem componentwisePlane_iso_iff
    {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    ComponentwisePlane G ↔ ComponentwisePlane H := by
  constructor
  · intro hG cH
    exact
      (PlaneIsoTransport.isConnectedPlanar_iso_iff
        (PlaneIsoTransport.connectedComponentToSimpleGraphIso e.symm cH)).mpr
        (hG (e.symm.connectedComponentEquiv cH))
  · intro hH cG
    exact
      (PlaneIsoTransport.isConnectedPlanar_iso_iff
        (PlaneIsoTransport.connectedComponentToSimpleGraphIso e cG)).mpr
        (hH (e.connectedComponentEquiv cG))

/-- Componentwise planarity is preserved under finite subgraph embeddings. -/
def FiniteSubgraphComponentwisePrinciple : Prop :=
  ∀ {V W : Type u}
      [Fintype V] [DecidableEq V]
      [Fintype W] [DecidableEq W]
      (G : SimpleGraph V) [DecidableRel G.Adj]
      (H : SimpleGraph W) [DecidableRel H.Adj]
      (f : W ↪ V),
    (∀ {x y : W}, H.Adj x y → G.Adj (f x) (f y)) →
      ComponentwisePlane G → ComponentwisePlane H

namespace FiveColorFiniteSubgraph
/-- Deleting one unordered pair preserves componentwise planarity. A pair outside the
edge set leaves the graph unchanged. -/
def SingleEdgeDeletionComponentwisePrinciple : Prop :=
  ∀ {V : Type u}
      [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj]
      (e : Sym2 V),
    ComponentwisePlane G →
      ComponentwisePlane (G.deleteEdges ({e} : Set (Sym2 V)))

/-- Finite deletion phrased for a finite set of unordered pairs. -/
def FinsetEdgeDeletionComponentwisePrinciple : Prop :=
  ∀ {V : Type u}
      [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj]
      (s : Finset (Sym2 V)),
    ComponentwisePlane G →
      ComponentwisePlane (G.deleteEdges (s : Set (Sym2 V)))

/-- Spanning-subgraph closure on a fixed finite vertex type. -/
def FixedVertexSubgraphComponentwisePrinciple : Prop :=
  ∀ {V : Type u}
      [Fintype V] [DecidableEq V]
      (G H : SimpleGraph V)
      [DecidableRel G.Adj] [DecidableRel H.Adj],
    H ≤ G → ComponentwisePlane G → ComponentwisePlane H

/-! ### Set-level identities for iterated deletion -/

@[simp]
theorem deleteEdges_empty_eq
    {V : Type u} (G : SimpleGraph V) :
    G.deleteEdges (∅ : Set (Sym2 V)) = G := by
  simp

/-- Deleting a singleton after deleting `s` is the same as deleting the union.
The orientation of the equality is chosen for finite-set induction below. -/
theorem deleteEdges_singleton_after
    {V : Type u}
    (G : SimpleGraph V)
    (s : Set (Sym2 V))
    (e : Sym2 V) :
    (G.deleteEdges s).deleteEdges ({e} : Set (Sym2 V)) =
      G.deleteEdges (insert e s) := by
  rw [SimpleGraph.deleteEdges_deleteEdges]
  congr 1
  ext q
  simp

/-- The same identity in the opposite order. -/
theorem deleteEdges_after_singleton
    {V : Type u}
    (G : SimpleGraph V)
    (s : Set (Sym2 V))
    (e : Sym2 V) :
    (G.deleteEdges ({e} : Set (Sym2 V))).deleteEdges s =
      G.deleteEdges (insert e s) := by
  rw [SimpleGraph.deleteEdges_deleteEdges]
  congr 1


/-- Coercing a finite insertion to a set produces set insertion. -/
@[simp]
theorem coe_finset_insert_edge
    {V : Type u} [DecidableEq (Sym2 V)]
    (e : Sym2 V)
    (s : Finset (Sym2 V)) :
    (((insert e s : Finset (Sym2 V)) : Set (Sym2 V))) =
      Set.insert e (s : Set (Sym2 V)) := by
  classical
  ext q
  simp
  exact Iff.symm (Eq.to_iff rfl)

/-- Coercing the empty finite edge set produces the empty set. -/
@[simp]
theorem coe_finset_empty_edge
    {V : Type u} :
    (((∅ : Finset (Sym2 V)) : Set (Sym2 V))) = ∅ := by
  ext q
  simp

/-! ### One-edge deletion implies finite deletion -/

/-- The mathlib `Finset.induction` reduction from one deleted pair to an
arbitrary finite set of deleted pairs. -/
theorem finsetEdgeDeletionPlanarity_of_singleEdge
    (hSingle : SingleEdgeDeletionComponentwisePrinciple.{u}) :
    FinsetEdgeDeletionComponentwisePrinciple.{u} := by
  intro V _ _ G _ s hG
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using hG
  | @insert e s he ih =>
      have hPrev :
          ComponentwisePlane (G.deleteEdges (s : Set (Sym2 V))) :=
        ih
      have hStep :
          ComponentwisePlane
            ((G.deleteEdges (s : Set (Sym2 V))).deleteEdges
              ({e} : Set (Sym2 V))) :=
        hSingle
          (V := V)
          (G.deleteEdges (s : Set (Sym2 V)))
          e
          hPrev
      simpa [deleteEdges_singleton_after] using hStep

/-- A convenient direct theorem form of the preceding principle. -/
theorem componentwisePlane_deleteEdges_finset
    (hSingle : SingleEdgeDeletionComponentwisePrinciple.{u})
    {V : Type u}
    [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Finset (Sym2 V))
    (hG : ComponentwisePlane G) :
    ComponentwisePlane (G.deleteEdges (s : Set (Sym2 V))) := by
  exact
    finsetEdgeDeletionPlanarity_of_singleEdge.{u} hSingle G s hG

/-- Deleting a subset of a finite deletion set also preserves planarity. -/
theorem componentwisePlane_deleteEdges_finset_subset
    (hSingle : SingleEdgeDeletionComponentwisePrinciple.{u})
    {V : Type u}
    [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {s t : Finset (Sym2 V)}
    (_hst : s ⊆ t)
    (hG : ComponentwisePlane G) :
    ComponentwisePlane (G.deleteEdges (s : Set (Sym2 V))) :=
      componentwisePlane_deleteEdges_finset hSingle G s hG

/-! ### Recovering an arbitrary spanning subgraph by deleting missing edges -/

/-- The finite set of edges of `G` which are absent from `H`. -/
def missingEdgeFinset
    {V : Type u}
    [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    Finset (Sym2 V) :=
  G.edgeFinset \ H.edgeFinset

@[simp]
theorem mem_missingEdgeFinset
    {V : Type u}
    [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : Sym2 V) :
    e ∈ missingEdgeFinset G H ↔
      e ∈ G.edgeSet ∧ e ∉ H.edgeSet := by
  simp [missingEdgeFinset]

/-- The set coercion of `missingEdgeFinset` is the edge-set difference. -/
theorem coe_missingEdgeFinset
    {V : Type u}
    [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    ((missingEdgeFinset G H : Finset (Sym2 V)) : Set (Sym2 V)) =
      G.edgeSet \ H.edgeSet := by
  ext e
  simp [missingEdgeFinset]

/-- A spanning subgraph is obtained by deleting exactly the edges missing from
it.  The graph equality itself is the standard mathlib theorem
`deleteEdges_sdiff_eq_of_le`. -/
theorem delete_missingEdgeFinset_eq
    {V : Type u}
    [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hHG : H ≤ G) :
    G.deleteEdges
        ((missingEdgeFinset G H : Finset (Sym2 V)) : Set (Sym2 V)) =
      H := by
  rw [coe_missingEdgeFinset]
  exact SimpleGraph.deleteEdges_sdiff_eq_of_le hHG

/-- One-edge deletion therefore gives every fixed-vertex subgraph closure. -/
theorem fixedVertexSubgraphPlanarity_of_singleEdge
    (hSingle : SingleEdgeDeletionComponentwisePrinciple.{u}) :
    FixedVertexSubgraphComponentwisePrinciple.{u} := by
  intro V _ _ G H _ _ hHG hG
  classical
  let s : Finset (Sym2 V) := missingEdgeFinset G H
  have hDeleted :
      ComponentwisePlane (G.deleteEdges (s : Set (Sym2 V))) :=
    componentwisePlane_deleteEdges_finset hSingle G s hG
  have hEq :
      G.deleteEdges (s : Set (Sym2 V)) = H := by
    simpa [s] using delete_missingEdgeFinset_eq G H hHG
  simpa [hEq] using hDeleted

/-- Direct theorem form for a spanning subgraph on the same vertices. -/
theorem componentwisePlane_of_le_of_singleEdgeDeletion
    (hSingle : SingleEdgeDeletionComponentwisePrinciple.{u})
    {V : Type u}
    [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hHG : H ≤ G)
    (hG : ComponentwisePlane G) :
    ComponentwisePlane H := fixedVertexSubgraphPlanarity_of_singleEdge.{u} hSingle G H hHG hG

/-!
### Reachability in a disjoint graph sum

A walk starting in either summand stays in that summand.
-/

/-- The left inclusion as a graph homomorphism. -/
def sumInlHomFC
    {V : Type u} {W : Type v}
    (G : SimpleGraph V) (H : SimpleGraph W) :
    G →g (G ⊕g H) where
  toFun := Sum.inl
  map_rel' := by
    intro a b hab
    simpa using hab

/-- The canonical right inclusion as a graph homomorphism. -/
def sumInrHomFC
    {V : Type u} {W : Type v}
    (G : SimpleGraph V) (H : SimpleGraph W) :
    H →g (G ⊕g H) where
  toFun := Sum.inr
  map_rel' := by
    intro a b hab
    simpa using hab

/-- The side of a vertex in a disjoint graph sum. -/
def sumSideFC {V : Type u} {W : Type v} : V ⊕ W → Bool
  | Sum.inl _ => false
  | Sum.inr _ => true

/-- Every edge in a disjoint sum stays on one side. -/
theorem sumSideFC_eq_of_adj
    {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W}
    {a b : V ⊕ W}
    (hab : (G ⊕g H).Adj a b) :
    sumSideFC a = sumSideFC b := by
  cases a with
  | inl a =>
      cases b with
      | inl b => rfl
      | inr b => simp at hab
  | inr a =>
      cases b with
      | inl b => simp at hab
      | inr b => rfl

/-- The side is constant along a walk in a disjoint sum. -/
theorem sumSideFC_eq_of_walk
    {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W}
    {a b : V ⊕ W}
    (p : (G ⊕g H).Walk a b) :
    sumSideFC a = sumSideFC b := by
  induction p with
  | nil => rfl
  | cons hab p ih =>
      exact (sumSideFC_eq_of_adj hab).trans ih

/-- A walk in a graph sum starting on the left cannot end on the right. -/
theorem not_reachable_sum_inl_inr'
    {V : Type u} {W : Type v}
    (G : SimpleGraph V) (H : SimpleGraph W)
    (x : V) (y : W) :
    ¬ (G ⊕g H).Reachable (Sum.inl x) (Sum.inr y) := by
  intro h
  rcases h with ⟨p⟩
  have hs := sumSideFC_eq_of_walk (G := G) (H := H) p
  simp [sumSideFC] at hs

/-- The symmetric cross-side non-reachability statement. -/
theorem not_reachable_sum_inr_inl'
    {V : Type u} {W : Type v}
    (G : SimpleGraph V) (H : SimpleGraph W)
    (x : W) (y : V) :
    ¬ (G ⊕g H).Reachable (Sum.inr x) (Sum.inl y) := by
  intro h
  exact not_reachable_sum_inl_inr' G H y x h.symm

/-- Mapping a left-side reachable pair into the graph sum. -/
theorem reachable_sum_inl_of_reachable
    {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W}
    {x y : V}
    (hxy : G.Reachable x y) :
    (G ⊕g H).Reachable (Sum.inl x) (Sum.inl y) := hxy.map (sumInlHomFC G H)

/-- Mapping a right-side reachable pair into the graph sum. -/
theorem reachable_sum_inr_of_reachable
    {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W}
    {x y : W}
    (hxy : H.Reachable x y) :
    (G ⊕g H).Reachable (Sum.inr x) (Sum.inr y) := hxy.map (sumInrHomFC G H)

/-- A sum-walk whose initial vertex is on the left can be reflected to a
reachable pair in the left summand.  The source index is kept general during
induction, avoiding dependent-elimination failures at `Sum.inl x`. -/
theorem reachableFromLeftOfWalkFC
    {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W}
    {a b : V ⊕ W}
    (p : (G ⊕g H).Walk a b) :
    ∀ {x : V}, a = Sum.inl x →
      ∃ y : V, b = Sum.inl y ∧ G.Reachable x y := by
  induction p with
  | nil =>
      intro x hax
      exact ⟨x, hax, SimpleGraph.Reachable.refl x⟩
  | @cons a b c hab p ih =>
      intro x hax
      subst a
      cases hb : b with
      | inl z =>
          have hxz : G.Adj x z := by
            simpa [hb] using hab
          obtain ⟨y, hcy, hzy⟩ := ih (x := z) hb
          exact ⟨y, hcy, hxz.reachable.trans hzy⟩
      | inr z =>
          have hfalse : False := by
            simp [hb] at hab
          exact hfalse.elim

/-- Right-side analogue of `reachableFromLeftOfWalkFC`. -/
theorem reachableFromRightOfWalkFC
    {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W}
    {a b : V ⊕ W}
    (p : (G ⊕g H).Walk a b) :
    ∀ {x : W}, a = Sum.inr x →
      ∃ y : W, b = Sum.inr y ∧ H.Reachable x y := by
  induction p with
  | nil =>
      intro x hax
      exact ⟨x, hax, SimpleGraph.Reachable.refl x⟩
  | @cons a b c hab p ih =>
      intro x hax
      subst a
      cases hb : b with
      | inl z =>
          have hfalse : False := by
            simp [hb] at hab
          exact hfalse.elim
      | inr z =>
          have hxz : H.Adj x z := by
            simpa [hb] using hab
          obtain ⟨y, hcy, hzy⟩ := ih (x := z) hb
          exact ⟨y, hcy, hxz.reachable.trans hzy⟩

/-- Reflect a left-to-left reachable pair back to the left graph. -/
theorem reachable_left_of_reachable_sum_inl
    {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W}
    {x y : V}
    (hxy : (G ⊕g H).Reachable (Sum.inl x) (Sum.inl y)) :
    G.Reachable x y := by
  rcases hxy with ⟨p⟩
  obtain ⟨z, hyz, hxz⟩ :=
    reachableFromLeftOfWalkFC (G := G) (H := H) p (x := x) rfl
  have h : y = z := Sum.inl.inj hyz
  simpa [h] using hxz

/-- Reflect a right-to-right reachable pair back to the right graph. -/
theorem reachable_right_of_reachable_sum_inr
    {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W}
    {x y : W}
    (hxy : (G ⊕g H).Reachable (Sum.inr x) (Sum.inr y)) :
    H.Reachable x y := by
  rcases hxy with ⟨p⟩
  obtain ⟨z, hyz, hxz⟩ :=
    reachableFromRightOfWalkFC (G := G) (H := H) p (x := x) rfl
  have h : y = z := Sum.inr.inj hyz
  simpa [h] using hxz

/-- Characterization of left-side reachability in a graph sum. -/
theorem reachable_sum_inl_iff
    {V : Type u} {W : Type v}
    (G : SimpleGraph V) (H : SimpleGraph W)
    (x y : V) :
    (G ⊕g H).Reachable (Sum.inl x) (Sum.inl y) ↔
      G.Reachable x y := by
  constructor
  · exact reachable_left_of_reachable_sum_inl
  · exact reachable_sum_inl_of_reachable

/-- Characterization of right-side reachability in a graph sum. -/
theorem reachable_sum_inr_iff
    {V : Type u} {W : Type v}
    (G : SimpleGraph V) (H : SimpleGraph W)
    (x y : W) :
    (G ⊕g H).Reachable (Sum.inr x) (Sum.inr y) ↔
      H.Reachable x y := by
  constructor
  · exact reachable_right_of_reachable_sum_inr
  · exact reachable_sum_inr_of_reachable

/-! ### Components on the left side of a graph sum -/

/-- The component of a left vertex in `G ⊕g H`. -/
def leftSumComponent
    {V : Type u} {W : Type v}
    (G : SimpleGraph V) (H : SimpleGraph W)
    (x : V) :
    (G ⊕g H).ConnectedComponent :=
  (G ⊕g H).connectedComponentMk (Sum.inl x)

/-- The component of a right vertex in `G ⊕g H`. -/
def rightSumComponent
    {V : Type u} {W : Type v}
    (G : SimpleGraph V) (H : SimpleGraph W)
    (x : W) :
    (G ⊕g H).ConnectedComponent :=
  (G ⊕g H).connectedComponentMk (Sum.inr x)

/-- Membership of a left vertex in a left sum component. -/
theorem mem_leftSumComponent_iff
    {V : Type u} {W : Type v}
    (G : SimpleGraph V) (H : SimpleGraph W)
    (x y : V) :
    Sum.inl y ∈ (leftSumComponent G H x).supp ↔
      y ∈ (G.connectedComponentMk x).supp := by
  simp only [
    leftSumComponent,
    SimpleGraph.ConnectedComponent.mem_supp_iff,
    SimpleGraph.ConnectedComponent.eq
  ]
  exact reachable_sum_inl_iff G H y x

/-- No right vertex lies in a left sum component. -/
theorem not_mem_leftSumComponent_inr
    {V : Type u} {W : Type v}
    (G : SimpleGraph V) (H : SimpleGraph W)
    (x : V) (y : W) :
    Sum.inr y ∉ (leftSumComponent G H x).supp := by
  intro hy
  have hreach :
      (G ⊕g H).Reachable (Sum.inr y) (Sum.inl x) := by
    exact
      SimpleGraph.ConnectedComponent.exact
        (by
          simpa [leftSumComponent] using
            (SimpleGraph.ConnectedComponent.mem_supp_iff
              (leftSumComponent G H x) (Sum.inr y)).mp hy)
  exact not_reachable_sum_inr_inl' G H y x hreach

/-- Membership of a right vertex in a right sum component. -/
theorem mem_rightSumComponent_iff
    {V : Type u} {W : Type v}
    (G : SimpleGraph V) (H : SimpleGraph W)
    (x y : W) :
    Sum.inr y ∈ (rightSumComponent G H x).supp ↔
      y ∈ (H.connectedComponentMk x).supp := by
  simp only [
    rightSumComponent,
    SimpleGraph.ConnectedComponent.mem_supp_iff,
    SimpleGraph.ConnectedComponent.eq
  ]
  exact reachable_sum_inr_iff G H y x

/-- No left vertex lies in a right sum component. -/
theorem not_mem_rightSumComponent_inl
    {V : Type u} {W : Type v}
    (G : SimpleGraph V) (H : SimpleGraph W)
    (x : W) (y : V) :
    Sum.inl y ∉ (rightSumComponent G H x).supp := by
  intro hy
  have hreach :
      (G ⊕g H).Reachable (Sum.inl y) (Sum.inr x) := by
    exact
      SimpleGraph.ConnectedComponent.exact
        (by
          simpa [rightSumComponent] using
            (SimpleGraph.ConnectedComponent.mem_supp_iff
              (rightSumComponent G H x) (Sum.inl y)).mp hy)
  exact not_reachable_sum_inl_inr' G H y x hreach

/-- Vertex equivalence between a component of `G` and the corresponding left
component of `G ⊕g H`.  It is built from bijectivity rather than an explicit
dependent inverse, so the inverse laws do not depend on reduction of `Eq.ndrec`. -/
noncomputable def leftComponentVertexEquiv
    {V : Type u} {W : Type v}
    (G : SimpleGraph V) (H : SimpleGraph W)
    (x : V) :
    (G.connectedComponentMk x).supp ≃
      (leftSumComponent G H x).supp := by
  let f : (G.connectedComponentMk x).supp →
      (leftSumComponent G H x).supp :=
    fun y =>
      ⟨Sum.inl y.1,
        (mem_leftSumComponent_iff G H x y.1).2 y.2⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b hab
    apply Subtype.ext
    have hval : Sum.inl a.1 = Sum.inl b.1 :=
      congrArg
        (fun t : (leftSumComponent G H x).supp => (t : V ⊕ W))
        hab
    exact Sum.inl.inj hval
  · intro y
    cases hy : y.1 with
    | inl z =>
        let z' : (G.connectedComponentMk x).supp :=
          ⟨z,
            (mem_leftSumComponent_iff G H x z).1
              (by simpa [hy] using y.2)⟩
        refine ⟨z', ?_⟩
        apply Subtype.ext
        dsimp [f, z']
        exact hy.symm
    | inr z =>
        exact False.elim
          (not_mem_leftSumComponent_inr G H x z
            (by simpa [hy] using y.2))

/-- Vertex equivalence for a right component. -/
noncomputable def rightComponentVertexEquiv
    {V : Type u} {W : Type v}
    (G : SimpleGraph V) (H : SimpleGraph W)
    (x : W) :
    (H.connectedComponentMk x).supp ≃
      (rightSumComponent G H x).supp := by
  let f : (H.connectedComponentMk x).supp →
      (rightSumComponent G H x).supp :=
    fun y =>
      ⟨Sum.inr y.1,
        (mem_rightSumComponent_iff G H x y.1).2 y.2⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b hab
    apply Subtype.ext
    have hval : Sum.inr a.1 = Sum.inr b.1 :=
      congrArg
        (fun t : (rightSumComponent G H x).supp => (t : V ⊕ W))
        hab
    exact Sum.inr.inj hval
  · intro y
    cases hy : y.1 with
    | inl z =>
        exact False.elim
          (not_mem_rightSumComponent_inl G H x z
            (by simpa [hy] using y.2))
    | inr z =>
        let z' : (H.connectedComponentMk x).supp :=
          ⟨z,
            (mem_rightSumComponent_iff G H x z).1
              (by simpa [hy] using y.2)⟩
        refine ⟨z', ?_⟩
        apply Subtype.ext
        dsimp [f, z']
        exact hy.symm

/-- Graph isomorphism between a component of `G` and its left image in the
sum. -/
noncomputable def leftComponentGraphIso
    {V : Type u} {W : Type v}
    (G : SimpleGraph V) (H : SimpleGraph W)
    (x : V) :
    (G.connectedComponentMk x).toSimpleGraph ≃g
      (leftSumComponent G H x).toSimpleGraph where
  toEquiv := leftComponentVertexEquiv G H x
  map_rel_iff' := by
    intro a b
    change
      (G ⊕g H).Adj (Sum.inl a.1) (Sum.inl b.1) ↔
        G.Adj a.1 b.1
    simp

/-- Graph isomorphism between a component of `H` and its right image in the
sum. -/
noncomputable def rightComponentGraphIso
    {V : Type u} {W : Type v}
    (G : SimpleGraph V) (H : SimpleGraph W)
    (x : W) :
    (H.connectedComponentMk x).toSimpleGraph ≃g
      (rightSumComponent G H x).toSimpleGraph where
  toEquiv := rightComponentVertexEquiv G H x
  map_rel_iff' := by
    intro a b
    change
      (G ⊕g H).Adj (Sum.inr a.1) (Sum.inr b.1) ↔
        H.Adj a.1 b.1
    simp

/-! ### Removing an entire isolated summand -/

/-- If a disjoint graph sum is planar, then its left summand is planar. -/
theorem componentwisePlane_of_sum_left
    {V : Type u} {W : Type v}
    (G : SimpleGraph V) (H : SimpleGraph W)
    (hSum : ComponentwisePlane (G ⊕g H)) :
    ComponentwisePlane G := by
  intro c
  refine SimpleGraph.ConnectedComponent.ind ?_ c
  intro x
  have hTarget :
      IsConnectedPlanar
        (leftSumComponent G H x).toSimpleGraph :=
    hSum (leftSumComponent G H x)
  exact
    (PlaneIsoTransport.isConnectedPlanar_iso_iff
      (FiveColorFiniteSubgraph.leftComponentGraphIso G H x)).mpr hTarget

/-- If a graph sum is planar, then its right summand is planar. -/
theorem componentwisePlane_of_sum_right
    {V : Type u} {W : Type v}
    (G : SimpleGraph V) (H : SimpleGraph W)
    (hSum : ComponentwisePlane (G ⊕g H)) :
    ComponentwisePlane H := by
  intro c
  refine SimpleGraph.ConnectedComponent.ind ?_ c
  intro x
  have hTarget :
      IsConnectedPlanar
        (rightSumComponent G H x).toSimpleGraph :=
    hSum (rightSumComponent G H x)
  exact
    (PlaneIsoTransport.isConnectedPlanar_iso_iff
      (rightComponentGraphIso G H x)).mpr hTarget

/-- Removing a summand of isolated vertices preserves planarity. -/
theorem componentwisePlane_of_sum_empty_right
    {V : Type u} {W : Type v}
    (G : SimpleGraph V)
    (hSum : ComponentwisePlane (G ⊕g (⊥ : SimpleGraph W))) :
    ComponentwisePlane G := componentwisePlane_of_sum_left G (⊥ : SimpleGraph W) hSum

/-!
### Completing a vertex embedding to an equivalence

For an embedding `f : W ↪ V`, the codomain is the disjoint union of its range and its
complement.  The graph `H.map f` is therefore isomorphic to `H` plus an empty graph
on the complement.
-/

/-- Vertices outside the range of an embedding. -/
abbrev EmbeddingComplement
    {V : Type u} {W : Type v}
    (f : W ↪ V) :=
  {x : V // x ∉ Set.range f}

/-- The domain is equivalent to the range subtype of an embedding. -/
noncomputable def embeddingRangeEquiv
    {V : Type u} {W : Type v}
    (f : W ↪ V) :
    W ≃ Set.range f :=
  Equiv.ofInjective f f.injective

@[simp]
theorem embeddingRangeEquiv_coe
    {V : Type u} {W : Type v}
    (f : W ↪ V) (x : W) :
    ((embeddingRangeEquiv f x : Set.range f) : V) = f x := rfl
/-- Complete `f` to an equivalence by placing all unused codomain vertices in
the right summand. -/
noncomputable def embeddingCompletionEquiv
    {V : Type u} {W : Type v}
    (f : W ↪ V) :
    W ⊕ EmbeddingComplement f ≃ V := by
  classical
  exact
    (embeddingRangeEquiv f).sumCongr
        (Equiv.refl (EmbeddingComplement f)) |>.trans
      (Equiv.sumCompl (fun x : V => x ∈ Set.range f))

@[simp]
theorem embeddingCompletionEquiv_inl
    {V : Type u} {W : Type v}
    (f : W ↪ V) (x : W) :
    embeddingCompletionEquiv f (Sum.inl x) = f x := rfl
@[simp]
theorem embeddingCompletionEquiv_inr
    {V : Type u} {W : Type v}
    (f : W ↪ V) (x : EmbeddingComplement f) :
    embeddingCompletionEquiv f (Sum.inr x) = x.1 := rfl
/-- Distinct sides of the completed embedding have distinct images. -/
theorem embeddingCompletionEquiv_inl_ne_inr
    {V : Type u} {W : Type v}
    (f : W ↪ V)
    (x : W) (y : EmbeddingComplement f) :
    f x ≠ y.1 := by
  intro h
  apply y.2
  exact ⟨x, h⟩

/-- Under the completed equivalence, `H` plus isolated complement vertices is
exactly the mapped graph `H.map f`. -/
noncomputable def sumEmptyIsoMap
    {V : Type u} {W : Type v}
    (H : SimpleGraph W)
    (f : W ↪ V) :
    H ⊕g (⊥ : SimpleGraph (EmbeddingComplement f)) ≃g
      SimpleGraph.map f H where
  toEquiv := embeddingCompletionEquiv f
  map_rel_iff' := by
    intro a b
    cases a with
    | inl a =>
        cases b with
        | inl b =>
            simp
        | inr b =>
            constructor
            · intro hab
              have hab' :
                  (SimpleGraph.map (⇑f) H).Adj (f a) b.1 := by
                simpa only [
                  embeddingCompletionEquiv_inl,
                  embeddingCompletionEquiv_inr
                ] using hab
              rw [SimpleGraph.map_adj] at hab'
              rcases hab' with ⟨x, y, hxy, hx, hy⟩
              exact False.elim (b.2 ⟨y, hy⟩)
            · intro hab
              exact (by simp at hab : False).elim
    | inr a =>
        cases b with
        | inl b =>
            constructor
            · intro hab
              have hab' :
                  (SimpleGraph.map (⇑f) H).Adj a.1 (f b) := by
                simpa only [
                  embeddingCompletionEquiv_inl,
                  embeddingCompletionEquiv_inr
                ] using hab
              rw [SimpleGraph.map_adj] at hab'
              rcases hab' with ⟨x, y, hxy, hx, hy⟩
              exact False.elim (a.2 ⟨x, hx⟩)
            · intro hab
              exact (by simp at hab : False).elim
        | inr b =>
            constructor
            · intro hab
              have hab' :
                  (SimpleGraph.map (⇑f) H).Adj a.1 b.1 := by
                simpa only [embeddingCompletionEquiv_inr] using hab
              rw [SimpleGraph.map_adj] at hab'
              rcases hab' with ⟨x, y, hxy, hx, hy⟩
              exact False.elim (a.2 ⟨x, hx⟩)
            · intro hab
              exact (by simp at hab : False).elim

/-! ### Mapping the desired subgraph into the host vertex type -/

/-- The mapped graph of an adjacency-preserving embedding is a spanning
subgraph of the host. -/
theorem map_le_host_of_maps_adj
    {V : Type u} {W : Type v}
    (G : SimpleGraph V)
    (H : SimpleGraph W)
    (f : W ↪ V)
    (hAdj : ∀ {x y : W}, H.Adj x y → G.Adj (f x) (f y)) :
    SimpleGraph.map f H ≤ G := by
  refine (SimpleGraph.map_le_iff_le_comap f H G).2 ?_
  intro x y hxy
  exact hAdj hxy

/-- If the mapped graph is planar, then the original graph is planar; all
extra vertices in the mapped codomain are isolated and are removed through the
sum-component theorem above. -/
theorem componentwisePlane_of_map_embedding
    {V : Type u} {W : Type v}
    [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (f : W ↪ V)
    (hMap : ComponentwisePlane (SimpleGraph.map f H)) :
    ComponentwisePlane H := by
  classical
  have hSum :
      ComponentwisePlane
        (H ⊕g (⊥ : SimpleGraph (EmbeddingComplement f))) :=
    (componentwisePlane_iso_iff
      (sumEmptyIsoMap H f)).mpr hMap
  exact componentwisePlane_of_sum_empty_right H hSum

/-! ### Finite-subgraph closure -/

/-- Fixed-vertex subgraph closure implies the full finite embedded-subgraph
closure.  This theorem contains all vertex-type bookkeeping required by the
original `FiniteSubgraphComponentwisePrinciple`. -/
theorem finiteSubgraphPlanarity_of_fixedVertex
    (hFixed : FixedVertexSubgraphComponentwisePrinciple.{u}) :
    FiniteSubgraphComponentwisePrinciple.{u} := by
  intro V W _ _ _ _ G _ H _ f hAdj hG
  classical

  let K : SimpleGraph V := SimpleGraph.map f H

  have hKG : K ≤ G := by
    dsimp [K]
    exact map_le_host_of_maps_adj G H f hAdj

  have hKPlanar : ComponentwisePlane K :=
    hFixed (V := V) G K hKG hG

  exact componentwisePlane_of_map_embedding H f hKPlanar

/-- Deleting one edge at a time and transporting along graph isomorphisms gives
componentwise planarity for finite subgraphs. -/
theorem finiteSubgraphComponentwisePrinciple_of_singleEdgeDeletion
    (hSingle : SingleEdgeDeletionComponentwisePrinciple.{u}) :
    FiniteSubgraphComponentwisePrinciple.{u} := by
  apply finiteSubgraphPlanarity_of_fixedVertex.{u}
  exact fixedVertexSubgraphPlanarity_of_singleEdge.{u} hSingle

/-- Planarity after edge deletion suffices for the subgraph step of the five-color
induction. -/
theorem finiteEmbeddedSubgraphComponentEmbedding_of_singleEdgeDeletion
    (hSingle : SingleEdgeDeletionComponentwisePrinciple.{u}) :
    FiniteEmbeddedSubgraphComponentEmbeddingPrinciple.{u} := by
  intro W Z instFW instDW instFZ instDZ H instH K instK P f hAdj c
  have hHost : ComponentwisePlane H :=
    componentwisePlane_of_connectedPlaneEmbedding P
  have hSub : FiniteSubgraphComponentwisePrinciple.{u} :=
    finiteSubgraphComponentwisePrinciple_of_singleEdgeDeletion.{u} hSingle
  exact hSub (V := W) (W := Z) H K f hAdj hHost c

end FiveColorFiniteSubgraph

/-- A connected rotation system with the specified alternating paths has nonpositive
Euler characteristic. -/
def AlternatingPathEulerCharacteristicNonpositivePrinciple : Prop :=
  ∀ {W : Type u}
      [Fintype W] [DecidableEq W]
      {H : SimpleGraph W} [DecidableRel H.Adj]
      (R : RotationSystem H)
      (x : W) (hdeg : H.degree x = 5)
      (C : (deleteVertexGraph H x).Coloring (Fin 5))
      (hno : NoFreeFiveColorAt C),
    H.Preconnected →
    CyclicFiveNeighbors.AlternatingKempePathPair
        (cyclicFiveNeighborsOfDegreeEqFive R x hdeg)
        C hno (by omega) →
      Fintype.card W + R.faceCard ≤ H.edgeFinset.card

/-- The numerical Euler-characteristic theorem excludes alternating paths in
any tree--cotree sphere certificate. -/
theorem treeCotreeAlternatingPathExclusion_of_eulerCharacteristic
    (hEulerPath :
      AlternatingPathEulerCharacteristicNonpositivePrinciple.{u}) :
    TreeCotreeAlternatingPathExclusionPrinciple.{u} := by
  intro W instFW instDW H instH R T x hdeg C hno hp
  have hconn : H.Preconnected :=
    T.primalTree_isTree.preconnected.mono T.primalTree_le
  have hnonpos :
      Fintype.card W + R.faceCard ≤ H.edgeFinset.card :=
    hEulerPath (W := W) (H := H) R x hdeg C hno hconn hp
  have hsphere :
      H.edgeFinset.card + 2 = Fintype.card W + R.faceCard :=
    T.euler_nat
  omega

/-- Five-colourability from the edge-deletion and Euler hypotheses.
The two inputs are the one-edge face-update construction
and the local interlaced-path Euler-characteristic calculation. -/
theorem fiveColorable_of_singleEdgeDeletion_and_eulerCharacteristic
    (hSingle :
      FiveColorFiniteSubgraph.SingleEdgeDeletionComponentwisePrinciple.{u})
    (hEulerPath :
      AlternatingPathEulerCharacteristicNonpositivePrinciple.{u})
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (P : ConnectedPlaneEmbedding G) :
    FiveColorable G := by
  exact
    fiveColorable_of_finiteSubgraph_and_alternatingPaths
      (FiveColorFiniteSubgraph.finiteEmbeddedSubgraphComponentEmbedding_of_singleEdgeDeletion.{u}
        hSingle)
      (treeCotreeAlternatingPathExclusion_of_eulerCharacteristic.{u}
        hEulerPath)
      P

end FiveColor

end GraphFormalization

/-!
## Deleting an edge from a rotation

Identify the darts of `G.deleteEdges {e}` with the old darts outside `e`. Bypassing
both orientations of `e` restricts the rotation to this set.
-/

namespace GraphFormalization

universe u

open SimpleGraph

namespace FiveColor
namespace OneEdgeRotation

variable {V : Type u}

/-- The graph obtained by deleting one specified unordered pair. -/
abbrev DeleteOneEdgeGraph
    (G : SimpleGraph V) (e : Sym2 V) : SimpleGraph V :=
  G.deleteEdges ({e} : Set (Sym2 V))

/-- The identity-on-vertices homomorphism from the deleted graph to the host. -/
def deleteOneEdgeHom
    (G : SimpleGraph V) (e : Sym2 V) :
    DeleteOneEdgeGraph G e →g G where
  toFun := id
  map_rel' := by
    intro a b hab
    exact (SimpleGraph.deleteEdges_adj.mp hab).1

@[simp]
theorem deleteOneEdgeHom_apply
    (G : SimpleGraph V) (e : Sym2 V) (x : V) :
    deleteOneEdgeHom G e x = x :=
  rfl

/-- A dart of the one-edge-deleted graph is exactly a host dart not carried by
that edge. -/
noncomputable def deleteOneEdgeDartEquiv
    (G : SimpleGraph V) (e : Sym2 V) :
    (DeleteOneEdgeGraph G e).Dart ≃
      {d : G.Dart // d.edge ≠ e} where
  toFun d :=
    ⟨(deleteOneEdgeHom G e).mapDart d, by
      change s(d.fst, d.snd) ≠ e
      simpa using (SimpleGraph.deleteEdges_adj.mp d.adj).2⟩

  invFun d :=
    { toProd := d.1.toProd
      adj := by
        apply SimpleGraph.deleteEdges_adj.mpr
        refine ⟨d.1.adj, ?_⟩
        simpa using d.2 }

  left_inv := by
    intro d
    apply SimpleGraph.Dart.toProd_injective
    rfl

  right_inv := by
    intro d
    apply Subtype.ext
    apply SimpleGraph.Dart.toProd_injective
    rfl

@[simp]
theorem deleteOneEdgeDartEquiv_fst
    (G : SimpleGraph V) (e : Sym2 V)
    (d : (DeleteOneEdgeGraph G e).Dart) :
    (deleteOneEdgeDartEquiv G e d).1.fst = d.fst :=
  rfl

@[simp]
theorem deleteOneEdgeDartEquiv_snd
    (G : SimpleGraph V) (e : Sym2 V)
    (d : (DeleteOneEdgeGraph G e).Dart) :
    (deleteOneEdgeDartEquiv G e d).1.snd = d.snd :=
  rfl

@[simp]
theorem deleteOneEdgeDartEquiv_edge
    (G : SimpleGraph V) (e : Sym2 V)
    (d : (DeleteOneEdgeGraph G e).Dart) :
    (deleteOneEdgeDartEquiv G e d).1.edge = d.edge :=
  rfl

/-- Avoiding the edge of a fixed dart is equivalent to avoiding the dart and
its reverse orientation. -/
def survivingDartEquiv
    (G : SimpleGraph V) (d : G.Dart) :
    {q : G.Dart // q.edge ≠ d.edge} ≃
      {q : G.Dart // q ≠ d ∧ q ≠ d.symm} where
  toFun q :=
    ⟨q.1, by
      constructor
      · intro hqd
        apply q.2
        simp [hqd]
      · intro hqds
        apply q.2
        simp [hqds]⟩

  invFun q :=
    ⟨q.1, by
      intro hedge
      rcases (SimpleGraph.dart_edge_eq_iff q.1 d).mp hedge with h | h
      · exact q.2.1 h
      · exact q.2.2 h⟩

  left_inv := by
    intro q
    exact Subtype.ext rfl

  right_inv := by
    intro q
    exact Subtype.ext rfl

/-- Deleting the edge represented by `d` removes exactly `d` and `d.symm` from
the host dart type. -/
noncomputable def deleteDartEdgeDartEquiv
    (G : SimpleGraph V) (d : G.Dart) :
    (G.deleteEdges ({d.edge} : Set (Sym2 V))).Dart ≃
      {q : G.Dart // q ≠ d ∧ q ≠ d.symm} :=
  (deleteOneEdgeDartEquiv G d.edge).trans
    (survivingDartEquiv G d)

@[simp]
theorem deleteDartEdgeDartEquiv_fst
    (G : SimpleGraph V) (d : G.Dart)
    (q : (G.deleteEdges ({d.edge} : Set (Sym2 V))).Dart) :
    (deleteDartEdgeDartEquiv G d q).1.fst = q.fst :=
  rfl

@[simp]
theorem deleteDartEdgeDartEquiv_snd
    (G : SimpleGraph V) (d : G.Dart)
    (q : (G.deleteEdges ({d.edge} : Set (Sym2 V))).Dart) :
    (deleteDartEdgeDartEquiv G d q).1.snd = q.snd :=
  rfl

/-! ### Bypassing one point in a permutation cycle -/

namespace PermErase

variable {α : Type*}

/-- Modify `p` by splicing `a` out of its cycle.  On the ambient type the new
permutation fixes `a`; the predecessor of `a` is sent directly to `p a`. -/
def erasePointFull
    [DecidableEq α]
    (p : Equiv.Perm α) (a : α) : Equiv.Perm α :=
  Equiv.swap a (p a) * p

@[simp]
theorem erasePointFull_apply_self
    [DecidableEq α]
    (p : Equiv.Perm α) (a : α) :
    erasePointFull p a a = a := by
  simp [erasePointFull, Equiv.Perm.mul_apply]

/-- The complement of the erased point is invariant under the spliced
permutation. -/
theorem erasePointFull_ne_iff
    [DecidableEq α]
    (p : Equiv.Perm α) (a x : α) :
    erasePointFull p a x ≠ a ↔ x ≠ a := by
  constructor
  · intro hx hxa
    subst x
    exact hx (erasePointFull_apply_self p a)
  · intro hxa hx
    apply hxa
    apply (erasePointFull p a).injective
    calc
      erasePointFull p a x = a := hx
      _ = erasePointFull p a a :=
        (erasePointFull_apply_self p a).symm

/-- The permutation induced on the complement of one point. -/
def erasePoint
    [DecidableEq α]
    (p : Equiv.Perm α) (a : α) :
    Equiv.Perm {x : α // x ≠ a} :=
  (erasePointFull p a).subtypePerm
    (fun x => erasePointFull_ne_iff p a x)

@[simp]
theorem erasePoint_coe
    [DecidableEq α]
    (p : Equiv.Perm α) (a : α)
    (x : {x : α // x ≠ a}) :
    ((erasePoint p a x : {x : α // x ≠ a}) : α) =
      erasePointFull p a x.1 :=
  rfl

/-- At the predecessor of the erased point, the permutation bypasses directly
to the old successor of that point. -/
theorem erasePointFull_apply_of_image_eq
    [DecidableEq α]
    (p : Equiv.Perm α) (a x : α)
    (hx : p x = a) :
    erasePointFull p a x = p a := by
  simp [erasePointFull, Equiv.Perm.mul_apply, hx]

/-- Away from both the erased point and its predecessor, the permutation is
unchanged. -/
theorem erasePointFull_apply_of_image_ne
    [DecidableEq α]
    (p : Equiv.Perm α) (a x : α)
    (hxa : x ≠ a)
    (himage : p x ≠ a) :
    erasePointFull p a x = p x := by
  have hsucc : p x ≠ p a := by
    intro h
    exact hxa (p.injective h)
  change (Equiv.swap a (p a)) (p x) = p x
  exact Equiv.swap_apply_of_ne_of_ne himage hsucc

/-- Explicit action formula for the complement permutation. -/
theorem erasePoint_coe_apply
    [DecidableEq α]
    (p : Equiv.Perm α) (a : α)
    (x : {x : α // x ≠ a}) :
    ((erasePoint p a x : {x : α // x ≠ a}) : α) =
      if p x.1 = a then p a else p x.1 := by
  by_cases hx : p x.1 = a
  · simp [erasePoint_coe, hx,
      erasePointFull_apply_of_image_eq]
  · simp [erasePoint_coe, hx,
      erasePointFull_apply_of_image_ne p a x.1 x.2 hx]

end PermErase

/-! ### Exact carrier for the deleted local rotation -/

/-- The old darts surviving deletion of the edge represented by `d`. -/
abbrev SurvivingDartPair
    {G : SimpleGraph V} (d : G.Dart) : Type u :=
  {q : G.Dart // q ≠ d ∧ q ≠ d.symm}

/-- The two removed darts are distinct. -/
theorem deletedDart_ne_reverse
    {G : SimpleGraph V} (d : G.Dart) :
    d ≠ d.symm :=
  d.symm_ne.symm

/-- The reverse dart, regarded as an element of the complement of `d`. -/
def reverseInFirstComplement
    {G : SimpleGraph V} (d : G.Dart) :
    {q : G.Dart // q ≠ d} :=
  ⟨d.symm, d.symm_ne⟩

/-- Flatten the iterated subtype obtained by erasing `d` and then `d.symm`. -/
def eraseDartPairSubtypeEquiv
    {G : SimpleGraph V} (d : G.Dart) :
    {q : {q : G.Dart // q ≠ d} //
      q ≠ reverseInFirstComplement d} ≃
      SurvivingDartPair d where
  toFun q :=
    ⟨q.1.1, q.1.2, by
      intro h
      apply q.2
      apply Subtype.ext
      exact h⟩

  invFun q :=
    ⟨⟨q.1, q.2.1⟩, by
      intro h
      have hv := congrArg Subtype.val h
      exact q.2.2 hv⟩

  left_inv := by
    intro q
    exact Subtype.ext (Subtype.ext rfl)

  right_inv := by
    intro q
    exact Subtype.ext rfl

/-- Generic transport of a permutation across a type equivalence. -/
def transportPermLocal
    {α β : Type*}
    (e : α ≃ β) (p : Equiv.Perm α) : Equiv.Perm β :=
  e.symm.trans (p.trans e)

@[simp]
theorem transportPermLocal_apply
    {α β : Type*}
    (e : α ≃ β) (p : Equiv.Perm α) (y : β) :
    transportPermLocal e p y = e (p (e.symm y)) :=
  rfl

/-- Delete the two orientations of one graph edge from an arbitrary permutation
of the host dart type.  This is the exact two-dart splicing operation used by
the forthcoming deleted rotation system. -/
def eraseDartPairPerm
    [DecidableEq V]
    {G : SimpleGraph V}
    (p : Equiv.Perm G.Dart)
    (d : G.Dart) :
    Equiv.Perm (SurvivingDartPair d) := by
  let p₁ : Equiv.Perm {q : G.Dart // q ≠ d} :=
    PermErase.erasePoint p d
  let d₁ : {q : G.Dart // q ≠ d} :=
    reverseInFirstComplement d
  let p₂ : Equiv.Perm
      {q : {q : G.Dart // q ≠ d} // q ≠ d₁} :=
    PermErase.erasePoint p₁ d₁
  exact transportPermLocal (eraseDartPairSubtypeEquiv d) p₂

/-- Transport the twice-spliced old rotation to the actual dart type of the
one-edge-deleted graph. -/
noncomputable def deletedRotationPerm
    [DecidableEq V]
    {G : SimpleGraph V}
    (R : RotationSystem G)
    (d : G.Dart) :
    Equiv.Perm (G.deleteEdges ({d.edge} : Set (Sym2 V))).Dart :=
  transportPermLocal
    (deleteDartEdgeDartEquiv G d).symm
    (eraseDartPairPerm R.rotation d)

/-- The twice-spliced permutation must have one cycle on the surviving darts at each
vertex. -/
def DeletedRotationVertexCyclePrinciple : Prop :=
  ∀ {V : Type u}
      [Fintype V] [DecidableEq V]
      {G : SimpleGraph V} [DecidableRel G.Adj]
      (R : RotationSystem G)
      (d : G.Dart),
    ∀ q r : (G.deleteEdges ({d.edge} : Set (Sym2 V))).Dart,
      (deletedRotationPerm R d).SameCycle q r ↔
        q.fst = r.fst

/-- Once the vertex-cycle calculation is supplied, the deleted graph has its
canonical restricted rotation system. -/
noncomputable def deletedRotationSystem
    (hCycle : DeletedRotationVertexCyclePrinciple.{u})
    {V : Type u}
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart) :
    RotationSystem (G.deleteEdges ({d.edge} : Set (Sym2 V))) where
  rotation := deletedRotationPerm R d
  sameCycle_iff_fst_eq := hCycle R d

end OneEdgeRotation
end FiveColor
end GraphFormalization

/-!
## Cycle preservation under splicing

Bypassing one point preserves the cycle relation on the other points. Apply this fact
once for each orientation of the deleted edge.
-/

namespace GraphFormalization

universe u

open SimpleGraph

namespace FiveColor
namespace OneEdgeRotation

namespace PermErase

variable {α : Type*}

/-- Every step of the spliced ambient permutation remains inside the original
`p`-cycle. -/
theorem erasePointFull_step_sameCycle
    [DecidableEq α]
    (p : Equiv.Perm α) (a z : α) :
    p.SameCycle z (erasePointFull p a z) := by
  by_cases hza : z = a
  · subst z
    simpa [erasePointFull_apply_self] using
      (Equiv.Perm.SameCycle.refl p a)
  · by_cases hz : p z = a
    · rw [erasePointFull_apply_of_image_eq p a z hz]
      rw[← hz]
      exact
        ((Equiv.Perm.SameCycle.refl p z).apply_right).apply_right
    · rw [erasePointFull_apply_of_image_ne p a z hza hz]
      exact (Equiv.Perm.SameCycle.refl p z).apply_right

/-- If every step of `q` stays inside a `p`-cycle, then every `q`-cycle is
contained in a `p`-cycle. -/
theorem sameCycle_of_step_sameCycle
    [Finite α]
    (p q : Equiv.Perm α)
    (hstep : ∀ z : α, p.SameCycle z (q z))
    {x y : α}
    (hxy : q.SameCycle x y) :
    p.SameCycle x y := by
  obtain ⟨n, hn⟩ := hxy.exists_nat_pow_eq

  have hpow :
      ∀ (m : ℕ) (z : α),
        p.SameCycle z ((q ^ m) z) := by
    intro m
    induction m with
    | zero =>
        intro z
        simpa using Equiv.Perm.SameCycle.refl p z
    | succ m ih =>
        intro z
        have h₁ : p.SameCycle z ((q ^ m) z) := ih z
        have h₂ :
            p.SameCycle ((q ^ m) z) (q ((q ^ m) z)) :=
          hstep ((q ^ m) z)
        have ht := h₁.trans h₂
        simpa [pow_succ', Equiv.Perm.mul_apply] using ht

  have h := hpow n x
  rw [hn] at h
  exact h

/-- Following the original `p`-cycle from one surviving point to another can
be reproduced by the spliced permutation: whenever the old orbit encounters
`a`, the new permutation jumps directly from the predecessor of `a` to `p a`.
-/
theorem erasePointFull_sameCycle_of_pow_eq
    [Finite α] [DecidableEq α]
    (p : Equiv.Perm α) (a : α) :
    ∀ {x y : α},
      x ≠ a → y ≠ a →
      ∀ {n : ℕ},
        (p ^ n) x = y →
        (erasePointFull p a).SameCycle x y := by
  intro x y hx hy n hpow
  induction n using Nat.strong_induction_on generalizing x y with
  | h n ih =>
      cases n with
      | zero =>
          have hxy : x = y := by
            simpa using hpow
          subst y
          exact Equiv.Perm.SameCycle.refl (erasePointFull p a) x

      | succ k =>
          have htail : (p ^ k) (p x) = y := by
            simpa [pow_succ, Equiv.Perm.mul_apply] using hpow

          by_cases hpx : p x = a
          · cases k with
            | zero =>
                have hpxy : p x = y := by
                  simpa using htail
                have hya : y = a := hpxy.symm.trans hpx
                exact False.elim (hy hya)

            | succ m =>
                have hpa : p a ≠ a := by
                  intro hfix
                  apply hx
                  apply p.injective
                  exact hpx.trans hfix.symm

                have htailA : (p ^ (m + 1)) a = y := by
                  simpa [hpx] using htail

                have htail₂ : (p ^ m) (p a) = y := by
                  simpa [pow_succ, Equiv.Perm.mul_apply] using htailA

                have hrec :
                    (erasePointFull p a).SameCycle (p a) y :=
                  ih m (by omega)
                    (x := p a) (y := y)
                    hpa hy htail₂

                have hstep :
                    (erasePointFull p a).SameCycle x (p a) := by
                  have hs :=
                    (Equiv.Perm.SameCycle.refl
                      (erasePointFull p a) x).apply_right
                  have heq : erasePointFull p a x = p a :=
                    erasePointFull_apply_of_image_eq p a x hpx
                  simpa [heq] using hs

                exact hstep.trans hrec

          · have hrec :
                (erasePointFull p a).SameCycle (p x) y :=
              ih k (by omega)
                (x := p x) (y := y)
                hpx hy htail

            have hstep :
                (erasePointFull p a).SameCycle x (p x) := by
              have hs :=
                (Equiv.Perm.SameCycle.refl
                  (erasePointFull p a) x).apply_right
              have heq : erasePointFull p a x = p x :=
                erasePointFull_apply_of_image_ne p a x hx hpx
              simpa [heq] using hs

            exact hstep.trans hrec

/-- Bypassing one point preserves precisely the original cycle relation on the
complement of that point. -/
theorem erasePoint_sameCycle_iff
    [Finite α] [DecidableEq α]
    (p : Equiv.Perm α) (a : α)
    (x y : {z : α // z ≠ a}) :
    (erasePoint p a).SameCycle x y ↔
      p.SameCycle x.1 y.1 := by
  change
    ((erasePointFull p a).subtypePerm
      (fun z => erasePointFull_ne_iff p a z)).SameCycle x y ↔
      p.SameCycle x.1 y.1

  rw [Equiv.Perm.sameCycle_subtypePerm]
  constructor
  · intro hxy
    exact
      sameCycle_of_step_sameCycle
        p (erasePointFull p a)
        (erasePointFull_step_sameCycle p a)
        hxy
  · intro hxy
    obtain ⟨n, hn⟩ := hxy.exists_nat_pow_eq
    exact
      erasePointFull_sameCycle_of_pow_eq
        p a x.2 y.2 hn

end PermErase

variable {V : Type u}

/-- Transport through the local conjugation operation preserves `SameCycle`.
This specializes the transport theorem to the deleted-edge
notation. -/
theorem sameCycle_transportPermLocal
    {α β : Type*}
    (e : α ≃ β) (p : Equiv.Perm α)
    (x y : α) :
    (transportPermLocal e p).SameCycle (e x) (e y) ↔
      p.SameCycle x y := by
  simpa [transportPermLocal, PlaneIsoTransport.transportPerm] using
    PlaneIsoTransport.sameCycle_transport e p x y

/-- Erasing the two orientations of one edge preserves exactly the old
rotation cycles on the surviving darts. -/
theorem eraseDartPairPerm_sameCycle_iff
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : Equiv.Perm G.Dart)
    (d : G.Dart)
    (q r : SurvivingDartPair d) :
    (eraseDartPairPerm p d).SameCycle q r ↔
      p.SameCycle q.1 r.1 := by
  classical

  let p₁ : Equiv.Perm {z : G.Dart // z ≠ d} :=
    PermErase.erasePoint p d
  let d₁ : {z : G.Dart // z ≠ d} :=
    reverseInFirstComplement d
  let p₂ : Equiv.Perm
      {z : {z : G.Dart // z ≠ d} // z ≠ d₁} :=
    PermErase.erasePoint p₁ d₁
  let E :
      {z : {z : G.Dart // z ≠ d} // z ≠ d₁} ≃
        SurvivingDartPair d :=
    eraseDartPairSubtypeEquiv d

  change
    (transportPermLocal E p₂).SameCycle q r ↔
      p.SameCycle q.1 r.1

  calc
    (transportPermLocal E p₂).SameCycle q r ↔
        p₂.SameCycle (E.symm q) (E.symm r) := by
      have ht :=
        sameCycle_transportPermLocal
          E p₂ (E.symm q) (E.symm r)
      simpa using ht

    _ ↔ p₁.SameCycle (E.symm q).1 (E.symm r).1 := by
      exact
        PermErase.erasePoint_sameCycle_iff
          p₁ d₁ (E.symm q) (E.symm r)

    _ ↔ p.SameCycle (E.symm q).1.1 (E.symm r).1.1 := by
      exact
        PermErase.erasePoint_sameCycle_iff
          p d (E.symm q).1 (E.symm r).1

    _ ↔ p.SameCycle q.1 r.1 := Iff.rfl
/-- The candidate deleted rotation has the same cycle relation as the old
rotation after the two removed darts are viewed in the surviving-dart subtype.
-/
theorem deletedRotationPerm_sameCycle_iff
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (q r : (G.deleteEdges ({d.edge} : Set (Sym2 V))).Dart) :
    (deletedRotationPerm R d).SameCycle q r ↔
      R.rotation.SameCycle
        (deleteDartEdgeDartEquiv G d q).1
        (deleteDartEdgeDartEquiv G d r).1 := by
  classical

  let E := deleteDartEdgeDartEquiv G d
  let p := eraseDartPairPerm R.rotation d

  change
    (transportPermLocal E.symm p).SameCycle q r ↔
      R.rotation.SameCycle (E q).1 (E r).1

  calc
    (transportPermLocal E.symm p).SameCycle q r ↔
        p.SameCycle (E q) (E r) := by
      have ht :=
        sameCycle_transportPermLocal
          E.symm p (E q) (E r)
      simpa using ht

    _ ↔ R.rotation.SameCycle (E q).1 (E r).1 := eraseDartPairPerm_sameCycle_iff R.rotation d (E q) (E r)

/-- The surviving darts at each vertex form one rotation cycle. -/
theorem deletedRotationVertexCyclePrinciple :
    DeletedRotationVertexCyclePrinciple.{u} := by
  intro V instFV instDV G instAdj R d q r
  rw [deletedRotationPerm_sameCycle_iff]
  rw [R.sameCycle_iff_fst_eq]
  simp only [deleteDartEdgeDartEquiv_fst]

/-- Canonical rotation system on the graph obtained by deleting the edge of an
actual dart. -/
noncomputable def rotationSystemAfterDartDeletion
    {V : Type u}
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart) :
    RotationSystem (G.deleteEdges ({d.edge} : Set (Sym2 V))) :=
  deletedRotationSystem
    deletedRotationVertexCyclePrinciple R d

end OneEdgeRotation
end FiveColor
end GraphFormalization

/-!
## Face steps after deletion

The predecessor of `d` takes the old successor of `d.symm`, and conversely for the
opposite orientation. Other surviving steps are unchanged.
-/

namespace GraphFormalization

universe u

open SimpleGraph

namespace FiveColor
namespace OneEdgeRotation

variable {V : Type u}

/-- The first complement used in the iterated two-dart erasure. -/
def survivingToFirstComplement
    {G : SimpleGraph V}
    (d : G.Dart) (q : SurvivingDartPair d) :
    {z : G.Dart // z ≠ d} :=
  ⟨q.1, q.2.1⟩

/-- The iterated complement corresponding to a surviving dart. -/
def survivingToSecondComplement
    {G : SimpleGraph V}
    (d : G.Dart) (q : SurvivingDartPair d) :
    {z : {z : G.Dart // z ≠ d} //
      z ≠ reverseInFirstComplement d} :=
  ⟨survivingToFirstComplement d q, by
    intro h
    have hv := congrArg Subtype.val h
    exact q.2.2 hv⟩

@[simp]
theorem survivingToFirstComplement_val
    {G : SimpleGraph V}
    (d : G.Dart) (q : SurvivingDartPair d) :
    (survivingToFirstComplement d q).1 = q.1 :=
  rfl

@[simp]
theorem survivingToSecondComplement_val
    {G : SimpleGraph V}
    (d : G.Dart) (q : SurvivingDartPair d) :
    (survivingToSecondComplement d q).1.1 = q.1 :=
  rfl

@[simp]
theorem eraseDartPairSubtypeEquiv_symm_apply
    {G : SimpleGraph V}
    (d : G.Dart) (q : SurvivingDartPair d) :
    (eraseDartPairSubtypeEquiv d).symm q =
      survivingToSecondComplement d q := rfl
/-- A vertex rotation can never send a dart to its reverse orientation. -/
theorem rotation_apply_ne_reverse
    {G : SimpleGraph V}
    (R : RotationSystem G) (d : G.Dart) :
    R.rotation d ≠ d.symm := by
  intro h
  have hf := congrArg (fun q : G.Dart => q.fst) h
  have hends : d.fst = d.snd := by
    simp at hf
  exact d.adj.ne hends

/-- The rotation of the reverse dart cannot be the original dart. -/
theorem rotation_reverse_apply_ne
    {G : SimpleGraph V}
    (R : RotationSystem G) (d : G.Dart) :
    R.rotation d.symm ≠ d := by
  intro h
  have hf := congrArg (fun q : G.Dart => q.fst) h
  have hends : d.snd = d.fst := by
    simp at hf
  exact d.adj.ne hends.symm

/-- The first erasure sends the reverse dart to its old rotation successor. -/
theorem firstErase_apply_reverse_val
    [DecidableEq V]
    {G : SimpleGraph V}
    (R : RotationSystem G) (d : G.Dart) :
    ((PermErase.erasePoint R.rotation d
        (reverseInFirstComplement d) :
          {z : G.Dart // z ≠ d}) : G.Dart) =
      R.rotation d.symm := by
  rw [PermErase.erasePoint_coe_apply]
  change
    (if R.rotation d.symm = d then
        R.rotation d
      else
        R.rotation d.symm) = R.rotation d.symm
  rw [if_neg (rotation_reverse_apply_ne R d)]

/-- On a surviving dart, equality with the second erased point is equivalent
to the old rotation pointing to `d.symm`. -/
theorem firstErase_eq_reverseComplement_iff
    [DecidableEq V]
    {G : SimpleGraph V}
    (R : RotationSystem G) (d : G.Dart)
    (q : SurvivingDartPair d) :
    PermErase.erasePoint R.rotation d
        (survivingToFirstComplement d q) =
          reverseInFirstComplement d ↔
      R.rotation q.1 = d.symm := by
  constructor
  · intro h
    have hv := congrArg Subtype.val h
    rw [PermErase.erasePoint_coe_apply] at hv
    by_cases hqd : R.rotation q.1 = d
    · have hbad : R.rotation d = d.symm := by
        simpa [survivingToFirstComplement, reverseInFirstComplement, hqd]
          using hv
      exact False.elim ((rotation_apply_ne_reverse R d) hbad)
    · simpa [survivingToFirstComplement, reverseInFirstComplement, hqd]
        using hv

  · intro h
    apply Subtype.ext
    rw [PermErase.erasePoint_coe_apply]

    have hne :
        R.rotation ↑(survivingToFirstComplement d q) ≠ d := by
      intro hd
      apply d.symm_ne
      calc
        d.symm = R.rotation q.1 := h.symm
        _ = R.rotation ↑(survivingToFirstComplement d q) := rfl
        _ = d := hd

    rw [if_neg hne]
    simpa [survivingToFirstComplement, reverseInFirstComplement] using h

/-- Exact action of the twice-erased vertex rotation on an old surviving dart.
The two exceptional branches are the two predecessors of the removed darts. -/
theorem eraseDartPairPerm_rotation_apply_val
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (q : SurvivingDartPair d) :
    ((eraseDartPairPerm R.rotation d q : SurvivingDartPair d) : G.Dart) =
      if R.rotation q.1 = d then
        R.rotation d
      else if R.rotation q.1 = d.symm then
        R.rotation d.symm
      else
        R.rotation q.1 := by
  classical

  let d₁ : {z : G.Dart // z ≠ d} :=
    reverseInFirstComplement d
  let q₂ : {z : {z : G.Dart // z ≠ d} // z ≠ d₁} :=
    survivingToSecondComplement d q
  let p₁ : Equiv.Perm {z : G.Dart // z ≠ d} :=
    PermErase.erasePoint R.rotation d

  have hp₁q₂ :
      ((p₁ q₂.1 : {z : G.Dart // z ≠ d}) : G.Dart) =
        if R.rotation q.1 = d then
          R.rotation d
        else
          R.rotation q.1 := by
    simpa [p₁, q₂] using
      (PermErase.erasePoint_coe_apply
        R.rotation d (survivingToFirstComplement d q))

  have hp₁d :
      ((p₁ d₁ : {z : G.Dart // z ≠ d}) : G.Dart) =
        R.rotation d.symm := by
    simpa [p₁, d₁] using firstErase_apply_reverse_val R d

  have houter :
      p₁ q₂.1 = d₁ ↔ R.rotation q.1 = d.symm := by
    simpa [p₁, q₂, d₁] using
      firstErase_eq_reverseComplement_iff R d q

  change
    (((PermErase.erasePoint p₁ d₁ q₂ :
        {z : {z : G.Dart // z ≠ d} // z ≠ d₁}) :
          {z : G.Dart // z ≠ d}) : G.Dart) =
      if R.rotation q.1 = d then
        R.rotation d
      else if R.rotation q.1 = d.symm then
        R.rotation d.symm
      else
        R.rotation q.1

  rw [PermErase.erasePoint_coe_apply]
  by_cases hqd : R.rotation q.1 = d
  · have houtNeg : p₁ q₂.1 ≠ d₁ := by
      intro hout
      have hrev : R.rotation q.1 = d.symm := houter.mp hout
      exact d.symm_ne (hrev.symm.trans hqd)
    rw [if_neg houtNeg]
    simpa [hqd] using hp₁q₂

  · by_cases hqds : R.rotation q.1 = d.symm
    · have houtPos : p₁ q₂.1 = d₁ := houter.mpr hqds
      rw [if_pos houtPos]
      have hsymm_ne : d.symm ≠ d := d.symm_ne
      simpa [hqd, hqds, hsymm_ne] using hp₁d

    · have houtNeg : p₁ q₂.1 ≠ d₁ := by
        intro hout
        exact hqds (houter.mp hout)
      rw [if_neg houtNeg]
      simpa [hqd, hqds] using hp₁q₂

/-- The concrete equivalence from deleted darts to old surviving darts commutes
with dart reversal on underlying host darts. -/
@[simp]
theorem deleteDartEdgeDartEquiv_symm_val
    {G : SimpleGraph V}
    (d : G.Dart)
    (q : (G.deleteEdges ({d.edge} : Set (Sym2 V))).Dart) :
    (deleteDartEdgeDartEquiv G d q.symm).1 =
      (deleteDartEdgeDartEquiv G d q).1.symm := by
  apply SimpleGraph.Dart.toProd_injective
  rfl

/-- Conjugating the twice-erased rotation to the deleted dart type and then
mapping back recovers the twice-erased old-dart action. -/
@[simp]
theorem deleteDartEdgeDartEquiv_deletedRotationPerm
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (q : (G.deleteEdges ({d.edge} : Set (Sym2 V))).Dart) :
    deleteDartEdgeDartEquiv G d (deletedRotationPerm R d q) =
      eraseDartPairPerm R.rotation d
        (deleteDartEdgeDartEquiv G d q) := by
  classical
  simp [deletedRotationPerm, transportPermLocal_apply]

/-- Exact cross-splice formula for the face permutation after deleting one
edge.  The formula is stated after mapping the new dart back to the old host
dart type. -/
theorem deletedFacePerm_host_apply
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (q : (G.deleteEdges ({d.edge} : Set (Sym2 V))).Dart) :
    (deleteDartEdgeDartEquiv G d
      ((rotationSystemAfterDartDeletion R d).facePerm q)).1 =
      if R.facePerm (deleteDartEdgeDartEquiv G d q).1 = d then
        R.facePerm d.symm
      else if R.facePerm (deleteDartEdgeDartEquiv G d q).1 = d.symm then
        R.facePerm d
      else
        R.facePerm (deleteDartEdgeDartEquiv G d q).1 := by
  classical

  change
    (deleteDartEdgeDartEquiv G d
      (deletedRotationPerm R d q.symm)).1 = _
  rw [deleteDartEdgeDartEquiv_deletedRotationPerm]
  rw [eraseDartPairPerm_rotation_apply_val]
  simp only [deleteDartEdgeDartEquiv_symm_val]
  rfl

/-- An old face is incident with the edge represented by `d` when it is one of
the two face orbits containing `d` or `d.symm`. -/
def IsDeletedEdgeIncidentFace
    {G : SimpleGraph V}
    (R : RotationSystem G) (d : G.Dart) (f : R.Face) : Prop :=
  f = R.faceOfDart d ∨ f = R.faceOfDart d.symm

/-- Relation on old faces obtained by identifying the two faces incident with
the deleted edge and leaving every other face separate. -/
def FacePairMerged
    {G : SimpleGraph V}
    (R : RotationSystem G) (d : G.Dart)
    (f g : R.Face) : Prop :=
  f = g ∨
    IsDeletedEdgeIncidentFace R d f ∧
      IsDeletedEdgeIncidentFace R d g

namespace FacePairMerged

variable {G : SimpleGraph V} {R : RotationSystem G} {d : G.Dart}

@[refl]
theorem refl (f : R.Face) :
    FacePairMerged R d f f :=
  Or.inl rfl

@[symm]
theorem symm {f g : R.Face}
    (h : FacePairMerged R d f g) :
    FacePairMerged R d g f := by
  rcases h with h | ⟨hf, hg⟩
  · exact Or.inl h.symm
  · exact Or.inr ⟨hg, hf⟩

@[trans]
theorem trans {f g h : R.Face}
    (hfg : FacePairMerged R d f g)
    (hgh : FacePairMerged R d g h) :
    FacePairMerged R d f h := by
  rcases hfg with rfl | ⟨hf, hg⟩
  · exact hgh
  rcases hgh with rfl | ⟨hg', hh⟩
  · exact Or.inr ⟨hf, hg⟩
  · exact Or.inr ⟨hf, hh⟩

end FacePairMerged

/-- The merged-pair relation is an equivalence relation and hence can be used
as the exact quotient model for cotree-edge face merging. -/
def facePairMergedSetoid
    {G : SimpleGraph V}
    (R : RotationSystem G) (d : G.Dart) : Setoid R.Face where
  r := FacePairMerged R d
  iseqv :=
    ⟨fun f =>
        FacePairMerged.refl (R := R) (d := d) f,
      fun {_f _g} hfg =>
        FacePairMerged.symm (R := R) (d := d) hfg,
      fun {_f _g _h} hfg hgh =>
        FacePairMerged.trans (R := R) (d := d) hfg hgh⟩

/-- The old face containing a dart of the deleted graph. -/
noncomputable def oldFaceOfDeletedDart
    {G : SimpleGraph V}
    (R : RotationSystem G) (d : G.Dart)
    (q : (G.deleteEdges ({d.edge} : Set (Sym2 V))).Dart) : R.Face :=
  R.faceOfDart (deleteDartEdgeDartEquiv G d q).1

/-- One step of the deleted face permutation either stays in the same old face
or crosses exactly between the two old faces incident with the deleted edge. -/
theorem oldFaceOfDeletedDart_facePerm_related
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (q : (G.deleteEdges ({d.edge} : Set (Sym2 V))).Dart) :
    FacePairMerged R d
      (oldFaceOfDeletedDart R d q)
      (oldFaceOfDeletedDart R d
        ((rotationSystemAfterDartDeletion R d).facePerm q)) := by
  classical

  let qOld : G.Dart := (deleteDartEdgeDartEquiv G d q).1
  by_cases h₀ : R.facePerm qOld = d
  · apply Or.inr
    constructor
    · exact Or.inl (by
        unfold oldFaceOfDeletedDart
        change R.faceOfDart qOld = R.faceOfDart d
        calc
          R.faceOfDart qOld = R.faceOfDart (R.facePerm qOld) :=
            (R.faceOfDart_facePerm qOld).symm
          _ = R.faceOfDart d := congrArg R.faceOfDart h₀)
    · exact Or.inr (by
        unfold oldFaceOfDeletedDart
        rw [deletedFacePerm_host_apply]
        simp only [qOld, if_pos h₀]
        exact R.faceOfDart_facePerm d.symm)
  · by_cases h₁ : R.facePerm qOld = d.symm
    · apply Or.inr
      constructor
      · exact Or.inr (by
          unfold oldFaceOfDeletedDart
          change R.faceOfDart qOld = R.faceOfDart d.symm
          calc
            R.faceOfDart qOld = R.faceOfDart (R.facePerm qOld) :=
              (R.faceOfDart_facePerm qOld).symm
            _ = R.faceOfDart d.symm := congrArg R.faceOfDart h₁)
      · exact Or.inl (by
          unfold oldFaceOfDeletedDart
          rw [deletedFacePerm_host_apply]
          simp only [qOld, if_neg h₀, if_pos h₁]
          exact R.faceOfDart_facePerm d)
    · apply Or.inl
      unfold oldFaceOfDeletedDart
      rw [deletedFacePerm_host_apply]
      simp only [qOld, if_neg h₀, if_neg h₁]
      exact (R.faceOfDart_facePerm qOld).symm

/-- Every two darts in one new face come from equal old faces, except that the
two old faces incident with the deleted edge may have been merged. -/
theorem oldFaces_related_of_deletedFace_sameCycle
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    {q r : (G.deleteEdges ({d.edge} : Set (Sym2 V))).Dart}
    (hqr : (rotationSystemAfterDartDeletion R d).facePerm.SameCycle q r) :
    FacePairMerged R d
      (oldFaceOfDeletedDart R d q)
      (oldFaceOfDeletedDart R d r) := by
  obtain ⟨n, hn⟩ := hqr.exists_nat_pow_eq

  have hpow :
      ∀ (m : ℕ)
        (z : (G.deleteEdges ({d.edge} : Set (Sym2 V))).Dart),
        FacePairMerged R d
          (oldFaceOfDeletedDart R d z)
          (oldFaceOfDeletedDart R d
            (((rotationSystemAfterDartDeletion R d).facePerm ^ m) z)) := by
    intro m
    induction m with
    | zero =>
        intro z
        simpa using FacePairMerged.refl
          (d := d) (oldFaceOfDeletedDart R d z)
    | succ m ih =>
        intro z
        have h₁ := ih z
        have h₂ :=
          oldFaceOfDeletedDart_facePerm_related
            R d (((rotationSystemAfterDartDeletion R d).facePerm ^ m) z)
        have ht := FacePairMerged.trans h₁ h₂
        simpa [pow_succ', Equiv.Perm.mul_apply] using ht

  have h := hpow n q
  rw [hn] at h
  exact h

/-- Quotient map from new faces to old faces with exactly the two incident old
faces identified.  Well-definedness is the previous orbit theorem. -/
noncomputable def deletedFaceToMergedOldFace
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart) :
    (rotationSystemAfterDartDeletion R d).Face →
      Quotient (facePairMergedSetoid R d) :=
  Quotient.map
    (oldFaceOfDeletedDart R d)
    (by
      intro q r hqr
      exact oldFaces_related_of_deletedFace_sameCycle R d hqr)

@[simp]
theorem deletedFaceToMergedOldFace_faceOfDart
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (q : (G.deleteEdges ({d.edge} : Set (Sym2 V))).Dart) :
    deletedFaceToMergedOldFace R d
        ((rotationSystemAfterDartDeletion R d).faceOfDart q) =
      Quotient.mk (facePairMergedSetoid R d)
        (oldFaceOfDeletedDart R d q) :=
  rfl

end OneEdgeRotation
end FiveColor
end GraphFormalization

/-!
## Monotonicity of Euler characteristic under edge deletion

Each old face except possibly the face of `d` has a distinct representative after
deletion. The face count therefore falls by at most one while the edge count falls by
one.
-/

namespace GraphFormalization

universe u

open SimpleGraph

namespace FiveColor
namespace OneEdgeRotation

variable {V : Type u}

/-- Old faces other than the face containing the selected orientation `d`. -/
abbrev OldFaceExceptDeletedLeft
    {G : SimpleGraph V}
    (R : RotationSystem G) (d : G.Dart) : Type u :=
  {f : R.Face // f ≠ R.faceOfDart d}

/-- The face permutation successor of `d.symm` lies in the same old face as
`d.symm`. -/
@[simp]
theorem faceOfDart_facePerm_symm
    {G : SimpleGraph V}
    (R : RotationSystem G) (d : G.Dart) :
    R.faceOfDart (R.facePerm d.symm) = R.faceOfDart d.symm :=
  R.faceOfDart_facePerm d.symm

/-- If the two incident old faces are distinct, the chosen successor of
`d.symm` is not the deleted orientation `d`. -/
theorem facePerm_symm_ne_left_of_faces_ne
    {G : SimpleGraph V}
    (R : RotationSystem G) (d : G.Dart)
    (hfaces : R.faceOfDart d.symm ≠ R.faceOfDart d) :
    R.facePerm d.symm ≠ d := by
  intro h
  apply hfaces
  calc
    R.faceOfDart d.symm = R.faceOfDart (R.facePerm d.symm) :=
      (R.faceOfDart_facePerm d.symm).symm
    _ = R.faceOfDart d := congrArg R.faceOfDart h

/-- The chosen successor of `d.symm` is never the deleted reverse orientation.
This is the noncrossing property of the vertex rotation. -/
theorem facePerm_symm_ne_right
    {G : SimpleGraph V}
    (R : RotationSystem G) (d : G.Dart) :
    R.facePerm d.symm ≠ d.symm := by
  change R.rotation d ≠ d.symm
  exact rotation_apply_ne_reverse R d

/-- A canonical surviving old dart representing every old face except
`faceOfDart d`.

When the input face is the other incident face, use `facePerm d.symm`; this is
surviving precisely because the two incident faces are then distinct.  For any
other face, an arbitrary quotient representative cannot be either deleted
dart. -/
noncomputable def survivingRepresentativeOfOldFaceExcept
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (f : OldFaceExceptDeletedLeft R d) :
    SurvivingDartPair d := by
  classical
  by_cases hright : (f : R.Face) = R.faceOfDart d.symm
  · refine ⟨R.facePerm d.symm, ?_, ?_⟩
    · exact facePerm_symm_ne_left_of_faces_ne R d
        (by
          intro hsame
          exact f.2 (hright.trans hsame))
    · exact facePerm_symm_ne_right R d
  · let z : G.Dart := Quotient.out (f : R.Face)
    have hzface : R.faceOfDart z = (f : R.Face) := Quotient.out_eq (f : R.Face)
    refine ⟨z, ?_, ?_⟩
    · intro hz
      apply f.2
      calc
        (f : R.Face) = R.faceOfDart z := hzface.symm
        _ = R.faceOfDart d := congrArg R.faceOfDart hz
    · intro hz
      apply hright
      calc
        (f : R.Face) = R.faceOfDart z := hzface.symm
        _ = R.faceOfDart d.symm := congrArg R.faceOfDart hz


@[simp]
theorem survivingRepresentativeOfOldFaceExcept_val_of_eq_right
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (f : OldFaceExceptDeletedLeft R d)
    (hright : (f : R.Face) = R.faceOfDart d.symm) :
    (survivingRepresentativeOfOldFaceExcept R d f).1 =
      R.facePerm d.symm := by
  classical
  simp [survivingRepresentativeOfOldFaceExcept, hright]

@[simp]
theorem survivingRepresentativeOfOldFaceExcept_val_of_ne_right
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (f : OldFaceExceptDeletedLeft R d)
    (hright : (f : R.Face) ≠ R.faceOfDart d.symm) :
    (survivingRepresentativeOfOldFaceExcept R d f).1 =
      Quotient.out (f : R.Face) := by
  classical
  simp [survivingRepresentativeOfOldFaceExcept, hright]

/-- The deleted-graph dart corresponding to the canonical surviving old
representative. -/
noncomputable def deletedDartOfOldFaceExcept
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (f : OldFaceExceptDeletedLeft R d) :
    (G.deleteEdges ({d.edge} : Set (Sym2 V))).Dart :=
  (deleteDartEdgeDartEquiv G d).symm
    (survivingRepresentativeOfOldFaceExcept R d f)

@[simp]
theorem deleteDartEdgeDartEquiv_deletedDartOfOldFaceExcept
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (f : OldFaceExceptDeletedLeft R d) :
    deleteDartEdgeDartEquiv G d
        (deletedDartOfOldFaceExcept R d f) =
      survivingRepresentativeOfOldFaceExcept R d f := (deleteDartEdgeDartEquiv G d).apply_symm_apply _

/-- The canonical deleted dart really comes from the requested old face. -/
theorem oldFaceOf_deletedDartOfOldFaceExcept
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (f : OldFaceExceptDeletedLeft R d) :
    oldFaceOfDeletedDart R d
        (deletedDartOfOldFaceExcept R d f) =
      (f : R.Face) := by
  classical
  unfold oldFaceOfDeletedDart
  rw [deleteDartEdgeDartEquiv_deletedDartOfOldFaceExcept]
  by_cases hright : (f : R.Face) = R.faceOfDart d.symm
  · rw [survivingRepresentativeOfOldFaceExcept_val_of_eq_right
          R d f hright]
    exact (R.faceOfDart_facePerm d.symm).trans hright.symm
  · rw [survivingRepresentativeOfOldFaceExcept_val_of_ne_right
          R d f hright]
    exact Quotient.out_eq (f : R.Face)

/-- Map every old face except one to the new face containing its canonical
surviving representative. -/
noncomputable def oldFaceExceptToDeletedFace
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart) :
    OldFaceExceptDeletedLeft R d →
      (rotationSystemAfterDartDeletion R d).Face :=
  fun f =>
    (rotationSystemAfterDartDeletion R d).faceOfDart
      (deletedDartOfOldFaceExcept R d f)

/-- The old-face map is injective.  Equality of the two new faces gives the
merged-pair relation on their old faces. Since neither input is the
left incident face, the only remaining nontrivial possibility makes both equal
to the right incident face. -/
theorem oldFaceExceptToDeletedFace_injective
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart) :
    Function.Injective (oldFaceExceptToDeletedFace R d) := by
  classical
  intro f g hfg

  have hcycle :
      (rotationSystemAfterDartDeletion R d).facePerm.SameCycle
        (deletedDartOfOldFaceExcept R d f)
        (deletedDartOfOldFaceExcept R d g) := Quotient.exact hfg

  have hmerged :
      FacePairMerged R d (f : R.Face) (g : R.Face) := by
    have h := oldFaces_related_of_deletedFace_sameCycle R d hcycle
    simpa [oldFaceOf_deletedDartOfOldFaceExcept] using h

  apply Subtype.ext
  rcases hmerged with heq | ⟨hf, hg⟩
  · exact heq
  · rcases hf with hfleft | hfright
    · exact False.elim (f.2 hfleft)
    · rcases hg with hgleft | hgright
      · exact False.elim (g.2 hgleft)
      · exact hfright.trans hgright.symm

/-- Splitting off one distinguished element gives an explicit equivalence
between an old face type and an optional face different from that element. -/
noncomputable def optionOldFaceExceptEquiv
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart) :
    Option (OldFaceExceptDeletedLeft R d) ≃ R.Face := by
  classical
  refine
    { toFun := fun o =>
        match o with
        | none => R.faceOfDart d
        | some f => (f : R.Face)
      invFun := fun f =>
        if h : f = R.faceOfDart d then
          none
        else
          some ⟨f, h⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro o
    cases o with
    | none =>
        simp
    | some f =>
        simp [f.2]
  · intro f
    by_cases h : f = R.faceOfDart d
    · simp [h]
    · simp [h]

/-- Deleting one edge loses at most one face orbit. -/
theorem faceCard_le_deletedFaceCard_add_one
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart) :
    R.faceCard ≤
      (rotationSystemAfterDartDeletion R d).faceCard + 1 := by
  classical

  letI : Fintype (OldFaceExceptDeletedLeft R d) :=
    Fintype.ofFinite _

  letI : Fintype (rotationSystemAfterDartDeletion R d).Face :=
    RotationSystem.faceFintype (rotationSystemAfterDartDeletion R d)

  have hinj :
      Fintype.card (OldFaceExceptDeletedLeft R d) ≤
        Fintype.card (rotationSystemAfterDartDeletion R d).Face :=
    Fintype.card_le_of_injective
      (oldFaceExceptToDeletedFace R d)
      (oldFaceExceptToDeletedFace_injective R d)

  have hsplit :
      Fintype.card R.Face =
        Fintype.card (OldFaceExceptDeletedLeft R d) + 1 := by
    calc
      Fintype.card R.Face =
          Fintype.card (Option (OldFaceExceptDeletedLeft R d)) :=
        (Fintype.card_congr (optionOldFaceExceptEquiv R d)).symm
      _ = Fintype.card (OldFaceExceptDeletedLeft R d) + 1 := by
        simp

  unfold RotationSystem.faceCard
  omega

/-- The deleted graph has exactly one fewer edge than the host graph when the
removed pair is the edge of an actual dart. -/
theorem deletedEdgeCard_add_one
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (d : G.Dart) :
    (G.deleteEdges ({d.edge} : Set (Sym2 V))).edgeFinset.card + 1 =
      G.edgeFinset.card := by
  classical

  have hdelete :
      (G.deleteEdges ({d.edge} : Set (Sym2 V))).edgeFinset =
        G.edgeFinset.erase d.edge := by
    apply Finset.ext
    intro e
    simp only [
      SimpleGraph.mem_edgeFinset,
      SimpleGraph.edgeSet_deleteEdges,
      Set.mem_diff,
      Set.mem_singleton_iff,
      Finset.mem_erase
    ]
    constructor
    · rintro ⟨heG, hne⟩
      exact ⟨hne, heG⟩
    · rintro ⟨hne, heG⟩
      exact ⟨heG, hne⟩

  have hmem : d.edge ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr d.edge_mem

  calc
    (G.deleteEdges ({d.edge} : Set (Sym2 V))).edgeFinset.card + 1
        = (G.edgeFinset.erase d.edge).card + 1 := by
            rw [hdelete]
    _ = G.edgeFinset.card :=
      Finset.card_erase_add_one hmem

/-- Natural-number form of monotonicity of Euler characteristic under deleting
one actual edge.  Any nonpositivity inequality proved after deletion therefore
already held before deletion. -/
theorem eulerNonpositive_of_deletedEdge
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G)
    (d : G.Dart)
    (hdeleted :
      Fintype.card V +
          (rotationSystemAfterDartDeletion R d).faceCard ≤
        (G.deleteEdges ({d.edge} : Set (Sym2 V))).edgeFinset.card) :
    Fintype.card V + R.faceCard ≤ G.edgeFinset.card := by
  have hface := faceCard_le_deletedFaceCard_add_one R d
  have hedge := deletedEdgeCard_add_one d
  omega

/-- The one-edge inequality propagates a nonpositive Euler characteristic. -/
def OneEdgeEulerNonpositiveReductionPrinciple : Prop :=
  ∀ {V : Type u}
      [Fintype V] [DecidableEq V]
      {G : SimpleGraph V} [DecidableRel G.Adj]
      (R : RotationSystem G)
      (d : G.Dart),
    (Fintype.card V +
          (rotationSystemAfterDartDeletion R d).faceCard ≤
        (G.deleteEdges ({d.edge} : Set (Sym2 V))).edgeFinset.card) →
      Fintype.card V + R.faceCard ≤ G.edgeFinset.card

/-- The one-edge Euler reduction principle requires no additional
geometric hypothesis. -/
theorem oneEdgeEulerNonpositiveReductionPrinciple :
    OneEdgeEulerNonpositiveReductionPrinciple.{u} := by
  intro V instFV instDV G instAdj R d h
  exact eulerNonpositive_of_deletedEdge R d h

end OneEdgeRotation
end FiveColor
end GraphFormalization

/-!
## Realizing the two Kempe paths in the host

The inclusions from the bichromatic subgraphs preserve simplicity. The resulting host
paths avoid the deleted vertex and have disjoint supports.
-/

namespace GraphFormalization

universe u

open SimpleGraph

namespace FiveColor

variable {V : Type u} {G : SimpleGraph V}

namespace HostKempePath

variable {W : Type u} {H : SimpleGraph W} {x : W}

/-- The inclusion of a bichromatic graph in the original host graph.  Its
vertex map forgets first the bichromatic subtype and then the vertex-deletion
subtype. -/
def bichromaticToHostHom
    (C : (deleteVertexGraph H x).Coloring (Fin 5))
    (a b : Fin 5) :
    Kempe.bichromaticGraph C a b →g H where
  toFun := fun z => (z.1.1 : W)
  map_rel' := by
    intro y z hyz
    have hdel : (deleteVertexGraph H x).Adj y.1 z.1 := (Kempe.bichromaticGraph_adj C a b).mp hyz
    exact (deleteVertexGraph_adj (G := H) x).mp hdel

@[simp]
theorem bichromaticToHostHom_apply
    (C : (deleteVertexGraph H x).Coloring (Fin 5))
    (a b : Fin 5)
    (z : Kempe.BichromaticVertex C a b) :
    bichromaticToHostHom C a b z = (z.1.1 : W) :=
  rfl

/-- Forgetting the two subtype layers is injective. -/
theorem bichromaticToHostHom_injective
    (C : (deleteVertexGraph H x).Coloring (Fin 5))
    (a b : Fin 5) :
    Function.Injective (bichromaticToHostHom C a b) := by
  intro y z hyz
  apply Subtype.ext
  apply Subtype.ext
  exact hyz

/-- Host-graph form of one canonical Kempe path.  Besides simplicity, it keeps
the two facts needed for the alternating-pair argument: the path avoids the
deleted vertex and every vertex on it still belongs to the appropriate
bichromatic set in `H - x`. -/
def HasCanonicalHostPath
    [Fintype W] [DecidableRel H.Adj]
    (C : (deleteVertexGraph H x).Coloring (Fin 5))
    (hno : NoFreeFiveColorAt C)
    (hdeg : H.degree x ≤ 5)
    (a b : Fin 5) : Prop :=
  ∃ p : H.Walk
      (deletedNeighborOfColor C hno hdeg a : W)
      (deletedNeighborOfColor C hno hdeg b : W),
    p.IsPath ∧
      x ∉ p.support ∧
      ∀ z ∈ p.support,
        ∃ hz : z ≠ x,
          (⟨z, hz⟩ : DeletedVertex x) ∈
            Kempe.bichromaticVertices C a b

/-- An induced-graph Kempe path gives the corresponding simple host path. -/
theorem hasCanonicalHostPath_of_hasCanonicalKempePath
    [Fintype W] [DecidableEq W] [DecidableRel H.Adj]
    (C : (deleteVertexGraph H x).Coloring (Fin 5))
    (hno : NoFreeFiveColorAt C)
    (hdeg : H.degree x ≤ 5)
    (a b : Fin 5)
    (hpath : HasCanonicalKempePath C hno hdeg a b) :
    HasCanonicalHostPath C hno hdeg a b := by
  rcases hpath with ⟨ha, hb, p, hp⟩

  let f : Kempe.bichromaticGraph C a b →g H :=
    bichromaticToHostHom C a b

  let q : H.Walk
      (deletedNeighborOfColor C hno hdeg a : W)
      (deletedNeighborOfColor C hno hdeg b : W) :=
    p.map f

  refine ⟨q, ?_, ?_, ?_⟩

  · exact
      SimpleGraph.Walk.map_isPath_of_injective
        (bichromaticToHostHom_injective C a b) hp

  · intro hxq
    change x ∈ (p.map f).support at hxq
    rw [SimpleGraph.Walk.support_map] at hxq

    rcases List.mem_map.mp hxq with ⟨z, _hz, hzx⟩

    have hzx' : (z.1.1 : W) = x := by
      simpa [f] using hzx

    exact z.1.2 hzx'

  · intro z hzq
    change z ∈ (p.map f).support at hzq
    rw [SimpleGraph.Walk.support_map] at hzq

    rcases List.mem_map.mp hzq with ⟨y, _hy, hyz⟩

    have hyz' : (y.1.1 : W) = z := by
      simpa [f] using hyz

    have hzne : z ≠ x := by
      intro hzx
      exact y.1.2 (hyz'.trans hzx)

    refine ⟨hzne, ?_⟩

    have hySub :
        y.1 = (⟨z, hzne⟩ : DeletedVertex x) := by
      apply Subtype.ext
      exact hyz'

    simpa [hySub] using y.2

end HostKempePath

namespace CyclicFiveNeighbors

variable {W : Type u} {H : SimpleGraph W}
variable {R : RotationSystem H} {x : W}

/-- Pure host-graph data extracted from the two alternating Kempe paths.  No
colouring, Kempe component, or bichromatic subtype occurs in this structure. -/
structure InterlacedHostPathPairData
    (O : CyclicFiveNeighbors R x) where
  path02 : H.Walk (O.order 0).1 (O.order 2).1
  path13 : H.Walk (O.order 1).1 (O.order 3).1
  path02_isPath : path02.IsPath
  path13_isPath : path13.IsPath
  center_not_mem_path02 : x ∉ path02.support
  center_not_mem_path13 : x ∉ path13.support
  supports_disjoint :
    Disjoint
      {z : W | z ∈ path02.support}
      {z : W | z ∈ path13.support}

namespace InterlacedHostPathPairData

/-- Closing the first host path by its two incident spokes gives the first
closed walk through the centre. -/
def cycle02
    (O : CyclicFiveNeighbors R x)
    (P : InterlacedHostPathPairData O) :
    H.Walk x x :=
  (O.order 0).2.toWalk.append
    (P.path02.append (O.order 2).2.symm.toWalk)

/-- Closing the second host path by its two incident spokes gives the second
closed walk through the centre. -/
def cycle13
    (O : CyclicFiveNeighbors R x)
    (P : InterlacedHostPathPairData O) :
    H.Walk x x :=
  (O.order 1).2.toWalk.append
    (P.path13.append (O.order 3).2.symm.toWalk)

end InterlacedHostPathPairData

/-- The colouring-specific alternating pair always yields pure interlaced
simple paths in the host graph. -/
theorem exists_interlacedHostPathPairData_of_alternatingKempePathPair
    [Fintype W] [DecidableEq W] [DecidableRel H.Adj]
    (O : CyclicFiveNeighbors R x)
    (C : (deleteVertexGraph H x).Coloring (Fin 5))
    (hno : NoFreeFiveColorAt C)
    (hdeg : H.degree x ≤ 5)
    (hpair : O.AlternatingKempePathPair C hno hdeg) :
    Nonempty (InterlacedHostPathPairData O) := by
  rcases hpair with ⟨h02, h13⟩
  rcases
      HostKempePath.hasCanonicalHostPath_of_hasCanonicalKempePath
        C hno hdeg (O.color C 0) (O.color C 2) h02 with
    ⟨p02, hp02, hx02, hcolor02⟩
  rcases
      HostKempePath.hasCanonicalHostPath_of_hasCanonicalKempePath
        C hno hdeg (O.color C 1) (O.color C 3) h13 with
    ⟨p13, hp13, hx13, hcolor13⟩

  have h02left :
      (deletedNeighborOfColor C hno hdeg (O.color C 0) : W) =
        (O.order 0).1 := by
    simpa [neighborAsDeleted] using
      congrArg Subtype.val
        (O.deletedNeighborOfCyclicColor_eq C hno hdeg 0)
  have h02right :
      (deletedNeighborOfColor C hno hdeg (O.color C 2) : W) =
        (O.order 2).1 := by
    simpa [neighborAsDeleted] using
      congrArg Subtype.val
        (O.deletedNeighborOfCyclicColor_eq C hno hdeg 2)
  have h13left :
      (deletedNeighborOfColor C hno hdeg (O.color C 1) : W) =
        (O.order 1).1 := by
    simpa [neighborAsDeleted] using
      congrArg Subtype.val
        (O.deletedNeighborOfCyclicColor_eq C hno hdeg 1)
  have h13right :
      (deletedNeighborOfColor C hno hdeg (O.color C 3) : W) =
        (O.order 3).1 := by
    simpa [neighborAsDeleted] using
      congrArg Subtype.val
        (O.deletedNeighborOfCyclicColor_eq C hno hdeg 3)

  let q02 : H.Walk (O.order 0).1 (O.order 2).1 :=
    p02.copy h02left h02right
  let q13 : H.Walk (O.order 1).1 (O.order 3).1 :=
    p13.copy h13left h13right

  have hq02Path : q02.IsPath := by
    simpa [q02] using hp02
  have hq13Path : q13.IsPath := by
    simpa [q13] using hp13
  have hxq02 : x ∉ q02.support := by
    simpa [q02] using hx02
  have hxq13 : x ∉ q13.support := by
    simpa [q13] using hx13

  have hdisj :
      Disjoint
        {z : W | z ∈ q02.support}
        {z : W | z ∈ q13.support} := by
    rw [Set.disjoint_left]
    intro z hz02 hz13
    have hz02' : z ∈ p02.support := by
      simpa [q02] using hz02
    have hz13' : z ∈ p13.support := by
      simpa [q13] using hz13
    rcases hcolor02 z hz02' with ⟨hzx02, hzc02⟩
    rcases hcolor13 z hz13' with ⟨hzx13, hzc13⟩
    have hsame :
        (⟨z, hzx02⟩ : DeletedVertex x) =
          (⟨z, hzx13⟩ : DeletedVertex x) := by
      apply Subtype.ext
      rfl
    have hzc13' := hzc13
    rw [← hsame] at hzc13'
    exact
      Set.disjoint_left.mp
        (O.alternating_bichromaticVertices_disjoint C hno hdeg)
        hzc02 hzc13'

  exact
    ⟨{
      path02 := q02
      path13 := q13
      path02_isPath := hq02Path
      path13_isPath := hq13Path
      center_not_mem_path02 := hxq02
      center_not_mem_path13 := hxq13
      supports_disjoint := hdisj
    }⟩

end CyclicFiveNeighbors

/-- The Euler bound for two disjoint host paths with alternating endpoints. -/
def InterlacedHostPathEulerCharacteristicNonpositivePrinciple : Prop :=
  ∀ {W : Type u}
      [Fintype W] [DecidableEq W]
      {H : SimpleGraph W} [DecidableRel H.Adj]
      (R : RotationSystem H)
      (x : W) (hdeg : H.degree x = 5)
      (_P : CyclicFiveNeighbors.InterlacedHostPathPairData
        (cyclicFiveNeighborsOfDegreeEqFive R x hdeg)),
    H.Preconnected →
      Fintype.card W + R.faceCard ≤ H.edgeFinset.card

/-- The Euler bound for host paths implies the corresponding bound for Kempe paths. -/
theorem alternatingPathEulerCharacteristicNonpositive_of_interlacedHostPaths
    (hHost :
      InterlacedHostPathEulerCharacteristicNonpositivePrinciple.{u}) :
    AlternatingPathEulerCharacteristicNonpositivePrinciple.{u} := by
  intro W instFW instDW H instAdj R x hdeg C hno hconn hpair
  let O : CyclicFiveNeighbors R x :=
    cyclicFiveNeighborsOfDegreeEqFive R x hdeg
  obtain ⟨P⟩ :=
    CyclicFiveNeighbors.exists_interlacedHostPathPairData_of_alternatingKempePathPair
      O C hno (by omega) (by simpa [O] using hpair)
  exact hHost R x hdeg (by simpa [O] using P) hconn

/-- Five-colorability from edge deletion and the Euler bound for alternating host
paths. -/
theorem fiveColorable_of_singleEdgeDeletion_and_interlacedHostPathEuler
    (hSingle :
      FiveColorFiniteSubgraph.SingleEdgeDeletionComponentwisePrinciple.{u})
    (hHost :
      InterlacedHostPathEulerCharacteristicNonpositivePrinciple.{u})
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (P : ConnectedPlaneEmbedding G) :
    FiveColorable G := by
  exact
    fiveColorable_of_singleEdgeDeletion_and_eulerCharacteristic
      (V := V)
      (G := G)
      hSingle
      (alternatingPathEulerCharacteristicNonpositive_of_interlacedHostPaths
        hHost)
      P

end FiveColor
end GraphFormalization

/-!
## Two cycles through the central vertex

Close each host path through the central vertex. The resulting cycles meet only at
that vertex. For edge deletion it suffices to consider edges represented by darts.
-/

namespace GraphFormalization

universe u

open SimpleGraph

namespace FiveColor

namespace CyclicFiveNeighbors
namespace InterlacedHostPathPairData

variable {W : Type u} {H : SimpleGraph W}
variable {R : RotationSystem H} {x : W}

/-- Distinct cyclic positions give distinct underlying neighbours. -/
theorem order_val_ne_of_ne
    (O : CyclicFiveNeighbors R x)
    {i j : Fin 5}
    (hij : i ≠ j) :
    (O.order i).1 ≠ (O.order j).1 := by
  intro hval
  apply hij
  apply O.order.injective
  apply Subtype.ext
  exact hval

/-- No cyclic neighbour is the centre itself. -/
theorem order_val_ne_center
    (O : CyclicFiveNeighbors R x)
    (i : Fin 5) :
    (O.order i).1 ≠ x :=
  (O.order i).2.ne'

/-- The first host path followed by its final spoke is a simple path from
position `0` back to the centre. -/
def return02Path
    (O : CyclicFiveNeighbors R x)
    (P : InterlacedHostPathPairData O) :
    H.Path (O.order 0).1 x :=
  ⟨P.path02.concat (O.order 2).2.symm,
    P.path02_isPath.concat
      P.center_not_mem_path02
      (O.order 2).2.symm⟩

/-- The second host path followed by its final spoke is a simple path from
position `1` back to the centre. -/
def return13Path
    (O : CyclicFiveNeighbors R x)
    (P : InterlacedHostPathPairData O) :
    H.Path (O.order 1).1 x :=
  ⟨P.path13.concat (O.order 3).2.symm,
    P.path13_isPath.concat
      P.center_not_mem_path13
      (O.order 3).2.symm⟩

/-- No edge of the first internal path is incident with the centre. -/
theorem first_spoke_not_mem_path02_edges
    (O : CyclicFiveNeighbors R x)
    (P : InterlacedHostPathPairData O) :
    s(x, (O.order 0).1) ∉ P.path02.edges := by
  intro hedge
  apply P.center_not_mem_path02
  rw [SimpleGraph.Walk.mem_support_iff_exists_mem_edges]
  exact Or.inr ⟨s(x, (O.order 0).1), hedge, by simp⟩

/-- No edge of the second internal path is incident with the centre. -/
theorem first_spoke_not_mem_path13_edges
    (O : CyclicFiveNeighbors R x)
    (P : InterlacedHostPathPairData O) :
    s(x, (O.order 1).1) ∉ P.path13.edges := by
  intro hedge
  apply P.center_not_mem_path13
  rw [SimpleGraph.Walk.mem_support_iff_exists_mem_edges]
  exact Or.inr ⟨s(x, (O.order 1).1), hedge, by simp⟩

/-- The two spokes used to close the first path are different edges. -/
theorem spoke02_edge_ne
    (O : CyclicFiveNeighbors R x) :
    s(x, (O.order 0).1) ≠ s((O.order 2).1, x) := by
  intro hedge

  have hcases :
      (x = (O.order 2).1 ∧ (O.order 0).1 = x) ∨
        (O.order 0).1 = (O.order 2).1 := by
    simpa using hedge

  rcases hcases with hincident | hval
  · exact (O.order 2).2.ne hincident.1

  · have horder :
        O.order 0 = O.order 2 := by
      apply Subtype.ext
      exact hval

    have hindex : (0 : Fin 5) = 2 :=
      O.order.injective horder

    exact (by decide : (0 : Fin 5) ≠ 2) hindex

/-- The two spokes used to close the second path are different edges. -/
theorem spoke13_edge_ne
    (O : CyclicFiveNeighbors R x) :
    s(x, (O.order 1).1) ≠ s((O.order 3).1, x) := by
  intro hedge

  have hcases :
      (x = (O.order 3).1 ∧ (O.order 1).1 = x) ∨
        (O.order 1).1 = (O.order 3).1 := by
    simpa using hedge

  rcases hcases with hincident | hval
  · exact (O.order 3).2.ne hincident.1

  · have horder :
        O.order 1 = O.order 3 := by
      apply Subtype.ext
      exact hval

    have hindex : (1 : Fin 5) = 3 :=
      O.order.injective horder

    exact (by decide : (1 : Fin 5) ≠ 3) hindex

/-- The initial spoke of the first cycle is absent from the return path. -/
theorem first_spoke_not_mem_return02Path_edges
    (O : CyclicFiveNeighbors R x)
    (P : InterlacedHostPathPairData O) :
    s(x, (O.order 0).1) ∉
      ((return02Path O P : H.Path (O.order 0).1 x) :
        H.Walk (O.order 0).1 x).edges := by
  simp [return02Path,
    first_spoke_not_mem_path02_edges O P,
    spoke02_edge_ne O]

/-- The initial spoke of the second cycle is absent from the return path. -/
theorem first_spoke_not_mem_return13Path_edges
    (O : CyclicFiveNeighbors R x)
    (P : InterlacedHostPathPairData O) :
    s(x, (O.order 1).1) ∉
      ((return13Path O P : H.Path (O.order 1).1 x) :
        H.Walk (O.order 1).1 x).edges := by
  simp [return13Path,
    first_spoke_not_mem_path13_edges O P,
    spoke13_edge_ne O]

/-- The first closed walk is a cycle. -/
theorem cycle02_isCycle
    (O : CyclicFiveNeighbors R x)
    (P : InterlacedHostPathPairData O) :
    (P.cycle02 O).IsCycle := by
  simpa [cycle02, return02Path] using
    (SimpleGraph.Path.cons_isCycle
      (return02Path O P)
      (O.order 0).2
      (first_spoke_not_mem_return02Path_edges O P))

/-- The second closed walk is a cycle. -/
theorem cycle13_isCycle
    (O : CyclicFiveNeighbors R x)
    (P : InterlacedHostPathPairData O) :
    (P.cycle13 O).IsCycle := by
  simpa [cycle13, return13Path] using
    (SimpleGraph.Path.cons_isCycle
      (return13Path O P)
      (O.order 1).2
      (first_spoke_not_mem_return13Path_edges O P))

/-- Membership in the first cycle support is exactly membership in the first
host path, together with the centre. -/
@[simp]
theorem mem_cycle02_support_iff
    (O : CyclicFiveNeighbors R x)
    (P : InterlacedHostPathPairData O)
    (z : W) :
    z ∈ (P.cycle02 O).support ↔
      z = x ∨ z ∈ P.path02.support := by
  constructor
  · intro hz
    have hz' :
        z = x ∨
          z = (O.order 2).1 ∨
          z ∈ P.path02.support ∨
          z = x := by
      simpa [cycle02, or_left_comm, or_assoc] using hz

    rcases hz' with hzx | hz2 | hzpath | hzx
    · exact Or.inl hzx
    · right
      subst z
      exact P.path02.end_mem_support
    · exact Or.inr hzpath
    · exact Or.inl hzx

  · rintro (hzx | hzpath)
    · subst z
      exact (P.cycle02 O).start_mem_support
    · simp [cycle02, hzpath]


/-- Membership in the second cycle support is exactly membership in the second
host path, together with the centre. -/
@[simp]
theorem mem_cycle13_support_iff
    (O : CyclicFiveNeighbors R x)
    (P : InterlacedHostPathPairData O)
    (z : W) :
    z ∈ (P.cycle13 O).support ↔
      z = x ∨ z ∈ P.path13.support := by
  constructor
  · intro hz
    have hz' :
        z = x ∨
          z = (O.order 3).1 ∨
          z ∈ P.path13.support ∨
          z = x := by
      simpa [cycle13, or_left_comm, or_assoc] using hz

    rcases hz' with hzx | hz3 | hzpath | hzx
    · exact Or.inl hzx
    · right
      subst z
      exact P.path13.end_mem_support
    · exact Or.inr hzpath
    · exact Or.inl hzx

  · rintro (hzx | hzpath)
    · subst z
      exact (P.cycle13 O).start_mem_support
    · simp [cycle13, hzpath]

/-- The two interlaced cycles have exactly one common vertex: the centre. -/
theorem cycle_support_inter_eq_singleton
    (O : CyclicFiveNeighbors R x)
    (P : InterlacedHostPathPairData O) :
    {z : W | z ∈ (P.cycle02 O).support} ∩
        {z : W | z ∈ (P.cycle13 O).support} =
      ({x} : Set W) := by
  ext z
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq,
    Set.mem_singleton_iff, mem_cycle02_support_iff,
    mem_cycle13_support_iff]
  constructor
  · rintro ⟨hzx | hz02, hzx' | hz13⟩
    · exact hzx
    · exact hzx
    · exact hzx'
    · exact False.elim
        (Set.disjoint_left.mp P.supports_disjoint hz02 hz13)
  · intro hzx
    subst z
    exact ⟨Or.inl rfl, Or.inl rfl⟩

/-- The spanning host graph carried by the two fundamental cycles.  Vertices
outside the two paths are retained as isolated vertices; later the two-arm
forest is extended to a spanning tree before Euler counting. -/
def ribbonCycleSupportGraph
    (O : CyclicFiveNeighbors R x)
    (P : InterlacedHostPathPairData O) :
    SimpleGraph W :=
  (P.cycle02 O).toSubgraph.spanningCoe ⊔
    (P.cycle13 O).toSubgraph.spanningCoe

/-- The two-cycle support graph is a spanning subgraph of the host graph. -/
theorem ribbonCycleSupportGraph_le
    (O : CyclicFiveNeighbors R x)
    (P : InterlacedHostPathPairData O) :
    ribbonCycleSupportGraph O P ≤ H := by
  intro a b hab
  rw [ribbonCycleSupportGraph, SimpleGraph.sup_adj] at hab
  rcases hab with hab | hab
  · exact (P.cycle02 O).toSubgraph.adj_sub hab
  · exact (P.cycle13 O).toSubgraph.adj_sub hab

end InterlacedHostPathPairData
end CyclicFiveNeighbors

namespace FiveColorFiniteSubgraph

variable {V : Type u}

/-- Removing a pair which is not an edge changes nothing. -/
theorem deleteEdges_singleton_eq_self_of_not_mem
    [DecidableEq V]
    (G : SimpleGraph V)
    (e : Sym2 V)
    (he : e ∉ G.edgeSet) :
    G.deleteEdges ({e} : Set (Sym2 V)) = G := by
  apply (SimpleGraph.deleteEdges_eq_self).2
  rw [Set.disjoint_left]
  intro q hqG hqe
  have hqeq : q = e := by
    simpa using hqe
  subst q
  exact he hqG

/-- The non-edge branch of single-pair deletion preserves componentwise
planarity definitionally. -/
theorem componentwisePlane_deleteEdges_singleton_of_not_mem
    [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : Sym2 V)
    (he : e ∉ G.edgeSet)
    (hG : ComponentwisePlane G) :
    ComponentwisePlane (G.deleteEdges ({e} : Set (Sym2 V))) := by
  rw [deleteEdges_singleton_eq_self_of_not_mem G e he]
  exact hG

/-- Every actual graph edge has an orientation and hence is the edge of a
concrete dart. -/
theorem exists_dart_edge_eq_of_mem_edgeSet
    (G : SimpleGraph V)
    (e : Sym2 V)
    (he : e ∈ G.edgeSet) :
    ∃ d : G.Dart, d.edge = e := by
  revert he
  refine Sym2.inductionOn e ?_
  intro a b hab
  have hab' : G.Adj a b := by
    simpa using hab
  exact ⟨⟨(a, b), hab'⟩, rfl⟩

/-- It is enough to prove edge deletion for the edge of an actual dart; the
arbitrary-pair statement then follows by separating the non-edge branch. -/
def ActualDartDeletionComponentwisePrinciple : Prop :=
  ∀ {V : Type u}
      [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj]
      (d : G.Dart),
    ComponentwisePlane G →
      ComponentwisePlane
        (G.deleteEdges ({d.edge} : Set (Sym2 V)))

/-- The actual-dart formulation implies the original single-pair formulation. -/
theorem singleEdgeDeletionComponentwise_of_actualDart
    (hDart : ActualDartDeletionComponentwisePrinciple.{u}) :
    SingleEdgeDeletionComponentwisePrinciple.{u} := by
  intro V instFV instDV G instAdj e hG
  classical
  by_cases he : e ∈ G.edgeSet
  · obtain ⟨d, hd⟩ := exists_dart_edge_eq_of_mem_edgeSet G e he
    subst e
    exact hDart G d hG
  · exact componentwisePlane_deleteEdges_singleton_of_not_mem G e he hG

/-- Conversely, the original single-pair principle immediately supplies the
actual-dart case. -/
theorem actualDartDeletionComponentwise_of_singleEdge
    (hSingle : SingleEdgeDeletionComponentwisePrinciple.{u}) :
    ActualDartDeletionComponentwisePrinciple.{u} := by
  intro V instFV instDV G instAdj d hG
  exact hSingle G d.edge hG

/-- The dart and unordered-pair formulations of edge deletion are equivalent. -/
theorem singleEdgeDeletionComponentwise_iff_actualDart :
    SingleEdgeDeletionComponentwisePrinciple.{u} ↔
      ActualDartDeletionComponentwisePrinciple.{u} := by
  constructor
  · exact actualDartDeletionComponentwise_of_singleEdge
  · exact singleEdgeDeletionComponentwise_of_actualDart

end FiveColorFiniteSubgraph

end FiveColor
end GraphFormalization

/-!
### Iterated deletion

The indexed relation records each intermediate rotation so the Euler inequality can
be applied along the deletion sequence.
-/

namespace GraphFormalization

universe u

open SimpleGraph

namespace FiveColor
namespace OneEdgeRotation

variable {V : Type u}

/-- A finite sequence of actual-dart deletions together with the canonically
spliced rotation system at every stage. -/
inductive RotationDeletionReach
    [Fintype V] [DecidableEq V] :
    (G : SimpleGraph V) → RotationSystem G →
    (H : SimpleGraph V) → RotationSystem H → Prop
  | refl
      (G : SimpleGraph V)
      (R : RotationSystem G) :
      RotationDeletionReach G R G R
  | delete
      {G H : SimpleGraph V}
      {R : RotationSystem G}
      {S : RotationSystem H}
      [DecidableRel H.Adj]
      (h : RotationDeletionReach G R H S)
      (d : H.Dart) :
      RotationDeletionReach G R
        (H.deleteEdges ({d.edge} : Set (Sym2 V)))
        (rotationSystemAfterDartDeletion S d)

/-- The graph at the end of a deletion chain is a spanning subgraph of the
graph at the beginning. -/
theorem RotationDeletionReach.target_le_source
    [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V}
    {R : RotationSystem G}
    {S : RotationSystem H}
    (h : RotationDeletionReach G R H S) :
    H ≤ G := by
  induction h with
  | refl _ =>
      exact le_rfl

  | delete h d ih =>
      exact
        le_trans
          (SimpleGraph.deleteEdges_le
            (G := _)
            ({d.edge} : Set (Sym2 V)))
          ih


/-- Euler nonpositivity propagates backwards through every finite actual-dart
deletion chain. -/
theorem eulerNonpositive_of_rotationDeletionReach
    [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V}
    [instG : DecidableRel G.Adj]
    [instH : DecidableRel H.Adj]
    {R : RotationSystem G}
    {S : RotationSystem H}
    (h : RotationDeletionReach G R H S)
    (hfinal :
      Fintype.card V + S.faceCard ≤ H.edgeFinset.card) :
    Fintype.card V + R.faceCard ≤ G.edgeFinset.card := by
  revert instH

  induction h with
  | refl _ =>
      intro instH hfinal

      simpa only [
        RotationSystem.faceCard,
        ← Nat.card_eq_fintype_card,
        ← SimpleGraph.card_edgeSet
      ] using hfinal

  | delete h d ih =>
      intro instTarget hfinal

      apply ih

      apply eulerNonpositive_of_deletedEdge _ d

      simpa only [
        RotationSystem.faceCard,
        ← Nat.card_eq_fintype_card,
        ← SimpleGraph.card_edgeSet
      ] using hfinal

end OneEdgeRotation
end FiveColor
end GraphFormalization

/-!
### The deleted edge in the tree–cotree partition

The primal case removes an edge of the spanning tree. In the dual case, the partition
identifies the dual edge to contract when its incident faces merge.
-/

namespace GraphFormalization

universe u

open SimpleGraph

namespace FiveColor
namespace OneEdgeTreeCotree

variable {V : Type u} {G : SimpleGraph V}

/-- The host edge subtype attached to a dart. -/
def dartHostEdge (d : G.Dart) : G.edgeSet :=
  ⟨d.edge, d.edge_mem⟩

@[simp]
theorem dartHostEdge_val (d : G.Dart) :
    (dartHostEdge d : Sym2 V) = d.edge :=
  rfl

/-- If a dart edge belongs to the primal tree, the certificate partition sends
that very host edge to the corresponding primal-tree edge. -/
theorem edgePartition_eq_inl_of_mem_primal
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (hdT : d.edge ∈ T.primalTree.edgeSet) :
    T.edgePartition (dartHostEdge d) =
      Sum.inl (⟨d.edge, hdT⟩ : T.primalTree.edgeSet) := by
  let t : T.primalTree.edgeSet := ⟨d.edge, hdT⟩
  let e0 : G.edgeSet := T.edgePartition.symm (Sum.inl t)

  have hpart0 : T.edgePartition e0 = Sum.inl t := T.edgePartition.apply_symm_apply (Sum.inl t)

  have hval0 : (e0 : Sym2 V) = (t : Sym2 V) :=
    T.primal_part_preserves_edge e0 t hpart0

  have he0 : e0 = dartHostEdge d := by
    apply Subtype.ext
    simpa [e0, t, dartHostEdge] using hval0

  simpa [e0, t, he0] using hpart0

/-- An `inl` result of the edge partition implies that the underlying dart edge
really belongs to the primal tree. -/
theorem mem_primal_of_edgePartition_eq_inl
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (t : T.primalTree.edgeSet)
    (hpart : T.edgePartition (dartHostEdge d) = Sum.inl t) :
    d.edge ∈ T.primalTree.edgeSet := by
  have hedge : d.edge = (t : Sym2 V) := by
    simpa [dartHostEdge] using
      T.primal_part_preserves_edge (dartHostEdge d) t hpart
  simp [hedge]

/-- Exact characterization of the primal branch of the tree--cotree partition. -/
theorem dart_edge_mem_primal_iff_exists_partition_inl
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart) :
    d.edge ∈ T.primalTree.edgeSet ↔
      ∃ t : T.primalTree.edgeSet,
        T.edgePartition (dartHostEdge d) = Sum.inl t := by
  constructor
  · intro hdT
    exact ⟨⟨d.edge, hdT⟩,
      edgePartition_eq_inl_of_mem_primal R T d hdT⟩
  · rintro ⟨t, ht⟩
    exact mem_primal_of_edgePartition_eq_inl R T d t ht

/-- Every actual edge is classified by the certificate as either its primal
edge or a concrete dual-tree edge. -/
theorem dart_edge_partition_cases
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart) :
    (∃ t : T.primalTree.edgeSet,
        T.edgePartition (dartHostEdge d) = Sum.inl t) ∨
      (∃ t : T.dualTree.edgeSet,
        T.edgePartition (dartHostEdge d) = Sum.inr t) := by
  cases hpart : T.edgePartition (dartHostEdge d) with
  | inl t =>
      exact Or.inl ⟨t, rfl⟩
  | inr t =>
      exact Or.inr ⟨t, rfl⟩

/-- Convenient formulation of the two update branches: either the deleted edge
is a primal-tree edge, or its exact dual-tree edge is returned by the existing
certificate. -/
theorem primal_or_dual_partition
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart) :
    d.edge ∈ T.primalTree.edgeSet ∨
      ∃ t : T.dualTree.edgeSet,
        T.edgePartition (dartHostEdge d) = Sum.inr t := by
  rcases dart_edge_partition_cases R T d with hprimal | hdual
  · exact Or.inl
      ((dart_edge_mem_primal_iff_exists_partition_inl R T d).2 hprimal)
  · exact Or.inr hdual

/-- In the dual branch, the returned dual-tree edge is exactly the pair of old
faces incident with some orientation of the deleted host edge. -/
theorem dual_partition_gives_incident_face_edge
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (t : T.dualTree.edgeSet)
    (hpart : T.edgePartition (dartHostEdge d) = Sum.inr t) :
    ∃ q : G.Dart,
      q.edge = d.edge ∧
      (t : Sym2 R.Face) =
        s(R.faceOfDart q, R.faceOfDart q.symm) := by
  simpa [dartHostEdge] using
    T.dual_part_is_face_edge (dartHostEdge d) t hpart

end OneEdgeTreeCotree
end FiveColor
end GraphFormalization

/-!
## Updating the tree–cotree partition

Restrict the edge partition to the surviving host edges. A primal deletion leaves a
spanning forest, which extends to a tree on each component. Each added edge comes
from the old dual part. A dual deletion leaves the primal tree intact.
-/

namespace GraphFormalization

universe u

open SimpleGraph

namespace FiveColor
namespace OneEdgeTreeCotree

variable {V : Type u} {G : SimpleGraph V}

variable {R : RotationSystem G}
/-- The graph obtained by deleting the unoriented edge carried by `d`. -/
abbrev DeletedHostGraph (G : SimpleGraph V) (d : G.Dart) : SimpleGraph V :=
  G.deleteEdges ({d.edge} : Set (Sym2 V))

/-! ### Restricting an equivalence away from one point -/

/-- Restrict an equivalence to the complements of one corresponding point. -/
def equivAwayPoint
    {α β : Type*}
    (E : α ≃ β)
    (a0 : α) :
    {a : α // a ≠ a0} ≃ {b : β // b ≠ E a0} :=
  E.subtypeEquiv (fun a => by
    constructor
    · intro ha hEq
      exact ha (E.injective hEq)
    · intro hEa hEq
      exact hEa (congrArg E hEq))

/-- Removing an `inl` point from a sum removes exactly that point from the left
summand. -/
def sumAwayInlEquiv
    {α β : Type*}
    (a0 : α) :
    {z : α ⊕ β // z ≠ Sum.inl a0} ≃
      ({a : α // a ≠ a0} ⊕ β) where

  toFun
    | ⟨Sum.inl a, h⟩ =>
        Sum.inl
          ⟨a, by
            intro ha
            apply h
            exact congrArg Sum.inl ha⟩
    | ⟨Sum.inr b, _⟩ =>
        Sum.inr b

  invFun
    | Sum.inl ⟨a, ha⟩ =>
        ⟨Sum.inl a, by
          intro hEq
          exact ha (Sum.inl.inj hEq)⟩
    | Sum.inr b =>
        ⟨Sum.inr b, by
          intro hEq
          cases hEq⟩

  left_inv
    | ⟨Sum.inl a, h⟩ => by
        rfl
    | ⟨Sum.inr b, h⟩ => by
        rfl

  right_inv
    | Sum.inl ⟨a, ha⟩ => by
        rfl
    | Sum.inr b => by
        rfl

/-- Removing an `inr` point from a sum removes exactly that point from the
right summand. -/
def sumAwayInrEquiv
    {α β : Type*}
    (b0 : β) :
    {z : α ⊕ β // z ≠ Sum.inr b0} ≃
      (α ⊕ {b : β // b ≠ b0}) where

  toFun
    | ⟨Sum.inl a, _⟩ =>
        Sum.inl a
    | ⟨Sum.inr b, h⟩ =>
        Sum.inr
          ⟨b, by
            intro hb
            apply h
            exact congrArg
              (fun x : β => (Sum.inr x : α ⊕ β))
              hb⟩

  invFun
    | Sum.inl a =>
        ⟨Sum.inl a, by
          intro hEq
          cases hEq⟩
    | Sum.inr ⟨b, hb⟩ =>
        ⟨Sum.inr b, by
          intro hEq
          exact hb (Sum.inr.inj hEq)⟩

  left_inv
    | ⟨Sum.inl a, h⟩ => by
        rfl
    | ⟨Sum.inr b, h⟩ => by
        rfl

  right_inv
    | Sum.inl a => by
        rfl
    | Sum.inr ⟨b, hb⟩ => by
        rfl

/-! ### The deleted graph edge set is the old edge set minus one point -/

/-- Exact edge-subtype equivalence between the one-edge-deleted graph and the
old host edge subtype with `dartHostEdge d` removed. -/
noncomputable def deletedHostEdgeSetEquiv
    [DecidableEq V]
    (G : SimpleGraph V)
    (d : G.Dart) :
    (DeletedHostGraph G d).edgeSet ≃
      {e : G.edgeSet // e ≠ dartHostEdge d} where
  toFun e := by
    have he :
        (e : Sym2 V) ∈ G.edgeSet ∧ (e : Sym2 V) ≠ d.edge := by
      simpa only [DeletedHostGraph, SimpleGraph.edgeSet_deleteEdges,
        Set.mem_diff, Set.mem_singleton_iff] using e.2
    refine ⟨⟨(e : Sym2 V), he.1⟩, ?_⟩
    intro hEq
    apply he.2
    exact congrArg Subtype.val hEq
  invFun e := by
    have hne : (e.1 : Sym2 V) ≠ d.edge := by
      intro hEq
      apply e.2
      apply Subtype.ext
      simpa [dartHostEdge] using hEq
    exact ⟨(e.1 : Sym2 V), by
      simpa only [DeletedHostGraph, SimpleGraph.edgeSet_deleteEdges,
        Set.mem_diff, Set.mem_singleton_iff] using
          And.intro e.1.2 hne⟩
  left_inv e := by
    apply Subtype.ext
    rfl
  right_inv e := by
    apply Subtype.ext
    apply Subtype.ext
    rfl

/-- First restrict the old tree--cotree edge partition away from the deleted
host edge. -/
noncomputable def survivingOldPartition
    [DecidableEq V]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart) :
    (DeletedHostGraph G d).edgeSet ≃
      {z : T.primalTree.edgeSet ⊕ T.dualTree.edgeSet //
        z ≠ T.edgePartition (dartHostEdge d)} :=
  (deletedHostEdgeSetEquiv G d).trans
    (equivAwayPoint T.edgePartition (dartHostEdge d))

/-- Exact raw surviving partition in the primal-deletion branch.  The deleted
primal edge is absent from the left summand; the old dual-edge subtype is left
unchanged at this stage. -/
noncomputable def primalBranchSurvivingPartition
    [DecidableEq V]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (td : T.primalTree.edgeSet)
    (hpart : T.edgePartition (dartHostEdge d) = Sum.inl td) :
    (DeletedHostGraph G d).edgeSet ≃
      ({t : T.primalTree.edgeSet // t ≠ td} ⊕ T.dualTree.edgeSet) :=
  (survivingOldPartition R T d).trans
    ((Equiv.subtypeEquivRight (fun z => by
        rw [hpart])).trans
      (sumAwayInlEquiv td))

/-- Exact raw surviving partition in the dual-deletion branch.  The old primal
edge subtype is unchanged and the distinguished dual edge is removed from the
right summand. -/
noncomputable def dualBranchSurvivingPartition
    [DecidableEq V]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (td : T.dualTree.edgeSet)
    (hpart : T.edgePartition (dartHostEdge d) = Sum.inr td) :
    (DeletedHostGraph G d).edgeSet ≃
      (T.primalTree.edgeSet ⊕
        {t : T.dualTree.edgeSet // t ≠ td}) :=
  (survivingOldPartition R T d).trans
    ((Equiv.subtypeEquivRight (fun z => by
        rw [hpart])).trans
      (sumAwayInrEquiv td))

/-! ### The surviving primal forest -/

/-- Delete the distinguished edge from the old primal spanning tree.  In the
dual branch this graph is definitionally the old tree; in the primal branch it
is the two-piece forest obtained by cutting the tree edge. -/
def deletedPrimalForest
    (T : R.TreeCotreeCertificate)
    (d : G.Dart) : SimpleGraph V :=
  T.primalTree.deleteEdges ({d.edge} : Set (Sym2 V))

/-- The surviving old primal forest is a subgraph of the deleted host graph. -/
theorem deletedPrimalForest_le_deletedHost
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart) :
    deletedPrimalForest T d ≤ DeletedHostGraph G d := by
  intro a b hab
  rw [deletedPrimalForest, SimpleGraph.deleteEdges_adj] at hab
  rw [DeletedHostGraph, SimpleGraph.deleteEdges_adj]
  exact ⟨T.primalTree_le hab.1, hab.2⟩

theorem deletedPrimalForest_isAcyclic
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart) :
    (deletedPrimalForest T d).IsAcyclic :=
  T.primalTree_isTree.isAcyclic.anti
    (SimpleGraph.deleteEdges_le
      ({d.edge} : Set (Sym2 V)))

/-- If the deleted edge was not primal, deleting it from the primal tree changes
nothing. -/
theorem deletedPrimalForest_eq_primalTree_of_not_mem
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (hd : d.edge ∉ T.primalTree.edgeSet) :
    deletedPrimalForest T d = T.primalTree := by
  rw [deletedPrimalForest]
  apply (SimpleGraph.deleteEdges_eq_self).2
  rw [Set.disjoint_left]
  intro e heT heDel
  have heq : e = d.edge := by
    simpa using heDel
  subst e
  exact hd heT

/-- In the non-primal branch the old primal tree embeds unchanged into the
deleted host graph. -/
theorem primalTree_le_deletedHost_of_not_mem
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (hd : d.edge ∉ T.primalTree.edgeSet) :
    T.primalTree ≤ DeletedHostGraph G d := by
  rw [← deletedPrimalForest_eq_primalTree_of_not_mem R T d hd]
  exact deletedPrimalForest_le_deletedHost R T d

/-- A dual classification excludes membership of the deleted edge in the old
primal tree. -/
theorem not_mem_primal_of_dual_partition
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (td : T.dualTree.edgeSet)
    (hpart : T.edgePartition (dartHostEdge d) = Sum.inr td) :
    d.edge ∉ T.primalTree.edgeSet := by
  intro hd
  have hleft := edgePartition_eq_inl_of_mem_primal R T d hd
  rw [hpart] at hleft
  cases hleft

/-- The dual-deletion branch cannot disconnect the host graph: the old primal
spanning tree survives inside the deleted graph. -/
theorem deletedHost_connected_of_dual_partition
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (td : T.dualTree.edgeSet)
    (hpart : T.edgePartition (dartHostEdge d) = Sum.inr td) :
    (DeletedHostGraph G d).Connected := by
  apply SimpleGraph.Connected.mono
    (primalTree_le_deletedHost_of_not_mem R T d
      (not_mem_primal_of_dual_partition R T d td hpart))
  exact T.primalTree_isTree.connected

/-- Consequently the dual branch has only one connected component. -/
theorem deletedHost_subsingleton_components_of_dual_partition
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (td : T.dualTree.edgeSet)
    (hpart : T.edgePartition (dartHostEdge d) = Sum.inr td) :
    Subsingleton (DeletedHostGraph G d).ConnectedComponent :=
  (deletedHost_connected_of_dual_partition R T d td hpart).preconnected.subsingleton_connectedComponent

/-- The dual edge removed in the dual branch joins two distinct old face
vertices.  This is the concrete edge that must be contracted by the face merge. -/
theorem dual_partition_gives_distinct_incident_faces
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (td : T.dualTree.edgeSet)
    (hpart : T.edgePartition (dartHostEdge d) = Sum.inr td) :
    ∃ q : G.Dart,
      q.edge = d.edge ∧
      R.faceOfDart q ≠ R.faceOfDart q.symm := by
  obtain ⟨q, hqedge, htd⟩ :=
    dual_partition_gives_incident_face_edge R T d td hpart
  refine ⟨q, hqedge, ?_⟩
  have hedge :
      s(R.faceOfDart q, R.faceOfDart q.symm) ∈
        T.dualTree.edgeSet := by
    rw [← htd]
    exact td.2
  have hadj :
      T.dualTree.Adj (R.faceOfDart q) (R.faceOfDart q.symm) := by
    simpa using hedge
  exact hadj.ne

/-! ### Constructing a primal spanning tree in every new component -/

/-- Restrict the surviving old primal forest to one connected component of the
deleted host graph. -/
def deletedComponentPrimalForest
    [DecidableEq V]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (c : (DeletedHostGraph G d).ConnectedComponent) :
    SimpleGraph c :=
  SimpleGraph.induce (c : Set V) (deletedPrimalForest T d)

/-- The componentwise old forest lies in the corresponding deleted-host
component graph. -/
theorem deletedComponentPrimalForest_le
    [DecidableEq V]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (c : (DeletedHostGraph G d).ConnectedComponent) :
    deletedComponentPrimalForest R T d c ≤ c.toSimpleGraph := by
  intro a b hab
  change (deletedPrimalForest T d).Adj (a : V) (b : V) at hab
  change (DeletedHostGraph G d).Adj (a : V) (b : V)
  exact deletedPrimalForest_le_deletedHost R T d hab

/-- The componentwise old primal forest remains acyclic. -/
theorem deletedComponentPrimalForest_isAcyclic
    [DecidableEq V]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (c : (DeletedHostGraph G d).ConnectedComponent) :
    (deletedComponentPrimalForest R T d c).IsAcyclic :=
      (deletedPrimalForest_isAcyclic R T d).induce (c : Set V)

/-- Concrete data for the new primal tree on one connected component.  The
chosen tree contains every surviving old primal edge in that component. -/
structure DeletedComponentPrimalTreeData
    [DecidableEq V]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (c : (DeletedHostGraph G d).ConnectedComponent) where
  tree : SimpleGraph c
  oldForest_le : deletedComponentPrimalForest R T d c ≤ tree
  tree_le : tree ≤ c.toSimpleGraph
  tree_isTree : tree.IsTree

/-- Extend the restricted old primal forest to an actual spanning tree of the
new connected component.  This is the constructive primal update needed in the
bridge/primal branch. -/
noncomputable def deletedComponentPrimalTreeData
    [DecidableEq V]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (c : (DeletedHostGraph G d).ConnectedComponent) :
    DeletedComponentPrimalTreeData R T d c := by
  classical
  exact Classical.choice
    (show Nonempty (DeletedComponentPrimalTreeData R T d c) from by
      obtain ⟨F, hOldF, hFle, hTree⟩ :=
        c.connected_toSimpleGraph.exists_isTree_le_of_le_of_isAcyclic
          (deletedComponentPrimalForest_le R T d c)
          (deletedComponentPrimalForest_isAcyclic R T d c)
      exact ⟨
        { tree := F
          oldForest_le := hOldF
          tree_le := hFle
          tree_isTree := hTree }⟩)

/-- The selected component tree really is a subgraph of the component host. -/
theorem deletedComponentPrimalTree_le
    [DecidableEq V]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (c : (DeletedHostGraph G d).ConnectedComponent) :
    (deletedComponentPrimalTreeData R T d c).tree ≤ c.toSimpleGraph :=
  (deletedComponentPrimalTreeData R T d c).tree_le

/-- The selected tree spans its component. -/
theorem deletedComponentPrimalTree_isTree
    [DecidableEq V]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (c : (DeletedHostGraph G d).ConnectedComponent) :
    (deletedComponentPrimalTreeData R T d c).tree.IsTree :=
  (deletedComponentPrimalTreeData R T d c).tree_isTree

/-- Every surviving old primal edge in a new component remains in the selected
component tree. -/
theorem deletedComponentOldForest_le_tree
    [DecidableEq V]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (c : (DeletedHostGraph G d).ConnectedComponent) :
    deletedComponentPrimalForest R T d c ≤
      (deletedComponentPrimalTreeData R T d c).tree :=
  (deletedComponentPrimalTreeData R T d c).oldForest_le

/-! ### Every promoted component-tree edge comes from the old dual side -/

/-- Regard an edge of the selected component tree as an edge of the old host
graph. The construction first uses `tree_le` to reach the deleted component,
then the canonical component homomorphism, and finally `deleteEdges_le`. -/
noncomputable def oldHostEdgeOfComponentTreeAdj
    [DecidableEq V]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (c : (DeletedHostGraph G d).ConnectedComponent)
    {a b : c}
    (hab : (deletedComponentPrimalTreeData R T d c).tree.Adj a b) :
    G.edgeSet := by
  have habComponent : c.toSimpleGraph.Adj a b :=
    (deletedComponentPrimalTreeData R T d c).tree_le hab

  have habDeleted :
      (DeletedHostGraph G d).Adj (a : V) (b : V) := c.toSimpleGraph_hom.map_adj habComponent

  have hDeleted_le :
      DeletedHostGraph G d ≤ G := by
    simp

  have habOld : G.Adj (a : V) (b : V) :=
    hDeleted_le habDeleted

  exact ⟨s((a : V), (b : V)), by
    simpa using habOld⟩

@[simp]
theorem oldHostEdgeOfComponentTreeAdj_val
    [DecidableEq V]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (c : (DeletedHostGraph G d).ConnectedComponent)
    {a b : c}
    (hab : (deletedComponentPrimalTreeData R T d c).tree.Adj a b) :
    (oldHostEdgeOfComponentTreeAdj R T d c hab : Sym2 V) =
      s((a : V), (b : V)) :=
  rfl

/-- If an edge of the selected component tree was not already in the restricted
old primal forest, then its underlying old host edge cannot have been primal. -/
theorem promotedComponentTreeAdj_not_oldPrimal
    [DecidableEq V]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (c : (DeletedHostGraph G d).ConnectedComponent)
    {a b : c}
    (hab : (deletedComponentPrimalTreeData R T d c).tree.Adj a b)
    (hpromoted :
      ¬ (deletedComponentPrimalForest R T d c).Adj a b) :
    ¬ T.primalTree.Adj (a : V) (b : V) := by
  intro habOldPrimal
  apply hpromoted

  change (deletedPrimalForest T d).Adj (a : V) (b : V)
  rw [deletedPrimalForest, SimpleGraph.deleteEdges_adj]
  refine ⟨habOldPrimal, ?_⟩

  have habComponent : c.toSimpleGraph.Adj a b :=
    (deletedComponentPrimalTreeData R T d c).tree_le hab

  have habDeleted :
      (DeletedHostGraph G d).Adj (a : V) (b : V) := c.toSimpleGraph_hom.map_adj habComponent

  change
    (G.deleteEdges ({d.edge} : Set (Sym2 V))).Adj
      (a : V) (b : V)
    at habDeleted

  rw [SimpleGraph.deleteEdges_adj] at habDeleted
  exact habDeleted.2

/-- The exact old-certificate classification of every promoted component-tree
edge is `inr`.  This is the tree--cotree exchange datum needed later: every edge
added to repair a primal component is removed from the corresponding old dual
side. -/
theorem promotedComponentTreeAdj_partition_isDual
    [DecidableEq V]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (c : (DeletedHostGraph G d).ConnectedComponent)
    {a b : c}
    (hab : (deletedComponentPrimalTreeData R T d c).tree.Adj a b)
    (hpromoted :
      ¬ (deletedComponentPrimalForest R T d c).Adj a b) :
    ∃ td : T.dualTree.edgeSet,
      T.edgePartition
          (oldHostEdgeOfComponentTreeAdj R T d c hab) =
        Sum.inr td := by
  cases hpart :
      T.edgePartition
        (oldHostEdgeOfComponentTreeAdj R T d c hab) with
  | inl tp =>
      exfalso
      apply promotedComponentTreeAdj_not_oldPrimal
        R T d c hab hpromoted

      have hval :
          (oldHostEdgeOfComponentTreeAdj R T d c hab : Sym2 V) =
            (tp : Sym2 V) :=
        T.primal_part_preserves_edge
          (oldHostEdgeOfComponentTreeAdj R T d c hab) tp hpart

      have hmem :
          (oldHostEdgeOfComponentTreeAdj R T d c hab : Sym2 V) ∈
            T.primalTree.edgeSet := by
        rw [hval]
        exact tp.2

      simpa using hmem

  | inr td =>
      exact ⟨td, rfl⟩

/-- The promoted edge also comes with its old geometric face-pair witness. -/
theorem promotedComponentTreeAdj_gives_oldFaceEdge
    [DecidableEq V]
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (c : (DeletedHostGraph G d).ConnectedComponent)
    {a b : c}
    (hab : (deletedComponentPrimalTreeData R T d c).tree.Adj a b)
    (hpromoted :
      ¬ (deletedComponentPrimalForest R T d c).Adj a b) :
    ∃ (td : T.dualTree.edgeSet) (q : G.Dart),
      q.edge =
          (oldHostEdgeOfComponentTreeAdj R T d c hab : Sym2 V) ∧
      (td : Sym2 R.Face) =
        s(R.faceOfDart q, R.faceOfDart q.symm) := by
  obtain ⟨td, htd⟩ :=
    promotedComponentTreeAdj_partition_isDual
      R T d c hab hpromoted
  obtain ⟨q, hqedge, hqfaces⟩ :=
    T.dual_part_is_face_edge
      (oldHostEdgeOfComponentTreeAdj R T d c hab) td htd
  exact ⟨td, q, hqedge, hqfaces⟩

/-- In the dual branch no primal-tree repair is needed: the surviving old
primal forest is itself still a spanning tree of the deleted host graph. -/
theorem deletedPrimalForest_isTree_of_dual_partition
    (R : RotationSystem G)
    (T : R.TreeCotreeCertificate)
    (d : G.Dart)
    (td : T.dualTree.edgeSet)
    (hpart : T.edgePartition (dartHostEdge d) = Sum.inr td) :
    (deletedPrimalForest T d).IsTree := by
  rw [deletedPrimalForest_eq_primalTree_of_not_mem R T d
    (not_mem_primal_of_dual_partition R T d td hpart)]
  exact T.primalTree_isTree

end OneEdgeTreeCotree
end FiveColor
end GraphFormalization
