import GraphFormalization.Foundations.Basic

/-!
# Kempe interchange

Swapping two colors on one bichromatic component preserves properness. On an edge
leaving this component, the outside endpoint has neither selected color.
-/

namespace GraphFormalization

universe u v

open SimpleGraph

namespace Kempe

variable {V : Type u} {α : Type v} {G : SimpleGraph V}

/-! ## The bichromatic induced graph -/

/-- The vertices whose color is one of the two selected colors. -/
def bichromaticVertices
    (C : G.Coloring α) (a b : α) : Set V :=
  {x | C x = a ∨ C x = b}

@[simp]
theorem mem_bichromaticVertices
    (C : G.Coloring α) (a b : α) (x : V) :
    x ∈ bichromaticVertices C a b ↔ C x = a ∨ C x = b :=
  Iff.rfl

/-- The vertex type of the bichromatic induced subgraph. -/
abbrev BichromaticVertex
    (C : G.Coloring α) (a b : α) : Type u :=
  ↥(bichromaticVertices C a b)

/--
The subgraph induced by the vertices colored `a` or `b`.

This graph contains exactly the vertices of the two selected colors.
In particular, it has no isolated components
coming from vertices of other colors.
-/
abbrev bichromaticGraph
    (C : G.Coloring α) (a b : α) :
    SimpleGraph (BichromaticVertex C a b) :=
  SimpleGraph.induce (bichromaticVertices C a b) G

@[simp]
theorem bichromaticGraph_adj
    (C : G.Coloring α) (a b : α)
    {x y : BichromaticVertex C a b} :
    (bichromaticGraph C a b).Adj x y ↔ G.Adj (x : V) (y : V) :=
  SimpleGraph.induce_adj

/-- A connected component of the induced bichromatic graph. -/
abbrev Component
    (C : G.Coloring α) (a b : α) : Type u :=
  (bichromaticGraph C a b).ConnectedComponent

/--
The vertices of a Kempe component, viewed again as vertices of the original
graph `G`.
-/
def componentCarrier
    (C : G.Coloring α) (a b : α)
    (K : Component C a b) : Set V :=
  {x | ∃ hx : x ∈ bichromaticVertices C a b,
      (⟨x, hx⟩ : BichromaticVertex C a b) ∈ K}

@[simp]
theorem mem_componentCarrier
    (C : G.Coloring α) (a b : α)
    (K : Component C a b) (x : V) :
    x ∈ componentCarrier C a b K ↔
      ∃ hx : x ∈ bichromaticVertices C a b,
        (⟨x, hx⟩ : BichromaticVertex C a b) ∈ K :=
  Iff.rfl

/-- Every vertex in a Kempe component has color `a` or color `b`. -/
theorem color_eq_left_or_right_of_mem_component
    (C : G.Coloring α) (a b : α)
    (K : Component C a b)
    {x : V}
    (hx : x ∈ componentCarrier C a b K) :
    C x = a ∨ C x = b := by
  rcases hx with ⟨hxColor, _⟩
  exact hxColor

/-- The carrier of every Kempe component is nonempty. -/
theorem componentCarrier_nonempty
    (C : G.Coloring α) (a b : α)
    (K : Component C a b) :
    (componentCarrier C a b K).Nonempty := by
  rcases K.nonempty_supp with ⟨x, hxK⟩
  exact ⟨x.1, x.2, hxK⟩

/--
Membership in a fixed Kempe component is constant across an original edge
whose two endpoints both have one of the selected colors.
-/
theorem mem_componentCarrier_iff_of_adj
    (C : G.Coloring α) (a b : α)
    (K : Component C a b)
    {x y : V}
    (hxy : G.Adj x y)
    (hxColor : C x = a ∨ C x = b)
    (hyColor : C y = a ∨ C y = b) :
    x ∈ componentCarrier C a b K ↔
      y ∈ componentCarrier C a b K := by
  constructor
  · rintro ⟨hxColor', hxK⟩
    have hxy' :
        (bichromaticGraph C a b).Adj
          (⟨x, hxColor'⟩ : BichromaticVertex C a b)
          (⟨y, hyColor⟩ : BichromaticVertex C a b) := SimpleGraph.induce_adj.mpr hxy
    exact ⟨hyColor, (K.mem_supp_congr_adj hxy').mp hxK⟩
  · rintro ⟨hyColor', hyK⟩
    have hxy' :
        (bichromaticGraph C a b).Adj
          (⟨x, hxColor⟩ : BichromaticVertex C a b)
          (⟨y, hyColor'⟩ : BichromaticVertex C a b) := SimpleGraph.induce_adj.mpr hxy
    exact ⟨hxColor, (K.mem_supp_congr_adj hxy').mpr hyK⟩

/-- Vertices of a common Kempe component are reachable in the bichromatic induced
graph. -/
theorem reachable_of_mem_componentCarrier
    (C : G.Coloring α) (a b : α)
    (K : Component C a b)
    {x y : V}
    (hx : x ∈ componentCarrier C a b K)
    (hy : y ∈ componentCarrier C a b K) :
    ∃ (hxColor : x ∈ bichromaticVertices C a b)
      (hyColor : y ∈ bichromaticVertices C a b),
      (bichromaticGraph C a b).Reachable
        (⟨x, hxColor⟩ : BichromaticVertex C a b)
        (⟨y, hyColor⟩ : BichromaticVertex C a b) := by
  rcases hx with ⟨hxColor, hxK⟩
  rcases hy with ⟨hyColor, hyK⟩
  exact ⟨hxColor, hyColor, K.reachable_of_mem_supp hxK hyK⟩

/--
Two vertices in the same Kempe component are joined by a simple path in the
bichromatic induced graph.
-/
theorem exists_bichromaticPath_of_mem_componentCarrier
    (C : G.Coloring α) (a b : α)
    (K : Component C a b)
    {x y : V}
    (hx : x ∈ componentCarrier C a b K)
    (hy : y ∈ componentCarrier C a b K) :
    ∃ (hxColor : x ∈ bichromaticVertices C a b)
      (hyColor : y ∈ bichromaticVertices C a b)
      (p : (bichromaticGraph C a b).Walk
        (⟨x, hxColor⟩ : BichromaticVertex C a b)
        (⟨y, hyColor⟩ : BichromaticVertex C a b)),
      p.IsPath := by
  rcases reachable_of_mem_componentCarrier C a b K hx hy with
    ⟨hxColor, hyColor, hreach⟩
  rcases hreach.exists_isPath with ⟨p, hp⟩
  exact ⟨hxColor, hyColor, p, hp⟩

/-! ## Components generated by a specified bichromatic vertex -/

/-- The Kempe component containing a specified bichromatic vertex. -/
def componentOf
    (C : G.Coloring α) (a b : α)
    (x : V) (hx : x ∈ bichromaticVertices C a b) :
    Component C a b :=
  (bichromaticGraph C a b).connectedComponentMk
    (⟨x, hx⟩ : BichromaticVertex C a b)

/-- The generating vertex belongs to its Kempe component. -/
@[simp]
theorem mem_componentCarrier_componentOf
    (C : G.Coloring α) (a b : α)
    (x : V) (hx : x ∈ bichromaticVertices C a b) :
    x ∈ componentCarrier C a b (componentOf C a b x hx) :=
      ⟨hx, SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩

/-! ## The recoloring construction -/

/--
The color assigned at a vertex after interchanging `a` and `b` on `K`.
-/
noncomputable def swapOnComponent
    [DecidableEq α]
    (C : G.Coloring α) (a b : α)
    (K : Component C a b) : V → α := by
  classical
  exact fun x =>
    if x ∈ componentCarrier C a b K then
      Equiv.swap a b (C x)
    else
      C x

@[simp]
theorem swapOnComponent_of_mem
    [DecidableEq α]
    (C : G.Coloring α) (a b : α)
    (K : Component C a b)
    {x : V}
    (hx : x ∈ componentCarrier C a b K) :
    swapOnComponent C a b K x = Equiv.swap a b (C x) := by
  classical
  simp [swapOnComponent, hx]

@[simp]
theorem swapOnComponent_of_not_mem
    [DecidableEq α]
    (C : G.Coloring α) (a b : α)
    (K : Component C a b)
    {x : V}
    (hx : x ∉ componentCarrier C a b K) :
    swapOnComponent C a b K x = C x := by
  classical
  simp [swapOnComponent, hx]

/--
Across an edge leaving a Kempe component, the swapped color at the inside
endpoint differs from the unchanged color at the outside endpoint.
-/
theorem swapped_color_ne_of_mem_not_mem
    [DecidableEq α]
    (C : G.Coloring α) (a b : α)
    (K : Component C a b)
    {x y : V}
    (hxy : G.Adj x y)
    (hx : x ∈ componentCarrier C a b K)
    (hy : y ∉ componentCarrier C a b K) :
    Equiv.swap a b (C x) ≠ C y := by
  intro hEq
  rcases color_eq_left_or_right_of_mem_component C a b K hx with hxa | hxb
  · have hyb : C y = b := by
      simpa [hxa] using hEq.symm
    have hyK : y ∈ componentCarrier C a b K :=
      (mem_componentCarrier_iff_of_adj
        C a b K hxy (Or.inl hxa) (Or.inr hyb)).mp hx
    exact hy hyK
  · have hya : C y = a := by
      simpa [hxb] using hEq.symm
    have hyK : y ∈ componentCarrier C a b K :=
      (mem_componentCarrier_iff_of_adj
        C a b K hxy (Or.inr hxb) (Or.inl hya)).mp hx
    exact hy hyK

/-- The symmetric cross-boundary inequality. -/
theorem color_ne_swapped_of_not_mem_mem
    [DecidableEq α]
    (C : G.Coloring α) (a b : α)
    (K : Component C a b)
    {x y : V}
    (hxy : G.Adj x y)
    (hx : x ∉ componentCarrier C a b K)
    (hy : y ∈ componentCarrier C a b K) :
    C x ≠ Equiv.swap a b (C y) := by
  intro hEq
  exact
    (swapped_color_ne_of_mem_not_mem
      C a b K (G.symm hxy) hy hx) hEq.symm

/--
The proper coloring obtained by interchanging `a` and `b` on one Kempe
component.
-/
noncomputable def swapColoring
    [DecidableEq α]
    (C : G.Coloring α) (a b : α)
    (K : Component C a b) :
    G.Coloring α := by
  classical
  refine SimpleGraph.Coloring.mk (swapOnComponent C a b K) ?_
  intro x y hxy
  by_cases hx : x ∈ componentCarrier C a b K
  · by_cases hy : y ∈ componentCarrier C a b K
    · rw [swapOnComponent_of_mem C a b K hx]
      rw [swapOnComponent_of_mem C a b K hy]
      intro hEq
      exact C.valid hxy ((Equiv.swap a b).injective hEq)
    · rw [swapOnComponent_of_mem C a b K hx]
      rw [swapOnComponent_of_not_mem C a b K hy]
      exact swapped_color_ne_of_mem_not_mem C a b K hxy hx hy
  · by_cases hy : y ∈ componentCarrier C a b K
    · rw [swapOnComponent_of_not_mem C a b K hx]
      rw [swapOnComponent_of_mem C a b K hy]
      exact color_ne_swapped_of_not_mem_mem C a b K hxy hx hy
    · rw [swapOnComponent_of_not_mem C a b K hx]
      rw [swapOnComponent_of_not_mem C a b K hy]
      exact C.valid hxy

@[simp]
theorem swapColoring_apply
    [DecidableEq α]
    (C : G.Coloring α) (a b : α)
    (K : Component C a b) (x : V) :
    swapColoring C a b K x = swapOnComponent C a b K x :=
  rfl

@[simp]
theorem swapColoring_apply_of_mem
    [DecidableEq α]
    (C : G.Coloring α) (a b : α)
    (K : Component C a b)
    {x : V}
    (hx : x ∈ componentCarrier C a b K) :
    swapColoring C a b K x = Equiv.swap a b (C x) := by
  rw [swapColoring_apply]
  exact swapOnComponent_of_mem C a b K hx

@[simp]
theorem swapColoring_apply_of_not_mem
    [DecidableEq α]
    (C : G.Coloring α) (a b : α)
    (K : Component C a b)
    {x : V}
    (hx : x ∉ componentCarrier C a b K) :
    swapColoring C a b K x = C x := by
  rw [swapColoring_apply]
  exact swapOnComponent_of_not_mem C a b K hx

/-- A component vertex of color `a` receives color `b`. -/
@[simp]
theorem swapColoring_eq_right_of_mem_of_eq_left
    [DecidableEq α]
    (C : G.Coloring α) (a b : α)
    (K : Component C a b)
    {x : V}
    (hx : x ∈ componentCarrier C a b K)
    (hxa : C x = a) :
    swapColoring C a b K x = b := by
  rw [swapColoring_apply_of_mem C a b K hx, hxa]
  simp

/-- A component vertex of color `b` receives color `a`. -/
@[simp]
theorem swapColoring_eq_left_of_mem_of_eq_right
    [DecidableEq α]
    (C : G.Coloring α) (a b : α)
    (K : Component C a b)
    {x : V}
    (hx : x ∈ componentCarrier C a b K)
    (hxb : C x = b) :
    swapColoring C a b K x = a := by
  rw [swapColoring_apply_of_mem C a b K hx, hxb]
  simp

/-- Every vertex outside the selected component keeps its original color. -/
@[simp]
theorem swapColoring_eq_self_of_not_mem
    [DecidableEq α]
    (C : G.Coloring α) (a b : α)
    (K : Component C a b)
    {x : V}
    (hx : x ∉ componentCarrier C a b K) :
    swapColoring C a b K x = C x :=
  swapColoring_apply_of_not_mem C a b K hx

/-- A color different from both selected colors is unchanged everywhere. -/
theorem swapColoring_eq_self_of_ne
    [DecidableEq α]
    (C : G.Coloring α) (a b : α)
    (K : Component C a b)
    {x : V}
    (hxa : C x ≠ a) (hxb : C x ≠ b) :
    swapColoring C a b K x = C x := by
  by_cases hx : x ∈ componentCarrier C a b K
  · rcases color_eq_left_or_right_of_mem_component C a b K hx with hxa' | hxb'
    · exact (hxa hxa').elim
    · exact (hxb hxb').elim
  · exact swapColoring_apply_of_not_mem C a b K hx

/-! ## Kempe interchange -/

/-- The two implications specify the recoloring inside the component without
requiring a decision procedure for component membership. The coloring is
unchanged outside it. -/
theorem kempeInterchange
    [DecidableEq α]
    (C : G.Coloring α) (a b : α)
    (K : Component C a b) :
    ∃ C' : G.Coloring α,
      (∀ x : V,
        x ∈ componentCarrier C a b K →
        C' x = Equiv.swap a b (C x)) ∧
      (∀ x : V,
        x ∉ componentCarrier C a b K →
        C' x = C x) := by
  refine ⟨swapColoring C a b K, ?_, ?_⟩
  · intro x hx
    exact swapColoring_apply_of_mem C a b K hx
  · intro x hx
    exact swapColoring_apply_of_not_mem C a b K hx

/--
The same exact specification, expressed through the already-defined
piecewise recoloring function. This avoids exposing any decidability choice
in the theorem statement.
-/
theorem kempeInterchange_pointwise
    [DecidableEq α]
    (C : G.Coloring α) (a b : α)
    (K : Component C a b) :
    ∃ C' : G.Coloring α,
      ∀ x : V,
        C' x = swapOnComponent C a b K x := ⟨swapColoring C a b K, fun _ => rfl⟩

/-
The swap preserves inequalities inside the component. On an edge crossing its
boundary, the outside endpoint has neither selected color.
-/
theorem kempeInterchange_of_ne
    [DecidableEq α]
    (C : G.Coloring α) {a b : α}
    (_hab : a ≠ b)
    (K : Component C a b) :
    ∃ C' : G.Coloring α,
      (∀ x : V,
        x ∈ componentCarrier C a b K →
        C x = a → C' x = b) ∧
      (∀ x : V,
        x ∈ componentCarrier C a b K →
        C x = b → C' x = a) ∧
      (∀ x : V,
        x ∉ componentCarrier C a b K →
        C' x = C x) := by
  refine ⟨swapColoring C a b K, ?_, ?_, ?_⟩
  · intro x hx hxa
    exact swapColoring_eq_right_of_mem_of_eq_left C a b K hx hxa
  · intro x hx hxb
    exact swapColoring_eq_left_of_mem_of_eq_right C a b K hx hxb
  · intro x hx
    exact swapColoring_apply_of_not_mem C a b K hx

/-- Kempe interchange for a coloring with values in `Fin k`. -/
theorem kempeInterchange_fin_of_ne
    {k : ℕ}
    (C : G.Coloring (Fin k)) {r b : Fin k}
    (hrb : r ≠ b)
    (K : Component C r b) :
    ∃ C' : G.Coloring (Fin k),
      (∀ x : V,
        x ∈ componentCarrier C r b K →
        C x = r → C' x = b) ∧
      (∀ x : V,
        x ∈ componentCarrier C r b K →
        C x = b → C' x = r) ∧
      (∀ x : V,
        x ∉ componentCarrier C r b K →
        C' x = C x) :=
  kempeInterchange_of_ne C hrb K

end Kempe

end GraphFormalization
