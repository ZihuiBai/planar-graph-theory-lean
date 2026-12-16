import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Dart
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Coloring.VertexColoring
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Graphs, rotations and faces

The forbidden graphs and the coloring predicates use Mathlib's `SimpleGraph`.
-/

namespace GraphFormalization

universe u v

open scoped BigOperators

/-- The complete graph `K₅`. -/
abbrev K5 : SimpleGraph (Fin 5) :=
  SimpleGraph.completeGraph (Fin 5)

/-- The complete bipartite graph `K₃,₃`. -/
abbrev K33 : SimpleGraph (Fin 3 ⊕ Fin 3) :=
  completeBipartiteGraph (Fin 3) (Fin 3)

/-- Existence of a proper coloring with five available colors. -/
abbrev FiveColorable {V : Type u} (G : SimpleGraph V) : Prop :=
  G.Colorable 5

/-- Existence of a proper coloring with six available colors. -/
abbrev SixColorable {V : Type u} (G : SimpleGraph V) : Prop :=
  G.Colorable 6

end GraphFormalization

/-!
## Rotation systems and faces

A rotation cycle consists of the darts with one initial vertex. A face step reverses
the dart and then applies the rotation.
-/
namespace GraphFormalization

universe u

open SimpleGraph

structure RotationSystem {V : Type u} (G : SimpleGraph V) where
  rotation : Equiv.Perm G.Dart
  sameCycle_iff_fst_eq :
    ∀ d e : G.Dart, rotation.SameCycle d e ↔ d.fst = e.fst

namespace RotationSystem

variable {V : Type u} {G : SimpleGraph V}

def reversePerm (G : SimpleGraph V) : Equiv.Perm G.Dart where
  toFun := SimpleGraph.Dart.symm
  invFun := SimpleGraph.Dart.symm
  left_inv := SimpleGraph.Dart.symm_symm
  right_inv := SimpleGraph.Dart.symm_symm

@[simp]
theorem reversePerm_apply (d : G.Dart) :
    reversePerm G d = d.symm :=
  rfl

@[simp]
theorem reversePerm_sq :
    reversePerm G * reversePerm G = 1 := by
  apply Equiv.ext
  intro d
  simp only [
    Equiv.Perm.mul_apply,
    Equiv.Perm.one_apply,
    reversePerm_apply,
    SimpleGraph.Dart.symm_symm
  ]

def facePerm (R : RotationSystem G) : Equiv.Perm G.Dart :=
  R.rotation * reversePerm G

@[simp]
theorem facePerm_apply (R : RotationSystem G) (d : G.Dart) :
    R.facePerm d = R.rotation d.symm := rfl
@[simp]
theorem rotation_fst (R : RotationSystem G) (d : G.Dart) :
    (R.rotation d).fst = d.fst := by
  have hcycle : R.rotation.SameCycle d (R.rotation d) := ⟨1, by simp⟩
  exact (R.sameCycle_iff_fst_eq d (R.rotation d)).mp hcycle |>.symm

theorem sameCycle_rotation_of_fst_eq
    (R : RotationSystem G) {d e : G.Dart}
    (h : d.fst = e.fst) :
    R.rotation.SameCycle d e :=
  (R.sameCycle_iff_fst_eq d e).2 h

theorem fst_eq_of_sameCycle_rotation
    (R : RotationSystem G) {d e : G.Dart}
    (h : R.rotation.SameCycle d e) :
    d.fst = e.fst :=
  (R.sameCycle_iff_fst_eq d e).1 h

end RotationSystem

end GraphFormalization

namespace GraphFormalization

universe u

open SimpleGraph

namespace RotationSystem

variable {V : Type u} {G : SimpleGraph V}

abbrev Face (R : RotationSystem G) : Type u :=
  Quotient (Equiv.Perm.SameCycle.setoid R.facePerm)

def faceOfDart (R : RotationSystem G) (d : G.Dart) : R.Face :=
  Quotient.mk _ d

@[simp]
theorem faceOfDart_facePerm (R : RotationSystem G) (d : G.Dart) :
    R.faceOfDart (R.facePerm d) = R.faceOfDart d := by
  apply Quotient.sound
  exact (Equiv.Perm.SameCycle.refl R.facePerm d).apply_left

theorem faceOfDart_eq_of_sameCycle
    (R : RotationSystem G) {d e : G.Dart}
    (h : R.facePerm.SameCycle d e) :
    R.faceOfDart d = R.faceOfDart e := Quotient.sound h

noncomputable instance faceFintype
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (R : RotationSystem G) : Fintype R.Face :=
  Fintype.ofFinite R.Face

noncomputable def faceCard
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (R : RotationSystem G) : ℕ :=
  Fintype.card R.Face

end RotationSystem

end GraphFormalization
