import GraphFormalization.Embeddings.SphericalRotation
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Edge deletion and planarity of topological minors

Deleting edges in a rotation and suppressing internal vertices transport embeddings
to topological minors. The final lemmas exclude subdivisions of K₅ and K₃,₃ in a planar graph.
-/

/-! ## Deletion in a rotation system -/

section

/-!
Restriction identifies the darts of the subgraph with the surviving darts and
bypasses the deleted darts in each rotation cycle.
-/
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace GraphFormalization

universe u

open SimpleGraph

namespace Equiv.Perm

variable {α : Type u} [DecidableEq α]

/-- Remove `x` from its cycle and fix it. -/
def erasePoint (σ : Equiv.Perm α) (x : α) : Equiv.Perm α :=
  Equiv.swap x (σ x) * σ

@[simp] theorem erasePoint_apply_self (σ : Equiv.Perm α) (x : α) :
    erasePoint σ x x = x := by
  simp [erasePoint]

theorem erasePoint_apply_of_ne
    (σ : Equiv.Perm α) {x y : α}
    (hyx : y ≠ x) (hσyx : σ y ≠ x) :
    erasePoint σ x y = σ y := by
  rw [erasePoint, Equiv.Perm.mul_apply]
  exact Equiv.swap_apply_of_ne_of_ne hσyx (σ.injective.ne hyx)

theorem erasePoint_apply_of_apply_eq
    (σ : Equiv.Perm α) {x y : α} (h : σ y = x) :
    erasePoint σ x y = σ x := by
  simp [erasePoint, h]

@[simp] theorem erasePoint_apply_ne_iff
    (σ : Equiv.Perm α) (x y : α) :
    erasePoint σ x y ≠ x ↔ y ≠ x := by
  constructor
  · intro h hyx
    subst y
    exact h (erasePoint_apply_self σ x)
  · intro hyx h
    apply hyx
    apply (erasePoint σ x).injective
    simpa using h

/-- The permutation induced after deleting one point from the underlying type. -/
noncomputable def erasePointSubtype
    (σ : Equiv.Perm α) (x : α) :
    Equiv.Perm {y : α // y ≠ x} :=
  (erasePoint σ x).subtypePerm fun y => by
    simp

@[simp] theorem coe_erasePointSubtype
    (σ : Equiv.Perm α) (x : α) (y : {y : α // y ≠ x}) :
    ((erasePointSubtype σ x y : {y : α // y ≠ x}) : α) =
      erasePoint σ x y :=
  rfl

theorem apply_ne_iff_of_fixed
    {α : Type u} [DecidableEq α]
    (τ : Equiv.Perm α) {x : α} (hx : τ x = x) (y : α) :
    τ y ≠ x ↔ y ≠ x := by
  constructor
  · intro h hy
    subst y
    exact h hx
  · intro h hy
    apply h
    apply τ.injective
    exact hy.trans hx.symm

/-- Remove two distinct points from their permutation cycles and fix both. -/
def erasePair (σ : Equiv.Perm α) (x y : α) : Equiv.Perm α :=
  erasePoint (erasePoint σ x) y

@[simp] theorem erasePair_apply_left
    (σ : Equiv.Perm α) {x y : α} (hxy : x ≠ y) :
    erasePair σ x y x = x := by
  have h : erasePoint σ x x ≠ y := by simp [hxy]
  calc
    erasePair σ x y x = erasePoint σ x x :=
      erasePoint_apply_of_ne (erasePoint σ x) hxy h
    _ = x := erasePoint_apply_self σ x

@[simp] theorem erasePair_apply_right
    (σ : Equiv.Perm α) (x y : α) :
    erasePair σ x y y = y := by
  simp [erasePair]

theorem erasePair_survives_iff
    (σ : Equiv.Perm α) {x y : α} (hxy : x ≠ y) (z : α) :
    erasePair σ x y z ≠ x ∧ erasePair σ x y z ≠ y ↔
      z ≠ x ∧ z ≠ y := by
  rw [apply_ne_iff_of_fixed _ (erasePair_apply_left σ hxy),
    apply_ne_iff_of_fixed _ (erasePair_apply_right σ x y)]

private def erasePairStep
    (x y a b c : α) : α :=
  let u := if a = x then b else a
  let v := if c = x then b else c
  if u = y then v else u

private theorem erasePair_apply_formula
    (σ : Equiv.Perm α) {x y z : α}
    (hyx : y ≠ x) (hzx : z ≠ x) (hzy : z ≠ y) :
    erasePair σ x y z =
      erasePairStep x y (σ z) (σ x) (σ y) := by
  let τ := erasePoint σ x
  have hz : τ z = if σ z = x then σ x else σ z := by
    by_cases h : σ z = x
    · rw [if_pos h, erasePoint_apply_of_apply_eq σ h]
    · rw [if_neg h, erasePoint_apply_of_ne σ hzx h]
  have hy : τ y = if σ y = x then σ x else σ y := by
    by_cases h : σ y = x
    · rw [if_pos h, erasePoint_apply_of_apply_eq σ h]
    · rw [if_neg h, erasePoint_apply_of_ne σ hyx h]
  change erasePoint τ y z = erasePairStep x y (σ z) (σ x) (σ y)
  by_cases h : τ z = y
  · have hu : (if σ z = x then σ x else σ z) = y :=
      hz.symm.trans h
    rw [erasePoint_apply_of_apply_eq τ h, hy]
    unfold erasePairStep
    rw [if_pos hu]
  · have hu : (if σ z = x then σ x else σ z) ≠ y :=
      fun h' => h (hz.trans h')
    rw [erasePoint_apply_of_ne τ hzy h, hz]
    unfold erasePairStep
    rw [if_neg hu]

private theorem erasePairStep_swap
    {x y a b c : α}
    (hxy : x ≠ y) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) :
    erasePairStep x y a b c =
      erasePairStep x y
        (Equiv.swap x y a)
        (Equiv.swap x y c)
        (Equiv.swap x y b) := by
  have hyx : y ≠ x := Ne.symm hxy
  by_cases hax : a = x
  · subst a
    have hbx : b ≠ x := Ne.symm hab
    have hcx : c ≠ x := Ne.symm hac
    by_cases hby : b = y
    · subst b
      have hcy : c ≠ y := Ne.symm hbc
      simp [erasePairStep, Equiv.swap_apply_def, hyx, hcx, hcy]
    · simp [erasePairStep, Equiv.swap_apply_def, hyx, hbx, hby]
  · by_cases hay : a = y
    · subst a
      have hby : b ≠ y := Ne.symm hab
      have hcy : c ≠ y := Ne.symm hac
      by_cases hcx : c = x
      · subst c
        have hbx : b ≠ x := hbc
        simp [erasePairStep, Equiv.swap_apply_def, hyx, hbx, hby]
      · simp [erasePairStep, Equiv.swap_apply_def, hyx, hcx, hcy]
    · simp [erasePairStep, Equiv.swap_apply_def, hax, hay]

theorem erasePair_comp_involution
    (σ ι : Equiv.Perm α) {x y z : α}
    (_hι : ∀ a, ι (ι a) = a)
    (hιx : ι x = y) (hιy : ι y = x)
    (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) :
    erasePair σ x y (ι z) =
      erasePair (Equiv.swap x y * σ * ι) x y z := by
  have hyx : y ≠ x := Ne.symm hxy
  have htx : ι z ≠ x := by
    intro h
    exact hzy (ι.injective (h.trans hιy.symm))
  have hty : ι z ≠ y := by
    intro h
    exact hzx (ι.injective (h.trans hιx.symm))
  have hatb : σ (ι z) ≠ σ x := σ.injective.ne htx
  have hatc : σ (ι z) ≠ σ y := σ.injective.ne hty
  have hbtc : σ x ≠ σ y := σ.injective.ne hxy
  let ψ := Equiv.swap x y * σ * ι
  rw [erasePair_apply_formula σ hyx htx hty,
    erasePair_apply_formula ψ hyx hzx hzy]
  simp only [ψ, Equiv.Perm.mul_apply, hιx, hιy]
  exact erasePairStep_swap hxy hatb hatc hbtc

/-- The permutation induced after deleting two distinct points. -/
noncomputable def erasePairSubtype
    (σ : Equiv.Perm α) {x y : α} (hxy : x ≠ y) :
    Equiv.Perm {z : α // z ≠ x ∧ z ≠ y} :=
  (erasePair σ x y).subtypePerm fun z => by
    simpa using erasePair_survives_iff σ hxy z

@[simp] theorem coe_erasePairSubtype
    (σ : Equiv.Perm α) {x y : α} (hxy : x ≠ y)
    (z : {z : α // z ≠ x ∧ z ≠ y}) :
    ((erasePairSubtype σ hxy z : {z : α // z ≠ x ∧ z ≠ y}) : α) =
      erasePair σ x y z :=
  rfl

theorem erasePoint_preserves
    {β : Type*} (f : α → β) (σ : Equiv.Perm α)
    (hσ : ∀ z, f (σ z) = f z) (x z : α) :
    f (erasePoint σ x z) = f z := by
  by_cases hzx : z = x
  · subst z
    simp
  by_cases hσzx : σ z = x
  · calc
      f (erasePoint σ x z) = f (σ x) :=
        congrArg f (erasePoint_apply_of_apply_eq σ hσzx)
      _ = f x := hσ x
      _ = f (σ z) := congrArg f hσzx.symm
      _ = f z := hσ z
  · rw [erasePoint_apply_of_ne σ hzx hσzx]
    exact hσ z

theorem erasePair_preserves
    {β : Type*} (f : α → β) (σ : Equiv.Perm α)
    (hσ : ∀ z, f (σ z) = f z) (x y z : α) :
    f (erasePair σ x y z) = f z :=
  erasePoint_preserves f (erasePoint σ x)
    (erasePoint_preserves f σ hσ x) y z

end Equiv.Perm

namespace SimpleGraph

variable {V : Type u} {G H : SimpleGraph V}

/-- Regard a dart of a subgraph as a dart of the ambient graph. -/
def Dart.ofLE (hHG : H ≤ G) (d : H.Dart) : G.Dart where
  toProd := d.toProd
  adj := hHG d.adj

@[simp] theorem Dart.ofLE_toProd (hHG : H ≤ G) (d : H.Dart) :
    (Dart.ofLE hHG d).toProd = d.toProd :=
  rfl

@[simp] theorem Dart.ofLE_fst (hHG : H ≤ G) (d : H.Dart) :
    (Dart.ofLE hHG d).fst = d.fst :=
  rfl

@[simp] theorem Dart.ofLE_snd (hHG : H ≤ G) (d : H.Dart) :
    (Dart.ofLE hHG d).snd = d.snd :=
  rfl

@[simp] theorem Dart.ofLE_edge (hHG : H ≤ G) (d : H.Dart) :
    (Dart.ofLE hHG d).edge = d.edge :=
  rfl

@[simp] theorem Dart.ofLE_symm (hHG : H ≤ G) (d : H.Dart) :
    Dart.ofLE hHG d.symm = (Dart.ofLE hHG d).symm := by
  apply Dart.ext
  rfl

/-- The darts of a subgraph embed in the darts of the ambient graph. -/
def dartEmbeddingOfLE (hHG : H ≤ G) : H.Dart ↪ G.Dart where
  toFun := Dart.ofLE hHG
  inj' := by
    intro d e h
    apply Dart.ext
    exact congrArg (fun q : G.Dart => q.toProd) h

/-- Darts of a subgraph are exactly ambient darts whose edges lie in it. -/
def dartEquivOfLE (hHG : H ≤ G) :
    H.Dart ≃ {d : G.Dart // d.edge ∈ H.edgeSet} where
  toFun d := ⟨Dart.ofLE hHG d, by simp⟩
  invFun d := {
    toProd := d.1.toProd
    adj := by simpa [Dart.edge] using d.2
  }
  left_inv d := by
    apply Dart.ext
    rfl
  right_inv d := by
    apply Subtype.ext
    apply Dart.ext
    rfl

@[simp] theorem coe_dartEquivOfLE
    (hHG : H ≤ G) (d : H.Dart) :
    ((dartEquivOfLE hHG d : {d : G.Dart // d.edge ∈ H.edgeSet}) : G.Dart) =
      Dart.ofLE hHG d :=
  rfl

/-- Darts surviving edge deletion are the original darts outside the deleted set. -/
def dartEquivDeleteEdges (G : SimpleGraph V) (s : Set (Sym2 V)) :
    (G.deleteEdges s).Dart ≃ {d : G.Dart // d.edge ∉ s} where
  toFun d := ⟨Dart.ofLE (G.deleteEdges_le s) d, by
    simpa [Dart.edge] using (deleteEdges_adj.mp d.adj).2⟩
  invFun d := {
    toProd := d.1.toProd
    adj := deleteEdges_adj.mpr ⟨d.1.adj, by simpa [Dart.edge] using d.2⟩
  }
  left_inv d := by
    apply Dart.ext
    rfl
  right_inv d := by
    apply Subtype.ext
    apply Dart.ext
    rfl

@[simp] theorem coe_dartEquivDeleteEdges
    (G : SimpleGraph V) (s : Set (Sym2 V))
    (d : (G.deleteEdges s).Dart) :
    ((dartEquivDeleteEdges G s d : {d : G.Dart // d.edge ∉ s}) : G.Dart) =
      Dart.ofLE (G.deleteEdges_le s) d :=
  rfl

theorem exists_dart_of_mem_edgeSet
    {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ∃ d : G.Dart, d.edge = e := by
  revert he
  refine Sym2.inductionOn e ?_
  intro a b hab
  exact ⟨⟨(a, b), by simpa using hab⟩, rfl⟩

/-- A fixed orientation of an edge. -/
noncomputable def dartOfEdge (G : SimpleGraph V) (e : G.edgeSet) : G.Dart :=
  Classical.choose (exists_dart_of_mem_edgeSet e.2)

@[simp] theorem dartOfEdge_edge (G : SimpleGraph V) (e : G.edgeSet) :
    (dartOfEdge G e).edge = e :=
  Classical.choose_spec (exists_dart_of_mem_edgeSet e.2)

theorem dartOfEdge_symm_ne (G : SimpleGraph V) (e : G.edgeSet) :
    (dartOfEdge G e).symm ≠ dartOfEdge G e :=
  (dartOfEdge G e).symm_ne

/-- Avoiding an edge is equivalent to avoiding its two orientations. -/
def dartAvoidingEdgeEquiv (G : SimpleGraph V) (e : G.edgeSet) :
    {q : G.Dart // q.edge ∉ ({(e : Sym2 V)} : Set (Sym2 V))} ≃
      {q : G.Dart //
        q ≠ dartOfEdge G e ∧ q ≠ (dartOfEdge G e).symm} where
  toFun q := ⟨q, by
    constructor
    · intro h
      apply q.2
      simp [h, dartOfEdge_edge]
    · intro h
      apply q.2
      simp [h, dartOfEdge_edge]⟩
  invFun q := ⟨q, by
    intro h
    have hedge : q.1.edge = (e : Sym2 V) := by simpa using h
    have hdart : (dartOfEdge G e).edge = (e : Sym2 V) :=
      dartOfEdge_edge G e
    rcases (dart_edge_eq_iff q.1 (dartOfEdge G e)).mp
        (hedge.trans hdart.symm) with hq | hq
    · exact q.2.1 hq
    · exact q.2.2 hq⟩
  left_inv q := by
    apply Subtype.ext
    rfl
  right_inv q := by
    apply Subtype.ext
    rfl

/-- Darts after deleting one edge, expressed by removing its two orientations. -/
def dartEquivDeleteEdge (G : SimpleGraph V) (e : G.edgeSet) :
    (G.deleteEdges {(e : Sym2 V)}).Dart ≃
      {q : G.Dart //
        q ≠ dartOfEdge G e ∧ q ≠ (dartOfEdge G e).symm} :=
  (dartEquivDeleteEdges G {(e : Sym2 V)}).trans
    (dartAvoidingEdgeEquiv G e)

@[simp] theorem coe_dartEquivDeleteEdge
    (G : SimpleGraph V) (e : G.edgeSet)
    (q : (G.deleteEdges {(e : Sym2 V)}).Dart) :
    ((dartEquivDeleteEdge G e q :
        {q : G.Dart //
          q ≠ dartOfEdge G e ∧ q ≠ (dartOfEdge G e).symm}) : G.Dart) =
      Dart.ofLE (G.deleteEdges_le {(e : Sym2 V)}) q :=
  rfl

end SimpleGraph

namespace RotationSystem

variable {V : Type u} [Fintype V] [DecidableEq V]

variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The original vertex rotation with the two darts of `e` removed. -/
noncomputable def eraseEdgePerm
    (R : RotationSystem G) (e : G.edgeSet) :
    Equiv.Perm {q : G.Dart //
      q ≠ SimpleGraph.dartOfEdge G e ∧
        q ≠ (SimpleGraph.dartOfEdge G e).symm} :=
  Equiv.Perm.erasePairSubtype R.rotation
    (SimpleGraph.dartOfEdge_symm_ne G e).symm

@[simp] theorem coe_eraseEdgePerm
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G) (e : G.edgeSet)
    (q : {q : G.Dart //
      q ≠ SimpleGraph.dartOfEdge G e ∧
        q ≠ (SimpleGraph.dartOfEdge G e).symm}) :
    ((eraseEdgePerm R e q : {q : G.Dart //
        q ≠ SimpleGraph.dartOfEdge G e ∧
          q ≠ (SimpleGraph.dartOfEdge G e).symm}) : G.Dart) =
      Equiv.Perm.erasePair R.rotation
        (SimpleGraph.dartOfEdge G e)
        (SimpleGraph.dartOfEdge G e).symm q :=
  rfl

/-- The vertex permutation on the graph obtained by deleting `e`. -/
noncomputable def rotationPermDeleteEdge
    (R : RotationSystem G) (e : G.edgeSet) :
    Equiv.Perm (G.deleteEdges {(e : Sym2 V)}).Dart :=
  let E := SimpleGraph.dartEquivDeleteEdge G e
  E.trans ((eraseEdgePerm R e).trans E.symm)

theorem dartEquivDeleteEdge_rotationPermDeleteEdge
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G) (e : G.edgeSet)
    (q : (G.deleteEdges {(e : Sym2 V)}).Dart) :
    SimpleGraph.dartEquivDeleteEdge G e (rotationPermDeleteEdge R e q) =
      eraseEdgePerm R e (SimpleGraph.dartEquivDeleteEdge G e q) := by
  simp [rotationPermDeleteEdge]

@[simp] theorem rotationPermDeleteEdge_fst
    (R : RotationSystem G) (e : G.edgeSet)
    (q : (G.deleteEdges {(e : Sym2 V)}).Dart) :
    (rotationPermDeleteEdge R e q).fst = q.fst := by
  have h := Equiv.Perm.erasePair_preserves
    (fun d : G.Dart => d.fst) R.rotation R.rotation_fst
    (SimpleGraph.dartOfEdge G e) (SimpleGraph.dartOfEdge G e).symm
    (SimpleGraph.dartEquivDeleteEdge G e q : G.Dart)
  have hmap := congrArg Subtype.val
    (dartEquivDeleteEdge_rotationPermDeleteEdge R e q)
  simpa only [coe_eraseEdgePerm, SimpleGraph.coe_dartEquivDeleteEdge,
    SimpleGraph.Dart.ofLE_fst] using (congrArg (fun d : G.Dart => d.fst) hmap).trans h

end RotationSystem

end GraphFormalization

namespace GraphFormalization

universe u

open SimpleGraph

namespace Equiv.Perm

variable {α : Type u} [DecidableEq α]

/-- The old permutation joins a surviving point to its image after erasure. -/
theorem sameCycle_apply_erasePoint
    (σ : Equiv.Perm α) {x a : α} (ha : a ≠ x) :
    σ.SameCycle a (erasePoint σ x a) := by
  by_cases hax : σ a = x
  · rw [erasePoint_apply_of_apply_eq σ hax, ← hax]
    exact (Equiv.Perm.SameCycle.refl σ a).apply_right.apply_right
  · rw [erasePoint_apply_of_ne σ ha hax]
    exact (Equiv.Perm.SameCycle.refl σ a).apply_right

/-- Every orbit of the erased permutation is contained in an old orbit. -/
theorem sameCycle_of_erasePoint_sameCycle
    [Finite α] (σ : Equiv.Perm α) {x a b : α} (ha : a ≠ x)
    (h : (erasePoint σ x).SameCycle a b) : σ.SameCycle a b := by
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  have aux : ∀ n a, a ≠ x →
      σ.SameCycle a (((erasePoint σ x) ^ n) a) := by
    intro n
    induction n with
    | zero =>
        intro a _
        simpa using Equiv.Perm.SameCycle.refl σ a
    | succ n ih =>
        intro a ha
        rw [pow_succ, Equiv.Perm.mul_apply]
        exact (sameCycle_apply_erasePoint σ ha).trans
          (ih _ ((erasePoint_apply_ne_iff σ x a).2 ha))
  have hab := aux n a ha
  rw [hn] at hab
  exact hab

/-- Deleting one point leaves all remaining points of an old orbit connected. -/
theorem erasePoint_sameCycle_of_sameCycle
    [Finite α] (σ : Equiv.Perm α) {x a b : α}
    (ha : a ≠ x) (hb : b ≠ x) (h : σ.SameCycle a b) :
    (erasePoint σ x).SameCycle a b := by
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  have aux : ∀ n a, a ≠ x → (σ ^ n) a = b →
      (erasePoint σ x).SameCycle a b := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro a ha hn
        cases n with
        | zero =>
            have hab : a = b := by simpa using hn
            exact hab.sameCycle _
        | succ n =>
            by_cases hax : σ a = x
            · cases n with
              | zero =>
                  have hab : σ a = b := by simpa using hn
                  exact (hb (hab.symm.trans hax)).elim
              | succ n =>
                  have hsx : σ x ≠ x := fun hsx =>
                    ha (σ.injective (hax.trans hsx.symm))
                  have hp : (σ ^ n) (σ x) = b := by
                    simpa [pow_succ, Equiv.Perm.mul_apply, hax] using hn
                  refine (show (erasePoint σ x).SameCycle a (σ x) from ?_).trans
                    (ih n (by omega) (σ x) hsx hp)
                  simpa [erasePoint_apply_of_apply_eq σ hax] using
                    (Equiv.Perm.SameCycle.refl (erasePoint σ x) a).apply_right
            · have hp : (σ ^ n) (σ a) = b := by
                simpa [pow_succ, Equiv.Perm.mul_apply] using hn
              refine (show (erasePoint σ x).SameCycle a (σ a) from ?_).trans
                (ih n (by omega) (σ a) hax hp)
              simpa [erasePoint_apply_of_ne σ ha hax] using
                (Equiv.Perm.SameCycle.refl (erasePoint σ x) a).apply_right
  exact aux n a ha hn

theorem erasePoint_sameCycle_iff
    [Finite α] (σ : Equiv.Perm α) {x a b : α}
    (ha : a ≠ x) (hb : b ≠ x) :
    (erasePoint σ x).SameCycle a b ↔ σ.SameCycle a b :=
  ⟨sameCycle_of_erasePoint_sameCycle σ ha,
    erasePoint_sameCycle_of_sameCycle σ ha hb⟩

theorem erasePair_sameCycle_iff
    [Finite α] (σ : Equiv.Perm α) {x y a b : α}
    (ha : a ≠ x ∧ a ≠ y) (hb : b ≠ x ∧ b ≠ y) :
    (erasePair σ x y).SameCycle a b ↔ σ.SameCycle a b := by
  rw [erasePair, erasePoint_sameCycle_iff _ ha.2 hb.2,
    erasePoint_sameCycle_iff _ ha.1 hb.1]

@[simp] theorem sameCycle_erasePointSubtype
    [Finite α] (σ : Equiv.Perm α) (x : α)
    (a b : {z : α // z ≠ x}) :
    (erasePointSubtype σ x).SameCycle a b ↔
      σ.SameCycle (a : α) (b : α) := by
  unfold erasePointSubtype
  rw [Equiv.Perm.sameCycle_subtypePerm]
  exact erasePoint_sameCycle_iff σ a.2 b.2

@[simp] theorem sameCycle_erasePairSubtype
    [Finite α] (σ : Equiv.Perm α) {x y : α} (hxy : x ≠ y)
    (a b : {z : α // z ≠ x ∧ z ≠ y}) :
    (erasePairSubtype σ hxy).SameCycle a b ↔
      σ.SameCycle (a : α) (b : α) := by
  unfold erasePairSubtype
  rw [Equiv.Perm.sameCycle_subtypePerm]
  exact erasePair_sameCycle_iff σ a.2 b.2

/-- Erasure preserves every invariant set containing the erased point. -/
theorem erasePoint_mem_iff
    (σ : Equiv.Perm α) {s : Set α}
    (hσ : ∀ a, σ a ∈ s ↔ a ∈ s) {x : α} (hx : x ∈ s) (a : α) :
    erasePoint σ x a ∈ s ↔ a ∈ s := by
  by_cases ha : a = x
  · subst a
    simp [hx]
  by_cases hax : σ a = x
  · constructor
    · intro _
      apply (hσ a).1
      simpa [hax] using hx
    · intro _
      rw [erasePoint_apply_of_apply_eq σ hax]
      exact (hσ x).2 hx
  · rw [erasePoint_apply_of_ne σ ha hax]
    exact hσ a

theorem erasePoint_mem_diff_singleton_iff
    (σ : Equiv.Perm α) {s : Set α}
    (hσ : ∀ a, σ a ∈ s ↔ a ∈ s) {x : α} (hx : x ∈ s) (a : α) :
    erasePoint σ x a ∈ s \ {x} ↔ a ∈ s \ {x} := by
  simp only [Set.mem_diff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨ha, hax⟩
    exact ⟨(erasePoint_mem_iff σ hσ hx a).1 ha,
      (erasePoint_apply_ne_iff σ x a).1 hax⟩
  · rintro ⟨ha, hax⟩
    exact ⟨(erasePoint_mem_iff σ hσ hx a).2 ha,
      (erasePoint_apply_ne_iff σ x a).2 hax⟩

/-- A cycle on a set remains a cycle after deleting one of its points. -/
theorem IsCycleOn.erasePoint
    [Finite α] {σ : Equiv.Perm α} {s : Set α}
    (h : σ.IsCycleOn s) {x : α} (hx : x ∈ s) :
    (Equiv.Perm.erasePoint σ x).IsCycleOn (s \ {x}) := by
  refine ⟨(Equiv.Perm.erasePoint σ x).bijOn ?_, ?_⟩
  · intro a
    exact Equiv.Perm.erasePoint_mem_diff_singleton_iff σ
      (fun a => h.apply_mem_iff (x := a)) hx a
  · intro a ha b hb
    have hax : a ≠ x := by simpa using ha.2
    have hbx : b ≠ x := by simpa using hb.2
    exact Equiv.Perm.erasePoint_sameCycle_of_sameCycle σ hax hbx
      (h.2 ha.1 hb.1)

/-- Successive deletion of two distinct points preserves cyclicity. -/
theorem IsCycleOn.erasePair
    [Finite α] {σ : Equiv.Perm α} {s : Set α}
    (h : σ.IsCycleOn s) {x y : α}
    (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) :
    (erasePair σ x y).IsCycleOn ((s \ {x}) \ {y}) := by
  have hy' : y ∈ s \ {x} := ⟨hy, by simpa using hxy.symm⟩
  have h₁ := Equiv.Perm.IsCycleOn.erasePoint h hx
  simpa [erasePair] using Equiv.Perm.IsCycleOn.erasePoint h₁ hy'

theorem IsCycleOn.erasePointSubtype
    [Finite α] {σ : Equiv.Perm α}
    (h : σ.IsCycleOn Set.univ) (x : α) :
    (Equiv.Perm.erasePointSubtype σ x).IsCycleOn Set.univ := by
  refine ⟨(Equiv.Perm.erasePointSubtype σ x).bijOn (fun _ => by simp), ?_⟩
  intro a _ b _
  rw [Equiv.Perm.sameCycle_erasePointSubtype]
  exact h.2 (by simp) (by simp)

theorem IsCycleOn.erasePairSubtype
    [Finite α] {σ : Equiv.Perm α}
    (h : σ.IsCycleOn Set.univ) {x y : α} (hxy : x ≠ y) :
    (Equiv.Perm.erasePairSubtype σ hxy).IsCycleOn Set.univ := by
  refine ⟨(Equiv.Perm.erasePairSubtype σ hxy).bijOn (fun _ => by simp), ?_⟩
  intro a _ b _
  rw [Equiv.Perm.sameCycle_erasePairSubtype]
  exact h.2 (by simp) (by simp)

/-- Same-cycle relations transported across an intertwining equivalence. -/
theorem sameCycle_equiv_iff
    {α : Type u} [DecidableEq α]
    {β : Type*} [Finite α] [Finite β]
    (E : α ≃ β) (σ : Equiv.Perm α) (τ : Equiv.Perm β)
    (hE : ∀ a, E (σ a) = τ (E a)) (a b : α) :
    σ.SameCycle a b ↔ τ.SameCycle (E a) (E b) := by
  have hp : ∀ n a, E ((σ ^ n) a) = (τ ^ n) (E a) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        intro a
        simp only [pow_succ, Equiv.Perm.mul_apply]
        rw [ih (σ a), hE a]
  have hEsymm : ∀ b, E.symm (τ b) = σ (E.symm b) := by
    intro b
    apply E.injective
    simpa using (hE (E.symm b)).symm
  have hp' : ∀ n b, E.symm ((τ ^ n) b) = (σ ^ n) (E.symm b) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        intro b
        simp only [pow_succ, Equiv.Perm.mul_apply]
        rw [ih (τ b), hEsymm b]
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    have hpow := hp n a
    rw [hn] at hpow
    exact ⟨(n : ℤ), by
      simpa [zpow_natCast] using hpow.symm⟩
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    have hpow := hp' n (E a)
    rw [hn] at hpow
    exact ⟨(n : ℤ), by
      simpa [zpow_natCast] using hpow.symm⟩

/-- Intertwining permutations have equivalent types of cycle orbits. -/
noncomputable def sameCycleQuotientEquiv
    {β : Type*} [Finite α] [Finite β]
    (E : α ≃ β) (σ : Equiv.Perm α) (τ : Equiv.Perm β)
    (hE : ∀ a, E (σ a) = τ (E a)) :
    Quotient (Equiv.Perm.SameCycle.setoid σ) ≃
      Quotient (Equiv.Perm.SameCycle.setoid τ) where
  toFun := Quotient.map E fun a b h =>
    (sameCycle_equiv_iff E σ τ hE a b).1 h
  invFun := Quotient.map E.symm fun a b h => by
    apply (sameCycle_equiv_iff E σ τ hE (E.symm a) (E.symm b)).2
    simpa using h
  left_inv q := by
    refine Quotient.inductionOn q ?_
    intro a
    change Quotient.mk _ (E.symm (E a)) = Quotient.mk _ a
    simp
  right_inv q := by
    refine Quotient.inductionOn q ?_
    intro b
    change Quotient.mk _ (E (E.symm b)) = Quotient.mk _ b
    simp

@[simp] theorem sameCycleQuotientEquiv_mk
    {β : Type*} [Finite α] [Finite β]
    (E : α ≃ β) (σ : Equiv.Perm α) (τ : Equiv.Perm β)
    (hE : ∀ a, E (σ a) = τ (E a)) (a : α) :
    sameCycleQuotientEquiv E σ τ hE (Quotient.mk _ a) =
      Quotient.mk _ (E a) := rfl

end Equiv.Perm

namespace SimpleGraph

variable {V : Type u} {G : SimpleGraph V}

theorem dart_symm_avoids_edge
    (G : SimpleGraph V) (e : G.edgeSet)
    (q : {q : G.Dart //
      q ≠ dartOfEdge G e ∧ q ≠ (dartOfEdge G e).symm}) :
    q.1.symm ≠ dartOfEdge G e ∧
      q.1.symm ≠ (dartOfEdge G e).symm := by
  constructor
  · intro h
    apply q.2.2
    simpa using congrArg (fun d : G.Dart => d.symm) h
  · intro h
    apply q.2.1
    simpa using congrArg (fun d : G.Dart => d.symm) h

/-- Edge reversal on the darts surviving one edge deletion. -/
def dartReverseDeleteEdge (G : SimpleGraph V) (e : G.edgeSet) :
    Equiv.Perm {q : G.Dart //
      q ≠ dartOfEdge G e ∧ q ≠ (dartOfEdge G e).symm} where
  toFun q := ⟨q.1.symm, dart_symm_avoids_edge G e q⟩
  invFun q := ⟨q.1.symm, dart_symm_avoids_edge G e q⟩
  left_inv q := by
    apply Subtype.ext
    simp
  right_inv q := by
    apply Subtype.ext
    simp

@[simp] theorem coe_dartReverseDeleteEdge
    (G : SimpleGraph V) (e : G.edgeSet)
    (q : {q : G.Dart //
      q ≠ dartOfEdge G e ∧ q ≠ (dartOfEdge G e).symm}) :
    (dartReverseDeleteEdge G e q : G.Dart) = q.1.symm := rfl

@[simp] theorem dartReverseDeleteEdge_sq
    (G : SimpleGraph V) (e : G.edgeSet) :
    dartReverseDeleteEdge G e * dartReverseDeleteEdge G e = 1 := by
  apply Equiv.ext
  intro q
  apply Subtype.ext
  simp [Equiv.Perm.mul_apply]

@[simp] theorem dartEquivDeleteEdge_symm
    (G : SimpleGraph V) (e : G.edgeSet)
    (q : (G.deleteEdges {(e : Sym2 V)}).Dart) :
    dartEquivDeleteEdge G e q.symm =
      dartReverseDeleteEdge G e (dartEquivDeleteEdge G e q) := by
  apply Subtype.ext
  exact Dart.ofLE_symm (G.deleteEdges_le {(e : Sym2 V)}) q

end SimpleGraph

namespace RotationSystem

variable {V : Type u} [Fintype V] [DecidableEq V]

variable {G : SimpleGraph V} [DecidableRel G.Adj]

@[simp] theorem eraseEdgePerm_sameCycle_iff
    (R : RotationSystem G) (e : G.edgeSet)
    (q r : {q : G.Dart //
      q ≠ SimpleGraph.dartOfEdge G e ∧
        q ≠ (SimpleGraph.dartOfEdge G e).symm}) :
    (eraseEdgePerm R e).SameCycle q r ↔
      R.rotation.SameCycle (q : G.Dart) (r : G.Dart) := by
  change (Equiv.Perm.erasePairSubtype R.rotation
    (SimpleGraph.dartOfEdge_symm_ne G e).symm).SameCycle q r ↔ _
  exact Equiv.Perm.sameCycle_erasePairSubtype R.rotation
    (SimpleGraph.dartOfEdge_symm_ne G e).symm q r

@[simp] theorem rotationPermDeleteEdge_sameCycle_iff_eraseEdge
    (R : RotationSystem G) (e : G.edgeSet)
    (q r : (G.deleteEdges {(e : Sym2 V)}).Dart) :
    (rotationPermDeleteEdge R e).SameCycle q r ↔
      (eraseEdgePerm R e).SameCycle
        (SimpleGraph.dartEquivDeleteEdge G e q)
        (SimpleGraph.dartEquivDeleteEdge G e r) :=
  Equiv.Perm.sameCycle_equiv_iff
    (SimpleGraph.dartEquivDeleteEdge G e)
    (rotationPermDeleteEdge R e) (eraseEdgePerm R e)
    (dartEquivDeleteEdge_rotationPermDeleteEdge R e) q r

@[simp] theorem rotationPermDeleteEdge_sameCycle_iff
    (R : RotationSystem G) (e : G.edgeSet)
    (q r : (G.deleteEdges {(e : Sym2 V)}).Dart) :
    (rotationPermDeleteEdge R e).SameCycle q r ↔ q.fst = r.fst := by
  calc
    _ ↔ (eraseEdgePerm R e).SameCycle
        (SimpleGraph.dartEquivDeleteEdge G e q)
        (SimpleGraph.dartEquivDeleteEdge G e r) :=
      rotationPermDeleteEdge_sameCycle_iff_eraseEdge R e q r
    _ ↔ R.rotation.SameCycle
        (SimpleGraph.dartEquivDeleteEdge G e q : G.Dart)
        (SimpleGraph.dartEquivDeleteEdge G e r : G.Dart) :=
      eraseEdgePerm_sameCycle_iff R e _ _
    _ ↔ (SimpleGraph.dartEquivDeleteEdge G e q : G.Dart).fst =
        (SimpleGraph.dartEquivDeleteEdge G e r : G.Dart).fst :=
      R.sameCycle_iff_fst_eq _ _
    _ ↔ q.fst = r.fst := by
      simp only [SimpleGraph.coe_dartEquivDeleteEdge,
        SimpleGraph.Dart.ofLE_fst]

/-- Delete one edge from a rotation system. -/
noncomputable def deleteEdge
    (R : RotationSystem G) (e : G.edgeSet) :
    RotationSystem (G.deleteEdges {(e : Sym2 V)}) where
  rotation := rotationPermDeleteEdge R e
  sameCycle_iff_fst_eq := rotationPermDeleteEdge_sameCycle_iff R e

/-- The face permutation written on surviving ambient darts. -/
noncomputable def facePermDeleteEdge
    (R : RotationSystem G) (e : G.edgeSet) :
    Equiv.Perm {q : G.Dart //
      q ≠ SimpleGraph.dartOfEdge G e ∧
        q ≠ (SimpleGraph.dartOfEdge G e).symm} :=
  eraseEdgePerm R e * SimpleGraph.dartReverseDeleteEdge G e

@[simp] theorem facePermDeleteEdge_apply
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G) (e : G.edgeSet)
    (q : {q : G.Dart //
      q ≠ SimpleGraph.dartOfEdge G e ∧
        q ≠ (SimpleGraph.dartOfEdge G e).symm}) :
    facePermDeleteEdge R e q =
      eraseEdgePerm R e (SimpleGraph.dartReverseDeleteEdge G e q) := rfl

@[simp] theorem coe_facePermDeleteEdge
    (R : RotationSystem G) (e : G.edgeSet)
    (q : {q : G.Dart //
      q ≠ SimpleGraph.dartOfEdge G e ∧
        q ≠ (SimpleGraph.dartOfEdge G e).symm}) :
    (facePermDeleteEdge R e q : G.Dart) =
      Equiv.Perm.erasePair R.rotation
        (SimpleGraph.dartOfEdge G e)
        (SimpleGraph.dartOfEdge G e).symm q.1.symm := by
  change (eraseEdgePerm R e
    (SimpleGraph.dartReverseDeleteEdge G e q) : G.Dart) = _
  rw [coe_eraseEdgePerm, SimpleGraph.coe_dartReverseDeleteEdge]

@[simp] theorem facePermDeleteEdge_fst
    (R : RotationSystem G) (e : G.edgeSet)
    (q : {q : G.Dart //
      q ≠ SimpleGraph.dartOfEdge G e ∧
        q ≠ (SimpleGraph.dartOfEdge G e).symm}) :
    (facePermDeleteEdge R e q : G.Dart).fst = q.1.snd := by
  rw [coe_facePermDeleteEdge]
  have h := Equiv.Perm.erasePair_preserves
    (fun d : G.Dart => d.fst) R.rotation R.rotation_fst
    (SimpleGraph.dartOfEdge G e) (SimpleGraph.dartOfEdge G e).symm q.1.symm
  simpa using h

theorem dartEquivDeleteEdge_facePermDeleteEdge
    (R : RotationSystem G) (e : G.edgeSet)
    (q : (G.deleteEdges {(e : Sym2 V)}).Dart) :
    SimpleGraph.dartEquivDeleteEdge G e ((deleteEdge R e).facePerm q) =
      facePermDeleteEdge R e (SimpleGraph.dartEquivDeleteEdge G e q) := by
  change SimpleGraph.dartEquivDeleteEdge G e
      (rotationPermDeleteEdge R e q.symm) =
    eraseEdgePerm R e
      (SimpleGraph.dartReverseDeleteEdge G e
        (SimpleGraph.dartEquivDeleteEdge G e q))
  rw [dartEquivDeleteEdge_rotationPermDeleteEdge,
    SimpleGraph.dartEquivDeleteEdge_symm]

@[simp] theorem deleteEdge_facePerm_fst
    (R : RotationSystem G) (e : G.edgeSet)
    (q : (G.deleteEdges {(e : Sym2 V)}).Dart) :
    ((deleteEdge R e).facePerm q).fst = q.snd := by
  change (rotationPermDeleteEdge R e q.symm).fst = q.snd
  rw [rotationPermDeleteEdge_fst]
  rfl

@[simp] theorem deleteEdge_facePerm_sameCycle_iff
    (R : RotationSystem G) (e : G.edgeSet)
    (q r : (G.deleteEdges {(e : Sym2 V)}).Dart) :
    (deleteEdge R e).facePerm.SameCycle q r ↔
      (facePermDeleteEdge R e).SameCycle
        (SimpleGraph.dartEquivDeleteEdge G e q)
        (SimpleGraph.dartEquivDeleteEdge G e r) :=
  Equiv.Perm.sameCycle_equiv_iff
    (SimpleGraph.dartEquivDeleteEdge G e)
    (deleteEdge R e).facePerm (facePermDeleteEdge R e)
    (dartEquivDeleteEdge_facePermDeleteEdge R e) q r

/-- Face orbits after deletion, represented by surviving ambient darts. -/
abbrev FaceOrbitDeleteEdge
    (R : RotationSystem G) (e : G.edgeSet) :=
  Quotient (Equiv.Perm.SameCycle.setoid (facePermDeleteEdge R e))

noncomputable instance faceOrbitDeleteEdgeFintype
    (R : RotationSystem G) (e : G.edgeSet) :
    Fintype (FaceOrbitDeleteEdge R e) := Fintype.ofFinite _

/-- The faces of the deleted graph are the orbits of the transported face permutation. -/
noncomputable def faceOrbitEquivDeleteEdge
    (R : RotationSystem G) (e : G.edgeSet) :
    (deleteEdge R e).Face ≃ FaceOrbitDeleteEdge R e :=
  Equiv.Perm.sameCycleQuotientEquiv
    (SimpleGraph.dartEquivDeleteEdge G e)
    (deleteEdge R e).facePerm (facePermDeleteEdge R e)
    (dartEquivDeleteEdge_facePermDeleteEdge R e)

noncomputable def faceOrbitOfSurvivingDart
    (R : RotationSystem G) (e : G.edgeSet)
    (q : {q : G.Dart //
      q ≠ SimpleGraph.dartOfEdge G e ∧
        q ≠ (SimpleGraph.dartOfEdge G e).symm}) :
    FaceOrbitDeleteEdge R e := Quotient.mk _ q

@[simp] theorem faceOrbitOfSurvivingDart_facePerm
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G) (e : G.edgeSet)
    (q : {q : G.Dart //
      q ≠ SimpleGraph.dartOfEdge G e ∧
        q ≠ (SimpleGraph.dartOfEdge G e).symm}) :
    faceOrbitOfSurvivingDart R e (facePermDeleteEdge R e q) =
      faceOrbitOfSurvivingDart R e q := by
  apply Quotient.sound
  exact (Equiv.Perm.SameCycle.refl (facePermDeleteEdge R e) q).apply_left

@[simp] theorem faceOrbitEquivDeleteEdge_faceOfDart
    (R : RotationSystem G) (e : G.edgeSet)
    (q : (G.deleteEdges {(e : Sym2 V)}).Dart) :
    faceOrbitEquivDeleteEdge R e ((deleteEdge R e).faceOfDart q) =
      faceOrbitOfSurvivingDart R e
        (SimpleGraph.dartEquivDeleteEdge G e q) := by
  change Equiv.Perm.sameCycleQuotientEquiv
      (SimpleGraph.dartEquivDeleteEdge G e)
      (deleteEdge R e).facePerm (facePermDeleteEdge R e)
      (dartEquivDeleteEdge_facePermDeleteEdge R e)
      (Quotient.mk _ q) =
    Quotient.mk _ (SimpleGraph.dartEquivDeleteEdge G e q)
  rfl

theorem faceCard_deleteEdge_eq_faceOrbit
    (R : RotationSystem G) (e : G.edgeSet) :
    (deleteEdge R e).faceCard = Fintype.card (FaceOrbitDeleteEdge R e) := by
  unfold RotationSystem.faceCard
  exact Fintype.card_congr (faceOrbitEquivDeleteEdge R e)

end RotationSystem

end GraphFormalization

namespace GraphFormalization

universe u

namespace Equiv.Perm

variable {α : Type u} [Fintype α] [DecidableEq α]

/-! ## Counting permutation orbits -/
/-- A representative point in the support of a cycle factor. -/
noncomputable def cycleFactorPoint
    (σ : Equiv.Perm α) (c : {c // c ∈ σ.cycleFactorsFinset}) : α :=
  Classical.choose
    (Equiv.Perm.IsCycle.nonempty_support
      (Equiv.Perm.mem_cycleFactorsFinset_iff.mp c.2).1)

theorem cycleFactorPoint_mem
    (σ : Equiv.Perm α) (c : {c // c ∈ σ.cycleFactorsFinset}) :
    cycleFactorPoint σ c ∈ c.1.support :=
  Classical.choose_spec
    (Equiv.Perm.IsCycle.nonempty_support
      (Equiv.Perm.mem_cycleFactorsFinset_iff.mp c.2).1)

/-- For a fixed-point-free permutation, its orbits are its cycle factors. -/
noncomputable def sameCycleQuotientEquivCycleFactors
    (σ : Equiv.Perm α) (hσ : ∀ a, σ a ≠ a) :
    Quotient (Equiv.Perm.SameCycle.setoid σ) ≃
      {c // c ∈ σ.cycleFactorsFinset} where
  toFun := Quotient.lift
    (fun a => ⟨σ.cycleOf a,
      Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr
        (Equiv.Perm.mem_support.mpr (hσ a))⟩)
    (fun _ _ h => Subtype.ext h.cycleOf_eq)
  invFun c := Quotient.mk _ (cycleFactorPoint σ c)
  left_inv q := by
    refine Quotient.inductionOn q ?_
    intro a
    apply Quotient.sound
    change σ.SameCycle
      (cycleFactorPoint σ
        ⟨σ.cycleOf a,
          Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr
            (Equiv.Perm.mem_support.mpr (hσ a))⟩) a
    have hp := cycleFactorPoint_mem σ
      ⟨σ.cycleOf a,
        Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr
          (Equiv.Perm.mem_support.mpr (hσ a))⟩
    rw [Equiv.Perm.mem_support_cycleOf_iff' (hσ a)] at hp
    exact hp.symm
  right_inv c := by
    apply Subtype.ext
    exact (Equiv.Perm.cycle_is_cycleOf
      (cycleFactorPoint_mem σ c) c.2).symm

theorem card_sameCycleQuotient_eq_cycleFactors
    (σ : Equiv.Perm α) (hσ : ∀ a, σ a ≠ a) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) =
      σ.cycleFactorsFinset.card := by
  classical
  calc
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) =
        Nat.card {c // c ∈ σ.cycleFactorsFinset} :=
      Nat.card_congr (sameCycleQuotientEquivCycleFactors σ hσ)
    _ = σ.cycleFactorsFinset.card := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_coe _

private theorem swap_braid
    {α : Type u} [Fintype α] [DecidableEq α]
    {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Equiv.swap x z * Equiv.swap z y =
      Equiv.swap x y * Equiv.swap x z := by
  ext a
  simp only [Equiv.Perm.mul_apply]
  simp [Equiv.swap_apply_def]
  split_ifs <;> aesop

/-- Joining two nonempty disjoint lists splices their cyclic permutations. -/
private theorem formPerm_append_splice
    (x y : α) (xs ys : List α)
    (h : ((x :: xs) ++ y :: ys).Nodup) :
    List.formPerm ((x :: xs) ++ y :: ys) =
      Equiv.swap x y * List.formPerm (x :: xs) * List.formPerm (y :: ys) := by
  induction xs generalizing x with
  | nil => simp
  | cons z zs ih =>
      have hxz : x ≠ z := by
        intro e; subst z; exact h.notMem (by simp)
      have hxy : x ≠ y := by
        intro e; subst y; exact h.notMem (by simp)
      have hyz : y ≠ z := by
        intro e; subst z; exact h.of_cons.notMem (by simp)
      calc
        List.formPerm ((x :: z :: zs) ++ y :: ys) =
            Equiv.swap x z * List.formPerm ((z :: zs) ++ y :: ys) := by
          simpa only [List.cons_append] using
            List.formPerm_cons_cons x z (zs ++ y :: ys)
        _ = Equiv.swap x z *
            (Equiv.swap z y * List.formPerm (z :: zs) *
              List.formPerm (y :: ys)) := by rw [ih z h.of_cons]
        _ = (Equiv.swap x z * Equiv.swap z y) *
            List.formPerm (z :: zs) * List.formPerm (y :: ys) := by group
        _ = (Equiv.swap x y * Equiv.swap x z) *
            List.formPerm (z :: zs) * List.formPerm (y :: ys) := by
          rw [swap_braid hxy hxz hyz]
        _ = _ := by
          rw [show List.formPerm (x :: z :: zs) =
            Equiv.swap x z * List.formPerm (z :: zs) from
              List.formPerm_cons_cons x z zs]
          group

private theorem exists_toList_eq_cons
    (σ : Equiv.Perm α) {x : α} (hx : σ x ≠ x) :
    ∃ xs, σ.toList x = x :: xs := by
  cases h : σ.toList x with
  | nil =>
      exact ((Equiv.Perm.toList_eq_nil_iff.mp h)
        (Equiv.Perm.mem_support.mpr hx)).elim
  | cons z zs =>
      have hz : z = x := by
        simpa [h] using Equiv.Perm.getElem_toList σ x 0 (by simp [h])
      subst z
      exact ⟨zs, rfl⟩

/-- The cycle obtained by splicing the cycles through `x` and `y`. -/
noncomputable def spliceCycles
    (σ : Equiv.Perm α) (x y : α) : Equiv.Perm α :=
  Equiv.swap x y * σ.cycleOf x * σ.cycleOf y

theorem spliceCycles_isCycle
    (σ : Equiv.Perm α) {x y : α}
    (hx : σ x ≠ x) (hy : σ y ≠ y)
    (hxy : ¬σ.SameCycle x y) :
    (spliceCycles σ x y).IsCycle := by
  classical
  obtain ⟨xs, hxs⟩ := exists_toList_eq_cons σ hx
  obtain ⟨ys, hys⟩ := exists_toList_eq_cons σ hy
  have hdisj : (σ.toList x).Disjoint (σ.toList y) := by
    intro z hzx hzy
    rw [Equiv.Perm.mem_toList_iff] at hzx hzy
    exact hxy (hzx.1.trans hzy.1.symm)
  have hnodup : ((x :: xs) ++ y :: ys).Nodup := by
    rw [← hxs, ← hys]
    exact List.nodup_append.mpr
      ⟨Equiv.Perm.nodup_toList σ x,
        Equiv.Perm.nodup_toList σ y, by
          intro a ha b hb hab
          subst b
          exact hdisj ha hb⟩
  have hlen : 2 ≤ ((x :: xs) ++ y :: ys).length := by
    simp
    omega
  have hform := formPerm_append_splice x y xs ys hnodup
  rw [← hxs, ← hys, Equiv.Perm.formPerm_toList,
    Equiv.Perm.formPerm_toList] at hform
  unfold spliceCycles
  rw [← hform]
  simpa [hxs, hys] using List.isCycle_formPerm hnodup hlen

private theorem spliceCycles_disjoint_remainder
    (σ : Equiv.Perm α) {x y : α}
    (hx : σ x ≠ x) (hy : σ y ≠ y)
    (hxy : ¬σ.SameCycle x y) :
    (spliceCycles σ x y).Disjoint
      (σ * (σ.cycleOf x)⁻¹ * (σ.cycleOf y)⁻¹) := by
  classical
  let c := σ.cycleOf x
  let d := σ.cycleOf y
  have hc : c ∈ σ.cycleFactorsFinset :=
    Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr
      (Equiv.Perm.mem_support.mpr hx)
  have hd : d ∈ σ.cycleFactorsFinset :=
    Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr
      (Equiv.Perm.mem_support.mpr hy)
  have hcd : c ≠ d := by
    intro h
    apply hxy
    exact (Equiv.Perm.sameCycle_iff_cycleOf_eq_of_mem_support
      (Equiv.Perm.mem_support.mpr hx)
      (Equiv.Perm.mem_support.mpr hy)).2 h
  have hd' : d ∈ (σ * c⁻¹).cycleFactorsFinset := by
    rw [Equiv.Perm.cycleFactorsFinset_mul_inv_mem_eq_sdiff hc]
    simpa only [Finset.mem_sdiff, Finset.mem_singleton] using
      (show d ∈ σ.cycleFactorsFinset ∧ d ≠ c from
        ⟨hd, Ne.symm hcd⟩)
  have hcdDisj : c.Disjoint d :=
    σ.cycleFactorsFinset_pairwise_disjoint hc hd hcd
  have hrc : (σ * c⁻¹ * d⁻¹).Disjoint c := by
    have h₁ :=
      Equiv.Perm.disjoint_mul_inv_of_mem_cycleFactorsFinset hc
    intro z
    by_cases hcz : c z = z
    · exact Or.inr hcz
    have hdz : d z = z := (hcdDisj z).resolve_left hcz
    have hdiz : d⁻¹ z = z := by
      apply d.injective
      simpa using hdz.symm
    exact Or.inl (by
      simpa [Equiv.Perm.mul_apply, hdiz] using
        (h₁ z).resolve_right hcz)
  have hrd : (σ * c⁻¹ * d⁻¹).Disjoint d :=
    Equiv.Perm.disjoint_mul_inv_of_mem_cycleFactorsFinset hd'
  have hrswap :
      (σ * c⁻¹ * d⁻¹).Disjoint (Equiv.swap x y) := by
    intro z
    by_cases hzx : z = x
    · subst z
      exact Or.inl
        ((hrc x).resolve_right (by simpa [c] using hx))
    by_cases hzy : z = y
    · subst z
      exact Or.inl
        ((hrd y).resolve_right (by simpa [d] using hy))
    exact Or.inr (Equiv.swap_apply_of_ne_of_ne hzx hzy)
  change (Equiv.swap x y * c * d).Disjoint _
  intro z
  by_cases hrz : (σ * c⁻¹ * d⁻¹) z = z
  · exact Or.inr hrz
  have hswap : Equiv.swap x y z = z :=
    (hrswap.symm z).resolve_right hrz
  have hcz : c z = z := (hrc.symm z).resolve_right hrz
  have hdz : d z = z := (hrd.symm z).resolve_right hrz
  exact Or.inl (by
    simp [Equiv.Perm.mul_apply, hswap, hcz, hdz])

@[deprecated_arg hxy _hxy (since := "2026-12-07")]
theorem spliceCycles_mul_remainder
    (σ : Equiv.Perm α) {x y : α}
    (hx : σ x ≠ x) (hy : σ y ≠ y)
    (_hxy : ¬σ.SameCycle x y) :
    spliceCycles σ x y *
        (σ * (σ.cycleOf x)⁻¹ * (σ.cycleOf y)⁻¹) =
      Equiv.swap x y * σ := by
  classical
  have hc := Equiv.Perm.self_mem_cycle_factors_commute
    (Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr
      (Equiv.Perm.mem_support.mpr hx))
  have hd := Equiv.Perm.self_mem_cycle_factors_commute
    (Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr
      (Equiv.Perm.mem_support.mpr hy))
  have hcd : Commute (σ.cycleOf x) (σ.cycleOf y) :=
    σ.cycleFactorsFinset_mem_commute'
      (Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr
        (Equiv.Perm.mem_support.mpr hx))
      (Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr
        (Equiv.Perm.mem_support.mpr hy))
  have hcycles : σ.cycleOf x * σ.cycleOf y * σ =
      σ * σ.cycleOf x * σ.cycleOf y := by
    calc
      σ.cycleOf x * σ.cycleOf y * σ =
          σ.cycleOf x * (σ.cycleOf y * σ) := by group
      _ = σ.cycleOf x * (σ * σ.cycleOf y) := by rw [hd.eq]
      _ = (σ.cycleOf x * σ) * σ.cycleOf y := by group
      _ = (σ * σ.cycleOf x) * σ.cycleOf y := by rw [hc.eq]
  have hcancel : σ.cycleOf x * σ.cycleOf y *
      (σ.cycleOf x)⁻¹ * (σ.cycleOf y)⁻¹ = 1 := by
    rw [hcd.eq]
    group
  unfold spliceCycles
  calc
    Equiv.swap x y * σ.cycleOf x * σ.cycleOf y *
          (σ * (σ.cycleOf x)⁻¹ * (σ.cycleOf y)⁻¹) =
        Equiv.swap x y *
          (σ.cycleOf x * σ.cycleOf y * σ) *
            (σ.cycleOf x)⁻¹ * (σ.cycleOf y)⁻¹ := by group
    _ = Equiv.swap x y *
          (σ * σ.cycleOf x * σ.cycleOf y) *
            (σ.cycleOf x)⁻¹ * (σ.cycleOf y)⁻¹ := by rw [hcycles]
    _ = Equiv.swap x y * σ *
          (σ.cycleOf x * σ.cycleOf y *
            (σ.cycleOf x)⁻¹ * (σ.cycleOf y)⁻¹) := by group
    _ = Equiv.swap x y * σ := by rw [hcancel]; simp

/-- Multiplication by a swap joins two different cycles and lowers the count by one. -/
theorem card_cycleFactors_swap_mul_add_one
    (σ : Equiv.Perm α) {x y : α}
    (hx : σ x ≠ x) (hy : σ y ≠ y)
    (hxy : ¬σ.SameCycle x y) :
    (Equiv.swap x y * σ).cycleFactorsFinset.card + 1 =
      σ.cycleFactorsFinset.card := by
  classical
  let c := σ.cycleOf x
  let d := σ.cycleOf y
  let m := spliceCycles σ x y
  let r := σ * c⁻¹ * d⁻¹
  have hc : c ∈ σ.cycleFactorsFinset :=
    Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr
      (Equiv.Perm.mem_support.mpr hx)
  have hd : d ∈ σ.cycleFactorsFinset :=
    Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr
      (Equiv.Perm.mem_support.mpr hy)
  have hcd : c ≠ d := by
    intro h
    apply hxy
    exact (Equiv.Perm.sameCycle_iff_cycleOf_eq_of_mem_support
      (Equiv.Perm.mem_support.mpr hx)
      (Equiv.Perm.mem_support.mpr hy)).2 h
  have hd' : d ∈ (σ * c⁻¹).cycleFactorsFinset := by
    rw [Equiv.Perm.cycleFactorsFinset_mul_inv_mem_eq_sdiff hc]
    simpa only [Finset.mem_sdiff, Finset.mem_singleton] using
      (show d ∈ σ.cycleFactorsFinset ∧ d ≠ c from
        ⟨hd, Ne.symm hcd⟩)
  have hr : r.cycleFactorsFinset =
      (σ.cycleFactorsFinset \ {c}) \ {d} := by
    dsimp [r]
    rw [Equiv.Perm.cycleFactorsFinset_mul_inv_mem_eq_sdiff hd',
      Equiv.Perm.cycleFactorsFinset_mul_inv_mem_eq_sdiff hc]
  have hmcycle : m.IsCycle := spliceCycles_isCycle σ hx hy hxy
  have hmr : m.Disjoint r :=
    spliceCycles_disjoint_remainder σ hx hy hxy
  have hprod : m * r = Equiv.swap x y * σ :=
    spliceCycles_mul_remainder σ hx hy hxy
  have hmnot : m ∉ r.cycleFactorsFinset := by
    intro hm
    have hmm : m ∈ m.cycleFactorsFinset := by
      rw [hmcycle.cycleFactorsFinset_eq_singleton]
      simp
    exact Finset.disjoint_left.mp
      hmr.disjoint_cycleFactorsFinset hmm hm
  have hdErase : d ∈ σ.cycleFactorsFinset.erase c :=
    Finset.mem_erase.mpr ⟨Ne.symm hcd, hd⟩
  have hcCard := Finset.card_erase_add_one hc
  have hdCard := Finset.card_erase_add_one hdErase
  have hmnot' : m ∉ (σ.cycleFactorsFinset \ {c}) \ {d} := by
    rw [← hr]
    exact hmnot
  rw [← hprod, hmr.cycleFactorsFinset_mul_eq_union,
    hmcycle.cycleFactorsFinset_eq_singleton, hr,
    Finset.card_union_of_disjoint]
  · rw [Finset.card_singleton, Finset.sdiff_singleton_eq_erase,
      Finset.sdiff_singleton_eq_erase]
    omega
  · exact Finset.disjoint_left.mpr fun z hz hz' => by
      have hzm : z = m := Finset.mem_singleton.mp hz
      subst z
      exact hmnot' hz'

end Equiv.Perm

end GraphFormalization

namespace GraphFormalization

universe u

namespace Equiv.Perm

variable {α : Type u} [Fintype α] [DecidableEq α]

/-! ## Removing two points without losing an orbit -/
noncomputable def orbitSurvivor
    (σ : Equiv.Perm α) {x y : α}
    (h : ∀ a, ∃ b : {b : α // b ≠ x ∧ b ≠ y},
      σ.SameCycle a b) (a : α) :
    {b : α // b ≠ x ∧ b ≠ y} :=
  Classical.choose (h a)

theorem orbitSurvivor_sameCycle
    {α : Type u} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) {x y : α}
    (h : ∀ a, ∃ b : {b : α // b ≠ x ∧ b ≠ y},
      σ.SameCycle a b) (a : α) :
    σ.SameCycle a (orbitSurvivor σ h a : α) :=
  Classical.choose_spec (h a)

/-- Erasing two points preserves the orbit quotient if every orbit survives. -/
noncomputable def sameCycleQuotientErasePairEquiv
    (σ : Equiv.Perm α) {x y : α} (hxy : x ≠ y)
    (hsurv : ∀ a, ∃ b : {b : α // b ≠ x ∧ b ≠ y},
      σ.SameCycle a b) :
    Quotient
        (Equiv.Perm.SameCycle.setoid
          (Equiv.Perm.erasePairSubtype σ hxy)) ≃
      Quotient (Equiv.Perm.SameCycle.setoid σ) where
  toFun := Quotient.map Subtype.val fun a b h =>
    (Equiv.Perm.sameCycle_erasePairSubtype σ hxy a b).1 h
  invFun := Quotient.lift
    (fun a => Quotient.mk _ (orbitSurvivor σ hsurv a))
    (fun a b hab => Quotient.sound
      ((Equiv.Perm.sameCycle_erasePairSubtype σ hxy _ _).2
        ((orbitSurvivor_sameCycle σ hsurv a).symm.trans
          (hab.trans (orbitSurvivor_sameCycle σ hsurv b)))))
  left_inv q := by
    refine Quotient.inductionOn q ?_
    intro a
    apply Quotient.sound
    apply (Equiv.Perm.sameCycle_erasePairSubtype σ hxy _ _).2
    exact (orbitSurvivor_sameCycle σ hsurv a).symm
  right_inv q := by
    refine Quotient.inductionOn q ?_
    intro a
    apply Quotient.sound
    exact (orbitSurvivor_sameCycle σ hsurv a).symm

theorem card_sameCycleQuotient_erasePairSubtype
    (σ : Equiv.Perm α) {x y : α} (hxy : x ≠ y)
    (hsurv : ∀ a, ∃ b : {b : α // b ≠ x ∧ b ≠ y},
      σ.SameCycle a b) :
    Nat.card
        (Quotient
          (Equiv.Perm.SameCycle.setoid
            (Equiv.Perm.erasePairSubtype σ hxy))) =
      Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) :=
  Nat.card_congr
    (sameCycleQuotientErasePairEquiv σ hxy hsurv)

end Equiv.Perm

namespace RotationSystem

variable {V : Type u} [Fintype V] [DecidableEq V]

variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ## Cutting and joining face orbits -/
/-- Swapping the two orientations before applying the old face permutation. -/
noncomputable def faceSplicePerm
    (R : RotationSystem G) (e : G.edgeSet) : Equiv.Perm G.Dart :=
  Equiv.swap (SimpleGraph.dartOfEdge G e)
      (SimpleGraph.dartOfEdge G e).symm * R.facePerm

@[simp] theorem faceSplicePerm_apply
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G) (e : G.edgeSet) (q : G.Dart) :
    faceSplicePerm R e q =
      Equiv.swap (SimpleGraph.dartOfEdge G e)
        (SimpleGraph.dartOfEdge G e).symm (R.facePerm q) :=
  rfl

theorem faceSplicePerm_apply_ne_self
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G) (e : G.edgeSet)
    (hfaces : ¬R.facePerm.SameCycle
      (SimpleGraph.dartOfEdge G e)
      (SimpleGraph.dartOfEdge G e).symm)
    (q : G.Dart) :
    faceSplicePerm R e q ≠ q := by
  let d := SimpleGraph.dartOfEdge G e
  intro hq
  by_cases hφd : R.facePerm q = d
  · have hqs : q = d.symm := by
      simpa [faceSplicePerm, d, hφd] using hq.symm
    apply hfaces
    rw [hqs] at hφd
    exact ((Equiv.Perm.SameCycle.refl R.facePerm d.symm).apply_right
      |>.trans (hφd.sameCycle R.facePerm)).symm
  by_cases hφs : R.facePerm q = d.symm
  · have hqd : q = d := by
      simpa [faceSplicePerm, d, hφs] using hq.symm
    apply hfaces
    rw [hqd] at hφs
    exact (Equiv.Perm.SameCycle.refl R.facePerm d).apply_right.trans
      (hφs.sameCycle R.facePerm)
  have hφd' : R.rotation q.symm ≠ d := by
    simpa using hφd
  have hφs' : R.rotation q.symm ≠ d.symm := by
    simpa using hφs
  apply R.facePerm_apply_ne_self q
  simpa [faceSplicePerm, d, Equiv.swap_apply_def, hφd', hφs'] using hq

/-- The transported face permutation is obtained by splicing and erasing. -/
theorem facePermDeleteEdge_eq_erasePairSubtype
    (R : RotationSystem G) (e : G.edgeSet) :
    facePermDeleteEdge R e =
      Equiv.Perm.erasePairSubtype (faceSplicePerm R e)
        (SimpleGraph.dartOfEdge_symm_ne G e).symm := by
  classical
  apply Equiv.ext
  intro q
  apply Subtype.ext
  rw [coe_facePermDeleteEdge, Equiv.Perm.coe_erasePairSubtype]
  simpa only [faceSplicePerm, RotationSystem.facePerm,
    RotationSystem.reversePerm_apply, mul_assoc] using
    Equiv.Perm.erasePair_comp_involution
      R.rotation (RotationSystem.reversePerm G)
      (fun a => SimpleGraph.Dart.symm_symm a)
      rfl
      (SimpleGraph.Dart.symm_symm (SimpleGraph.dartOfEdge G e))
      (SimpleGraph.dartOfEdge_symm_ne G e).symm
      q.2.1 q.2.2

theorem faceSplicePerm_orbit_survives
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G) (e : G.edgeSet)
    (hfaces : ¬R.facePerm.SameCycle
      (SimpleGraph.dartOfEdge G e)
      (SimpleGraph.dartOfEdge G e).symm) :
    ∀ q, ∃ r : {r : G.Dart //
        r ≠ SimpleGraph.dartOfEdge G e ∧
          r ≠ (SimpleGraph.dartOfEdge G e).symm},
      (faceSplicePerm R e).SameCycle q r := by
  let d := SimpleGraph.dartOfEdge G e
  have hdφ : R.facePerm d ≠ d := R.facePerm_apply_ne_self d
  have hsφ : R.facePerm d.symm ≠ d.symm :=
    R.facePerm_apply_ne_self d.symm
  have hdφs : R.facePerm d ≠ d.symm := by
    intro h
    apply hfaces
    exact (Equiv.Perm.SameCycle.refl R.facePerm d).apply_right.trans
      (h.sameCycle R.facePerm)
  have hsφd : R.facePerm d.symm ≠ d := by
    intro h
    apply hfaces
    exact ((Equiv.Perm.SameCycle.refl R.facePerm d.symm).apply_right.trans
      (h.sameCycle R.facePerm)).symm
  have hdstep : faceSplicePerm R e d = R.facePerm d := by
    change Equiv.swap d d.symm (R.facePerm d) = R.facePerm d
    exact Equiv.swap_apply_of_ne_of_ne hdφ hdφs
  have hsstep : faceSplicePerm R e d.symm = R.facePerm d.symm := by
    change Equiv.swap d d.symm (R.facePerm d.symm) = R.facePerm d.symm
    exact Equiv.swap_apply_of_ne_of_ne hsφd hsφ
  intro q
  by_cases hqd : q = d
  · subst q
    refine ⟨⟨R.facePerm d, hdφ, hdφs⟩, ?_⟩
    have h :=
      (Equiv.Perm.SameCycle.refl (faceSplicePerm R e) d).apply_right
    rwa [hdstep] at h
  by_cases hqs : q = d.symm
  · subst q
    refine ⟨⟨R.facePerm d.symm, hsφd, hsφ⟩, ?_⟩
    have h :=
      (Equiv.Perm.SameCycle.refl (faceSplicePerm R e) d.symm).apply_right
    rwa [hsstep] at h
  exact ⟨⟨q, hqd, hqs⟩,
    Equiv.Perm.SameCycle.refl (faceSplicePerm R e) q⟩

theorem faceOrbitDeleteEdge_card_eq_faceSplicePerm
    (R : RotationSystem G) (e : G.edgeSet)
    (hfaces : ¬R.facePerm.SameCycle
      (SimpleGraph.dartOfEdge G e)
      (SimpleGraph.dartOfEdge G e).symm) :
    Nat.card (FaceOrbitDeleteEdge R e) =
      Nat.card (Quotient
        (Equiv.Perm.SameCycle.setoid (faceSplicePerm R e))) := by
  change Nat.card (Quotient (Equiv.Perm.SameCycle.setoid
    (facePermDeleteEdge R e))) = _
  rw [facePermDeleteEdge_eq_erasePairSubtype]
  exact Equiv.Perm.card_sameCycleQuotient_erasePairSubtype
    (faceSplicePerm R e)
    (SimpleGraph.dartOfEdge_symm_ne G e).symm
    (faceSplicePerm_orbit_survives R e hfaces)

/-- Deleting an edge whose two sides are different joins exactly two faces. -/
theorem faceCard_deleteEdge_add_one
    (R : RotationSystem G) (e : G.edgeSet)
    (hfaces : ¬R.facePerm.SameCycle
      (SimpleGraph.dartOfEdge G e)
      (SimpleGraph.dartOfEdge G e).symm) :
    (deleteEdge R e).faceCard + 1 = R.faceCard := by
  classical
  let d := SimpleGraph.dartOfEdge G e
  have hd : R.facePerm d ≠ d := R.facePerm_apply_ne_self d
  have hs : R.facePerm d.symm ≠ d.symm :=
    R.facePerm_apply_ne_self d.symm
  calc
    (deleteEdge R e).faceCard + 1 =
        Fintype.card (FaceOrbitDeleteEdge R e) + 1 := by
      rw [faceCard_deleteEdge_eq_faceOrbit]
    _ = Nat.card (FaceOrbitDeleteEdge R e) + 1 := by
      rw [Nat.card_eq_fintype_card]
    _ = Nat.card
          (Quotient
            (Equiv.Perm.SameCycle.setoid (faceSplicePerm R e))) + 1 := by
      rw [faceOrbitDeleteEdge_card_eq_faceSplicePerm R e hfaces]
    _ = (faceSplicePerm R e).cycleFactorsFinset.card + 1 := by
      rw [Equiv.Perm.card_sameCycleQuotient_eq_cycleFactors]
      exact faceSplicePerm_apply_ne_self R e hfaces
    _ = R.facePerm.cycleFactorsFinset.card := by
      simpa [faceSplicePerm, d] using
        Equiv.Perm.card_cycleFactors_swap_mul_add_one
          R.facePerm hd hs hfaces
    _ = Nat.card R.Face := by
      symm
      exact Equiv.Perm.card_sameCycleQuotient_eq_cycleFactors
        R.facePerm R.facePerm_apply_ne_self
    _ = R.faceCard := by
      rw [Nat.card_eq_fintype_card]
      rfl

end RotationSystem

end GraphFormalization

namespace GraphFormalization

universe u

namespace SimpleGraph

variable {V : Type u} [Fintype V] [DecidableEq V]

variable (G : SimpleGraph V) [DecidableRel G.Adj]

@[simp] theorem card_edgeFinset_deleteEdge_add_one (e : G.edgeSet) :
    (G.deleteEdges {(e : Sym2 V)}).edgeFinset.card + 1 =
      G.edgeFinset.card := by
  have hdel :
      (G.deleteEdges {(e : Sym2 V)}).edgeFinset =
        G.edgeFinset.erase (e : Sym2 V) := by
    ext f
    simp [and_comm]
  rw [hdel]
  exact Finset.card_erase_add_one (by simp)

end SimpleGraph

end GraphFormalization

namespace GraphFormalization

universe u

open SimpleGraph

namespace RotationSystem

variable {V : Type u} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Connectivity on the active vertices rules out a two-dart face orbit. -/
theorem facePerm_sq_ne_self_of_preconnectedOnSupport
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : RotationSystem G) (hconn : PreconnectedOnSupport G)
    (hcard : 3 ≤ G.support.ncard) (d : G.Dart) :
    R.facePerm (R.facePerm d) ≠ d := by
  intro hsq
  obtain ⟨hfstLeaf, hsndLeaf⟩ :=
    R.endpoint_neighborSets_subsingleton_of_facePerm_sq_eq d hsq
  have hsndMem : d.snd ∈ G.neighborSet d.fst := d.adj
  have hfstMem : d.fst ∈ G.neighborSet d.snd := G.symm d.adj
  have hfstSupport : d.fst ∈ G.support := by
    rw [SimpleGraph.mem_support]
    exact ⟨d.snd, d.adj⟩
  have hall : ∀ z ∈ G.support, z = d.fst ∨ z = d.snd := by
    intro z hz
    have hr : Relation.ReflTransGen G.Adj d.fst z :=
      (G.reachable_iff_reflTransGen d.fst z).1
        (hconn d.fst z hfstSupport hz)
    clear hz
    induction hr with
    | refl => exact Or.inl rfl
    | tail _ hyz ih =>
        rcases ih with rfl | rfl
        · exact Or.inr (hfstLeaf hyz hsndMem)
        · exact Or.inl (hsndLeaf hyz hfstMem)
  have hsubset : G.support ⊆ ({d.fst, d.snd} : Set V) := by
    intro z hz
    rcases hall z hz with rfl | rfl <;> simp
  have hle : G.support.ncard ≤ 2 := by
    calc
      G.support.ncard ≤ ({d.fst, d.snd} : Set V).ncard :=
        Set.ncard_le_ncard hsubset
      _ = 2 := by simp [d.fst_ne_snd]
  omega
end RotationSystem

namespace SphericalRotationSystem

variable {V : Type u} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Delete an edge separating two faces while retaining the active connected part. -/
noncomputable def deleteEdge
    (S : SphericalRotationSystem G) (e : G.edgeSet)
    (hconn : PreconnectedOnSupport
      (G.deleteEdges {(e : Sym2 V)}))
    (hsupport :
      (G.deleteEdges {(e : Sym2 V)}).support = G.support)
    (hfaces : ¬S.rotation.facePerm.SameCycle
      (SimpleGraph.dartOfEdge G e)
      (SimpleGraph.dartOfEdge G e).symm)
    (hcard : 3 ≤ G.support.ncard) :
    SphericalRotationSystem (G.deleteEdges {(e : Sym2 V)}) where
  rotation := RotationSystem.deleteEdge S.rotation e
  preconnectedOnSupport := hconn
  euler := by
    have hOld := S.euler_edgeFinset
    have hEdge := SimpleGraph.card_edgeFinset_deleteEdge_add_one G e
    have hFace :=
      RotationSystem.faceCard_deleteEdge_add_one S.rotation e hfaces
    have hEdgeCard :
        Nat.card (G.deleteEdges {(e : Sym2 V)}).edgeSet =
          (G.deleteEdges {(e : Sym2 V)}).edgeFinset.card := by
      rw [Nat.card_eq_fintype_card]
      exact _root_.SimpleGraph.card_edgeSet
    have hFaceCard :
        Nat.card (RotationSystem.deleteEdge S.rotation e).Face =
          (RotationSystem.deleteEdge S.rotation e).faceCard := by
      rw [Nat.card_eq_fintype_card]
      rfl
    rw [hEdgeCard, hFaceCard, hsupport]
    omega
  facePerm_sq_ne_self := by
    intro d
    have hcard' :
        3 ≤ (G.deleteEdges {(e : Sym2 V)}).support.ncard := by
      rwa [hsupport]
    exact
      RotationSystem.facePerm_sq_ne_self_of_preconnectedOnSupport
        (RotationSystem.deleteEdge S.rotation e) hconn hcard' d

end SphericalRotationSystem

end GraphFormalization

namespace GraphFormalization

universe u

namespace Equiv.Perm

variable {α : Type u} [Fintype α] [DecidableEq α]

private theorem exists_toList_eq_append_cons
    (σ : Equiv.Perm α) {x y : α}
    (hx : σ x ≠ x) (hxy : x ≠ y)
    (hsame : σ.SameCycle x y) :
    ∃ xs ys, σ.toList x = (x :: xs) ++ y :: ys := by
  obtain ⟨zs, hzs⟩ := exists_toList_eq_cons σ hx
  have hyList : y ∈ σ.toList x :=
    Equiv.Perm.mem_toList_iff.mpr
      ⟨hsame, Equiv.Perm.mem_support.mpr hx⟩
  have hyTail : y ∈ zs := by
    rw [hzs] at hyList
    rcases List.mem_cons.mp hyList with hyx | hyz
    · exact (hxy hyx.symm).elim
    · exact hyz
  have split : ∀ {l : List α}, y ∈ l →
      ∃ xs ys, l = xs ++ y :: ys := by
    intro l hl
    induction l with
    | nil => simp at hl
    | cons a l ih =>
        rcases List.mem_cons.mp hl with hya | hyl
        · subst a
          exact ⟨[], l, rfl⟩
        · obtain ⟨xs, ys, rfl⟩ := ih hyl
          exact ⟨a :: xs, ys, rfl⟩
  obtain ⟨xs, ys, hsplit⟩ := split hyTail
  refine ⟨xs, ys, ?_⟩
  rw [hzs, hsplit]
  rfl

/-- Multiplication by a swap cuts one cycle into two when both resulting
pieces remain nontrivial. -/
theorem card_cycleFactors_add_one_swap_mul
    (σ : Equiv.Perm α) {x y : α}
    (hx : σ x ≠ x) (hy : σ y ≠ y) (hxy : x ≠ y)
    (hsame : σ.SameCycle x y)
    (hτx : (Equiv.swap x y * σ) x ≠ x)
    (hτy : (Equiv.swap x y * σ) y ≠ y) :
    σ.cycleFactorsFinset.card + 1 =
      (Equiv.swap x y * σ).cycleFactorsFinset.card := by
  classical
  obtain ⟨xs, ys, hlist⟩ :=
    exists_toList_eq_append_cons σ hx hxy hsame
  let A := x :: xs
  let B := y :: ys
  let p := A.formPerm
  let q := B.formPerm
  let c := σ.cycleOf x
  let r := σ * c⁻¹
  let τ := Equiv.swap x y * σ
  have hAB : (A ++ B).Nodup := by
    simpa [A, B, hlist] using Equiv.Perm.nodup_toList σ x
  obtain ⟨hA, hB, hcross⟩ := List.nodup_append.mp hAB
  have hdisjList : A.Disjoint B := by
    intro z hzA hzB
    exact hcross z hzA z hzB rfl
  have hxA : x ∈ A := by simp [A]
  have hyB : y ∈ B := by simp [B]
  have hxB : x ∉ B := by
    intro hxB
    exact hdisjList hxA hxB
  have hyA : y ∉ A := by
    intro hyA
    exact hdisjList hyA hyB
  have hqx : q x = x := List.formPerm_apply_of_notMem hxB
  have hpy : p y = y := List.formPerm_apply_of_notMem hyA
  have hc : c ∈ σ.cycleFactorsFinset :=
    Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr
      (Equiv.Perm.mem_support.mpr hx)
  have hrc : r.Disjoint c := by
    simpa [r] using
      Equiv.Perm.disjoint_mul_inv_of_mem_cycleFactorsFinset hc
  have hcx : c x ≠ x := by simpa [c] using hx
  have hcy : c y ≠ y := by
    intro h
    exact hy (hsame.cycleOf_apply.symm.trans h)
  have hrx : r x = x := (hrc x).resolve_right hcx
  have hry : r y = y := (hrc y).resolve_right hcy
  have hform : c = Equiv.swap x y * p * q := by
    have h := formPerm_append_splice x y xs ys hAB
    rw [← hlist, Equiv.Perm.formPerm_toList] at h
    simpa [A, B, p, q, c] using h
  have hcr : c * r = σ := by
    have hcomm := Equiv.Perm.self_mem_cycle_factors_commute hc
    calc
      c * r = c * (σ * c⁻¹) := rfl
      _ = (c * σ) * c⁻¹ := by group
      _ = (σ * c) * c⁻¹ := by rw [hcomm.eq]
      _ = σ := by group
  have hτprod : τ = p * q * r := by
    dsimp [τ]
    rw [← hcr, hform]
    simp only [mul_assoc]
    rw [← mul_assoc (Equiv.swap x y) (Equiv.swap x y),
      Equiv.swap_mul_self]
    simp
  have hlenA : 2 ≤ A.length := by
    by_contra hlen
    have hpfix : p x = x :=
      (List.formPerm_apply_mem_eq_self_iff A hA x hxA).2
        (by omega)
    apply hτx
    rw [show Equiv.swap x y * σ = τ by rfl, hτprod]
    simp [Equiv.Perm.mul_apply, hrx, hqx, hpfix]
  have hlenB : 2 ≤ B.length := by
    by_contra hlen
    have hqfix : q y = y :=
      (List.formPerm_apply_mem_eq_self_iff B hB y hyB).2
        (by omega)
    apply hτy
    rw [show Equiv.swap x y * σ = τ by rfl, hτprod]
    simp [Equiv.Perm.mul_apply, hry, hqfix, hpy]
  have hpCycle : p.IsCycle := List.isCycle_formPerm hA hlenA
  have hqCycle : q.IsCycle := List.isCycle_formPerm hB hlenB
  have hpq : p.Disjoint q :=
    (List.formPerm_disjoint_iff hA hB hlenA hlenB).2 hdisjList
  have hpr : p.Disjoint r := by
    intro z
    by_cases hpz : p z = z
    · exact Or.inl hpz
    · have hzA : z ∈ A := List.mem_of_formPerm_apply_ne hpz
      have hzList : z ∈ σ.toList x := by
        rw [hlist]
        exact List.mem_append_left B hzA
      have hzc : z ∈ c.support := by
        change z ∈ (σ.cycleOf x).support
        rw [Equiv.Perm.mem_support_cycleOf_iff' hx]
        exact (Equiv.Perm.mem_toList_iff.mp hzList).1
      exact Or.inr ((hrc z).resolve_right
        (Equiv.Perm.mem_support.mp hzc))
  have hqr : q.Disjoint r := by
    intro z
    by_cases hqz : q z = z
    · exact Or.inl hqz
    · have hzB : z ∈ B := List.mem_of_formPerm_apply_ne hqz
      have hzList : z ∈ σ.toList x := by
        rw [hlist]
        exact List.mem_append_right A hzB
      have hzc : z ∈ c.support := by
        change z ∈ (σ.cycleOf x).support
        rw [Equiv.Perm.mem_support_cycleOf_iff' hx]
        exact (Equiv.Perm.mem_toList_iff.mp hzList).1
      exact Or.inr ((hrc z).resolve_right
        (Equiv.Perm.mem_support.mp hzc))
  have hpτ : p ∈ τ.cycleFactorsFinset := by
    rw [Equiv.Perm.mem_cycleFactorsFinset_iff]
    refine ⟨hpCycle, ?_⟩
    intro z hz
    have hpz : p z ≠ z := Equiv.Perm.mem_support.mp hz
    have hqz : q z = z := (hpq z).resolve_left hpz
    have hrz : r z = z := (hpr z).resolve_left hpz
    rw [hτprod]
    simp [Equiv.Perm.mul_apply, hqz, hrz]
  have hqτ : q ∈ τ.cycleFactorsFinset := by
    rw [Equiv.Perm.mem_cycleFactorsFinset_iff]
    refine ⟨hqCycle, ?_⟩
    intro z hz
    have hqz : q z ≠ z := Equiv.Perm.mem_support.mp hz
    have hrz : r z = z := (hqr z).resolve_left hqz
    have hpqz : p (q z) = q z := by
      rcases hpq (q z) with hpfix | hqfix
      · exact hpfix
      · exact (hqz (q.injective hqfix)).elim
    rw [hτprod]
    simp [Equiv.Perm.mul_apply, hrz, hpqz]
  have hpx : p x ≠ x :=
    (List.formPerm_apply_mem_ne_self_iff A hA x hxA).2 hlenA
  have hqy : q y ≠ y :=
    (List.formPerm_apply_mem_ne_self_iff B hB y hyB).2 hlenB
  have hnot : ¬τ.SameCycle x y := by
    intro h
    have hpOf : p = τ.cycleOf x :=
      Equiv.Perm.cycle_is_cycleOf
        (Equiv.Perm.mem_support.mpr hpx) hpτ
    have hqOf : q = τ.cycleOf y :=
      Equiv.Perm.cycle_is_cycleOf
        (Equiv.Perm.mem_support.mpr hqy) hqτ
    have hpqeq : p = q :=
      hpOf.trans (h.cycleOf_eq.trans hqOf.symm)
    apply hpx
    exact (congrArg (fun f : Equiv.Perm α => f x) hpqeq).trans hqx
  have hcard := card_cycleFactors_swap_mul_add_one
    τ hτx hτy hnot
  have hcancel : Equiv.swap x y * τ = σ := by
    dsimp [τ]
    simp only [← mul_assoc, Equiv.swap_mul_self, one_mul]
  rwa [hcancel] at hcard
end Equiv.Perm

end GraphFormalization


namespace GraphFormalization

universe u

namespace RotationSystem

open SimpleGraph

variable {V : Type u} [Fintype V] [DecidableEq V]
variable {G H : SimpleGraph V} [DecidableRel G.Adj]

/-- If an edge is absent from a spanning subgraph, neither endpoint rotation
can consist only of that edge. -/
theorem rotation_dart_ne_self_of_spanning_avoids
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {H : SimpleGraph V}
    [DecidableRel G.Adj]
    (R : RotationSystem G) (hHG : H ≤ G)
    (hsupport : H.support = G.support) (e : G.edgeSet)
    (heH : (e : Sym2 V) ∉ H.edgeSet) (d : G.Dart)
    (hde : d.edge = (e : Sym2 V)) : R.rotation d ≠ d := by
  intro hfix
  have hdSupportG : d.fst ∈ G.support := by
    rw [SimpleGraph.mem_support]
    exact ⟨d.snd, d.adj⟩
  have hdSupportH : d.fst ∈ H.support := by
    rwa [hsupport]
  rw [SimpleGraph.mem_support] at hdSupportH
  obtain ⟨w, hdw⟩ := hdSupportH
  let qH : H.Dart := { toProd := (d.fst, w), adj := hdw }
  let qG : G.Dart := SimpleGraph.Dart.ofLE hHG qH
  have hcycle : R.rotation.SameCycle qG d := by
    apply (R.sameCycle_iff_fst_eq qG d).2
    rfl
  have hqd : qG = d := hcycle.eq_of_right hfix
  apply heH
  have hqEdge : qG.edge ∈ H.edgeSet := by
    simp [qG]
  rw [hqd, hde] at hqEdge
  exact hqEdge

/-- Splicing along an edge outside a retained spanning subgraph creates no
fixed dart, independently of whether the two sides initially lie on the same
face. -/
theorem faceSplicePerm_apply_ne_self_of_spanning_avoids
    (R : RotationSystem G) (hHG : H ≤ G)
    (hsupport : H.support = G.support) (e : G.edgeSet)
    (heH : (e : Sym2 V) ∉ H.edgeSet) (q : G.Dart) :
    faceSplicePerm R e q ≠ q := by
  let d := SimpleGraph.dartOfEdge G e
  have hdEdge : d.edge = (e : Sym2 V) :=
    SimpleGraph.dartOfEdge_edge G e
  have hsEdge : d.symm.edge = (e : Sym2 V) := by
    simp [d]
  have hdRot := R.rotation_dart_ne_self_of_spanning_avoids
    hHG hsupport e heH d hdEdge
  have hsRot := R.rotation_dart_ne_self_of_spanning_avoids
    hHG hsupport e heH d.symm hsEdge
  have hdφs : R.facePerm d ≠ d.symm := by
    simpa [RotationSystem.facePerm_apply] using hsRot
  have hsφd : R.facePerm d.symm ≠ d := by
    simpa [RotationSystem.facePerm_apply] using hdRot
  intro hq
  by_cases hφd : R.facePerm q = d
  · have hqs : q = d.symm := by
      have hq' := hq
      rw [faceSplicePerm_apply, hφd] at hq'
      simpa [d] using hq'.symm
    subst q
    exact hsφd hφd
  by_cases hφs : R.facePerm q = d.symm
  · have hqd : q = d := by
      have hq' := hq
      rw [faceSplicePerm_apply, hφs] at hq'
      simpa [d] using hq'.symm
    subst q
    exact hdφs hφs
  apply R.facePerm_apply_ne_self q
  have hq' := hq
  change Equiv.swap d d.symm (R.facePerm q) = q at hq'
  rw [Equiv.swap_apply_of_ne_of_ne hφd hφs] at hq'
  exact hq'

end RotationSystem

end GraphFormalization



namespace GraphFormalization

universe u

open SimpleGraph

namespace SimpleGraph

variable {V : Type u} [Fintype V] [DecidableEq V]
variable {G H : SimpleGraph V}

/-- An edge outside a subgraph can be deleted without removing the subgraph. -/
theorem le_deleteEdge_of_le_of_not_mem
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {H : SimpleGraph V}
    (hHG : H ≤ G) (e : G.edgeSet)
    (heH : (e : Sym2 V) ∉ H.edgeSet) :
    H ≤ G.deleteEdges {(e : Sym2 V)} := by
  intro x y hxy
  rw [SimpleGraph.deleteEdges_adj]
  refine ⟨hHG hxy, ?_⟩
  simp only [Set.mem_singleton_iff]
  intro heq
  apply heH
  rw [← heq]
  simpa using hxy

/-- A retained spanning subgraph forces edge deletion to preserve the support. -/
theorem support_deleteEdges_eq_of_spanning_le
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {H : SimpleGraph V}
    {s : Set (Sym2 V)}
    (hH : H ≤ G.deleteEdges s)
    (hsupport : H.support = G.support) :
    (G.deleteEdges s).support = G.support := by
  apply Set.Subset.antisymm
  · exact SimpleGraph.support_mono
      (SimpleGraph.deleteEdges_le s)
  · rw [← hsupport]
    exact SimpleGraph.support_mono hH

/-- Connectivity of a retained spanning subgraph survives ambient edge deletion. -/
theorem preconnectedOnSupport_deleteEdges_of_spanning_le
    {s : Set (Sym2 V)}
    (hH : H ≤ G.deleteEdges s)
    (hsupport : H.support = G.support)
    (hconn : PreconnectedOnSupport H) :
    PreconnectedOnSupport (G.deleteEdges s) := by
  have hs := support_deleteEdges_eq_of_spanning_le hH hsupport
  intro x y hx hy
  have hxH : x ∈ H.support := by
    rw [hsupport, ← hs]
    exact hx
  have hyH : y ∈ H.support := by
    rw [hsupport, ← hs]
    exact hy
  exact ((G.deleteEdges s).reachable_iff_reflTransGen x y).2
    (((H.reachable_iff_reflTransGen x y).1
      (hconn x y hxH hyH)).mono hH)

/-- A proper supergraph contains an edge absent from the smaller graph. -/
theorem exists_edge_not_mem_of_le_of_ne
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {H : SimpleGraph V}
    (hHG : H ≤ G) (hne : H ≠ G) :
    ∃ e : G.edgeSet, (e : Sym2 V) ∉ H.edgeSet := by
  by_contra h
  push Not at h
  apply hne
  apply le_antisymm hHG
  intro x y hxy
  have he : s(x, y) ∈ G.edgeSet := by simpa using hxy
  simpa using h ⟨s(x, y), he⟩

end SimpleGraph

namespace SphericalRotationSystem

variable {V : Type u} [Fintype V] [DecidableEq V]
variable {G H : SimpleGraph V} [DecidableRel G.Adj]

/-- If a proper extension has a face-separating extra edge, deletion makes
strict progress toward the prescribed spanning subgraph. -/
theorem exists_deleteEdgeToward
    (S : SphericalRotationSystem G) (H : SimpleGraph V)
    (hHG : H ≤ G) (hconnH : PreconnectedOnSupport H)
    (hsupport : H.support = G.support)
    (hcard : 3 ≤ H.support.ncard) (hne : H ≠ G)
    (hfaces : ∀ e : G.edgeSet,
      (e : Sym2 V) ∉ H.edgeSet →
      ¬S.rotation.facePerm.SameCycle
        (SimpleGraph.dartOfEdge G e)
        (SimpleGraph.dartOfEdge G e).symm) :
    ∃ e : G.edgeSet,
      (e : Sym2 V) ∉ H.edgeSet ∧
      H ≤ G.deleteEdges {(e : Sym2 V)} ∧
      (G.deleteEdges {(e : Sym2 V)}).support = G.support ∧
      (G.deleteEdges {(e : Sym2 V)}).edgeFinset.card <
        G.edgeFinset.card ∧
      Nonempty
        (SphericalRotationSystem
          (G.deleteEdges {(e : Sym2 V)})) := by
  obtain ⟨e, heH⟩ :=
    SimpleGraph.exists_edge_not_mem_of_le_of_ne hHG hne
  have hHdel : H ≤ G.deleteEdges {(e : Sym2 V)} :=
    SimpleGraph.le_deleteEdge_of_le_of_not_mem hHG e heH
  have hsuppDel :
      (G.deleteEdges {(e : Sym2 V)}).support = G.support :=
    SimpleGraph.support_deleteEdges_eq_of_spanning_le hHdel hsupport
  have hconnDel : PreconnectedOnSupport
      (G.deleteEdges {(e : Sym2 V)}) :=
    SimpleGraph.preconnectedOnSupport_deleteEdges_of_spanning_le
      hHdel hsupport hconnH
  have hcardG : 3 ≤ G.support.ncard := by
    rwa [← hsupport]
  have hlt :
      (G.deleteEdges {(e : Sym2 V)}).edgeFinset.card <
        G.edgeFinset.card := by
    have hEdge := SimpleGraph.card_edgeFinset_deleteEdge_add_one G e
    omega
  refine ⟨e, heH, hHdel, hsuppDel, hlt, ?_⟩
  exact ⟨S.deleteEdge e hconnDel hsuppDel
    (hfaces e heH) hcardG⟩

/-- Finite iteration of face-separating deletions reaches a fixed connected
spanning subgraph. The hypothesis is imposed on every intermediate spherical
rotation system, so the conclusion contains no deletion sequence data. -/
theorem exists_of_faceSeparating_deletions
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (H : SimpleGraph V) (hconnH : PreconnectedOnSupport H)
    (hcard : 3 ≤ H.support.ncard)
    (hstep :
      ∀ (K : SimpleGraph V) (T : SphericalRotationSystem K),
        H ≤ K → H.support = K.support → H ≠ K →
        ∃ e : K.edgeSet,
          (e : Sym2 V) ∉ H.edgeSet ∧
          ¬T.rotation.facePerm.SameCycle
            (SimpleGraph.dartOfEdge K e)
            (SimpleGraph.dartOfEdge K e).symm)
    (S : SphericalRotationSystem G) (hHG : H ≤ G)
    (hsupport : H.support = G.support) :
    Nonempty (SphericalRotationSystem H) := by
  classical
  let P : SimpleGraph V → Prop := fun K =>
    H ≤ K → H.support = K.support →
      SphericalRotationSystem K →
        Nonempty (SphericalRotationSystem H)
  have hAll : ∀ n : ℕ, ∀ K : SimpleGraph V,
      Nat.card K.edgeSet = n → P K := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih K hKn hHK hsuppK T
    by_cases hEq : H = K
    · subst K
      exact ⟨T⟩
    · obtain ⟨e, heH, hfaces⟩ :=
        hstep K T hHK hsuppK hEq
      have hHKdel : H ≤ K.deleteEdges {(e : Sym2 V)} :=
        SimpleGraph.le_deleteEdge_of_le_of_not_mem hHK e heH
      have hsuppDel :
          (K.deleteEdges {(e : Sym2 V)}).support = K.support :=
        SimpleGraph.support_deleteEdges_eq_of_spanning_le
          hHKdel hsuppK
      have hconnDel : PreconnectedOnSupport
          (K.deleteEdges {(e : Sym2 V)}) :=
        SimpleGraph.preconnectedOnSupport_deleteEdges_of_spanning_le
          hHKdel hsuppK hconnH
      have hcardK : 3 ≤ K.support.ncard := by
        rwa [← hsuppK]
      let T' : SphericalRotationSystem
          (K.deleteEdges {(e : Sym2 V)}) :=
        T.deleteEdge e hconnDel hsuppDel hfaces hcardK
      have hOldCard :
          Nat.card K.edgeSet = K.edgeFinset.card := by
        rw [Nat.card_eq_fintype_card]
        exact _root_.SimpleGraph.card_edgeSet
      have hNewCard :
          Nat.card (K.deleteEdges {(e : Sym2 V)}).edgeSet =
            (K.deleteEdges {(e : Sym2 V)}).edgeFinset.card := by
        rw [Nat.card_eq_fintype_card]
        exact _root_.SimpleGraph.card_edgeSet
      have hEdge :=
        SimpleGraph.card_edgeFinset_deleteEdge_add_one K e
      have hlt :
          Nat.card (K.deleteEdges {(e : Sym2 V)}).edgeSet <
            Nat.card K.edgeSet := by
        omega
      have hltN :
          Nat.card (K.deleteEdges {(e : Sym2 V)}).edgeSet < n := by
        omega
      exact ih _ hltN _ rfl hHKdel
        (hsuppK.trans hsuppDel.symm) T'
  exact hAll (Nat.card G.edgeSet) G rfl hHG hsupport S

end SphericalRotationSystem

end GraphFormalization

namespace GraphFormalization

universe u

namespace RotationSystem

open SimpleGraph

variable {V : Type u} [Fintype V] [DecidableEq V]
variable {G H : SimpleGraph V} [DecidableRel G.Adj]

theorem faceSplicePerm_orbit_survives_of_sameFace
    (R : RotationSystem G) (hHG : H ≤ G)
    (hsupport : H.support = G.support) (e : G.edgeSet)
    (heH : (e : Sym2 V) ∉ H.edgeSet)
    (hfaces : R.facePerm.SameCycle
      (SimpleGraph.dartOfEdge G e)
      (SimpleGraph.dartOfEdge G e).symm) :
    ∀ q, ∃ r : {r : G.Dart //
        r ≠ SimpleGraph.dartOfEdge G e ∧
          r ≠ (SimpleGraph.dartOfEdge G e).symm},
      (faceSplicePerm R e).SameCycle q r := by
  let d := SimpleGraph.dartOfEdge G e
  let τ := faceSplicePerm R e
  have hne : d ≠ d.symm := by
    simpa [d] using (SimpleGraph.dartOfEdge_symm_ne G e).symm
  have hφd : R.facePerm d ≠ d := R.facePerm_apply_ne_self d
  have hφs : R.facePerm d.symm ≠ d.symm :=
    R.facePerm_apply_ne_self d.symm
  have hτfix : ∀ q, τ q ≠ q :=
    faceSplicePerm_apply_ne_self_of_spanning_avoids
      R hHG hsupport e heH
  have hsplice : Equiv.swap d d.symm * R.facePerm = τ := rfl
  have hcancel : Equiv.swap d d.symm * τ = R.facePerm := by
    rw [← hsplice]
    simp only [← mul_assoc, Equiv.swap_mul_self, one_mul]
  have hsplit : ¬τ.SameCycle d d.symm := by
    have hcard := Equiv.Perm.card_cycleFactors_add_one_swap_mul
      R.facePerm (x := d) (y := d.symm)
      hφd hφs hne hfaces (hτfix d) (hτfix d.symm)
    rw [hsplice] at hcard
    intro hsame
    have hbackD : (Equiv.swap d d.symm * τ) d ≠ d := by
      rw [hcancel]
      exact hφd
    have hbackS :
        (Equiv.swap d d.symm * τ) d.symm ≠ d.symm := by
      rw [hcancel]
      exact hφs
    have hback := Equiv.Perm.card_cycleFactors_add_one_swap_mul
      τ (x := d) (y := d.symm)
      (hτfix d) (hτfix d.symm) hne hsame hbackD hbackS
    rw [hcancel] at hback
    omega
  intro q
  by_cases hqd : q = d
  · subst q
    refine ⟨⟨τ d, hτfix d, ?_⟩,
      (Equiv.Perm.SameCycle.refl τ d).apply_right⟩
    intro h
    exact hsplit ((Equiv.Perm.SameCycle.refl τ d).apply_right.trans
      (h.sameCycle τ))
  by_cases hqs : q = d.symm
  · subst q
    refine ⟨⟨τ d.symm, ?_, hτfix d.symm⟩,
      (Equiv.Perm.SameCycle.refl τ d.symm).apply_right⟩
    intro h
    exact hsplit (((Equiv.Perm.SameCycle.refl τ d.symm).apply_right.trans
      (h.sameCycle τ)).symm)
  exact ⟨⟨q, hqd, hqs⟩, Equiv.Perm.SameCycle.refl τ q⟩

/-- Deleting a nonbridge edge whose two sides lie on one face splits that
face into two. -/
theorem faceCard_add_one_eq_deleteEdge_of_sameFace
    (R : RotationSystem G) (hHG : H ≤ G)
    (hsupport : H.support = G.support) (e : G.edgeSet)
    (heH : (e : Sym2 V) ∉ H.edgeSet)
    (hfaces : R.facePerm.SameCycle
      (SimpleGraph.dartOfEdge G e)
      (SimpleGraph.dartOfEdge G e).symm) :
    R.faceCard + 1 = (deleteEdge R e).faceCard := by
  classical
  let d := SimpleGraph.dartOfEdge G e
  let τ := faceSplicePerm R e
  have hne : d ≠ d.symm := by
    simpa [d] using (SimpleGraph.dartOfEdge_symm_ne G e).symm
  have hφd : R.facePerm d ≠ d := R.facePerm_apply_ne_self d
  have hφs : R.facePerm d.symm ≠ d.symm :=
    R.facePerm_apply_ne_self d.symm
  have hτfix : ∀ q, τ q ≠ q :=
    faceSplicePerm_apply_ne_self_of_spanning_avoids
      R hHG hsupport e heH
  have hsplice : Equiv.swap d d.symm * R.facePerm = τ := rfl
  have hsplit := Equiv.Perm.card_cycleFactors_add_one_swap_mul
    R.facePerm (x := d) (y := d.symm)
    hφd hφs hne hfaces (hτfix d) (hτfix d.symm)
  rw [hsplice] at hsplit
  have horbit : Nat.card (FaceOrbitDeleteEdge R e) =
      Nat.card (Quotient (Equiv.Perm.SameCycle.setoid τ)) := by
    change Nat.card (Quotient (Equiv.Perm.SameCycle.setoid
      (facePermDeleteEdge R e))) = _
    rw [facePermDeleteEdge_eq_erasePairSubtype]
    exact Equiv.Perm.card_sameCycleQuotient_erasePairSubtype τ hne
      (faceSplicePerm_orbit_survives_of_sameFace
        R hHG hsupport e heH hfaces)
  calc
    R.faceCard + 1 =
        R.facePerm.cycleFactorsFinset.card + 1 := by
      rw [← Equiv.Perm.card_sameCycleQuotient_eq_cycleFactors
        R.facePerm R.facePerm_apply_ne_self,
        Nat.card_eq_fintype_card]
      rfl
    _ = τ.cycleFactorsFinset.card := hsplit
    _ = Nat.card (Quotient
        (Equiv.Perm.SameCycle.setoid τ)) := by
      symm
      exact Equiv.Perm.card_sameCycleQuotient_eq_cycleFactors τ hτfix
    _ = Nat.card (FaceOrbitDeleteEdge R e) := horbit.symm
    _ = Fintype.card (FaceOrbitDeleteEdge R e) :=
      Nat.card_eq_fintype_card
    _ = (deleteEdge R e).faceCard :=
      (faceCard_deleteEdge_eq_faceOrbit R e).symm

/-- For a nonbridge edge, the face count after deletion determines whether
its two orientations belonged to the same face. -/
theorem faceCard_deleteEdge_add_one_iff
    (R : RotationSystem G) (hHG : H ≤ G)
    (hsupport : H.support = G.support) (e : G.edgeSet)
    (heH : (e : Sym2 V) ∉ H.edgeSet) :
    (deleteEdge R e).faceCard + 1 = R.faceCard ↔
      ¬R.facePerm.SameCycle
        (SimpleGraph.dartOfEdge G e)
        (SimpleGraph.dartOfEdge G e).symm := by
  constructor
  · intro hcard hsame
    have hsplit := faceCard_add_one_eq_deleteEdge_of_sameFace
      R hHG hsupport e heH hsame
    omega
  · exact faceCard_deleteEdge_add_one R e

/-- The two possible face-count changes under deletion are exhaustive. -/
theorem faceCard_deleteEdge_cases
    (R : RotationSystem G) (hHG : H ≤ G)
    (hsupport : H.support = G.support) (e : G.edgeSet)
    (heH : (e : Sym2 V) ∉ H.edgeSet) :
    (deleteEdge R e).faceCard + 1 = R.faceCard ∨
      R.faceCard + 1 = (deleteEdge R e).faceCard := by
  by_cases hfaces : R.facePerm.SameCycle
      (SimpleGraph.dartOfEdge G e)
      (SimpleGraph.dartOfEdge G e).symm
  · exact Or.inr (faceCard_add_one_eq_deleteEdge_of_sameFace
      R hHG hsupport e heH hfaces)
  · exact Or.inl (faceCard_deleteEdge_add_one R e hfaces)

end RotationSystem

end GraphFormalization

namespace GraphFormalization

universe u

open SimpleGraph

namespace SphericalRotationSystem

variable {V : Type u} [Fintype V] [DecidableEq V]
variable {G H : SimpleGraph V} [DecidableRel G.Adj]

/-- For an edge outside a retained connected spanning subgraph, the deleted
rotation satisfies the spherical Euler equation exactly when the edge
separated two old faces. -/
theorem euler_deleteEdge_iff
    (S : SphericalRotationSystem G) (hHG : H ≤ G)
    (hsupport : H.support = G.support) (e : G.edgeSet)
    (heH : (e : Sym2 V) ∉ H.edgeSet) :
    (G.deleteEdges {(e : Sym2 V)}).edgeFinset.card + 2 =
        (G.deleteEdges {(e : Sym2 V)}).support.ncard +
          (RotationSystem.deleteEdge S.rotation e).faceCard ↔
      ¬S.rotation.facePerm.SameCycle
        (SimpleGraph.dartOfEdge G e)
        (SimpleGraph.dartOfEdge G e).symm := by
  have hHdel : H ≤ G.deleteEdges {(e : Sym2 V)} :=
    SimpleGraph.le_deleteEdge_of_le_of_not_mem hHG e heH
  have hsuppDel :
      (G.deleteEdges {(e : Sym2 V)}).support = G.support :=
    SimpleGraph.support_deleteEdges_eq_of_spanning_le hHdel hsupport
  have hEdge := SimpleGraph.card_edgeFinset_deleteEdge_add_one G e
  have hOld := S.euler_edgeFinset
  constructor
  · intro hEuler hsame
    have hFace :=
      RotationSystem.faceCard_add_one_eq_deleteEdge_of_sameFace
        S.rotation hHG hsupport e heH hsame
    rw [hsuppDel] at hEuler
    omega
  · intro hfaces
    have hFace := RotationSystem.faceCard_deleteEdge_add_one
      S.rotation e hfaces
    rw [hsuppDel]
    omega

end SphericalRotationSystem

end GraphFormalization


namespace GraphFormalization

universe u

open SimpleGraph

namespace RotationSystem

variable {V : Type u} [Fintype V] [DecidableEq V]
variable {G H : SimpleGraph V} [DecidableRel G.Adj]

private theorem connectedComponentMk_fst_supp_eq_support
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : PreconnectedOnSupport G) (d : G.Dart) :
    (G.connectedComponentMk d.fst).supp = G.support := by
  let C := G.connectedComponentMk d.fst
  have hd : d.fst ∈ G.support := by
    rw [SimpleGraph.mem_support]
    exact ⟨d.snd, d.adj⟩
  apply Set.Subset.antisymm
  · intro z hz
    by_cases hzd : z = d.fst
    · simpa [hzd] using hd
    · exact SimpleGraph.mem_support_of_reachable hzd
        (C.reachable_of_mem_supp hz
          SimpleGraph.ConnectedComponent.connectedComponentMk_mem)
  · intro z hz
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
    exact SimpleGraph.ConnectedComponent.sound (hconn z d.fst hz hd)

theorem faceCard_deleteEdge_eq_of_leaf
    (R : RotationSystem G) (e : G.edgeSet)
    (hleaf :
      (R.facePerm (SimpleGraph.dartOfEdge G e).symm =
          SimpleGraph.dartOfEdge G e ∧
        R.facePerm (SimpleGraph.dartOfEdge G e) ≠
          (SimpleGraph.dartOfEdge G e).symm) ∨
      (R.facePerm (SimpleGraph.dartOfEdge G e) =
          (SimpleGraph.dartOfEdge G e).symm ∧
        R.facePerm (SimpleGraph.dartOfEdge G e).symm ≠
          SimpleGraph.dartOfEdge G e)) :
    R.faceCard = (deleteEdge R e).faceCard := by
  classical
  let d := SimpleGraph.dartOfEdge G e
  let τ := faceSplicePerm R e
  change
    (R.facePerm d.symm = d ∧ R.facePerm d ≠ d.symm) ∨
      (R.facePerm d = d.symm ∧ R.facePerm d.symm ≠ d) at hleaf
  have hrel : ∀ a b : {q : G.Dart // q ≠ d ∧ q ≠ d.symm},
      (facePermDeleteEdge R e).SameCycle a b ↔
        R.facePerm.SameCycle (a : G.Dart) (b : G.Dart) := by
    intro a b
    rw [facePermDeleteEdge_eq_erasePairSubtype,
      Equiv.Perm.sameCycle_erasePairSubtype]
    change τ.SameCycle (a : G.Dart) (b : G.Dart) ↔ _
    rcases hleaf with h | h
    · have hτ : τ = Equiv.Perm.erasePoint R.facePerm d.symm := by
        apply Equiv.ext
        intro q
        change Equiv.swap d d.symm (R.facePerm q) =
          Equiv.swap d.symm (R.facePerm d.symm) (R.facePerm q)
        rw [h.1, Equiv.swap_comm]
      rw [hτ]
      exact Equiv.Perm.erasePoint_sameCycle_iff
        R.facePerm a.2.2 b.2.2
    · have hτ : τ = Equiv.Perm.erasePoint R.facePerm d := by
        apply Equiv.ext
        intro q
        change Equiv.swap d d.symm (R.facePerm q) =
          Equiv.swap d (R.facePerm d) (R.facePerm q)
        rw [h.1]
      rw [hτ]
      exact Equiv.Perm.erasePoint_sameCycle_iff
        R.facePerm a.2.1 b.2.1
  have hsurv : ∀ q : G.Dart,
      ∃ r : {r : G.Dart // r ≠ d ∧ r ≠ d.symm},
        R.facePerm.SameCycle q r := by
    intro q
    rcases hleaf with h | h
    · have hφd : R.facePerm d ≠ d := R.facePerm_apply_ne_self d
      by_cases hqd : q = d
      · subst q
        exact ⟨⟨R.facePerm d, hφd, h.2⟩,
          (Equiv.Perm.SameCycle.refl R.facePerm d).apply_right⟩
      by_cases hqs : q = d.symm
      · subst q
        refine ⟨⟨R.facePerm d, hφd, h.2⟩, ?_⟩
        exact (((Equiv.Perm.SameCycle.refl R.facePerm d.symm).apply_right
          |>.trans (h.1.sameCycle R.facePerm)).trans
            (Equiv.Perm.SameCycle.refl R.facePerm d).apply_right)
      · exact ⟨⟨q, hqd, hqs⟩,
          Equiv.Perm.SameCycle.refl R.facePerm q⟩
    · have hφs : R.facePerm d.symm ≠ d.symm :=
        R.facePerm_apply_ne_self d.symm
      by_cases hqd : q = d
      · subst q
        refine ⟨⟨R.facePerm d.symm, h.2, hφs⟩, ?_⟩
        exact (((Equiv.Perm.SameCycle.refl R.facePerm d).apply_right
          |>.trans (h.1.sameCycle R.facePerm)).trans
            (Equiv.Perm.SameCycle.refl R.facePerm d.symm).apply_right)
      by_cases hqs : q = d.symm
      · subst q
        exact ⟨⟨R.facePerm d.symm, h.2, hφs⟩,
          (Equiv.Perm.SameCycle.refl R.facePerm d.symm).apply_right⟩
      · exact ⟨⟨q, hqd, hqs⟩,
          Equiv.Perm.SameCycle.refl R.facePerm q⟩
  let survivor : G.Dart → {q : G.Dart // q ≠ d ∧ q ≠ d.symm} :=
    fun q => Classical.choose (hsurv q)
  have hsurvivor :
      ∀ q, R.facePerm.SameCycle q (survivor q : G.Dart) :=
    fun q => Classical.choose_spec (hsurv q)
  let toFace : FaceOrbitDeleteEdge R e → R.Face :=
    Quotient.lift
      (fun a => R.faceOfDart (a : G.Dart))
      (fun a b hab => Quotient.sound ((hrel a b).1 hab))
  let toOrbit : R.Face → FaceOrbitDeleteEdge R e :=
    Quotient.lift
      (fun q => Quotient.mk _ (survivor q))
      (fun a b hab => Quotient.sound
        ((hrel _ _).2 ((hsurvivor a).symm.trans
          (hab.trans (hsurvivor b)))))
  have hleft : Function.LeftInverse toOrbit toFace := by
    intro q
    refine Quotient.inductionOn q ?_
    intro a
    change Quotient.mk _ (survivor (a : G.Dart)) = Quotient.mk _ a
    apply Quotient.sound
    exact (hrel _ _).2 (hsurvivor a).symm
  have hright : Function.RightInverse toOrbit toFace := by
    intro q
    refine Quotient.inductionOn q ?_
    intro a
    change R.faceOfDart (survivor a : G.Dart) = R.faceOfDart a
    apply Quotient.sound
    exact (hsurvivor a).symm
  let E : FaceOrbitDeleteEdge R e ≃ R.Face :=
    { toFun := toFace
      invFun := toOrbit
      left_inv := hleft
      right_inv := hright }
  calc
    R.faceCard = Fintype.card R.Face := rfl
    _ = Fintype.card (FaceOrbitDeleteEdge R e) :=
      (Fintype.card_congr E).symm
    _ = (deleteEdge R e).faceCard :=
      (faceCard_deleteEdge_eq_faceOrbit R e).symm

private theorem faceCard_eq_one_of_isAcyclic
    (R : RotationSystem G) (hconn : PreconnectedOnSupport G)
    (hacyc : G.IsAcyclic) (hpos : 0 < G.edgeFinset.card) :
    R.faceCard = 1 := by
  classical
  have hAll : ∀ n : ℕ, ∀ (K : SimpleGraph V) [DecidableRel K.Adj],
      K.edgeFinset.card = n → ∀ (T : RotationSystem K),
      PreconnectedOnSupport K → K.IsAcyclic → 0 < n →
        T.faceCard = 1 := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih K _ hKn T hconnK hacycK hn
    by_cases hn1 : n = 1
    · obtain ⟨f, hf⟩ := Finset.card_eq_one.mp (hKn.trans hn1)
      have hfmem : f ∈ K.edgeFinset := by simp [hf]
      have hfEdge : f ∈ K.edgeSet := by simpa using hfmem
      let e : K.edgeSet := ⟨f, hfEdge⟩
      have hedge : ∀ q : K.Dart, q.edge = (e : Sym2 V) := by
        intro q
        have hq : q.edge ∈ K.edgeFinset := by simp
        simpa [hf, e] using hq
      have hrotation : ∀ q : K.Dart, T.rotation q = q := by
        intro q
        rcases (SimpleGraph.dart_edge_eq_iff (T.rotation q) q).mp
            ((hedge (T.rotation q)).trans (hedge q).symm) with h | h
        · exact h
        · exfalso
          have hfst := T.rotation_fst q
          rw [h] at hfst
          exact q.fst_ne_snd hfst.symm
      have hall : ∀ q r : K.Dart, T.facePerm.SameCycle q r := by
        intro q r
        rcases (SimpleGraph.dart_edge_eq_iff q r).mp
            ((hedge q).trans (hedge r).symm) with h | h
        · exact h.sameCycle T.facePerm
        · have hface : T.facePerm q = r := by
            rw [T.facePerm_apply, hrotation]
            exact (congrArg (fun d : K.Dart => d.symm) h).trans
              (SimpleGraph.Dart.symm_symm r)
          simpa [hface] using
            (Equiv.Perm.SameCycle.refl T.facePerm q).apply_right
      letI : Subsingleton T.Face := ⟨fun a b => by
        refine Quotient.inductionOn₂ a b ?_
        intro q r
        exact Quotient.sound (hall q r)⟩
      let f₀ : T.Face :=
        T.faceOfDart (SimpleGraph.dartOfEdge K e)
      letI : Unique T.Face :=
        { default := f₀
          uniq := fun a => Subsingleton.elim a f₀ }
      unfold RotationSystem.faceCard
      exact Fintype.card_unique
    · have hn2 : 2 ≤ n := by omega
      obtain ⟨f, hf⟩ : K.edgeFinset.Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr (by
          intro h
          rw [h] at hKn
          simp at hKn
          omega)
      have hfEdge : f ∈ K.edgeSet := by simpa using hf
      obtain ⟨a, ha⟩ := SimpleGraph.exists_dart_of_mem_edgeSet hfEdge
      let C := K.connectedComponentMk a.fst
      have hsuppC : C.supp = K.support :=
        connectedComponentMk_fst_supp_eq_support hconnK a
      have haFst : a.fst ∈ C.supp :=
        SimpleGraph.ConnectedComponent.connectedComponentMk_mem
      have haSnd : a.snd ∈ C.supp :=
        C.mem_supp_of_adj_mem_supp haFst a.adj
      letI : Nontrivial C.supp := ⟨⟨
        ⟨a.fst, haFst⟩, ⟨a.snd, haSnd⟩,
        fun h => a.fst_ne_snd (congrArg Subtype.val h)⟩⟩
      let htree := hacycK.isTree_connectedComponent C
      obtain ⟨v, hv⟩ := htree.exists_vert_degree_one_of_nontrivial
      have hvcard : (C.toSimpleGraph.neighborFinset v).card = 1 :=
        (SimpleGraph.card_neighborFinset_eq_degree
          C.toSimpleGraph v).trans hv
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hvcard
      have hvwC : C.toSimpleGraph.Adj v w := by
        have : w ∈ C.toSimpleGraph.neighborFinset v := by simp [hw]
        simpa using this
      have hvw : K.Adj (v : V) (w : V) :=
        (C.toSimpleGraph_adj v.2 w.2).1 hvwC
      have hneighbor : ∀ z : V, K.Adj v z → z = w := by
        intro z hvz
        have hzC : z ∈ C.supp := by
          rw [hsuppC, SimpleGraph.mem_support]
          exact ⟨v, K.symm hvz⟩
        have hzmem : (⟨z, hzC⟩ : C.supp) ∈
            C.toSimpleGraph.neighborFinset v := by
          simpa using (C.toSimpleGraph_adj v.2 hzC).2 hvz
        have hzw : (⟨z, hzC⟩ : C.supp) = w := by
          simpa [hw] using hzmem
        exact congrArg Subtype.val hzw
      have hvLeaf : (K.neighborSet (v : V)).Subsingleton := by
        intro x hx y hy
        exact (hneighbor x hx).trans (hneighbor y hy).symm
      let dv : K.Dart := { toProd := (v, w), adj := hvw }
      let e : K.edgeSet := ⟨dv.edge, dv.edge_mem⟩
      have hrotV : T.rotation dv = dv := by
        apply SimpleGraph.Dart.ext
        apply Prod.ext
        · exact T.rotation_fst dv
        · apply hneighbor
          simpa only [T.rotation_fst] using (T.rotation dv).adj
      have hwAlt : ∃ z : V, K.Adj w z ∧ z ≠ v := by
        by_contra h
        push Not at h
        have hwLeaf : (K.neighborSet (w : V)).Subsingleton := by
          intro x hx y hy
          exact (h x hx).trans (h y hy).symm
        have hvSupport : (v : V) ∈ K.support := by
          rw [SimpleGraph.mem_support]
          exact ⟨w, hvw⟩
        have hall : ∀ z ∈ K.support, z = v ∨ z = w := by
          intro z hz
          have hr : Relation.ReflTransGen K.Adj v z :=
            (K.reachable_iff_reflTransGen v z).1
              (hconnK v z hvSupport hz)
          clear hz
          induction hr with
          | refl => exact Or.inl rfl
          | tail _ hyz ih' =>
              rcases ih' with rfl | rfl
              · exact Or.inr (hvLeaf hyz hvw)
              · exact Or.inl (hwLeaf hyz (K.symm hvw))
        have hsub : K.edgeFinset ⊆ {dv.edge} := by
          intro g hg
          have hgEdge : g ∈ K.edgeSet := by simpa using hg
          obtain ⟨q, hq⟩ :=
            SimpleGraph.exists_dart_of_mem_edgeSet hgEdge
          have hqFst : q.fst ∈ K.support := by
            rw [SimpleGraph.mem_support]
            exact ⟨q.snd, q.adj⟩
          have hqSnd : q.snd ∈ K.support := by
            rw [SimpleGraph.mem_support]
            exact ⟨q.fst, K.symm q.adj⟩
          rcases hall q.fst hqFst with hfv | hfw <;>
            rcases hall q.snd hqSnd with hsv | hsw
          · exact (q.fst_ne_snd (hfv.trans hsv.symm)).elim
          · have hqd : q = dv := by
              apply SimpleGraph.Dart.ext
              apply Prod.ext
              · simpa [dv] using hfv
              · simpa [dv] using hsw
            exact Finset.mem_singleton.mpr
              (hq.symm.trans
                (congrArg (fun d : K.Dart => d.edge) hqd))
          · have hqd : q = dv.symm := by
              apply SimpleGraph.Dart.ext
              apply Prod.ext
              · simpa [dv] using hfw
              · simpa [dv] using hsv
            exact Finset.mem_singleton.mpr
              (hq.symm.trans
                ((congrArg (fun d : K.Dart => d.edge) hqd).trans
                  (SimpleGraph.Dart.edge_symm dv)))
          · exact (q.fst_ne_snd (hfw.trans hsw.symm)).elim
        have : K.edgeFinset.card ≤ 1 := by
          calc
            K.edgeFinset.card ≤ ({dv.edge} : Finset (Sym2 V)).card :=
              Finset.card_le_card hsub
            _ = 1 := by simp
        omega
      obtain ⟨z, hwz, hzv⟩ := hwAlt
      let dw : K.Dart := { toProd := (w, z), adj := hwz }
      have hrotW : T.rotation dv.symm ≠ dv.symm := by
        intro hfix
        have hcycle : T.rotation.SameCycle dw dv.symm := by
          apply (T.sameCycle_iff_fst_eq dw dv.symm).2
          rfl
        have hdw : dw = dv.symm := hcycle.eq_of_right hfix
        exact hzv (congrArg (fun q : K.Dart => q.snd) hdw)
      have hdart : SimpleGraph.dartOfEdge K e = dv ∨
          SimpleGraph.dartOfEdge K e = dv.symm :=
        (SimpleGraph.dart_edge_eq_iff
          (SimpleGraph.dartOfEdge K e) dv).mp
          (by simp [e])
      have hleaf :
          (T.facePerm (SimpleGraph.dartOfEdge K e).symm =
              SimpleGraph.dartOfEdge K e ∧
            T.facePerm (SimpleGraph.dartOfEdge K e) ≠
              (SimpleGraph.dartOfEdge K e).symm) ∨
          (T.facePerm (SimpleGraph.dartOfEdge K e) =
              (SimpleGraph.dartOfEdge K e).symm ∧
            T.facePerm (SimpleGraph.dartOfEdge K e).symm ≠
              SimpleGraph.dartOfEdge K e) := by
        rcases hdart with hd | hd
        · refine Or.inl ⟨?_, ?_⟩
          · simpa [T.facePerm_apply, hd] using hrotV
          · simpa [T.facePerm_apply, hd] using hrotW
        · refine Or.inr ⟨?_, ?_⟩
          · simpa [T.facePerm_apply, hd] using hrotV
          · simpa [T.facePerm_apply, hd] using hrotW
      have hsuppDel :
          (K.deleteEdges {(e : Sym2 V)}).support =
            K.support \ ({(v : V)} : Set V) := by
        apply Set.Subset.antisymm
        · intro x hx
          refine ⟨SimpleGraph.support_mono
            (K.deleteEdges_le {(e : Sym2 V)}) hx, ?_⟩
          change x ≠ (v : V)
          intro hxv
          subst x
          rw [SimpleGraph.mem_support] at hx
          obtain ⟨y, hxy⟩ := hx
          have hy := (SimpleGraph.deleteEdges_adj.mp hxy).1
          have hyw := hneighbor y hy
          subst y
          apply (SimpleGraph.deleteEdges_adj.mp hxy).2
          exact Set.mem_singleton_iff.mpr rfl
        · rintro x ⟨hx, hxv⟩
          rw [SimpleGraph.mem_support] at hx ⊢
          by_cases hxw : x = w
          · subst x
            refine ⟨z, SimpleGraph.deleteEdges_adj.mpr ⟨hwz, ?_⟩⟩
            intro hedge
            have hedge' : s((w : V), z) = (e : Sym2 V) :=
              Set.mem_singleton_iff.mp hedge
            let q : K.Dart := { toProd := (w, z), adj := hwz }
            have hqe : q.edge = dv.edge := hedge'
            rcases (SimpleGraph.dart_edge_eq_iff q dv).mp hqe with h | h
            · exact hvw.ne
                (congrArg (fun q : K.Dart => q.fst) h).symm
            · exact hzv (congrArg (fun q : K.Dart => q.snd) h)
          · obtain ⟨y, hxy⟩ := hx
            refine ⟨y, SimpleGraph.deleteEdges_adj.mpr ⟨hxy, ?_⟩⟩
            intro hedge
            have hedge' : s(x, y) = (e : Sym2 V) :=
              Set.mem_singleton_iff.mp hedge
            let q : K.Dart := { toProd := (x, y), adj := hxy }
            have hqe : q.edge = dv.edge := hedge'
            rcases (SimpleGraph.dart_edge_eq_iff q dv).mp hqe with h | h
            · exact hxv (Set.mem_singleton_iff.mpr
                (congrArg (fun q : K.Dart => q.fst) h))
            · exact hxw (congrArg (fun q : K.Dart => q.fst) h)
      have hconnDel : PreconnectedOnSupport
          (K.deleteEdges {(e : Sym2 V)}) := by
        intro x y hx hy
        have hxOld : x ∈ K.support :=
          SimpleGraph.support_mono
            (K.deleteEdges_le {(e : Sym2 V)}) hx
        have hyOld : y ∈ K.support :=
          SimpleGraph.support_mono
            (K.deleteEdges_le {(e : Sym2 V)}) hy
        have hxv : (v : V) ≠ x := by
          rw [hsuppDel] at hx
          exact Ne.symm
            (fun h => hx.2 (Set.mem_singleton_iff.mpr h))
        have hyv : (v : V) ≠ y := by
          rw [hsuppDel] at hy
          exact Ne.symm
            (fun h => hy.2 (Set.mem_singleton_iff.mpr h))
        apply (K.reachable_deleteEdges_iff_exists_walk).2
        apply (hconnK x y hxOld hyOld).elim_path
        intro p
        refine ⟨p, ?_⟩
        have hvnot :=
          p.isTrail.not_mem_support_of_subsingleton_neighborSet
            hxv hyv hvLeaf
        intro he
        exact hvnot
          ((p : K.Walk x y).fst_mem_support_of_mem_edges he)
      have hacycDel : (K.deleteEdges {(e : Sym2 V)}).IsAcyclic :=
        hacycK.anti (K.deleteEdges_le {(e : Sym2 V)})
      have hEdge :=
        SimpleGraph.card_edgeFinset_deleteEdge_add_one K e
      have hlt :
          (K.deleteEdges {(e : Sym2 V)}).edgeFinset.card < n := by
        omega
      have hposDel :
          0 < (K.deleteEdges {(e : Sym2 V)}).edgeFinset.card := by
        omega
      have hface := ih _ hlt _ rfl (deleteEdge T e)
        hconnDel hacycDel hposDel
      rw [faceCard_deleteEdge_eq_of_leaf T e hleaf]
      exact hface
  exact hAll G.edgeFinset.card G rfl R hconn hacyc hpos

private theorem support_ncard_eq_edgeCard_add_one_of_isAcyclic
    (hconn : PreconnectedOnSupport G) (hacyc : G.IsAcyclic)
    (hpos : 0 < G.edgeFinset.card) :
    G.support.ncard = G.edgeFinset.card + 1 := by
  classical
  obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
  have heEdge : e ∈ G.edgeSet := by simpa using he
  obtain ⟨d, _⟩ := SimpleGraph.exists_dart_of_mem_edgeSet heEdge
  let C := G.connectedComponentMk d.fst
  have hsuppC : C.supp = G.support :=
    connectedComponentMk_fst_supp_eq_support hconn d
  have htree : (G.induce G.support).IsTree := by
    rw [← hsuppC]
    exact hacyc.isTree_connectedComponent C
  have hcard := htree.card_edgeFinset
  rw [SimpleGraph.card_edgeFinset_induce_support] at hcard
  calc
    G.support.ncard = Nat.card G.support :=
      (Nat.card_coe_set_eq G.support).symm
    _ = Fintype.card G.support := Nat.card_eq_fintype_card
    _ = G.edgeFinset.card + 1 := hcard.symm

private theorem euler_le_of_spanningForest
    (R : RotationSystem G) (hHG : H ≤ G)
    (hsupport : H.support = G.support)
    (hconnH : PreconnectedOnSupport H) (hacycH : H.IsAcyclic) :
    G.support.ncard + R.faceCard ≤ G.edgeFinset.card + 2 := by
  classical
  have hAll : ∀ n : ℕ, ∀ (K : SimpleGraph V) [DecidableRel K.Adj],
      K.edgeFinset.card = n → ∀ (T : RotationSystem K),
      H ≤ K → H.support = K.support →
        K.support.ncard + T.faceCard ≤ K.edgeFinset.card + 2 := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih K _ hKn T hHK hsuppK
    by_cases hEq : H = K
    · subst K
      by_cases hzero : H.edgeFinset.card = 0
      · have hsuppZero : H.support = ∅ := by
          ext x
          simp only [Set.mem_empty_iff_false, iff_false]
          intro hx
          rw [SimpleGraph.mem_support] at hx
          obtain ⟨y, hxy⟩ := hx
          have : s(x, y) ∈ H.edgeFinset := by simpa using hxy
          simpa [Finset.card_eq_zero.mp hzero]
        have hfaceZero : T.faceCard = 0 := by
          unfold RotationSystem.faceCard
          rw [Fintype.card_eq_zero_iff]
          refine ⟨fun f => Quotient.inductionOn f ?_⟩
          intro d
          have : d.edge ∈ H.edgeFinset := by simp
          simpa [Finset.card_eq_zero.mp hzero]
        simp [hsuppZero, hfaceZero, hzero]
      · have hpos : 0 < H.edgeFinset.card := Nat.pos_of_ne_zero hzero
        have hface := faceCard_eq_one_of_isAcyclic T hconnH hacycH hpos
        have hvert := support_ncard_eq_edgeCard_add_one_of_isAcyclic
          hconnH hacycH hpos
        omega
    · obtain ⟨e, heH⟩ :=
        SimpleGraph.exists_edge_not_mem_of_le_of_ne hHK hEq
      have hHdel : H ≤ K.deleteEdges {(e : Sym2 V)} :=
        SimpleGraph.le_deleteEdge_of_le_of_not_mem hHK e heH
      have hsuppDel :
          (K.deleteEdges {(e : Sym2 V)}).support = K.support :=
        SimpleGraph.support_deleteEdges_eq_of_spanning_le hHdel hsuppK
      have hEdge := SimpleGraph.card_edgeFinset_deleteEdge_add_one K e
      have hlt : (K.deleteEdges {(e : Sym2 V)}).edgeFinset.card < n := by
        omega
      have hIH := ih _ hlt _ rfl (deleteEdge T e) hHdel
        (hsuppK.trans hsuppDel.symm)
      have hFace := faceCard_deleteEdge_cases T hHK hsuppK e heH
      rw [hsuppDel] at hIH
      rcases hFace with hFace | hFace <;> omega
  exact hAll G.edgeFinset.card G rfl R hHG hsupport

/-- Every connected rotation system defines a closed orientable combinatorial
surface, whose Euler characteristic is at most two. -/
theorem euler_le_of_preconnectedOnSupport
    (R : RotationSystem G) (hconn : PreconnectedOnSupport G) :
    G.support.ncard + R.faceCard ≤ G.edgeFinset.card + 2 := by
  classical
  obtain ⟨F, hFG, hacycF, hreach⟩ :=
    SimpleGraph.exists_isAcyclic_reachable_eq_le (G := G)
  have hsuppFG : F.support = G.support := by
    apply Set.Subset.antisymm
    · exact SimpleGraph.support_mono hFG
    · intro x hx
      rw [SimpleGraph.mem_support] at hx
      obtain ⟨y, hxy⟩ := hx
      apply SimpleGraph.mem_support_of_reachable hxy.ne
      rw [hreach]
      exact hxy.reachable
  have hconnF : PreconnectedOnSupport F := by
    intro x y hx hy
    rw [hreach]
    exact hconn x y (by rwa [← hsuppFG]) (by rwa [← hsuppFG])
  exact euler_le_of_spanningForest R hFG hsuppFG hconnF hacycF

end RotationSystem

namespace SphericalRotationSystem

variable {V : Type u} [Fintype V] [DecidableEq V]
variable {G H : SimpleGraph V} [DecidableRel G.Adj]

/-- An edge outside a connected spanning subgraph has its two orientations
on distinct faces of a spherical rotation system. -/
theorem extraEdge_separatesFaces
    (S : SphericalRotationSystem G)
    (hHG : H ≤ G)
    (hconnH : PreconnectedOnSupport H)
    (hsupport : H.support = G.support)
    (e : G.edgeSet)
    (heH : (e : Sym2 V) ∉ H.edgeSet) :
    ¬S.rotation.facePerm.SameCycle
      (SimpleGraph.dartOfEdge G e)
      (SimpleGraph.dartOfEdge G e).symm := by
  intro hsame
  have hHdel : H ≤ G.deleteEdges {(e : Sym2 V)} :=
    SimpleGraph.le_deleteEdge_of_le_of_not_mem hHG e heH
  have hsuppDel :
      (G.deleteEdges {(e : Sym2 V)}).support = G.support :=
    SimpleGraph.support_deleteEdges_eq_of_spanning_le hHdel hsupport
  have hconnDel : PreconnectedOnSupport
      (G.deleteEdges {(e : Sym2 V)}) :=
    SimpleGraph.preconnectedOnSupport_deleteEdges_of_spanning_le
      hHdel hsupport hconnH
  have hEuler :=
    (RotationSystem.deleteEdge S.rotation e).euler_le_of_preconnectedOnSupport
      hconnDel
  have hFace := RotationSystem.faceCard_add_one_eq_deleteEdge_of_sameFace
    S.rotation hHG hsupport e heH hsame
  have hEdge := SimpleGraph.card_edgeFinset_deleteEdge_add_one G e
  have hOld := S.euler_edgeFinset
  rw [hsuppDel] at hEuler
  omega

/-- A spherical rotation system restricts to every connected spanning
subgraph with at least three active vertices. -/
theorem exists_restriction
    (S : SphericalRotationSystem G)
    (hHG : H ≤ G)
    (hconnH : PreconnectedOnSupport H)
    (hsupport : H.support = G.support)
    (hcard : 3 ≤ H.support.ncard) :
    Nonempty (SphericalRotationSystem H) := by
  classical
  refine exists_of_faceSeparating_deletions H hconnH hcard ?_
    S hHG hsupport
  intro K T hHK hsuppK hne
  obtain ⟨e, heH⟩ :=
    SimpleGraph.exists_edge_not_mem_of_le_of_ne hHK hne
  exact ⟨e, heH,
    T.extraEdge_separatesFaces hHK hconnH hsuppK e heH⟩

end SphericalRotationSystem

end GraphFormalization

end

/-! ## Planarity under topological minors -/

section

set_option maxHeartbeats 10000000
set_option maxRecDepth 100000000

namespace GraphFormalization
universe u v
open SimpleGraph

noncomputable instance finiteDartOfFiniteVertices
    {V : Type u} [Finite V] {G : SimpleGraph V} :
    Finite G.Dart :=
  Finite.of_injective
    (fun d : G.Dart => d.toProd)
    SimpleGraph.Dart.toProd_injective

namespace Equiv.Perm
variable {α : Type u} {β : Type v}

/-- Transport a permutation through an equivalence of its underlying type. -/

noncomputable def transport (E : α ≃ β) (σ : Equiv.Perm α) : Equiv.Perm β :=
  E.symm.trans (σ.trans E)

@[simp] theorem transport_apply (E : α ≃ β) (σ : Equiv.Perm α) (a : α) :
    transport E σ (E a) = E (σ a) := by
  simp [transport]

@[simp] theorem transport_sameCycle_iff
    [DecidableEq α] [DecidableEq β] [Finite α] [Finite β]
    (E : α ≃ β) (σ : Equiv.Perm α) (a b : α) :
    (transport E σ).SameCycle (E a) (E b) ↔ σ.SameCycle a b := by
  symm
  exact sameCycle_equiv_iff E σ (transport E σ)
    (fun x => (transport_apply E σ x).symm) a b
end Equiv.Perm

namespace SimpleGraph
variable {V : Type u} {W : Type v}
variable {G : SimpleGraph V} {H : SimpleGraph W}

/-- A graph isomorphism induces an equivalence of oriented edges. -/

def Iso.dartEquiv (F : G ≃g H) : G.Dart ≃ H.Dart where
  toFun d := {
    toProd := (F d.fst, F d.snd)
    adj := F.map_adj_iff.mpr d.adj
  }
  invFun q := {
    toProd := (F.symm q.fst, F.symm q.snd)
    adj := F.symm.map_adj_iff.mpr q.adj
  }
  left_inv d := by
    apply SimpleGraph.Dart.ext
    simp
  right_inv q := by
    apply SimpleGraph.Dart.ext
    simp

@[simp] theorem Iso.dartEquiv_fst (F : G ≃g H) (d : G.Dart) :
    (SimpleGraph.Iso.dartEquiv F d).fst = F d.fst := rfl

@[simp] theorem Iso.dartEquiv_snd (F : G ≃g H) (d : G.Dart) :
    (SimpleGraph.Iso.dartEquiv F d).snd = F d.snd := rfl

@[simp] theorem Iso.dartEquiv_symm (F : G ≃g H) (d : G.Dart) :
    SimpleGraph.Iso.dartEquiv F d.symm =
      (SimpleGraph.Iso.dartEquiv F d).symm := by
  apply SimpleGraph.Dart.ext
  rfl

/-- Vertices in the support correspond under a graph isomorphism. -/

def Iso.supportEquiv (F : G ≃g H) : G.support ≃ H.support where
  toFun x := ⟨F x.1, by
    have hx : x.1 ∈ G.support := x.2
    rw [SimpleGraph.mem_support] at hx ⊢
    rcases hx with ⟨y, hxy⟩
    exact ⟨F y, F.map_adj_iff.mpr hxy⟩⟩
  invFun y := ⟨F.symm y.1, by
    have hy : y.1 ∈ H.support := y.2
    rw [SimpleGraph.mem_support] at hy ⊢
    rcases hy with ⟨x, hyx⟩
    exact ⟨F.symm x, F.symm.map_adj_iff.mpr hyx⟩⟩
  left_inv x := by
    apply Subtype.ext
    simp
  right_inv y := by
    apply Subtype.ext
    simp

theorem Iso.support_ncard_eq [Finite V] [Finite W] (F : G ≃g H) :
    G.support.ncard = H.support.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (SimpleGraph.Iso.supportEquiv F)

theorem Iso.preconnectedOnSupport_iff (F : G ≃g H) :
    PreconnectedOnSupport G ↔ PreconnectedOnSupport H := by
  constructor
  · intro h x y hx hy
    have hx' : F.symm x ∈ G.support := by
      rw [SimpleGraph.mem_support] at hx ⊢
      obtain ⟨z, hxz⟩ := hx
      exact ⟨F.symm z, F.symm.map_adj_iff.mpr hxz⟩
    have hy' : F.symm y ∈ G.support := by
      rw [SimpleGraph.mem_support] at hy ⊢
      obtain ⟨z, hyz⟩ := hy
      exact ⟨F.symm z, F.symm.map_adj_iff.mpr hyz⟩
    rcases h (F.symm x) (F.symm y) hx' hy' with ⟨p⟩
    exact ⟨by simpa using p.map F.toHom⟩
  · intro h x y hx hy
    have hx' : F x ∈ H.support := by
      rw [SimpleGraph.mem_support] at hx ⊢
      obtain ⟨z, hxz⟩ := hx
      exact ⟨F z, F.map_adj_iff.mpr hxz⟩
    have hy' : F y ∈ H.support := by
      rw [SimpleGraph.mem_support] at hy ⊢
      obtain ⟨z, hyz⟩ := hy
      exact ⟨F z, F.map_adj_iff.mpr hyz⟩
    rcases h (F x) (F y) hx' hy' with ⟨p⟩
    exact ⟨by simpa using p.map F.symm.toHom⟩
end SimpleGraph

namespace RotationSystem
variable {V : Type u} {W : Type v}
variable {G : SimpleGraph V} {H : SimpleGraph W}
variable [Finite V] [Finite W]

noncomputable def mapIso
    (R : RotationSystem G) (F : G ≃g H) :
    RotationSystem H where
  rotation :=
    Equiv.Perm.transport (SimpleGraph.Iso.dartEquiv F) R.rotation
  sameCycle_iff_fst_eq := by
    classical
    intro q r
    let E := SimpleGraph.Iso.dartEquiv F
    let d := E.symm q
    let e := E.symm r
    have hcycle := Equiv.Perm.sameCycle_equiv_iff E R.rotation
      (Equiv.Perm.transport E R.rotation)
      (fun a => (Equiv.Perm.transport_apply E R.rotation a).symm) d e
    calc
      (Equiv.Perm.transport E R.rotation).SameCycle q r ↔
          R.rotation.SameCycle d e := by
        simpa [d, e] using hcycle.symm
      _ ↔ d.fst = e.fst := R.sameCycle_iff_fst_eq d e
      _ ↔ q.fst = r.fst := by
        change F.symm q.fst = F.symm r.fst ↔ q.fst = r.fst
        constructor
        · intro h
          have h' := congrArg (fun x : V => F x) h
          simpa using h'
        · intro h
          exact congrArg (fun x : W => F.symm x) h

@[simp] theorem mapIso_rotation_apply
    (R : RotationSystem G) (F : G ≃g H) (d : G.Dart) :
    (R.mapIso F).rotation (SimpleGraph.Iso.dartEquiv F d) =
      SimpleGraph.Iso.dartEquiv F (R.rotation d) :=
  Equiv.Perm.transport_apply (SimpleGraph.Iso.dartEquiv F) R.rotation d

@[simp] theorem mapIso_facePerm_apply
    (R : RotationSystem G) (F : G ≃g H) (d : G.Dart) :
    (R.mapIso F).facePerm (SimpleGraph.Iso.dartEquiv F d) =
      SimpleGraph.Iso.dartEquiv F (R.facePerm d) := by
  rw [R.facePerm_apply, (R.mapIso F).facePerm_apply,
    ← SimpleGraph.Iso.dartEquiv_symm, mapIso_rotation_apply]

@[simp] theorem mapIso_facePerm_sameCycle_iff
    {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W} [Finite V] [Finite W]
    [Finite V] [Finite W]
    (R : RotationSystem G) (F : G ≃g H) (d e : G.Dart) :
    (R.mapIso F).facePerm.SameCycle
        (SimpleGraph.Iso.dartEquiv F d)
        (SimpleGraph.Iso.dartEquiv F e) ↔
      R.facePerm.SameCycle d e := by
  classical
  symm
  exact Equiv.Perm.sameCycle_equiv_iff (SimpleGraph.Iso.dartEquiv F)
    R.facePerm (R.mapIso F).facePerm
    (fun q => (mapIso_facePerm_apply R F q).symm) d e

/-- Faces correspond under transport of a rotation system. -/

noncomputable def faceEquivMapIso
    [Finite V] [Finite W]
    (R : RotationSystem G) (F : G ≃g H) :
    R.Face ≃ (R.mapIso F).Face := by
  classical
  exact Equiv.Perm.sameCycleQuotientEquiv
    (SimpleGraph.Iso.dartEquiv F) R.facePerm
    (R.mapIso F).facePerm
    (fun d => (mapIso_facePerm_apply R F d).symm)

@[simp] theorem faceEquivMapIso_faceOfDart
    {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W} [Finite V] [Finite W]
    [Finite V] [Finite W]
    (R : RotationSystem G) (F : G ≃g H) (d : G.Dart) :
    faceEquivMapIso R F (R.faceOfDart d) =
      (R.mapIso F).faceOfDart
        (SimpleGraph.Iso.dartEquiv F d) := rfl
end RotationSystem

namespace SphericalRotationSystem
variable {V : Type u} {W : Type v}
variable [Finite V] [Finite W]
variable {G : SimpleGraph V} {H : SimpleGraph W}

/-- Spherical rotation systems are invariant under graph isomorphism. -/

noncomputable def mapIso
    (S : SphericalRotationSystem G) (F : G ≃g H) :
    SphericalRotationSystem H where
  rotation := S.rotation.mapIso F
  preconnectedOnSupport :=
    (SimpleGraph.Iso.preconnectedOnSupport_iff F).mp
      S.preconnectedOnSupport
  euler := by
    have hEuler := S.euler
    have hEdge : Nat.card G.edgeSet = Nat.card H.edgeSet :=
      Nat.card_congr F.mapEdgeSet
    have hSupport := SimpleGraph.Iso.support_ncard_eq F
    have hFace : Nat.card S.rotation.Face =
        Nat.card (S.rotation.mapIso F).Face :=
      Nat.card_congr (RotationSystem.faceEquivMapIso S.rotation F)
    omega
  facePerm_sq_ne_self := by
    intro q hq
    let E := SimpleGraph.Iso.dartEquiv F
    let d := E.symm q
    have h₁ := RotationSystem.mapIso_facePerm_apply S.rotation F d
    have h₂ := RotationSystem.mapIso_facePerm_apply
      S.rotation F (S.rotation.facePerm d)
    have hmap : E
        (S.rotation.facePerm (S.rotation.facePerm d)) =
        E d := by
      calc
        E (S.rotation.facePerm (S.rotation.facePerm d)) =
            (S.rotation.mapIso F).facePerm
              (E (S.rotation.facePerm d)) := h₂.symm
        _ = (S.rotation.mapIso F).facePerm
              ((S.rotation.mapIso F).facePerm (E d)) := by rw [h₁]
        _ = E d := by simpa [E, d] using hq
    exact S.facePerm_sq_ne_self d (E.injective hmap)
end SphericalRotationSystem

/-! ## Restricting the ambient vertex type -/

namespace SimpleGraph
variable {V : Type u} {G : SimpleGraph V} {s : Set V}

/-- Lift a walk to an induced carrier containing every active vertex. -/

def Walk.induceCarrier
    (hs : G.support ⊆ s) :
    ∀ {x y : V} (_p : G.Walk x y)
      (hx : x ∈ s) (hy : y ∈ s),
      (G.induce s).Walk ⟨x, hx⟩ ⟨y, hy⟩
  | _, _, .nil, _, _ =>
      SimpleGraph.Walk.nil
  | _, _, .cons h p, hx, hz => by
      have hy : _ ∈ s := hs (by
        rw [SimpleGraph.mem_support]
        exact ⟨_, h.symm⟩)
      have h' : (G.induce s).Adj
          ⟨_, hx⟩ ⟨_, hy⟩ := h
      exact SimpleGraph.Walk.cons h'
        (Walk.induceCarrier hs p hy hz)

/-- Darts are unchanged when only irrelevant ambient vertices are removed. -/

def dartEquivInduceCarrier (hs : G.support ⊆ s) :
    G.Dart ≃ (G.induce s).Dart where
  toFun d := {
    toProd :=
      (⟨d.fst, hs (by rw [SimpleGraph.mem_support]; exact ⟨d.snd, d.adj⟩)⟩,
       ⟨d.snd, hs (by rw [SimpleGraph.mem_support]; exact ⟨d.fst, d.adj.symm⟩)⟩)
    adj := d.adj
  }
  invFun q := {
    toProd := (q.fst.1, q.snd.1)
    adj := q.adj
  }
  left_inv d := by
    apply SimpleGraph.Dart.ext
    rfl
  right_inv q := by
    apply SimpleGraph.Dart.ext
    rfl

@[simp] theorem dartEquivInduceCarrier_fst
    (hs : G.support ⊆ s) (d : G.Dart) :
    (dartEquivInduceCarrier hs d).fst.1 = d.fst := rfl

@[simp] theorem dartEquivInduceCarrier_snd
    (hs : G.support ⊆ s) (d : G.Dart) :
    (dartEquivInduceCarrier hs d).snd.1 = d.snd := rfl

@[simp] theorem dartEquivInduceCarrier_symm
    (hs : G.support ⊆ s) (d : G.Dart) :
    dartEquivInduceCarrier hs d.symm =
      (dartEquivInduceCarrier hs d).symm := by
  apply SimpleGraph.Dart.ext
  rfl

/-- The active vertices are unchanged by restricting to a carrier. -/

def supportEquivInduceCarrier (hs : G.support ⊆ s) :
    G.support ≃ (G.induce s).support where
  toFun x := ⟨⟨x.1, hs x.2⟩, by
    have hx : x.1 ∈ G.support := x.2
    rw [SimpleGraph.mem_support] at hx
    rcases hx with ⟨y, hxy⟩
    have hy : y ∈ G.support := by
      rw [SimpleGraph.mem_support]
      exact ⟨x.1, hxy.symm⟩
    exact ⟨⟨y, hs hy⟩, hxy⟩⟩
  invFun x := ⟨x.1.1, by
    have hx : x.1 ∈ (G.induce s).support := x.2
    rw [SimpleGraph.mem_support] at hx ⊢
    rcases hx with ⟨y, hxy⟩
    exact ⟨y.1, hxy⟩⟩
  left_inv x := by
    apply Subtype.ext
    rfl
  right_inv x := by
    apply Subtype.ext
    rfl

theorem support_ncard_induceCarrier [Finite V]
    (hs : G.support ⊆ s) :
    (G.induce s).support.ncard = G.support.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact (Nat.card_congr (supportEquivInduceCarrier hs)).symm

theorem preconnectedOnSupport_induceCarrier
    (hconn : PreconnectedOnSupport G) (hs : G.support ⊆ s) :
    PreconnectedOnSupport (G.induce s) := by
  intro x y hx hy
  have hxOld : x.1 ∈ G.support := by
    rw [SimpleGraph.mem_support] at hx ⊢
    obtain ⟨z, hxz⟩ := hx
    exact ⟨z.1, hxz⟩
  have hyOld : y.1 ∈ G.support := by
    rw [SimpleGraph.mem_support] at hy ⊢
    obtain ⟨z, hyz⟩ := hy
    exact ⟨z.1, hyz⟩
  rcases hconn x.1 y.1 hxOld hyOld with ⟨p⟩
  exact ⟨Walk.induceCarrier hs p x.2 y.2⟩
end SimpleGraph

namespace RotationSystem
variable {V : Type u} {G : SimpleGraph V} {s : Set V}
variable [Finite V]

/-- Restrict a rotation system to a vertex carrier containing its support. -/

noncomputable def induceCarrier
    (R : RotationSystem G) (hs : G.support ⊆ s) :
    RotationSystem (G.induce s) where
  rotation := Equiv.Perm.transport
    (SimpleGraph.dartEquivInduceCarrier hs) R.rotation
  sameCycle_iff_fst_eq := by
    classical
    intro q r
    let E := SimpleGraph.dartEquivInduceCarrier hs
    let d := E.symm q
    let e := E.symm r
    have hcycle := Equiv.Perm.sameCycle_equiv_iff E R.rotation
      (Equiv.Perm.transport E R.rotation)
      (fun a => Equiv.Perm.transport_apply E R.rotation a) d e
    calc
      (Equiv.Perm.transport E R.rotation).SameCycle q r ↔
          R.rotation.SameCycle d e := by
        simpa [d, e] using hcycle.symm
      _ ↔ d.fst = e.fst := R.sameCycle_iff_fst_eq d e
      _ ↔ q.fst = r.fst := by
        change q.fst.1 = r.fst.1 ↔ q.fst = r.fst
        constructor
        · exact fun h => Subtype.ext h
        · exact fun h => congrArg Subtype.val h

@[simp] theorem induceCarrier_rotation_apply
    (R : RotationSystem G) (hs : G.support ⊆ s) (d : G.Dart) :
    (R.induceCarrier hs).rotation
        (SimpleGraph.dartEquivInduceCarrier hs d) =
      SimpleGraph.dartEquivInduceCarrier hs (R.rotation d) :=
  Equiv.Perm.transport_apply
    (SimpleGraph.dartEquivInduceCarrier hs) R.rotation d

@[simp] theorem induceCarrier_facePerm_apply
    (R : RotationSystem G) (hs : G.support ⊆ s) (d : G.Dart) :
    (R.induceCarrier hs).facePerm
        (SimpleGraph.dartEquivInduceCarrier hs d) =
      SimpleGraph.dartEquivInduceCarrier hs (R.facePerm d) := by
  rw [R.facePerm_apply, (R.induceCarrier hs).facePerm_apply,
    ← SimpleGraph.dartEquivInduceCarrier_symm,
    induceCarrier_rotation_apply]

/-- Restricting the ambient carrier does not change the face set. -/

noncomputable def faceEquivInduceCarrier
    [Finite V] (R : RotationSystem G) (hs : G.support ⊆ s) :
    R.Face ≃ (R.induceCarrier hs).Face := by
  classical
  exact Equiv.Perm.sameCycleQuotientEquiv
    (SimpleGraph.dartEquivInduceCarrier hs)
    R.facePerm (R.induceCarrier hs).facePerm
    (fun d => (induceCarrier_facePerm_apply R hs d).symm)

@[simp] theorem faceEquivInduceCarrier_faceOfDart
    {V : Type u} {G : SimpleGraph V} {s : Set V} [Finite V]
    [Finite V] (R : RotationSystem G) (hs : G.support ⊆ s)
    (d : G.Dart) :
    faceEquivInduceCarrier R hs (R.faceOfDart d) =
      (R.induceCarrier hs).faceOfDart
        (SimpleGraph.dartEquivInduceCarrier hs d) := rfl

theorem faceCard_induceCarrier
    [Fintype V] [Fintype ↑s]
    [DecidableEq V] [DecidableRel G.Adj]
    (R : RotationSystem G) (hs : G.support ⊆ s) :
    (R.induceCarrier hs).faceCard = R.faceCard := by
  classical
  unfold faceCard
  exact (Fintype.card_congr
    (faceEquivInduceCarrier R hs)).symm
end RotationSystem

namespace SphericalRotationSystem
variable {V : Type u} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Remove irrelevant ambient vertices while preserving all active data. -/

noncomputable def induceCarrier
    (S : SphericalRotationSystem G) {s : Set V}
    (hs : G.support ⊆ s) :
    SphericalRotationSystem (G.induce s) where
  rotation := S.rotation.induceCarrier hs
  preconnectedOnSupport :=
    SimpleGraph.preconnectedOnSupport_induceCarrier
      S.preconnectedOnSupport hs
  euler := by
    classical
    have hEdge :
        Nat.card (G.induce s).edgeSet =
          Nat.card G.edgeSet := by
      calc
        Nat.card (G.induce s).edgeSet =
            Fintype.card (G.induce s).edgeSet :=
          Nat.card_eq_fintype_card
        _ = (G.induce s).edgeFinset.card :=
          SimpleGraph.card_edgeSet
        _ = G.edgeFinset.card :=
          SimpleGraph.card_edgeFinset_induce_of_support_subset hs
        _ = Fintype.card G.edgeSet :=
          SimpleGraph.edgeFinset_card
        _ = Nat.card G.edgeSet :=
          Nat.card_eq_fintype_card.symm
    have hSupport :=
      SimpleGraph.support_ncard_induceCarrier hs
    have hFace :
        Nat.card (S.rotation.induceCarrier hs).Face =
          Nat.card S.rotation.Face :=
      (Nat.card_congr
        (RotationSystem.faceEquivInduceCarrier
          S.rotation hs)).symm
    calc
      Nat.card (G.induce s).edgeSet + 2 =
          Nat.card G.edgeSet + 2 := by rw [hEdge]
      _ = G.support.ncard +
          Nat.card S.rotation.Face := S.euler
      _ = (G.induce s).support.ncard +
          Nat.card S.rotation.Face := by rw [hSupport]
      _ = (G.induce s).support.ncard +
          Nat.card (S.rotation.induceCarrier hs).Face := by
        rw [hFace]
  facePerm_sq_ne_self := by
    intro q hq
    let E := SimpleGraph.dartEquivInduceCarrier hs
    let d := E.symm q
    have h₁ := RotationSystem.induceCarrier_facePerm_apply
      S.rotation hs d
    have h₂ := RotationSystem.induceCarrier_facePerm_apply
      S.rotation hs (S.rotation.facePerm d)
    have hmap :
        E (S.rotation.facePerm (S.rotation.facePerm d)) = E d := by
      calc
        E (S.rotation.facePerm (S.rotation.facePerm d)) =
            (S.rotation.induceCarrier hs).facePerm
              (E (S.rotation.facePerm d)) := h₂.symm
        _ = (S.rotation.induceCarrier hs).facePerm
              ((S.rotation.induceCarrier hs).facePerm (E d)) := by
          rw [h₁]
        _ = E d := by
          simpa [E, d] using hq
    exact S.facePerm_sq_ne_self d (E.injective hmap)
end SphericalRotationSystem

/-! ## Models with no internal vertices -/

namespace TopologicalMinor.Model
variable {V : Type u} {W : Type v}
variable {G : SimpleGraph V} {H : SimpleGraph W}
variable (M : Model H G)

/-- In an internal-free model every active host vertex is a branch vertex. -/

theorem edgeSupportGraph_support_subset_branch_range_of_internal_free
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    (hzero : M.internalUsedVertexFinset = ∅) :
    M.edgeSupportGraph.support ⊆ Set.range M.branch := by
  intro x hx
  rw [SimpleGraph.mem_support] at hx
  obtain ⟨y, hxy⟩ := hx
  exact (M.edgeSupportGraph_adj_endpoints_mem_branch_range_of_internal_free
    hzero hxy).1

/-- A spherical internal-free model transfers to its pattern graph. -/

theorem exists_sphericalRotationSystem_of_internal_free
    [Fintype V] [DecidableEq V]
    [Fintype W] [Fintype H.Dart]
    [DecidableRel M.edgeSupportGraph.Adj]
    (hzero : M.internalUsedVertexFinset = ∅)
    (S : SphericalRotationSystem M.edgeSupportGraph) :
    Nonempty (SphericalRotationSystem H) := by
  classical
  let T : SphericalRotationSystem
      (M.edgeSupportGraph.induce (Set.range M.branch)) :=
    S.induceCarrier
      (M.edgeSupportGraph_support_subset_branch_range_of_internal_free hzero)
  let F : H ≃g
      M.edgeSupportGraph.induce (Set.range M.branch) :=
    M.internalFreeBranchRangeIso hzero
  exact ⟨T.mapIso F.symm⟩
end TopologicalMinor.Model

/-! ## Suppressing a degree-two internal vertex -/

namespace SimpleGraph

variable {V : Type u} {G : SimpleGraph V}

/-- Remove every visit to `z` from a walk, replacing each passage through it
by the shortcut edge introduced by `suppressVertexSpanning`. -/
noncomputable def Walk.suppressVertexSpanning (z : V) :
    ∀ {x y : V} (_p : G.Walk x y), x ≠ z → y ≠ z →
      (TopologicalMinor.suppressVertexSpanning G z).Walk x y
  | _, _, .nil, _, _ => .nil
  | x, _,
      @SimpleGraph.Walk.cons _ _ _ v _ h
        (@SimpleGraph.Walk.nil _ _ _), hx, hy =>
      .cons
        (TopologicalMinor.suppressVertexSpanning_adj_of_adj
          G z h hx hy)
        .nil
  | x, y,
      @SimpleGraph.Walk.cons _ _ _ v _ h
        (@SimpleGraph.Walk.cons _ _ _ w _ h' p), hx, hy => by
      by_cases hvz : v = z
      · subst v
        have hwz : w ≠ z := h'.ne.symm
        by_cases hxw : x = w
        · have q :=
            Walk.suppressVertexSpanning z p hwz hy
          exact hxw.symm ▸ q
        · exact .cons
            (TopologicalMinor.suppressVertexSpanning_adj_of_two_step
              G z h h' hx hwz hxw)
            (Walk.suppressVertexSpanning z p hwz hy)
      · exact .cons
          (TopologicalMinor.suppressVertexSpanning_adj_of_adj
            G z h hx hvz)
          (Walk.suppressVertexSpanning z
            (.cons h' p) hvz hy)

/-- Suppression preserves connectedness of the active part. -/
theorem preconnectedOnSupport_suppressVertexSpanning
    (hconn : PreconnectedOnSupport G) (z : V) :
    PreconnectedOnSupport
      (TopologicalMinor.suppressVertexSpanning G z) := by
  intro x y hx hy
  have hxOld : x ∈ G.support :=
    TopologicalMinor.suppressVertexSpanning_support_subset G z hx
  have hyOld : y ∈ G.support :=
    TopologicalMinor.suppressVertexSpanning_support_subset G z hy
  have hxz : x ≠ z := by
    intro h
    subst x
    exact
      TopologicalMinor.suppressVertexSpanning_vertex_not_mem_support
        G z hx
  have hyz : y ≠ z := by
    intro h
    subst y
    exact
      TopologicalMinor.suppressVertexSpanning_vertex_not_mem_support
        G z hy
  rcases hconn x y hxOld hyOld with ⟨p⟩
  exact
    ⟨Walk.suppressVertexSpanning z p hxz hyz⟩

end SimpleGraph

namespace Equiv.Perm

variable {α : Type u} [Fintype α] [DecidableEq α]

/-- A permutation with no one- or two-point orbit still has a point in every
orbit after two prescribed points are removed. -/
@[deprecated_arg hxy _hxy (since := "2026-12-07")]
theorem orbit_survives_erasePair_of_sq_ne_self
    {α : Type u} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (hsq : ∀ a, σ (σ a) ≠ a)
    {x y : α} (_hxy : x ≠ y) :
    ∀ a, ∃ b : {b : α // b ≠ x ∧ b ≠ y},
      σ.SameCycle a b := by
  have hmove : ∀ a, σ a ≠ a := by
    intro a ha
    apply hsq a
    exact (congrArg σ ha).trans ha
  intro a
  by_cases hax : a = x
  · subst a
    by_cases hσxy : σ x = y
    · refine
        ⟨⟨σ (σ x), hsq x, ?_⟩,
          (Equiv.Perm.SameCycle.refl σ x).apply_right.apply_right⟩
      intro h
      apply hmove x
      exact σ.injective (h.trans hσxy.symm)
    · exact
        ⟨⟨σ x, hmove x, hσxy⟩,
          (Equiv.Perm.SameCycle.refl σ x).apply_right⟩
  · by_cases hay : a = y
    · subst a
      by_cases hσyx : σ y = x
      · refine
          ⟨⟨σ (σ y), ?_, hsq y⟩,
            (Equiv.Perm.SameCycle.refl σ y).apply_right.apply_right⟩
        intro h
        apply hmove y
        exact σ.injective (h.trans hσyx.symm)
      · exact
          ⟨⟨σ y, hσyx, hmove y⟩,
            (Equiv.Perm.SameCycle.refl σ y).apply_right⟩
    · exact
        ⟨⟨a, hax, hay⟩,
          Equiv.Perm.SameCycle.refl σ a⟩

end Equiv.Perm

namespace TopologicalMinor.Model

variable {V : Type u} {W : Type v}
variable {G : SimpleGraph V} {H : SimpleGraph W}
variable (M : Model H G)

noncomputable def internalPredDart
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset) :
    M.edgeSupportGraph.Dart :=
  ⟨(z, M.canonicalInternalPred z hz),
    M.edgeSupportGraph_adj_canonicalInternalPred hz⟩

noncomputable def internalSuccDart
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset) :
    M.edgeSupportGraph.Dart :=
  ⟨(z, M.canonicalInternalSucc z hz),
    M.edgeSupportGraph_adj_canonicalInternalSucc hz⟩

@[simp] theorem internalPredDart_fst
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset) :
    (M.internalPredDart hz).fst = z := rfl

@[simp] theorem internalSuccDart_fst
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset) :
    (M.internalSuccDart hz).fst = z := rfl

theorem internalPredDart_ne_internalSuccDart
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset) :
    M.internalPredDart hz ≠ M.internalSuccDart hz := by
  intro h
  apply M.canonicalInternalPred_ne_succ hz
  simpa [internalPredDart, internalSuccDart] using
    congrArg (fun d => d.toProd.2) h

theorem eq_pred_or_succ_of_adj_internal
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z x : V} (hz : z ∈ M.internalUsedVertexFinset)
    (h : M.edgeSupportGraph.Adj z x) :
    x = M.canonicalInternalPred z hz ∨
      x = M.canonicalInternalSucc z hz := by
  have hx : x ∈ M.edgeSupportGraph.neighborSet z :=
    (M.edgeSupportGraph.mem_neighborSet z x).2 h
  rw [M.edgeSupportGraph_neighborSet_eq_pred_succ hz] at hx
  simpa [eq_comm] using hx

/-- The old rotation interchanges the two darts based at an internal
degree-two vertex. -/
theorem rotation_internalPredDart
    [Fintype V] [Fintype W] [Fintype H.Dart] [DecidableEq V]
    [DecidableRel M.edgeSupportGraph.Adj]
    (R : RotationSystem M.edgeSupportGraph)
    {z : V} (hz : z ∈ M.internalUsedVertexFinset) :
    R.rotation (M.internalPredDart hz) =
      M.internalSuccDart hz := by
  have hfst := R.rotation_fst (M.internalPredDart hz)
  have hcases := M.eq_pred_or_succ_of_adj_internal hz
    (show M.edgeSupportGraph.Adj z
      (R.rotation (M.internalPredDart hz)).snd from by
      simpa [hfst] using
        (R.rotation (M.internalPredDart hz)).adj)
  rcases hcases with h | h
  · have hfix :
        R.rotation (M.internalPredDart hz) =
          M.internalPredDart hz := by
      apply SimpleGraph.Dart.ext
      exact Prod.ext hfst h
    have hsame := (R.sameCycle_iff_fst_eq
      (M.internalPredDart hz)
      (M.internalSuccDart hz)).2 rfl
    obtain ⟨n, hn⟩ := hsame.exists_nat_pow_eq
    have hpow : ∀ n : ℕ,
        (R.rotation ^ n) (M.internalPredDart hz) =
          M.internalPredDart hz := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
          simp [pow_succ, Equiv.Perm.mul_apply, ih, hfix]
    exact
      (M.internalPredDart_ne_internalSuccDart hz
        ((hpow n).symm.trans hn)).elim
  · apply SimpleGraph.Dart.ext
    exact Prod.ext hfst h

theorem rotation_internalSuccDart
    [Fintype V] [Fintype W] [Fintype H.Dart] [DecidableEq V]
    [DecidableRel M.edgeSupportGraph.Adj]
    (R : RotationSystem M.edgeSupportGraph)
    {z : V} (hz : z ∈ M.internalUsedVertexFinset) :
    R.rotation (M.internalSuccDart hz) =
      M.internalPredDart hz := by
  have hfst := R.rotation_fst (M.internalSuccDart hz)
  have hcases := M.eq_pred_or_succ_of_adj_internal hz
    (show M.edgeSupportGraph.Adj z
      (R.rotation (M.internalSuccDart hz)).snd from by
      simpa [hfst] using
        (R.rotation (M.internalSuccDart hz)).adj)
  rcases hcases with h | h
  · apply SimpleGraph.Dart.ext
    exact Prod.ext hfst h
  · have hfix :
        R.rotation (M.internalSuccDart hz) =
          M.internalSuccDart hz := by
      apply SimpleGraph.Dart.ext
      exact Prod.ext hfst h
    have hpred :
        R.rotation (M.internalPredDart hz) =
          M.internalSuccDart hz :=
      M.rotation_internalPredDart R hz
    have heq :
        M.internalPredDart hz =
          M.internalSuccDart hz :=
      R.rotation.injective (hpred.trans hfix.symm)
    exact
      (M.internalPredDart_ne_internalSuccDart hz heq).elim

private theorem oldAdj_of_suppressedAdj_of_not_shortcut
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z a b : V} (hz : z ∈ M.internalUsedVertexFinset)
    (hab : (suppressVertexSpanning M.edgeSupportGraph z).Adj a b)
    (hab' : ¬(a = M.canonicalInternalPred z hz ∧
      b = M.canonicalInternalSucc z hz))
    (hba' : ¬(a = M.canonicalInternalSucc z hz ∧
      b = M.canonicalInternalPred z hz)) :
    M.edgeSupportGraph.Adj a b := by
  rcases (suppressVertexSpanning_adj_iff
    M.edgeSupportGraph z a b).1 hab with ⟨_, _, habne, h | h⟩
  · exact h
  · have ha := M.eq_pred_or_succ_of_adj_internal hz h.1.symm
    have hb := M.eq_pred_or_succ_of_adj_internal hz h.2
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact (habne (ha.trans hb.symm)).elim
    · exact (hab' ⟨ha, hb⟩).elim
    · exact (hba' ⟨ha, hb⟩).elim
    · exact (habne (ha.trans hb.symm)).elim

/-- Encode a dart after suppression by the corresponding old dart. The new
shortcut orientations are represented by the two old darts entering `z`. -/
noncomputable def liftSuppressedDart
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset)
    (q : (suppressVertexSpanning M.edgeSupportGraph z).Dart) :
    M.edgeSupportGraph.Dart := by
  let p := M.canonicalInternalPred z hz
  let r := M.canonicalInternalSucc z hz
  by_cases hpr : q.fst = p ∧ q.snd = r
  · exact ⟨(p, z), (M.edgeSupportGraph_adj_canonicalInternalPred hz).symm⟩
  by_cases hrp : q.fst = r ∧ q.snd = p
  · exact ⟨(r, z), (M.edgeSupportGraph_adj_canonicalInternalSucc hz).symm⟩
  exact ⟨q.toProd,
    M.oldAdj_of_suppressedAdj_of_not_shortcut hz q.adj hpr hrp⟩

@[simp] theorem liftSuppressedDart_fst
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset)
    (q : (suppressVertexSpanning M.edgeSupportGraph z).Dart) :
    (M.liftSuppressedDart hz q).fst = q.fst := by
  classical
  simp only [liftSuppressedDart]
  split_ifs with hpr hrp
  · exact hpr.1.symm
  · exact hrp.1.symm
  · rfl

theorem liftSuppressedDart_ne_internalPredDart
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset)
    (q : (suppressVertexSpanning M.edgeSupportGraph z).Dart) :
    M.liftSuppressedDart hz q ≠ M.internalPredDart hz := by
  intro h
  have hqz : q.fst ≠ z :=
    (suppressVertexSpanning_adj_iff _ _ _ _).1 q.adj |>.1
  apply hqz
  calc
    q.fst = (M.liftSuppressedDart hz q).fst :=
      (M.liftSuppressedDart_fst hz q).symm
    _ = (M.internalPredDart hz).fst :=
      congrArg (fun d => d.toProd.1) h
    _ = z := rfl

theorem liftSuppressedDart_ne_internalSuccDart
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset)
    (q : (suppressVertexSpanning M.edgeSupportGraph z).Dart) :
    M.liftSuppressedDart hz q ≠ M.internalSuccDart hz := by
  intro h
  have hqz : q.fst ≠ z :=
    (suppressVertexSpanning_adj_iff _ _ _ _).1 q.adj |>.1
  apply hqz
  calc
    q.fst = (M.liftSuppressedDart hz q).fst :=
      (M.liftSuppressedDart_fst hz q).symm
    _ = (M.internalSuccDart hz).fst :=
      congrArg (fun d => d.toProd.1) h
    _ = z := rfl

noncomputable def liftSuppressedDartSubtype
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset)
    (q : (suppressVertexSpanning M.edgeSupportGraph z).Dart) :
    {d : M.edgeSupportGraph.Dart //
      d ≠ M.internalPredDart hz ∧ d ≠ M.internalSuccDart hz} :=
  ⟨M.liftSuppressedDart hz q,
    M.liftSuppressedDart_ne_internalPredDart hz q,
    M.liftSuppressedDart_ne_internalSuccDart hz q⟩

private theorem fst_ne_internal_of_avoids_internalDarts
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset)
    (d : {d : M.edgeSupportGraph.Dart //
      d ≠ M.internalPredDart hz ∧ d ≠ M.internalSuccDart hz}) :
    d.1.fst ≠ z := by
  intro hfst
  have hsnd := M.eq_pred_or_succ_of_adj_internal hz (by
    simpa [hfst] using d.1.adj)
  rcases hsnd with h | h
  · apply d.2.1
    apply SimpleGraph.Dart.ext
    exact Prod.ext hfst h
  · apply d.2.2
    apply SimpleGraph.Dart.ext
    exact Prod.ext hfst h

/-- Decode an old dart not based at `z` as a dart of the suppressed graph. -/
noncomputable def lowerSurvivingDart
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset)
    (d : {d : M.edgeSupportGraph.Dart //
      d ≠ M.internalPredDart hz ∧ d ≠ M.internalSuccDart hz}) :
    (suppressVertexSpanning M.edgeSupportGraph z).Dart := by
  let p := M.canonicalInternalPred z hz
  let r := M.canonicalInternalSucc z hz
  have hfst : d.1.fst ≠ z :=
    M.fst_ne_internal_of_avoids_internalDarts hz d
  by_cases hsnd : d.1.snd = z
  · have hcases := M.eq_pred_or_succ_of_adj_internal hz (by
      simpa [hsnd] using d.1.adj.symm)
    by_cases hp : d.1.fst = p
    · exact
        ⟨(p, r),
          M.suppressVertexSpanning_adj_canonicalInternalPred_succ hz⟩
    · have hnotpred :
          d.1.fst ≠ M.canonicalInternalPred z hz := by
        simpa [p] using hp
      have hr : d.1.fst = r := by
        simpa [r] using hcases.resolve_left hnotpred
      exact
        ⟨(r, p),
          (M.suppressVertexSpanning_adj_canonicalInternalPred_succ hz).symm⟩
  · exact
      ⟨d.1.toProd,
        suppressVertexSpanning_adj_of_adj
          M.edgeSupportGraph z d.1.adj hfst hsnd⟩

@[simp] theorem lowerSurvivingDart_fst
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset)
    (d : {d : M.edgeSupportGraph.Dart //
      d ≠ M.internalPredDart hz ∧
      d ≠ M.internalSuccDart hz}) :
    (M.lowerSurvivingDart hz d).fst = d.1.fst := by
  classical
  by_cases hsnd : d.1.snd = z
  · by_cases hp :
        d.1.fst = M.canonicalInternalPred z hz
    · simp [lowerSurvivingDart, hsnd, hp]
    · have hcases :=
        M.eq_pred_or_succ_of_adj_internal hz (by
          simpa [hsnd] using d.1.adj.symm)
      have hr :
          d.1.fst = M.canonicalInternalSucc z hz :=
        hcases.resolve_left hp
      simpa [lowerSurvivingDart, hsnd, hp] using hr.symm
  · simp [lowerSurvivingDart, hsnd]

/-- An internal model vertex is genuinely a subdivision vertex: its two
neighbours are not already joined in the edge-support graph. -/
theorem not_adj_canonicalInternalPred_succ
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset) :
    ¬M.edgeSupportGraph.Adj
      (M.canonicalInternalPred z hz)
      (M.canonicalInternalSucc z hz) := by
  classical
  let p := M.canonicalInternalPred z hz
  let q := M.canonicalInternalSucc z hz
  change ¬M.edgeSupportGraph.Adj p q
  rintro ⟨d, hd⟩
  let A := M.canonicalInternalOccurrence z hz

  have hpSupport :
      p ∈ (M.canonicalInternalPath z hz).support := by
    have h := M.edgeSupportGraph_adj_canonicalInternalPred hz
    rw [M.edgeSupportGraph_adj_iff_canonicalInternalPath_toSubgraph_adj hz] at h
    simpa [p] using
      (M.canonicalInternalPath z hz).fst_mem_support_of_mem_edges
        (SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mp h.symm)
  have hqSupport :
      q ∈ (M.canonicalInternalPath z hz).support := by
    have h := M.edgeSupportGraph_adj_canonicalInternalSucc hz
    rw [M.edgeSupportGraph_adj_iff_canonicalInternalPath_toSubgraph_adj hz] at h
    simpa [q] using
      (M.canonicalInternalPath z hz).snd_mem_support_of_mem_edges
        (SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mp h)

  have hpSupportA : p ∈ (M.path A.dart).support := by
    simpa [canonicalInternalPath, A] using hpSupport
  have hqSupportA : q ∈ (M.path A.dart).support := by
    simpa [canonicalInternalPath, A] using hqSupport
  have hpSupportD : p ∈ (M.path d).support :=
    (M.path d).fst_mem_support_of_mem_edges hd
  have hqSupportD : q ∈ (M.path d).support :=
    (M.path d).snd_mem_support_of_mem_edges hd
  have hpqne : p ≠ q := by
    simpa [p, q] using M.canonicalInternalPred_ne_succ hz

  have endpoint_of_not_internal :
      ∀ (e : H.Dart) (v : V), v ∈ (M.path e).support →
        v ∉ internalVertexSet (M.path e) →
        v = M.branch e.fst ∨ v = M.branch e.snd := by
    intro e v hv hnot
    by_cases hfst : v = M.branch e.fst
    · exact Or.inl hfst
    by_cases hsnd : v = M.branch e.snd
    · exact Or.inr hsnd
    exact (hnot ⟨hv, hfst, hsnd⟩).elim

  have pair_eq_of_endpoints :
      ∀ (a b u v : V), u ≠ v →
        (u = a ∨ u = b) → (v = a ∨ v = b) →
        s(u, v) = s(a, b) := by
    intro a b u v huv hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact (huv rfl).elim
    · rfl
    · exact Sym2.eq_swap
    · exact (huv rfl).elim

  have hedge : d.edge = A.dart.edge := by
    by_contra hne
    have hdis := M.internally_disjoint d A.dart hne
    have clash (v : V) (hvD : v ∈ (M.path d).support)
        (hvA : v ∈ internalVertexSet (M.path A.dart)) : False := by
      have hvNotBranch :=
        M.branch_avoids_internal A.dart v hvA
      exact Set.disjoint_left.1 hdis
        ⟨hvD,
          fun h => hvNotBranch ⟨d.fst, h.symm⟩,
          fun h => hvNotBranch ⟨d.snd, h.symm⟩⟩
        hvA

    by_cases hpInt : p ∈ internalVertexSet (M.path A.dart)
    · exact clash p hpSupportD hpInt
    by_cases hqInt : q ∈ internalVertexSet (M.path A.dart)
    · exact clash q hqSupportD hqInt

    have hpEndA :=
      endpoint_of_not_internal A.dart p hpSupportA hpInt
    have hqEndA :=
      endpoint_of_not_internal A.dart q hqSupportA hqInt
    have hpBranch : p ∈ Set.range M.branch := by
      rcases hpEndA with h | h
      · exact ⟨A.dart.fst, h.symm⟩
      · exact ⟨A.dart.snd, h.symm⟩
    have hqBranch : q ∈ Set.range M.branch := by
      rcases hqEndA with h | h
      · exact ⟨A.dart.fst, h.symm⟩
      · exact ⟨A.dart.snd, h.symm⟩

    have hpNotIntD : p ∉ internalVertexSet (M.path d) :=
      fun h => (M.branch_avoids_internal d p h) hpBranch
    have hqNotIntD : q ∉ internalVertexSet (M.path d) :=
      fun h => (M.branch_avoids_internal d q h) hqBranch
    have hpEndD :=
      endpoint_of_not_internal d p hpSupportD hpNotIntD
    have hqEndD :=
      endpoint_of_not_internal d q hqSupportD hqNotIntD

    have hA := pair_eq_of_endpoints
      (M.branch A.dart.fst) (M.branch A.dart.snd)
      p q hpqne hpEndA hqEndA
    have hD := pair_eq_of_endpoints
      (M.branch d.fst) (M.branch d.snd)
      p q hpqne hpEndD hqEndD
    have himage := hD.symm.trans hA

    apply hne
    change s(d.fst, d.snd) = s(A.dart.fst, A.dart.snd)
    rw [Sym2.eq_iff] at himage ⊢
    rcases himage with h | h
    · exact Or.inl
        ⟨M.branch.injective h.1, M.branch.injective h.2⟩
    · exact Or.inr
        ⟨M.branch.injective h.1, M.branch.injective h.2⟩

  have hd' :
      s(p, q) ∈ (M.canonicalInternalPath z hz).edges := by
    rcases (SimpleGraph.dart_edge_eq_iff d A.dart).mp hedge with h | h
    · subst d
      simpa [canonicalInternalPath, A] using hd
    · subst d
      have hEdges :
          (M.path A.dart.symm).edges = (M.path A.dart).edges.reverse :=
        (congrArg (fun p => p.edges) (M.path_reverse A.dart)).trans
          (SimpleGraph.Walk.edges_reverse (M.path A.dart))
      exact List.mem_reverse.mp (hEdges ▸ hd)

  let P := M.canonicalInternalPath z hz
  let i := M.canonicalInternalIndex z hz
  have hP : P.IsPath := by
    simpa [P] using M.canonicalInternalPath_isPath hz
  have hi0 : i ≠ 0 := by
    simpa [i] using M.canonicalInternalIndex_ne_zero hz
  have hil : i < P.length := by
    simpa [i, P] using M.canonicalInternalIndex_lt_length hz
  have hdP :
      s(P.getVert (i - 1), P.getVert (i + 1)) ∈ P.edges := by
    simpa [P, i, p, q, canonicalInternalPred,
      canonicalInternalSucc] using hd'

  have hadj := SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mpr hdP
  obtain ⟨j, hj, hjlt⟩ :=
    (SimpleGraph.Walk.toSubgraph_adj_iff P).1 hadj
  rw [Sym2.eq_iff] at hj

  have idx_inj {a b : ℕ} (ha : a ≤ P.length) (hb : b ≤ P.length)
      (hab : P.getVert a = P.getVert b) : a = b :=
    hP.getVert_injOn
      (by simpa only [Set.mem_setOf_eq] using ha)
      (by simpa only [Set.mem_setOf_eq] using hb)
      hab

  rcases hj with hj | hj
  · have h₁ : j = i - 1 :=
      idx_inj (by omega) (by omega) hj.1
    have h₂ : j + 1 = i + 1 :=
      idx_inj (by omega) (by omega) hj.2
    omega
  · have h₁ : j = i + 1 :=
      idx_inj (by omega) (by omega) hj.1
    have h₂ : j + 1 = i - 1 :=
      idx_inj (by omega) (by omega) hj.2
    omega

/-- Darts after suppressing an internal model vertex are precisely the old
darts other than the two based at that vertex. -/
noncomputable def dartEquivSuppressInternalVertex
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset) :
    (suppressVertexSpanning M.edgeSupportGraph z).Dart ≃
      {d : M.edgeSupportGraph.Dart //
        d ≠ M.internalPredDart hz ∧
        d ≠ M.internalSuccDart hz} where
  toFun := M.liftSuppressedDartSubtype hz
  invFun := M.lowerSurvivingDart hz

  left_inv q := by
    classical
    apply SimpleGraph.Dart.ext
    let p := M.canonicalInternalPred z hz
    let r := M.canonicalInternalSucc z hz
    have hprne : p ≠ r := by
      simpa [p, r] using M.canonicalInternalPred_ne_succ hz
    have hrpne : r ≠ p := hprne.symm

    by_cases hpr : q.fst = p ∧ q.snd = r
    · have hq : (p, r) = q.toProd :=
        Prod.ext hpr.1.symm hpr.2.symm
      simpa [liftSuppressedDartSubtype, liftSuppressedDart,
        lowerSurvivingDart, hpr, hprne, hrpne, p, r] using hq

    by_cases hrp : q.fst = r ∧ q.snd = p
    · have hq : (r, p) = q.toProd :=
        Prod.ext hrp.1.symm hrp.2.symm
      simpa [liftSuppressedDartSubtype, liftSuppressedDart,
        lowerSurvivingDart, hpr, hrp, hprne, hrpne, p, r] using hq

    have hsnd : q.snd ≠ z :=
      (suppressVertexSpanning_adj_iff
        M.edgeSupportGraph z q.fst q.snd).1 q.adj |>.2.1
    simp [liftSuppressedDartSubtype, liftSuppressedDart,
      lowerSurvivingDart, hpr, hrp, hsnd,
      p, r]

  right_inv d := by
    classical
    apply Subtype.ext
    apply SimpleGraph.Dart.ext
    let p := M.canonicalInternalPred z hz
    let r := M.canonicalInternalSucc z hz
    have hprne : p ≠ r := by
      simpa [p, r] using M.canonicalInternalPred_ne_succ hz
    have hrpne : r ≠ p := hprne.symm

    by_cases hsnd : d.1.snd = z
    · have hcases := M.eq_pred_or_succ_of_adj_internal hz (by
        simpa [hsnd] using d.1.adj.symm)
      rcases hcases with hp | hr
      · have hp' : d.1.fst = p := by
          simpa [p] using hp
        have hd : (p, z) = d.1.toProd :=
          Prod.ext hp'.symm hsnd.symm
        simpa [liftSuppressedDartSubtype, liftSuppressedDart,
          lowerSurvivingDart, hsnd, hp',
          hprne, hrpne, p, r] using hd
      · have hr' : d.1.fst = r := by
          simpa [r] using hr
        have hnp : d.1.fst ≠ p := by
          intro h
          exact hprne (h.symm.trans hr')
        have hd : (r, z) = d.1.toProd :=
          Prod.ext hr'.symm hsnd.symm
        simpa [liftSuppressedDartSubtype, liftSuppressedDart,
          lowerSurvivingDart, hsnd, hnp, hr',
          hprne, hrpne, p, r] using hd

    · have hnot : ¬M.edgeSupportGraph.Adj p r := by
        simpa [p, r] using
          M.not_adj_canonicalInternalPred_succ hz
      have hnpr :
          ¬(d.1.fst = p ∧ d.1.snd = r) := by
        rintro ⟨hfst, hsnd'⟩
        apply hnot
        simpa [hfst, hsnd'] using d.1.adj
      have hnrp :
          ¬(d.1.fst = r ∧ d.1.snd = p) := by
        rintro ⟨hfst, hsnd'⟩
        apply hnot
        simpa [hfst, hsnd'] using d.1.adj.symm
      simp [liftSuppressedDartSubtype, liftSuppressedDart,
        lowerSurvivingDart, hsnd, hnpr, hnrp,
        p, r]

@[simp] theorem dartEquivSuppressInternalVertex_fst
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset)
    (q : (suppressVertexSpanning M.edgeSupportGraph z).Dart) :
    (M.dartEquivSuppressInternalVertex hz q).1.fst = q.fst :=
  M.liftSuppressedDart_fst hz q

/-- Restrict the old vertex rotation to the darts not based at the suppressed
vertex. -/
noncomputable def survivingRotation
    [Fintype V] [Fintype W] [Fintype H.Dart] [DecidableEq V]
    [DecidableRel M.edgeSupportGraph.Adj]
    (R : RotationSystem M.edgeSupportGraph)
    {z : V} (hz : z ∈ M.internalUsedVertexFinset) :
    Equiv.Perm {d : M.edgeSupportGraph.Dart //
      d ≠ M.internalPredDart hz ∧
      d ≠ M.internalSuccDart hz} :=
  R.rotation.subtypePerm fun d => by
    constructor
    · rintro ⟨hrotPred, hrotSucc⟩
      constructor
      · intro hd
        subst d
        exact hrotSucc
          (M.rotation_internalPredDart R hz)
      · intro hd
        subst d
        exact hrotPred
          (M.rotation_internalSuccDart R hz)
    · rintro ⟨hdPred, hdSucc⟩
      constructor
      · intro h
        apply hdSucc
        apply R.rotation.injective
        exact h.trans
          (M.rotation_internalSuccDart R hz).symm
      · intro h
        apply hdPred
        apply R.rotation.injective
        exact h.trans
          (M.rotation_internalPredDart R hz).symm

/-- Rotation system obtained by suppressing one internal model vertex. -/
noncomputable def suppressInternalVertexRotation
    [Fintype V] [Fintype W] [Fintype H.Dart] [DecidableEq V]
    [DecidableRel M.edgeSupportGraph.Adj]
    (R : RotationSystem M.edgeSupportGraph)
    {z : V} (hz : z ∈ M.internalUsedVertexFinset) :
    RotationSystem (suppressVertexSpanning M.edgeSupportGraph z) where
  rotation := Equiv.Perm.transport
    (M.dartEquivSuppressInternalVertex hz).symm
    (M.survivingRotation R hz)
  sameCycle_iff_fst_eq := by
    intro q r
    let E := M.dartEquivSuppressInternalVertex hz
    let q' := E q
    let r' := E r
    calc
      (Equiv.Perm.transport E.symm (M.survivingRotation R hz)).SameCycle q r ↔
          (M.survivingRotation R hz).SameCycle q' r' := by
        simpa [q', r'] using
          (Equiv.Perm.transport_sameCycle_iff E.symm
            (M.survivingRotation R hz) q' r')
      _ ↔ R.rotation.SameCycle q'.1 r'.1 := by
        unfold survivingRotation
        rw [Equiv.Perm.sameCycle_subtypePerm]
      _ ↔ q'.1.fst = r'.1.fst := R.sameCycle_iff_fst_eq _ _
      _ ↔ q.fst = r.fst := by simp [q', r', E]

/-- Under the dart encoding, the new face permutation is the old face
permutation with the two darts based at `z` erased. -/
theorem dartEquivSuppressInternalVertex_facePerm
    [Fintype V] [Fintype W] [Fintype H.Dart] [DecidableEq V]
    [DecidableRel M.edgeSupportGraph.Adj]
    (R : RotationSystem M.edgeSupportGraph)
    {z : V} (hz : z ∈ M.internalUsedVertexFinset)
    (q : (suppressVertexSpanning M.edgeSupportGraph z).Dart) :
    M.dartEquivSuppressInternalVertex hz
        ((M.suppressInternalVertexRotation R hz).facePerm q) =
      Equiv.Perm.erasePairSubtype R.facePerm
        (M.internalPredDart_ne_internalSuccDart hz)
        (M.dartEquivSuppressInternalVertex hz q) := by
  classical
  let E := M.dartEquivSuppressInternalVertex hz
  let τ := M.survivingRotation R hz
  let x := M.internalPredDart hz
  let y := M.internalSuccDart hz
  have hxy : x ≠ y := by
    simpa only [x, y] using M.internalPredDart_ne_internalSuccDart hz
  have hrotxy : R.rotation x = y := by
    simpa only [x, y] using M.rotation_internalPredDart R hz
  have hrotyx : R.rotation y = x := by
    simpa only [x, y] using M.rotation_internalSuccDart R hz
  have hface_xsym : R.facePerm x.symm = y := by
    simpa only [RotationSystem.facePerm_apply,
      SimpleGraph.Dart.symm_symm] using hrotxy
  have hface_ysym : R.facePerm y.symm = x := by
    simpa only [RotationSystem.facePerm_apply,
      SimpleGraph.Dart.symm_symm] using hrotyx
  have hface_y_ne_x : R.facePerm y ≠ x := by
    have h := R.rotation.injective.ne y.symm_ne
    simpa only [RotationSystem.facePerm_apply, hrotyx] using h
  have hface_x_ne_y : R.facePerm x ≠ y := by
    have h := R.rotation.injective.ne x.symm_ne
    simpa only [RotationSystem.facePerm_apply, hrotxy] using h
  have herase_xsym :
      Equiv.Perm.erasePair R.facePerm x y x.symm =
        R.rotation y.symm := by
    have hx : R.facePerm x.symm ≠ x := by
      rw [hface_xsym]
      exact hxy.symm
    have h₁ : Equiv.Perm.erasePoint R.facePerm x x.symm = y := by
      calc
        _ = R.facePerm x.symm :=
          Equiv.Perm.erasePoint_apply_of_ne R.facePerm x.symm_ne hx
        _ = y := hface_xsym
    have h₂ : Equiv.Perm.erasePoint R.facePerm x y = R.facePerm y :=
      Equiv.Perm.erasePoint_apply_of_ne R.facePerm hxy.symm hface_y_ne_x
    calc
      _ = Equiv.Perm.erasePoint
          (Equiv.Perm.erasePoint R.facePerm x) y x.symm := rfl
      _ = Equiv.Perm.erasePoint R.facePerm x y :=
        Equiv.Perm.erasePoint_apply_of_apply_eq
          (Equiv.Perm.erasePoint R.facePerm x) h₁
      _ = R.facePerm y := h₂
      _ = R.rotation y.symm := by rw [RotationSystem.facePerm_apply]
  have herase_ysym :
      Equiv.Perm.erasePair R.facePerm x y y.symm =
        R.rotation x.symm := by
    have h₁ :
        Equiv.Perm.erasePoint R.facePerm x y.symm = R.facePerm x :=
      Equiv.Perm.erasePoint_apply_of_apply_eq R.facePerm hface_ysym
    have h₂ : Equiv.Perm.erasePoint R.facePerm x y.symm ≠ y := by
      rw [h₁]
      exact hface_x_ne_y
    calc
      _ = Equiv.Perm.erasePoint
          (Equiv.Perm.erasePoint R.facePerm x) y y.symm := rfl
      _ = Equiv.Perm.erasePoint R.facePerm x y.symm :=
        Equiv.Perm.erasePoint_apply_of_ne
          (Equiv.Perm.erasePoint R.facePerm x) y.symm_ne h₂
      _ = R.facePerm x := h₁
      _ = R.rotation x.symm := by rw [RotationSystem.facePerm_apply]
  have htransport :
      E ((Equiv.Perm.transport E.symm τ) q.symm) = τ (E q.symm) := by
    calc
      _ = E ((Equiv.Perm.transport E.symm τ)
          (E.symm (E q.symm))) := by rw [E.symm_apply_apply]
      _ = E (E.symm (τ (E q.symm))) := by
        rw [Equiv.Perm.transport_apply]
      _ = τ (E q.symm) := E.apply_symm_apply _
  apply Subtype.ext
  change
    (E ((Equiv.Perm.transport E.symm τ) q.symm)).1 =
      Equiv.Perm.erasePair R.facePerm x y (E q).1
  rw [htransport]
  change
    R.rotation (M.liftSuppressedDart hz q.symm) =
      Equiv.Perm.erasePair R.facePerm x y
        (M.liftSuppressedDart hz q)
  have hne :
      M.canonicalInternalPred z hz ≠
        M.canonicalInternalSucc z hz :=
    M.canonicalInternalPred_ne_succ hz
  by_cases hpr :
      q.fst = M.canonicalInternalPred z hz ∧
        q.snd = M.canonicalInternalSucc z hz
  · have hrevpr :
        ¬(q.toProd.2 = M.canonicalInternalPred z hz ∧
          q.toProd.1 = M.canonicalInternalSucc z hz) := by
      rintro ⟨h, _⟩
      exact hne (h.symm.trans hpr.2)
    have hrevrp :
        q.toProd.2 = M.canonicalInternalSucc z hz ∧
          q.toProd.1 = M.canonicalInternalPred z hz :=
      ⟨hpr.2, hpr.1⟩
    have hq : M.liftSuppressedDart hz q = x.symm := by
      apply SimpleGraph.Dart.ext
      simp [liftSuppressedDart, hpr, x, internalPredDart]
    have hqs : M.liftSuppressedDart hz q.symm = y.symm := by
      apply SimpleGraph.Dart.ext
      simp [liftSuppressedDart, hrevrp,
        hne, hne.symm, y, internalSuccDart]
    rw [hqs, hq, herase_xsym]
  · by_cases hrp :
        q.fst = M.canonicalInternalSucc z hz ∧
          q.snd = M.canonicalInternalPred z hz
    · have hrevpr :
          q.toProd.2 = M.canonicalInternalPred z hz ∧
            q.toProd.1 = M.canonicalInternalSucc z hz :=
        ⟨hrp.2, hrp.1⟩
      have hq : M.liftSuppressedDart hz q = y.symm := by
        apply SimpleGraph.Dart.ext
        simp [liftSuppressedDart, hrp,
          hne, hne.symm, y, internalSuccDart]
      have hqs : M.liftSuppressedDart hz q.symm = x.symm := by
        apply SimpleGraph.Dart.ext
        simp [liftSuppressedDart, hrevpr,
          x, internalPredDart]
      rw [hqs, hq, herase_ysym]
    · have hrevpr :
          ¬(q.toProd.2 = M.canonicalInternalPred z hz ∧
            q.toProd.1 = M.canonicalInternalSucc z hz) := by
        rintro ⟨h₁, h₂⟩
        exact hrp ⟨h₂, h₁⟩
      have hrevrp :
          ¬(q.toProd.2 = M.canonicalInternalSucc z hz ∧
            q.toProd.1 = M.canonicalInternalPred z hz) := by
        rintro ⟨h₁, h₂⟩
        exact hpr ⟨h₂, h₁⟩
      have hlift :
          M.liftSuppressedDart hz q.symm =
            (M.liftSuppressedDart hz q).symm := by
        apply SimpleGraph.Dart.ext
        simp [liftSuppressedDart, hpr, hrp, hrevpr, hrevrp]
      have hdx : M.liftSuppressedDart hz q ≠ x := by
        simpa only [x] using
          M.liftSuppressedDart_ne_internalPredDart hz q
      have hdy : M.liftSuppressedDart hz q ≠ y := by
        simpa only [y] using
          M.liftSuppressedDart_ne_internalSuccDart hz q
      have hdsx : (M.liftSuppressedDart hz q).symm ≠ x := by
        rw [← hlift]
        simpa only [x] using
          M.liftSuppressedDart_ne_internalPredDart hz q.symm
      have hdsy : (M.liftSuppressedDart hz q).symm ≠ y := by
        rw [← hlift]
        simpa only [y] using
          M.liftSuppressedDart_ne_internalSuccDart hz q.symm
      have hface_ne_x :
          R.facePerm (M.liftSuppressedDart hz q) ≠ x := by
        have h := R.rotation.injective.ne hdsy
        simpa only [RotationSystem.facePerm_apply, hrotyx] using h
      have hface_ne_y :
          R.facePerm (M.liftSuppressedDart hz q) ≠ y := by
        have h := R.rotation.injective.ne hdsx
        simpa only [RotationSystem.facePerm_apply, hrotxy] using h
      have hfirst :
          Equiv.Perm.erasePoint R.facePerm x
              (M.liftSuppressedDart hz q) =
            R.facePerm (M.liftSuppressedDart hz q) :=
        Equiv.Perm.erasePoint_apply_of_ne R.facePerm hdx hface_ne_x
      have hfirst_ne_y :
          Equiv.Perm.erasePoint R.facePerm x
              (M.liftSuppressedDart hz q) ≠ y := by
        rw [hfirst]
        exact hface_ne_y
      have herase :
          Equiv.Perm.erasePair R.facePerm x y
              (M.liftSuppressedDart hz q) =
            R.rotation (M.liftSuppressedDart hz q).symm := by
        calc
          _ = Equiv.Perm.erasePoint
              (Equiv.Perm.erasePoint R.facePerm x) y
              (M.liftSuppressedDart hz q) := rfl
          _ = Equiv.Perm.erasePoint R.facePerm x
              (M.liftSuppressedDart hz q) :=
            Equiv.Perm.erasePoint_apply_of_ne
              (Equiv.Perm.erasePoint R.facePerm x)
              hdy hfirst_ne_y
          _ = R.facePerm (M.liftSuppressedDart hz q) := hfirst
          _ = R.rotation (M.liftSuppressedDart hz q).symm := by
            rw [RotationSystem.facePerm_apply]
      rw [hlift, herase]

/-- Suppression does not change the set of combinatorial faces. -/
noncomputable def faceEquivSuppressInternalVertex
    [Fintype V] [Fintype W] [Fintype H.Dart] [DecidableEq V]
    [DecidableRel M.edgeSupportGraph.Adj]
    (S : SphericalRotationSystem M.edgeSupportGraph)
    {z : V} (hz : z ∈ M.internalUsedVertexFinset) :
    (M.suppressInternalVertexRotation S.rotation hz).Face ≃
      S.rotation.Face :=
  (Equiv.Perm.sameCycleQuotientEquiv
    (M.dartEquivSuppressInternalVertex hz)
    (M.suppressInternalVertexRotation S.rotation hz).facePerm
    (Equiv.Perm.erasePairSubtype S.rotation.facePerm
      (M.internalPredDart_ne_internalSuccDart hz))
    (M.dartEquivSuppressInternalVertex_facePerm S.rotation hz)).trans
  (Equiv.Perm.sameCycleQuotientErasePairEquiv
    S.rotation.facePerm
    (M.internalPredDart_ne_internalSuccDart hz)
    (Equiv.Perm.orbit_survives_erasePair_of_sq_ne_self
      S.rotation.facePerm S.facePerm_sq_ne_self
      (M.internalPredDart_ne_internalSuccDart hz)))

theorem faceCard_suppressInternalVertex
    [Fintype V] [Fintype W] [Fintype H.Dart] [DecidableEq V]
    [DecidableRel M.edgeSupportGraph.Adj]
    {z : V}
    [DecidableRel
      (suppressVertexSpanning M.edgeSupportGraph z).Adj]
    (S : SphericalRotationSystem M.edgeSupportGraph)
    (hz : z ∈ M.internalUsedVertexFinset) :
    (M.suppressInternalVertexRotation S.rotation hz).faceCard =
      S.rotation.faceCard := by
  classical
  exact Fintype.card_congr
    (M.faceEquivSuppressInternalVertex S hz)

private def avoidingInternalDartsEquivErase
    [Fintype V] [Fintype W] [Fintype H.Dart] [DecidableEq V]
    [DecidableRel M.edgeSupportGraph.Adj]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset) :
    {d : M.edgeSupportGraph.Dart //
      d ≠ M.internalPredDart hz ∧
        d ≠ M.internalSuccDart hz} ≃
      ↑((Finset.univ.erase (M.internalPredDart hz)).erase
        (M.internalSuccDart hz)) where
  toFun d := ⟨d.1, by
    apply Finset.mem_erase.mpr
    refine ⟨d.2.2, ?_⟩
    apply Finset.mem_erase.mpr
    exact ⟨d.2.1, Finset.mem_univ _⟩⟩
  invFun d := ⟨d.1, by
    have houter := Finset.mem_erase.mp d.2
    have hinner := Finset.mem_erase.mp houter.2
    exact ⟨hinner.1, houter.1⟩⟩
  left_inv d := by
    apply Subtype.ext
    rfl
  right_inv d := by
    apply Subtype.ext
    rfl

/-- Suppression removes exactly one edge from the model's edge-support graph. -/
theorem card_edgeFinset_suppressInternalVertex_add_one
    [Fintype V] [Fintype W] [Fintype H.Dart] [DecidableEq V]
    [DecidableRel M.edgeSupportGraph.Adj]
    {z : V}
    [DecidableRel
      (suppressVertexSpanning M.edgeSupportGraph z).Adj]
    (hz : z ∈ M.internalUsedVertexFinset) :
    (suppressVertexSpanning M.edgeSupportGraph z).edgeFinset.card + 1 =
      M.edgeSupportGraph.edgeFinset.card := by
  classical
  have hPredSucc :
      M.internalPredDart hz ≠ M.internalSuccDart hz :=
    M.internalPredDart_ne_internalSuccDart hz
  have hsMem :
      M.internalSuccDart hz ∈
        (Finset.univ.erase (M.internalPredDart hz)) := by
    apply Finset.mem_erase.mpr
    exact ⟨hPredSucc.symm, Finset.mem_univ _⟩
  have hEraseSucc :
      ((Finset.univ.erase (M.internalPredDart hz)).erase
          (M.internalSuccDart hz)).card + 1 =
        (Finset.univ.erase (M.internalPredDart hz)).card :=
    Finset.card_erase_add_one hsMem
  have hPredMem :
      M.internalPredDart hz ∈
        (Finset.univ : Finset M.edgeSupportGraph.Dart) :=
    Finset.mem_univ _
  have hErasePred :
      (Finset.univ.erase (M.internalPredDart hz)).card + 1 =
        Fintype.card M.edgeSupportGraph.Dart := by
    simpa using Finset.card_erase_add_one hPredMem
  have hsub :
      Fintype.card
          {d : M.edgeSupportGraph.Dart //
            d ≠ M.internalPredDart hz ∧
              d ≠ M.internalSuccDart hz} + 2 =
        Fintype.card M.edgeSupportGraph.Dart := by
    rw [Fintype.card_congr
      (M.avoidingInternalDartsEquivErase hz)]
    rw [Fintype.card_coe]
    omega
  have hDart :
      Fintype.card
          (suppressVertexSpanning M.edgeSupportGraph z).Dart + 2 =
        Fintype.card M.edgeSupportGraph.Dart := by
    rw [Fintype.card_congr
      (M.dartEquivSuppressInternalVertex hz)]
    exact hsub
  have hNew :
      Fintype.card
          (suppressVertexSpanning M.edgeSupportGraph z).Dart =
        2 *
          (suppressVertexSpanning M.edgeSupportGraph z).edgeFinset.card :=
    SimpleGraph.dart_card_eq_twice_card_edges
      (suppressVertexSpanning M.edgeSupportGraph z)
  have hOld :
      Fintype.card M.edgeSupportGraph.Dart =
        2 * M.edgeSupportGraph.edgeFinset.card :=
    SimpleGraph.dart_card_eq_twice_card_edges
      M.edgeSupportGraph
  have hTwice :
      2 *
          ((suppressVertexSpanning M.edgeSupportGraph z).edgeFinset.card + 1) =
        2 * M.edgeSupportGraph.edgeFinset.card := by
    calc
      2 *
          ((suppressVertexSpanning M.edgeSupportGraph z).edgeFinset.card + 1) =
          2 *
              (suppressVertexSpanning M.edgeSupportGraph z).edgeFinset.card +
            2 := by
              simp [Nat.mul_add]
      _ =
          Fintype.card
              (suppressVertexSpanning M.edgeSupportGraph z).Dart + 2 := by
            rw [hNew]
      _ = Fintype.card M.edgeSupportGraph.Dart :=
        hDart
      _ = 2 * M.edgeSupportGraph.edgeFinset.card :=
        hOld
  exact Nat.mul_left_cancel (by norm_num) hTwice

theorem support_ncard_suppressInternalVertex_add_one
    [Fintype V] [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset) :
    (suppressVertexSpanning M.edgeSupportGraph z).support.ncard + 1 =
      M.edgeSupportGraph.support.ncard := by
  rw [M.support_suppressInternalVertex_eq_diff hz]
  exact Set.ncard_diff_singleton_add_one
    (M.internalUsedVertex_mem_edgeSupportGraph_support hz)

/-- Suppressing one internal vertex preserves the spherical rotation-system
structure, provided the active graph still has at least three vertices. -/
noncomputable def suppressInternalVertexSpherical
    [Fintype V] [Fintype W] [Fintype H.Dart] [DecidableEq V]
    [DecidableRel M.edgeSupportGraph.Adj]
    (S : SphericalRotationSystem M.edgeSupportGraph)
    {z : V}
    [DecidableRel
      (suppressVertexSpanning M.edgeSupportGraph z).Adj]
    (hz : z ∈ M.internalUsedVertexFinset)
    (hcard : 3 ≤
      (suppressVertexSpanning M.edgeSupportGraph z).support.ncard) :
    SphericalRotationSystem
      (suppressVertexSpanning M.edgeSupportGraph z) where
  rotation :=
    M.suppressInternalVertexRotation S.rotation hz
  preconnectedOnSupport :=
    SimpleGraph.preconnectedOnSupport_suppressVertexSpanning
      S.preconnectedOnSupport z
  euler := by
    classical
    have hOld := S.euler_edgeFinset
    have hEdge :=
      M.card_edgeFinset_suppressInternalVertex_add_one hz
    have hSupport :=
      M.support_ncard_suppressInternalVertex_add_one hz
    have hFace :=
      M.faceCard_suppressInternalVertex S hz
    have hEdgeNat :
        Nat.card
            (suppressVertexSpanning
              M.edgeSupportGraph z).edgeSet =
          (suppressVertexSpanning
            M.edgeSupportGraph z).edgeFinset.card := by
      rw [Nat.card_eq_fintype_card]
      exact SimpleGraph.card_edgeSet
    have hFaceNat :
        Nat.card
            (M.suppressInternalVertexRotation
              S.rotation hz).Face =
          (M.suppressInternalVertexRotation
            S.rotation hz).faceCard := by
      rw [Nat.card_eq_fintype_card]
      rfl
    omega
  facePerm_sq_ne_self :=
    RotationSystem.facePerm_sq_ne_self_of_preconnectedOnSupport
      (M.suppressInternalVertexRotation S.rotation hz)
      (SimpleGraph.preconnectedOnSupport_suppressVertexSpanning
        S.preconnectedOnSupport z)
      hcard

/-- The represented paths after suppression still cover every edge of the
new host graph. -/
theorem edgeSupportGraph_suppressInternalVertex
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {z : V} (hz : z ∈ M.internalUsedVertexFinset) :
    (M.suppressInternalVertex hz).edgeSupportGraph =
      suppressVertexSpanning M.edgeSupportGraph z := by
  classical
  let p := M.canonicalInternalPath z hz
  let i := M.canonicalInternalIndex z hz
  have hi0 : i ≠ 0 := M.canonicalInternalIndex_ne_zero hz
  have hzi : p.getVert i = z := M.getVert_canonicalInternalIndex hz

  -- Work with edge-list equalities to avoid dependent endpoint rewrites.
  have hmodelEdges (d : H.Dart) :
      ((M.suppressInternalVertex hz).path d).edges =
        (M.suppressedPath hz d).edges := rfl
  have hcanonicalEdges :
      ((M.suppressInternalVertex hz).path
        (M.canonicalInternalOccurrence z hz).dart).edges =
        (M.compressedCanonicalPath z hz).edges :=
    (hmodelEdges _).trans
      (congrArg (fun q => q.edges) (M.suppressedPath_canonical hz))
  have hprefixEdges :
      (M.canonicalInternalPrefix z hz).edges =
        p.edges.take (i - 1) :=
    (SimpleGraph.Walk.edges_transfer
      (M.canonicalInternalPrefixOriginal z hz) _).trans
        (SimpleGraph.Walk.edges_take p (i - 1))
  have hsuffixEdges :
      (M.canonicalInternalSuffix z hz).edges =
        p.edges.drop (i + 1) :=
    (SimpleGraph.Walk.edges_transfer
      (M.canonicalInternalSuffixOriginal z hz) _).trans
        (SimpleGraph.Walk.edges_drop p (i + 1))
  have hshortcutEdges :
      (M.canonicalInternalShortcut z hz).edges =
        [s(M.canonicalInternalPred z hz,
          M.canonicalInternalSucc z hz)] := rfl
  have hcompressedEdges :
      (M.compressedCanonicalPath z hz).edges =
        (M.canonicalInternalPrefix z hz).edges ++
          ((M.canonicalInternalShortcut z hz).edges ++
            (M.canonicalInternalSuffix z hz).edges) :=
    (SimpleGraph.Walk.edges_append (M.canonicalInternalPrefix z hz)
      ((M.canonicalInternalShortcut z hz).append
        (M.canonicalInternalSuffix z hz))).trans
      (congrArg (fun es => (M.canonicalInternalPrefix z hz).edges ++ es)
        (SimpleGraph.Walk.edges_append
          (M.canonicalInternalShortcut z hz)
          (M.canonicalInternalSuffix z hz)))

  -- An old edge avoiding z lies before or after the two removed edges.
  have hkeep {a b : V} (hd : s(a, b) ∈ p.edges)
      (haz : a ≠ z) (hbz : b ≠ z) :
      s(a, b) ∈ (M.compressedCanonicalPath z hz).edges := by
    have hadj : p.toSubgraph.Adj a b :=
      SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mpr hd
    obtain ⟨j, hj, hjlt⟩ :=
      (SimpleGraph.Walk.toSubgraph_adj_iff p).1 hadj
    rw [Sym2.eq_iff] at hj
    have hjne_i : j ≠ i := by
      intro hji
      subst j
      rcases hj with hj | hj
      · exact haz (hj.1.symm.trans hzi)
      · exact hbz (hj.1.symm.trans hzi)
    have hjne_pred : j ≠ i - 1 := by
      intro hjp
      have hsucc : j + 1 = i := by omega
      rcases hj with hj | hj
      · exact hbz (hj.2.symm.trans (hsucc ▸ hzi))
      · exact haz (hj.2.symm.trans (hsucc ▸ hzi))
    have hjEdges : j < p.edges.length := by
      simpa only [SimpleGraph.Walk.length_edges] using hjlt
    have hget : p.edges[j] = s(a, b) := by
      have hindex :
          ∀ {u v : V} (q : G.Walk u v) (k : ℕ)
            (hk : k < q.edges.length),
            q.edges[k] = s(q.getVert k, q.getVert (k + 1)) := by
        intro u v q
        induction q with
        | nil =>
            intro k hk
            have hk' : k < 0 := hk
            omega
        | cons _ q ih =>
            intro k hk
            cases k with
            | zero =>
                cases q <;> rfl
            | succ k =>
                exact ih k (Nat.lt_of_succ_lt_succ hk)
      exact (hindex p j hjEdges).trans (Sym2.eq_iff.mpr hj)
    rw [hcompressedEdges, hprefixEdges, hsuffixEdges,
      List.mem_append, List.mem_append]
    by_cases hbefore : j < i - 1
    · left
      have hjTake : j < (p.edges.take (i - 1)).length := by
        rw [List.length_take]
        exact Nat.lt_min.mpr ⟨hbefore, hjEdges⟩
      apply List.mem_iff_getElem.mpr
      refine ⟨j, hjTake, ?_⟩
      simpa only [List.getElem_take] using hget
    · right
      right
      have hafter : i + 1 ≤ j := by omega
      have hjDrop : j - (i + 1) < (p.edges.drop (i + 1)).length := by
        rw [List.length_drop]
        omega
      apply List.mem_iff_getElem.mpr
      refine ⟨j - (i + 1), hjDrop, ?_⟩
      rw [List.getElem_drop]
      have hadd : i + 1 + (j - (i + 1)) = j := by omega
      simpa only [hadd] using hget

  have hshortcut : (M.suppressInternalVertex hz).edgeSupportGraph.Adj
      (M.canonicalInternalPred z hz)
      (M.canonicalInternalSucc z hz) := by
    refine ⟨(M.canonicalInternalOccurrence z hz).dart, ?_⟩
    rw [hcanonicalEdges, hcompressedEdges, hshortcutEdges,
      List.mem_append, List.mem_append]
    exact Or.inr (Or.inl (List.mem_cons_self))

  apply le_antisymm
  · exact (M.suppressInternalVertex hz).edgeSupportGraph_le
  · intro a b hab
    rcases (suppressVertexSpanning_adj_iff
      M.edgeSupportGraph z a b).1 hab with
      ⟨haz, hbz, habne, habOld | ⟨hazOld, hzbOld⟩⟩
    · obtain ⟨d, hd⟩ := habOld
      by_cases hde : d.edge = M.representedEdgeAt z hz
      · have hcases : d = (M.canonicalInternalOccurrence z hz).dart ∨
            d = (M.canonicalInternalOccurrence z hz).dart.symm := by
          apply (SimpleGraph.dart_edge_eq_iff d
            (M.canonicalInternalOccurrence z hz).dart).mp
          simpa only [representedEdgeAt] using hde
        refine ⟨(M.canonicalInternalOccurrence z hz).dart, ?_⟩
        rw [hcanonicalEdges]
        apply hkeep _ haz hbz
        rcases hcases with rfl | rfl
        · exact hd
        · have hreverse :
              (M.path (M.canonicalInternalOccurrence z hz).dart.symm).edges =
                p.edges.reverse :=
            (congrArg (fun q => q.edges)
              (M.path_reverse (M.canonicalInternalOccurrence z hz).dart)).trans
                (SimpleGraph.Walk.edges_reverse p)
          exact List.mem_reverse.mp (hreverse ▸ hd)
      · refine ⟨d, ?_⟩
        have hEdges : ((M.suppressInternalVertex hz).path d).edges =
            (M.path d).edges :=
          (hmodelEdges d).trans
            ((congrArg (fun q => q.edges)
              (M.suppressedPath_eq_unaffectedPath hz d hde)).trans
                (M.edges_unaffectedPath hz d hde))
        exact hEdges.symm ▸ hd
    · have ha := M.eq_pred_or_succ_of_adj_internal hz hazOld.symm
      have hb := M.eq_pred_or_succ_of_adj_internal hz hzbOld
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact (habne (ha.trans hb.symm)).elim
      · subst a
        subst b
        exact hshortcut
      · subst a
        subst b
        exact hshortcut.symm
      · exact (habne (ha.trans hb.symm)).elim

/-- Every active pattern vertex gives a distinct active vertex of the model's
edge-support graph. -/
theorem branch_mem_edgeSupportGraph_support
    [Fintype W] [Fintype H.Dart] [DecidableEq V]
    {x : W} (hx : x ∈ H.support) :
    M.branch x ∈ M.edgeSupportGraph.support := by
  rw [SimpleGraph.mem_support] at hx ⊢
  obtain ⟨y, hxy⟩ := hx
  let d : H.Dart := ⟨(x, y), hxy⟩
  have hne : M.branch x ≠ M.branch y :=
    M.branch.injective.ne hxy.ne
  have hnotnil : ¬(M.path d).Nil := (M.path d).not_nil_of_ne hne
  have hstart : M.branch x ∈ (M.path d).support :=
    (M.path d).start_mem_support
  obtain ⟨e, he, hxe⟩ :=
    (SimpleGraph.Walk.mem_support_iff_exists_mem_edges_of_not_nil hnotnil).1 hstart
  revert he hxe
  refine Sym2.inductionOn e ?_
  intro a b he hxe
  simp only [Sym2.mem_iff] at hxe
  rcases hxe with h | h
  · subst a
    exact ⟨b, ⟨d, he⟩⟩
  · subst b
    exact ⟨a, ⟨d, by simpa only [Sym2.eq_swap] using he⟩⟩

noncomputable def branchSupportEmbedding
    [Fintype W] [Fintype H.Dart] [DecidableEq V] :
    H.support ↪ M.edgeSupportGraph.support where
  toFun x := ⟨M.branch x.1, M.branch_mem_edgeSupportGraph_support x.2⟩
  inj' := by
    intro x y h
    apply Subtype.ext
    exact M.branch.injective (congrArg Subtype.val h)

theorem support_ncard_pattern_le
    [Fintype W] [Fintype H.Dart] [DecidableEq V] [Finite V] :
    H.support.ncard ≤ M.edgeSupportGraph.support.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective
    (M.branchSupportEmbedding) (M.branchSupportEmbedding).injective

/-! ## Iterated suppression in a spherical rotation -/

/-- A model together with a spherical structure on its exact edge-support
graph. -/
structure SphericalSuppressionState (H : SimpleGraph W)
    [Fintype V] [Fintype W] [Fintype H.Dart] [DecidableEq V] where
  host : SimpleGraph V
  model : Model H host
  spherical : SphericalRotationSystem model.edgeSupportGraph

namespace SphericalSuppressionState

variable [Fintype V] [Fintype W] [Fintype H.Dart] [DecidableEq V]

noncomputable def measure (X : SphericalSuppressionState (V := V) H) : ℕ :=
  X.model.internalUsedVertexFinset.card

def IsFinal (X : SphericalSuppressionState (V := V) H) : Prop :=
  X.model.internalUsedVertexFinset = ∅

/-- One suppression step retains both the model and its spherical rotation
system and strictly decreases the number of internal used vertices. -/
noncomputable def suppress
    (X : SphericalSuppressionState (V := V) H)
    {z : V} (hz : z ∈ X.model.internalUsedVertexFinset)
    (hcard : 3 ≤ H.support.ncard) :
    SphericalSuppressionState (V := V) H := by
  classical
  let M' := X.model.suppressInternalVertex hz
  have hLower : H.support.ncard ≤ M'.edgeSupportGraph.support.ncard := M'.support_ncard_pattern_le
  have hthree : 3 ≤
      (suppressVertexSpanning X.model.edgeSupportGraph z).support.ncard := by
    rw [← X.model.edgeSupportGraph_suppressInternalVertex hz]
    exact hcard.trans hLower
  let S' := X.model.suppressInternalVertexSpherical X.spherical hz hthree
  exact {
    host := suppressVertexSpanning X.model.edgeSupportGraph z
    model := M'
    spherical := by
      rw [X.model.edgeSupportGraph_suppressInternalVertex hz]
      exact S'
  }

theorem measure_suppress_lt
    (X : SphericalSuppressionState (V := V) H)
    {z : V} (hz : z ∈ X.model.internalUsedVertexFinset)
    (hcard : 3 ≤ H.support.ncard) :
    (X.suppress hz hcard).measure < X.measure := by
  classical
  simpa [measure, suppress] using
    X.model.card_internalUsedVertexFinset_suppressInternalVertex_lt hz

/-- Well-founded iteration reaches an internal-free spherical model. -/
theorem exists_final
    (X : SphericalSuppressionState (V := V) H)
    (hcard : 3 ≤ H.support.ncard) :
    ∃ Y : SphericalSuppressionState (V := V) H, Y.IsFinal := by
  classical
  let μ : SphericalSuppressionState (V := V) H → ℕ := measure
  have hwf : WellFounded
      (fun A B : SphericalSuppressionState (V := V) H => μ A < μ B) :=
    (_root_.measure μ).wf
  refine hwf.induction
    (C := fun _ => ∃ Y : SphericalSuppressionState (V := V) H, Y.IsFinal) X ?_
  intro Y ih
  by_cases hY : Y.IsFinal
  · exact ⟨Y, hY⟩
  · have hne : Y.model.internalUsedVertexFinset.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr hY
    obtain ⟨z, hz⟩ := hne
    exact ih (Y.suppress hz hcard) (by
      simpa [μ] using Y.measure_suppress_lt hz hcard)

end SphericalSuppressionState

/-- Suppressing all internal vertices of a spherical model yields a spherical
rotation system on the pattern graph. -/
theorem exists_sphericalRotationSystem_of_spherical_edgeSupport
    [Fintype V] [Fintype W] [Fintype H.Dart] [DecidableEq V]
    (M : Model H G) (S : SphericalRotationSystem M.edgeSupportGraph)
    (hcard : 3 ≤ H.support.ncard) :
    Nonempty (SphericalRotationSystem H) := by
  classical
  let X : SphericalSuppressionState (V := V) H :=
    ⟨G, M, S⟩
  obtain ⟨Y, hY⟩ := X.exists_final hcard
  exact Y.model.exists_sphericalRotationSystem_of_internal_free
    hY Y.spherical

end TopologicalMinor.Model
end GraphFormalization

/-! ## Connected subgraph restriction -/

namespace GraphFormalization
universe u v
open _root_.SimpleGraph

namespace SimpleGraph
variable {V : Type u} {G H : SimpleGraph V}

/-- A walk from a set to its complement crosses an edge of its boundary. -/
theorem Walk.exists_boundary_edge {s : Set V} {x y : V}
    (p : G.Walk x y) (hx : x ∈ s) (hy : y ∉ s) :
    ∃ a ∈ s, ∃ b ∉ s, G.Adj a b := by
  classical
  induction p with
  | nil => exact (hy hx).elim
  | @cons x z y hxz p ih =>
      by_cases hz : z ∈ s
      · exact ih hz hy
      · exact ⟨x, hx, z, hz, hxz⟩

/-- Attaching an edge at an active vertex adds precisely its other endpoint
when that endpoint was isolated. -/
theorem support_sup_edge_of_mem {a b : V}
    (ha : a ∈ H.support) (hb : b ∉ H.support) :
    (H ⊔ edge a b).support = insert b H.support := by
  have hab : a ≠ b := fun h => hb (h ▸ ha)
  ext x
  constructor
  · rintro ⟨y, hxy⟩
    rcases hxy with hxy | hxy
    · apply Or.inr
      rw [SimpleGraph.mem_support]
      exact ⟨y, hxy⟩
    · rcases (edge_adj a b x y).1 hxy with ⟨h | h, _⟩
      · exact Or.inr (h.1 ▸ ha)
      · exact Or.inl h.1
  · rintro (hxb | hx)
    · subst x
      exact ⟨a, Or.inr ((edge_adj a b b a).2 ⟨Or.inr ⟨rfl, rfl⟩, hab.symm⟩)⟩
    · exact support_mono le_sup_left hx

/-- Adding a leaf to the active part preserves its connectedness. -/
theorem preconnectedOnSupport_sup_edge {a b : V}
    (hH : PreconnectedOnSupport H) (ha : a ∈ H.support)
    (hb : b ∉ H.support) : PreconnectedOnSupport (H ⊔ edge a b) := by
  have hab : a ≠ b := fun h => hb (h ▸ ha)
  have hba : (H ⊔ edge a b).Adj b a :=
    Or.inr ((edge_adj a b b a).2 ⟨Or.inr ⟨rfl, rfl⟩, hab.symm⟩)
  have hreach : ∀ x ∈ (H ⊔ edge a b).support, (H ⊔ edge a b).Reachable x a := by
    intro x hx
    rw [support_sup_edge_of_mem ha hb] at hx
    rcases hx with rfl | hx
    · exact hba.reachable
    · exact (hH x a hx ha).mono le_sup_left
  exact fun x y hx hy => (hreach x hx).trans (hreach y hy).symm
end SimpleGraph

namespace SphericalRotationSystem
variable {V : Type u} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}

/-- Removing an attached leaf preserves sphericality when at least three
active vertices remain. The face count is unchanged, while both the edge
count and the number of active vertices decrease by one. -/
theorem exists_of_sup_edge {a b : V}
    (S : SphericalRotationSystem (H ⊔ edge a b))
    (ha : a ∈ H.support) (hb : b ∉ H.support)
    (hconn : PreconnectedOnSupport H) (hcard : 3 ≤ H.support.ncard) :
    Nonempty (SphericalRotationSystem H) := by
  classical
  let K := H ⊔ edge a b
  have hab : a ≠ b := fun h => hb (h ▸ ha)
  have hKadj : K.Adj a b :=
    Or.inr ((edge_adj a b a b).2 ⟨Or.inl ⟨rfl, rfl⟩, hab⟩)
  let e : K.edgeSet := ⟨s(a, b), hKadj⟩

  have hdel : K.deleteEdges {(e : Sym2 V)} = H := by
    apply le_antisymm
    · intro x y hxy
      rcases (deleteEdges_adj ..).1 hxy with ⟨hxy, hne⟩
      rcases hxy with hxy | hxy
      · exact hxy
      · exact (hne ((fromEdgeSet_adj ..).1 hxy).1).elim
    · apply SimpleGraph.le_deleteEdge_of_le_of_not_mem le_sup_left e
      intro he
      apply hb
      rw [SimpleGraph.mem_support]
      exact ⟨a, he.symm⟩

  let d : K.Dart := ⟨(b, a), hKadj.symm⟩
  have hrot : S.rotation.rotation d = d := by
    apply Dart.ext
    apply Prod.ext (S.rotation.rotation_fst d)
    have hadj : K.Adj b (S.rotation.rotation d).snd := by
      simpa only [S.rotation.rotation_fst d] using
        (S.rotation.rotation d).adj
    rcases hadj with hadj | hadj
    · exfalso
      apply hb
      rw [SimpleGraph.mem_support]
      exact ⟨_, hadj⟩
    · rcases (edge_adj a b b _).1 hadj with ⟨h | h, _⟩
      · exact (hab h.1.symm).elim
      · exact h.2

  have hface : S.rotation.facePerm d.symm = d := by
    simpa only [RotationSystem.facePerm_apply, Dart.symm_symm] using hrot
  have hne : S.rotation.facePerm d ≠ d.symm := by
    intro h
    apply S.facePerm_sq_ne_self d
    rw [h, hface]

  have hcanon : (SimpleGraph.dartOfEdge K e).edge = d.edge := by
    rw [SimpleGraph.dartOfEdge_edge]
    change s(a, b) = s(b, a)
    exact Sym2.eq_swap
  have hFaces :
      S.rotation.faceCard = (S.rotation.deleteEdge e).faceCard := by
    apply RotationSystem.faceCard_deleteEdge_eq_of_leaf
    rcases (SimpleGraph.dart_edge_eq_iff _ d).1 hcanon with h | h
    · rw [h]
      exact Or.inl ⟨hface, hne⟩
    · rw [h, Dart.symm_symm]
      exact Or.inr ⟨hface, hne⟩

  have hSupport : K.support.ncard = H.support.ncard + 1 := by
    rw [SimpleGraph.support_sup_edge_of_mem ha hb,
      Set.ncard_insert_of_notMem hb]

  have hEdges : Nat.card H.edgeSet + 1 = Nat.card K.edgeSet := by
    have h := SimpleGraph.card_edgeFinset_deleteEdge_add_one K e
    have hn :
        Nat.card (K.deleteEdges {(e : Sym2 V)}).edgeSet + 1 =
          Nat.card K.edgeSet := by
      simpa only [← SimpleGraph.card_edgeSet,
        ← Nat.card_eq_fintype_card] using h
    simpa only [hdel] using hn

  have hFacesNat :
      Nat.card S.rotation.Face =
        Nat.card (S.rotation.deleteEdge e).Face := by
    simpa only [RotationSystem.faceCard,
      ← Nat.card_eq_fintype_card] using hFaces

  have hEuler :
      Nat.card K.edgeSet + 2 =
        K.support.ncard + Nat.card S.rotation.Face :=
    S.euler

  have hNew :
      Nat.card H.edgeSet + 2 =
        H.support.ncard + Nat.card (S.rotation.deleteEdge e).Face := by
    rw [hSupport, hFacesNat, ← hEdges] at hEuler
    omega

  have hconnDel :
      PreconnectedOnSupport (K.deleteEdges {(e : Sym2 V)}) :=
    hdel ▸ hconn
  have hcardDel :
      3 ≤ (K.deleteEdges {(e : Sym2 V)}).support.ncard :=
    hdel ▸ hcard

  have hResult :
      Nonempty
        (SphericalRotationSystem
          (K.deleteEdges {(e : Sym2 V)})) := by
    refine ⟨{
      rotation := S.rotation.deleteEdge e
      preconnectedOnSupport := hconnDel
      euler := ?_
      facePerm_sq_ne_self :=
        RotationSystem.facePerm_sq_ne_self_of_preconnectedOnSupport
          (S.rotation.deleteEdge e) hconnDel hcardDel
    }⟩
    simpa only [hdel] using hNew

  exact hdel ▸ hResult

/-- A spherical rotation system restricts to any connected active subgraph
with at least three active vertices. No equality of supports is required. -/
theorem exists_restriction_of_le (S : SphericalRotationSystem G)
    (hHG : H ≤ G) (hconn : PreconnectedOnSupport H)
    (hcard : 3 ≤ H.support.ncard) : Nonempty (SphericalRotationSystem H) := by
  classical
  suffices h : ∀ n, ∀ K : SimpleGraph V, Fintype.card V - K.support.ncard = n →
      K ≤ G → PreconnectedOnSupport K → 3 ≤ K.support.ncard →
      Nonempty (SphericalRotationSystem K) from h _ H rfl hHG hconn hcard
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro K hn hKG hconnK hcardK
      by_cases hs : K.support = G.support
      · exact S.exists_restriction hKG hconnK hs hcardK
      have hsub := SimpleGraph.support_mono hKG
      obtain ⟨y, hyG, hyK⟩ : ∃ y ∈ G.support, y ∉ K.support := by
        by_contra h
        push Not at h
        exact hs (Set.Subset.antisymm hsub h)
      obtain ⟨x, hxK⟩ := (Set.ncard_pos (s := K.support)).mp (show 0 < K.support.ncard by omega)
      obtain ⟨p⟩ := S.preconnectedOnSupport x y (hsub hxK) hyG
      obtain ⟨a, ha, b, hb, hab⟩ := SimpleGraph.Walk.exists_boundary_edge p hxK hyK
      let L := K ⊔ edge a b
      have hLG : L ≤ G := sup_le hKG ((edge_le_iff G).2 (Or.inr hab))
      have hsL : L.support.ncard = K.support.ncard + 1 := by
        rw [SimpleGraph.support_sup_edge_of_mem ha hb, Set.ncard_insert_of_notMem hb]
      have hbound : L.support.ncard ≤ Fintype.card V := by
        simpa only [Nat.card_eq_fintype_card] using (L.support.ncard_le_card)
      have hlt : Fintype.card V - L.support.ncard < n := by omega
      obtain ⟨T⟩ := ih _ hlt L rfl hLG
        (SimpleGraph.preconnectedOnSupport_sup_edge hconnK ha hb) (by omega)
      exact T.exists_of_sup_edge ha hb hconnK hcardK
end SphericalRotationSystem

/-! ## Connected models in planar hosts -/

namespace TopologicalMinor.Model
variable {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Replace each edge of a pattern walk by its represented path. -/
theorem reachable_branch (M : Model H G) {x y : W} (hxy : H.Reachable x y) :
    M.edgeSupportGraph.Reachable (M.branch x) (M.branch y) := by
  obtain ⟨p⟩ := hxy
  induction p with
  | nil => exact .refl _
  | @cons x z y hxz p ih =>
      exact ((M.restrictToEdgeSupport.path ⟨(x, z), hxz⟩).reachable).trans ih

/-- Every active model vertex lies on a represented path and is reachable
from one of its branch endpoints. -/
theorem exists_branch_reachable (M : Model H G) [DecidableEq V]
    {x : V} (hx : x ∈ M.edgeSupportGraph.support) :
    ∃ w : W, M.edgeSupportGraph.Reachable (M.branch w) x := by
  obtain ⟨y, d, hd⟩ := hx
  have hxPath := (M.path d).fst_mem_support_of_mem_edges hd
  have hx' : x ∈ (M.restrictToEdgeSupport.path d).support := by
    simpa only [restrictToEdgeSupport, transferHost, Walk.support_transfer] using hxPath
  exact ⟨d.fst, ((M.restrictToEdgeSupport.path d).takeUntil x hx').reachable⟩

/-- The union of the represented paths is connected on its support when the
pattern graph is preconnected. -/
theorem preconnectedOnSupport_edgeSupportGraph (M : Model H G) [DecidableEq V]
    (hH : H.Preconnected) : PreconnectedOnSupport M.edgeSupportGraph := by
  intro x y hx hy
  obtain ⟨a, ha⟩ := M.exists_branch_reachable hx
  obtain ⟨b, hb⟩ := M.exists_branch_reachable hy
  exact ha.symm.trans ((M.reachable_branch (hH a b)).trans hb)

/-- Restrict the host vertex type to a set containing every branch vertex and
every represented path. Mapping back by subtype inclusion recovers the paths. -/
def induceHost (M : Model H G) (s : Set V)
    (hbranch : ∀ w, M.branch w ∈ s)
    (hpath : ∀ d : H.Dart, ∀ x ∈ (M.path d).support, x ∈ s) :
    Model H (G.induce s) where
  branch := ⟨fun w => ⟨M.branch w, hbranch w⟩,
    fun _ _ h => M.branch.injective (congrArg Subtype.val h)⟩
  path d := (M.path d).induce s (hpath d)
  path_isPath d := by
    rw [Walk.isPath_def]
    change ((M.path d).induce s (hpath d)).support.Nodup
    apply List.Nodup.of_map (f := Subtype.val)
    simpa only [Walk.support_induce, List.attachWith_map_subtype_val] using
      (M.path_isPath d).support_nodup
  path_reverse d := by
    apply Walk.map_injective_of_injective (f := (Embedding.induce s).toHom)
      Subtype.val_injective
    have hrev : (((M.path d).induce s (hpath d)).reverse).map
        (Embedding.induce s).toHom = (M.path d).reverse :=
      (Walk.reverse_map (f := (Embedding.induce s).toHom)
        (p := (M.path d).induce s (hpath d))).symm.trans
        (congrArg (fun p => p.reverse) (Walk.map_induce (s := s) (M.path d) (hpath d)))
    exact (Walk.map_induce (s := s) (M.path d.symm) (hpath d.symm)).trans
      ((M.path_reverse d).trans hrev.symm)
  branch_avoids_internal := by
    intro d x hx hxb
    have hxOld : x.1 ∈ (M.path d).support := by
      have hm : x.1 ∈ ((M.path d).induce s (hpath d)).support.map Subtype.val :=
        List.mem_map.mpr ⟨x, hx.1, rfl⟩
      simpa only [Walk.support_induce, List.attachWith_map_subtype_val] using hm
    apply M.branch_avoids_internal d x.1
      ⟨hxOld, fun h => hx.2.1 (Subtype.ext h), fun h => hx.2.2 (Subtype.ext h)⟩
    obtain ⟨w, hw⟩ := hxb
    exact ⟨w, congrArg Subtype.val hw⟩
  internally_disjoint := by
    intro d e hde
    apply Set.disjoint_left.mpr
    intro x hx hy
    have toOld (f : H.Dart) (h : x ∈ internalVertexSet ((M.path f).induce s (hpath f))) :
        x.1 ∈ internalVertexSet (M.path f) := by
      have hm : x.1 ∈ ((M.path f).induce s (hpath f)).support.map Subtype.val :=
        List.mem_map.mpr ⟨x, h.1, rfl⟩
      refine ⟨?_, fun he => h.2.1 (Subtype.ext he), fun he => h.2.2 (Subtype.ext he)⟩
      simpa only [Walk.support_induce, List.attachWith_map_subtype_val] using hm
    exact Set.disjoint_left.mp (M.internally_disjoint d e hde) (toOld d hx) (toOld e hy)

/-- A model in a planar host induces a spherical rotation on a preconnected pattern
with at least three vertices in its support. The construction first restricts the
host to the component containing all realization paths. -/
theorem exists_sphericalRotationSystem_of_isPlanar
    [Fintype V] [Fintype W] [Fintype H.Dart] [DecidableEq V]
    (M : Model H G) (hG : IsPlanar G) (hH : H.Preconnected)
    (hcard : 3 ≤ H.support.ncard) : Nonempty (SphericalRotationSystem H) := by
  classical
  obtain ⟨w, hw⟩ := (Set.ncard_pos (s := H.support)).mp (show 0 < H.support.ncard by omega)
  let c := G.connectedComponentMk (M.branch w)
  have hbranch : ∀ x, M.branch x ∈ c.supp := by
    intro x
    exact ConnectedComponent.sound ((M.reachable_branch (hH x w)).mono M.edgeSupportGraph_le)
  have hpath : ∀ d : H.Dart, ∀ x ∈ (M.path d).support, x ∈ c.supp := by
    intro d x hx
    exact ConnectedComponent.sound (((M.path d).takeUntil x hx).reachable.symm.trans
      ((M.reachable_branch (hH d.fst w)).mono M.edgeSupportGraph_le))
  let N : Model H c.toSimpleGraph := M.induceHost c.supp hbranch hpath
  have hsize : 3 ≤ Fintype.card c := by
    have h₁ := N.support_ncard_pattern_le
    have h₂ : N.edgeSupportGraph.support.ncard ≤ Fintype.card c := by
      simpa only [Nat.card_eq_fintype_card] using (N.edgeSupportGraph.support.ncard_le_card)
    omega
  let : Nontrivial c := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨P⟩ := hG c
  have hS : Nonempty (SphericalRotationSystem c.toSimpleGraph) := by
    cases P with
    | isolated E _ =>
        have hcount : Fintype.card c = 1 := by simpa using Fintype.card_congr E
        omega
    | cellular R C =>
        exact ⟨C.toSphericalRotationSystem c.connected_toSimpleGraph.preconnected.support_eq_univ hsize⟩
  obtain ⟨S⟩ := hS
  obtain ⟨T⟩ := S.exists_restriction_of_le N.edgeSupportGraph_le
    (N.preconnectedOnSupport_edgeSupportGraph hH) (hcard.trans N.support_ncard_pattern_le)
  exact N.exists_sphericalRotationSystem_of_spherical_edgeSupport T hcard
end TopologicalMinor.Model

/-! ## The necessary direction of Kuratowski's theorem -/

namespace IsPlanar
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- A finite planar graph contains no subdivision of the complete graph on
five vertices. -/
theorem not_hasTopologicalMinor_K5 (hG : IsPlanar G) :
    ¬ TopologicalMinor.HasTopologicalMinor G K5 := by
  classical
  rintro ⟨M⟩
  apply K5_not_sphericalRotationSystem
  apply M.exists_sphericalRotationSystem_of_isPlanar hG preconnected_top
  rw [K5_support_eq_univ_spherical]
  norm_num

/-- A finite planar graph contains no subdivision of the complete bipartite
graph with two parts of size three. -/
theorem not_hasTopologicalMinor_K33 (hG : IsPlanar G) :
    ¬ TopologicalMinor.HasTopologicalMinor G K33 := by
  classical
  rintro ⟨M⟩
  have hconn : K33.Preconnected := by
    intro x y
    have hleft : ∀ a : Fin 3, K33.Reachable (Sum.inl a) (Sum.inr 0) :=
      fun a => (show K33.Adj (Sum.inl a) (Sum.inr 0) by simp [K33]).reachable
    have hright : ∀ b : Fin 3, K33.Reachable (Sum.inr b) (Sum.inr 0) := by
      intro b
      exact (show K33.Adj (Sum.inr b) (Sum.inl 0) by simp [K33]).reachable.trans (hleft 0)
    have hroot : ∀ z : Fin 3 ⊕ Fin 3, K33.Reachable z (Sum.inr 0) := by
      rintro (a | b)
      · exact hleft a
      · exact hright b
    exact (hroot x).trans (hroot y).symm
  apply K33_not_sphericalRotationSystem
  apply M.exists_sphericalRotationSystem_of_isPlanar hG hconn
  rw [K33_support_eq_univ_spherical]
  norm_num
end IsPlanar
end GraphFormalization

end
