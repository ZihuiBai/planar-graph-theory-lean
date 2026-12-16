import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Convex.Between
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Independent
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Subpath
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# Extension of boundary maps and planar arcs

Convex extension, limits of matched finite covers, and arc straightening provide
the planar extension results used to fill the faces of an embedded graph.
-/

/-! ## Extension across convex cells -/

section

/-!
A prescribed homeomorphism of the frontiers of two bounded convex bodies extends
to an ambient homeomorphism. Compatible frontier maps can be glued across
finitely many cells, preserving the cell labels.
-/

namespace GraphFormalization.Whitney.FaceOrbit.FaceRealization

open Set Metric
open scoped Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def unitDirection (x : E) (hx : x ≠ 0) : sphere (0 : E) 1 :=
  ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (by
    simp [norm_smul, norm_ne_zero_iff.mpr hx])⟩

private def radialMap (b : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1) (x : E) : E := by
  classical
  exact if hx : x = 0 then 0 else ‖x‖ • (b (unitDirection x hx)).val

private theorem radialMap_norm (b : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1) (x : E) :
    ‖radialMap b x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · simp [radialMap, hx]
  · simp [radialMap, hx, norm_smul,
      mem_sphere_zero_iff_norm.mp (b (unitDirection x hx)).property]

private theorem radialMap_continuous (b : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1) :
    Continuous (radialMap b) := by
  have hoff : ContinuousOn (radialMap b) ({0}ᶜ : Set E) := by
    rw [continuousOn_iff_continuous_restrict]
    have hdir : Continuous (fun x : ↥({0}ᶜ : Set E) => unitDirection x.val x.property) := by
      apply Continuous.subtype_mk
      exact ((continuous_subtype_val.norm.inv₀ fun x => norm_ne_zero_iff.mpr x.property).smul
        continuous_subtype_val)
    have hc := continuous_subtype_val.norm.smul
      (continuous_subtype_val.comp (b.continuous.comp hdir))
    apply hc.congr
    intro x
    change _ = radialMap b x.val
    simp [radialMap, show x.val ≠ 0 from x.property]
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases h : x = 0
  · subst x
    rw [ContinuousAt, show radialMap b 0 = 0 by simp [radialMap],
      tendsto_zero_iff_norm_tendsto_zero]
    simpa only [radialMap_norm, norm_zero] using
      (continuous_norm.continuousAt (x := (0 : E))).tendsto
  · exact hoff.continuousAt (isClosed_singleton.isOpen_compl.mem_nhds h)

private theorem radialMap_leftInverse (b : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1) :
    Function.LeftInverse (radialMap b.symm) (radialMap b) := by
  intro x
  by_cases hx : x = 0
  · simp [hx, radialMap]
  have hn := norm_ne_zero_iff.mpr hx
  have hy : radialMap b x ≠ 0 := norm_ne_zero_iff.mp (by rwa [radialMap_norm])
  have hd : unitDirection (radialMap b x) hy = b (unitDirection x hx) := by
    apply Subtype.ext
    change ‖radialMap b x‖⁻¹ • radialMap b x = _
    rw [radialMap_norm]
    simp [radialMap, hx, smul_smul, hn]
  calc
    radialMap b.symm (radialMap b x) =
        ‖radialMap b x‖ • (b.symm (unitDirection (radialMap b x) hy)).val := dif_neg hy
    _ = x := by rw [radialMap_norm, hd, b.symm_apply_apply]; simp [unitDirection, smul_smul, hn]

private def radialHomeomorph (b : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1) : E ≃ₜ E where
  toFun := radialMap b
  invFun := radialMap b.symm
  left_inv := radialMap_leftInverse b
  right_inv := radialMap_leftInverse b.symm
  continuous_toFun := radialMap_continuous b
  continuous_invFun := radialMap_continuous b.symm

private theorem radialHomeomorph_on_sphere
    (b : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1) (x : sphere (0 : E) 1) :
    radialHomeomorph b x.val = (b x).val := by
  have hn := mem_sphere_zero_iff_norm.mp x.property
  have hx : x.val ≠ 0 := fun hz => by simp [hz] at hn
  have hd : unitDirection x.val hx = x := Subtype.ext (by simp [unitDirection, hn])
  change radialMap b x.val = _
  simp [radialMap, hx, hd, hn]

/-- Extend a specified boundary identification to the entire ambient space. -/
theorem extend_frontier_homeomorph_of_convex {s t : Set E}
    (hs : Convex ℝ s) (hsint : (interior s).Nonempty) (hsb : Bornology.IsBounded s)
    (ht : Convex ℝ t) (htint : (interior t).Nonempty) (htb : Bornology.IsBounded t)
    (b : ↥(frontier s) ≃ₜ ↥(frontier t)) :
    ∃ H : E ≃ₜ E, (∀ x : ↥(frontier s), H x.val = (b x).val) ∧
      H '' interior s = interior t ∧ H '' closure s = closure t := by
  obtain ⟨S, hSi, hSc, hSf⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hs hsint hsb
  obtain ⟨T, hTi, hTc, hTf⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall ht htint htb
  let a := (S.image (frontier s)).trans (Homeomorph.setCongr hSf)
  let d := (T.image (frontier t)).trans (Homeomorph.setCongr hTf)
  let k := a.symm.trans (b.trans d)
  let R := radialHomeomorph k
  refine ⟨S.trans (R.trans T.symm), ?_, ?_, ?_⟩
  · intro x
    change T.symm (R (a x).val) = (b x).val
    rw [show R (a x).val = (k (a x)).val from radialHomeomorph_on_sphere k (a x)]
    have hk : k (a x) = d (b x) := by simp [k]
    rw [hk]
    exact T.symm_apply_apply _
  · have hball : R '' ball 0 1 = ball 0 1 := by
      ext y
      obtain ⟨x, rfl⟩ := R.surjective y
      rw [R.injective.mem_set_image, mem_ball_zero_iff, mem_ball_zero_iff]
      exact (radialMap_norm k x) ▸ Iff.rfl
    change (T.symm ∘ R ∘ S) '' interior s = _
    rw [Set.image_comp, Set.image_comp, hSi, hball, ← hTi]
    exact T.toEquiv.symm_image_image _
  · have hball : R '' closedBall 0 1 = closedBall 0 1 := by
      ext y
      obtain ⟨x, rfl⟩ := R.surjective y
      rw [R.injective.mem_set_image, mem_closedBall_zero_iff, mem_closedBall_zero_iff]
      exact (radialMap_norm k x) ▸ Iff.rfl
    change (T.symm ∘ R ∘ S) '' closure s = _
    rw [Set.image_comp, Set.image_comp, hSc, hball, ← hTc]
    exact T.toEquiv.symm_image_image _

/-- Glue prescribed frontier identifications across a finite family of compact
convex cells. Intersections of distinct cells must lie on both frontiers.
The equivalence in `matchPts` requires agreement on overlaps in both directions. -/
theorem extend_finite_convex_cells {ι : Type*} [Finite ι] (s t : ι → Set E)
    (cs : ∀ i, IsCompact (s i)) (ct : ∀ i, IsCompact (t i))
    (vs : ∀ i, Convex ℝ (s i)) (vt : ∀ i, Convex ℝ (t i))
    (ns : ∀ i, (interior (s i)).Nonempty) (nt : ∀ i, (interior (t i)).Nonempty)
    (os : ∀ i j, i ≠ j → s i ∩ s j ⊆ frontier (s i))
    (ot : ∀ i j, i ≠ j → t i ∩ t j ⊆ frontier (t i))
    (b : ∀ i, ↥(frontier (s i)) ≃ₜ ↥(frontier (t i)))
    (matchPts : ∀ i j (x : frontier (s i)) (y : frontier (s j)),
      (b i x).val = (b j y).val ↔ x.val = y.val) :
    ∃ H : ↥(⋃ i, s i) ≃ₜ ↥(⋃ i, t i),
      (∀ i (x : frontier (s i)),
        (H ⟨x.val, mem_iUnion.mpr ⟨i, (cs i).isClosed.frontier_subset x.property⟩⟩).val =
          (b i x).val) ∧
      ∀ i, H '' {x | x.val ∈ s i} = {y | y.val ∈ t i} := by
  classical
  choose F onB _ onClosure using fun i =>
    extend_frontier_homeomorph_of_convex (vs i) (ns i) (cs i).isBounded
      (vt i) (nt i) (ct i).isBounded (b i)
  have cell (i) : F i '' s i = t i := by
    simpa only [(cs i).isClosed.closure_eq, (ct i).isClosed.closure_eq] using onClosure i
  have maps (i) {x} (hx : x ∈ s i) : F i x ∈ t i := cell i ▸ mem_image_of_mem _ hx
  have pull (i) {x} (hx : F i x ∈ frontier (t i)) : x ∈ frontier (s i) := by
    let y := (b i).symm ⟨F i x, hx⟩
    have he : F i y.val = F i x := (onB i y).trans
      (congrArg Subtype.val ((b i).apply_symm_apply ⟨F i x, hx⟩))
    exact (F i).injective he ▸ y.property
  have fibers (i j) (x : s i) (y : s j) : F i x.val = F j y.val ↔ x.val = y.val := by
    by_cases hij : i = j
    · subst j
      exact (F i).injective.eq_iff
    constructor
    · intro he
      have hx := pull i (ot i j hij ⟨maps i x.property, he.symm ▸ maps j y.property⟩)
      have hy := pull j (ot j i (Ne.symm hij) ⟨maps j y.property, he ▸ maps i x.property⟩)
      exact (matchPts i j ⟨x.val, hx⟩ ⟨y.val, hy⟩).mp
        ((onB i ⟨x.val, hx⟩).symm.trans (he.trans (onB j ⟨y.val, hy⟩)))
    · intro he
      have hx := os i j hij ⟨x.property, he.symm ▸ y.property⟩
      have hy := os j i (Ne.symm hij) ⟨y.property, he ▸ x.property⟩
      exact (onB i ⟨x.val, hx⟩).trans
        (((matchPts i j ⟨x.val, hx⟩ ⟨y.val, hy⟩).mpr he).trans (onB j ⟨y.val, hy⟩).symm)
  letI (i : ι) : CompactSpace ↥(s i) := isCompact_iff_compactSpace.mp (cs i)
  letI : CompactSpace ↥(⋃ i, s i) := isCompact_iff_compactSpace.mp (isCompact_iUnion cs)
  let q : C((i : ι) × ↥(s i), ↥(⋃ i, s i)) :=
    ⟨fun p => ⟨p.2.val, mem_iUnion.mpr ⟨p.1, p.2.property⟩⟩,
      continuous_sigma_iff.mpr fun _ => continuous_subtype_val.subtype_mk _⟩
  let g : C((i : ι) × ↥(s i), ↥(⋃ i, t i)) :=
    ⟨fun p => ⟨F p.1 p.2.val, mem_iUnion.mpr ⟨p.1, maps _ p.2.property⟩⟩,
      continuous_sigma_iff.mpr fun i =>
        ((F i).continuous.comp continuous_subtype_val).subtype_mk _⟩
  have sur : Function.Surjective q := by
    intro x
    obtain ⟨i, hi⟩ := mem_iUnion.mp x.property
    exact ⟨⟨i, x.val, hi⟩, Subtype.ext rfl⟩
  have hq := q.continuous.isClosedMap.isQuotientMap q.continuous sur
  have fac : Function.FactorsThrough g q := fun {x y} h =>
    Subtype.ext ((fibers _ _ x.2 y.2).mpr (congrArg Subtype.val h))
  let d := hq.lift g fac
  have hd (p) : d (q p) = g p := congrArg (fun k : C(_, _) => k p) (hq.lift_comp g fac)
  have ontoCell (i) {y : E} (hy : y ∈ t i) : ∃ x : s i, F i x.val = y := by
    obtain ⟨x, hx, he⟩ := (cell i).symm ▸ hy
    exact ⟨⟨x, hx⟩, he⟩
  have bij : Function.Bijective d := by
    constructor
    · intro x y he
      obtain ⟨p, rfl⟩ := sur x
      obtain ⟨r, rfl⟩ := sur y
      rw [hd, hd] at he
      exact Subtype.ext ((fibers _ _ p.2 r.2).mp (congrArg Subtype.val he))
    · intro y
      obtain ⟨i, hi⟩ := mem_iUnion.mp y.property
      obtain ⟨x, hx⟩ := ontoCell i hi
      exact ⟨q ⟨i, x⟩, (hd ⟨i, x⟩).trans (Subtype.ext hx)⟩
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective d bij) d.continuous, ?_, ?_⟩
  · intro i x
    let p : (i : ι) × ↥(s i) := ⟨i, x.val, (cs i).isClosed.frontier_subset x.property⟩
    exact (congrArg Subtype.val (hd p)).trans (onB i x)
  · intro i
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      let p : (i : ι) × ↥(s i) := ⟨i, x.val, hx⟩
      change (d (q p)).val ∈ t i
      rw [hd]
      exact maps i hx
    · intro hy
      obtain ⟨x, he⟩ := ontoCell i hy
      exact ⟨q ⟨i, x⟩, x.property, (hd ⟨i, x⟩).trans (Subtype.ext he)⟩


section Strips

/-- On a vertical fibre, rescale the interval from 0 to `a` onto the interval
from 0 to `b`, and translate the upper tail. The formula also covers a fibre
on which both intervals collapse. -/
private def stretch (a b y : ℝ) : ℝ :=
  y + max 0 (min 1 (y / a)) * (b - a)

private theorem stretch_below {a : ℝ} (ha : 0 ≤ a) (b : ℝ) {y : ℝ} (hy : y ≤ 0) :
    stretch a b y = y := by
  simp [stretch, max_eq_left (le_trans (min_le_right _ _) (div_nonpos_of_nonpos_of_nonneg hy ha))]

private theorem stretch_above {a : ℝ} (ha : 0 < a) (b : ℝ) {y : ℝ} (hy : a ≤ y) :
    stretch a b y = y + (b - a) := by
  have h : (1 : ℝ) ≤ y / a := (le_div_iff₀ ha).mpr (by simpa using hy)
  simp [stretch, min_eq_left h]

private theorem stretch_between {a : ℝ} (ha : 0 < a) (b : ℝ) {y : ℝ}
    (hy : 0 ≤ y) (hy' : y ≤ a) : stretch a b y = y / a * b := by
  have h : y / a ≤ 1 := (div_le_iff₀ ha).mpr (by simpa using hy')
  rw [stretch, min_eq_right h, max_eq_right (div_nonneg hy ha.le)]
  field_simp
  ring

private theorem stretch_undo {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hz : a = 0 ↔ b = 0) (y : ℝ) : stretch b a (stretch a b y) = y := by
  rcases ha.eq_or_lt with h | ha
  · simp [← h, hz.mp h.symm, stretch]
  have bp : 0 < b := lt_of_le_of_ne hb (fun h => ha.ne' (hz.mpr h.symm))
  by_cases lo : y ≤ 0
  · rw [stretch_below ha.le b lo, stretch_below hb a lo]
  by_cases hi : a ≤ y
  · rw [stretch_above ha b hi, stretch_above bp a (by linarith)]
    ring
  have pos := (lt_of_not_ge lo).le
  have upper := (lt_of_not_ge hi).le
  have r : y / a ≤ 1 := (div_le_iff₀ ha).mpr (by simpa using upper)
  rw [stretch_between ha b pos upper, stretch_between bp a (mul_nonneg (div_nonneg pos ha.le) hb)
    (by simpa using mul_le_mul_of_nonneg_right r hb)]
  field_simp

private theorem continuous_stretch {X : Type*} [TopologicalSpace X] {a b y : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hy : Continuous y)
    (hz : ∀ x, a x = 0 → b x = 0) : Continuous (fun x => stretch (a x) (b x) (y x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : a x = 0
  · have hb0 := hz x hx
    have hlim : Filter.Tendsto (fun z => |b z - a z|) (nhds x) (nhds 0) := by
      simpa [hx, hb0] using ((hb.sub ha).abs.continuousAt (x := x)).tendsto
    let d (z : X) := max 0 (min 1 (y z / a z)) * (b z - a z)
    have hd : Filter.Tendsto d (nhds x) (nhds 0) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      simp only [Real.dist_eq, sub_zero]
      apply squeeze_zero (fun _ => abs_nonneg _) _ hlim
      intro z
      change |max 0 (min 1 (y z / a z)) * (b z - a z)| ≤ _
      rw [abs_mul, abs_of_nonneg (le_max_left ..)]
      exact mul_le_of_le_one_left (abs_nonneg _) (max_le zero_le_one (min_le_left _ _))
    change Filter.Tendsto _ _ (nhds (stretch (a x) (b x) (y x)))
    simpa only [stretch, hx, hb0, sub_self, mul_zero, add_zero, d] using
      (hy.continuousAt (x := x)).tendsto.add hd
  · exact (hy.continuousAt.add ((continuousAt_const.max (continuousAt_const.min
      (hy.continuousAt.div ha.continuousAt hx))).mul (hb.sub ha).continuousAt))

/-- Two ordered graphs can be moved simultaneously, even where their vertical
gap shrinks to zero. The horizontal coordinate is fixed on the whole plane. -/
private def stripHomeomorph (l u L U : C(ℝ, ℝ)) (ord : ∀ x, l x ≤ u x)
    (ord' : ∀ x, L x ≤ U x) (pinch : ∀ x, l x = u x ↔ L x = U x) :
    (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := by
  let F (a b c d : C(ℝ, ℝ)) (p : ℝ × ℝ) : ℝ × ℝ :=
    (p.1, c p.1 + stretch (b p.1 - a p.1) (d p.1 - c p.1) (p.2 - a p.1))
  have zeros (x : ℝ) : u x - l x = 0 ↔ U x - L x = 0 := by
    simp only [sub_eq_zero]
    exact ⟨fun e => ((pinch x).mp e.symm).symm, fun e => ((pinch x).mpr e.symm).symm⟩
  have cont (a b c d : C(ℝ, ℝ)) (h : ∀ x, b x - a x = 0 → d x - c x = 0) :
      Continuous (F a b c d) := by
    apply continuous_fst.prodMk
    apply (c.continuous.comp continuous_fst).add
    exact continuous_stretch ((b.continuous.sub a.continuous).comp continuous_fst)
      ((d.continuous.sub c.continuous).comp continuous_fst)
      (continuous_snd.sub (a.continuous.comp continuous_fst)) (fun z => h z.1)
  refine ⟨⟨F l u L U, F L U l u, ?_, ?_⟩, cont _ _ _ _ (fun x => (zeros x).mp),
    cont _ _ _ _ (fun x => (zeros x).mpr)⟩
  · rintro ⟨x,y⟩
    refine Prod.ext rfl ?_
    simp [F, stretch_undo (sub_nonneg.mpr (ord x)) (sub_nonneg.mpr (ord' x)) (zeros x)]
  · rintro ⟨x,y⟩
    refine Prod.ext rfl ?_
    simp [F, stretch_undo (sub_nonneg.mpr (ord' x)) (sub_nonneg.mpr (ord x)) (zeros x).symm]

private theorem strip_ends (l u L U : C(ℝ, ℝ)) (ord : ∀ x, l x ≤ u x)
    (ord' : ∀ x, L x ≤ U x) (pinch : ∀ x, l x = u x ↔ L x = U x) (x : ℝ) :
    let H := stripHomeomorph l u L U ord ord' pinch
    H (x, l x) = (x, L x) ∧ H (x, u x) = (x, U x) := by
  constructor
  · refine Prod.ext rfl ?_
    change L x + stretch (u x - l x) (U x - L x) (l x - l x) = L x
    simp [stretch]
  · refine Prod.ext rfl ?_
    change L x + stretch (u x - l x) (U x - L x) (u x - l x) = U x
    rcases (ord x).eq_or_lt with h | h
    · simp [h, (pinch x).mp h, stretch]
    · rw [stretch_above (sub_pos.mpr h) _ le_rfl]
      ring

/-- Match the two boundary graphs by a single homeomorphism of the entire plane. -/
theorem extend_ordered_graphs (l u L U : C(ℝ, ℝ)) (ord : ∀ x, l x ≤ u x)
    (ord' : ∀ x, L x ≤ U x) (pinch : ∀ x, l x = u x ↔ L x = U x) :
    ∃ H : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), (∀ z, (H z).1 = z.1) ∧
      ∀ x, H (x, l x) = (x, L x) ∧ H (x, u x) = (x, U x) :=
  ⟨stripHomeomorph l u L U ord ord' pinch, fun _ => rfl, strip_ends l u L U ord ord' pinch⟩

end Strips

section GraphBoundaries

/-- The two graphs are restricted to the closed interval from -1 to 1. -/
def graphBandRim (l u : C(Icc (-1 : ℝ) 1, ℝ)) : Set (ℝ × ℝ) :=
  range (fun t : Icc (-1 : ℝ) 1 => (t.val, l t)) ∪
    range (fun t : Icc (-1 : ℝ) 1 => (t.val, u t))

/-- Cartesian coordinates on the project's Euclidean plane. -/
def planeGraphCoordinates : EuclideanSpace ℝ (Fin 2) ≃ₜ ℝ × ℝ :=
  Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.trans
    Complex.equivRealProdCLM.toHomeomorph

private def semicircleHeight : C(Icc (-1 : ℝ) 1, ℝ) :=
  ⟨fun t => Real.sqrt (1 - t.val ^ 2), by fun_prop⟩

private theorem semicircle_sq (t : Icc (-1 : ℝ) 1) :
    (semicircleHeight t)^2 = 1 - t.val^2 := by
  apply Real.sq_sqrt
  nlinarith [mul_nonneg (show 0 ≤ 1 + t.val by linarith [t.property.1])
    (sub_nonneg.mpr t.property.2)]

private theorem semicircle_zero (t : Icc (-1 : ℝ) 1) :
    semicircleHeight t = 0 ↔ t.val = -1 ∨ t.val = 1 := by
  constructor
  · intro h
    have hsq := semicircle_sq t
    rw [h] at hsq
    have prod : (t.val + 1) * (t.val - 1) = 0 := by nlinarith only [hsq]
    rcases mul_eq_zero.mp prod with e | e
    · left; linarith
    · right; linarith
  · rintro (e | e) <;> simp [semicircleHeight, e]

private theorem circle_graphs :
    planeGraphCoordinates '' sphere 0 1 = graphBandRim (-semicircleHeight) semicircleHeight := by
  let M := Complex.orthonormalBasisOneI.repr
  have coords (z : ℂ) : planeGraphCoordinates (M z) = (z.re, z.im) := by
    change Complex.equivRealProdCLM (M.symm (M z)) = _
    rw [M.symm_apply_apply]
    rfl
  have norm_eq (z : ℂ) : M z ∈ sphere 0 1 ↔ z.re^2 + z.im^2 = 1 := by
    rw [mem_sphere_zero_iff_norm, M.norm_map]
    have h := Complex.normSq_eq_norm_sq z
    rw [Complex.normSq_apply] at h
    constructor
    · intro e
      rw [e] at h
      nlinarith only [h]
    · intro e
      nlinarith [norm_nonneg z]
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨z,rfl⟩ := M.surjective v
    rw [coords]
    have sq := (norm_eq z).mp hv
    let t : Icc (-1 : ℝ) 1 := ⟨z.re, by constructor <;> nlinarith [sq_nonneg z.im]⟩
    have hs := semicircle_sq t
    change (semicircleHeight t)^2 = 1 - z.re^2 at hs
    have e : (z.im + semicircleHeight t) * (z.im - semicircleHeight t) = 0 := by
      nlinarith only [sq,hs]
    rcases mul_eq_zero.mp e with h | h
    · exact Or.inl ⟨t, Prod.ext rfl (show -(semicircleHeight t) = z.im by linarith)⟩
    · exact Or.inr ⟨t, Prod.ext rfl (show semicircleHeight t = z.im by linarith)⟩
  · rintro (⟨t,rfl⟩ | ⟨t,rfl⟩)
    · let z : ℂ := ⟨t.val, -(semicircleHeight t)⟩
      refine ⟨M z, (norm_eq z).mpr ?_, coords z⟩
      change t.val^2 + (-(semicircleHeight t))^2 = 1
      nlinarith only [semicircle_sq t]
    · let z : ℂ := ⟨t.val, semicircleHeight t⟩
      refine ⟨M z, (norm_eq z).mpr ?_, coords z⟩
      change t.val^2 + (semicircleHeight t)^2 = 1
      linarith only [semicircle_sq t]

/-- A projected rim given by two continuous graphs that meet exactly at the
two endpoints is the image of the Euclidean unit circle under a plane
homeomorphism. The chart can include a change of direction or scale. -/
theorem plane_straightening_of_graphs
    {K : Set (EuclideanSpace ℝ (Fin 2))}
    (chart : EuclideanSpace ℝ (Fin 2) ≃ₜ ℝ × ℝ)
    (l u : C(Icc (-1 : ℝ) 1, ℝ)) (ord : ∀ t, l t ≤ u t)
    (ends : ∀ t, l t = u t ↔ t.val = -1 ∨ t.val = 1)
    (rim : chart '' K = graphBandRim l u) :
    ∃ T : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2),
      T '' sphere 0 1 = K := by
  let clamp : C(ℝ, Icc (-1 : ℝ) 1) :=
    ⟨projIcc _ _ (by norm_num), continuous_projIcc⟩
  let h := semicircleHeight.comp clamp
  obtain ⟨H, _, edges⟩ := extend_ordered_graphs (-h) h (l.comp clamp) (u.comp clamp)
    (fun x => neg_le_self (Real.sqrt_nonneg _)) (fun x => ord (clamp x)) (by
      intro x
      change -(semicircleHeight (clamp x)) = semicircleHeight (clamp x) ↔ l (clamp x) = u (clamp x)
      rw [ends, ← semicircle_zero]
      constructor <;> intro e <;> linarith)
  have values (t : Icc (-1 : ℝ) 1) :
      H (t.val, -semicircleHeight t) = (t.val, l t) ∧
      H (t.val, semicircleHeight t) = (t.val, u t) := by
    simpa only [h, clamp, ContinuousMap.comp_apply, ContinuousMap.neg_apply,
      ContinuousMap.coe_mk, projIcc_val] using edges t.val
  have mapRim : H '' graphBandRim (-semicircleHeight) semicircleHeight = graphBandRim l u := by
    ext z
    constructor
    · rintro ⟨w, (⟨t,rfl⟩ | ⟨t,rfl⟩), rfl⟩
      · exact Or.inl ⟨t, (values t).1.symm⟩
      · exact Or.inr ⟨t, (values t).2.symm⟩
    · rintro (⟨t,rfl⟩ | ⟨t,rfl⟩)
      · exact ⟨_, Or.inl ⟨t,rfl⟩, (values t).1⟩
      · exact ⟨_, Or.inr ⟨t,rfl⟩, (values t).2⟩
  refine ⟨planeGraphCoordinates.trans (H.trans chart.symm), ?_⟩
  change (chart.symm ∘ H ∘ planeGraphCoordinates) '' sphere 0 1 = K
  rw [Set.image_comp, Set.image_comp, circle_graphs, mapRim, ← rim]
  exact chart.toEquiv.symm_image_image K

/-- Upgrade a setwise straightening to an extension of the given boundary
map, using the radial extension of a unit-sphere self-homeomorphism. -/
theorem extend_prescribed_sphere_map {K : Set E}
    (T : E ≃ₜ E) (hT : T '' sphere (0 : E) 1 = K) (b : ↥(sphere (0 : E) 1) ≃ₜ ↥K) :
    ∃ H : E ≃ₜ E, ∀ x : ↥(sphere (0 : E) 1), H x.val = (b x).val := by
  let a := (T.image (sphere (0 : E) 1)).trans (Homeomorph.setCongr hT)
  let k := b.trans a.symm
  refine ⟨(radialHomeomorph k).trans T, ?_⟩
  intro x
  change T (radialHomeomorph k x.val) = (b x).val
  rw [radialHomeomorph_on_sphere]
  exact congrArg Subtype.val (a.apply_symm_apply (b x))

end GraphBoundaries

section LocalGraphMoves

private theorem strip_below (l u L U : C(ℝ, ℝ)) (ord : ∀ x, l x ≤ u x)
    (ord' : ∀ x, L x ≤ U x) (pinch : ∀ x, l x = u x ↔ L x = U x) {x y : ℝ}
    (hy : y ≤ l x) :
    stripHomeomorph l u L U ord ord' pinch (x,y) = (x, y + (L x - l x)) := by
  refine Prod.ext rfl ?_
  change L x + stretch (u x - l x) (U x - L x) (y - l x) = _
  rw [stretch_below (sub_nonneg.mpr (ord x)) _ (sub_nonpos.mpr hy)]
  ring

private theorem strip_above (l u L U : C(ℝ, ℝ)) (ord : ∀ x, l x ≤ u x)
    (ord' : ∀ x, L x ≤ U x) (pinch : ∀ x, l x = u x ↔ L x = U x) {x y : ℝ}
    (hy : u x ≤ y) :
    stripHomeomorph l u L U ord ord' pinch (x,y) = (x, y + (U x - u x)) := by
  refine Prod.ext rfl ?_
  change L x + stretch (u x - l x) (U x - L x) (y - l x) = _
  rcases (ord x).eq_or_lt with h | h
  · simp [stretch, h, (pinch x).mp h]
    ring
  · rw [stretch_above (sub_pos.mpr h) _ (by linarith)]
    ring

private theorem strip_shift (l u L U : C(ℝ, ℝ)) (ord : ∀ x, l x ≤ u x)
    (ord' : ∀ x, L x ≤ U x) (pinch : ∀ x, l x = u x ↔ L x = U x) (x y : ℝ) :
    ∃ t ∈ Icc (0 : ℝ) 1,
      (stripHomeomorph l u L U ord ord' pinch (x,y)).2 - y =
        (1-t) * (L x - l x) + t * (U x - u x) := by
  refine ⟨max 0 (min 1 ((y - l x)/(u x - l x))), ⟨le_max_left ..,
    max_le zero_le_one (min_le_left ..)⟩, ?_⟩
  change L x + stretch (u x-l x) (U x-L x) (y-l x) - y = _
  unfold stretch
  ring

/-- Move one graph onto another while fixing a closed set pointwise. On each
vertical line where the two heights differ, the closed interval between them
must miss the fixed set. Every point moves by at most the change of height
on its own line. -/
theorem move_graph_fixing_closed (f g : C(ℝ, ℝ)) {F : Set (ℝ × ℝ)} (hF : IsClosed F)
    (clear : ∀ x y, f x ≠ g x → min (f x) (g x) ≤ y → y ≤ max (f x) (g x) → (x,y) ∉ F) :
    ∃ H : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), (∀ x, H (x,f x) = (x,g x)) ∧
      (∀ z ∈ F, H z = z) ∧ (∀ z, (H z).1 = z.1) ∧
      ∀ z, |(H z).2 - z.2| ≤ |g z.1 - f z.1| := by
  classical
  let lo : C(ℝ, ℝ) := ⟨fun x => min (f x) (g x), f.continuous.min g.continuous⟩
  let hi : C(ℝ, ℝ) := ⟨fun x => max (f x) (g x), f.continuous.max g.continuous⟩
  have span (x : ℝ) : lo x ≤ f x ∧ lo x ≤ g x ∧ f x ≤ hi x ∧ g x ≤ hi x :=
    ⟨min_le_left .., min_le_right .., le_max_left .., le_max_right ..⟩
  have width : ∃ r : C(ℝ, ℝ), (∀ x, 0 ≤ r x) ∧ (∀ x, f x ≠ g x → 0 < r x) ∧
      ∀ x y, (x,y) ∈ F → f x ≠ g x → y ≤ lo x - r x ∨ hi x + r x ≤ y := by
    rcases F.eq_empty_or_nonempty with he | ne
    · exact ⟨1, fun _ => zero_le_one, fun _ _ => zero_lt_one, fun _ _ h => (he ▸ h).elim⟩
    let v (a : C(ℝ, ℝ)) : C(ℝ, ℝ) := ⟨fun x => infDist (x, a x) F,
      (continuous_infDist_pt F).comp (continuous_id.prodMk a.continuous)⟩
    let r : C(ℝ, ℝ) := ⟨fun x => min (v lo x) (v hi x), (v lo).continuous.min (v hi).continuous⟩
    refine ⟨r, fun _ => le_min infDist_nonneg infDist_nonneg, ?_, ?_⟩
    · intro x neq
      have lh := (span x).1.trans (span x).2.2.1
      exact lt_min ((hF.notMem_iff_infDist_pos ne).mp (clear x _ neq le_rfl lh))
        ((hF.notMem_iff_infDist_pos ne).mp (clear x _ neq lh le_rfl))
    · intro x y hy neq
      by_cases yl : y < lo x
      · left
        have d := infDist_le_dist_of_mem (x := (x, lo x)) hy
        rw [dist_prod_same_left, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr yl.le)] at d
        have bound : r x ≤ infDist (x, lo x) F := min_le_left ..
        linarith
      · right
        have yh : hi x < y := lt_of_not_ge (fun h => clear x y neq (le_of_not_gt yl) h hy)
        have d := infDist_le_dist_of_mem (x := (x, hi x)) hy
        rw [dist_prod_same_left, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr yh.le)] at d
        have bound : r x ≤ infDist (x, hi x) F := min_le_right ..
        linarith
  obtain ⟨r,r0,rpos,far⟩ := width
  let L := lo - r
  let U := hi + r
  let V := U + (g - f)
  have bounds (x : ℝ) : L x ≤ f x ∧ L x ≤ g x ∧ f x ≤ U x ∧ g x ≤ U x := by
    change lo x - r x ≤ _ ∧ lo x - r x ≤ _ ∧ _ ≤ hi x + r x ∧ _ ≤ hi x + r x
    obtain ⟨a,b,c,d⟩ := span x
    exact ⟨by linarith [r0 x], by linarith [r0 x], by linarith [r0 x], by linarith [r0 x]⟩
  have lf := fun x => (bounds x).1
  have lg := fun x => (bounds x).2.1
  have gu := fun x => (bounds x).2.2.2
  have gv (x : ℝ) : g x ≤ V x := by
    change g x ≤ U x + (g x - f x)
    linarith [(bounds x).2.2.1]
  have pL (x : ℝ) : L x = f x ↔ L x = g x := by
    by_cases h : f x = g x
    · rw [h]
    · change lo x - r x = f x ↔ lo x - r x = g x
      obtain ⟨a,b,_,_⟩ := span x
      constructor <;> intro e <;> linarith [rpos x h]
  have pU (x : ℝ) : g x = V x ↔ g x = U x := by
    change g x = hi x + r x + (g x - f x) ↔ g x = hi x + r x
    by_cases h : f x = g x
    · simp [h]
    · obtain ⟨_,_,c,d⟩ := span x
      constructor <;> intro e <;> linarith [rpos x h]
  let P := stripHomeomorph L f L g lf lg pL
  let Q := stripHomeomorph g V g U gv gu pU
  let H := P.trans Q
  have bound (x y : ℝ) : |(H (x,y)).2 - y| ≤ |g x - f x| := by
    obtain ⟨t,ht,hp⟩ := strip_shift L f L g lf lg pL x y
    obtain ⟨s,hs,hq⟩ := strip_shift g V g U gv gu pU x (P (x,y)).2
    change (P (x,y)).2 - y = _ at hp
    change (H (x,y)).2 - (P (x,y)).2 = (1-s) * (g x - g x) + s * (U x - (U x + (g x - f x))) at hq
    have diff : (H (x,y)).2 - y = (t-s)*(g x-f x) := by linarith only [hp,hq]
    rw [diff, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨by linarith [ht.1,hs.2],
      by linarith [ht.2,hs.1]⟩)
  refine ⟨H, ?_, ?_, fun _ => rfl, fun z => bound z.1 z.2⟩
  · intro x
    exact (congrArg Q (strip_ends L f L g lf lg pL x).2).trans (strip_ends g V g U gv gu pU x).1
  · rintro ⟨x,y⟩ hy
    by_cases e : f x = g x
    · have h := bound x y
      rw [e, sub_self, abs_zero] at h
      exact Prod.ext rfl (sub_eq_zero.mp (abs_nonpos_iff.mp h))
    rcases far x y hy e with low | high
    · change y ≤ L x at low
      change Q (P (x,y)) = (x,y)
      have p := strip_below L f L g lf lg pL low
      have q := strip_below g V g U gv gu pU (low.trans (lg x))
      have hp : P (x,y) = (x,y) := by simpa only [sub_self, add_zero] using p
      exact (congrArg Q hp).trans (by simpa only [sub_self, add_zero] using q)
    · change U x ≤ y at high
      change Q (P (x,y)) = (x,y)
      have p := strip_above L f L g lf lg pL ((bounds x).2.2.1.trans high)
      have hv : V x ≤ y + (g x - f x) := by
        change U x + (g x - f x) ≤ _
        linarith
      have q := strip_above g V g U gv gu pU hv
      apply (congrArg Q p).trans
      rw [show Q (x, y + (g x - f x)) = _ from q]
      refine Prod.ext rfl ?_
      change y + (g x-f x) + (U x - (U x + (g x - f x))) = y
      ring

/-- Replace a graph arc of a closed trace while fixing its closed remainder.
The set of horizontal parameters can be any subset, including a closed interval. -/
theorem replace_graph_arc {F : Set (ℝ × ℝ)} (hF : IsClosed F) (f g : C(ℝ, ℝ))
    (I : Set ℝ)
    (clear : ∀ x y, f x ≠ g x → min (f x) (g x) ≤ y → y ≤ max (f x) (g x) → (x,y) ∉ F) :
    ∃ H : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), (∀ z ∈ F, H z = z) ∧
      H '' (F ∪ (fun x => (x, f x)) '' I) = F ∪ (fun x => (x, g x)) '' I := by
  obtain ⟨H, arc, fix, _, _⟩ := move_graph_fixing_closed f g hF clear
  refine ⟨H, fix, ?_⟩
  have fixed : H '' F = F := (Set.image_congr fix).trans (Set.image_id F)
  rw [Set.image_union, fixed, ← Set.image_comp]
  exact congrArg (F ∪ ·) (Set.image_congr (fun x _ => arc x))

end LocalGraphMoves

section TriangleMoves

private def tent : C(ℝ, ℝ) := ⟨fun x => max 0 (1 - |x|), by fun_prop⟩

private theorem affine_graph_segment (m k a b : ℝ) (h : a ≤ b) :
    segment ℝ (a,m*a+k) (b,m*b+k) = (fun t => (t,m*t+k)) '' Icc a b := by
  let idₐ := AffineMap.id ℝ ℝ
  let M := idₐ.prod (m • idₐ + AffineMap.const ℝ ℝ k)
  exact (image_segment ℝ M a b).symm.trans (congrArg (Set.image M) (segment_eq_Icc h))

private theorem tent_edges :
    let a : ℝ × ℝ := (-1,0)
    let b : ℝ × ℝ := (0,1)
    let c : ℝ × ℝ := (1,0)
    segment ℝ a b ∪ segment ℝ b c = (fun t => (t,tent t)) '' Icc (-1) 1 ∧
    segment ℝ a c = (fun t : ℝ => (t,(0:ℝ))) '' Icc (-1) 1 := by
  have l := affine_graph_segment 1 1 (-1) 0 (by norm_num)
  have r := affine_graph_segment (-1) 1 0 1 (by norm_num)
  have base := affine_graph_segment 0 0 (-1) 1 (by norm_num)
  norm_num at l r base
  refine ⟨?_, base⟩
  rw [l,r]
  have left (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 0) : tent t = t + 1 := by
    change max 0 (1 - |t|) = _
    rw [abs_of_nonpos ht.2, max_eq_right (by linarith [ht.1])]
    ring
  have right (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : tent t = -t + 1 := by
    change max 0 (1 - |t|) = _
    rw [abs_of_nonneg ht.1, max_eq_right (by linarith [ht.2])]
    ring
  ext z
  constructor
  · rintro (⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩)
    · exact ⟨t, ⟨ht.1, ht.2.trans zero_le_one⟩, Prod.ext rfl (left t ht)⟩
    · exact ⟨t, ⟨(by norm_num : (-1:ℝ) ≤ 0).trans ht.1, ht.2⟩, Prod.ext rfl (right t ht)⟩
  · rintro ⟨t,ht,rfl⟩
    rcases le_total t 0 with h | h
    · exact Or.inl ⟨t, ⟨ht.1,h⟩, Prod.ext rfl (left t ⟨ht.1,h⟩).symm⟩
    · exact Or.inr ⟨t, ⟨h,ht.2⟩, Prod.ext rfl (right t ⟨h,ht.2⟩).symm⟩

private theorem remove_standard_ear (F : Set (ℝ × ℝ)) (hF : IsClosed F)
    (clear : F ∩ convexHull ℝ {((-1,0) : ℝ × ℝ), (0,1), (1,0)} ⊆ {(-1,0), (1,0)}) :
    ∃ H : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), (∀ z ∈ F, H z = z) ∧
      H '' (F ∪ (segment ℝ (-1,0) (0,1) ∪ segment ℝ (0,1) (1,0))) =
        F ∪ segment ℝ (-1,0) (1,0) := by
  rw [tent_edges.1, tent_edges.2]
  apply replace_graph_arc hF tent (0 : C(ℝ,ℝ)) (Icc (-1) 1)
  intro x y hdiff hlo hhi hmem
  have h0 : 0 ≤ tent x := le_max_left ..
  have hp : 0 < tent x := lt_of_le_of_ne h0 (Ne.symm hdiff)
  change 0 < max 0 (1 - |x|) at hp
  have ab : |x| < 1 := by rcases lt_max_iff.mp hp with h | h <;> linarith
  obtain ⟨xl,xr⟩ := abs_lt.mp ab
  change min (tent x) 0 ≤ y at hlo
  change y ≤ max (tent x) 0 at hhi
  rw [min_eq_right h0] at hlo
  rw [max_eq_left h0] at hhi
  let D := convexHull ℝ {((-1,0) : ℝ × ℝ), (0,1), (1,0)}
  have a : ((-1,0) : ℝ × ℝ) ∈ D := subset_convexHull _ _ (by simp)
  have b : ((0,1) : ℝ × ℝ) ∈ D := subset_convexHull _ _ (by simp)
  have c : ((1,0) : ℝ × ℝ) ∈ D := subset_convexHull _ _ (by simp)
  have cv : Convex ℝ D := convex_convexHull ..
  have inI : x ∈ Icc (-1:ℝ) 1 := ⟨xl.le,xr.le⟩
  have low : (x,(0:ℝ)) ∈ D := cv.segment_subset a c
    (tent_edges.2 ▸ mem_image_of_mem (fun t : ℝ => (t,(0:ℝ))) inI)
  have top : (x,tent x) ∈ D := (union_subset (cv.segment_subset a b) (cv.segment_subset b c))
    (tent_edges.1 ▸ mem_image_of_mem (fun t => (t,tent t)) inI)
  let vertical := (AffineMap.const ℝ ℝ x).prod (AffineMap.id ℝ ℝ)
  have v : (x,y) ∈ segment ℝ (x,(0:ℝ)) (x,tent x) :=
    image_segment ℝ vertical 0 (tent x) ▸ mem_image_of_mem vertical
      ((segment_eq_Icc h0).symm ▸ (⟨hlo,hhi⟩ : y ∈ Icc 0 (tent x)))
  rcases clear ⟨hmem, cv.segment_subset low top v⟩ with e | e
  · exact xl.ne' (congrArg Prod.fst e)
  · exact xr.ne (congrArg Prod.fst (mem_singleton_iff.mp e))

private theorem triangle_coordinates (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    ∃ e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] ℝ × ℝ,
      e (T.points 0) = (-1,0) ∧ e (T.points 1) = (0,1) ∧ e (T.points 2) = (1,0) := by
  let b : AffineBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    ⟨T.points, T.independent, T.span_eq_top (by simp)⟩
  let A := ((b.coord 2) - b.coord 0).prod (b.coord 1)
  have bij : Function.Bijective A := by
    constructor
    · intro v w he
      have e := congrArg Prod.fst he
      have d := congrArg Prod.snd he
      change b.coord 2 v - b.coord 0 v = b.coord 2 w - b.coord 0 w at e
      change b.coord 1 v = b.coord 1 w at d
      have s := b.sum_coord_apply_eq_one v
      have t := b.sum_coord_apply_eq_one w
      rw [Fin.sum_univ_three] at s t
      apply b.ext_elem
      intro i
      fin_cases i <;> dsimp <;> linarith
    · rintro ⟨x,y⟩
      let w : Fin 3 → ℝ := ![(1-y-x)/2, y, (1-y+x)/2]
      have one : Finset.univ.sum w = 1 := by simp [w, Fin.sum_univ_three]; ring
      let p := Finset.univ.affineCombination ℝ b w
      have co (i : Fin 3) : b.coord i p = w i :=
        b.coord_apply_combination_of_mem (Finset.mem_univ _) one
      refine ⟨p, Prod.ext ?_ ?_⟩
      · change b.coord 2 p - b.coord 0 p = x
        rw [co, co]
        change (1-y+x)/2 - (1-y-x)/2 = x
        ring
      · exact co 1
  refine ⟨AffineEquiv.ofBijective bij, ?_, ?_, ?_⟩
  · change (b.coord 2 (b 0) - b.coord 0 (b 0), b.coord 1 (b 0)) = _
    norm_num [b.coord_apply]
    decide
  · change (b.coord 2 (b 1) - b.coord 0 (b 1), b.coord 1 (b 1)) = _
    norm_num [b.coord_apply]
    decide
  · change (b.coord 2 (b 2) - b.coord 0 (b 2), b.coord 1 (b 2)) = _
    norm_num [b.coord_apply]
    decide

/-- Straighten the two sides of an empty triangular ear to its base by a
homeomorphism of the entire Euclidean plane, fixing the closed remainder.
The vertices are those of any nondegenerate triangle in the plane. -/
theorem remove_triangle_ear (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (F : Set (EuclideanSpace ℝ (Fin 2))) (hF : IsClosed F)
    (clear : F ∩ convexHull ℝ {T.points 0, T.points 1, T.points 2} ⊆ {T.points 0, T.points 2}) :
    ∃ H : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2),
      (∀ z ∈ F, H z = z) ∧
      H '' (F ∪ (segment ℝ (T.points 0) (T.points 1) ∪ segment ℝ (T.points 1) (T.points 2))) =
        F ∪ segment ℝ (T.points 0) (T.points 2) := by
  obtain ⟨e,ha,hb,hc⟩ := triangle_coordinates T
  let E := e.toHomeomorphOfFiniteDimensional
  have hull := e.toAffineMap.image_convexHull {T.points 0, T.points 1, T.points 2}
  change E '' convexHull ℝ _ = convexHull ℝ (E '' _) at hull
  simp only [image_insert_eq, image_singleton, show E (T.points 0) = _ from ha,
    show E (T.points 1) = _ from hb, show E (T.points 2) = _ from hc] at hull
  obtain ⟨P, fixed, img⟩ := remove_standard_ear (E '' F) (E.isClosedMap F hF) (by
    rintro z ⟨⟨w,hw,rfl⟩,hz⟩
    rw [← hull, E.injective.mem_set_image] at hz
    rcases clear ⟨hw,hz⟩ with h | h
    · exact Or.inl ((congrArg E h).trans ha)
    · exact Or.inr ((congrArg E (mem_singleton_iff.mp h)).trans hc))
  have ab : E '' segment ℝ (T.points 0) (T.points 1) = segment ℝ (-1,0) (0,1) := by
    change e.toAffineMap '' _ = _
    rw [image_segment]; change segment ℝ (e _) (e _) = _; rw [ha,hb]
  have bc : E '' segment ℝ (T.points 1) (T.points 2) = segment ℝ (0,1) (1,0) := by
    change e.toAffineMap '' _ = _
    rw [image_segment]; change segment ℝ (e _) (e _) = _; rw [hb,hc]
  have ac : E '' segment ℝ (T.points 0) (T.points 2) = segment ℝ (-1,0) (1,0) := by
    change e.toAffineMap '' _ = _
    rw [image_segment]; change segment ℝ (e _) (e _) = _; rw [ha,hc]
  refine ⟨E.trans (P.trans E.symm), ?_, ?_⟩
  · intro z hz
    change E.symm (P (E z)) = z
    rw [fixed _ (mem_image_of_mem E hz), E.symm_apply_apply]
  · change (E.symm ∘ P ∘ E) '' _ = _
    rw [Set.image_comp, Set.image_comp, Set.image_union E, Set.image_union E, ab, bc, img,
      ← ac, ← Set.image_union]
    exact E.toEquiv.symm_image_image _

end TriangleMoves

section EarDecomposition

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem straighten_triangle (T : Affine.Triangle ℝ Plane) :
    ∃ H : Plane ≃ₜ Plane, H '' sphere 0 1 = segment ℝ (T.points 0) (T.points 2) ∪
      (segment ℝ (T.points 0) (T.points 1) ∪ segment ℝ (T.points 1) (T.points 2)) := by
  obtain ⟨e,ha,hb,hc⟩ := triangle_coordinates T
  let E := e.toHomeomorphOfFiniteDimensional
  let u : C(Icc (-1:ℝ) 1, ℝ) := ⟨fun t => tent t.val, tent.continuous.comp continuous_subtype_val⟩
  apply plane_straightening_of_graphs E 0 u (fun _ => le_max_left ..)
  · intro t
    change 0 = max 0 (1 - |t.val|) ↔ _
    constructor
    · intro e
      have big : 1 ≤ |t.val| := by linarith only [e, le_max_right 0 (1 - |t.val|)]
      rcases le_total t.val 0 with hn | hp
      · rw [abs_of_nonpos hn] at big
        exact Or.inl (by linarith [t.property.1])
      · rw [abs_of_nonneg hp] at big
        exact Or.inr (le_antisymm t.property.2 big)
    · rintro (h | h) <;> simp [h]
  · change e.toAffineMap '' _ = _
    simp only [Set.image_union, image_segment]
    change segment ℝ (e _) (e _) ∪ (segment ℝ (e _) (e _) ∪ segment ℝ (e _) (e _)) = _
    rw [ha,hb,hc,tent_edges.1,tent_edges.2]
    change ((fun x : ℝ => (x,(0:ℝ))) '' _ ∪ (fun x => (x,tent x)) '' _) =
      (range _ ∪ range _)
    exact congrArg₂ (· ∪ ·) (Set.range_restrict _ _).symm (Set.range_restrict _ _).symm

/-- A finite polygonal trace equipped with a sequence of empty triangular
ears. At each step the closed remainder may meet the ear only at its base
endpoints. -/
inductive EarDecomposition : Set Plane → Prop where
  | triangle (T : Affine.Triangle ℝ Plane) :
      EarDecomposition (segment ℝ (T.points 0) (T.points 2) ∪
        (segment ℝ (T.points 0) (T.points 1) ∪ segment ℝ (T.points 1) (T.points 2)))
  | attach (T : Affine.Triangle ℝ Plane) (F : Set Plane) (hF : IsClosed F)
      (clear : F ∩ convexHull ℝ {T.points 0, T.points 1, T.points 2} ⊆ {T.points 0, T.points 2})
      (previous : EarDecomposition (F ∪ segment ℝ (T.points 0) (T.points 2))) :
      EarDecomposition (F ∪ (segment ℝ (T.points 0) (T.points 1) ∪ segment ℝ (T.points 1) (T.points 2)))

/-- A finite ear decomposition gives the exact setwise homeomorphism needed
by the projected-circle version of the sphere theorem. -/
theorem plane_straightening_of_ear_decomposition {K : Set Plane} (ears : EarDecomposition K) :
    ∃ H : Plane ≃ₜ Plane, H '' sphere 0 1 = K := by
  induction ears with
  | triangle T => exact straighten_triangle T
  | attach T F hF clear previous ih =>
    obtain ⟨P, _, hP⟩ := remove_triangle_ear T F hF clear
    obtain ⟨H, hH⟩ := ih
    refine ⟨H.trans P.symm, ?_⟩
    change (P.symm ∘ H) '' _ = _
    rw [Set.image_comp, hH, ← hP]
    exact P.toEquiv.symm_image_image _

/-- Extend any specified circle parametrization of such a polygon. -/
theorem extend_boundary_of_ear_decomposition {K : Set Plane} (ears : EarDecomposition K)
    (b : ↥(sphere (0 : Plane) 1) ≃ₜ ↥K) :
    ∃ H : Plane ≃ₜ Plane, ∀ x : ↥(sphere (0 : Plane) 1), H x.val = (b x).val := by
  obtain ⟨T,hT⟩ := plane_straightening_of_ear_decomposition ears
  exact extend_prescribed_sphere_map T hT b

end EarDecomposition

end
end GraphFormalization.Whitney.FaceOrbit.FaceRealization

end

/-! ## Limits of matched closed covers -/

section

/-!
Nested closed source and target cells have matching labels. As their diameters
tend to zero, corresponding nested cells determine a unique image point and a
unique preimage.
-/

namespace GraphFormalization.Whitney.FaceOrbit.FaceRealization

open Set

/-- Geometric data at all levels. A level may have different numbers of cells
from its neighbours, and a boundary point may belong to several cells. -/
structure MatchedCellRefinement (X Y : Type*) [MetricSpace X] [MetricSpace Y] where
  count : ℕ → ℕ
  source : (n : ℕ) → Fin (count n) → Set X
  target : (n : ℕ) → Fin (count n) → Set Y
  source_closed : ∀ n i, IsClosed (source n i)
  target_closed : ∀ n i, IsClosed (target n i)
  source_cover : ∀ n x, ∃ i, x ∈ source n i
  target_cover : ∀ n y, ∃ i, y ∈ target n i
  overlap : ∀ n i j, (source n i ∩ source n j).Nonempty ↔ (target n i ∩ target n j).Nonempty
  refine_cell : ∀ n i, ∃ j, source (n + 1) i ⊆ source n j ∧ target (n + 1) i ⊆ target n j
  source_mesh : ∀ ε > (0 : ℝ), ∃ n, ∀ i, ∀ x ∈ source n i, ∀ y ∈ source n i, dist x y < ε
  target_mesh : ∀ ε > (0 : ℝ), ∃ n, ∀ i, ∀ x ∈ target n i, ∀ y ∈ target n i, dist x y < ε

namespace MatchedCellRefinement

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] (D : MatchedCellRefinement X Y)

/-- All pairs of points that could correspond at level `n`. -/
def pairs (n : ℕ) : Set (X × Y) := ⋃ i, D.source n i ×ˢ D.target n i

private theorem level_closed (n : ℕ) : IsClosed (D.pairs n) :=
  isClosed_iUnion_of_finite fun i => (D.source_closed n i).prod (D.target_closed n i)

private theorem level_nested (n : ℕ) : D.pairs (n + 1) ⊆ D.pairs n := by
  intro p hp
  obtain ⟨i, hi⟩ := mem_iUnion.mp hp
  obtain ⟨j, hs, ht⟩ := D.refine_cell n i
  exact mem_iUnion.mpr ⟨j, hs hi.1, ht hi.2⟩

private theorem single_target {x : X} {y z : Y}
    (hy : ∀ n, (x, y) ∈ D.pairs n) (hz : ∀ n, (x, z) ∈ D.pairs n) : y = z := by
  apply eq_of_forall_dist_le
  intro ε hε
  obtain ⟨n, h⟩ := D.target_mesh (ε / 2) (half_pos hε)
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hy n)
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hz n)
  obtain ⟨w, wi, wj⟩ := (D.overlap n i j).mp ⟨x, hi.1, hj.1⟩
  exact (dist_triangle y w z).trans ((add_le_add (h i y hi.2 w wi).le
    (h j w wj z hj.2).le).trans_eq (add_halves ε))

private theorem single_source {y : Y} {x z : X}
    (hx : ∀ n, (x, y) ∈ D.pairs n) (hz : ∀ n, (z, y) ∈ D.pairs n) : x = z := by
  apply eq_of_forall_dist_le
  intro ε hε
  obtain ⟨n, h⟩ := D.source_mesh (ε / 2) (half_pos hε)
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hx n)
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hz n)
  obtain ⟨w, wi, wj⟩ := (D.overlap n i j).mpr ⟨y, hi.2, hj.2⟩
  exact (dist_triangle x w z).trans ((add_le_add (h i x hi.1 w wi).le
    (h j w wj z hj.1).le).trans_eq (add_halves ε))

private theorem full_fiber {A : Type*} [TopologicalSpace A] [CompactSpace A]
    (f : A → X × Y) (hf : Continuous f) (hn : ∀ n, (f ⁻¹' D.pairs n).Nonempty) :
    ∃ a, ∀ n, f a ∈ D.pairs n := by
  have hc (n) := (D.level_closed n).preimage hf
  obtain ⟨a, ha⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => f ⁻¹' D.pairs n) (fun n => preimage_mono (D.level_nested n))
    hn (hc 0).isCompact hc
  exact ⟨a, fun n => (mem_iInter.mp ha n : a ∈ f ⁻¹' D.pairs n)⟩

variable [CompactSpace X] [CompactSpace Y]

/-- The graph of the homeomorphism consists exactly of pairs retained at every stage. -/
theorem exists_homeomorph :
    ∃ H : X ≃ₜ Y, ∀ x y, H x = y ↔ ∀ n, (x, y) ∈ D.pairs n := by
  let G := ⋂ n, D.pairs n
  haveI : CompactSpace ↥G := isCompact_iff_compactSpace.mp
    ((isClosed_iInter D.level_closed).isCompact)
  let L (p : ↥G) := p.val.1
  let R (p : ↥G) := p.val.2
  have hl : Function.Bijective L := by
    constructor
    · intro p q h
      apply Subtype.ext
      change p.val.1 = q.val.1 at h
      apply Prod.ext h
      exact D.single_target (mem_iInter.mp p.property)
        (fun n => by rw [h]; exact mem_iInter.mp q.property n)
    · intro x
      obtain ⟨y, hy⟩ := D.full_fiber (fun y : Y => (x, y))
        (continuous_const.prodMk continuous_id) (fun n => by
          obtain ⟨i, hi⟩ := D.source_cover n x
          obtain ⟨w, hw, _⟩ := (D.overlap n i i).mp ⟨x, hi, hi⟩
          exact ⟨w, mem_iUnion.mpr ⟨i, hi, hw⟩⟩)
      exact ⟨⟨(x, y), mem_iInter.mpr hy⟩, rfl⟩
  have hr : Function.Bijective R := by
    constructor
    · intro p q h
      apply Subtype.ext
      change p.val.2 = q.val.2 at h
      refine Prod.ext ?_ h
      exact D.single_source (mem_iInter.mp p.property)
        (fun n => by rw [h]; exact mem_iInter.mp q.property n)
    · intro y
      obtain ⟨x, hx⟩ := D.full_fiber (fun x : X => (x, y))
        (continuous_id.prodMk continuous_const) (fun n => by
          obtain ⟨i, hi⟩ := D.target_cover n y
          obtain ⟨w, hw, _⟩ := (D.overlap n i i).mpr ⟨y, hi, hi⟩
          exact ⟨w, mem_iUnion.mpr ⟨i, hw, hi⟩⟩)
      exact ⟨⟨(x, y), mem_iInter.mpr hx⟩, rfl⟩
  let l := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective L hl)
    (continuous_fst.comp continuous_subtype_val)
  let r := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective R hr)
    (continuous_snd.comp continuous_subtype_val)
  refine ⟨l.symm.trans r, ?_⟩
  intro x y
  constructor
  · intro he
    have hp := mem_iInter.mp (l.symm x).property
    have hx : (l.symm x).val.1 = x := l.apply_symm_apply x
    have hy : (l.symm x).val.2 = y := he
    intro n
    rw [← hx, ← hy]
    exact hp n
  · intro h
    let p : ↥G := ⟨(x, y), mem_iInter.mpr h⟩
    change r (l.symm (l p)) = r p
    rw [l.symm_apply_apply]

/-- It suffices to retain prescribed pairs on a dense set of boundary parameters. -/
theorem exists_homeomorph_on_dense_marks {B : Type*} [TopologicalSpace B]
    {a : B → X} {b : B → Y} (ha : Continuous a) (hb : Continuous b)
    {marks : Set B} (hd : Dense marks)
    (retained : ∀ u ∈ marks, ∀ n, (a u, b u) ∈ D.pairs n) :
    ∃ H : X ≃ₜ Y, ∀ u, H (a u) = b u := by
  obtain ⟨H, hH⟩ := D.exists_homeomorph
  have he : EqOn (H ∘ a) b marks := fun u hu => (hH _ _).mpr (retained u hu)
  exact ⟨H, fun u => he.closure (H.continuous.comp ha) hb (hd u)⟩

end MatchedCellRefinement

section Ambient

variable {Z : Type*} [MetricSpace Z] {K : Set Z}

private theorem continuous_extend_by_identity (e : ↥K ≃ₜ ↥K) (hc : IsClosed K)
    (fixes : ∀ x : K, x.val ∈ frontier K → e x = x) [DecidablePred (· ∈ K)] :
    Continuous (e.toEquiv.subtypeCongr (Equiv.refl {z : Z // z ∉ K})) := by
  let F := e.toEquiv.subtypeCongr (Equiv.refl {z : Z // z ∉ K})
  have inside : ContinuousOn F K := continuousOn_iff_continuous_restrict.mpr (by
    apply (continuous_subtype_val.comp e.continuous).congr
    intro x
    exact (Equiv.Perm.subtypeCongr.left_apply_subtype _ _ x).symm)
  have outside : EqOn F id (closure Kᶜ) := by
    intro x hx
    by_cases hm : x ∈ K
    · have hf : x ∈ frontier K := by
        rw [frontier_eq_closure_inter_closure]
        exact ⟨subset_closure hm, hx⟩
      exact (Equiv.Perm.subtypeCongr.left_apply _ _ hm).trans
        (congrArg Subtype.val (fixes ⟨x, hm⟩ hf))
    · exact Equiv.Perm.subtypeCongr.right_apply _ _ hm
  have cover : K ∪ closure Kᶜ = univ := eq_univ_of_forall fun x =>
    (Classical.em (x ∈ K)).elim Or.inl (fun h => Or.inr (subset_closure h))
  exact continuousOn_univ.mp (cover ▸ inside.union_of_isClosed
    (continuousOn_id.congr outside) hc isClosed_closure)

/-- Extend a homeomorphism of a closed region that fixes its frontier by the
identity outside. No regularity of that frontier is assumed. -/
private theorem extend_by_identity (e : ↥K ≃ₜ ↥K) (hc : IsClosed K)
    (fixes : ∀ x : K, x.val ∈ frontier K → e x = x) :
    ∃ H : Z ≃ₜ Z, (∀ x : K, H x.val = (e x).val) ∧ ∀ z ∉ K, H z = z := by
  classical
  let E := e.toEquiv.subtypeCongr (Equiv.refl {z : Z // z ∉ K})
  have inv : ∀ x : K, x.val ∈ frontier K → e.symm x = x := fun x hx =>
    e.injective ((e.apply_symm_apply x).trans (fixes x hx).symm)
  let H : Z ≃ₜ Z := { E with
    continuous_toFun := continuous_extend_by_identity e hc fixes
    continuous_invFun := by
      change Continuous E.symm
      simpa only [E, Equiv.Perm.subtypeCongr.symm, Equiv.refl_symm] using
        continuous_extend_by_identity e.symm hc inv }
  exact ⟨H, fun x => Equiv.Perm.subtypeCongr.left_apply_subtype _ _ x,
    fun _ hx => Equiv.Perm.subtypeCongr.right_apply _ _ hx⟩

/-- Apply the limit inside a compact region and extend it to the ambient space.
In the plane, `K` may be a closed disk containing the standard and projected curves.
Dense marked pairs prescribe the curve map; diagonal pairs fix the outer rim. -/
theorem MatchedCellRefinement.exists_ambient_homeomorph
    (hK : IsCompact K) (D : MatchedCellRefinement ↥K ↥K)
    {B : Type*} [TopologicalSpace B] {a b : B → ↥K}
    (ha : Continuous a) (hb : Continuous b) {marks : Set B} (hd : Dense marks)
    (retained : ∀ u ∈ marks, ∀ n, (a u, b u) ∈ D.pairs n)
    (outer : ∀ x : K, x.val ∈ frontier K → ∀ n, (x, x) ∈ D.pairs n) :
    ∃ H : Z ≃ₜ Z, (∀ u, H (a u).val = (b u).val) ∧ ∀ z ∉ K, H z = z := by
  letI : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
  obtain ⟨e, he⟩ := D.exists_homeomorph
  have hm : EqOn (e ∘ a) b marks := fun u hu => (he _ _).mpr (retained u hu)
  obtain ⟨H, hH, hfix⟩ := extend_by_identity e hK.isClosed
    (fun x hx => (he _ _).mpr (outer x hx))
  exact ⟨H, fun u => (hH _).trans (congrArg Subtype.val
    (hm.closure (e.continuous.comp ha) hb (hd u))), hfix⟩

end Ambient


section Dyadic

/-- Closed parameter subinterval for the `i`-th of `2^n` curve pieces. -/
def dyadicParameterCell (n : ℕ) (i : Fin (2 ^ n)) : Set unitInterval :=
  {u | (i.val : ℝ) ≤ 2 ^ n * u.val ∧ 2 ^ n * u.val ≤ i.val + 1}

private theorem closed_dyadic (n : ℕ) (i : Fin (2 ^ n)) : IsClosed (dyadicParameterCell n i) :=
  (isClosed_le continuous_const (continuous_const.mul continuous_subtype_val)).inter
    (isClosed_le (continuous_const.mul continuous_subtype_val) continuous_const)

private theorem cover_dyadic (n : ℕ) (u : unitInterval) : ∃ i, u ∈ dyadicParameterCell n i := by
  induction n with
  | zero =>
    refine ⟨0, ?_⟩
    simpa [dyadicParameterCell] using And.intro u.property.1 u.property.2
  | succ n ih =>
    obtain ⟨i, hlow, hhigh⟩ := ih
    have hi := i.isLt
    by_cases h : (2 : ℝ) ^ (n + 1) * u.val ≤ 2 * i.val + 1
    · refine ⟨⟨2 * i.val, by rw [pow_succ]; omega⟩, ?_⟩
      change ((2 * i.val : ℕ) : ℝ) ≤ _ ∧ _ ≤ ((2 * i.val : ℕ) : ℝ) + 1
      push_cast
      exact ⟨by rw [pow_succ]; linarith, h⟩
    · refine ⟨⟨2 * i.val + 1, by rw [pow_succ]; omega⟩, ?_⟩
      change ((2 * i.val + 1 : ℕ) : ℝ) ≤ _ ∧ _ ≤ ((2 * i.val + 1 : ℕ) : ℝ) + 1
      push_cast
      exact ⟨le_of_not_ge h, by rw [pow_succ]; linarith⟩

private theorem parent_dyadic (n : ℕ) (i : Fin (2 ^ (n + 1))) :
    ∃ j, dyadicParameterCell (n + 1) i ⊆ dyadicParameterCell n j := by
  have hi : i.val < 2 ^ n * 2 := i.isLt.trans_eq (pow_succ 2 n)
  let j : Fin (2 ^ n) := ⟨i.val / 2, by omega⟩
  refine ⟨j, ?_⟩
  rintro u ⟨h₁, h₂⟩
  have hl : 2 * j.val ≤ i.val := by dsimp [j]; omega
  have hr : i.val + 1 ≤ 2 * (j.val + 1) := by dsimp [j]; omega
  have hl' : (2 : ℝ) * j.val ≤ i.val := by exact_mod_cast hl
  have hr' : (i.val : ℝ) + 1 ≤ 2 * (j.val + 1) := by exact_mod_cast hr
  change (j.val : ℝ) ≤ (2 : ℝ)^n * u.val ∧ (2 : ℝ)^n * u.val ≤ (j.val : ℝ) + 1
  rw [pow_succ (2 : ℝ) n] at h₁ h₂
  constructor <;> linarith

private theorem mesh_dyadic_image {M : Type*} [MetricSpace M]
    (f : unitInterval → M) (hf : Continuous f) :
    ∀ ε > (0 : ℝ), ∃ n, ∀ i, ∀ x ∈ f '' dyadicParameterCell n i,
      ∀ y ∈ f '' dyadicParameterCell n i, dist x y < ε := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hf) ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  have hN : (n : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast n.lt_two_pow_self
  have hstep := (one_div_le_one_div_of_le (by positivity) hN).trans_lt hn
  refine ⟨n, ?_⟩
  rintro i _ ⟨u, ⟨hu₁, hu₂⟩, rfl⟩ _ ⟨v, ⟨hv₁, hv₂⟩, rfl⟩
  apply h
  apply lt_of_le_of_lt _ hstep
  change |u.val - v.val| ≤ 1 / (2 : ℝ) ^ n
  rw [abs_le]
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  constructor
  · rw [neg_le, le_div_iff₀ hp]; linarith
  · rw [le_div_iff₀ hp]; linarith

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- An actual boundary refinement from a parametrized curve. The source cells
are the images of the dyadic subintervals and the target cells use the same
parameters. This construction covers the boundary spaces only. -/
def dyadicBoundaryRefinement (f : unitInterval → X) (hf : Continuous f)
    (hs : Function.Surjective f) (b : X ≃ₜ Y) : MatchedCellRefinement X Y where
  count n := 2 ^ n
  source n i := f '' dyadicParameterCell n i
  target n i := (b ∘ f) '' dyadicParameterCell n i
  source_closed n i := ((closed_dyadic n i).isCompact.image hf).isClosed
  target_closed n i := ((closed_dyadic n i).isCompact.image (b.continuous.comp hf)).isClosed
  source_cover n x := by
    obtain ⟨u, rfl⟩ := hs x
    obtain ⟨i, hi⟩ := cover_dyadic n u
    exact ⟨i, u, hi, rfl⟩
  target_cover n y := by
    obtain ⟨u, rfl⟩ := (b.surjective.comp hs) y
    obtain ⟨i, hi⟩ := cover_dyadic n u
    exact ⟨i, u, hi, rfl⟩
  overlap n i j := by
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, v, hv, he⟩
      exact ⟨b (f u), ⟨u, hu, rfl⟩, v, hv, congrArg b he⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, v, hv, he⟩
      exact ⟨f u, ⟨u, hu, rfl⟩, v, hv, b.injective he⟩
  refine_cell n i := by
    obtain ⟨j, hj⟩ := parent_dyadic n i
    exact ⟨j, image_mono hj, image_mono hj⟩
  source_mesh := mesh_dyadic_image f hf
  target_mesh := mesh_dyadic_image (b ∘ f) (b.continuous.comp hf)

theorem dyadicBoundaryRefinement_retains (f : unitInterval → X) (hf : Continuous f)
    (hs : Function.Surjective f) (b : X ≃ₜ Y) (x : X) (n : ℕ) :
    (x, b x) ∈ (dyadicBoundaryRefinement f hf hs b).pairs n := by
  obtain ⟨u, rfl⟩ := hs x
  obtain ⟨i, hi⟩ := cover_dyadic n u
  exact mem_iUnion.mpr ⟨i, ⟨u, hi, rfl⟩, u, hi, rfl⟩

/-- In the ambient metric space all disjoint pairs at a fixed boundary level
remain disjoint after thickening by one common positive radius. -/
theorem dyadic_image_separation {M : Type*} [MetricSpace M]
    (f : unitInterval → M) (hf : Continuous f) (n : ℕ) :
    ∃ δ > (0 : ℝ), ∀ i j : Fin (2 ^ n),
      Disjoint (Metric.cthickening δ (f '' dyadicParameterCell n i))
        (Metric.cthickening δ (f '' dyadicParameterCell n j)) ↔
      Disjoint (f '' dyadicParameterCell n i) (f '' dyadicParameterCell n j) := by
  classical
  let C (i : Fin (2 ^ n)) := f '' dyadicParameterCell n i
  have hc (i) : IsCompact (C i) := (closed_dyadic n i).isCompact.image hf
  have radii (p : Fin (2 ^ n) × Fin (2 ^ n)) : ∃ r > (0 : ℝ), Disjoint (C p.1) (C p.2) →
      Disjoint (Metric.cthickening r (C p.1)) (Metric.cthickening r (C p.2)) := by
    by_cases hd : Disjoint (C p.1) (C p.2)
    · obtain ⟨r, hr, hs⟩ := hd.exists_cthickenings (hc _) (hc _).isClosed
      exact ⟨r, hr, fun _ => hs⟩
    · exact ⟨1, zero_lt_one, fun h => (hd h).elim⟩
  let r (p) := Classical.choose (radii p)
  have spec (p) := Classical.choose_spec (radii p)
  obtain ⟨p, _, hp⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
  refine ⟨r p, (spec p).1, ?_⟩
  intro i j
  constructor
  · intro h
    exact h.mono (Metric.self_subset_cthickening _) (Metric.self_subset_cthickening _)
  · intro h
    have hle := hp (i, j) (Finset.mem_univ _)
    exact ((spec (i, j)).2 h).mono (Metric.cthickening_mono hle _) (Metric.cthickening_mono hle _)


/-- A closed ambient neighbourhood of one parametrized curve segment. -/
def dyadicCurveTube {M : Type*} [MetricSpace M] (f : unitInterval → M)
    (n : ℕ) (r : ℝ) (i : Fin (2 ^ n)) : Set M :=
  Metric.cthickening r (f '' dyadicParameterCell n i)

/-- Construct strictly nested closed neighbourhoods of the actual curve.
At each level they preserve all pairwise disjointness relations, and their
unions shrink to the curve itself. The neighbourhoods need not be disks. -/
theorem exists_nested_curve_tubes {M : Type*} [MetricSpace M]
    (f : unitInterval → M) (hf : Continuous f) :
    ∃ r : ℕ → ℝ, (∀ n, 0 < r n ∧ r n ≤ 1 / ((n : ℝ) + 1)) ∧
      (∀ n i j, Disjoint (dyadicCurveTube f n (r n) i) (dyadicCurveTube f n (r n) j) ↔
        Disjoint (f '' dyadicParameterCell n i) (f '' dyadicParameterCell n j)) ∧
      (∀ n i, ∃ j, dyadicCurveTube f (n + 1) (r (n + 1)) i ⊆
        interior (dyadicCurveTube f n (r n) j)) ∧
      (⋂ n, ⋃ i, dyadicCurveTube f n (r n) i) = range f := by
  classical
  let sep (n) := Classical.choose (dyadic_image_separation f hf n)
  have spec (n) := Classical.choose_spec (dyadic_image_separation f hf n)
  let r : ℕ → ℝ := Nat.rec (min (sep 0) 1)
    (fun n prev => min (prev / 2) (min (sep (n+1)) (1 / (((n+1 : ℕ) : ℝ) + 1))))
  have bounds (n) : 0 < r n ∧ r n ≤ 1 / ((n : ℝ) + 1) ∧ r n ≤ sep n := by
    induction n with
    | zero =>
      change 0 < min (sep 0) 1 ∧ _ ∧ _
      exact ⟨lt_min (spec 0).1 zero_lt_one, by simp [r],
        min_le_left _ _⟩
    | succ n ih =>
      exact ⟨lt_min (half_pos ih.1) (lt_min (spec _).1 (by positivity)),
        (min_le_right _ _).trans (min_le_right _ _), (min_le_right _ _).trans (min_le_left _ _)⟩
  refine ⟨r, fun n => ⟨(bounds n).1, (bounds n).2.1⟩, ?_, ?_, ?_⟩
  · intro n i j
    constructor
    · intro h
      exact h.mono (Metric.self_subset_cthickening _) (Metric.self_subset_cthickening _)
    · intro h
      exact (((spec n).2 i j).mpr h).mono (Metric.cthickening_mono (bounds n).2.2 _)
        (Metric.cthickening_mono (bounds n).2.2 _)
  · intro n i
    obtain ⟨j, hj⟩ := parent_dyadic n i
    have hlt : r (n+1) < r n := (min_le_left _ _).trans_lt (half_lt_self (bounds n).1)
    refine ⟨j, (Metric.cthickening_subset_of_subset _ (image_mono hj)).trans ?_⟩
    exact (Metric.cthickening_subset_thickening' (bounds n).1 hlt _).trans
      (Metric.thickening_subset_interior_cthickening _ _)
  · ext x
    constructor
    · intro hx
      by_contra hnot
      have sub : range f ⊆ ({x} : Set M)ᶜ := by
        intro y hy he
        exact hnot ((mem_singleton_iff.mp he) ▸ hy)
      obtain ⟨ε, hε, hsmall⟩ := (isCompact_range hf).exists_cthickening_subset_open
        isClosed_singleton.isOpen_compl sub
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨i, hi⟩ := mem_iUnion.mp (mem_iInter.mp hx n)
      have h1 := Metric.cthickening_subset_of_subset (r n)
        (image_subset_range f (dyadicParameterCell n i)) hi
      exact hsmall (Metric.cthickening_mono ((bounds n).2.1.trans hn.le) _ h1) rfl
    · rintro ⟨u, rfl⟩
      apply mem_iInter.mpr
      intro n
      obtain ⟨i, hi⟩ := cover_dyadic n u
      exact mem_iUnion.mpr ⟨i, Metric.self_subset_cthickening _ ⟨u, hi, rfl⟩⟩

/-- Refine the parametrized rim of a projected face with the prescribed point
correspondence. -/
theorem exists_refinement_on_circle_boundary (b : Circle ≃ₜ Y) :
    ∃ D : MatchedCellRefinement Circle Y,
      (∀ n, D.count n = 2 ^ n) ∧ ∀ x n, (x, b x) ∈ D.pairs n := by
  let e := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  let f (u : unitInterval) := e (u.val : AddCircle (1 : ℝ))
  have hf : Continuous f := e.continuous.comp
    ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_subtype_val)
  have hs : Function.Surjective f := by
    intro y
    have hI : ((↑) : ℝ → AddCircle (1 : ℝ)) '' Icc 0 1 = univ := by
      simpa using AddCircle.coe_image_Icc_eq (1 : ℝ) 0
    obtain ⟨u, hu, he⟩ := (Set.ext_iff.mp hI (e.symm y)).mpr (mem_univ _)
    exact ⟨⟨u, hu⟩, (congrArg e he).trans (e.apply_symm_apply _)⟩
  exact ⟨dyadicBoundaryRefinement f hf hs b, fun _ => rfl,
    dyadicBoundaryRefinement_retains f hf hs b⟩

end Dyadic

end GraphFormalization.Whitney.FaceOrbit.FaceRealization

end

/-! ## Planar arcs and extension of boundary maps -/

section

namespace GraphFormalization.Whitney.FaceOrbit.FaceRealization

open Set Function
open scoped unitInterval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Parametrized polygonal paths are built by finitely many straight segments,
concatenations and affine restrictions of the parameter interval. -/
inductive IsPolygonalPath : (unitInterval → E) → Prop where
  | segment (a b : E) : IsPolygonalPath (Path.segment a b)
  | join {a b c : E} {p : Path a b} {q : Path b c} :
      IsPolygonalPath p → IsPolygonalPath q → IsPolygonalPath (p.trans q)
  | part {a b : E} {p : Path a b} : IsPolygonalPath p →
      ∀ u v : unitInterval, IsPolygonalPath (p.subpath u v)

private theorem segment_inj {a b : E} (h : a ≠ b) :
    Injective (Path.segment a b) := fun _ _ he =>
  Subtype.ext (AffineMap.lineMap_injective ℝ h he)

omit [NormedSpace ℝ E] in
private theorem part_inj {a b : E} {p : Path a b} (hp : Injective p)
    {u v : unitInterval} (h : u ≠ v) : Injective (p.subpath u v) := by
  intro r s hrs
  have he := congrArg Subtype.val (hp (show p (Icc.convexCombo u v r) =
    p (Icc.convexCombo u v s) from hrs))
  apply Subtype.ext
  apply AffineMap.lineMap_injective ℝ (show u.val ≠ v.val from fun k => h (Subtype.ext k))
  simpa only [AffineMap.lineMap_apply_module, smul_eq_mul] using he

omit [NormedSpace ℝ E] in
private theorem join_inj {a b c : E} {p : Path a b} {q : Path b c}
    (hp : Injective p) (hq : Injective q)
    (meet : ∀ s t, p s = q t → t = 0) : Injective (p.trans q) := by
  intro s t he
  rw [Path.trans_apply, Path.trans_apply] at he
  split_ifs at he with hs ht ht
  · have h := congrArg Subtype.val (hp he)
    apply Subtype.ext
    change 2 * s.val = 2 * t.val at h
    linarith
  · have h := congrArg Subtype.val (meet _ _ he)
    change 2 * t.val - 1 = 0 at h
    exfalso
    linarith
  · have h := congrArg Subtype.val (meet _ _ he.symm)
    change 2 * s.val - 1 = 0 at h
    exfalso
    linarith
  · have h := congrArg Subtype.val (hq he)
    apply Subtype.ext
    change 2 * s.val - 1 = 2 * t.val - 1 at h
    linarith

private def SimpleReach (U : Set E) (a b : E) : Prop :=
  a = b ∨ ∃ p : Path a b, IsPolygonalPath p ∧ Injective p ∧ range p ⊆ U

private theorem prepend_part {a b : E} {p : Path a b} (hpoly : IsPolygonalPath p)
    (hinj : Injective p) (s : unitInterval) (hs : s ≠ 0) :
    ∃ q : Path a (p s), IsPolygonalPath q ∧ Injective q ∧ range q ⊆ range p := by
  let q := (p.subpath 0 s).cast p.source.symm rfl
  refine ⟨q, hpoly.part 0 s, part_inj hinj (Ne.symm hs), ?_⟩
  change range (p.subpath 0 s) ⊆ range p
  rw [Path.range_subpath]
  exact image_subset_range _ _

/-- Cut the old path at the last contact on the new segment. The surviving
tail of the new segment meets the surviving old path only at the join. -/
private theorem reach_extend {U : Set E} {a y z : E} (h : SimpleReach U a y)
    (hseg : segment ℝ y z ⊆ U) : SimpleReach U a z := by
  by_cases haz : a = z
  · exact Or.inl haz
  by_cases hyz : y = z
  · simpa only [← hyz] using h
  rcases h with rfl | ⟨p, hpoly, hinj, hU⟩
  · exact Or.inr ⟨Path.segment a z, .segment _ _, segment_inj haz, by simpa only [Path.range_segment] using hseg⟩
  let l := Path.segment y z
  have linj : Injective l := segment_inj hyz
  have lU : range l ⊆ U := by simpa only [l, Path.range_segment] using hseg
  let contacts := l ⁻¹' range p
  have hc : IsCompact contacts := ((isCompact_range p.continuous).isClosed.preimage l.continuous).isCompact
  have hstart : (0 : unitInterval) ∈ contacts := ⟨1, p.target.trans l.source.symm⟩
  obtain ⟨t, hmem, hmax⟩ := hc.exists_isGreatest ⟨0, hstart⟩
  obtain ⟨s, hs⟩ := hmem
  by_cases ht : t = 1
  · have hsz : p s = z := hs.trans ((congrArg l ht).trans l.target)
    have hs0 : s ≠ 0 := fun e => haz (p.source.symm.trans ((congrArg p e.symm).trans hsz))
    obtain ⟨q, hq, hi, hu⟩ := prepend_part hpoly hinj s hs0
    exact Or.inr ⟨q.cast rfl hsz.symm, hq, hi, hu.trans hU⟩
  let tail := (l.subpath t 1).cast hs l.target.symm
  have htpoly : IsPolygonalPath tail := (IsPolygonalPath.segment y z).part t 1
  have hti : Injective tail := part_inj linj ht
  have htU : range tail ⊆ U := by
    change range (l.subpath t 1) ⊆ U
    rw [Path.range_subpath]
    exact (image_subset_range _ _).trans lU
  by_cases hs0 : s = 0
  · have has : a = p s := p.source.symm.trans (congrArg p hs0.symm)
    exact Or.inr ⟨tail.cast has rfl, htpoly, hti, htU⟩
  obtain ⟨q, hq, hqi, hsub⟩ := prepend_part hpoly hinj s hs0
  have joinOnly (u v : unitInterval) (he : q u = tail v) : v = 0 := by
    let k := Icc.convexCombo t 1 v
    have hcontact : k ∈ contacts := by
      change tail v ∈ range p
      rw [← he]
      exact hsub (mem_range_self u)
    have hle : t ≤ k := Icc.le_convexCombo (show t ≤ 1 from le_top) v
    have hk := le_antisymm (hmax hcontact) hle
    apply hti
    change l k = tail 0
    exact (congrArg l hk).trans (hs.symm.trans tail.source.symm)
  refine Or.inr ⟨q.trans tail, hq.join htpoly, join_inj hqi hti joinOnly, ?_⟩
  rw [Path.trans_range]
  exact union_subset (hsub.trans hU) htU

private theorem propagate_reach {U V A : Set E} (hU : IsOpen U) (uv : U ⊆ V)
    (hc : IsPreconnected A) (hAU : A ⊆ U) {a b z : E} (ha : a ∈ A) (hb : b ∈ A)
    (seed : SimpleReach V z a) : SimpleReach V z b := by
  let R := {x | x ∈ U ∧ SimpleReach V z x}
  have ballAt (x : E) (hx : x ∈ U) : ∃ r > 0, Metric.ball x r ⊆ U :=
    Metric.isOpen_iff.mp hU x hx
  have hr : IsOpen R := by
    apply Metric.isOpen_iff.mpr
    rintro x ⟨hx, hreach⟩
    obtain ⟨r, hr, hsub⟩ := ballAt x hx
    exact ⟨r, hr, fun y hy => ⟨hsub hy, reach_extend hreach
      (((convex_ball x r).segment_subset (Metric.mem_ball_self hr) hy).trans (hsub.trans uv))⟩⟩
  have hcompl : IsOpen (U \ R) := by
    apply Metric.isOpen_iff.mpr
    rintro x ⟨hx, hn⟩
    obtain ⟨r, hr, hsub⟩ := ballAt x hx
    refine ⟨r, hr, fun y hy => ⟨hsub hy, fun h => hn ⟨hx, reach_extend h.2 ?_⟩⟩⟩
    exact ((convex_ball x r).segment_subset hy (Metric.mem_ball_self hr)).trans (hsub.trans uv)
  have hd : Disjoint R (U \ R) := disjoint_left.mpr fun _ h hm => hm.2 h
  have cov : A ⊆ R ∪ (U \ R) := fun x hx =>
    (Classical.em (x ∈ R)).elim Or.inl (fun h => Or.inr ⟨hAU hx, h⟩)
  have hR := hc.subset_left_of_subset_union hr hcompl hd cov
    ⟨a, ha, hAU ha, seed⟩ hb
  exact hR.2

/-- Distinct points in a connected subset of an open set can be joined inside
the open set by an injectively parametrized polygonal path. -/
theorem exists_simple_polygonal_path_in_open {U A : Set E} (hU : IsOpen U)
    (hc : IsPreconnected A) (hAU : A ⊆ U) {a b : E} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    ∃ p : Path a b, IsPolygonalPath p ∧ Injective p ∧ range p ⊆ U :=
  (propagate_reach hU Subset.rfl hc hAU ha hb (Or.inl rfl)).resolve_left hab

omit [NormedSpace ℝ E] in
/-- A narrow open neighbourhood and two endpoint neighbourhoods. Every path
crossing the former from the first endpoint neighbourhood to the second
approximates the original arc in both directions as a set. -/
private theorem tracking_neighbourhood {a b : E} (p : Path a b) (hi : Injective p)
    {U : Set E} (hU : IsOpen U) (hsub : range p ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ W L R : Set E, IsOpen W ∧ range p ⊆ W ∧ W ⊆ U ∧
      IsOpen L ∧ a ∈ L ∧ IsOpen R ∧ b ∈ R ∧
      ∀ {x y : E} (q : Path x y), x ∈ L → y ∈ R → range q ⊆ W →
        (∀ t, ∃ s, dist (p t) (q s) < ε) ∧ (∀ s, ∃ t, dist (q s) (p t) < ε) := by
  let valMap : C(unitInterval, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨F, hF⟩ := valMap.exists_extension' (p.continuous.isClosedEmbedding hi)
  let g (x : E) := Set.projIcc 0 1 zero_le_one (F x)
  have hg : Continuous g := continuous_projIcc.comp F.continuous
  have fix (t : unitInterval) : g (p t) = t := by
    have he : F (p t) = t.val := congrFun hF t
    exact (congrArg (Set.projIcc 0 1 zero_le_one) he).trans (Set.projIcc_val _ t)
  have h0 : g a = 0 := p.source ▸ fix 0
  have h1 : g b = 1 := p.target ▸ fix 1
  obtain ⟨δ, hδ, hc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous p.continuous) (ε / 2) (half_pos hε)
  let W := U ∩ {z | dist z (p (g z)) < ε}
  let L := Metric.ball a (ε/2) ∩ {z | (g z).val < δ}
  let R := Metric.ball b (ε/2) ∩ {z | 1 - (g z).val < δ}
  have cv := continuous_subtype_val.comp hg
  refine ⟨W, L, R, hU.inter (isOpen_lt (continuous_id.dist (p.continuous.comp hg)) continuous_const),
    ?_, inter_subset_left, Metric.isOpen_ball.inter (isOpen_lt cv continuous_const), ?_,
    Metric.isOpen_ball.inter (isOpen_lt (continuous_const.sub cv) continuous_const), ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact ⟨hsub (mem_range_self t), by simpa [fix] using hε⟩
  · exact ⟨Metric.mem_ball_self (half_pos hε), by simpa [h0] using hδ⟩
  · exact ⟨Metric.mem_ball_self (half_pos hε), by simpa [h1] using hδ⟩
  · intro x y q hx hy hq
    constructor
    · intro t
      by_cases left : t ≤ g x
      · refine ⟨0, ?_⟩
        have ht : dist t (0 : unitInterval) < δ := by
          change |t.val - 0| < δ
          rw [sub_zero, abs_of_nonneg t.property.1]
          exact lt_of_le_of_lt left hx.2
        rw [q.source]
        exact (dist_triangle (p t) a x).trans_lt (by
          have hnear := hc ht
          rw [p.source] at hnear
          linarith [show dist a x < ε/2 by simpa only [dist_comm a x] using hx.1])
      by_cases right : g y ≤ t
      · refine ⟨1, ?_⟩
        have ht : dist t (1 : unitInterval) < δ := by
          change |t.val - 1| < δ
          rw [abs_of_nonpos (sub_nonpos.mpr t.property.2)]
          have hlim : 1 - (g y).val < δ := hy.2
          change (g y).val ≤ t.val at right
          linarith
        rw [q.target]
        exact (dist_triangle (p t) b y).trans_lt (by
          have hnear := hc ht
          rw [p.target] at hnear
          linarith [show dist b y < ε/2 by simpa only [dist_comm b y] using hy.1])
      have hmem : t ∈ Icc ((g ∘ q) 0) ((g ∘ q) 1) := by
        change g (q 0) ≤ t ∧ t ≤ g (q 1)
        rw [q.source, q.target]
        exact ⟨(lt_of_not_ge left).le, (lt_of_not_ge right).le⟩
      obtain ⟨s, he⟩ := intermediate_value_univ 0 1 (hg.comp q.continuous) hmem
      have hd := (hq (mem_range_self s)).2
      exact ⟨s, by rw [dist_comm, ← he]; exact hd⟩
    · exact fun s => ⟨g (q s), (hq (mem_range_self s)).2⟩

/-- Two-sided approximation of an embedded arc by a simple polygonal arc in a
prescribed open neighbourhood, fixing the two endpoints. -/
theorem exists_simple_polygonal_arc_approx {a b : E} (p : Path a b) (hi : Injective p)
    {U : Set E} (hU : IsOpen U) (hsub : range p ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : Path a b, IsPolygonalPath q ∧ Injective q ∧ range q ⊆ U ∧
      (∀ t, ∃ s, dist (p t) (q s) < ε) ∧ (∀ s, ∃ t, dist (q s) (p t) < ε) := by
  obtain ⟨W,L,R,hW,hpW,hWU,_,ha,_,hb,track⟩ := tracking_neighbourhood p hi hU hsub hε
  have hab : a ≠ b := fun h => zero_ne_one (hi (p.source.trans (h.trans p.target.symm)))
  obtain ⟨q, hpoly, hinj, hq⟩ := exists_simple_polygonal_path_in_open hW
    (isPreconnected_range p.continuous) hpW ⟨0, p.source⟩ ⟨1, p.target⟩ hab
  exact ⟨q, hpoly, hinj, hq.trans hWU, track q ha hb hq⟩

/-- Two simple polygonal bridges with common endpoints may meet repeatedly
near the endpoints. Keep one excursion from the first closed contact set to
the second, and close it by the corresponding subarc of the other bridge. -/
private theorem clip_two_bridges {a b : E} (p q : Path a b)
    (pp : IsPolygonalPath p) (pq : IsPolygonalPath q) (ip : Injective p) (iq : Injective q)
    {L R : Set E} (hL : IsClosed L) (hR : IsClosed R) (dis : Disjoint L R)
    (ha : a ∈ L) (hb : b ∈ R) (meet : range p ∩ range q ⊆ L ∪ R) :
    ∃ x ∈ L, ∃ y ∈ R, ∃ P Q : Path x y,
      IsPolygonalPath P ∧ IsPolygonalPath Q ∧ Injective P ∧ Injective Q ∧
      range P ⊆ range p ∧ range Q ⊆ range q ∧ range P ∩ range Q ⊆ {x, y} := by
  have cp := (isCompact_range p.continuous).isClosed
  let B := q ⁻¹' (range p ∩ R)
  have b1 : (1 : unitInterval) ∈ B := by
    change q 1 ∈ range p ∩ R
    rw [q.target]
    exact ⟨⟨1, p.target⟩, hb⟩
  obtain ⟨v, hv, vmin⟩ := ((cp.inter hR).preimage q.continuous).isCompact.exists_isLeast ⟨1,b1⟩
  let A := q ⁻¹' (range p ∩ L) ∩ Iic v
  have a0 : (0 : unitInterval) ∈ A := by
    refine ⟨?_, show (0 : unitInterval) ≤ v from v.property.1⟩
    change q 0 ∈ range p ∩ L
    rw [q.source]
    exact ⟨⟨0, p.source⟩, ha⟩
  obtain ⟨u, hu, umax⟩ := (((cp.inter hL).preimage q.continuous).inter isClosed_Iic).isCompact.exists_isGreatest ⟨0,a0⟩
  have hxy : q u ≠ q v := fun he => (disjoint_left.mp dis hu.1.2) (he ▸ hv.2)
  obtain ⟨s, hs⟩ := hu.1.1
  obtain ⟨t, ht⟩ := hv.1
  have hst : s ≠ t := fun he => hxy (hs.symm.trans ((congrArg p he).trans ht))
  let P := (p.subpath s t).cast hs.symm ht.symm
  let Q := q.subpath u v
  have psub : range P ⊆ range p := by
    change range (p.subpath s t) ⊆ range p
    rw [Path.range_subpath]
    exact image_subset_range _ _
  have qrange : range Q = q '' Icc u v := q.range_subpath_of_le u v hu.2
  refine ⟨q u, hu.1.2, q v, hv.2, P, Q, pp.part s t, pq.part u v, part_inj ip hst,
    part_inj iq (fun he => hxy (congrArg q he)), psub, qrange ▸ image_subset_range _ _, ?_⟩
  rintro z ⟨hzp, hzq⟩
  obtain ⟨w, hw, rfl⟩ := qrange ▸ hzq
  have hpz := psub hzp
  rcases meet ⟨hpz, mem_range_self w⟩ with hl | hr
  · exact Or.inl (congrArg q (le_antisymm (umax ⟨⟨hpz, hl⟩, hw.2⟩) hw.1))
  · exact Or.inr (congrArg q (le_antisymm hw.2 (vmin ⟨hpz, hr⟩)))

/-- Approximate both sides of a Jordan curve simultaneously. Each resulting
arc tracks its own original side in the two-sided Hausdorff sense. Their only
intersections are the shared endpoints, so their union is a simple polygon. -/
theorem exists_simple_polygonal_jordan_approx {a b : E} (p q : Path a b)
    (ip : Injective p) (iq : Injective q) (ends : range p ∩ range q ⊆ {a, b})
    {U : Set E} (hU : IsOpen U) (hpU : range p ⊆ U) (hqU : range q ⊆ U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x y : E, ∃ P Q : Path x y,
      IsPolygonalPath P ∧ IsPolygonalPath Q ∧ Injective P ∧ Injective Q ∧
      range P ∩ range Q = {x, y} ∧ range P ∪ range Q ⊆ U ∧
      ((∀ t, ∃ s, dist (p t) (P s) < ε) ∧ (∀ s, ∃ t, dist (P s) (p t) < ε)) ∧
      ((∀ t, ∃ s, dist (q t) (Q s) < ε) ∧ (∀ s, ∃ t, dist (Q s) (q t) < ε)) := by
  obtain ⟨W,L,R,hW,pr,wu,hl,al,hr,br,trackP⟩ := tracking_neighbourhood p ip hU hpU hε
  obtain ⟨V,L',R',hV,qr,vu,hl',al',hr',br',trackQ⟩ := tracking_neighbourhood q iq hU hqU hε
  have hab : a ≠ b := fun h => zero_ne_one (ip (p.source.trans (h.trans p.target.symm)))
  obtain ⟨S,T,hS,hT,as',bt,st⟩ := t2_separation hab
  obtain ⟨A, haN, haC, haSub⟩ := exists_mem_nhds_isClosed_subset
    (((hS.inter hl).inter hl').mem_nhds (show a ∈ (S ∩ L) ∩ L' from ⟨⟨as', al⟩, al'⟩))
  obtain ⟨B, hbN, hbC, hbSub⟩ := exists_mem_nhds_isClosed_subset
    (((hT.inter hr).inter hr').mem_nhds (show b ∈ (T ∩ R) ∩ R' from ⟨⟨bt, br⟩, br'⟩))
  let O := interior A ∪ interior B
  have hO : IsOpen O := isOpen_interior.union isOpen_interior
  have ao : a ∈ O := Or.inl (mem_interior_iff_mem_nhds.mpr haN)
  have bo : b ∈ O := Or.inr (mem_interior_iff_mem_nhds.mpr hbN)
  have hd : Disjoint (range p \ O) (range q \ O) := by
    apply disjoint_left.mpr
    intro z hp hq
    rcases ends ⟨hp.1, hq.1⟩ with he | he
    · exact hp.2 (he ▸ ao)
    · exact hp.2 ((mem_singleton_iff.mp he) ▸ bo)
  obtain ⟨M,N,hm,hn,pm,qn,mn⟩ := normal_separation
    ((isCompact_range p.continuous).isClosed.inter hO.isClosed_compl) ((isCompact_range q.continuous).isClosed.inter hO.isClosed_compl) hd
  have addBack {F A' : Set E} (h : F \ O ⊆ A') : F ⊆ A' ∪ O := fun z hz =>
    (Classical.em (z ∈ O)).elim Or.inr (fun he => Or.inl (h ⟨hz,he⟩))
  obtain ⟨p',hpp,hip,hp'⟩ := exists_simple_polygonal_path_in_open (hW.inter (hm.union hO))
    (isPreconnected_range p.continuous) (subset_inter pr (addBack pm)) ⟨0,p.source⟩ ⟨1,p.target⟩ hab
  obtain ⟨q',hpq,hiq,hq'⟩ := exists_simple_polygonal_path_in_open (hV.inter (hn.union hO))
    (isPreconnected_range q.continuous) (subset_inter qr (addBack qn)) ⟨0,q.source⟩ ⟨1,q.target⟩ hab
  have meet : range p' ∩ range q' ⊆ A ∪ B := by
    rintro z ⟨hz, hz'⟩
    have h : z ∈ O := by
      rcases (hp' hz).2 with h | h
      · exact ((hq' hz').2).resolve_left (disjoint_left.mp mn h)
      · exact h
    exact h.elim (fun k => Or.inl (interior_subset k)) (fun k => Or.inr (interior_subset k))
  obtain ⟨x,hx,y,hy,P,Q,hP,hQ,iP,iQ,sP,sQ,contact⟩ := clip_two_bridges p' q' hpp hpq hip hiq
    haC hbC (st.mono (fun z hz => (haSub hz).1.1) (fun z hz => (hbSub hz).1.1))
    (mem_of_mem_nhds haN) (mem_of_mem_nhds hbN) meet
  have hpw : range P ⊆ W := fun z hz => (hp' (sP hz)).1
  have hqv : range Q ⊆ V := fun z hz => (hq' (sQ hz)).1
  refine ⟨x,y,P,Q,hP,hQ,iP,iQ,contact.antisymm ?_, union_subset (hpw.trans wu) (hqv.trans vu),
    trackP P (haSub hx).1.2 (hbSub hy).1.2 hpw, trackQ Q (haSub hx).2 (hbSub hy).2 hqv⟩
  rintro z (hz | hz)
  · subst z
    exact ⟨⟨0,P.source⟩,⟨0,Q.source⟩⟩
  · obtain rfl := mem_singleton_iff.mp hz
    exact ⟨⟨1,P.target⟩,⟨1,Q.target⟩⟩

omit [NormedSpace ℝ E] in
private theorem circle_halves (f : Circle → E) (hf : Continuous f) (hi : Injective f) :
    ∃ a b : E, ∃ p q : Path a b, Injective p ∧ Injective q ∧
      range p ∩ range q ⊆ {a,b} ∧ range f = range p ∪ range q := by
  let e := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  let g (r : ℝ) := f (e (r : AddCircle (1 : ℝ)))
  have hg : Continuous g := hf.comp (e.continuous.comp (AddCircle.continuous_mk' (1 : ℝ)))
  have within (a : ℝ) {s t : ℝ} (hs : s ∈ Ico a (a + 1)) (ht : t ∈ Ico a (a + 1))
      (h : g s = g t) : s = t :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ico hs ht).mp (e.injective (hi h))
  let p : Path (g 0) (g (1/2)) := {
    toFun := fun u => g (u.val / 2)
    continuous_toFun := hg.comp (continuous_subtype_val.div_const _)
    source' := by simp
    target' := by simp }
  let q : Path (g 0) (g (1/2)) := {
    toFun := fun u => g (-u.val / 2)
    continuous_toFun := hg.comp (continuous_subtype_val.neg.div_const _)
    source' := by simp
    target' := by
      change g (-1/2) = g (1/2)
      apply congrArg (fun w : AddCircle (1 : ℝ) => f (e w))
      have h := AddCircle.coe_add_period (1 : ℝ) (-1/2)
      norm_num at h ⊢
      exact h.symm }
  have plus (s : unitInterval) : s.val / 2 ∈ Ico (0 : ℝ) (0+1) :=
    ⟨by linarith [s.property.1], by linarith [s.property.2]⟩
  have minus (s : unitInterval) : -s.val / 2 ∈ Ico (-(1/2) : ℝ) (-(1/2)+1) :=
    ⟨by linarith [s.property.2], by linarith [s.property.1]⟩
  refine ⟨_, _, p, q, ?_, ?_, ?_, ?_⟩
  · intro s t he
    apply Subtype.ext
    linarith [within 0 (plus s) (plus t) he]
  · intro s t he
    apply Subtype.ext
    linarith [within _ (minus s) (minus t) he]
  · rintro _ ⟨⟨s,rfl⟩,t,he⟩
    by_cases hs : s.val = 1
    · exact Or.inr (congrArg g (show s.val/2 = 1/2 by rw [hs]))
    · have near : s.val/2 ∈ Ico (-(1/2) : ℝ) (-(1/2)+1) :=
        ⟨by linarith [s.property.1], by linarith [lt_of_le_of_ne s.property.2 hs]⟩
      have eq := within _ near (minus t) he.symm
      exact Or.inl (congrArg g (show s.val/2 = 0 by linarith [s.property.1,t.property.1]))
  · apply Subset.antisymm
    · rintro _ ⟨w, rfl⟩
      have hsur := AddCircle.coe_image_Icc_eq (1 : ℝ) (-(1/2))
      obtain ⟨r, hr, he⟩ := (Set.ext_iff.mp hsur (e.symm w)).mpr (mem_univ _)
      have eg : g r = f w := congrArg f ((congrArg e he).trans (e.apply_symm_apply w))
      rcases le_total 0 r with hr0 | hr0
      · left
        let s : unitInterval := ⟨2*r, by constructor <;> linarith [hr.2]⟩
        exact ⟨s, (congrArg g (show s.val/2 = r by dsimp [s]; ring)).trans eg⟩
      · right
        let s : unitInterval := ⟨-2*r, by constructor <;> linarith [hr.1]⟩
        exact ⟨s, (congrArg g (show -s.val/2 = r by dsimp [s]; ring)).trans eg⟩
    · exact union_subset (by rintro _ ⟨u,rfl⟩; exact ⟨_,rfl⟩)
        (by rintro _ ⟨u,rfl⟩; exact ⟨_,rfl⟩)

private theorem reverse_polygonal {a b : E} (p : Path a b) (hp : IsPolygonalPath p) :
    IsPolygonalPath p.symm := by
  have e : (p.symm : unitInterval → E) = p.subpath 1 0 := by
    funext t
    apply congrArg p
    exact Subtype.ext (by simp [Icc.coe_convexCombo, unitInterval.coe_symm_eq])
  rw [e]
  exact hp.part _ _

omit [NormedSpace ℝ E] in
private theorem two_arc_loop {x y : E} (p q : Path x y)
    (ip : Injective p) (iq : Injective q)
    (hmeet : range p ∩ range q ⊆ {x,y}) :
    InjOn (p.trans q.symm) (Ico 0 1) ∧ range (p.trans q.symm) = range p ∪ range q := by
  let r := q.symm
  have ir : Injective r := iq.comp unitInterval.symm_involutive.injective
  have meet (s t : unitInterval) (he : p s = r t) : t = 0 ∨ t = 1 := by
    have hr : r t ∈ range q := ⟨unitInterval.symm t, rfl⟩
    rcases hmeet ⟨mem_range_self s, he.symm ▸ hr⟩ with h | h
    · exact Or.inr (ir (he.symm.trans (h.trans r.target.symm)))
    · exact Or.inl (ir (he.symm.trans ((mem_singleton_iff.mp h).trans r.source.symm)))
  refine ⟨?_, (p.trans_range r).trans (congrArg _ q.symm_range)⟩
  intro s hs t ht he
  have middle (z : unitInterval) (hz : z ∈ Ico 0 1) (hgt : ¬z.val ≤ 1/2)
      {v : unitInterval} (hv : v.val = 2*z.val - 1) (hend : v = 0 ∨ v = 1) : False := by
    have hlt : z.val < 1 := hz.2
    rcases hend with rfl | rfl <;> norm_num at hv <;> linarith
  rw [Path.trans_apply, Path.trans_apply] at he
  split_ifs at he with h1 h2 h2
  · apply Subtype.ext
    have h := congrArg Subtype.val (ip he)
    change 2*s.val = 2*t.val at h
    linarith
  · exact (middle t ht h2 rfl (meet _ _ he)).elim
  · exact (middle s hs h1 rfl (meet _ _ he.symm)).elim
  · apply Subtype.ext
    have h := congrArg Subtype.val (ir he)
    change 2*s.val - 1 = 2*t.val - 1 at h
    linarith

private theorem close_polygon {x y : E} (p q : Path x y)
    (pp : IsPolygonalPath p) (pq : IsPolygonalPath q) (ip : Injective p) (iq : Injective q)
    (hmeet : range p ∩ range q ⊆ {x,y}) :
    ∃ c : Path x x, IsPolygonalPath c ∧ InjOn c (Ico 0 1) ∧ range c = range p ∪ range q :=
      ⟨p.trans q.symm,pp.join (reverse_polygonal q pq),two_arc_loop p q ip iq hmeet⟩

/-- Every parametrized Jordan curve admits a simple closed polygon inside any
prescribed open neighbourhood, with arbitrarily small Hausdorff error. -/
theorem exists_polygonal_loop_near_circle {K U : Set E} (b : Circle ≃ₜ ↥K)
    (hU : IsOpen U) (hKU : K ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : E, ∃ c : Path x x, IsPolygonalPath c ∧ InjOn c (Ico 0 1) ∧
      range c ⊆ U ∧ Metric.hausdorffDist K (range c) < ε := by
  let f (w : Circle) := (b w).val
  have frange : range f = K := by
    ext z
    constructor
    · rintro ⟨w,rfl⟩
      exact (b w).property
    · intro hz
      exact ⟨b.symm ⟨z,hz⟩, congrArg Subtype.val (b.apply_symm_apply ⟨z,hz⟩)⟩
  obtain ⟨a,d,p,q,ip,iq,ends,cover⟩ := circle_halves f
    (continuous_subtype_val.comp b.continuous) (Subtype.val_injective.comp b.injective)
  rw [frange] at cover
  obtain ⟨x,y,P,Q,hP,hQ,iP,iQ,meet,inside,trackP,trackQ⟩ :=
    exists_simple_polygonal_jordan_approx p q ip iq ends hU
      ((subset_union_left : range p ⊆ range p ∪ range q).trans (cover ▸ hKU))
      ((subset_union_right : range q ⊆ range p ∪ range q).trans (cover ▸ hKU)) (half_pos hε)
  obtain ⟨c,hc,ic,trace⟩ := close_polygon P Q hP hQ iP iQ meet.subset
  refine ⟨x,c,hc,ic,trace ▸ inside, ?_⟩
  rw [trace, cover]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply Metric.hausdorffDist_le_of_mem_dist (half_pos hε).le
  · rintro _ (⟨t,rfl⟩ | ⟨t,rfl⟩)
    · obtain ⟨s,hs⟩ := trackP.1 t
      exact ⟨P s, Or.inl (mem_range_self s), hs.le⟩
    · obtain ⟨s,hs⟩ := trackQ.1 t
      exact ⟨Q s, Or.inr (mem_range_self s), hs.le⟩
  · rintro _ (⟨s,rfl⟩ | ⟨s,rfl⟩)
    · obtain ⟨t,ht⟩ := trackP.2 s
      exact ⟨p t, Or.inl (mem_range_self t), ht.le⟩
    · obtain ⟨t,ht⟩ := trackQ.2 s
      exact ⟨q t, Or.inr (mem_range_self t), ht.le⟩


section PolygonVertices

/-- A finite cover by compact intervals on each of which the path agrees
with an affine function of its real parameter. -/
private def HasAffinePieces (p : unitInterval → E) (D : Set ℝ) : Prop :=
  ∃ S : Set (Set ℝ × (ℝ →ᵃ[ℝ] E)), S.Finite ∧
    (∀ P ∈ S, IsCompact P.1 ∧ Convex ℝ P.1 ∧ ∀ t : unitInterval, t.val ∈ P.1 → p t = P.2 t.val) ∧
    ∀ t : unitInterval, t.val ∈ D → ∃ P ∈ S, t.val ∈ P.1

private theorem HasAffinePieces.pull {p q : unitInterval → E} (hp : HasAffinePieces p univ)
    {D : Set ℝ} (hc : IsCompact D) (hv : Convex ℝ D) (a : ℝ →ᵃ[ℝ] ℝ)
    (reparam : ∀ t : unitInterval, t.val ∈ D → ∃ s : unitInterval, s.val = a t.val ∧ q t = p s) :
    HasAffinePieces q D := by
  obtain ⟨S,hS,valid,cover⟩ := hp
  let pull (P : Set ℝ × (ℝ →ᵃ[ℝ] E)) := (D ∩ a ⁻¹' P.1, P.2.comp a)
  refine ⟨pull '' S, hS.image _, ?_, ?_⟩
  · rintro _ ⟨P,hP,rfl⟩
    obtain ⟨compact,convex,formula⟩ := valid P hP
    refine ⟨hc.inter_right (compact.isClosed.preimage a.continuous_of_finiteDimensional),
      hv.inter (convex.affine_preimage a), ?_⟩
    intro t ht
    obtain ⟨s,hs,eq⟩ := reparam t ht.1
    exact eq.trans ((formula s (hs ▸ ht.2)).trans (congrArg P.2 hs))
  · intro t ht
    obtain ⟨s,hs,_⟩ := reparam t ht
    obtain ⟨P,hP,h⟩ := cover s trivial
    exact ⟨pull P, mem_image_of_mem _ hP, ht, (show a t.val ∈ P.1 by rwa [← hs])⟩

private theorem affine_pieces {p : unitInterval → E} (hp : IsPolygonalPath p) : HasAffinePieces p univ := by
  induction hp with
  | segment a b =>
    let P : Set ℝ × (ℝ →ᵃ[ℝ] E) := (Icc 0 1, AffineMap.lineMap a b)
    refine ⟨{P}, finite_singleton _, ?_, fun t _ => ⟨P,rfl,t.property⟩⟩
    rintro _ rfl
    exact ⟨isCompact_Icc, convex_Icc .., fun _ _ => rfl⟩
  | @join a b c p q _ _ ih jh =>
    let dbl : ℝ →ᵃ[ℝ] ℝ := (2:ℝ) • AffineMap.id ℝ ℝ
    let rhs : ℝ →ᵃ[ℝ] ℝ := dbl - AffineMap.const ℝ ℝ 1
    have hL : HasAffinePieces (p.trans q) (Icc 0 (1/2)) := by
      apply ih.pull isCompact_Icc (convex_Icc ..) dbl
      intro t h
      rw [Path.trans_apply, dif_pos h.2]
      exact ⟨_,rfl,rfl⟩
    have hR : HasAffinePieces (p.trans q) (Icc (1/2) 1) := by
      apply jh.pull isCompact_Icc (convex_Icc ..) rhs
      intro t h
      rw [Path.trans_apply]
      split_ifs with left
      · have ht : t.val = 1/2 := le_antisymm left h.1
        refine ⟨0, ?_, ?_⟩
        · change 0 = 2*t.val-1
          rw [ht]; norm_num
        · refine (congrArg p (Subtype.ext ?_)).trans (p.target.trans q.source.symm)
          change 2*t.val = 1
          rw [ht]; norm_num
      · exact ⟨_,rfl,rfl⟩
    obtain ⟨L,fl,vl,cl⟩ := hL
    obtain ⟨R,fr,vr,cr⟩ := hR
    refine ⟨L ∪ R, fl.union fr,fun P h => h.elim (vl P) (vr P), ?_⟩
    intro t _
    rcases le_total t.val (1/2) with h | h
    · obtain ⟨P,hP,hs⟩ := cl t ⟨t.property.1,h⟩
      exact ⟨P,Or.inl hP,hs⟩
    · obtain ⟨P,hP,hs⟩ := cr t ⟨h,t.property.2⟩
      exact ⟨P,Or.inr hP,hs⟩
  | @part a b p _ u v ih =>
    have h : HasAffinePieces (p.subpath u v) (Icc 0 1) := by
      apply ih.pull isCompact_Icc (convex_Icc ..) (AffineMap.lineMap u.val v.val)
      exact fun t _ => ⟨Icc.convexCombo u v t, by simp [Icc.coe_convexCombo, AffineMap.lineMap_apply_module], rfl⟩
    obtain ⟨S,fin,ok,cover⟩ := h
    exact ⟨S,fin,ok,fun t _ => cover t t.property⟩

private theorem exists_affine_cuts {p : unitInterval → E} (hp : IsPolygonalPath p) :
    ∃ s : Finset unitInterval, (0 : unitInterval) ∈ s ∧ (1 : unitInterval) ∈ s ∧
      ∀ u v : unitInterval, u < v → (∀ t ∈ s, t ∉ Ioo u v) →
        p '' Icc u v = segment ℝ (p u) (p v) := by
  classical
  obtain ⟨S,fin,ok,cover⟩ := affine_pieces hp
  let C := (fun P : Set ℝ × (ℝ →ᵃ[ℝ] E) => sInf P.1) '' S ∪
    (fun P : Set ℝ × (ℝ →ᵃ[ℝ] E) => sSup P.1) '' S
  have small : C.Finite := (fin.image _).union (fin.image _)
  let breaks := (small.preimage (Subtype.val_injective (p := (· ∈ Icc (0:ℝ) 1))).injOn).toFinset
  let s := insert 0 (insert 1 breaks)
  refine ⟨s, by simp [s], by simp [s], ?_⟩
  intro u v uv empty
  let m : unitInterval := ⟨(u.val+v.val)/2, by constructor <;>
    linarith [u.property.1, v.property.1, u.property.2, v.property.2]⟩
  have um : u.val < m.val := by change _ < (_+_)/2; linarith [show u.val < v.val from uv]
  have mv : m.val < v.val := by change (_+_)/2 < _; linarith [show u.val < v.val from uv]
  obtain ⟨P,hP,hm⟩ := cover m trivial
  obtain ⟨compact,convex,formula⟩ := ok P hP
  have bounds := eq_Icc_of_connected_compact (convex.isConnected ⟨_, hm⟩) compact
  rw [bounds] at hm
  have out (x : ℝ) (hx : x ∈ C) (h1 : u.val < x) (h2 : x < v.val) : False := by
    let t : unitInterval := ⟨x, u.property.1.trans h1.le, h2.le.trans v.property.2⟩
    have ht : t ∈ breaks := by simpa only [breaks, Set.Finite.mem_toFinset] using (show t ∈ Subtype.val ⁻¹' C from hx)
    exact empty t (by simp [s, ht]) ⟨h1,h2⟩
  have lo : sInf P.1 ≤ u.val := le_of_not_gt fun h =>
    out _ (Or.inl (mem_image_of_mem _ hP)) h (hm.1.trans_lt mv)
  have hi : v.val ≤ sSup P.1 := le_of_not_gt fun h =>
    out _ (Or.inr (mem_image_of_mem _ hP)) (um.trans_le hm.2) h
  have eqn (t : unitInterval) (ht : t ∈ Icc u v) : p t = P.2 t.val :=
    formula t (bounds ▸ ⟨lo.trans ht.1, (show t.val ≤ v.val from ht.2).trans hi⟩)
  calc
    p '' Icc u v = (P.2 ∘ Subtype.val) '' Icc u v := image_congr eqn
    _ = P.2 '' Icc u.val v.val := by rw [image_comp, image_subtype_val_Icc]
    _ = segment ℝ (P.2 u.val) (P.2 v.val) := by rw [← segment_eq_Icc (show u.val ≤ v.val from uv.le), image_segment]
    _ = segment ℝ (p u) (p v) := by rw [eqn u (left_mem_Icc.mpr uv.le), eqn v (right_mem_Icc.mpr uv.le)]

/-- Times of the ordered vertices. An entire closed parameter subinterval
maps onto the straight edge between its two endpoint values. -/
theorem IsPolygonalPath.exists_ordered_vertices {p : unitInterval → E} (hp : IsPolygonalPath p) :
    ∃ n : ℕ, ∃ t : Fin (n+1) ↪o unitInterval, t 0 = 0 ∧ t (Fin.last n) = 1 ∧
      ∀ i : Fin n, p '' Icc (t i.castSucc) (t i.succ) =
        _root_.segment ℝ (p (t i.castSucc)) (p (t i.succ)) := by
  classical
  obtain ⟨S, h0, h1, straight⟩ := exists_affine_cuts hp
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr ⟨0,h0⟩)
  let t := S.orderEmbOfFin hn
  have hits := S.range_orderEmbOfFin hn
  change range t = _ at hits
  obtain ⟨a,ha⟩ := (Set.ext_iff.mp hits 0).mpr h0
  obtain ⟨b,hb⟩ := (Set.ext_iff.mp hits 1).mpr h1
  refine ⟨n,t,le_antisymm ((t.monotone (Fin.zero_le a)).trans_eq ha) bot_le,
    le_antisymm le_top (hb ▸ t.monotone (Fin.le_last b)), ?_⟩
  intro i
  apply straight _ _ (t.strictMono (Fin.castSucc_lt_succ (i := i)))
  intro w hw interior
  obtain ⟨j,rfl⟩ := (Set.ext_iff.mp hits w).mpr hw
  have lo := t.lt_iff_lt.mp interior.1
  have hi := t.lt_iff_lt.mp interior.2
  change i.val < j.val at lo
  change j.val < i.val + 1 at hi
  omega

private theorem adjacent_cover {n : ℕ} (hn : 0 < n) {t : Fin (n+1) ↪o unitInterval}
    (h0 : t 0 = 0) (h1 : t (Fin.last n) = 1) (u : unitInterval) :
    ∃ i : Fin n, u ∈ Icc (t i.castSucc) (t i.succ) := by
  classical
  let S := Finset.univ.filter (fun i : Fin (n+1) => u ≤ t i)
  have ne : S.Nonempty := ⟨Fin.last n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1 ▸ le_top⟩⟩
  let j := S.min' ne
  have hj : u ≤ t j := (Finset.mem_filter.mp (S.min'_mem ne)).2
  by_cases zero : j.val = 0
  · let i : Fin n := ⟨0,hn⟩
    have same : i.castSucc = j := Fin.ext zero.symm
    exact ⟨i, h0 ▸ bot_le, hj.trans (t.monotone (same ▸ (Fin.castSucc_lt_succ (i := i)).le))⟩
  · let i : Fin n := ⟨j.val-1, by omega⟩
    have js : i.succ = j := Fin.ext (by change j.val-1+1 = j.val; omega)
    refine ⟨i, le_of_not_ge (fun h => ?_), js ▸ hj⟩
    have hm := S.min'_le i.castSucc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have lt : i.castSucc < j := js ▸ Fin.castSucc_lt_succ (i := i)
    exact lt.not_ge hm

private theorem closed_loop_fiber {X : Type*} [TopologicalSpace X] {x : X} (c : Path x x) (hi : InjOn c (Ico 0 1))
    {s t : unitInterval} (h : c s = c t) :
    s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  have mem {u : unitInterval} (hu : u ≠ 1) : u ∈ Ico 0 1 := ⟨bot_le,lt_of_le_of_ne le_top hu⟩
  have zero : (0 : unitInterval) ∈ Ico 0 1 := ⟨le_rfl,zero_lt_one⟩
  by_cases hs : s = 1 <;> by_cases ht : t = 1
  · exact Or.inl (hs.trans ht.symm)
  · exact Or.inr (Or.inr ⟨hs,hi (mem ht) zero (h.symm.trans ((congrArg c hs).trans (c.target.trans c.source.symm)))⟩)
  · exact Or.inr (Or.inl ⟨hi (mem hs) zero (h.trans ((congrArg c ht).trans (c.target.trans c.source.symm))),ht⟩)
  · exact Or.inl (hi (mem hs) (mem ht) h)

/-- Vertices of a simple polygon in traversal order, with the first vertex
repeated at the end. The open part of each edge misses every other edge. -/
structure SimplePolygonVertices (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) where
  vertex : Fin (n+1) → E
  positive : 0 < n
  closed : vertex (Fin.last n) = vertex 0
  distinct : Injective (fun i : Fin n => vertex i.castSucc)
  proper : ∀ i : Fin n, vertex i.castSucc ≠ vertex i.succ
  separate : ∀ i j : Fin n, i ≠ j → Disjoint (openSegment ℝ (vertex i.castSucc) (vertex i.succ))
    (segment ℝ (vertex j.castSucc) (vertex j.succ))

namespace SimplePolygonVertices

def edge {n : ℕ} (P : SimplePolygonVertices E n) (i : Fin n) : Set E :=
  segment ℝ (P.vertex i.castSucc) (P.vertex i.succ)

def trace {n : ℕ} (P : SimplePolygonVertices E n) : Set E := ⋃ i, P.edge i

theorem three_le {n : ℕ} (P : SimplePolygonVertices E n) : 3 ≤ n := by
  have pos := P.positive
  by_contra small
  have h : n = 1 ∨ n = 2 := by omega
  rcases h with rfl | rfl
  · exact P.proper 0 P.closed.symm
  · let a := P.vertex 0
    let b := P.vertex 1
    have hd := P.separate 0 1 (by decide)
    change Disjoint (openSegment ℝ a b) (segment ℝ b (P.vertex (Fin.last 2))) at hd
    rw [P.closed, segment_symm] at hd
    exact disjoint_left.mp hd (midpoint_mem_openSegment a b) (midpoint_mem_segment a b)

end SimplePolygonVertices

/-- Extract a simple finite polygon from the path produced by the Jordan-curve
approximation theorem. Its edge union is exactly the range of the input. -/
theorem exists_simplePolygonVertices {x : E} (c : Path x x) (hp : IsPolygonalPath c)
    (hinj : InjOn c (Ico 0 1)) :
    ∃ n : ℕ, ∃ P : SimplePolygonVertices E n, P.trace = range c := by
  obtain ⟨n,t,h0,h1,aff⟩ := hp.exists_ordered_vertices
  let v (i : Fin (n+1)) := c (t i)
  have positive : 0 < n := by
    by_contra! hn
    obtain rfl : n = 0 := by omega
    exact zero_ne_one (h0.symm.trans h1)
  have tc (i : Fin n) : t i.castSucc < t i.succ := t.strictMono Fin.castSucc_lt_succ
  have proper (i : Fin n) : v i.castSucc ≠ v i.succ := by
    intro eq
    obtain ⟨m,hm,hm'⟩ := exists_between (tc i)
    have hz : c m ∈ segment ℝ (v i.castSucc) (v i.succ) := aff i ▸ ⟨m,⟨hm.le,hm'.le⟩,rfl⟩
    rw [eq, segment_same] at hz
    have he := closed_loop_fiber c hinj ((mem_singleton_iff.mp hz).trans eq.symm)
    exact he.elim hm.ne' (fun he => he.elim
      (fun e => ((bot_le.trans_lt hm).ne' e.1)) (fun e => ((hm'.trans_le le_top).ne e.1)))
  let P : SimplePolygonVertices E n := {
    vertex := v
    positive := positive
    closed := by simp [v,h0,h1]
    distinct := by
      intro i j eq
      have lt1 (k : Fin n) : t k.castSucc < 1 := h1 ▸ (tc k).trans_le (t.monotone (Fin.le_last _))
      have he := hinj ⟨bot_le,lt1 i⟩ ⟨bot_le,lt1 j⟩ eq
      exact Fin.castSucc_injective _ (t.injective he)
    proper := proper
    separate := by
      intro i j neq
      apply disjoint_left.mpr
      intro z hz hj
      obtain ⟨a,ha,rfl⟩ := (aff i).symm ▸ openSegment_subset_segment _ _ _ hz
      obtain ⟨b,hb,eq⟩ := (aff j).symm ▸ hj
      have lo : t i.castSucc < a := lt_of_le_of_ne ha.1 (fun he =>
        proper i ((left_mem_openSegment_iff).mp (show v i.castSucc ∈ _ from he ▸ hz)))
      have hi : a < t i.succ := lt_of_le_of_ne ha.2 (fun he =>
        proper i ((right_mem_openSegment_iff).mp (show v i.succ ∈ _ from he ▸ hz)))
      rcases closed_loop_fiber c hinj eq.symm with ab | z | o
      · subst b
        rcases lt_or_gt_of_ne neq with lt | gt
        · have le : i.succ ≤ j.castSucc := Fin.mk_le_mk.mpr lt
          exact hi.not_ge ((t.monotone le).trans hb.1)
        · have le : j.succ ≤ i.castSucc := Fin.mk_le_mk.mpr gt
          exact lo.not_ge (hb.2.trans (t.monotone le))
      · exact (bot_le.trans_lt lo).ne' z.1
      · exact (hi.trans_le le_top).ne o.1 }
  refine ⟨n,P, Subset.antisymm ?_ ?_⟩
  · intro z h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    change z ∈ segment ℝ (c (t i.castSucc)) (c (t i.succ)) at hi
    rw [← aff] at hi
    exact image_subset_range _ _ hi
  · rintro _ ⟨u,rfl⟩
    obtain ⟨i,hi⟩ := adjacent_cover positive h0 h1 u
    refine mem_iUnion.mpr ⟨i, ?_⟩
    change c u ∈ segment ℝ (c (t i.castSucc)) (c (t i.succ))
    rw [← aff]
    exact mem_image_of_mem c hi

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

namespace SimplePolygonVertices

theorem vertex_notMem_openEdge {n : ℕ} (P : SimplePolygonVertices E n) (k : Fin (n+1)) (i : Fin n) :
    P.vertex k ∉ openSegment ℝ (P.vertex i.castSucc) (P.vertex i.succ) := by
  have each (j : Fin n) : P.vertex j.castSucc ∉ openSegment ℝ (P.vertex i.castSucc) (P.vertex i.succ) := by
    intro hz
    by_cases he : i = j
    · subst j; exact P.proper i (left_mem_openSegment_iff.mp hz)
    · exact disjoint_left.mp (P.separate i j he) hz (left_mem_segment ..)
  refine Fin.lastCases ?_ each k
  rw [P.closed]
  exact each ⟨0,P.positive⟩

/-- A flat corner of a simple polygon may be removed from the edge trace. -/
theorem collinear_corner {n : ℕ} (P : SimplePolygonVertices E n)
    {a b c : E} (ab : ∃ j : Fin n, P.vertex j.castSucc = a ∧ P.vertex j.succ = b)
    (bc : ∃ j : Fin n, P.vertex j.castSucc = b ∧ P.vertex j.succ = c) (ac : a ≠ c)
    (flat : Collinear ℝ ({a,b,c} : Set E)) :
    segment ℝ a b ∪ segment ℝ b c = segment ℝ a c := by
  obtain ⟨j,rfl,rfl⟩ := ab
  obtain ⟨k,hk,rfl⟩ := bc
  have hmid : P.vertex j.succ ∈ segment ℝ (P.vertex j.castSucc) (P.vertex k.succ) := by
    rcases flat.wbtw_or_wbtw_or_wbtw with h | h | h
    · exact h.mem_segment
    · exact (P.vertex_notMem_openEdge k.succ j <|
        mem_openSegment_of_ne_left_right ac (hk ▸ P.proper k)
          (by rw [segment_symm]; exact h.mem_segment)).elim
    · apply False.elim
      apply P.vertex_notMem_openEdge j.castSucc k
      apply mem_openSegment_of_ne_left_right (hk ▸ (P.proper j).symm) ac.symm
      rw [hk, segment_symm]
      exact h.mem_segment
  let M := AffineMap.lineMap (k := ℝ) (P.vertex j.castSucc) (P.vertex k.succ)
  rw [segment_eq_image_lineMap] at hmid
  obtain ⟨t,ht,he⟩ := hmid
  have piece (s r : ℝ) (le : s ≤ r) : segment ℝ (M s) (M r) = M '' Icc s r :=
    (image_segment ℝ M s r).symm.trans (congrArg (Set.image M) (segment_eq_Icc le))
  have hh : segment ℝ (M 0) (M t) ∪ segment ℝ (M t) (M 1) = segment ℝ (M 0) (M 1) := by
    rw [piece _ _ ht.1,piece _ _ ht.2,piece _ _ zero_le_one, ← image_union, Icc_union_Icc_eq_Icc ht.1 ht.2]
  simpa only [M, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, he] using hh

private def triTrace (a b c : Plane) : Set Plane :=
  segment ℝ a c ∪ (segment ℝ a b ∪ segment ℝ b c)

private theorem triangle_ears {a b c : Plane} (h : ¬Collinear ℝ ({a,b,c} : Set Plane)) :
    EarDecomposition (triTrace a b c) :=
  EarDecomposition.triangle ⟨![a,b,c], affineIndependent_iff_not_collinear_set.mpr h⟩

theorem ears_of_three (P : SimplePolygonVertices Plane 3) : EarDecomposition P.trace := by
  let v (i : Fin 3) := P.vertex i.castSucc
  have avoid (i : Fin 3) (k : Fin 3) (h : v k ≠ P.vertex i.castSucc) (h' : v k ≠ P.vertex i.succ) :
      v k ∉ P.edge i := fun hz => P.vertex_notMem_openEdge k.castSucc i
    (mem_openSegment_of_ne_left_right h.symm h'.symm hz)
  have distinct : Injective v := P.distinct
  have ed : P.vertex ((2 : Fin 3).succ) = v 0 := P.closed
  have h : ¬Collinear ℝ ({v 0,v 1,v 2} : Set Plane) := by
    intro flat
    rcases flat.wbtw_or_wbtw_or_wbtw with h | h | h
    · apply avoid 2 1 (distinct.ne (by decide)) (ed ▸ distinct.ne (by decide : (1:Fin 3) ≠ 0))
      simpa only [edge, ed, segment_symm ℝ (v 0) (v 2)] using h.mem_segment
    · apply avoid 0 2 (distinct.ne (by decide : (2:Fin 3) ≠ 0)) (distinct.ne (by decide : (2:Fin 3) ≠ 1))
      change v 2 ∈ segment ℝ (v 0) (v 1)
      rw [segment_symm]; exact h.mem_segment
    · apply avoid 1 0 (distinct.ne (by decide : (0:Fin 3) ≠ 1)) (distinct.ne (by decide : (0:Fin 3) ≠ 2))
      change v 0 ∈ segment ℝ (v 1) (v 2)
      rw [segment_symm]; exact h.mem_segment
  have eq : P.trace = triTrace (v 0) (v 1) (v 2) := by
    simp only [trace, Set.iUnion_fin_add_one_eq_iUnion_succ, Set.iUnion_of_empty, union_empty]
    change segment ℝ (v 0) (v 1) ∪ (segment ℝ (v 1) (v 2) ∪ segment ℝ (v 2) (P.vertex (Fin.last 3))) = _
    rw [P.closed]
    change _ = segment ℝ (v 0) (v 2) ∪ _
    rw [segment_symm ℝ (v 0) (v 2)]
    ac_rfl
  exact eq ▸ triangle_ears h

end SimplePolygonVertices

/-- Cross the zero level of a continuous function strictly between an interior
parameter and an endpoint, while keeping a second affine function nonnegative. -/
private theorem cross_before_endpoint (m : C(ℝ, ℝ)) (h : ℝ →ᵃ[ℝ] ℝ) {t : ℝ}
    (ht : t ∈ Ioo (0:ℝ) 1) (mt : 0 < m t) (htop : 0 ≤ h t) {e : ℝ}
    (he : e = 0 ∨ e = 1) (me : m e < 0) (heigh : 0 ≤ h e) :
    ∃ s ∈ Ioo (0:ℝ) 1, m s = 0 ∧ 0 ≤ h s := by
  have cv : Convex ℝ {r | 0 ≤ h r} := (convex_Ici (0:ℝ)).affine_preimage h
  rcases he with rfl | rfl
  · obtain ⟨s,hs,hz⟩ := intermediate_value_Ioo ht.1.le m.continuous.continuousOn ⟨me,mt⟩
    exact ⟨s, ⟨hs.1, hs.2.trans ht.2⟩, hz, cv.segment_subset heigh htop
      ((segment_eq_Icc ht.1.le).symm ▸ Ioo_subset_Icc_self hs)⟩
  · obtain ⟨s,hs,hz⟩ := intermediate_value_Ioo' ht.2.le m.continuous.continuousOn ⟨me,mt⟩
    exact ⟨s, ⟨ht.1.trans hs.1,hs.2⟩, hz, cv.segment_subset htop heigh
      ((segment_eq_Icc ht.2.le).symm ▸ Ioo_subset_Icc_self hs)⟩

private def cornerBasis (T : Affine.Triangle ℝ Plane) : AffineBasis (Fin 3) ℝ Plane :=
  ⟨T.points,T.independent,T.span_eq_top (by simp)⟩

private theorem corner_inside (T : Affine.Triangle ℝ Plane) (z : Plane) : z ∈ convexHull ℝ {T.points 0,T.points 1,T.points 2} ↔ ∀ i, 0 ≤ (cornerBasis T).coord i z := by
    let b := cornerBasis T
    have rangeb : range b = {T.points 0,T.points 1,T.points 2} := by
      ext u
      constructor
      · rintro ⟨i,rfl⟩
        change T.points i ∈ _
        fin_cases i <;> simp
      · rintro (h | h | h)
        · exact ⟨0,h.symm⟩
        · exact ⟨1,h.symm⟩
        · exact ⟨2,(mem_singleton_iff.mp h).symm⟩
    change z ∈ convexHull ℝ _ ↔ _
    rw [← rangeb, b.convexHull_eq_nonneg_coord]; rfl

private theorem corner_roof (T : Affine.Triangle ℝ Plane) (z : Plane) (hs : ∀ i, 0 ≤ (cornerBasis T).coord i z)
      (hm : min ((cornerBasis T).coord 0 z) ((cornerBasis T).coord 2 z) = 0) :
      z ∈ segment ℝ (T.points 0) (T.points 1) ∪ segment ℝ (T.points 1) (T.points 2) := by
    let b := cornerBasis T
    have sum := b.sum_coord_apply_eq_one z
    have lin := b.linear_combination_coord_eq_self z
    rw [Fin.sum_univ_three] at sum lin
    rcases le_total (b.coord 0 z) (b.coord 2 z) with h | h
    · rw [min_eq_left h] at hm
      right
      refine ⟨_,_,hs 1,hs 2, by linarith only [sum,hm], ?_⟩
      simpa only [hm, zero_smul, zero_add] using lin
    · rw [min_eq_right h] at hm
      left
      refine ⟨_,_,hs 0,hs 1, by linarith only [sum,hm], ?_⟩
      simpa only [hm, zero_smul, add_zero] using lin

private theorem endpoint_trapped (T : Affine.Triangle ℝ Plane) (x y : Plane)
    (nocross : Disjoint (openSegment ℝ x y)
      (segment ℝ (T.points 0) (T.points 1) ∪ segment ℝ (T.points 1) (T.points 2)))
    {z : Plane} (op : z ∈ openSegment ℝ x y) (hD : z ∈ convexHull ℝ {T.points 0,T.points 1,T.points 2})
    {r : Plane} (er : r ∈ ({x,y} : Set Plane)) (high : 0 ≤ (cornerBasis T).coord 1 r) :
    r ∈ convexHull ℝ {T.points 0,T.points 1,T.points 2} := by
  by_contra failed
  let b := cornerBasis T
  obtain ⟨t,ht,rfl⟩ := openSegment_eq_image_lineMap ℝ x y ▸ op
  let f := AffineMap.lineMap (k := ℝ) x y
  let h := (b.coord 1).comp f
  let m : C(ℝ,ℝ) := ⟨fun s => min (b.coord 0 (f s)) (b.coord 2 (f s)),
    ((b.coord 0).continuous_of_finiteDimensional.comp f.continuous_of_finiteDimensional).min
      ((b.coord 2).continuous_of_finiteDimensional.comp f.continuous_of_finiteDimensional)⟩
  have pos := (corner_inside T (f t)).mp hD
  have mt : 0 < m t := lt_of_le_of_ne (le_min (pos 0) (pos 2)) (fun he =>
    disjoint_left.mp nocross op (corner_roof T _ pos he.symm))
  have ht0 : 0 ≤ h t := pos 1
  have ex : ∃ e : ℝ, (e = 0 ∨ e = 1) ∧ 0 ≤ h e ∧ f e ∉ convexHull ℝ {T.points 0,T.points 1,T.points 2} := by
    rcases er with e | e
    · subst r; exact ⟨0,Or.inl rfl,by simpa [h,f,b] using high,by simpa [f] using failed⟩
    · obtain rfl := mem_singleton_iff.mp e
      exact ⟨1,Or.inr rfl,by simpa [h,f,b] using high,by simpa [f] using failed⟩
  obtain ⟨e,he,heigh,hout⟩ := ex
  have me : m e < 0 := lt_of_not_ge fun hm => hout ((corner_inside T _).mpr (by
    intro i
    change 0 ≤ min _ _ at hm
    fin_cases i
    · exact (le_min_iff.mp hm).1
    · exact heigh
    · exact (le_min_iff.mp hm).2))
  obtain ⟨s,hs,zero,hh⟩ := cross_before_endpoint m h ht mt ht0 he me heigh
  have nz : 0 ≤ min (b.coord 0 (f s)) (b.coord 2 (f s)) := zero.ge
  apply disjoint_left.mp nocross (openSegment_eq_image_lineMap ℝ x y ▸ mem_image_of_mem f hs)
  apply corner_roof T _ _ zero
  intro i
  fin_cases i
  · exact (le_min_iff.mp nz).1
  · exact hh
  · exact (le_min_iff.mp nz).2

private theorem high_endpoint (T : Affine.Triangle ℝ Plane) (x y : Plane)
    (nocross : Disjoint (openSegment ℝ x y)
      (segment ℝ (T.points 0) (T.points 1) ∪ segment ℝ (T.points 1) (T.points 2)))
    {z : Plane} (hz : z ∈ segment ℝ x y) (hd : z ∈ convexHull ℝ {T.points 0,T.points 1,T.points 2}) :
    ∃ r ∈ ({x,y} : Set Plane), r ∈ convexHull ℝ {T.points 0,T.points 1,T.points 2} ∧
      (cornerBasis T).coord 1 z ≤ (cornerBasis T).coord 1 r := by
  by_cases hx : z = x
  · subst z; exact ⟨x,Or.inl rfl,hd,le_rfl⟩
  by_cases hy : z = y
  · subst z; exact ⟨y,Or.inr rfl,hd,le_rfl⟩
  let H := (cornerBasis T).coord 1
  have v : H z ∈ segment ℝ (H x) (H y) := image_segment ℝ H x y ▸ mem_image_of_mem H hz
  rw [segment_eq_uIcc] at v
  have nonneg := (corner_inside T z).mp hd 1
  have trapped {r : Plane} := endpoint_trapped T x y nocross (mem_openSegment_of_ne_left_right (Ne.symm hx) (Ne.symm hy) hz) hd (r := r)
  rcases le_max_iff.mp v.2 with a | a
  · exact ⟨x,Or.inl rfl,trapped (Or.inl rfl) (nonneg.trans a),a⟩
  · exact ⟨y,Or.inr rfl,trapped (Or.inr rfl) (nonneg.trans a),a⟩

/-- For a remaining edge of a simple polygon, an empty triangle may be
checked at its vertices. The open edge already misses the two polygon sides
of the candidate ear by simplicity. -/
theorem edge_clear_of_vertex_test (T : Affine.Triangle ℝ Plane) (x y : Plane)
    (ends : ∀ r ∈ ({x,y} : Set Plane), r ∈ convexHull ℝ {T.points 0,T.points 1,T.points 2} →
      r ∈ ({T.points 0,T.points 2} : Set Plane))
    (outside : x ∉ convexHull ℝ {T.points 0,T.points 1,T.points 2} ∨
      y ∉ convexHull ℝ {T.points 0,T.points 1,T.points 2})
    (nocross : Disjoint (openSegment ℝ x y)
      (segment ℝ (T.points 0) (T.points 1) ∪ segment ℝ (T.points 1) (T.points 2))) :
    segment ℝ x y ∩ convexHull ℝ {T.points 0,T.points 1,T.points 2} ⊆ {T.points 0,T.points 2} := by
  let b := cornerBasis T
  let D := convexHull ℝ {T.points 0,T.points 1,T.points 2}
  have bottom (r : Plane) (hr : r ∈ ({x,y} : Set Plane)) (hd : r ∈ D) : b.coord 1 r = 0 := by
    rcases ends r hr hd with h | h
    · change r = b 0 at h
      rw [h, b.coord_apply_ne (by decide : (1:Fin 3) ≠ 0)]
    · have hr' : r = b 2 := mem_singleton_iff.mp h
      rw [hr', b.coord_apply_ne (by decide : (1:Fin 3) ≠ 2)]
  rintro z ⟨hz,hD⟩
  by_cases hx : z = x
  · subst z; exact ends _ (Or.inl rfl) hD
  by_cases hy : z = y
  · subst z; exact ends _ (Or.inr rfl) hD
  exfalso
  have op := mem_openSegment_of_ne_left_right (Ne.symm hx) (Ne.symm hy) hz
  have trapped {r : Plane} := endpoint_trapped T x y nocross op hD (r := r)
  have pos := (corner_inside T z).mp hD 1
  let H := b.coord 1
  change 0 ≤ H z at pos
  have mapped : H z ∈ openSegment ℝ (H x) (H y) := image_openSegment ℝ H x y ▸ mem_image_of_mem H op
  rcases outside with hxout | hyout
  · have xn : H x < 0 := lt_of_not_ge (fun hh => hxout (trapped (Or.inl rfl) hh))
    have yp : 0 < H y := by
      by_contra! le
      rcases mapped with ⟨s,t,hs,ht,_,eq⟩
      change s * H x + t * H y = H z at eq
      linarith only [pos, eq, mul_neg_of_pos_of_neg hs xn, mul_nonpos_of_nonneg_of_nonpos ht.le le]
    exact yp.ne' (bottom y (Or.inr rfl) (trapped (Or.inr rfl) yp.le))
  · have yn : H y < 0 := lt_of_not_ge (fun hh => hyout (trapped (Or.inr rfl) hh))
    have xp : 0 < H x := by
      by_contra! le
      rcases mapped with ⟨s,t,hs,ht,_,eq⟩
      change s * H x + t * H y = H z at eq
      linarith only [pos, eq, mul_neg_of_pos_of_neg ht yn, mul_nonpos_of_nonneg_of_nonpos hs.le le]
    exact xp.ne' (bottom x (Or.inl rfl) (trapped (Or.inl rfl) xp.le))

namespace SimplePolygonVertices

/-- The union of all edges apart from the two sides at vertex 1. -/
def remainder {n : ℕ} (P : SimplePolygonVertices E (n+4)) : Set E :=
  ⋃ j : Fin (n+2), P.edge ⟨j.val+2, by omega⟩

private theorem trace_split {n : ℕ} (P : SimplePolygonVertices E (n+4)) :
    P.trace = P.remainder ∪ (P.edge 0 ∪ P.edge 1) := by
  ext z
  constructor
  · intro hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    if h : i.val = 0 then
      exact Or.inr (Or.inl ((show i = 0 from Fin.ext h) ▸ hi))
    else if h' : i.val = 1 then
      exact Or.inr (Or.inr ((show i = 1 from Fin.ext h') ▸ hi))
    else
      let j : Fin (n+2) := ⟨i.val-2,by omega⟩
      have ij : (⟨j.val+2,by omega⟩ : Fin (n+4)) = i := Fin.ext (by dsimp [j]; omega)
      exact Or.inl (mem_iUnion.mpr ⟨j, by rwa [ij]⟩)
  · rintro (hh | hh | hh)
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hh
      exact mem_iUnion.mpr ⟨_,hj⟩
    · exact mem_iUnion.mpr ⟨0,hh⟩
    · exact mem_iUnion.mpr ⟨1,hh⟩

private theorem closed_edge {n : ℕ} (P : SimplePolygonVertices E n) (i : Fin n) :
    IsClosed (P.edge i) := by
  rw [edge, segment_eq_image_lineMap]
  exact (isCompact_Icc.image (AffineMap.lineMap_continuous ..)).isClosed

/-- An empty-corner test over the finite vertex list gives the full
intersection condition used by `EarDecomposition.attach`. -/
theorem clear_corner_of_vertices {n : ℕ} (P : SimplePolygonVertices Plane (n+4))
    (T : Affine.Triangle ℝ Plane) (a : T.points 0 = P.vertex 0) (b : T.points 1 = P.vertex 1)
    (c : T.points 2 = P.vertex 2)
    (empty : ∀ j : Fin (n+4), 3 ≤ j.val →
      P.vertex j.castSucc ∉ convexHull ℝ {T.points 0,T.points 1,T.points 2}) :
    P.remainder ∩ convexHull ℝ {T.points 0,T.points 1,T.points 2} ⊆ {T.points 0,T.points 2} := by
  rintro z ⟨hz,hT⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp hz
  let k : Fin (n+4) := ⟨j.val+2, by omega⟩
  have lo : 2 ≤ k.val := by dsimp [k]; omega
  have tag (v : Fin (n+5)) (hv : 2 ≤ v.val)
      (inT : P.vertex v ∈ convexHull ℝ {T.points 0,T.points 1,T.points 2}) :
      P.vertex v ∈ ({T.points 0,T.points 2} : Set Plane) := by
    if last : v.val = n+4 then
      have e : v = Fin.last (n+4) := Fin.ext last
      exact Or.inl (e ▸ P.closed.trans a.symm)
    else if two : v.val = 2 then
      exact Or.inr ((show v = 2 from Fin.ext two) ▸ c.symm)
    else
      let i : Fin (n+4) := ⟨v.val,by omega⟩
      exact (empty i (by dsimp [i]; omega) inT).elim
  apply edge_clear_of_vertex_test T (P.vertex k.castSucc) (P.vertex k.succ) _ _ _ ⟨hj,hT⟩
  · rintro r (e | e) inside
    · exact e ▸ tag _ lo (e ▸ inside)
    · obtain rfl := mem_singleton_iff.mp e
      exact tag _ (by change 2 ≤ k.val+1; omega) inside
  · if two : k.val = 2 then
      right
      let i : Fin (n+4) := ⟨3,by omega⟩
      have e : k.succ = i.castSucc := Fin.ext (by change k.val+1 = 3; omega)
      exact e ▸ empty i (le_refl 3)
    else
      exact Or.inl (empty k (by omega))
  · rw [a,b,c]
    exact Disjoint.union_right (P.separate k 0 (fun h => by have := congrArg Fin.val h; change k.val = 0 at this; omega))
      (P.separate k 1 (fun h => by have := congrArg Fin.val h; change k.val = 1 at this; omega))

theorem attach_corner_of_vertices {n : ℕ} (P : SimplePolygonVertices Plane (n+4))
    (T : Affine.Triangle ℝ Plane) (a : T.points 0 = P.vertex 0) (b : T.points 1 = P.vertex 1)
    (c : T.points 2 = P.vertex 2)
    (empty : ∀ j : Fin (n+4), 3 ≤ j.val →
      P.vertex j.castSucc ∉ convexHull ℝ {T.points 0,T.points 1,T.points 2})
    (smaller : EarDecomposition (P.remainder ∪ segment ℝ (P.vertex 0) (P.vertex 2))) :
    EarDecomposition P.trace := by
  have ear := EarDecomposition.attach T P.remainder (isClosed_iUnion_of_finite (fun _ => closed_edge P _))
    (clear_corner_of_vertices P T a b c empty) (a ▸ c ▸ smaller)
  rw [a,b,c] at ear
  exact P.trace_split ▸ ear

end SimplePolygonVertices

namespace SimplePolygonVertices

/-- Index in the original polygon after erasing vertex 1. -/
def skipCorner {m : ℕ} (i : Fin (m+1)) : Fin (m+2) :=
  ⟨if i.val = 0 then 0 else i.val+1, by split <;> omega⟩

private theorem skipCorner_inj {m : ℕ} : Injective (skipCorner (m := m)) := by
  intro i j h
  have e := congrArg Fin.val h
  change (if i.val = 0 then 0 else i.val+1) = (if j.val = 0 then 0 else j.val+1) at e
  apply Fin.ext
  split_ifs at e <;> omega

/-- Delete vertex 1. Disjointness of the new diagonal from the remaining
edges, except at its endpoints, suffices to produce a smaller *simple* polygon. -/
theorem delete_clear_diagonal {n : ℕ} (P : SimplePolygonVertices E (n+4))
    (clear : P.remainder ∩ segment ℝ (P.vertex 0) (P.vertex 2) ⊆ {P.vertex 0,P.vertex 2}) :
    ∃ Q : SimplePolygonVertices E (n+3),
      (∀ i, Q.vertex i = P.vertex (skipCorner i)) ∧
      Q.trace = P.remainder ∪ segment ℝ (P.vertex 0) (P.vertex 2) := by
  let v (i : Fin (n+4)) := P.vertex (skipCorner i)
  have ab : P.vertex 0 ≠ P.vertex 2 :=
    P.distinct.ne (show (0 : Fin (n+4)) ≠ 2 by intro h; have := congrArg Fin.val h; change 0 = 2 at this; omega)
  have ids (i : Fin (n+3)) (pos : i ≠ 0) :
      v i.castSucc = P.vertex i.succ.castSucc ∧ v i.succ = P.vertex i.succ.succ := by
    have h : i.val ≠ 0 := fun he => pos (Fin.ext he)
    exact ⟨congrArg P.vertex (Fin.ext (if_neg h)), congrArg P.vertex (Fin.ext (by simp [skipCorner]))⟩
  have inRem (i : Fin (n+3)) (hi : i ≠ 0) : P.edge i.succ ⊆ P.remainder := by
    let j : Fin (n+2) := ⟨i.val-1, by omega⟩
    have pos : i.val ≠ 0 := fun e => hi (Fin.ext e)
    have e : (⟨j.val+2,by omega⟩ : Fin (n+4)) = i.succ :=
      Fin.ext (by dsimp [j]; omega)
    intro z hz
    exact mem_iUnion.mpr ⟨j, by rwa [e]⟩
  let Q : SimplePolygonVertices E (n+3) := {
    vertex := v
    positive := by omega
    closed := (congrArg P.vertex (show skipCorner (Fin.last (n+3)) = Fin.last (n+4) by
      apply Fin.ext; simp [skipCorner])).trans P.closed
    distinct := fun _ _ h => skipCorner_inj (P.distinct h)
    proper := by
      intro i
      by_cases h : i = 0
      · subst i; exact ab
      · rw [(ids i h).1, (ids i h).2]; exact P.proper _
    separate := by
      intro i j hij
      by_cases hi : i = 0
      · subst i
        rw [(ids j (Ne.symm hij)).1, (ids j (Ne.symm hij)).2]
        apply disjoint_left.mpr
        intro z hz hj
        change z ∈ openSegment ℝ (P.vertex 0) (P.vertex 2) at hz
        rcases clear ⟨inRem j (Ne.symm hij) hj, openSegment_subset_segment _ _ _ hz⟩ with e | e
        · exact ab (left_mem_openSegment_iff.mp (e ▸ hz))
        · exact ab (right_mem_openSegment_iff.mp ((mem_singleton_iff.mp e) ▸ hz))
      rw [(ids i hi).1,(ids i hi).2]
      by_cases hj : j = 0
      · subst j
        apply disjoint_left.mpr
        intro z hz hbase
        rcases clear ⟨inRem i hi (openSegment_subset_segment _ _ _ hz),hbase⟩ with e | e
        · exact P.vertex_notMem_openEdge 0 i.succ (e ▸ hz)
        · exact P.vertex_notMem_openEdge 2 i.succ ((mem_singleton_iff.mp e) ▸ hz)
      rw [(ids j hj).1,(ids j hj).2]
      exact P.separate _ _ (fun h => hij (Fin.succ_injective _ h)) }
  have edge_eq (i : Fin (n+3)) (hi : i ≠ 0) : Q.edge i = P.edge i.succ := by
    change segment ℝ (v i.castSucc) (v i.succ) = _
    rw [(ids i hi).1,(ids i hi).2]; rfl
  refine ⟨Q,fun _ => rfl, Subset.antisymm ?_ ?_⟩
  · rintro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    by_cases h : i = 0
    · subst i; exact Or.inr hi
    · exact Or.inl (inRem i h (edge_eq i h ▸ hi))
  · rintro z (hz | hz)
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hz
      let i : Fin (n+3) := j.succ
      refine mem_iUnion.mpr ⟨i, ?_⟩
      rw [edge_eq i (Fin.succ_ne_zero _)]
      exact hj
    · exact mem_iUnion.mpr ⟨0,hz⟩

/-- The induction step uses only a noncollinear corner and finitely many
point-in-triangle tests. Its output includes the smaller simple polygon. -/
theorem clip_empty_corner {n : ℕ} (P : SimplePolygonVertices Plane (n+4))
    (turn : ¬Collinear ℝ ({P.vertex 0,P.vertex 1,P.vertex 2} : Set Plane))
    (empty : ∀ j : Fin (n+4), 3 ≤ j.val →
      P.vertex j.castSucc ∉ convexHull ℝ {P.vertex 0,P.vertex 1,P.vertex 2}) :
    ∃ Q : SimplePolygonVertices Plane (n+3),
      (∀ i, Q.vertex i = P.vertex (skipCorner i)) ∧
      Q.trace = P.remainder ∪ segment ℝ (P.vertex 0) (P.vertex 2) ∧
      (EarDecomposition Q.trace → EarDecomposition P.trace) := by
  let T : Affine.Triangle ℝ Plane := ⟨![P.vertex 0,P.vertex 1,P.vertex 2], affineIndependent_iff_not_collinear_set.mpr turn⟩
  have base : segment ℝ (P.vertex 0) (P.vertex 2) ⊆ convexHull ℝ {T.points 0,T.points 1,T.points 2} :=
    segment_subset_convexHull (mem_insert ..) (by exact Or.inr (Or.inr rfl))
  obtain ⟨Q,verts,hq⟩ := P.delete_clear_diagonal ((inter_subset_inter_right _ base).trans
    (P.clear_corner_of_vertices T rfl rfl rfl empty))
  exact ⟨Q,verts,hq,fun h => P.attach_corner_of_vertices T rfl rfl rfl empty (hq ▸ h)⟩

end SimplePolygonVertices

namespace SimplePolygonVertices

open Fin.NatCast in
/-- Rechoose the initial vertex of a cyclic list without changing its trace. -/
theorem rotate {n : ℕ} (P : SimplePolygonVertices E n) (k : Fin n) :
    ∃ Q : SimplePolygonVertices E n, Q.trace = P.trace ∧
      ∀ i : Fin n, Q.vertex i.castSucc = P.vertex (i+k).castSucc := by
  letI : NeZero n := ⟨P.positive.ne'⟩
  let v (i : Fin n) := P.vertex i.castSucc
  have wrap (j : Fin (n+1)) : P.vertex j = v (j.val : Fin n) := by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa [v] using P.closed
    · simp [v]
  have next (i : Fin n) : P.vertex i.succ = v (i+1) := by simpa using wrap i.succ
  let u (j : Fin (n+1)) := v ((j.val : Fin n) + k)
  have left (i : Fin n) : u i.castSucc = P.vertex (i+k).castSucc := by simp [u,v]
  have right (i : Fin n) : u i.succ = P.vertex (i+k).succ := by
    rw [next]; simp [u, add_right_comm]
  let Q : SimplePolygonVertices E n := {
    vertex := u
    positive := P.positive
    closed := by simp [u]
    distinct := by
      intro i j h
      change u i.castSucc = u j.castSucc at h
      rw [left i, left j] at h
      exact add_right_cancel (P.distinct h)
    proper := fun i => by rw [left i,right i]; exact P.proper _
    separate := fun i j h => by rw [left i,right i,left j,right j]; exact P.separate _ _ (fun e => h (add_right_cancel e)) }
  have edges (i : Fin n) : Q.edge i = P.edge (i+k) := congrArg₂ (segment ℝ) (left i) (right i)
  refine ⟨Q, ?_, left⟩
  ext z
  constructor
  · intro hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨i+k,edges i ▸ hi⟩
  · intro hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨i-k,by rw [edges,sub_add_cancel]; exact hi⟩

/-- A finite family of distinct planar vertices has a member outside the
convex hull of the others, by strict separation with a linear functional. -/
private theorem exposed_vertex {n : ℕ} (hn : 0 < n) (v : Fin n → Plane) (hv : Injective v) :
    ∃ k : Fin n, v k ∉ convexHull ℝ (v '' ({k}ᶜ : Set (Fin n))) := by
  classical
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨k,_,largest⟩ := Finset.exists_max_image Finset.univ (fun i => ‖v i‖) Finset.univ_nonempty
  let L := (innerSL ℝ (v k)).toLinearMap.toAffineMap
  have peak (i : Fin n) (h : i ≠ k) : L (v i) < L (v k) := by
    change inner ℝ (v k) (v i) < inner ℝ (v k) (v k)
    rw [real_inner_self_eq_norm_sq]
    have pos : 0 < ‖v k - v i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hv.ne (Ne.symm h)))
    have sq := norm_sub_sq_real (v k) (v i)
    have le := largest i (Finset.mem_univ _)
    nlinarith [sq_pos_of_pos pos, sq_le_sq' ((neg_nonpos.mpr (norm_nonneg _)).trans (norm_nonneg _)) le]
  refine ⟨k, fun h => (lt_irrefl (L (v k))) (?_ : v k ∈ L ⁻¹' Iio (L (v k)))⟩
  exact convexHull_min (by rintro _ ⟨i,hi,rfl⟩; exact peak i hi) ((convex_Iio _).affine_preimage L) h

private theorem quad_with_last_out (P : SimplePolygonVertices Plane 4) :
    ∃ Q : SimplePolygonVertices Plane 4, Q.trace = P.trace ∧
      Q.vertex 3 ∉ convexHull ℝ {Q.vertex 0,Q.vertex 1,Q.vertex 2} := by
  let v (i : Fin 4) := P.vertex i.castSucc
  obtain ⟨d,hd⟩ := exposed_vertex (by decide : 0 < 4) v P.distinct
  let k := d+1
  obtain ⟨Q,hq,q⟩ := P.rotate k
  have val (i : Fin 4) : Q.vertex i.castSucc = v (i+k) := q i
  have final : (3 : Fin 4)+k = d := by dsimp [k]; fin_cases d <;> decide
  have other (i : Fin 4) (h : i ≠ 3) : Q.vertex i.castSucc ∈ v '' ({d}ᶜ : Set (Fin 4)) :=
    ⟨i+k, fun e => h (add_right_cancel (e.trans final.symm)), (val _).symm⟩
  refine ⟨Q,hq,fun h => hd ?_⟩
  have subset : ({Q.vertex 0,Q.vertex 1,Q.vertex 2} : Set Plane) ⊆ v '' ({d}ᶜ : Set (Fin 4)) := by
    rintro z (e | e | e)
    · exact e ▸ other 0 (by decide)
    · exact e ▸ other 1 (by decide)
    · exact (mem_singleton_iff.mp e) ▸ other 2 (by decide)
  have he : Q.vertex 3 = v d := (val 3).trans (congrArg v final)
  exact he ▸ convexHull_mono subset h

end SimplePolygonVertices

namespace SimplePolygonVertices

/-- A collinear middle vertex can be erased and the smaller polygon still
satisfies all the simplicity conditions. The trace as a set is unchanged. -/
theorem delete_flat_corner {n : ℕ} (P : SimplePolygonVertices E (n+4))
    (flat : Collinear ℝ ({P.vertex 0,P.vertex 1,P.vertex 2} : Set E)) :
    ∃ Q : SimplePolygonVertices E (n+3), (∀ i, Q.vertex i = P.vertex (skipCorner i)) ∧ Q.trace = P.trace := by
  let a := P.vertex 0
  let b := P.vertex 1
  let c := P.vertex 2
  have ac : a ≠ c := P.distinct.ne (show (0 : Fin (n+4)) ≠ 2 by intro h; have := congrArg Fin.val h; change 0 = 2 at this; omega)
  have merge : P.edge 0 ∪ P.edge 1 = segment ℝ a c :=
    P.collinear_corner ⟨0,rfl,rfl⟩ ⟨1,rfl,rfl⟩ ac flat
  have notb (k : Fin (n+4)) (lo : 2 ≤ k.val) : b ∉ P.edge k := by
    intro h
    apply P.vertex_notMem_openEdge 1 k
    apply mem_openSegment_of_ne_left_right _ _ h
    · exact P.distinct.ne (show k ≠ 1 by intro eq; have := congrArg Fin.val eq; change k.val = 1 at this; omega)
    · by_cases last : k.succ = Fin.last (n+4)
      · rw [last,P.closed]
        exact P.proper 0
      · have ne : k.val+1 ≠ n+4 := fun eq => last (Fin.ext eq)
        let j : Fin (n+4) := ⟨k.val+1,by omega⟩
        exact P.distinct.ne (show j ≠ 1 by intro eq; have := congrArg Fin.val eq; change k.val+1 = 1 at this; omega)
  have clear : P.remainder ∩ segment ℝ a c ⊆ {a,c} := by
    rintro z ⟨hz,inBase⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp hz
    let k : Fin (n+4) := ⟨j.val+2,by omega⟩
    have lo : 2 ≤ k.val := by dsimp [k]; omega
    have ne0 : (0 : Fin (n+4)) ≠ k := by intro eq; have := congrArg Fin.val eq; change 0 = k.val at this; omega
    have ne1 : (1 : Fin (n+4)) ≠ k := by intro eq; have := congrArg Fin.val eq; change 1 = k.val at this; omega
    have different : z ≠ b := fun e => notb k lo (e ▸ hj)
    rw [← merge] at inBase
    rcases inBase with h | h
    · by_cases e : z = a
      · exact Or.inl e
      · exact (disjoint_left.mp (P.separate 0 k ne0)
          (mem_openSegment_of_ne_left_right (Ne.symm e) (Ne.symm different) h) hj).elim
    · by_cases e : z = c
      · exact Or.inr e
      · exact (disjoint_left.mp (P.separate 1 k ne1)
          (mem_openSegment_of_ne_left_right (Ne.symm different) (Ne.symm e) h) hj).elim
  obtain ⟨Q,hv,hq⟩ := P.delete_clear_diagonal clear
  exact ⟨Q,hv,hq.trans ((congrArg (P.remainder ∪ ·) merge.symm).trans P.trace_split.symm)⟩

/-- The finite selection statement for a single polygon. Cyclic indexing
lets the chosen corner straddle the originally designated initial vertex. -/
def HasRemovableCorner {n : ℕ} (P : SimplePolygonVertices Plane (n+4)) : Prop :=
  ∃ k : Fin (n+4), let v := fun i : Fin (n+4) => P.vertex (i+k).castSucc
    Collinear ℝ ({v 0,v 1,v 2} : Set Plane) ∨
    ∀ i : Fin (n+4), 3 ≤ i.val → v i ∉ convexHull ℝ {v 0,v 1,v 2}

theorem reduce_of_removable_corner {n : ℕ} (P : SimplePolygonVertices Plane (n+4))
    (corner : P.HasRemovableCorner) :
    ∃ Q : SimplePolygonVertices Plane (n+3), EarDecomposition Q.trace → EarDecomposition P.trace := by
  obtain ⟨k,hk⟩ := corner
  obtain ⟨R,traceR,vertices⟩ := P.rotate k
  let S : Set Plane := {R.vertex 0,R.vertex 1,R.vertex 2}
  have equiv : S = {P.vertex ((0:Fin (n+4))+k).castSucc, P.vertex ((1:Fin (n+4))+k).castSucc,
      P.vertex ((2:Fin (n+4))+k).castSucc} := by
    change {R.vertex (0 : Fin (n+4)).castSucc, R.vertex (1 : Fin (n+4)).castSucc,
      R.vertex (2 : Fin (n+4)).castSucc} = _
    rw [vertices,vertices,vertices]
  by_cases flat : Collinear ℝ S
  · obtain ⟨Q,_,hq⟩ := R.delete_flat_corner flat
    exact ⟨Q, fun h => hq.trans traceR ▸ h⟩
  · have empty := hk.resolve_left (equiv ▸ flat)
    obtain ⟨Q,_,_,reduce⟩ := R.clip_empty_corner flat (fun j hj => by
      change R.vertex j.castSucc ∉ convexHull ℝ S
      rw [vertices,equiv]; exact empty j hj)
    exact ⟨Q,fun h => traceR ▸ reduce h⟩


/-- Every simple quadrilateral admits an ear decomposition, including when
a vertex lies on the straight edge between its two neighbours. -/
theorem ears_of_four (P : SimplePolygonVertices Plane 4) : EarDecomposition P.trace := by
  obtain ⟨R,hr,out⟩ := quad_with_last_out P
  have corner : R.HasRemovableCorner := by
    refine ⟨0,Or.inr ?_⟩
    intro i hi
    have h : i = 3 := Fin.ext (by change i.val = 3; omega)
    subst i
    simpa using out
  obtain ⟨Q,step⟩ := R.reduce_of_removable_corner corner
  exact hr ▸ step Q.ears_of_three

private theorem adjacent_pair_or_two :
    ∀ s : Finset (Fin 5), (∃ k : Fin 5, 3+k ∈ s ∧ 4+k ∈ s) ∨
      ∃ i j : Fin 5, ∀ k ∈ s, k = i ∨ k = j := by decide

/-- A simple pentagon has a removable corner. If the hull has at least three
extreme vertices, two are cyclically adjacent. The other three then form
the candidate triangle. If the hull has at most two extreme vertices, the
pentagon is collinear. -/
theorem five_has_removable_corner (P : SimplePolygonVertices Plane 5) : P.HasRemovableCorner := by
  classical
  let v (i : Fin 5) := P.vertex i.castSucc
  let K := convexHull ℝ (range v)
  let s := Finset.univ.filter (fun i => v i ∈ K.extremePoints ℝ)
  have marked (i : Fin 5) : i ∈ s ↔ v i ∈ K.extremePoints ℝ := by simp [s]
  have cv : Convex ℝ K := convex_convexHull ..
  have inK (i : Fin 5) : v i ∈ K := subset_convexHull _ _ (mem_range_self _)
  rcases adjacent_pair_or_two s with ⟨k,k3,k4⟩ | ⟨i,j,few⟩
  · refine ⟨k, Or.inr ?_⟩
    intro r hr
    have ext : v (r+k) ∈ K.extremePoints ℝ := by
      have either : r = 3 ∨ r = 4 := by
        have : r.val = 3 ∨ r.val = 4 := by omega
        exact this.imp Fin.ext Fin.ext
      exact (marked _).mp (either.elim (fun e => e ▸ k3) (fun e => e ▸ k4))
    have different (p : Fin 5) (lt : p.val < 3) : v (p+k) ≠ v (r+k) := by
      intro eq
      have eq' : p = r := add_right_cancel (P.distinct eq)
      omega
    have sub : ({v (0+k),v (1+k),v (2+k)} : Set Plane) ⊆ K \ {v (r+k)} := by
      rintro z (e | e | e)
      · exact e ▸ ⟨inK _, different 0 (by decide)⟩
      · exact e ▸ ⟨inK _, different 1 (by decide)⟩
      · exact (mem_singleton_iff.mp e) ▸ ⟨inK _, different 2 (by decide)⟩
    exact fun h => ((cv.mem_extremePoints_iff_mem_diff_convexHull_diff.mp ext).2) (convexHull_mono sub h)
  · have ext := extremePoints_convexHull_subset (𝕜 := ℝ) (A := range v)
    have subset : K.extremePoints ℝ ⊆ ({v i,v j} : Set Plane) := by
      intro x hx
      obtain ⟨k,rfl⟩ := ext hx
      rcases few k ((marked k).mpr hx) with h | h
      · exact Or.inl (congrArg v h)
      · exact Or.inr (congrArg v h)
    have finite : (K.extremePoints ℝ).Finite := (Set.finite_range v).subset ext
    have compact : IsCompact K := (Set.finite_range v).isCompact_convexHull ℝ
    have generate := closure_convexHull_extremePoints compact cv
    rw [(finite.isClosed_convexHull ℝ).closure_eq] at generate
    have line (r : Fin 5) : v r ∈ affineSpan ℝ ({v i,v j} : Set Plane) := by
      have hr : v r ∈ convexHull ℝ (K.extremePoints ℝ) := by rw [generate]; exact inK r
      exact convexHull_subset_affineSpan _ (convexHull_mono subset hr)
    refine ⟨0,Or.inl ?_⟩
    simpa using collinear_triple_of_mem_affineSpan_pair (line 0) (line 1) (line 2)

theorem ears_of_five (P : SimplePolygonVertices Plane 5) : EarDecomposition P.trace := by
  obtain ⟨Q,step⟩ := P.reduce_of_removable_corner P.five_has_removable_corner
  exact step Q.ears_of_four

/-- Convex independence of the vertices provides the empty-corner test at
every stage, regardless of the number of vertices. -/
theorem ears_of_convexIndependent {n : ℕ} (P : SimplePolygonVertices Plane n)
    (indep : ConvexIndependent ℝ (fun i : Fin n => P.vertex i.castSucc)) : EarDecomposition P.trace := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have bound := P.three_le
    match n with
    | 0 | 1 | 2 => omega
    | 3 => exact P.ears_of_three
    | m+4 =>
      let v (i : Fin (m+4)) := P.vertex i.castSucc
      have empty (i : Fin (m+4)) (hi : 3 ≤ i.val) :
          v i ∉ convexHull ℝ {P.vertex 0,P.vertex 1,P.vertex 2} := by
        have eq : v '' ({0,1,2} : Set (Fin (m+4))) = {P.vertex 0,P.vertex 1,P.vertex 2} := by
          simp only [image_insert_eq, image_singleton]; rfl
        rw [← eq]
        intro h
        have mem := (indep.mem_convexHull_iff _ i).mp h
        rcases mem with h | h | h
        · have := congrArg Fin.val h; change i.val = 0 at this; omega
        · have := congrArg Fin.val h; change i.val = 1 at this; omega
        · have := congrArg Fin.val (mem_singleton_iff.mp h); change i.val = 2 at this; omega
      have step (Q : SimplePolygonVertices Plane (m+3)) (hv : ∀ i, Q.vertex i = P.vertex (skipCorner i)) :
          EarDecomposition Q.trace := by
        apply ih _ (by omega) Q
        have inherit := indep.comp_embedding (⟨skipCorner,skipCorner_inj⟩ : Fin (m+3) ↪ Fin (m+4))
        exact (show (fun i : Fin (m+3) => Q.vertex i.castSucc) =
          (fun i : Fin (m+4) => P.vertex i.castSucc) ∘ skipCorner from funext (fun i => hv i.castSucc)) ▸ inherit
      by_cases flat : Collinear ℝ ({P.vertex 0,P.vertex 1,P.vertex 2} : Set Plane)
      · obtain ⟨Q,hv,hq⟩ := P.delete_flat_corner flat
        exact hq ▸ step Q hv
      · obtain ⟨Q,hv,_,lift⟩ := P.clip_empty_corner flat empty
        exact lift (step Q hv)

/-- General induction. Only the existence of a removable corner starting at
six edges is required; the cases with three to five edges are unconditional. -/
theorem ears_of_selection
    (select : ∀ n (Q : SimplePolygonVertices Plane (n+6)), Q.HasRemovableCorner)
    {n : ℕ} (P : SimplePolygonVertices Plane n) : EarDecomposition P.trace := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have min := P.three_le
    match n with
    | 0 | 1 | 2 => omega
    | 3 => exact P.ears_of_three
    | 4 => exact P.ears_of_four
    | 5 => exact P.ears_of_five
    | m+6 =>
      obtain ⟨Q,step⟩ := P.reduce_of_removable_corner (select m P)
      exact step (ih _ (by omega) Q)

end SimplePolygonVertices

/-- From the finite planar selection lemma to the original parametrized-loop
statement. All reductions preserve the set on which the ear proof is required. -/
theorem polygonal_loop_ears_of_selection
    (select : ∀ n (Q : SimplePolygonVertices Plane (n+6)), Q.HasRemovableCorner)
    {x : Plane} (c : Path x x) (hp : IsPolygonalPath c) (hi : InjOn c (Ico 0 1)) :
    EarDecomposition (range c) := by
  obtain ⟨n,P,hP⟩ := exists_simplePolygonVertices c hp hi
  exact hP ▸ P.ears_of_selection select

namespace SimplePolygonVertices

private theorem coord_of_open {A B z : Plane} {f : Plane →ᵃ[ℝ] ℝ}
    (hz : z ∈ openSegment ℝ A B) (lt : f A < f B) : f A < f z ∧ f z < f B := by
  have hit : f z ∈ openSegment ℝ (f A) (f B) := image_openSegment ℝ f A B ▸ mem_image_of_mem f hz
  rwa [openSegment_eq_Ioo lt] at hit

/-- If the proposed ear contains other vertices, a vertex of maximum
barycentric height provides a diagonal from vertex 1 whose open segment
misses the entire polygon. No choice of an interior region is assumed. -/
theorem diagonal_of_occupied_corner {n : ℕ} (P : SimplePolygonVertices Plane (n+4))
    (turn : ¬Collinear ℝ ({P.vertex 0,P.vertex 1,P.vertex 2} : Set Plane))
    (occupied : ∃ i : Fin (n+4), 3 ≤ i.val ∧ P.vertex i.castSucc ∈
      convexHull ℝ {P.vertex 0,P.vertex 1,P.vertex 2}) :
    ∃ j : Fin (n+4), 3 ≤ j.val ∧ P.vertex j.castSucc ∈ convexHull ℝ {P.vertex 0,P.vertex 1,P.vertex 2} ∧
      Disjoint (openSegment ℝ (P.vertex 1) (P.vertex j.castSucc)) P.trace := by
  classical
  let T : Affine.Triangle ℝ Plane := ⟨![P.vertex 0,P.vertex 1,P.vertex 2], affineIndependent_iff_not_collinear_set.mpr turn⟩
  let b := cornerBasis T
  let H := b.coord 1
  let D := convexHull ℝ {P.vertex 0,P.vertex 1,P.vertex 2}
  let v (i : Fin (n+4)) := P.vertex i.castSucc
  let S := Finset.univ.filter (fun i : Fin (n+4) => 3 ≤ i.val ∧ v i ∈ D)
  have mem (i : Fin (n+4)) : i ∈ S ↔ 3 ≤ i.val ∧ v i ∈ D := by simp [S]
  obtain ⟨i,hi⟩ := occupied
  obtain ⟨j,hj,highest⟩ := Finset.exists_max_image S (fun i => H (v i)) ⟨i,(mem i).mpr hi⟩
  obtain ⟨index,hD⟩ := (mem j).mp hj
  have a0 : b 0 = P.vertex 0 := rfl
  have a1 : b 1 = P.vertex 1 := rfl
  have a2 : b 2 = P.vertex 2 := rfl
  have b0 : H (P.vertex 0) = 0 := by rw [← a0]; exact b.coord_apply_ne (by decide : (1:Fin 3) ≠ 0)
  have b2 : H (P.vertex 2) = 0 := by rw [← a2]; exact b.coord_apply_ne (by decide : (1:Fin 3) ≠ 2)
  have b1 : H (P.vertex 1) = 1 := by rw [← a1]; exact b.coord_apply_eq 1
  have ne (k : Fin (n+4)) (hk : k.val ≤ 2) : v k ≠ v j :=
    P.distinct.ne (fun e => by have eq := congrArg Fin.val e; omega)
  have off : v j ∉ P.edge 0 ∪ P.edge 1 := by
    rintro (h | h)
    · exact P.vertex_notMem_openEdge j.castSucc 0 (mem_openSegment_of_ne_left_right
        (ne 0 (by change 0 ≤ 2; decide)) (ne 1 (by change 1 ≤ 2; decide)) h)
    · exact P.vertex_notMem_openEdge j.castSucc 1 (mem_openSegment_of_ne_left_right
        (ne 1 (by change 1 ≤ 2; decide)) (ne 2 (by change 2 ≤ 2; decide)) h)
  have nonnegative := (corner_inside T (v j)).mp hD
  have p : 0 < min (b.coord 0 (v j)) (b.coord 2 (v j)) :=
    lt_of_le_of_ne (le_min (nonnegative 0) (nonnegative 2)) (fun e => off (corner_roof T _ nonnegative e.symm))
  have sum := b.sum_coord_apply_eq_one (v j)
  rw [Fin.sum_univ_three] at sum
  have below : H (v j) < H (P.vertex 1) := by
    rw [b1]; change b.coord 1 (v j) < 1
    linarith only [sum,(lt_min_iff.mp p).1,(lt_min_iff.mp p).2]
  have bound (r : Fin (n+5)) (hr : 2 ≤ r.val) (h : P.vertex r ∈ D) :
      H (P.vertex r) ≤ H (v j) := by
    by_cases last : r.val = n+4
    · rw [show r = Fin.last (n+4) from Fin.ext last, P.closed,b0]
      exact nonnegative 1
    by_cases two : r.val = 2
    · rw [show r = 2 from Fin.ext two,b2]
      exact nonnegative 1
    let s : Fin (n+4) := ⟨r.val,by omega⟩
    exact highest s ((mem s).mpr ⟨by dsimp [s]; omega,h⟩)
  refine ⟨j,index,hD,disjoint_left.mpr ?_⟩
  intro z hz htrace
  have gt := (coord_of_open (openSegment_symm ℝ (P.vertex 1) (v j) ▸ hz) below).1
  have cv : Convex ℝ D := convex_convexHull ..
  have inD : z ∈ D := cv.segment_subset (subset_convexHull _ _ (Or.inr (Or.inl rfl))) hD
    (openSegment_subset_segment _ _ _ hz)
  have coord_pos (s : Fin 3) (ne1 : s ≠ 1) (atj : 0 < b.coord s (v j)) : 0 < b.coord s z := by
    have be : b.coord s (P.vertex 1) = 0 := by rw [← a1]; exact b.coord_apply_ne ne1
    have lower : b.coord s (P.vertex 1) < b.coord s (v j) := be ▸ atj
    exact be ▸ (coord_of_open hz lower).1
  have hitside (s : Fin 3) (hs : 0 < b.coord s z) (k : Fin (n+4)) (h : z ∈ P.edge k)
      (e1 : b.coord s (v k) = 0) (e2 : b.coord s (P.vertex k.succ) = 0) : False := by
    have hit : b.coord s z ∈ segment ℝ (b.coord s (v k)) (b.coord s (P.vertex k.succ)) :=
      image_segment ℝ (b.coord s) _ _ ▸ mem_image_of_mem (b.coord s) h
    rw [e1,e2,segment_same] at hit
    exact hs.ne' (mem_singleton_iff.mp hit)
  obtain ⟨k,hk⟩ := mem_iUnion.mp htrace
  by_cases zero : k.val = 0
  · obtain rfl : k = 0 := Fin.ext zero
    exact hitside 2 (coord_pos 2 (by decide) (lt_min_iff.mp p).2) 0 hk
      (by change b.coord 2 (P.vertex 0) = 0; rw [← a0]; exact b.coord_apply_ne (by decide : (2:Fin 3) ≠ 0))
      (by change b.coord 2 (P.vertex 1) = 0; rw [← a1]; exact b.coord_apply_ne (by decide : (2:Fin 3) ≠ 1))
  by_cases one : k.val = 1
  · obtain rfl : k = 1 := Fin.ext one
    exact hitside 0 (coord_pos 0 (by decide) (lt_min_iff.mp p).1) 1 hk
      (by change b.coord 0 (P.vertex 1) = 0; rw [← a1]; exact b.coord_apply_ne (by decide : (0:Fin 3) ≠ 1))
      (by change b.coord 0 (P.vertex 2) = 0; rw [← a2]; exact b.coord_apply_ne (by decide : (0:Fin 3) ≠ 2))
  have safe : Disjoint (openSegment ℝ (v k) (P.vertex k.succ)) (P.edge 0 ∪ P.edge 1) :=
    (P.separate k 0 (fun e => zero (congrArg Fin.val e))).union_right
      (P.separate k 1 (fun e => one (congrArg Fin.val e)))
  obtain ⟨r,hr,inside,le⟩ := high_endpoint T (v k) (P.vertex k.succ) safe hk inD
  rcases hr with e | e
  · subst r
    exact gt.not_ge (le.trans (bound k.castSucc (by change 2 ≤ k.val; omega) inside))
  · obtain rfl := mem_singleton_iff.mp e
    exact gt.not_ge (le.trans (bound k.succ (by change 2 ≤ k.val+1; omega) inside))
/-- The trace of the original edges whose indices lie in the half-open
interval from `a` to `b`. -/
def chainTrace {n : ℕ} (P : SimplePolygonVertices E n) (a b : ℕ) : Set E :=
  {z | ∃ i : Fin n, a ≤ i.val ∧ i.val < b ∧ z ∈ P.edge i}

private theorem vertex_indices {n : ℕ} (P : SimplePolygonVertices E n)
    {i j : Fin (n+1)} (h : P.vertex i = P.vertex j) :
    i.val = j.val ∨ i.val = n ∧ j.val = 0 ∨ i.val = 0 ∧ j.val = n := by
  let k : Fin n := ⟨0,P.positive⟩
  have wrap : P.vertex (Fin.last n) = P.vertex k.castSucc := P.closed
  by_cases hi : i.val = n
  · have ei : i = Fin.last n := Fin.ext hi
    by_cases hj : j.val = n
    · exact Or.inl (hi.trans hj.symm)
    · let s : Fin n := ⟨j.val, by omega⟩
      exact Or.inr (Or.inl ⟨hi,(congrArg (fun q : Fin n => q.val) (P.distinct (a₁ := s) (a₂ := k) ((h.symm.trans (ei ▸ wrap)) :
        P.vertex s.castSucc = P.vertex k.castSucc)))⟩)
  by_cases hj : j.val = n
  · let r : Fin n := ⟨i.val,by omega⟩
    have ej : j = Fin.last n := Fin.ext hj
    exact Or.inr (Or.inr ⟨congrArg (fun q : Fin n => q.val) (P.distinct (a₁ := r) (a₂ := k) ((h.trans (ej ▸ wrap)) :
      P.vertex r.castSucc = P.vertex k.castSucc)),hj⟩)
  let r : Fin n := ⟨i.val,by omega⟩
  let s : Fin n := ⟨j.val,by omega⟩
  exact Or.inl (congrArg (fun q : Fin n => q.val) (P.distinct (show P.vertex r.castSucc = P.vertex s.castSucc from h)))

private theorem oldEdge_disjoint_chord {n : ℕ} (P : SimplePolygonVertices E n)
    (i : Fin n) (a b : Fin (n+1))
    (clear : Disjoint (openSegment ℝ (P.vertex a) (P.vertex b)) P.trace) :
    Disjoint (openSegment ℝ (P.vertex i.castSucc) (P.vertex i.succ))
      (segment ℝ (P.vertex a) (P.vertex b)) := by
  apply disjoint_left.mpr
  intro z hz hc
  rw [← insert_endpoints_openSegment] at hc
  rcases hc with rfl | rfl | hc
  · exact P.vertex_notMem_openEdge a i hz
  · exact P.vertex_notMem_openEdge b i hz
  · exact disjoint_left.mp clear hc (mem_iUnion.mpr ⟨i,openSegment_subset_segment _ _ _ hz⟩)

/-- Close a contiguous chain by the segment from its last vertex back to
its first. The hypothesis on the open chord suffices for simplicity. -/
private theorem closeChain {n : ℕ} (P : SimplePolygonVertices E n)
    (a m : ℕ) (hm : 0 < m) (short : m < n) (fits : a+m ≤ n)
    (clear : Disjoint (openSegment ℝ (P.vertex ⟨a,by omega⟩) (P.vertex ⟨a+m,by omega⟩)) P.trace) :
    ∃ Q : SimplePolygonVertices E (m+1),
      (∀ j : Fin (m+1), Q.vertex j.castSucc = P.vertex ⟨a+j.val,by omega⟩) ∧
      Q.edge (Fin.last m) = segment ℝ (P.vertex ⟨a,by omega⟩) (P.vertex ⟨a+m,by omega⟩) ∧
      Q.trace = P.chainTrace a (a+m) ∪ segment ℝ (P.vertex ⟨a,by omega⟩) (P.vertex ⟨a+m,by omega⟩) := by
  let t (j : Fin (m+1)) : Fin (n+1) := ⟨a+j.val,by omega⟩
  let v (j : Fin (m+1)) := P.vertex (t j)
  let u : Fin (m+1+1) → E := Fin.lastCases (v 0) v
  let k (i : Fin m) : Fin n := ⟨a+i.val,by omega⟩
  have distinct : Injective v := by
    intro i j he
    have := P.vertex_indices he
    change a+i.val = a+j.val ∨ a+i.val = n ∧ a+j.val = 0 ∨ a+i.val = 0 ∧ a+j.val = n at this
    exact Fin.ext (by omega)
  have left (i : Fin (m+1)) : u i.castSucc = v i := Fin.lastCases_castSucc ..
  have last : u (Fin.last (m+1)) = v 0 := Fin.lastCases_last ..
  have endEdge : u (Fin.last m).succ = v 0 := last
  have right (i : Fin m) : u i.castSucc.succ = P.vertex (k i).succ := left i.succ
  have start (i : Fin m) : u i.castSucc.castSucc = P.vertex (k i).castSucc := left i.castSucc
  have reverseClear : Disjoint (openSegment ℝ (v (Fin.last m)) (v 0)) P.trace := by
    rw [openSegment_symm]; exact clear
  let Q : SimplePolygonVertices E (m+1) := {
    vertex := u
    positive := Nat.zero_lt_succ _
    closed := last.trans (left 0).symm
    distinct := by intro i j he; exact distinct ((left i).symm.trans (he.trans (left j)))
    proper := by
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [left,endEdge]; exact distinct.ne (fun e => by have := congrArg Fin.val e; change m = 0 at this; omega)
      · rw [start,right]; exact P.proper _
    separate := by
      intro i j
      refine Fin.lastCases ?_ (fun r => ?_) i
      · refine Fin.lastCases (fun h => (h rfl).elim) (fun s _ => ?_) j
        rw [left,endEdge,start,right]
        exact reverseClear.mono_right (subset_iUnion P.edge (k s))
      · refine Fin.lastCases (fun _ => ?_) (fun s h => ?_) j
        · rw [start,right,left,endEdge,segment_symm]
          exact P.oldEdge_disjoint_chord (k r) (t 0) (t (Fin.last m)) clear
        · rw [start,right,start,right]
          exact P.separate _ _ (fun eq => h (congrArg Fin.castSucc (Fin.ext
            (by have := congrArg Fin.val eq; change a+r.val = a+s.val at this; omega)))) }
  have old (j : Fin m) : Q.edge j.castSucc = P.edge (k j) := congrArg₂ (segment ℝ) (start j) (right j)
  have base : Q.edge (Fin.last m) = segment ℝ (v 0) (v (Fin.last m)) :=
    (congrArg₂ (segment ℝ) (left _) last).trans (segment_symm ..)
  refine ⟨Q,left,base,Subset.antisymm ?_ ?_⟩
  · intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    refine Fin.lastCases (fun h => Or.inr (base ▸ h)) (fun j h => Or.inl ?_) i hi
    exact ⟨k j,by dsimp [k]; omega,by dsimp [k]; omega,old j ▸ h⟩
  · rintro z (⟨i,lo,hi,hit⟩ | hz)
    · let j : Fin m := ⟨i.val-a,by omega⟩
      have eq : k j = i := Fin.ext (by dsimp [k,j]; omega)
      exact mem_iUnion.mpr ⟨j.castSucc,by rwa [old,eq]⟩
    · exact mem_iUnion.mpr ⟨Fin.last m,base.symm ▸ hz⟩

private theorem ends_of_common_point {n : ℕ} (P : SimplePolygonVertices E n)
    {i j : Fin n} (ne : i ≠ j) {z : E} (hi : z ∈ P.edge i) (hj : z ∈ P.edge j) :
    ∃ s : Fin (n+1), (s = i.castSucc ∨ s = i.succ) ∧ z = P.vertex s := by
  by_cases h : z = P.vertex i.castSucc
  · exact ⟨_,Or.inl rfl,h⟩
  by_cases h' : z = P.vertex i.succ
  · exact ⟨_,Or.inr rfl,h'⟩
  exact (disjoint_left.mp (P.separate i j ne) (mem_openSegment_of_ne_left_right (Ne.symm h) (Ne.symm h') hi) hj).elim

private theorem chain_inter {n : ℕ} (P : SimplePolygonVertices E n) (k : Fin n) :
    P.chainTrace 0 k.val ∩ P.chainTrace k.val n ⊆ {P.vertex 0,P.vertex k.castSucc} := by
  rintro z ⟨⟨i,_,hi,hit⟩,⟨j,hj,_,touch⟩⟩
  have ne : i ≠ j := fun h => by subst j; omega
  obtain ⟨s,hs,rfl⟩ := P.ends_of_common_point ne hit touch
  obtain ⟨t,ht,he⟩ := P.ends_of_common_point ne.symm touch hit
  have between {r : Fin n} {u : Fin (n+1)} (h : u = r.castSucc ∨ u = r.succ) :
      r.val ≤ u.val ∧ u.val ≤ r.val+1 := by rcases h with rfl | rfl <;> simp
  have is := between hs
  have jt := between ht
  have eq := P.vertex_indices he
  have alt : s.val = 0 ∨ s.val = k.val := by omega
  rcases alt with h | h
  · exact Or.inl (congrArg P.vertex (Fin.ext h : s = 0))
  · exact Or.inr (congrArg P.vertex (Fin.ext h : s = k.castSucc))


/-- Removing the entire closing edge, including its endpoints, leaves a
connected open boundary arc. -/
theorem connected_off_closing_edge {n : ℕ} (P : SimplePolygonVertices E (n+1)) :
    IsConnected (P.trace \ P.edge (Fin.last n)) := by
  let D := P.edge (Fin.last n)
  let s (i : ℕ) : Set E := if h : i < n then P.edge ⟨i,by omega⟩ \ D else ∅
  have minEdges := P.three_le
  have piece (i : ℕ) (hi : i < n) : IsConnected (s i) := by
    let k : Fin (n+1) := ⟨i,by omega⟩
    have opp : k ≠ Fin.last n := fun e => by have h := congrArg Fin.val e; change i = n at h; omega
    have openConn := (convex_openSegment (𝕜 := ℝ) (P.vertex k.castSucc) (P.vertex k.succ)).isConnected
      ⟨_,midpoint_mem_openSegment ..⟩
    rw [show s i = P.edge k \ D from dif_pos hi]
    exact openConn.subset_closure (fun _ h =>
      ⟨openSegment_subset_segment _ _ _ h,disjoint_left.mp (P.separate k _ opp) h⟩)
      (fun _ h => segment_subset_closure_openSegment h.1)
  have joint (i : ℕ) (hi : i < n) (hj : i+1 < n) : (s i ∩ s (i+1)).Nonempty := by
    let k : Fin (n+1) := ⟨i,by omega⟩
    let j : Fin (n+1) := ⟨i+1,by omega⟩
    have off : P.vertex j.castSucc ∉ D := by
      intro mem
      apply P.vertex_notMem_openEdge j.castSucc (Fin.last n)
      apply mem_openSegment_of_ne_left_right _ _ mem
      · apply P.distinct.ne
        intro e; have h := congrArg Fin.val e; change n = i+1 at h; omega
      · change P.vertex (Fin.last (n+1)) ≠ P.vertex j.castSucc
        rw [P.closed]
        exact P.distinct.ne (show (0 : Fin (n+1)) ≠ j by intro e; have h := congrArg Fin.val e; change 0 = i+1 at h; omega)
    rw [show s i = P.edge k \ D from dif_pos hi,show s (i+1) = P.edge j \ D from dif_pos hj]
    exact ⟨P.vertex j.castSucc,⟨right_mem_segment ..,off⟩,⟨left_mem_segment ..,off⟩⟩
  have un : (⋃ i ∈ Iio n, s i) = P.trace \ D := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,h⟩ := mem_iUnion.mp hz
      obtain ⟨hi,mem⟩ := mem_iUnion.mp h
      rw [show s i = _ from dif_pos (show i < n from hi)] at mem
      exact ⟨mem_iUnion.mpr ⟨_,mem.1⟩,mem.2⟩
    · rintro ⟨hz,off⟩
      obtain ⟨i,mem⟩ := mem_iUnion.mp hz
      have lt : i.val < n := by
        by_contra! ge
        have e : i = Fin.last n := Fin.ext (show i.val = n by omega)
        exact off (show z ∈ P.edge (Fin.last n) from e ▸ mem)
      exact mem_iUnion.mpr ⟨i.val,mem_iUnion.mpr ⟨lt,by
        rw [show s i.val = P.edge i \ D from dif_pos lt]; exact ⟨mem,off⟩⟩⟩
  rw [← un]
  exact IsConnected.biUnion_of_chain ⟨0,by change 0 < n; omega⟩ ordConnected_Iio
    (fun i hi => piece i hi) (fun i hi hj => joint i hi hj)


/-- Given the straightening of the first child (from its ear decomposition),
the other open arc lies wholly on one side of its boundary. Both possible
sides are expressed in the same plane chart. -/
theorem side_of_split_of_ears {K L D : Set Plane} (ears : EarDecomposition K)
    (common : K ∩ L = D) (arc : IsPreconnected (L \ D)) :
    ∃ H : Plane ≃ₜ Plane, H '' Metric.sphere 0 1 = K ∧
      ((∀ z ∈ L \ D, ‖H.symm z‖ < 1) ∨ (∀ z ∈ L \ D, 1 < ‖H.symm z‖)) := by
  obtain ⟨H,trace⟩ := plane_straightening_of_ear_decomposition ears
  let f (z : Plane) := ‖H.symm z‖
  have cont : Continuous f := H.symm.continuous.norm
  have off {z} (hz : z ∈ L \ D) : f z ≠ 1 := by
    intro eq
    have h : H.symm z ∈ Metric.sphere (0:Plane) 1 := by
      simpa [Metric.mem_sphere,dist_zero_right] using eq
    have k : z ∈ K := trace ▸ (show z ∈ H '' Metric.sphere 0 1 from ⟨H.symm z,h,H.apply_symm_apply _⟩)
    exact hz.2 (common ▸ (show z ∈ K ∩ L from ⟨k,hz.1⟩))
  refine ⟨H,trace,?_⟩
  exact isPreconnected_iff_subset_of_disjoint.mp arc (f ⁻¹' Iio 1) (f ⁻¹' Ioi 1)
    (isOpen_Iio.preimage cont) (isOpen_Ioi.preimage cont) (fun _ hz => lt_or_gt_of_ne (off hz))
    (eq_empty_iff_forall_notMem.mpr (fun z h => lt_asymm (show f z < 1 from h.2.1) (show 1 < f z from h.2.2)))

omit [NormedSpace ℝ E] in
/-- For a region bounded by one child, an exterior point on the other
open arc puts that entire arc outside. Hence any set in the region
disjoint from the common chord misses the other child. -/
theorem disjoint_other_trace_of_outside_point {K L D U S : Set E}
    (shared : K ∩ L = D) (arc : IsPreconnected (L \ D))
    (closed : IsClosed U) (boundary : frontier U = K)
    (outside : ((L \ D) ∩ Uᶜ).Nonempty) (inside : S ⊆ U) (off : Disjoint S D) :
    Disjoint S L := by
  have cover : L \ D ⊆ Uᶜ ∪ interior U := by
    intro z hz
    by_cases member : z ∈ U
    · exact Or.inr (by
        by_contra no
        have front := (mem_frontier_iff_notMem_interior member).mpr no
        exact hz.2 (shared ▸ (show z ∈ K ∩ L from ⟨boundary ▸ front,hz.1⟩)))
    · exact Or.inl member
  have away : L \ D ⊆ Uᶜ := arc.subset_left_of_subset_union closed.isOpen_compl
    isOpen_interior (disjoint_compl_left.mono_right interior_subset) cover outside
  exact disjoint_left.mpr (fun z hs hl => away ⟨hl,disjoint_left.mp off hs⟩ (inside hs))

private theorem split_chains {n : ℕ} (P : SimplePolygonVertices E n) (k : Fin n)
    (lo : 2 ≤ k.val) (hi : k.val+2 ≤ n)
    (clear : Disjoint (openSegment ℝ (P.vertex 0) (P.vertex k.castSucc)) P.trace) :
    ∃ Q : SimplePolygonVertices E (k.val+1), ∃ R : SimplePolygonVertices E (n-k.val+1),
      (∀ j : Fin (k.val+1), Q.vertex j.castSucc = P.vertex ⟨j.val,by omega⟩) ∧
      (∀ j : Fin (n-k.val+1), R.vertex j.castSucc = P.vertex ⟨k.val+j.val,by omega⟩) ∧
      Q.trace = P.chainTrace 0 k.val ∪ segment ℝ (P.vertex 0) (P.vertex k.castSucc) ∧
      R.trace = P.chainTrace k.val n ∪ segment ℝ (P.vertex 0) (P.vertex k.castSucc) ∧
      Q.edge (Fin.last k.val) = segment ℝ (P.vertex 0) (P.vertex k.castSucc) ∧
      R.edge (Fin.last (n-k.val)) = segment ℝ (P.vertex 0) (P.vertex k.castSucc) ∧
      Q.trace ∪ R.trace = P.trace ∪ segment ℝ (P.vertex 0) (P.vertex k.castSucc) ∧
      Q.trace ∩ R.trace = segment ℝ (P.vertex 0) (P.vertex k.castSucc) ∧
      IsConnected (Q.trace \ segment ℝ (P.vertex 0) (P.vertex k.castSucc)) ∧
      IsConnected (R.trace \ segment ℝ (P.vertex 0) (P.vertex k.castSucc)) := by
  let D := segment ℝ (P.vertex 0) (P.vertex k.castSucc)
  have back : Disjoint (openSegment ℝ (P.vertex k.castSucc) (P.vertex (Fin.last n))) P.trace := by
    rw [P.closed,openSegment_symm]; exact clear
  have rev : segment ℝ (P.vertex k.castSucc) (P.vertex (Fin.last n)) = D := by
    rw [P.closed,segment_symm]
  obtain ⟨Q,q,lastQ,eqQ⟩ := P.closeChain 0 k.val (by omega) k.isLt (by omega) (by simpa using clear)
  obtain ⟨R,r,lastR,eqR⟩ := P.closeChain k.val (n-k.val) (by omega) (by omega) (by omega)
    (by simpa [Nat.add_sub_of_le k.isLt.le] using back)
  have eqL : Q.trace = P.chainTrace 0 k.val ∪ D := by simpa [D] using eqQ
  have eqH : R.trace = P.chainTrace k.val n ∪ D := by
    have h := eqR
    simp only [Nat.add_sub_of_le k.isLt.le] at h
    exact h.trans (congrArg (P.chainTrace k.val n ∪ ·) rev)
  have whole : P.chainTrace 0 k.val ∪ P.chainTrace k.val n = P.trace := by
    ext z
    constructor
    · rintro (⟨i,_,_,hit⟩ | ⟨i,_,_,hit⟩) <;> exact mem_iUnion.mpr ⟨i,hit⟩
    · intro h
      obtain ⟨i,hit⟩ := mem_iUnion.mp h
      by_cases e : i.val < k.val
      · exact Or.inl ⟨i,Nat.zero_le _,e,hit⟩
      · exact Or.inr ⟨i,le_of_not_gt e,i.isLt,hit⟩
  have closeQ : Q.edge (Fin.last k.val) = D := by simpa [D] using lastQ
  have closeR : R.edge (Fin.last (n-k.val)) = D := by
    simp only [Nat.add_sub_of_le k.isLt.le] at lastR
    exact lastR.trans rev
  refine ⟨Q,R,fun j => by simpa using q j,r,eqL,eqH,closeQ,closeR,?_,?_,?_,?_⟩
  · rw [eqL,eqH,← whole]; ext; simp only [mem_union]; tauto
  · rw [eqL,eqH]
    refine Subset.antisymm ?_ (fun _ h => ⟨Or.inr h,Or.inr h⟩)
    rintro z ⟨h | h,g | g⟩
    · rcases P.chain_inter k ⟨h,g⟩ with e | e
      · exact e ▸ left_mem_segment ..
      · exact (mem_singleton_iff.mp e) ▸ right_mem_segment ..
    · exact g
    · exact h
    · exact h
  · simpa only [closeQ] using Q.connected_off_closing_edge
  · simpa only [closeR] using R.connected_off_closing_edge

/-- Cutting from vertex zero to a non-neighbour gives two smaller simple
polygons. Their common trace is exactly the closed chord; the union adds
only that chord to the original boundary. The vertex formulas record both
chains in their original traversal order. -/
theorem split_along_diagonal {n : ℕ} (P : SimplePolygonVertices E n) (k : Fin n)
    (lo : 2 ≤ k.val) (hi : k.val+2 ≤ n)
    (clear : Disjoint (openSegment ℝ (P.vertex 0) (P.vertex k.castSucc)) P.trace) :
    ∃ Q : SimplePolygonVertices E (k.val+1), ∃ R : SimplePolygonVertices E (n-k.val+1),
      (∀ j : Fin (k.val+1), Q.vertex j.castSucc = P.vertex ⟨j.val,by omega⟩) ∧
      (∀ j : Fin (n-k.val+1), R.vertex j.castSucc = P.vertex ⟨k.val+j.val,by omega⟩) ∧
      Q.trace ∪ R.trace = P.trace ∪ segment ℝ (P.vertex 0) (P.vertex k.castSucc) ∧
      Q.trace ∩ R.trace = segment ℝ (P.vertex 0) (P.vertex k.castSucc) ∧
      IsConnected (Q.trace \ segment ℝ (P.vertex 0) (P.vertex k.castSucc)) ∧
      IsConnected (R.trace \ segment ℝ (P.vertex 0) (P.vertex k.castSucc)) := by
  obtain ⟨Q,R,q,r,_,_,_,_,un,inter,cQ,cR⟩ := P.split_chains k lo hi clear
  exact ⟨Q,R,q,r,un,inter,cQ,cR⟩

/-- In the occupied-corner case, find the chord and actually cut along it.
The two numbers of edges add to the original number plus two. -/
theorem split_occupied_corner {n : ℕ} (P : SimplePolygonVertices Plane (n+4))
    (turn : ¬Collinear ℝ ({P.vertex 0,P.vertex 1,P.vertex 2} : Set Plane))
    (occupied : ∃ i : Fin (n+4), 3 ≤ i.val ∧ P.vertex i.castSucc ∈
      convexHull ℝ {P.vertex 0,P.vertex 1,P.vertex 2}) :
    ∃ j : Fin (n+4), 3 ≤ j.val ∧
      P.vertex j.castSucc ∈ convexHull ℝ {P.vertex 0,P.vertex 1,P.vertex 2} ∧
      Disjoint (openSegment ℝ (P.vertex 1) (P.vertex j.castSucc)) P.trace ∧
      ∃ Q : SimplePolygonVertices Plane j.val, ∃ R : SimplePolygonVertices Plane (n+6-j.val),
        Q.trace ∪ R.trace = P.trace ∪ segment ℝ (P.vertex 1) (P.vertex j.castSucc) ∧
        Q.trace ∩ R.trace = segment ℝ (P.vertex 1) (P.vertex j.castSucc) ∧
        IsConnected (Q.trace \ segment ℝ (P.vertex 1) (P.vertex j.castSucc)) ∧
        IsConnected (R.trace \ segment ℝ (P.vertex 1) (P.vertex j.castSucc)) := by
  obtain ⟨j,lo,hit,clear⟩ := P.diagonal_of_occupied_corner turn occupied
  obtain ⟨S,traceS,vertices⟩ := P.rotate 1
  let k : Fin (n+4) := ⟨j.val-1,by omega⟩
  have eq : k+1 = j := by
    apply Fin.ext
    change (j.val-1+1) % (n+4) = j.val
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j.val),Nat.mod_eq_of_lt j.isLt]
  have a : S.vertex 0 = P.vertex 1 := by simpa using vertices 0
  have b : S.vertex k.castSucc = P.vertex j.castSucc := by rw [vertices,eq]
  obtain ⟨Q,R,_,_,un,inter,connQ,connR⟩ := S.split_along_diagonal k (by dsimp [k]; omega)
    (by dsimp [k]; omega) (by rwa [a,b,traceS])
  rw [a,b,traceS] at un
  rw [a,b] at inter connQ connR
  refine ⟨j,lo,hit,clear,?_⟩
  have left : k.val+1 = j.val := by dsimp [k]; omega
  have right : n+4-k.val+1 = n+6-j.val := by dsimp [k]; omega
  let split (l r : ℕ) := ∃ A : SimplePolygonVertices Plane l, ∃ B : SimplePolygonVertices Plane r,
    A.trace ∪ B.trace = P.trace ∪ segment ℝ (P.vertex 1) (P.vertex j.castSucc) ∧
    A.trace ∩ B.trace = segment ℝ (P.vertex 1) (P.vertex j.castSucc) ∧
    IsConnected (A.trace \ segment ℝ (P.vertex 1) (P.vertex j.castSucc)) ∧
    IsConnected (B.trace \ segment ℝ (P.vertex 1) (P.vertex j.castSucc))
  exact (congrArg₂ split left right).mp ⟨Q,R,un,inter,connQ,connR⟩

/-- A connected set missing all three sides cannot contain points on both
sides of the triangle boundary. The minimum barycentric coordinate changes
sign precisely when a side is crossed. -/
private theorem triangle_membership {C : Set Plane} (connected : IsPreconnected C)
    (T : Affine.Triangle ℝ Plane)
    (avoid : Disjoint C (segment ℝ (T.points 0) (T.points 2) ∪
      (segment ℝ (T.points 0) (T.points 1) ∪ segment ℝ (T.points 1) (T.points 2))))
    {x y : Plane} (hx : x ∈ C) (hy : y ∈ C) :
    x ∈ convexHull ℝ {T.points 0,T.points 1,T.points 2} ↔
      y ∈ convexHull ℝ {T.points 0,T.points 1,T.points 2} := by
  let b := cornerBasis T
  let m (z : Plane) := min (b.coord 1 z) (min (b.coord 0 z) (b.coord 2 z))
  have cont : Continuous m := (b.coord 1).continuous_of_finiteDimensional.min
    ((b.coord 0).continuous_of_finiteDimensional.min (b.coord 2).continuous_of_finiteDimensional)
  have sign (z : Plane) : z ∈ convexHull ℝ {T.points 0,T.points 1,T.points 2} ↔ 0 ≤ m z := by
    rw [corner_inside, show 0 ≤ m z ↔ _ from le_min_iff]
    constructor
    · exact fun h => ⟨h 1,le_min (h 0) (h 2)⟩
    · rintro ⟨h1,h02⟩ i
      have ⟨h0,h2⟩ := le_min_iff.mp h02
      fin_cases i <;> assumption
  have never {z} (hz : z ∈ C) (eq : m z = 0) : False := by
    have nonneg := (corner_inside T z).mp ((sign z).mpr eq.ge)
    apply disjoint_left.mp avoid hz
    rcases le_total (b.coord 1 z) (min (b.coord 0 z) (b.coord 2 z)) with h | h
    · have zero : b.coord 1 z = 0 := (min_eq_left h).symm.trans eq
      left
      have sum := b.sum_coord_apply_eq_one z
      have lin := b.linear_combination_coord_eq_self z
      rw [Fin.sum_univ_three] at sum lin
      exact ⟨_,_,nonneg 0,nonneg 2,by linarith only [sum,zero],
        by simpa only [zero,zero_smul,add_zero] using lin⟩
    · exact Or.inr (corner_roof T z nonneg ((min_eq_right h).symm.trans eq))
  have step {u v} (hu : u ∈ C) (hv : v ∈ C) (pos : 0 ≤ m u) : 0 ≤ m v := by
    by_contra! neg
    obtain ⟨z,hz,eq⟩ := connected.intermediate_value hv hu cont.continuousOn
      (show (0:ℝ) ∈ Icc (m v) (m u) from ⟨neg.le,pos⟩)
    exact never hz eq
  rw [sign,sign]
  exact ⟨step hx hy,step hy hx⟩

/-- If the shortcut from vertex 0 to vertex 2 misses the trace in its
open part, every other vertex is on the same side of the triangle
boundary. Testing a single remaining vertex therefore suffices. -/
theorem same_side_of_clear_shortcut {n : ℕ} (P : SimplePolygonVertices Plane (n+4))
    (turn : ¬Collinear ℝ ({P.vertex 0,P.vertex 1,P.vertex 2} : Set Plane))
    (clear : Disjoint (openSegment ℝ (P.vertex 0) (P.vertex 2)) P.trace)
    (j : Fin (n+4)) (hj : 3 ≤ j.val) :
    P.vertex j.castSucc ∈ convexHull ℝ {P.vertex 0,P.vertex 1,P.vertex 2} ↔
    P.vertex 3 ∈ convexHull ℝ {P.vertex 0,P.vertex 1,P.vertex 2} := by
  let T : Affine.Triangle ℝ Plane :=
    ⟨![P.vertex 0,P.vertex 1,P.vertex 2],affineIndependent_iff_not_collinear_set.mpr turn⟩
  let D := segment ℝ (P.vertex 0) (P.vertex 2)
  obtain ⟨Q,R,q,r,_,common,_,connected⟩ := P.split_along_diagonal 2 (by change 2 ≤ 2; decide)
    (by change 2+2 ≤ n+4; omega) clear
  change Q.trace ∩ R.trace = D at common
  have q0 : Q.vertex 0 = P.vertex 0 := q 0
  have q1 : Q.vertex 1 = P.vertex 1 := q 1
  have q2 : Q.vertex 2 = P.vertex 2 := q 2
  have inQ : D ∪ (P.edge 0 ∪ P.edge 1) ⊆ Q.trace := by
    rintro z (base | h | h)
    · exact (common.symm ▸ base : z ∈ Q.trace ∩ R.trace).1
    · exact mem_iUnion.mpr ⟨0,by
        change z ∈ segment ℝ (Q.vertex 0) (Q.vertex 1)
        rw [q0,q1]; exact h⟩
    · exact mem_iUnion.mpr ⟨1,by
        change z ∈ segment ℝ (Q.vertex 1) (Q.vertex 2)
        rw [q1,q2]; exact h⟩
  have vertexOnArc (k : Fin (n+4)) (lo : 3 ≤ k.val) : P.vertex k.castSucc ∈ R.trace \ D := by
    let u : Fin (n+4-2+1) := ⟨k.val-2,by omega⟩
    have atK : R.vertex u.castSucc = P.vertex k.castSucc :=
      (r u).trans (congrArg P.vertex (Fin.ext (by change 2+(k.val-2) = k.val; omega)))
    refine ⟨atK ▸ mem_iUnion.mpr ⟨u,left_mem_segment ..⟩,?_⟩
    intro h
    apply disjoint_left.mp clear _ (mem_iUnion.mpr ⟨k,left_mem_segment ..⟩)
    apply mem_openSegment_of_ne_left_right _ _ h
    · exact P.distinct.ne (show (0 : Fin (n+4)) ≠ k by
        intro e; have h := congrArg Fin.val e; change 0 = k.val at h; omega)
    · exact P.distinct.ne (show (2 : Fin (n+4)) ≠ k by
        intro e; have h := congrArg Fin.val e; change 2 = k.val at h; omega)
  have avoid : Disjoint (R.trace \ D) (D ∪ (P.edge 0 ∪ P.edge 1)) :=
    disjoint_left.mpr fun z hz hit => hz.2 (common ▸ (show z ∈ Q.trace ∩ R.trace from ⟨inQ hit,hz.1⟩))
  exact triangle_membership connected.isPreconnected T avoid
    (vertexOnArc j hj) (vertexOnArc 3 (by change 3 ≤ 3; decide))

/-- One outside vertex and a clear base give the actual ear-removal step. -/
theorem clip_clear_shortcut {n : ℕ} (P : SimplePolygonVertices Plane (n+4))
    (turn : ¬Collinear ℝ ({P.vertex 0,P.vertex 1,P.vertex 2} : Set Plane))
    (clear : Disjoint (openSegment ℝ (P.vertex 0) (P.vertex 2)) P.trace)
    (outside : ∃ i : Fin (n+4), 3 ≤ i.val ∧ P.vertex i.castSucc ∉
      convexHull ℝ {P.vertex 0,P.vertex 1,P.vertex 2}) :
    ∃ Q : SimplePolygonVertices Plane (n+3),
      Q.trace = P.remainder ∪ segment ℝ (P.vertex 0) (P.vertex 2) ∧
      (EarDecomposition Q.trace → EarDecomposition P.trace) := by
  obtain ⟨i,hi,away⟩ := outside
  have empty (j : Fin (n+4)) (hj : 3 ≤ j.val) := fun mem =>
    away ((P.same_side_of_clear_shortcut turn clear i hi).mpr
      ((P.same_side_of_clear_shortcut turn clear j hj).mp mem))
  obtain ⟨Q,_,eq,attach⟩ := P.clip_empty_corner turn empty
  exact ⟨Q,eq,attach⟩

/-- The three consecutive vertices starting at `k`, in cyclic order. -/
def cornerVertices {n : ℕ} (P : SimplePolygonVertices E (n+4)) (k : Fin (n+4)) : Set E :=
  {P.vertex k.castSucc,P.vertex (1+k).castSucc,P.vertex (2+k).castSucc}

private theorem obstructed_shortcut {n : ℕ} (P : SimplePolygonVertices Plane (n+4))
    (k : Fin (n+4)) (blocked : ¬P.HasRemovableCorner)
    (clear : Disjoint (openSegment ℝ (P.vertex k.castSucc) (P.vertex (2+k).castSucc)) P.trace) :
    ¬Collinear ℝ (P.cornerVertices k) ∧
    convexHull ℝ (P.cornerVertices k) = convexHull ℝ (range fun i : Fin (n+4) => P.vertex i.castSucc) := by
  let v (i : Fin (n+4)) := P.vertex i.castSucc
  obtain ⟨Q,traceQ,verts⟩ := P.rotate k
  have a : Q.vertex 0 = v k := by simpa [v] using verts 0
  have b : Q.vertex 1 = v (1+k) := verts 1
  have c : Q.vertex 2 = v (2+k) := verts 2
  have tri : ({Q.vertex 0,Q.vertex 1,Q.vertex 2} : Set Plane) = P.cornerVertices k := by
    rw [a,b,c]; rfl
  have turn : ¬Collinear ℝ (P.cornerVertices k) := by
    intro flat
    apply blocked
    exact ⟨k,Or.inl (by simpa [cornerVertices] using flat)⟩
  have inside3 : Q.vertex 3 ∈ convexHull ℝ (P.cornerVertices k) := by
    by_contra h
    apply blocked
    refine ⟨k,Or.inr ?_⟩
    intro j hj
    have claim := Q.same_side_of_clear_shortcut (tri ▸ turn) (by rwa [a,c,traceQ]) j hj
    rw [tri,verts] at claim
    simpa [cornerVertices] using fun hz => h (claim.mp hz)
  have all (j : Fin (n+4)) : v (j+k) ∈ convexHull ℝ (P.cornerVertices k) := by
    by_cases small : j.val < 3
    · apply subset_convexHull
      have cases : j = 0 ∨ j = 1 ∨ j = 2 := by
        have : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
        exact this.imp Fin.ext (Or.imp Fin.ext Fin.ext)
      rcases cases with rfl | rfl | rfl <;> simp [cornerVertices,v]
    · have claim := Q.same_side_of_clear_shortcut (tri ▸ turn) (by rwa [a,c,traceQ]) j (by omega)
      rw [tri,verts] at claim
      exact claim.mpr inside3
  refine ⟨turn,Subset.antisymm (convexHull_mono ?_) (convexHull_min ?_ (convex_convexHull ..))⟩
  · rintro z (e | e | e)
    · exact e ▸ mem_range_self k
    · exact e ▸ mem_range_self (1+k)
    · exact (mem_singleton_iff.mp e) ▸ mem_range_self (2+k)
  · rintro z ⟨j,rfl⟩
    simpa using all (j-k)

private theorem triangle_vertices_subset_generators (T : Affine.Triangle ℝ Plane) {A : Set Plane}
    (same : convexHull ℝ {T.points 0,T.points 1,T.points 2} = convexHull ℝ A) :
    ({T.points 0,T.points 1,T.points 2} : Set Plane) ⊆ A := by
  let b := cornerBasis T
  have vertex (i : Fin 3) : T.points i ∈ A := by
    by_contra missing
    have strict {z} (hz : z ∈ A) : b.coord i z < 1 := by
      have pos := (corner_inside T z).mp (same.symm ▸ subset_convexHull ℝ A hz)
      have sum := b.sum_coord_apply_eq_one z
      by_contra! big
      have eq : b.coord i z = 1 := le_antisymm
        (sum ▸ Finset.single_le_sum (f := fun j => b.coord j z) (fun j _ => pos j) (Finset.mem_univ i)) big
      have rest (j : Fin 3) (ne : j ≠ i) : b.coord j z = 0 := by
        have bound := Finset.sum_le_sum_of_subset_of_nonneg (f := fun s => b.coord s z)
          (Finset.subset_univ ({i,j} : Finset (Fin 3))) (fun s _ _ => pos s)
        rw [sum,Finset.sum_insert (by simpa using Ne.symm ne),Finset.sum_singleton,eq] at bound
        exact le_antisymm (by linarith) (pos j)
      have lin := b.linear_combination_coord_eq_self z
      rw [Finset.sum_eq_single i (fun j _ ne => by rw [rest j ne,zero_smul]) (by simp),eq,one_smul] at lin
      exact missing (show b i ∈ A from lin.symm ▸ hz)
    have all : convexHull ℝ A ⊆ (b.coord i) ⁻¹' Iio 1 :=
      convexHull_min (fun _ hz => strict hz) ((convex_Iio (1:ℝ)).affine_preimage _)
    have point : T.points i ∈ ({T.points 0,T.points 1,T.points 2} : Set Plane) := by
      fin_cases i <;> simp
    have bad : b.coord i (b i) < 1 := all (same ▸ subset_convexHull _ _ point)
    exact (b.coord_apply_eq i ▸ bad : (1:ℝ) < 1).false
  rintro z (rfl | rfl | eq)
  · exact vertex 0
  · exact vertex 1
  · exact (mem_singleton_iff.mp eq) ▸ vertex 2

private theorem cornerVertices_injective {n : ℕ} (P : SimplePolygonVertices E (n+4)) :
    Injective P.cornerVertices := by
  intro k l same
  let v (i : Fin (n+4)) := P.vertex i.castSucc
  have member (i : Fin (n+4)) : v i ∈ P.cornerVertices l → i = l ∨ i = 1+l ∨ i = 2+l := by
    rintro (h | h | h)
    · exact Or.inl (P.distinct h)
    · exact Or.inr (Or.inl (P.distinct h))
    · exact Or.inr (Or.inr (P.distinct (mem_singleton_iff.mp h)))
  have excluded : v (3+l) ∉ P.cornerVertices l := by
    intro h
    rcases member _ h with h | h | h
    · have z : (3:Fin (n+4)) = 0 := add_right_cancel (h.trans (zero_add l).symm)
      have := congrArg Fin.val z; change 3 = 0 at this; omega
    · have z := congrArg Fin.val (add_right_cancel h); change 3 = 1 at z; omega
    · have z := congrArg Fin.val (add_right_cancel h); change 3 = 2 at z; omega
  rcases member k (same ▸ (show v k ∈ P.cornerVertices k from Or.inl rfl)) with e | e | e
  · exact e
  · have h : v (2+k) ∈ P.cornerVertices l := same ▸ (show v (2+k) ∈ P.cornerVertices k from Or.inr (Or.inr rfl))
    rw [e, ← add_assoc] at h
    exact (excluded h).elim
  · have h : v (1+k) ∈ P.cornerVertices l := same ▸ (show v (1+k) ∈ P.cornerVertices k from Or.inr (Or.inl rfl))
    rw [e, ← add_assoc] at h
    exact (excluded h).elim

/-- Two different corners with clear open shortcuts guarantee a removable
corner. Neither shortcut needs to be classified as interior or exterior. -/
theorem removable_of_two_clear_shortcuts {n : ℕ} (P : SimplePolygonVertices Plane (n+4))
    {k l : Fin (n+4)} (different : k ≠ l)
    (first : Disjoint (openSegment ℝ (P.vertex k.castSucc) (P.vertex (2+k).castSucc)) P.trace)
    (second : Disjoint (openSegment ℝ (P.vertex l.castSucc) (P.vertex (2+l).castSucc)) P.trace) :
    P.HasRemovableCorner := by
  by_contra blocked
  obtain ⟨ka,kh⟩ := P.obstructed_shortcut k blocked first
  obtain ⟨la,lh⟩ := P.obstructed_shortcut l blocked second
  have sub (a b : Fin (n+4)) (turn : ¬Collinear ℝ (P.cornerVertices a))
      (eq : convexHull ℝ (P.cornerVertices a) = convexHull ℝ (P.cornerVertices b)) :
      P.cornerVertices a ⊆ P.cornerVertices b := by
    let T : Affine.Triangle ℝ Plane :=
      ⟨![P.vertex a.castSucc,P.vertex (1+a).castSucc,P.vertex (2+a).castSucc],
        affineIndependent_iff_not_collinear_set.mpr turn⟩
    exact triangle_vertices_subset_generators T eq
  exact different (P.cornerVertices_injective (Subset.antisymm
    (sub k l ka (kh.trans lh.symm)) (sub l k la (lh.trans kh.symm))))

private theorem clear_base_of_empty_corner {n : ℕ} (P : SimplePolygonVertices Plane (n+4))
    (turn : ¬Collinear ℝ ({P.vertex 0,P.vertex 1,P.vertex 2} : Set Plane))
    (empty : ∀ j : Fin (n+4), 3 ≤ j.val → P.vertex j.castSucc ∉
      convexHull ℝ {P.vertex 0,P.vertex 1,P.vertex 2}) :
    Disjoint (openSegment ℝ (P.vertex 0) (P.vertex 2)) P.trace := by
  let T : Affine.Triangle ℝ Plane :=
    ⟨![P.vertex 0,P.vertex 1,P.vertex 2],affineIndependent_iff_not_collinear_set.mpr turn⟩
  let b := cornerBasis T
  have off (s t u : Fin 3) (ne : s ≠ t) (ne' : s ≠ u) :
      Disjoint (openSegment ℝ (b t) (b s)) (segment ℝ (b t) (b u)) := by
    apply disjoint_left.mpr
    intro z hz h
    have pos := (coord_of_open (f := b.coord s) hz (by
      rw [b.coord_apply_ne ne,b.coord_apply_eq]; exact zero_lt_one)).1
    have mem : b.coord s z ∈ segment ℝ (b.coord s (b t)) (b.coord s (b u)) :=
      image_segment ℝ (b.coord s) _ _ ▸ mem_image_of_mem (b.coord s) h
    rw [b.coord_apply_ne ne,b.coord_apply_ne ne',segment_same] at mem
    rw [b.coord_apply_ne ne,mem_singleton_iff.mp mem] at pos
    exact pos.false
  have ac : P.vertex 0 ≠ P.vertex 2 := T.independent.injective.ne (by decide : (0:Fin 3) ≠ 2)
  have base : segment ℝ (P.vertex 0) (P.vertex 2) ⊆ convexHull ℝ {T.points 0,T.points 1,T.points 2} :=
    segment_subset_convexHull (mem_insert ..) (by exact Or.inr (Or.inr rfl))
  rw [P.trace_split]
  apply Disjoint.union_right
  · apply disjoint_left.mpr
    intro z hz rem
    rcases P.clear_corner_of_vertices T rfl rfl rfl empty ⟨rem,base (openSegment_subset_segment _ _ _ hz)⟩ with e | e
    · exact ac (left_mem_openSegment_iff.mp (e ▸ hz))
    · exact ac (right_mem_openSegment_iff.mp ((mem_singleton_iff.mp e) ▸ hz))
  · apply Disjoint.union_right
    · exact off 2 0 1 (by decide) (by decide)
    · change Disjoint (openSegment ℝ (b 0) (b 2)) (segment ℝ (b 1) (b 2))
      rw [openSegment_symm,segment_symm]
      exact off 0 2 1 (by decide) (by decide)

private theorem rotate_to_turn {n : ℕ} (P : SimplePolygonVertices Plane (n+4)) :
    ∃ R : SimplePolygonVertices Plane (n+4), R.trace = P.trace ∧
      (∀ i : Fin (n+4), ∃ j : Fin (n+4), R.vertex i.castSucc = P.vertex j.castSucc) ∧
      ¬Collinear ℝ ({R.vertex 0,R.vertex 1,R.vertex 2} : Set Plane) := by
  let v (i : Fin (n+4)) := P.vertex i.castSucc
  obtain ⟨k,exposed⟩ := exposed_vertex P.positive v P.distinct
  let a := k-1
  obtain ⟨R,traceR,vert⟩ := P.rotate a
  have at1 : (1:Fin (n+4))+a = k := (add_comm 1 a).trans (sub_add_cancel k 1)
  have tip : R.vertex 1 = v k := (vert 1).trans (congrArg v at1)
  refine ⟨R,traceR,fun i => ⟨i+a,vert i⟩,?_⟩
  intro flat
  have other (i : Fin (n+4)) (ne : i ≠ 1) : R.vertex i.castSucc ∈ v '' ({k}ᶜ : Set (Fin (n+4))) :=
    ⟨i+a,fun e => ne (add_right_cancel (e.trans at1.symm)),(vert i).symm⟩
  have zero : (0:Fin (n+4)) ≠ 1 := by intro e; have := congrArg Fin.val e; change 0 = 1 at this; omega
  have two : (2:Fin (n+4)) ≠ 1 := by intro e; have := congrArg Fin.val e; change 2 = 1 at this; omega
  have ends : R.vertex 0 ≠ R.vertex 2 := R.distinct.ne (show (0:Fin (n+4)) ≠ 2 by
    intro e; have := congrArg Fin.val e; change 0 = 2 at this; omega)
  have join := R.collinear_corner ⟨0,rfl,rfl⟩ ⟨1,rfl,rfl⟩ ends flat
  have mem : R.vertex 1 ∈ segment ℝ (R.vertex 0) (R.vertex 2) :=
    join ▸ (show R.vertex 1 ∈ R.edge 0 ∪ R.edge 1 from Or.inl (right_mem_segment ..))
  exact exposed (tip ▸ segment_subset_convexHull (other 0 zero) (other 2 two) mem)

/-- Every simple planar polygon with at least four edges has a clear chord
which splits its boundary into two strictly smaller simple boundaries. -/
theorem exists_diagonal_split {n : ℕ} (P : SimplePolygonVertices Plane (n+4)) :
    ∃ a b : Fin (n+4), ∃ l r : ℕ, l < n+4 ∧ r < n+4 ∧ l+r = n+6 ∧
      Disjoint (openSegment ℝ (P.vertex a.castSucc) (P.vertex b.castSucc)) P.trace ∧
      ∃ Q : SimplePolygonVertices Plane l, ∃ R : SimplePolygonVertices Plane r,
        Q.trace ∪ R.trace = P.trace ∪ segment ℝ (P.vertex a.castSucc) (P.vertex b.castSucc) ∧
        Q.trace ∩ R.trace = segment ℝ (P.vertex a.castSucc) (P.vertex b.castSucc) ∧
        IsConnected (Q.trace \ segment ℝ (P.vertex a.castSucc) (P.vertex b.castSucc)) ∧ IsConnected (R.trace \ segment ℝ (P.vertex a.castSucc) (P.vertex b.castSucc)) := by
  classical
  obtain ⟨S,traceS,verts,turn⟩ := P.rotate_to_turn
  by_cases occupied : ∃ j : Fin (n+4), 3 ≤ j.val ∧ S.vertex j.castSucc ∈
      convexHull ℝ {S.vertex 0,S.vertex 1,S.vertex 2}
  · obtain ⟨j,lo,_,clear,Q,R,whole,common,connQ,connR⟩ := S.split_occupied_corner turn occupied
    obtain ⟨a,ea⟩ := verts 1
    obtain ⟨b,eb⟩ := verts j
    change S.vertex 1 = P.vertex a.castSucc at ea
    rw [ea,eb,traceS] at clear whole
    rw [ea,eb] at common connQ connR
    exact ⟨a,b,_,_,j.isLt,by omega,by omega,clear,Q,R,whole,common,connQ,connR⟩
  · have clear := S.clear_base_of_empty_corner turn (fun j hj hit => occupied ⟨j,hj,hit⟩)
    obtain ⟨Q,R,_,_,whole,common,connQ,connR⟩ := S.split_along_diagonal 2 (by change 2 ≤ 2; decide)
      (by change 2+2 ≤ n+4; omega) clear
    obtain ⟨a,ea⟩ := verts 0
    obtain ⟨b,eb⟩ := verts 2
    change S.vertex 0 = P.vertex a.castSucc at ea
    change S.vertex 2 = P.vertex b.castSucc at eb
    change Q.trace ∪ R.trace = S.trace ∪ segment ℝ (S.vertex 0) (S.vertex 2) at whole
    change Q.trace ∩ R.trace = segment ℝ (S.vertex 0) (S.vertex 2) at common
    change IsConnected (Q.trace \ segment ℝ (S.vertex 0) (S.vertex 2)) at connQ
    change IsConnected (R.trace \ segment ℝ (S.vertex 0) (S.vertex 2)) at connR
    rw [ea,eb,traceS] at clear whole
    rw [ea,eb] at common connQ connR
    exact ⟨a,b,_,_,by change 2+1 < n+4; omega,by change n+4-2+1 < n+4; omega,
      by change 2+1+(n+4-2+1) = n+6; omega,clear,Q,R,whole,common,connQ,connR⟩

/-- An empty corner of one child lifts to the parent once its open shortcut
misses the other child's trace. The first four vertices occur in the same
order in both polygons; vertex 3 supplies the required outside point. -/
theorem clip_child_corner {m n : ℕ} (P : SimplePolygonVertices Plane (n+4))
    (Q : SimplePolygonVertices Plane (m+4)) {other : Set Plane}
    (cover : P.trace ⊆ Q.trace ∪ other)
    (a : P.vertex 0 = Q.vertex 0) (b : P.vertex 1 = Q.vertex 1)
    (c : P.vertex 2 = Q.vertex 2) (d : P.vertex 3 = Q.vertex 3)
    (turn : ¬Collinear ℝ ({Q.vertex 0,Q.vertex 1,Q.vertex 2} : Set Plane))
    (ear : ∀ j : Fin (m+4), 3 ≤ j.val → Q.vertex j.castSucc ∉
      convexHull ℝ {Q.vertex 0,Q.vertex 1,Q.vertex 2})
    (safe : Disjoint (openSegment ℝ (Q.vertex 0) (Q.vertex 2)) other) :
    ∃ S : SimplePolygonVertices Plane (n+3),
      S.trace = P.remainder ∪ segment ℝ (P.vertex 0) (P.vertex 2) ∧
      (EarDecomposition S.trace → EarDecomposition P.trace) := by
  apply P.clip_clear_shortcut
  · rwa [a,b,c]
  · rw [a,c]
    exact ((Q.clear_base_of_empty_corner turn ear).union_right safe).mono_right cover
  · refine ⟨3,by change 3 ≤ 3; decide,?_⟩
    change P.vertex 3 ∉ convexHull ℝ {P.vertex 0,P.vertex 1,P.vertex 2}
    rw [a,b,c,d]
    exact ear 3 (by change 3 ≤ 3; decide)

end SimplePolygonVertices

/-- For unrestricted simple polygonal loops it suffices to find two clear
shortcuts at distinct corners in the remaining finite polygons. -/
theorem polygonal_loop_ears_of_two_clear_shortcuts
    (shortcuts : ∀ n (P : SimplePolygonVertices Plane (n+6)),
      ∃ k l : Fin (n+6), k ≠ l ∧
        Disjoint (openSegment ℝ (P.vertex k.castSucc) (P.vertex (2+k).castSucc)) P.trace ∧
        Disjoint (openSegment ℝ (P.vertex l.castSucc) (P.vertex (2+l).castSucc)) P.trace)
    {x : Plane} (c : Path x x) (hp : IsPolygonalPath c) (hi : InjOn c (Ico 0 1)) :
    EarDecomposition (range c) := by
  apply polygonal_loop_ears_of_selection _ c hp hi
  intro n P
  obtain ⟨k,l,ne,hk,hl⟩ := shortcuts n P
  exact P.removable_of_two_clear_shortcuts ne hk hl

namespace SimplePolygonVertices

/-- A connected set avoiding the frontier of a closed region stays outside
as soon as it contains one exterior point. -/
private theorem outside_of_frontier {A U : Set Plane} (conn : IsPreconnected A)
    (closed : IsClosed U) (off : Disjoint A (frontier U)) (w : (A ∩ Uᶜ).Nonempty) :
    A ⊆ Uᶜ := by
  apply conn.subset_left_of_subset_union closed.isOpen_compl isOpen_interior
    (disjoint_compl_left.mono_right interior_subset) _ w
  intro z hz
  by_cases h : z ∈ U
  · exact Or.inr (by
      by_contra hi
      exact disjoint_left.mp off hz ((mem_frontier_iff_notMem_interior h).mpr hi))
  · exact Or.inl h

private theorem large_in_wedge (f g : Plane →ᵃ[ℝ] ℝ) {a b : ℝ} {x : Plane}
    (ha : a < f x) (hb : b < g x) (M : ℝ) :
    ∃ y : Plane, a < f y ∧ b < g y ∧ M < ‖y‖ := by
  have dim : Module.finrank ℝ ℝ < Module.finrank ℝ Plane := by simp
  obtain ⟨v,hv,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := f.linear) dim)
  have hvf : f.linear v = 0 := hv
  have ray (u : Plane) (nu : u ≠ 0) (flat : f.linear u = 0) (side : 0 ≤ g.linear u) :
      ∃ y : Plane, a < f y ∧ b < g y ∧ M < ‖y‖ := by
    let t := (max M 0 + ‖x‖ + 1) / ‖u‖
    have pos : 0 < ‖u‖ := norm_pos_iff.mpr nu
    have ht : 0 ≤ t := div_nonneg (by positivity) pos.le
    have move (h : Plane →ᵃ[ℝ] ℝ) : h (t • u + x) = t * h.linear u + h x := by
      simpa using h.map_vadd x (t • u)
    refine ⟨t • u + x,by simpa [move,flat] using ha,?_,?_⟩
    · rw [move]; linarith only [hb,mul_nonneg ht side]
    · have bound := norm_add_le (t • u + x) (-x)
      rw [add_neg_cancel_right,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht] at bound
      have eq : t * ‖u‖ = max M 0 + ‖x‖ + 1 := div_mul_cancel₀ _ pos.ne'
      linarith only [eq,bound,le_max_left M 0]
  rcases le_total 0 (g.linear v) with h | h
  · exact ray v ne hvf h
  · exact ray (-v) (neg_ne_zero.mpr ne) (by simp [hvf]) (by simpa using h)

/-- Above a support level, a side cut out by another affine line is
exterior if it misses the frontier of a compact region. -/
private theorem wedge_outside {U : Set Plane} (compact : IsCompact U)
    (f g : Plane →ᵃ[ℝ] ℝ) (a b : ℝ)
    (off : Disjoint (f ⁻¹' Ioi a ∩ g ⁻¹' Ioi b) (frontier U)) :
    f ⁻¹' Ioi a ∩ g ⁻¹' Ioi b ⊆ Uᶜ := by
  intro x hx
  have cv := ((convex_Ioi a).affine_preimage f).inter ((convex_Ioi b).affine_preimage g)
  obtain ⟨M,bound⟩ := compact.isBounded.exists_norm_le
  obtain ⟨y,hy,gy,far⟩ := large_in_wedge f g hx.1 hx.2 M
  exact outside_of_frontier cv.isPreconnected compact.isClosed off
    ⟨y,⟨hy,gy⟩,fun h => far.not_ge (bound y h)⟩ hx

private theorem near_tip {B A : Plane} {O : Set Plane} (op : IsOpen O) (atB : B ∈ O) :
    (O ∩ openSegment ℝ B A).Nonempty :=
  mem_closure_iff.mp (segment_subset_closure_openSegment (left_mem_segment ℝ B A)) O op atB

private theorem positive_on_ray {B A z : Plane} (g : Plane →ᵃ[ℝ] ℝ)
    (b : g B = 0) (a : 0 < g A) (h : z ∈ openSegment ℝ B A) : 0 < g z := by
  have h' : g z ∈ openSegment ℝ (g B) (g A) := image_openSegment ℝ g B A ▸ mem_image_of_mem g h
  rw [b,openSegment_eq_Ioo a] at h'
  exact h'.1

/-- An arc leaving an exposed vertex on the opposite side of the cut
line stays outside every compact region with the first child's boundary. -/
private theorem exterior_arc {K L D : Set Plane} {B A : Plane}
    (f g : Plane →ᵃ[ℝ] ℝ) {m : ℝ} (top : m < f B) (origin : g B = 0) (side : 0 < g A)
    (high : ∀ z ∈ K, m < f z → g z ≤ 0)
    (start : openSegment ℝ B A ⊆ L) (onCut : ∀ z ∈ D, g z = 0)
    (common : K ∩ L = D) (conn : IsPreconnected (L \ D))
    {U : Set Plane} (compact : IsCompact U) (boundary : frontier U = K) :
    Disjoint (L \ D) U := by
  obtain ⟨z,hz,seg⟩ := near_tip (B := B) (A := A) (isOpen_Ioi.preimage f.continuous_of_finiteDimensional) top
  have gz := positive_on_ray g origin side seg
  have empty : Disjoint (f ⁻¹' Ioi m ∩ g ⁻¹' Ioi 0) (frontier U) := by
    rw [boundary]
    exact disjoint_left.mpr fun y hy h => (high y h hy.1).not_gt hy.2
  have out := wedge_outside compact f g m 0 empty (show z ∈ _ from ⟨hz,gz⟩)
  have avoids : Disjoint (L \ D) (frontier U) := by
    rw [boundary]
    exact disjoint_left.mpr fun y hy hk => hy.2 (common ▸ (show y ∈ K ∩ L from ⟨hk,hy.1⟩))
  exact disjoint_left.mpr fun y hy => outside_of_frontier conn compact.isClosed avoids
    ⟨z,⟨start seg,fun hd => gz.ne' (onCut _ hd)⟩,out⟩ hy

private theorem affine_segment_le {A B z : Plane} (g : Plane →ᵃ[ℝ] ℝ) {m : ℝ}
    (a : g A ≤ m) (b : g B ≤ m) (h : z ∈ segment ℝ A B) : g z ≤ m :=
  ((convex_Iic m).affine_preimage g).segment_subset a b h

private theorem chord_coordinate {B D z : Plane} (g : Plane →ᵃ[ℝ] ℝ)
    (b : g B = 0) (d : g D = 0) (h : z ∈ segment ℝ B D) : g z = 0 := by
  have hit : g z ∈ segment ℝ (g B) (g D) := image_segment ℝ g B D ▸ mem_image_of_mem g h
  simpa [b,d] using hit

private theorem max_other {n : ℕ} (P : SimplePolygonVertices Plane n)
    (f : Plane →ᵃ[ℝ] ℝ) (peak : ∀ i : Fin n, i.val ≠ 0 → f (P.vertex i.castSucc) < f (P.vertex 0)) :
    ∃ m : ℝ, m < f (P.vertex 0) ∧ ∀ i : Fin n, i.val ≠ 0 → f (P.vertex i.castSucc) ≤ m := by
  classical
  let s := Finset.univ.filter (fun i : Fin n => i.val ≠ 0)
  have nonempty : s.Nonempty := by
    have size := P.three_le
    exact ⟨⟨1,by omega⟩,by simp [s]⟩
  obtain ⟨i,hi,maximal⟩ := Finset.exists_max_image s (fun i => f (P.vertex i.castSucc)) nonempty
  exact ⟨_,peak i ((Finset.mem_filter.mp hi).2),fun j hj => maximal _ (by simp [s,hj])⟩

/-- The occupied-corner split at a uniquely supported vertex is an interior
split: either child's open boundary arc misses every compact region bounded
by the other child. The indices run from the exposed tip (index zero). -/
theorem exterior_of_supported_split {n : ℕ} (P : SimplePolygonVertices Plane n) (k : Fin n)
    (lo : 2 ≤ k.val) (hi : k.val+2 ≤ n)
    (f g : Plane →ᵃ[ℝ] ℝ)
    (peak : ∀ i : Fin n, i.val ≠ 0 → f (P.vertex i.castSucc) < f (P.vertex 0))
    (atB : g (P.vertex 0) = 0) (atD : g (P.vertex k.castSucc) = 0)
    (left : g (P.vertex ⟨1,by omega⟩) < 0) (right : 0 < g (P.vertex ⟨n-1,by omega⟩))
    {K L : Set Plane}
    (front : K = P.chainTrace 0 k.val ∪ segment ℝ (P.vertex 0) (P.vertex k.castSucc))
    (back : L = P.chainTrace k.val n ∪ segment ℝ (P.vertex 0) (P.vertex k.castSucc))
    (common : K ∩ L = segment ℝ (P.vertex 0) (P.vertex k.castSucc))
    (connK : IsPreconnected (K \ segment ℝ (P.vertex 0) (P.vertex k.castSucc)))
    (connL : IsPreconnected (L \ segment ℝ (P.vertex 0) (P.vertex k.castSucc))) :
    (∀ U : Set Plane, IsCompact U → frontier U = K →
      Disjoint (L \ segment ℝ (P.vertex 0) (P.vertex k.castSucc)) U) ∧
    (∀ U : Set Plane, IsCompact U → frontier U = L →
      Disjoint (K \ segment ℝ (P.vertex 0) (P.vertex k.castSucc)) U) := by
  let B := P.vertex 0
  let D := P.vertex k.castSucc
  let A := P.vertex (⟨n-1,by omega⟩ : Fin (n+1))
  let C := P.vertex (⟨1,by omega⟩ : Fin (n+1))
  let last : Fin n := ⟨n-1,by omega⟩
  let first : Fin n := ⟨0,by omega⟩
  have endLast : P.vertex last.succ = B := (congrArg P.vertex (Fin.ext (by change n-1+1=n; omega))).trans P.closed
  have line (z : Plane) (hz : z ∈ segment ℝ B D) : g z = 0 := chord_coordinate g atB atD hz
  obtain ⟨m,top,other⟩ := P.max_other f peak
  have low (i : Fin n) (pos : i.val ≠ 0) (lt : i.val+1 < n) {z : Plane} (hz : z ∈ P.edge i) :
      f z ≤ m :=
    affine_segment_le f (other i pos) (other ⟨i.val+1,lt⟩ (Nat.succ_ne_zero _)) hz
  have highK (z : Plane) (hz : z ∈ K) (above : m < f z) : g z ≤ 0 := by
    rw [front] at hz
    rcases hz with ⟨i,_,lt,hit⟩ | h
    · by_cases zero : i.val = 0
      · obtain rfl : i = first := Fin.ext zero
        exact affine_segment_le g atB.le left.le hit
      · exact (above.not_ge (low i zero (by omega) hit)).elim
    · exact (line z h).le
  have highL (z : Plane) (hz : z ∈ L) (above : m < f z) : (-g) z ≤ 0 := by
    rw [back] at hz
    rcases hz with ⟨i,le,_,hit⟩ | h
    · by_cases endpt : i.val = n-1
      · obtain rfl : i = last := Fin.ext endpt
        change z ∈ segment ℝ A (P.vertex last.succ) at hit
        rw [endLast] at hit
        exact affine_segment_le (-g) (neg_nonpos.mpr right.le) (neg_nonpos.mpr atB.ge) hit
      · exact (above.not_ge (low i (by omega) (by omega) hit)).elim
    · exact neg_nonpos.mpr (line z h).ge
  have segA : openSegment ℝ B A ⊆ L := by
    rw [back,openSegment_symm]
    intro z hz
    refine Or.inl ⟨last,by dsimp [last]; omega,last.isLt,?_⟩
    change z ∈ segment ℝ A (P.vertex last.succ)
    rw [endLast]; exact openSegment_subset_segment _ _ _ hz
  have segC : openSegment ℝ B C ⊆ K := by
    rw [front]
    exact fun z hz => Or.inl ⟨first,Nat.zero_le _,by dsimp [first]; omega,openSegment_subset_segment _ _ _ hz⟩
  refine ⟨fun _ hU hF => exterior_arc f g top atB right highK segA line common connL hU hF,?_⟩
  intro U hU hF
  exact exterior_arc f (-g) top (by change -g B = 0; simp [B,atB]) (neg_pos.mpr left) highL segC
    (fun z hz => by change -g z = 0; rw [line z hz,neg_zero]) ((inter_comm L K).trans common) connK hU hF

private theorem interior_of_frontier {A U : Set Plane} (conn : IsPreconnected A)
    (closed : IsClosed U) (avoid : Disjoint A (frontier U)) (w : (A ∩ interior U).Nonempty) :
    A ⊆ interior U := by
  apply conn.subset_of_closure_inter_subset isOpen_interior w
  rintro z ⟨h,hz⟩
  have inside : z ∈ U := closure_minimal interior_subset closed h
  by_contra no
  exact disjoint_left.mp avoid hz ((mem_frontier_iff_notMem_interior inside).mpr no)

/-- Near a supporting vertex the bounded side is the smaller angular
sector. The two affine functions vanish on the two incident edge lines.
An open arc in the complement entering that sector lies in the interior. -/
theorem interior_at_supported_corner {U S : Set Plane} {B : Plane}
    (compact : IsCompact U) (regular : B ∈ closure (interior U))
    (f g h : Plane →ᵃ[ℝ] ℝ) {m : ℝ} (peak : m < f B)
    (sides : ∀ z ∈ frontier U, m < f z →
      0 ≤ g z ∧ 0 ≤ h z ∧ (g z = 0 ∨ h z = 0))
    (conn : IsPreconnected S) (avoids : Disjoint S (frontier U))
    (enters : ∃ z ∈ S, m < f z ∧ 0 < g z ∧ 0 < h z) :
    S ⊆ interior U := by
  let W := f ⁻¹' Ioi m ∩ (g ⁻¹' Ioi 0 ∩ h ⁻¹' Ioi 0)
  have cv : Convex ℝ W := ((convex_Ioi _).affine_preimage _).inter
    (((convex_Ioi _).affine_preimage _).inter ((convex_Ioi _).affine_preimage _))
  have safe : Disjoint W (frontier U) := by
    apply disjoint_left.mpr
    intro z hz hz'
    rcases (sides z hz' hz.1).2.2 with e | e
    · exact (show 0 < g z from hz.2.1).ne' e
    · exact (show 0 < h z from hz.2.2).ne' e
  have lower (l : Plane →ᵃ[ℝ] ℝ) (hl : ∀ z ∈ frontier U, m < f z → 0 ≤ l z)
      {z} (inU : z ∈ U) (high : m < f z) : 0 ≤ l z := by
    by_contra! neg
    have off : Disjoint (f ⁻¹' Ioi m ∩ (-l) ⁻¹' Ioi 0) (frontier U) :=
      disjoint_left.mpr fun y hy yf => (not_lt_of_ge (hl y yf hy.1)) (neg_pos.mp hy.2)
    exact wedge_outside compact f (-l) m 0 off ⟨high,neg_pos.mpr neg⟩ inU
  obtain ⟨z,inS,highZ,gZ,hZ⟩ := enters
  obtain ⟨x,high,inU⟩ := mem_closure_iff.mp regular (f ⁻¹' Ioi m)
    (isOpen_Ioi.preimage f.continuous_of_finiteDimensional) peak
  have strict (l : Plane →ᵃ[ℝ] ℝ) (hx : 0 ≤ l x) (hz : 0 < l z) {y}
      (hy : y ∈ openSegment ℝ x z) : 0 < l y := by
    by_cases pos : 0 < l x
    · exact ((convex_Ioi (0:ℝ)).affine_preimage l).segment_subset pos hz (openSegment_subset_segment _ _ _ hy)
    · exact positive_on_ray l (le_antisymm (le_of_not_gt pos) hx) hz hy
  obtain ⟨y,yU,seg⟩ := near_tip (B := x) (A := z) isOpen_interior inU
  have yW : y ∈ W := ⟨((convex_Ioi m).affine_preimage f).segment_subset high highZ
    (openSegment_subset_segment _ _ _ seg),strict g (lower g (fun a ha b => (sides a ha b).1)
      (interior_subset inU) high) gZ seg,strict h (lower h (fun a ha b => (sides a ha b).2.1)
      (interior_subset inU) high) hZ seg⟩
  have all := interior_of_frontier cv.isPreconnected compact.isClosed safe ⟨y,yW,yU⟩
  exact interior_of_frontier conn compact.isClosed avoids ⟨z,inS,all ⟨highZ,gZ,hZ⟩⟩

/-- If a child's open boundary arc avoids the other child's filled disk,
its interior avoids the parent boundary. An interior point of the common
chord then puts the entire child disk inside the parent disk. -/
theorem filled_child_subset_of_interior_cut {U V K L D : Set Plane}
    (closedU : IsClosed U) (parent : frontier U ⊆ K ∪ L)
    (child : frontier V = K) (regular : V ⊆ closure (interior V))
    (conn : IsPreconnected (interior V)) (shared : K ∩ L = D)
    (outside : Disjoint (L \ D) V) (hit : (D ∩ interior U).Nonempty) :
    V ⊆ U := by
  have safe : Disjoint (interior V) (frontier U) := by
    apply disjoint_left.mpr
    intro z hz hu
    have notK : z ∉ K := by rw [← child]; exact fun h => h.2 hz
    rcases parent hu with h | h
    · exact notK h
    · have nd : z ∉ D := fun hd => notK ((shared.symm ▸ hd : z ∈ K ∩ L).1)
      exact disjoint_left.mp outside ⟨h,nd⟩ (interior_subset hz)
  obtain ⟨z,hd,hU⟩ := hit
  have k : z ∈ K := (shared.symm ▸ hd : z ∈ K ∩ L).1
  have cz : z ∈ closure (interior V) := by
    have h : z ∈ closure V := frontier_subset_closure (child.symm ▸ k)
    exact (closure_minimal regular isClosed_closure) h
  obtain ⟨w,wu,wv⟩ := mem_closure_iff.mp cz (interior U) isOpen_interior hU
  exact regular.trans (closure_minimal ((interior_of_frontier conn closedU safe ⟨w,wv,wu⟩).trans
    interior_subset) closedU)

/-- A shortcut avoids the trace and lies in the bounded side for any
regular compact filling of that trace. -/
private def InteriorShortcut (K S : Set Plane) : Prop :=
  Disjoint S K ∧ ∀ U : Set Plane, IsCompact U → U ⊆ closure (interior U) → frontier U = K →
    S ⊆ interior U

private theorem disk_of_ears {K : Set Plane} (ears : EarDecomposition K) :
    ∃ U : Set Plane, IsCompact U ∧ U ⊆ closure (interior U) ∧
      frontier U = K ∧ IsPreconnected (interior U) := by
  obtain ⟨H,h⟩ := plane_straightening_of_ear_decomposition ears
  let C := Metric.closedBall (0 : Plane) 1
  have ci : interior C = Metric.ball 0 1 := interior_closedBall _ one_ne_zero
  refine ⟨H '' C,(isCompact_closedBall (0:Plane) 1).image H.continuous,?_,?_,?_⟩
  · rw [← H.image_interior,← H.image_closure,ci,closure_ball _ one_ne_zero]
  · rw [← H.image_frontier,show frontier C = Metric.sphere 0 1 from frontier_closedBall _ one_ne_zero,h]
  · rw [← H.image_interior,ci]
    exact (convex_ball (0 : Plane) 1).isPreconnected.image _ H.continuous.continuousOn

private theorem supported_corner {n : ℕ} (P : SimplePolygonVertices Plane (n+4))
    (T : Affine.Triangle ℝ Plane) (v0 : T.points 0 = P.vertex 0)
    (v1 : T.points 1 = P.vertex 1) (v2 : T.points 2 = P.vertex 2)
    (f : Plane →ᵃ[ℝ] ℝ)
    (peak : ∀ i : Fin (n+4), i ≠ 1 → f (P.vertex i.castSucc) < f (P.vertex 1))
    {A S : Set Plane} (conn : IsPreconnected A) (off : Disjoint A P.trace) (sub : S ⊆ A)
    {p : Plane} (p0 : 0 < (cornerBasis T).coord 0 p) (p2 : 0 < (cornerBasis T).coord 2 p)
    (enter : openSegment ℝ (P.vertex 1) p ⊆ A) : InteriorShortcut P.trace S := by
  classical
  let b := cornerBasis T
  let s := Finset.univ.erase (1:Fin (n+4))
  have zero : (0:Fin (n+4)) ≠ 1 := by intro e; have := congrArg Fin.val e; change 0 = 1 at this; omega
  obtain ⟨i,hi,maximal⟩ := Finset.exists_max_image s (fun j => f (P.vertex j.castSucc))
    ⟨0,Finset.mem_erase.mpr ⟨zero,Finset.mem_univ _⟩⟩
  let m := f (P.vertex i.castSucc)
  have top : m < f (P.vertex 1) := peak i (Finset.mem_erase.mp hi).1
  have bounded (j : Fin (n+5)) (ne : j.val ≠ 1) : f (P.vertex j) ≤ m := by
    refine Fin.lastCases (fun _ => ?_) (fun k h => ?_) j ne
    · rw [P.closed]; exact maximal 0 (Finset.mem_erase.mpr ⟨zero,Finset.mem_univ _⟩)
    · exact maximal k (Finset.mem_erase.mpr ⟨fun e => h (congrArg Fin.val e),Finset.mem_univ _⟩)
  have bz (i j : Fin 3) (ne : i ≠ j) : b.coord i (T.points j) = 0 := b.coord_apply_ne ne
  have b0 : b.coord 0 (P.vertex 1) = 0 := v1 ▸ bz 0 1 (by decide)
  have b2 : b.coord 2 (P.vertex 1) = 0 := v1 ▸ bz 2 1 (by decide)
  have sides (z) (hz : z ∈ P.trace) (above : m < f z) :
      0 ≤ b.coord 0 z ∧ 0 ≤ b.coord 2 z ∧ (b.coord 0 z = 0 ∨ b.coord 2 z = 0) := by
    rw [P.trace_split] at hz
    rcases hz with rem | l | r
    · obtain ⟨j,hit⟩ := mem_iUnion.mp rem
      let k : Fin (n+4) := ⟨j.val+2,by omega⟩
      exact (above.not_ge (affine_segment_le f (bounded k.castSucc (by change j.val+2 ≠ 1; omega))
        (bounded k.succ (by change j.val+2+1 ≠ 1; omega)) hit)).elim
    · change z ∈ segment ℝ (P.vertex 0) (P.vertex 1) at l
      rw [← v0,← v1] at l
      have pos := (corner_inside T z).mp (segment_subset_convexHull (mem_insert ..)
        (show T.points 1 ∈ ({T.points 0,T.points 1,T.points 2} : Set Plane) from Or.inr (Or.inl rfl)) l)
      exact ⟨pos 0,pos 2,Or.inr (chord_coordinate _ (bz 2 0 (by decide)) (bz 2 1 (by decide)) l)⟩
    · change z ∈ segment ℝ (P.vertex 1) (P.vertex 2) at r
      rw [← v1,← v2] at r
      have pos := (corner_inside T z).mp (segment_subset_convexHull
        (show T.points 1 ∈ ({T.points 0,T.points 1,T.points 2} : Set Plane) from Or.inr (Or.inl rfl))
        (show T.points 2 ∈ ({T.points 0,T.points 1,T.points 2} : Set Plane) from Or.inr (Or.inr rfl)) r)
      exact ⟨pos 0,pos 2,Or.inl (chord_coordinate _ (bz 0 1 (by decide)) (bz 0 2 (by decide)) r)⟩
  obtain ⟨w,hw,seg⟩ := near_tip (B := P.vertex 1) (A := p) (isOpen_Ioi.preimage f.continuous_of_finiteDimensional) top
  refine ⟨off.mono_left sub,?_⟩
  intro U compact regular boundary
  have tip : P.vertex 1 ∈ frontier U := boundary.symm ▸ (mem_iUnion.mpr ⟨(1:Fin (n+4)),left_mem_segment ..⟩ : _ ∈ P.trace)
  apply sub.trans (interior_at_supported_corner compact (regular (compact.isClosed.frontier_subset tip))
    f (b.coord 0) (b.coord 2) top (boundary.symm ▸ sides) conn (boundary.symm ▸ off) ?_)
  exact ⟨w,enter seg,hw,positive_on_ray _ b0 p0 seg,positive_on_ray _ b2 p2 seg⟩

private theorem occupied_cut {n : ℕ} (P : SimplePolygonVertices Plane (n+4))
    (f : Plane →ᵃ[ℝ] ℝ) (peak : ∀ i : Fin (n+4), i ≠ 1 → f (P.vertex i.castSucc) < f (P.vertex 1))
    (turn : ¬Collinear ℝ ({P.vertex 0,P.vertex 1,P.vertex 2} : Set Plane))
    (occupied : ∃ j : Fin (n+4), 3 ≤ j.val ∧ P.vertex j.castSucc ∈
      convexHull ℝ {P.vertex 0,P.vertex 1,P.vertex 2}) :
    ∃ j : Fin (n+4), 3 ≤ j.val ∧
      InteriorShortcut P.trace (openSegment ℝ (P.vertex 1) (P.vertex j.castSucc)) ∧
      ∃ g : Plane →ᵃ[ℝ] ℝ, g (P.vertex 1) = 0 ∧ g (P.vertex j.castSucc) = 0 ∧
        g (P.vertex 2) < 0 ∧ 0 < g (P.vertex 0) := by
  let T : Affine.Triangle ℝ Plane :=
    ⟨![P.vertex 0,P.vertex 1,P.vertex 2],affineIndependent_iff_not_collinear_set.mpr turn⟩
  let b := cornerBasis T
  obtain ⟨j,lo,hit,clear⟩ := P.diagonal_of_occupied_corner turn occupied
  let d := P.vertex j.castSucc
  have diff (k : Fin (n+4)) (h : k.val ≤ 2) : P.vertex k.castSucc ≠ d :=
    P.distinct.ne (fun eq => by have := congrArg Fin.val eq; omega)
  have off : d ∉ P.edge 0 ∪ P.edge 1 := by
    rintro (hz | hz)
    · exact P.vertex_notMem_openEdge j.castSucc 0 (mem_openSegment_of_ne_left_right
        (diff 0 (by change 0 ≤ 2; decide)) (diff 1 (by change 1 ≤ 2; decide)) hz)
    · exact P.vertex_notMem_openEdge j.castSucc 1 (mem_openSegment_of_ne_left_right
        (diff 1 (by change 1 ≤ 2; decide)) (diff 2 (by change 2 ≤ 2; decide)) hz)
  have nn := (corner_inside T d).mp hit
  have pos : 0 < min (b.coord 0 d) (b.coord 2 d) :=
    lt_of_le_of_ne (le_min (nn 0) (nn 2)) (fun eq => off (corner_roof T d nn eq.symm))
  let g : Plane →ᵃ[ℝ] ℝ := b.coord 2 d • b.coord 0 - b.coord 0 d • b.coord 2
  refine ⟨j,lo,P.supported_corner T rfl rfl rfl f peak
    (convex_openSegment (𝕜 := ℝ) _ _).isPreconnected clear Subset.rfl
    (lt_min_iff.mp pos).1 (lt_min_iff.mp pos).2 Subset.rfl,g,?_,?_,?_,?_⟩
  · change b.coord 2 d * b.coord 0 (b 1) - b.coord 0 d * b.coord 2 (b 1) = 0
    rw [b.coord_apply_ne (by decide : (0:Fin 3) ≠ 1), b.coord_apply_ne (by decide : (2:Fin 3) ≠ 1)]; ring
  · change b.coord 2 d * b.coord 0 d - b.coord 0 d * b.coord 2 d = 0
    ring
  · change b.coord 2 d * b.coord 0 (b 2) - b.coord 0 d * b.coord 2 (b 2) < 0
    rw [b.coord_apply_ne (by decide : (0:Fin 3) ≠ 2),b.coord_apply_eq]
    linarith only [(lt_min_iff.mp pos).1]
  · change 0 < b.coord 2 d * b.coord 0 (b 0) - b.coord 0 d * b.coord 2 (b 0)
    rw [b.coord_apply_eq,b.coord_apply_ne (by decide : (2:Fin 3) ≠ 0)]
    linarith only [(lt_min_iff.mp pos).2]

private theorem empty_cut {n : ℕ} (P : SimplePolygonVertices Plane (n+4))
    (f : Plane →ᵃ[ℝ] ℝ) (peak : ∀ i : Fin (n+4), i ≠ 1 → f (P.vertex i.castSucc) < f (P.vertex 1))
    (turn : ¬Collinear ℝ ({P.vertex 0,P.vertex 1,P.vertex 2} : Set Plane))
    (empty : ∀ j : Fin (n+4), 3 ≤ j.val → P.vertex j.castSucc ∉
      convexHull ℝ {P.vertex 0,P.vertex 1,P.vertex 2}) :
    InteriorShortcut P.trace (openSegment ℝ (P.vertex 0) (P.vertex 2)) := by
  let T : Affine.Triangle ℝ Plane :=
    ⟨![P.vertex 0,P.vertex 1,P.vertex 2],affineIndependent_iff_not_collinear_set.mpr turn⟩
  let b := cornerBasis T
  let D := convexHull ℝ {T.points 0,T.points 1,T.points 2}
  let W := D ∩ ((b.coord 0) ⁻¹' Ioi 0 ∩ (b.coord 2) ⁻¹' Ioi 0)
  have a0 : b 0 = P.vertex 0 := rfl
  have a1 : b 1 = P.vertex 1 := rfl
  have a2 : b 2 = P.vertex 2 := rfl
  have base : openSegment ℝ (b 0) (b 2) ⊆ W := by
    intro z hz
    have ch : z ∈ D := segment_subset_convexHull (mem_insert ..)
      (show T.points 2 ∈ ({T.points 0,T.points 1,T.points 2} : Set Plane) from Or.inr (Or.inr rfl))
      (openSegment_subset_segment _ _ _ hz)
    have pos (i j : Fin 3) (ne : i ≠ j) (h : z ∈ openSegment ℝ (b j) (b i)) : 0 < b.coord i z :=
      positive_on_ray _ (b.coord_apply_ne ne) (by rw [b.coord_apply_eq]; exact zero_lt_one) h
    exact ⟨ch,pos 0 2 (by decide) (openSegment_symm ℝ (b 0) (b 2) ▸ hz),pos 2 0 (by decide) hz⟩
  have safe : Disjoint W P.trace := by
    apply disjoint_left.mpr
    intro z hz hit
    have pos0 : 0 < b.coord 0 z := hz.2.1
    have pos2 : 0 < b.coord 2 z := hz.2.2
    rw [P.trace_split] at hit
    rcases hit with h | h | h
    · rcases P.clear_corner_of_vertices T rfl rfl rfl empty ⟨h,hz.1⟩ with e | e
      · exact pos2.ne' (e.symm ▸ (b.coord_apply_ne (by decide : (2:Fin 3) ≠ 0)))
      · exact pos0.ne' ((mem_singleton_iff.mp e).symm ▸ (b.coord_apply_ne (by decide : (0:Fin 3) ≠ 2)))
    · exact pos2.ne' (chord_coordinate _ (b.coord_apply_ne (by decide : (2:Fin 3) ≠ 0))
        (b.coord_apply_ne (by decide : (2:Fin 3) ≠ 1)) h)
    · exact pos0.ne' (chord_coordinate _ (b.coord_apply_ne (by decide : (0:Fin 3) ≠ 1))
        (b.coord_apply_ne (by decide : (0:Fin 3) ≠ 2)) h)
  let p := midpoint ℝ (b 0) (b 2)
  have hp := base (midpoint_mem_openSegment (b 0) (b 2))
  have cv : Convex ℝ W := (convex_convexHull ℝ _).inter (((convex_Ioi (0:ℝ)).affine_preimage (b.coord 0)).inter
    ((convex_Ioi (0:ℝ)).affine_preimage (b.coord 2)))
  apply P.supported_corner T rfl rfl rfl f peak cv.isPreconnected safe base (p := p) hp.2.1 hp.2.2
  intro z hz
  have tip : P.vertex 1 ∈ D := subset_convexHull ℝ {T.points 0,T.points 1,T.points 2} (Or.inr (Or.inl rfl))
  have inD : z ∈ D := (convex_convexHull ℝ _).segment_subset tip hp.1
    (openSegment_subset_segment _ _ _ hz)
  exact ⟨inD,positive_on_ray _ (b.coord_apply_ne (by decide : (0:Fin 3) ≠ 1)) hp.2.1 hz,
    positive_on_ray _ (b.coord_apply_ne (by decide : (2:Fin 3) ≠ 1)) hp.2.2 hz⟩

/-- A simple polygon has a uniquely supported vertex off any specified
edge. Extreme points generate its finite convex hull. -/
private theorem peak_off_edge {n : ℕ} (P : SimplePolygonVertices Plane n) (e : Fin n) :
    ∃ k : Fin n, P.vertex k.castSucc ∉ P.edge e ∧ ∃ f : Plane →ᵃ[ℝ] ℝ,
      ∀ j : Fin n, j ≠ k → f (P.vertex j.castSucc) < f (P.vertex k.castSucc) := by
  classical
  let v (i : Fin n) := P.vertex i.castSucc
  let K := convexHull ℝ (range v)
  have size := P.three_le
  have notAll : ¬ range v ⊆ P.edge e := by
    intro all
    have endpoint (i : Fin n) : v i = P.vertex e.castSucc ∨ v i = P.vertex e.succ := by
      by_contra! h
      exact P.vertex_notMem_openEdge i.castSucc e
        (mem_openSegment_of_ne_left_right (Ne.symm h.1) (Ne.symm h.2) (all (mem_range_self i)))
    let i : Fin n := ⟨0,by omega⟩
    let j : Fin n := ⟨1,by omega⟩
    let k : Fin n := ⟨2,by omega⟩
    have ij := P.distinct.ne (show i ≠ j by intro h; have h := congrArg Fin.val h; dsimp [i,j,k] at h; omega)
    have ik := P.distinct.ne (show i ≠ k by intro h; have h := congrArg Fin.val h; dsimp [i,j,k] at h; omega)
    have jk := P.distinct.ne (show j ≠ k by intro h; have h := congrArg Fin.val h; dsimp [i,j,k] at h; omega)
    change v i ≠ v j at ij
    change v i ≠ v k at ik
    change v j ≠ v k at jk
    rcases endpoint i with h | h <;> rcases endpoint j with l | l <;> rcases endpoint k with m | m <;> grind
  have cv : Convex ℝ K := convex_convexHull ..
  have ext : K.extremePoints ℝ ⊆ range v := extremePoints_convexHull_subset
  have gen := closure_convexHull_extremePoints ((finite_range v).isCompact_convexHull ℝ) cv
  rw [(((finite_range v).subset ext).isClosed_convexHull ℝ).closure_eq] at gen
  obtain ⟨x,hx,away⟩ : ∃ x ∈ K.extremePoints ℝ, x ∉ P.edge e := by
    by_contra! h
    exact notAll ((subset_convexHull ℝ (range v)).trans (gen ▸ convexHull_min h (convex_segment ..)))
  obtain ⟨k,rfl⟩ := ext hx
  let A := v '' ({k}ᶜ : Set (Fin n))
  have sub : A ⊆ K \ {v k} := by
    rintro _ ⟨j,hj,rfl⟩
    exact ⟨subset_convexHull _ _ (mem_range_self _),P.distinct.ne hj⟩
  have sep : v k ∉ convexHull ℝ A := fun h =>
    (cv.mem_extremePoints_iff_mem_diff_convexHull_diff.mp hx).2 (convexHull_mono sub h)
  obtain ⟨f,t,lt,gt⟩ := geometric_hahn_banach_closed_point (convex_convexHull _ _)
    (((finite_range v).subset (image_subset_range ..)).isClosed_convexHull ℝ) sep
  exact ⟨k,away,f.toLinearMap.toAffineMap,fun j ne =>
    (lt _ (subset_convexHull _ _ ⟨j,ne,rfl⟩)).trans gt⟩

/-- Two consecutive old edges form a corner away from the specified edge. -/
private def MarkedShortcut {n : ℕ} (P : SimplePolygonVertices Plane n) (M : Set Plane) : Prop :=
  ∃ i j : Fin n, P.vertex i.succ = P.vertex j.castSucc ∧ P.vertex i.succ ∉ M ∧
    InteriorShortcut P.trace (openSegment ℝ (P.vertex i.castSucc) (P.vertex j.succ))

private def PolygonEars {n : ℕ} (P : SimplePolygonVertices Plane n) : Prop :=
  EarDecomposition P.trace ∧ (3 < n → ∀ e : Fin n, P.MarkedShortcut (P.edge e))

open Fin.NatCast in
private theorem next_vertex {n : ℕ} [NeZero n] (P : SimplePolygonVertices E n) (i : Fin n) :
    P.vertex i.succ = P.vertex (i+1).castSucc := by
  have wrap (z : Fin (n+1)) : P.vertex z = P.vertex (z.val : Fin n).castSucc := by
    refine Fin.lastCases ?_ (fun k => ?_) z
    · simpa using P.closed
    · simp
  simpa using wrap i.succ

private theorem marked_rotate {n : ℕ} [NeZero n] (P Q : SimplePolygonVertices Plane n) (k : Fin n)
    (tr : Q.trace = P.trace) (vertices : ∀ i : Fin n, Q.vertex i.castSucc = P.vertex (i+k).castSucc)
    {M : Set Plane} (h : Q.MarkedShortcut M) : P.MarkedShortcut M := by
  have next (i : Fin n) : Q.vertex i.succ = P.vertex (i+k).succ := by
    rw [Q.next_vertex,vertices,P.next_vertex,add_right_comm]
  obtain ⟨i,j,eq,off,cut⟩ := h
  rw [next,vertices] at eq
  rw [next] at off
  rw [tr,vertices,next] at cut
  exact ⟨i+k,j+k,eq,off,cut⟩

private theorem lift_marked_child {n m : ℕ} (P : SimplePolygonVertices Plane n)
    (Q : SimplePolygonVertices Plane (m+1)) {L D M : Set Plane}
    (child : Q.PolygonEars) (whole : P.trace ⊆ Q.trace ∪ L)
    (same : Q.trace ∩ L = D) (last : Q.edge (Fin.last m) = D) (mark : M ⊆ L)
    (cut : InteriorShortcut P.trace
      (openSegment ℝ (Q.vertex 0) (Q.vertex (Fin.last m).castSucc)))
    (outside : ∀ V : Set Plane, IsCompact V → frontier V = Q.trace → Disjoint (L \ D) V)
    (old : ∀ i : Fin (m+1), i ≠ Fin.last m → ∃ e : Fin n,
      P.vertex e.castSucc = Q.vertex i.castSucc ∧ P.vertex e.succ = Q.vertex i.succ) :
    P.MarkedShortcut M := by
  have lift (i j : Fin (m+1)) (join : Q.vertex i.succ = Q.vertex j.castSucc)
      (off : Q.vertex i.succ ∉ D)
      (shortcut : InteriorShortcut P.trace (openSegment ℝ (Q.vertex i.castSucc) (Q.vertex j.succ))) :
      P.MarkedShortcut M := by
    have vertex : Q.vertex i.succ ∈ Q.trace := mem_iUnion.mpr ⟨i,right_mem_segment ..⟩
    have notM : Q.vertex i.succ ∉ M := fun h => off (same ▸ (show _ ∈ Q.trace ∩ L from ⟨vertex,mark h⟩))
    obtain ⟨a,as',at'⟩ := old i (fun eq => off (last ▸ (eq ▸ (right_mem_segment .. : Q.vertex i.succ ∈ Q.edge i))))
    obtain ⟨b,bs,bt⟩ := old j (fun eq => off (join.symm ▸ (last ▸ (eq ▸ (left_mem_segment .. :
      Q.vertex j.castSucc ∈ Q.edge j)))))
    exact ⟨a,b,at'.trans (join.trans bs.symm),at' ▸ notM,by rwa [as',bt]⟩
  have size := Q.three_le
  by_cases tri : m = 2
  · subst m
    apply lift 0 1 rfl _ cut
    rw [← last]
    intro h
    apply Q.vertex_notMem_openEdge 1 (Fin.last 2)
    apply mem_openSegment_of_ne_left_right _ _ h
    · exact Q.distinct.ne (by decide : (Fin.last 2 : Fin 3) ≠ 1)
    · change Q.vertex (Fin.last 3) ≠ Q.vertex 1
      rw [Q.closed]; exact Q.proper 0
  obtain ⟨i,j,join,off,short⟩ := child.2 (by omega) (Fin.last m)
  obtain ⟨V,compact,reg,front,conn⟩ := disk_of_ears child.1
  have away := outside V compact front
  let S := openSegment ℝ (Q.vertex i.castSucc) (Q.vertex j.succ)
  have inV : S ⊆ interior V := short.2 V compact reg front
  have dsub : D ⊆ Q.trace := same ▸ inter_subset_left
  apply lift i j join (last ▸ off)
  constructor
  · apply Disjoint.mono_right whole
    apply short.1.union_right
    apply disjoint_left.mpr
    intro z hz hL
    have nd : z ∉ D := fun hd => disjoint_left.mp short.1 hz (dsub hd)
    exact disjoint_left.mp away ⟨hL,nd⟩ (interior_subset (inV hz))
  · intro U compactU regU frontU
    have base : segment ℝ (Q.vertex 0) (Q.vertex (Fin.last m).castSucc) = D := by
      change segment ℝ (Q.vertex (Fin.last m).castSucc) (Q.vertex (Fin.last (m+1))) = D at last
      rw [Q.closed,segment_symm] at last; exact last
    let x := midpoint ℝ (Q.vertex 0) (Q.vertex (Fin.last m).castSucc)
    have inside := cut.2 U compactU regU frontU (midpoint_mem_openSegment ..)
    have sub := filled_child_subset_of_interior_cut compactU.isClosed (frontU.symm ▸ whole) front reg conn same away
      (show (D ∩ interior U).Nonempty from ⟨x,base ▸ midpoint_mem_segment ..,inside⟩)
    exact inV.trans (interior_mono sub)

private theorem chain_old_edges {n m : ℕ} (P : SimplePolygonVertices Plane n)
    (Q : SimplePolygonVertices Plane (m+1)) (a : ℕ) (fits : a+m ≤ n)
    (verts : ∀ j : Fin (m+1), Q.vertex j.castSucc = P.vertex ⟨a+j.val,by omega⟩)
    (i : Fin (m+1)) (ne : i ≠ Fin.last m) :
    ∃ e : Fin n, P.vertex e.castSucc = Q.vertex i.castSucc ∧ P.vertex e.succ = Q.vertex i.succ := by
  have lt : i.val < m := by
    by_contra! ge
    exact ne (Fin.ext (show i.val = m by omega))
  let j : Fin (m+1) := ⟨i.val+1,by omega⟩
  let e : Fin n := ⟨a+i.val,by omega⟩
  exact ⟨e,(verts i).symm,(congrArg P.vertex (Fin.ext (show a+i.val+1 = a+(i.val+1) by omega))).trans
    (show P.vertex ⟨a+j.val,by omega⟩ = Q.vertex i.succ from (verts j).symm)⟩

private theorem marked_of_supported_split {n : ℕ} (P : SimplePolygonVertices Plane n) (k e : Fin n)
    (lo : 2 ≤ k.val) (hi : k.val+2 ≤ n)
    (f g : Plane →ᵃ[ℝ] ℝ)
    (peak : ∀ i : Fin n, i.val ≠ 0 → f (P.vertex i.castSucc) < f (P.vertex 0))
    (atB : g (P.vertex 0) = 0) (atD : g (P.vertex k.castSucc) = 0)
    (left : g (P.vertex ⟨1,by omega⟩) < 0) (right : 0 < g (P.vertex ⟨n-1,by omega⟩))
    (cut : InteriorShortcut P.trace (openSegment ℝ (P.vertex 0) (P.vertex k.castSucc)))
    (ih : ∀ l < n, ∀ Q : SimplePolygonVertices Plane l, Q.PolygonEars) :
    P.MarkedShortcut (P.edge e) := by
  obtain ⟨Q,R,q,r,eqQ,eqR,baseQ,baseR,un,common,cQ,cR⟩ := P.split_chains k lo hi cut.1
  have ext := P.exterior_of_supported_split k lo hi f g peak atB atD left right eqQ eqR common cQ.2 cR.2
  have cover : P.trace ⊆ Q.trace ∪ R.trace := un.symm ▸ subset_union_left
  have qend : Q.vertex (Fin.last k.val).castSucc = P.vertex k.castSucc := q _
  have qstart : Q.vertex 0 = P.vertex 0 := q 0
  have rend : R.vertex (Fin.last (n-k.val)).castSucc = P.vertex 0 := by
    have h := r (Fin.last (n-k.val))
    simp only [Fin.val_last,Nat.add_sub_of_le k.isLt.le] at h
    exact h.trans P.closed
  have rstart : R.vertex 0 = P.vertex k.castSucc := by simpa only [Fin.val_zero,Nat.add_zero] using r 0
  by_cases first : e.val < k.val
  · have mark : P.edge e ⊆ Q.trace := fun z hz => eqQ.symm ▸ (Or.inl ⟨e,Nat.zero_le _,first,hz⟩)
    apply P.lift_marked_child R (ih _ (by omega) R) ((union_comm _ _ : Q.trace ∪ R.trace = _) ▸ cover)
      ((inter_comm _ _).trans common) baseR mark _ ext.2
      (P.chain_old_edges R k.val (by omega) r)
    rw [rstart,rend,openSegment_symm]; exact cut
  · have mark : P.edge e ⊆ R.trace := fun z hz => eqR.symm ▸
      (Or.inl ⟨e,le_of_not_gt first,e.isLt,hz⟩)
    apply P.lift_marked_child Q (ih _ (by omega) Q) cover common baseQ mark _ ext.1
      (P.chain_old_edges Q 0 (by omega) (fun j => by simpa using q j))
    rwa [qstart,qend]

private theorem marked_of_peak {n : ℕ} (P : SimplePolygonVertices Plane (n+4)) (e : Fin (n+4))
    (f : Plane →ᵃ[ℝ] ℝ) (peak : ∀ i : Fin (n+4), i ≠ 1 → f (P.vertex i.castSucc) < f (P.vertex 1))
    (off : P.vertex 1 ∉ P.edge e)
    (ih : ∀ l < n+4, ∀ Q : SimplePolygonVertices Plane l, Q.PolygonEars) :
    P.MarkedShortcut (P.edge e) := by
  classical
  have turn : ¬Collinear ℝ ({P.vertex 0,P.vertex 1,P.vertex 2} : Set Plane) := by
    intro flat
    have ac : P.vertex 0 ≠ P.vertex 2 := P.distinct.ne (show (0:Fin (n+4)) ≠ 2 by
      intro eq; have h := congrArg Fin.val eq; change 0 = 2 at h; omega)
    have combine := P.collinear_corner ⟨0,rfl,rfl⟩ ⟨1,rfl,rfl⟩ ac flat
    have mem : P.vertex 1 ∈ segment ℝ (P.vertex 0) (P.vertex 2) := combine ▸
      (show P.vertex 1 ∈ P.edge 0 ∪ P.edge 1 from Or.inl (right_mem_segment ..))
    have p0 := peak 0 (by intro eq; have h := congrArg Fin.val eq; change 0 = 1 at h; omega)
    have p2 := peak 2 (by intro eq; have h := congrArg Fin.val eq; change 2 = 1 at h; omega)
    exact (lt_irrefl (f (P.vertex 1))) (((convex_Iio (f (P.vertex 1))).affine_preimage f).segment_subset p0 p2 mem)
  by_cases occupied : ∃ j : Fin (n+4), 3 ≤ j.val ∧ P.vertex j.castSucc ∈
      convexHull ℝ {P.vertex 0,P.vertex 1,P.vertex 2}
  · obtain ⟨j,lo,cut,g,b,d,c,a⟩ := P.occupied_cut f peak turn occupied
    obtain ⟨R,tr,vert⟩ := P.rotate 1
    let k : Fin (n+4) := ⟨j.val-1,by omega⟩
    have kj : k+1 = j := by
      apply Fin.ext
      change (j.val-1+1) % (n+4) = j.val
      rw [Nat.sub_add_cancel (by omega : 1 ≤ j.val),Nat.mod_eq_of_lt j.isLt]
    let w : Fin (n+4) := ⟨n+4-1,by omega⟩
    have wrap : w+1 = 0 := by
      apply Fin.ext
      change (n+4-1+1) % (n+4) = 0
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n+4),Nat.mod_self]
    have vr0 : R.vertex 0 = P.vertex 1 := by simpa using vert 0
    have vr1 : R.vertex 1 = P.vertex 2 := vert 1
    have vrk : R.vertex k.castSucc = P.vertex j.castSucc := by rw [vert,kj]
    have vrw : R.vertex w.castSucc = P.vertex 0 := by rw [vert,wrap]; rfl
    let t := e-1
    have et : t+1 = e := sub_add_cancel _ _
    have re : R.edge t = P.edge e := by
      apply congrArg₂ (segment ℝ)
      · rw [vert,et]
      · rw [R.next_vertex,vert,P.next_vertex,et]
    apply P.marked_rotate R 1 tr vert
    rw [← re]
    apply R.marked_of_supported_split k t (by dsimp [k]; omega) (by dsimp [k]; omega) f g _ _ _ _ _ _ ih
    · intro i ne
      rw [vert,vr0]
      exact peak _ (fun eq => ne (congrArg Fin.val (add_right_cancel (eq.trans (zero_add 1).symm) : i = 0)))
    · rwa [vr0]
    · rwa [vrk]
    · change g (R.vertex 1) < 0; rwa [vr1]
    · change 0 < g (R.vertex w.castSucc); rwa [vrw]
    · rwa [tr,vr0,vrk]
  · exact ⟨0,1,rfl,off,P.empty_cut f peak turn (fun j hj hit => occupied ⟨j,hj,hit⟩)⟩

private theorem marked_by_induction {n : ℕ} (P : SimplePolygonVertices Plane (n+4)) (e : Fin (n+4))
    (ih : ∀ l < n+4, ∀ Q : SimplePolygonVertices Plane l, Q.PolygonEars) :
    P.MarkedShortcut (P.edge e) := by
  obtain ⟨k,off,f,peak⟩ := P.peak_off_edge e
  let a := k-1
  obtain ⟨Q,tr,v⟩ := P.rotate a
  have at1 : 1+a = k := (add_comm 1 a).trans (sub_add_cancel k 1)
  have tip : Q.vertex 1 = P.vertex k.castSucc := (v 1).trans (congrArg (fun i : Fin (n+4) => P.vertex i.castSucc) at1)
  let t := e-a
  have et : t+a = e := sub_add_cancel _ _
  have mark : Q.edge t = P.edge e := by
    apply congrArg₂ (segment ℝ)
    · rw [v,et]
    · rw [Q.next_vertex,v,P.next_vertex,add_right_comm t 1 a,et]
  apply P.marked_rotate Q a tr v
  rw [← mark]
  apply Q.marked_of_peak t f _ (by rwa [tip,mark]) ih
  intro j ne
  rw [v,tip]
  exact peak _ (fun eq => ne (add_right_cancel (eq.trans at1.symm)))

private theorem two_shortcuts_of_marks {n : ℕ} (P : SimplePolygonVertices Plane (n+4))
    (each : ∀ e : Fin (n+4), P.MarkedShortcut (P.edge e)) :
    ∃ k l : Fin (n+4), k ≠ l ∧
      Disjoint (openSegment ℝ (P.vertex k.castSucc) (P.vertex (2+k).castSucc)) P.trace ∧
      Disjoint (openSegment ℝ (P.vertex l.castSucc) (P.vertex (2+l).castSucc)) P.trace := by
  obtain ⟨i,j,ij,_,ci⟩ := each 0
  obtain ⟨k,l,kl,away,ck⟩ := each i
  have convert (a b : Fin (n+4)) (eq : P.vertex a.succ = P.vertex b.castSucc)
      (c : InteriorShortcut P.trace (openSegment ℝ (P.vertex a.castSucc) (P.vertex b.succ))) :
      Disjoint (openSegment ℝ (P.vertex a.castSucc) (P.vertex (2+a).castSucc)) P.trace := by
    rw [P.next_vertex] at eq
    obtain rfl : a+1 = b := P.distinct eq
    have id : a+1+1 = 2+a := (add_assoc a 1 1).trans (add_comm a (1+1))
    simpa only [P.next_vertex,id] using c.1
  exact ⟨i,k,fun eq => away (eq ▸ (right_mem_segment .. : P.vertex i.succ ∈ P.edge i)),convert _ _ ij ci,convert _ _ kl ck⟩

private theorem polygon_ears {n : ℕ} (P : SimplePolygonVertices Plane n) : P.PolygonEars := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have low := P.three_le
    match n with
    | 0 | 1 | 2 => omega
    | 3 => exact ⟨P.ears_of_three,fun h => (lt_irrefl _ h).elim⟩
    | m+4 =>
      have marks := fun e => P.marked_by_induction e ih
      obtain ⟨k,l,ne,hk,hl⟩ := P.two_shortcuts_of_marks marks
      obtain ⟨Q,step⟩ := P.reduce_of_removable_corner (P.removable_of_two_clear_shortcuts ne hk hl)
      exact ⟨step (ih _ (by omega) Q).1,fun _ => marks⟩

/-- Every simple planar polygon with at least four sides has two distinct
corners whose open shortcuts avoid the entire boundary. -/
theorem exists_two_clear_shortcuts {n : ℕ} (P : SimplePolygonVertices Plane (n+4)) :
    ∃ k l : Fin (n+4), k ≠ l ∧
      Disjoint (openSegment ℝ (P.vertex k.castSucc) (P.vertex (2+k).castSucc)) P.trace ∧
      Disjoint (openSegment ℝ (P.vertex l.castSucc) (P.vertex (2+l).castSucc)) P.trace :=
  P.two_shortcuts_of_marks (P.polygon_ears.2 (by omega))

/-- Ear decomposition of every finite simple planar polygon, including
polygons with collinear consecutive vertices. -/
theorem earDecomposition {n : ℕ} (P : SimplePolygonVertices Plane n) : EarDecomposition P.trace :=
  P.polygon_ears.1

end SimplePolygonVertices

open scoped unitInterval in
/-- Every simple closed polygonal path has an ear decomposition of its exact range. -/
theorem polygonal_loop_ears {x : Plane} (c : Path x x) (hp : IsPolygonalPath c)
    (hi : InjOn c (Ico 0 1)) : EarDecomposition (range c) := by
  obtain ⟨n,P,eq⟩ := exists_simplePolygonVertices c hp hi
  exact eq ▸ P.earDecomposition

open scoped unitInterval in
/-- Polygonal Jordan–Schönflies in the plane. -/
theorem polygonal_loop_straightening {x : Plane} (c : Path x x) (hp : IsPolygonalPath c)
    (hi : InjOn c (Ico 0 1)) :
    ∃ H : Plane ≃ₜ Plane, H '' Metric.sphere 0 1 = range c :=
  plane_straightening_of_ear_decomposition (polygonal_loop_ears c hp hi)

open scoped unitInterval in
/-- A prescribed parametrization of a polygonal Jordan trace extends
pointwise to a homeomorphism of the plane. -/
theorem extend_boundary_of_polygonal_loop {x : Plane} (c : Path x x) (hp : IsPolygonalPath c)
    (hi : InjOn c (Ico 0 1)) (b : ↥(Metric.sphere (0 : Plane) 1) ≃ₜ ↥(range c)) :
    ∃ H : Plane ≃ₜ Plane, ∀ z : ↥(Metric.sphere (0 : Plane) 1), H z.val = (b z).val :=
  extend_boundary_of_ear_decomposition (polygonal_loop_ears c hp hi) b

/-- Every Jordan trace has polygonal approximants inside the prescribed
neighbourhood that are images of the unit circle by plane homeomorphisms. -/
theorem jordan_approx_by_straightened_polygons {K U : Set Plane} (b : Circle ≃ₜ ↥K)
    (hU : IsOpen U) (sub : K ⊆ U) {ε : ℝ} (pos : 0 < ε) :
    ∃ n, ∃ P : SimplePolygonVertices Plane n, ∃ H : Plane ≃ₜ Plane,
      H '' Metric.sphere 0 1 = P.trace ∧ P.trace ⊆ U ∧ Metric.hausdorffDist K P.trace < ε := by
  obtain ⟨x,c,hp,hi,inside,near⟩ := exists_polygonal_loop_near_circle b hU sub pos
  obtain ⟨n,P,eq⟩ := exists_simplePolygonVertices c hp hi
  obtain ⟨H,hH⟩ := plane_straightening_of_ear_decomposition P.earDecomposition
  exact ⟨n,P,H,hH,eq ▸ inside,eq ▸ near⟩

section ApproximationLimit
open Filter
open scoped Topology

/-- Equicontinuity makes eventual boundedness of point orbits a clopen
condition. One bounded orbit therefore suffices on the plane. -/
private theorem bounded_orbits (F : ℕ → Plane → Plane) (eqc : Equicontinuous F)
    (seed : ∃ x M, ∀ᶠ n in atTop, ‖F n x‖ ≤ M) :
    ∀ x, ∃ M, ∀ᶠ n in atTop, ‖F n x‖ ≤ M := by
  let S := {x | ∃ M, ∀ᶠ n in atTop, ‖F n x‖ ≤ M}
  have localEq (x : Plane) : ∀ᶠ y in 𝓝 x, y ∈ S ↔ x ∈ S := by
    filter_upwards [Metric.equicontinuousAt_iff_right.mp (eqc x) 1 zero_lt_one] with y near
    have step (u v : Plane) (h : ∀ n, dist (F n u) (F n v) < 1) :
        u ∈ S → v ∈ S := by
      rintro ⟨M,hm⟩
      refine ⟨M+1,?_⟩
      filter_upwards [hm] with n hn
      have le := norm_le_norm_add_norm_sub (F n u) (F n v)
      exact le.trans (add_le_add hn (show ‖F n u - F n v‖ ≤ 1 from (h n).le))
    exact ⟨step y x (fun n => (dist_comm _ _).trans_lt (near n)),step x y near⟩
  have openS : IsOpen S := isOpen_iff_mem_nhds.mpr fun x hx => (localEq x).mono fun _ h => h.mpr hx
  have openC : IsOpen Sᶜ := isOpen_iff_mem_nhds.mpr fun x hx => (localEq x).mono fun _ h hy => hx (h.mp hy)
  have all : S = univ := (show IsClopen S from ⟨isOpen_compl_iff.mp openC,openS⟩).eq_univ seed
  exact fun x => (all.symm ▸ (mem_univ x) : x ∈ S)

private theorem orbit_limit (u : Ultrafilter ℕ) (F : ℕ → Plane → Plane)
    (bounded : ∀ x, ∃ M, ∀ᶠ n in u.toFilter, ‖F n x‖ ≤ M) :
    ∃ f : Plane → Plane, Tendsto F u.toFilter (𝓝 f) := by
  have atPoint (x : Plane) : ∃ y : Plane, Tendsto (fun n => F n x) u.toFilter (𝓝 y) := by
    obtain ⟨M,hm⟩ := bounded x
    let v := u.map (fun n => F n x)
    have ball : Metric.closedBall (0:Plane) M ∈ v := by
      change ∀ᶠ n in u.toFilter, F n x ∈ Metric.closedBall 0 M
      simpa only [Metric.mem_closedBall,dist_zero_right] using hm
    obtain ⟨y,_,lim⟩ := (isCompact_closedBall (0:Plane) M).ultrafilter_le_nhds' v ball
    exact ⟨y,lim⟩
  choose f hf using atPoint
  exact ⟨f,tendsto_pi_nhds.mpr hf⟩

private theorem moving_limit {u : Filter ℕ} {F : ℕ → Plane → Plane} {f : Plane → Plane}
    (hf : Tendsto F u (𝓝 f)) (eqc : Equicontinuous F) {x : ℕ → Plane} {a : Plane}
    (hx : Tendsto x u (𝓝 a)) : Tendsto (fun n => F n (x n)) u (𝓝 (f a)) := by
  apply (tendsto_pi_nhds.mp hf a).congr_dist
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  filter_upwards [hx.eventually (Metric.equicontinuousAt_iff_right.mp (eqc a) ε pos)] with n hn
  simpa only [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg] using hn n

/-- A Hausdorff limit of images of a fixed nonempty compact set is an
ambient image whenever the plane homeomorphisms and their inverses are
both equicontinuous. -/
theorem ambient_image_of_equicontinuous_approx {A K : Set Plane}
    (ca : IsCompact A) (ck : IsCompact K) (na : A.Nonempty) (nk : K.Nonempty)
    (H : ℕ → Plane ≃ₜ Plane) (forward : Equicontinuous (fun n x => H n x))
    (backward : Equicontinuous (fun n x => (H n).symm x))
    (approx : Tendsto (fun n => Metric.hausdorffDist K (H n '' A)) atTop (𝓝 0)) :
    ∃ T : Plane ≃ₜ Plane, T '' A = K := by
  classical
  let r (n : ℕ) := Metric.hausdorffDist K (H n '' A) + 1 / ((n:ℝ)+1)
  have close (n) : Metric.hausdorffDist K (H n '' A) < r n := lt_add_of_pos_right _ (by positivity)
  have small : Tendsto r atTop (𝓝 0) := by
    simpa only [add_zero,r] using approx.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have finite (n) := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded nk (na.image (H n))
    ck.isBounded (ca.image (H n).continuous).isBounded
  have left {a} (ha : a ∈ A) (n) : ∃ y ∈ K, dist y (H n a) < r n :=
    Metric.exists_dist_lt_of_hausdorffDist_lt' (mem_image_of_mem (H n) ha) (close n) (finite n)
  have right {y} (hy : y ∈ K) : ∃ p : ℕ → Plane, (∀ n, p n ∈ A) ∧
      Tendsto (fun n => H n (p n)) atTop (𝓝 y) := by
    have choosePt (n) : ∃ x ∈ A, dist y (H n x) < r n := by
      obtain ⟨_,⟨x,hx,rfl⟩,le⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hy (close n) (finite n)
      exact ⟨x,hx,le⟩
    choose p hp hdist using choosePt
    refine ⟨p,hp,Metric.tendsto_nhds.mpr (fun ε pos => ?_)⟩
    filter_upwards [small.eventually_lt_const pos] with n h
    exact (dist_comm _ _).trans_lt ((hdist n).trans h)
  obtain ⟨a,ha⟩ := na
  obtain ⟨y,hy⟩ := nk
  obtain ⟨M,hM⟩ := ck.isBounded.exists_norm_le
  obtain ⟨N,hN⟩ := ca.isBounded.exists_norm_le
  have fseed : ∀ᶠ n in atTop, ‖H n a‖ ≤ M+1 := by
    filter_upwards [small.eventually_lt_const zero_lt_one] with n hn
    obtain ⟨w,hw,close'⟩ := left ha n
    exact (norm_le_norm_add_norm_sub w (H n a)).trans (add_le_add (hM w hw) (close'.trans hn).le)
  obtain ⟨p,hp,near⟩ := right hy
  have gseed : ∀ᶠ n in atTop, ‖(H n).symm y‖ ≤ N+1 := by
    filter_upwards [near.eventually (Metric.equicontinuousAt_iff_right.mp (backward y) 1 zero_lt_one)] with n hn
    have d := hn n
    rw [(H n).symm_apply_apply,dist_comm] at d
    exact (norm_le_norm_add_norm_sub (p n) _).trans (add_le_add (hN _ (hp n)) d.le)
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have le : u.toFilter ≤ atTop := Ultrafilter.of_le _
  have bound {F : ℕ → Plane → Plane} (eqc : Equicontinuous F)
      (seed : ∃ x M, ∀ᶠ n in atTop, ‖F n x‖ ≤ M) (z : Plane) :
      ∃ M, ∀ᶠ n in u.toFilter, ‖F n z‖ ≤ M := by
    obtain ⟨m,hm⟩ := bounded_orbits F eqc seed z
    exact ⟨m,hm.filter_mono le⟩
  obtain ⟨f,hf⟩ := orbit_limit u _ (bound forward ⟨a,_,fseed⟩)
  obtain ⟨g,hg⟩ := orbit_limit u _ (bound backward ⟨y,_,gseed⟩)
  let T : Plane ≃ₜ Plane := {
    toFun := f
    invFun := g
    left_inv := fun x => tendsto_nhds_unique (moving_limit hg backward (tendsto_pi_nhds.mp hf x))
      (by simpa only [Homeomorph.symm_apply_apply] using (tendsto_const_nhds (x := x) (f := u.toFilter)))
    right_inv := fun y => tendsto_nhds_unique (moving_limit hf forward (tendsto_pi_nhds.mp hg y))
      (by simpa only [Homeomorph.apply_symm_apply] using (tendsto_const_nhds (x := y) (f := u.toFilter)))
    continuous_toFun := hf.continuous_of_equicontinuous forward
    continuous_invFun := hg.continuous_of_equicontinuous backward }
  refine ⟨T,Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    choose q hq dq using left hx
    apply ck.isClosed.mem_of_tendsto (f := q) (b := u.toFilter) _ (show ∀ᶠ n in u.toFilter, q n ∈ K from Eventually.of_forall hq)
    apply (tendsto_pi_nhds.mp hf x).congr_dist
    apply Metric.tendsto_nhds.mpr
    intro ε pos
    filter_upwards [(small.eventually_lt_const pos).filter_mono le] with n hn
    simpa only [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg,dist_comm (H n x)] using (dq n).trans hn
  · intro z hz
    obtain ⟨s,hs,near⟩ := right hz
    refine ⟨g z,?_,T.apply_symm_apply z⟩
    apply ca.isClosed.mem_of_tendsto (f := s) (b := u.toFilter) _ (show ∀ᶠ n in u.toFilter, s n ∈ A from Eventually.of_forall hs)
    simpa only [Homeomorph.symm_apply_apply] using moving_limit hg backward (near.mono_left le)

/-- Choose simple polygons and their plane charts with traces converging to
the given Jordan trace. All polygons stay in the prescribed open set. -/
theorem jordan_polygonal_chart_sequence {K U : Set Plane} (b : Circle ≃ₜ ↥K)
    (hU : IsOpen U) (sub : K ⊆ U) :
    ∃ (m : ℕ → ℕ) (P : (n : ℕ) → SimplePolygonVertices Plane (m n)) (H : ℕ → Plane ≃ₜ Plane),
      (∀ n, H n '' Metric.sphere 0 1 = (P n).trace ∧ (P n).trace ⊆ U) ∧
      Tendsto (fun n => Metric.hausdorffDist K (H n '' Metric.sphere 0 1)) atTop (𝓝 0) := by
  have charts (n : ℕ) := jordan_approx_by_straightened_polygons b hU sub
    (show 0 < 1 / ((n : ℝ) + 1) by positivity)
  choose m P H eq inside near using charts
  refine ⟨m, P, H, fun n => ⟨eq n, inside n⟩, ?_⟩
  apply squeeze_zero (fun _ => Metric.hausdorffDist_nonneg) _ (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  intro n
  simpa only [eq n] using (near n).le

/-- For a parametrized Jordan trace, double equicontinuity of the ambient
approximations gives an extension of the specified boundary map. -/
theorem extend_boundary_of_equicontinuous_approx {K : Set Plane}
    (b : ↥(Metric.sphere (0 : Plane) 1) ≃ₜ ↥K) (H : ℕ → Plane ≃ₜ Plane)
    (forward : Equicontinuous (fun n x => H n x))
    (backward : Equicontinuous (fun n x => (H n).symm x))
    (approx : Tendsto (fun n => Metric.hausdorffDist K (H n '' Metric.sphere 0 1)) atTop (𝓝 0)) :
    ∃ T : Plane ≃ₜ Plane, ∀ z : ↥(Metric.sphere (0 : Plane) 1), T z.val = (b z).val := by
  have ca := isCompact_sphere (0 : Plane) 1
  have na : (Metric.sphere (0 : Plane) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  letI : CompactSpace ↥(Metric.sphere (0 : Plane) 1) := isCompact_iff_compactSpace.mp ca
  letI : CompactSpace ↥K := b.compactSpace
  obtain ⟨a, ha⟩ := na
  obtain ⟨T, hT⟩ := ambient_image_of_equicontinuous_approx ca (isCompact_iff_compactSpace.mpr inferInstance)
    ⟨a, ha⟩ ⟨_, (b ⟨a, ha⟩).property⟩ H forward backward approx
  exact extend_prescribed_sphere_map T hT b

end ApproximationLimit


section PolygonalNetwork
open Metric
open scoped Topology

private theorem disjoint_open_tubes {ι : Type*} [Finite ι] {X : Type*}
    [TopologicalSpace X] [NormalSpace X] (C : ι → Set X) (hc : ∀ i, IsClosed (C i))
    (hd : ∀ i j, i ≠ j → Disjoint (C i) (C j)) :
    ∃ W : ι → Set X, (∀ i, IsOpen (W i) ∧ C i ⊆ W i) ∧
      ∀ i j, i ≠ j → Disjoint (W i) (W j) := by
  classical
  have sep (i j : ι) : ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ C i ⊆ U ∧ C j ⊆ V ∧
      (i ≠ j → Disjoint U V) := by
    by_cases h : i = j
    · exact ⟨univ, univ, isOpen_univ, isOpen_univ, subset_univ _, subset_univ _, fun k => (k h).elim⟩
    obtain ⟨U,V,hu,hv,cu,cv,d⟩ := normal_separation (hc i) (hc j) (hd i j h)
    exact ⟨U,V,hu,hv,cu,cv,fun _ => d⟩
  choose U V hu hv cu cv dis using sep
  refine ⟨fun i => (⋂ j, U i j) ∩ (⋂ j, V j i), fun i => ⟨
    (isOpen_iInter_of_finite (hu i)).inter (isOpen_iInter_of_finite (fun j => hv j i)),
    subset_inter (subset_iInter (cu i)) (subset_iInter (fun j => cv j i))⟩, ?_⟩
  exact fun i j h => (dis i j h).mono
    (inter_subset_left.trans (iInter_subset _ j)) (inter_subset_right.trans (iInter_subset _ i))

omit [NormedSpace ℝ E] in
private theorem bridge_between_balls {a b x y : E} (p : Path x y) {r s : ℝ}
    (hx : x ∈ ball a r) (hy : y ∈ ball b s) (dis : Disjoint (closedBall a r) (closedBall b s)) :
    ∃ u v : unitInterval, u < v ∧ dist (p u) a = r ∧ dist (p v) b = s ∧
      ∀ t ∈ Icc u v, r ≤ dist (p t) a ∧ s ≤ dist (p t) b := by
  let A t := dist (p t) a
  let B t := dist (p t) b
  have ca : Continuous A := p.continuous.dist continuous_const
  have cb : Continuous B := p.continuous.dist continuous_const
  have a0 : A 0 < r := by simpa [A] using hx
  have b1 : B 1 < s := by simpa [B] using hy
  have never (t) (h : A t ≤ r) : s < B t := lt_of_not_ge (disjoint_left.mp dis h)
  have b0 := never 0 a0.le
  have someB : (B ⁻¹' {s}).Nonempty := by
    obtain ⟨v,_,eq⟩ := intermediate_value_Icc' (show (0 : unitInterval) ≤ 1 from bot_le) cb.continuousOn ⟨b1.le,b0.le⟩
    exact ⟨v,eq⟩
  obtain ⟨v,hv,first⟩ := (isClosed_singleton.preimage cb).isCompact.exists_isLeast someB
  change B v = s at hv
  have av : r < A v := lt_of_not_ge fun h => (never v h).ne' hv
  let C := (A ⁻¹' {r}) ∩ Icc 0 v
  have someA : C.Nonempty := by
    obtain ⟨u,hu,eq⟩ := intermediate_value_Icc (show 0 ≤ v from bot_le) ca.continuousOn ⟨a0.le,av.le⟩
    exact ⟨u,eq,hu⟩
  obtain ⟨u,hu,last⟩ := ((isClosed_singleton.preimage ca).inter isClosed_Icc).isCompact.exists_isGreatest someA
  have au : A u = r := hu.1
  have uv : u < v := lt_of_le_of_ne hu.2.2 (fun h => av.ne' ((congrArg A h.symm).trans au))
  refine ⟨u,v,uv,au,hv,fun t ht => ⟨?_,?_⟩⟩
  · by_contra! bad
    obtain ⟨w,hw,eq⟩ := intermediate_value_Icc ht.2 ca.continuousOn ⟨bad.le,av.le⟩
    have wu := last (show w ∈ C from ⟨eq,bot_le,hw.2⟩)
    have tw : t = w := le_antisymm hw.1 (wu.trans ht.1)
    exact bad.ne (tw ▸ eq)
  · by_contra! bad
    obtain ⟨w,hw,eq⟩ := intermediate_value_Icc' (show 0 ≤ t from bot_le) cb.continuousOn ⟨bad.le,b0.le⟩
    have vw := first (show w ∈ B ⁻¹' {s} from eq)
    have wt : w = t := le_antisymm hw.2 (ht.2.trans vw)
    exact bad.ne (wt ▸ eq)

private theorem radial_parameter {a x : E} {r : ℝ} (hx : dist x a = r)
    (t : unitInterval) : dist (Path.segment a x t) a = t.val * r := by
  change dist (AffineMap.lineMap a x t.val) a = _
  rw [dist_lineMap_left,Real.norm_eq_abs,abs_of_nonneg t.property.1,dist_comm a x,hx]

private theorem radial_meet {a x y : E} {r : ℝ} (pos : 0 < r)
    (hx : dist x a = r) (hy : dist y a = r) (different : x ≠ y) :
    range (Path.segment a x) ∩ range (Path.segment a y) ⊆ {a} := by
  rintro _ ⟨⟨s,rfl⟩,t,eq⟩
  have radii := congrArg (fun z => dist z a) eq
  change dist (Path.segment a y t) a = dist (Path.segment a x s) a at radii
  rw [radial_parameter hy,radial_parameter hx] at radii
  have ts : t.val = s.val := mul_right_cancel₀ pos.ne' radii
  by_cases zero : s.val = 0
  · change AffineMap.lineMap _ _ s.val = a
    rw [zero,AffineMap.lineMap_apply_zero]
  · exfalso
    apply different
    change AffineMap.lineMap a y t.val = AffineMap.lineMap a x s.val at eq
    rw [ts] at eq
    simpa [AffineMap.lineMap_apply_module, smul_right_inj zero] using eq.symm

omit [NormedSpace ℝ E] in
private theorem choose_vertex_balls {ι κ : Type*} [Finite ι] [Finite κ]
    (v : κ → E) (hv : Injective v) (a b : ι → κ) (p : (i : ι) → Path (v (a i)) (v (b i)))
    (vertices : ∀ i k, v k ∈ range (p i) → k = a i ∨ k = b i)
    (U : ι → Set E) (ho : ∀ i, IsOpen (U i)) (hp : ∀ i, range (p i) ⊆ U i) :
    ∃ r : κ → ℝ, (∀ k, 0 < r k) ∧
      (∀ k l, k ≠ l → Disjoint (closedBall (v k) (r k)) (closedBall (v l) (r l))) ∧
      (∀ i k, k = a i ∨ k = b i → closedBall (v k) (r k) ⊆ U i) ∧
      (∀ i k, k ≠ a i → k ≠ b i → Disjoint (closedBall (v k) (r k)) (range (p i))) := by
  classical
  obtain ⟨W,hw,dis⟩ := disjoint_open_tubes (fun k => {v k}) (fun _ => isClosed_singleton)
    (fun i j h => disjoint_singleton.mpr (hv.ne h))
  let O (k : κ) (i : ι) := if k = a i ∨ k = b i then U i else (range (p i))ᶜ
  have good (k i) : IsOpen (O k i) ∧ v k ∈ O k i := by
    dsimp only [O]
    split_ifs with h
    · exact ⟨ho i,h.elim (fun e => e ▸ hp i ⟨0,(p i).source⟩) (fun e => e ▸ hp i ⟨1,(p i).target⟩)⟩
    · exact ⟨(isCompact_range (p i).continuous).isClosed.isOpen_compl,fun hk => h (vertices i k hk)⟩
  have pick (k) : ∃ r > 0, closedBall (v k) r ⊆ W k ∩ ⋂ i, O k i :=
    nhds_basis_closedBall.mem_iff.mp (((hw k).1.inter (isOpen_iInter_of_finite fun i => (good k i).1)).mem_nhds
      ⟨(hw k).2 rfl,mem_iInter.mpr (fun i => (good k i).2)⟩)
  choose r pos fit using pick
  have sub (k i) : closedBall (v k) (r k) ⊆ O k i := fun x hx => mem_iInter.mp ((fit k hx).2) i
  refine ⟨r,pos,fun k l h => (dis k l h).mono ((fit k).trans inter_subset_left)
    ((fit l).trans inter_subset_left),fun i k h => ?_,fun i k ha hb => ?_⟩
  · simpa only [O,if_pos h] using sub k i
  · exact disjoint_left.mpr (fun x hx => by simpa only [O,if_neg (not_or.mpr ⟨ha,hb⟩)] using sub k i hx)

omit [NormedSpace ℝ E] in
private theorem cut_interior_times {a b : E} (p : Path a b) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ∃ u v : unitInterval, 0 < u ∧ u < v ∧ v < 1 ∧ p u ∈ ball a r ∧ p v ∈ ball b s := by
  obtain ⟨m,hm,hm'⟩ := exists_between (show (0 : unitInterval) < 1 from zero_lt_one)
  have left : (0 : unitInterval) ∈ closure (Ioo 0 m) := by rw [closure_Ioo hm.ne]; exact ⟨le_rfl,hm.le⟩
  have right : (1 : unitInterval) ∈ closure (Ioo m 1) := by rw [closure_Ioo hm'.ne]; exact ⟨hm'.le,le_rfl⟩
  obtain ⟨u,hu,h0,h1⟩ := mem_closure_iff.mp left _ (isOpen_ball.preimage p.continuous)
    (show p 0 ∈ ball a r by rw [p.source]; exact mem_ball_self hr)
  obtain ⟨v,hv,h2,h3⟩ := mem_closure_iff.mp right _ (isOpen_ball.preimage p.continuous)
    (show p 1 ∈ ball b s by rw [p.target]; exact mem_ball_self hs)
  exact ⟨u,v,h0,h1.trans h2,h3,hu,hv⟩

/-- Polygonal middle portions join the vertex spheres. They lie in disjoint
corridors and avoid the interiors of all vertex balls. -/
private theorem polygonal_cores {ι κ : Type*} [Finite ι] [Finite κ]
    (v : κ → E) (a b : ι → κ) (ab : ∀ i, a i ≠ b i) (p : (i : ι) → Path (v (a i)) (v (b i)))
    (ip : ∀ i, Injective (p i)) (cross : ∀ i j, i ≠ j → ∀ t u, p i t = p j u → t = 0 ∨ t = 1)
    (U : ι → Set E) (ho : ∀ i, IsOpen (U i)) (hp : ∀ i t, t ∈ Ioo (0:unitInterval) 1 → p i t ∈ U i)
    (r : κ → ℝ) (pos : ∀ k, 0 < r k)
    (dis : ∀ k l, k ≠ l → Disjoint (closedBall (v k) (r k)) (closedBall (v l) (r l)))
    (away : ∀ i k, k ≠ a i → k ≠ b i → Disjoint (closedBall (v k) (r k)) (range (p i))) :
    ∃ (x y : ι → E) (q : (i : ι) → Path (x i) (y i)),
      (∀ i, dist (x i) (v (a i)) = r (a i) ∧ dist (y i) (v (b i)) = r (b i) ∧
        IsPolygonalPath (q i) ∧ Injective (q i) ∧ range (q i) ⊆ U i) ∧
      (∀ i j, i ≠ j → Disjoint (range (q i)) (range (q j))) ∧
      ∀ i k t, r k ≤ dist (q i t) (v k) := by
  classical
  choose l h hl ord hh left right using fun i => cut_interior_times (p i) (pos (a i)) (pos (b i))
  let C i := p i '' Icc (l i) (h i)
  have cc i : IsCompact (C i) := isCompact_Icc.image (p i).continuous
  have cd i j (ne : i ≠ j) : Disjoint (C i) (C j) := by
    apply disjoint_left.mpr
    rintro z ⟨t,ht,rfl⟩ ⟨u,_,eq⟩
    exact (cross i j ne t u eq.symm).elim ((lt_of_lt_of_le (hl i) ht.1).ne') ((ht.2.trans_lt (hh i)).ne)
  obtain ⟨W,hw,pair⟩ := disjoint_open_tubes C (fun i => (cc i).isClosed) cd
  let O i k : Set E := if k = a i ∨ k = b i then univ else (closedBall (v k) (r k))ᶜ
  have good i k : IsOpen (O i k) ∧ C i ⊆ O i k := by
    dsimp only [O]
    split_ifs with e
    · exact ⟨isOpen_univ,subset_univ _⟩
    · exact ⟨isClosed_closedBall.isOpen_compl,fun _ hz hball =>
        disjoint_left.mp (away i k (fun h => e (Or.inl h)) (fun h => e (Or.inr h))) hball (image_subset_range _ _ hz)⟩
  let T i := (W i ∩ U i) ∩ ⋂ k, O i k
  have tube i : IsOpen (T i) ∧ C i ⊆ T i :=
    ⟨((hw i).1.inter (ho i)).inter (isOpen_iInter_of_finite fun k => (good i k).1),
     subset_inter (subset_inter (hw i).2 (by
       rintro _ ⟨t,ht,rfl⟩; exact hp i t ⟨(hl i).trans_le ht.1,ht.2.trans_lt (hh i)⟩))
       (subset_iInter fun k => (good i k).2)⟩
  have reach i := exists_simple_polygonal_path_in_open (tube i).1
    (isPreconnected_Icc.image (p i) (p i).continuous.continuousOn) (tube i).2
    (mem_image_of_mem _ (left_mem_Icc.mpr (ord i).le)) (mem_image_of_mem _ (right_mem_Icc.mpr (ord i).le))
    ((ip i).ne (ord i).ne)
  choose P poly inj inside using reach
  choose u w uw start finish outside using fun i => bridge_between_balls (P i) (left i) (right i) (dis _ _ (ab i))
  let q i := (P i).subpath (u i) (w i)
  have sub i : range (q i) ⊆ T i := by
    rw [show range (q i) = _ from (P i).range_subpath_of_le _ _ (uw i).le]
    exact (image_subset_range _ _).trans (inside i)
  refine ⟨_,_,q,fun i => ⟨start i,finish i,(poly i).part _ _,part_inj (inj i) (uw i).ne,
    fun z hz => (sub i hz).1.2⟩,fun i j ne => (pair i j ne).mono
    (fun z hz => (sub i hz).1.1) (fun z hz => (sub j hz).1.1),?_⟩
  intro i k t
  have ht := mem_range_self (f := q i) t
  have rangeQ := (P i).range_subpath_of_le _ _ (uw i).le
  obtain ⟨s,hs,eq⟩ := (rangeQ.subset ht)
  by_cases ea : k = a i
  · rw [ea,← eq]; exact (outside i s hs).1
  by_cases eb : k = b i
  · rw [eb,← eq]; exact (outside i s hs).2
  have notmem := mem_iInter.mp (sub i ht).2 k
  exact (lt_of_not_ge (show ¬ dist (q i t) (v k) ≤ r k by
    simpa only [O,if_neg (not_or.mpr ⟨ea,eb⟩)] using notmem)).le

private theorem spoke_bound {a x : E} {r : ℝ} (hr : 0 < r) (hx : dist x a = r) :
    range (Path.segment a x) ⊆ closedBall a r := by
  rintro _ ⟨t,rfl⟩
  change dist _ a ≤ r
  rw [radial_parameter hx]
  exact mul_le_of_le_one_left hr.le t.property.2

private theorem spoke_tip {a x z : E} {r : ℝ} (hr : 0 < r) (hx : dist x a = r)
    (hz : z ∈ range (Path.segment a x)) (outside : r ≤ dist z a) : z = x := by
  obtain ⟨t,rfl⟩ := hz
  rw [radial_parameter hx] at outside
  have one : t = 1 := Subtype.ext (le_antisymm t.property.2 (by change (1 : ℝ) ≤ t.val; exact le_of_not_gt fun h => (mul_lt_of_lt_one_left hr h).not_ge outside))
  rw [one,(Path.segment a x).target]

private theorem add_spokes {a b x y : E} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hx : dist x a = r) (hy : dist y b = s) (dis : Disjoint (closedBall a r) (closedBall b s))
    (q : Path x y) (poly : IsPolygonalPath q) (iq : Injective q)
    (outA : ∀ t, r ≤ dist (q t) a) (outB : ∀ t, s ≤ dist (q t) b) :
    ∃ P : Path a b, IsPolygonalPath P ∧ Injective P ∧
      range P = range q ∪ (range (Path.segment a x) ∪ range (Path.segment b y)) := by
  have ax : a ≠ x := fun h => hr.ne' (hx ▸ dist_eq_zero.mpr h.symm)
  have yb : y ≠ b := fun h => hs.ne' (hy ▸ dist_eq_zero.mpr h)
  have rev : range (Path.segment y b) = range (Path.segment b y) := by
    rw [Path.range_segment,Path.range_segment,segment_symm]
  let F := (Path.segment a x).trans q
  have iF : Injective F := join_inj (segment_inj ax) iq (by
    intro u t eq
    apply iq
    rw [q.source]
    exact spoke_tip hr hx ⟨u,eq⟩ (outA t))
  refine ⟨F.trans (Path.segment y b),((IsPolygonalPath.segment _ _).join poly).join (.segment _ _),
    join_inj iF (segment_inj yb) ?_,?_⟩
  · intro u t eq
    have hz : Path.segment y b t ∈ range (Path.segment b y) := rev ▸ mem_range_self t
    have hf := mem_range_self (f := F) u
    rw [show range F = _ from (Path.segment a x).trans_range q] at hf
    rcases hf with h | ⟨s,he⟩
    · exact (disjoint_left.mp dis (spoke_bound hr hx h) (eq.symm ▸ spoke_bound hs hy hz)).elim
    · apply segment_inj yb
      rw [(Path.segment y b).source]
      exact spoke_tip hs hy hz ((he.trans eq) ▸ outB s)
  · rw [Path.trans_range,show range F = _ from (Path.segment a x).trans_range q,rev]
    exact Set.ext fun _ => by simp only [mem_union]; tauto

/-- From this point, every sufficiently short straight spoke ending in the
interior stays in the interior except possibly at its starting point. -/
private def HasInteriorSpokes (D : Set E) (z : E) : Prop :=
  ∃ r > 0, ∀ x ∈ ball z r, x ∈ interior D → openSegment ℝ z x ⊆ interior D

private theorem convex_spokes {D : Set E} (cv : Convex ℝ D) {z : E} (hz : z ∈ D) :
    HasInteriorSpokes D z :=
  ⟨1,zero_lt_one,fun _ _ hi => cv.openSegment_self_interior_subset_interior hz hi⟩

private theorem interior_spokes {D : Set E} {z : E} (hz : z ∈ interior D) :
    HasInteriorSpokes D z := by
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
  exact ⟨r,hr,fun x hx _ => (openSegment_subset_segment ..).trans
    (((convex_ball z r).segment_subset (mem_ball_self hr) hx).trans sub)⟩

private theorem relative_network {ι κ : Type*} [Finite ι] [Finite κ]
    (v : κ → E) (hv : Injective v) (a b : ι → κ) (ab : ∀ i, a i ≠ b i)
    (p : (i : ι) → Path (v (a i)) (v (b i))) (ip : ∀ i, Injective (p i))
    (vertices : ∀ i k, v k ∈ range (p i) → k = a i ∨ k = b i)
    (cross : ∀ i j, i ≠ j → ∀ t u, p i t = p j u → t = 0 ∨ t = 1)
    (U : ι → Set E) (ho : ∀ i, IsOpen (U i)) (hp : ∀ i, range (p i) ⊆ U i)
    (D : Set E) (spokes : ∀ k, HasInteriorSpokes D (v k))
    (ins : ∀ i t, t ∈ Ioo (0:unitInterval) 1 → p i t ∈ interior D) :
    ∃ P : (i : ι) → Path (v (a i)) (v (b i)),
      (∀ i, IsPolygonalPath (P i) ∧ Injective (P i) ∧ range (P i) ⊆ U i) ∧
      (∀ i t, t ∈ Ioo (0:unitInterval) 1 → P i t ∈ interior D) ∧
      (∀ i k, v k ∈ range (P i) → k = a i ∨ k = b i) ∧
      ∀ i j, i ≠ j → ∀ t u, P i t = P j u → t = 0 ∨ t = 1 := by
  classical
  choose R positive radial using spokes
  obtain ⟨r₀,pos₀,dis₀,fit₀,away₀⟩ := choose_vertex_balls v hv a b p vertices U ho hp
  let r k := min (r₀ k) (R k / 2)
  have pos k : 0 < r k := lt_min (pos₀ k) (half_pos (positive k))
  have sub k : closedBall (v k) (r k) ⊆ closedBall (v k) (r₀ k) := closedBall_subset_closedBall (min_le_left _ _)
  have dis i j h := (dis₀ i j h).mono (sub i) (sub j)
  have away i k ha hb := (away₀ i k ha hb).mono_left (sub k)
  obtain ⟨x,y,q,hq,pair,outside⟩ := polygonal_cores v a b ab p ip cross
    (fun i => U i ∩ interior D) (fun i => (ho i).inter isOpen_interior)
    (fun i t ht => ⟨hp i (mem_range_self t),ins i t ht⟩) r pos dis away
  let corner (i : ι) (d : Bool) := if d then b i else a i
  let tip (i : ι) (d : Bool) := if d then y i else x i
  let ray i d := range (Path.segment (v (corner i d)) (tip i d))
  have radius (i d) : dist (tip i d) (v (corner i d)) = r (corner i d) := by
    cases d
    · exact (hq i).1
    · exact (hq i).2.1
  have port (i d) : tip i d ∈ range (q i) := by
    cases d
    · exact ⟨0,(q i).source⟩
    · exact ⟨1,(q i).target⟩
  have rayBall i d : ray i d ⊆ closedBall (v (corner i d)) (r (corner i d)) :=
    spoke_bound (pos _) (radius i d)
  have ends (i d) : corner i d = a i ∨ corner i d = b i := by cases d <;> simp [corner]
  choose P poly inj trace using fun i => add_spokes (pos _) (pos _) (hq i).1 (hq i).2.1
    (dis _ _ (ab i)) (q i) (hq i).2.2.1 (hq i).2.2.2.1 (outside i (a i)) (outside i (b i))
  have classify {i z} (hz : z ∈ range (P i)) : z ∈ range (q i) ∨ ∃ d, z ∈ ray i d := by
    rcases (trace i ▸ hz) with h | h | h
    · exact Or.inl h
    · exact Or.inr ⟨false,h⟩
    · exact Or.inr ⟨true,h⟩
  have noCore {i j d z} (ne : i ≠ j) (h : z ∈ ray i d) (g : z ∈ range (q j)) : False := by
    obtain ⟨t,rfl⟩ := g
    have eq := spoke_tip (pos _) (radius i d) h (outside j (corner i d) t)
    exact disjoint_left.mp (pair i j ne) (port i d) (eq ▸ mem_range_self t)
  refine ⟨P,fun i => ⟨poly i,inj i,?_⟩,?_,?_,?_⟩
  · intro z hz
    rcases classify hz with h | ⟨d,h⟩
    · exact ((hq i).2.2.2.2 h).1
    · exact fit₀ i _ (ends i d) (sub _ (rayBall i d h))
  · intro i t ht
    rcases classify (mem_range_self (f := P i) t) with core | ⟨d,leg⟩
    · exact ((hq i).2.2.2.2 core).2
    have inTip := ((hq i).2.2.2.2 (port i d)).2
    change P i t ∈ range (Path.segment (v (corner i d)) (tip i d)) at leg
    rw [Path.range_segment,← insert_endpoints_openSegment] at leg
    rcases leg with center | tipHit | along
    · rcases ends i d with h | h
      · exact (ht.1.ne' (inj i (center.trans ((congrArg v h).trans (P i).source.symm)))).elim
      · exact (ht.2.ne (inj i (center.trans ((congrArg v h).trans (P i).target.symm)))).elim
    · exact tipHit.symm ▸ inTip
    · apply radial (corner i d) _ _ inTip along
      change dist _ _ < _
      rw [radius]
      exact (min_le_right _ _).trans_lt (half_lt_self (positive _))
  · intro i k hz
    rcases classify hz with ⟨t,eq⟩ | ⟨d,h⟩
    · have ho := outside i k t
      rw [eq,dist_self] at ho
      exact ((pos k).not_ge ho).elim
    by_cases eq : k = corner i d
    · exact eq ▸ ends i d
    exact (disjoint_left.mp (dis _ _ eq) (mem_closedBall_self (pos k).le) (rayBall i d h)).elim
  · intro i j ne t u eq
    have hi := classify (mem_range_self (f := P i) t)
    have hj := classify (show P i t ∈ range (P j) from ⟨u,eq.symm⟩)
    rcases hi with c | ⟨d,h⟩
    · rcases hj with k | ⟨e,k⟩
      · exact (disjoint_left.mp (pair i j ne) c k).elim
      · exact (noCore ne.symm k c).elim
    rcases hj with k | ⟨e,k⟩
    · exact (noCore ne h k).elim
    by_cases shared : corner i d = corner j e
    · have diff : tip i d ≠ tip j e := fun eq => disjoint_left.mp (pair i j ne) (port i d) (eq ▸ port j e)
      have rad := radius j e
      change P i t ∈ range (Path.segment (v (corner j e)) (tip j e)) at k
      rw [← shared] at k rad
      have atVertex : P i t = v (corner i d) := radial_meet (pos _) (radius i d) rad diff ⟨h,k⟩
      rcases ends i d with ea | eb
      · exact Or.inl ((inj i) (atVertex.trans ((congrArg v ea).trans (P i).source.symm)))
      · exact Or.inr ((inj i) (atVertex.trans ((congrArg v eb).trans (P i).target.symm)))
    exact (disjoint_left.mp (dis _ _ shared) (rayBall i d h) (rayBall j e k)).elim


/-- Simultaneously replace the edges of a finite embedded network by simple
polygonal arcs. Each arc stays in its own prescribed open set. All vertices
are fixed, including subdivision vertices, and different edges only meet
at the same common endpoints as before. -/
theorem polygonalize_finite_arcs {ι κ : Type*} [Finite ι] [Finite κ]
    (v : κ → E) (hv : Injective v) (a b : ι → κ) (ab : ∀ i, a i ≠ b i)
    (p : (i : ι) → Path (v (a i)) (v (b i))) (ip : ∀ i, Injective (p i))
    (vertices : ∀ i k, v k ∈ range (p i) → k = a i ∨ k = b i)
    (cross : ∀ i j, i ≠ j → ∀ t u, p i t = p j u → t = 0 ∨ t = 1)
    (U : ι → Set E) (ho : ∀ i, IsOpen (U i)) (hp : ∀ i, range (p i) ⊆ U i) :
    ∃ P : (i : ι) → Path (v (a i)) (v (b i)),
      (∀ i, IsPolygonalPath (P i) ∧ Injective (P i) ∧ range (P i) ⊆ U i) ∧
      (∀ i k, v k ∈ range (P i) → k = a i ∨ k = b i) ∧
      ∀ i j, i ≠ j → ∀ t u, P i t = P j u → t = 0 ∨ t = 1 := by
  obtain ⟨P,good,_,corners,separate⟩ := relative_network v hv a b ab p ip vertices cross U ho hp
    univ (fun _ => convex_spokes convex_univ trivial) (by simp)
  exact ⟨P,good,corners,separate⟩

/-- Join equal-time dyadic pieces using the usual midpoint concatenation. -/
private theorem join_dyadic {N : ℕ} (z : ℕ → E) (P : (i : Fin N) → Path (z i.val) (z (i.val+1)))
    (poly : ∀ i, IsPolygonalPath (P i)) (m k : ℕ) (bound : k + 2^m ≤ N) :
    ∃ Q : Path (z k) (z (k+2^m)), IsPolygonalPath Q ∧
      ∀ t, ∃ (i : Fin N) (s : unitInterval), Q t = P i s ∧
        (i.val : ℝ) + s.val = (k : ℝ) + (2:ℝ)^m * t.val := by
  induction m generalizing k with
  | zero =>
    let i : Fin N := ⟨k,by simpa using bound⟩
    exact ⟨P i,poly i,fun t => ⟨i,t,rfl,by simp [i]⟩⟩
  | succ m ih =>
    let L := 2^m
    have double : k + 2^(m+1) = k + L + 2^m := by dsimp [L]; rw [pow_succ]; omega
    obtain ⟨A,pa,infoA⟩ := ih k ((Nat.le_add_right (k+2^m) (2^m)).trans (double ▸ bound))
    obtain ⟨B,pb,infoB⟩ := ih (k+L) (double ▸ bound)
    let Q := (A.trans B).cast rfl (congrArg z double)
    refine ⟨Q,pa.join pb,?_⟩
    intro t
    change ∃ i s, (A.trans B) t = P i s ∧ _
    rw [Path.trans_apply]
    split_ifs with ht
    · obtain ⟨i,s,eq,h⟩ := infoA ⟨2*t.val,_⟩
      refine ⟨i,s,eq,?_⟩
      change (i.val : ℝ)+s.val = k + (2:ℝ)^m * (2*t.val) at h
      rw [h,pow_succ]; ring
    · obtain ⟨i,s,eq,h⟩ := infoB ⟨2*t.val-1,_⟩
      refine ⟨i,s,eq,?_⟩
      change (i.val : ℝ)+s.val = ((k+2^m : ℕ) : ℝ) + (2:ℝ)^m * (2*t.val-1) at h
      rw [h,pow_succ]; push_cast; ring

private theorem mesh_at_integer (k j : ℕ) (t : unitInterval) (eq : (k : ℝ) + t.val = j) :
    t = 0 ∨ t = 1 := by
  by_cases h : k < j
  · right
    have hn : (k : ℝ) + 1 ≤ j := by exact_mod_cast h
    exact Subtype.ext (le_antisymm t.property.2 (by change (1 : ℝ) ≤ t.val; linarith))
  · left
    have hn : (j : ℝ) ≤ k := by exact_mod_cast le_of_not_gt h
    exact Subtype.ext (le_antisymm (by change t.val ≤ (0 : ℝ); linarith) t.property.1)

private theorem mesh_cut {N : ℕ} (hN : 0 < N) (i : Fin N) (t : unitInterval) :
    ((i.val : ℝ)+t.val) / N ∈ Icc (0 : ℝ) 1 := by
  have hi : (i.val : ℝ)+1 ≤ N := by exact_mod_cast i.isLt
  exact ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) t.property.1) (Nat.cast_nonneg _),
    (div_le_one (by exact_mod_cast hN)).2 (by linarith [t.property.2])⟩

private theorem approximate_parametrized_arc {x y : E} (c : Path x y)
    (simple : ∀ {s t}, c s = c t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0))
    (D : Set E) (spokes : ∀ t, HasInteriorSpokes D (c t))
    (ins : ∀ t ∈ Ioo (0:unitInterval) 1, c t ∈ interior D)
    {ε : ℝ} (pos : 0 < ε) (depth : ℕ) :
    ∃ (m : ℕ) (Q : Path x y), depth ≤ m ∧ IsPolygonalPath Q ∧
      (∀ s t, Q s = Q t → c s = c t) ∧
      (∀ t ∈ Ioo (0:unitInterval) 1, Q t ∈ interior D) ∧
      (∀ t, dist (Q t) (c t) < ε) ∧
      ∀ (j : ℕ) (t : unitInterval), t.val = (j : ℝ) / (2:ℝ)^m → Q t = c t := by
  classical
  obtain ⟨δ,hd,modulus⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous c.continuous) (ε/2) (half_pos pos)
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one hd (show (2:ℝ)⁻¹ < 1 by norm_num)
  let m := max k depth + 1
  let N := 2^m
  have size : 1 < N := one_lt_pow₀ (by decide) (by dsimp [m]; omega)
  have pn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have castN : (N : ℝ) = (2:ℝ)^m := by dsimp [N]; push_cast; rfl
  have fine : 1 / (N:ℝ) < δ := by
    rw [castN,one_div,← inv_pow]
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (show k ≤ m by dsimp [m]; omega)).trans_lt hk
  let time (i : Fin N) (t : unitInterval) : unitInterval := ⟨_,mesh_cut (by omega) i t⟩
  let tick (j : ℕ) := projIcc (0:ℝ) 1 zero_le_one ((j:ℝ)/N)
  have tickVal {j : ℕ} (h : j ≤ N) : (tick j).val = (j:ℝ)/N := congrArg Subtype.val
    (projIcc_of_mem _ (show (j:ℝ)/N ∈ Icc 0 1 from ⟨by positivity,(div_le_one pn).mpr (by exact_mod_cast h)⟩))
  have start (i : Fin N) : time i 0 = tick i.val := by
    apply Subtype.ext; rw [tickVal i.isLt.le]; change (_ + 0)/_ = _; rw [add_zero]
  have finish (i : Fin N) : time i 1 = tick (i.val+1) := by
    apply Subtype.ext; rw [tickVal i.isLt]; change (_ + 1)/_ = _; push_cast; rfl
  let z (j : ℕ) := c (tick j)
  let p (i : Fin N) : Path (z i.val) (z (i.val+1)) := {
    toFun := fun t => c (time i t)
    continuous_toFun := c.continuous.comp (Continuous.subtype_mk (by fun_prop) _)
    source' := congrArg c (start i)
    target' := congrArg c (finish i) }
  have raw {i j : Fin N} {s t : unitInterval} (h : time i s = time j t) :
      (i.val:ℝ)+s.val = (j.val:ℝ)+t.val :=
    (div_left_inj' pn.ne').mp (congrArg Subtype.val h)
  have boundary {i : Fin N} {s : unitInterval} (h : time i s = 0 ∨ time i s = 1) : s = 0 ∨ s = 1 := by
    rcases h with h | h
    · have e : ((i.val:ℝ)+s.val)/N = 0 := congrArg Subtype.val h
      exact mesh_at_integer i.val 0 s (by rw [div_eq_iff pn.ne'] at e; simpa using e)
    · have e : ((i.val:ℝ)+s.val)/N = 1 := congrArg Subtype.val h
      exact mesh_at_integer i.val N s (by rw [div_eq_iff pn.ne'] at e; simpa using e)
  have width (i : Fin N) (t u : unitInterval) : dist (time i t) (time i u) ≤ 1 / (N:ℝ) := by
    change |((i.val:ℝ)+t.val)/N - ((i.val:ℝ)+u.val)/N| ≤ _
    rw [← sub_div,add_sub_add_left_eq_sub,abs_div,abs_of_pos pn]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith [t.property.1,u.property.2],by linarith [t.property.2,u.property.1]⟩) pn.le
  have notEnds (i : Fin N) (t u : unitInterval) (h : time i t = 0) (g : time i u = 1) : False := by
    have hle := width i t u
    rw [h,g] at hle
    change |(0:ℝ)-1| ≤ _ at hle
    norm_num at hle
    have hn : (1:ℝ) < N := by exact_mod_cast size
    exact (inv_lt_one_of_one_lt₀ hn).not_ge hle
  have ip (i : Fin N) : Injective (p i) := by
    intro t u eq
    rcases simple eq with h | ⟨h,g⟩ | ⟨h,g⟩
    · exact Subtype.ext (add_left_cancel (raw h))
    · exact (notEnds i t u h g).elim
    · exact (notEnds i u t g h).elim
  have cross (i j : Fin N) (ne : i ≠ j) (t u : unitInterval) (eq : p i t = p j u) : t = 0 ∨ t = 1 := by
    rcases simple eq with h | ⟨h,_⟩ | ⟨h,_⟩
    · have he := raw h
      rcases lt_or_gt_of_ne (fun e => ne (Fin.ext e)) with lt | gt
      · have hlt : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast lt
        exact Or.inr (Subtype.ext (le_antisymm t.property.2 (by change (1 : ℝ) ≤ t.val; linarith [u.property.1])))
      · have hlt : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast gt
        exact Or.inl (Subtype.ext (le_antisymm (by change t.val ≤ (0 : ℝ); linarith [u.property.2]) t.property.1))
    · exact boundary (Or.inl h)
    · exact boundary (Or.inr h)
  let V := range (fun j : Fin (N+1) => z j.val)
  let a (i : Fin N) : V := ⟨z i.val, i.castSucc,rfl⟩
  let b (i : Fin N) : V := ⟨z (i.val+1), i.succ,rfl⟩
  have ab (i : Fin N) : a i ≠ b i := fun e => zero_ne_one ((ip i)
    ((p i).source.trans ((congrArg Subtype.val e).trans (p i).target.symm)))
  have vertices (i : Fin N) (v : V) (h : v.val ∈ range (p i)) : v = a i ∨ v = b i := by
    obtain ⟨t,et⟩ := h
    obtain ⟨j,ej⟩ := v.property
    have endT : t = 0 ∨ t = 1 := by
      rcases simple (et.trans ej.symm) with h | ⟨h,_⟩ | ⟨h,_⟩
      · have e := congrArg Subtype.val h
        change ((i.val:ℝ)+t.val)/N = (tick j.val).val at e
        rw [tickVal (by omega : j.val ≤ N)] at e
        exact mesh_at_integer _ _ _ ((div_left_inj' pn.ne').mp e)
      · exact boundary (Or.inl h)
      · exact boundary (Or.inr h)
    rcases endT with rfl | rfl
    · exact Or.inl (Subtype.ext (et.symm.trans (p i).source))
    · exact Or.inr (Subtype.ext (et.symm.trans (p i).target))
  let U (i : Fin N) := ball (z i.val) (ε/2)
  have inside i : range (p i) ⊆ U i := by
    rintro _ ⟨t,rfl⟩
    change dist (c (time i t)) (c (tick i.val)) < _
    rw [← start]
    exact modulus ((width i t 0).trans_lt fine)
  obtain ⟨P,prop,inner,_,pcross⟩ := relative_network (Subtype.val : V → E) Subtype.val_injective
    a b ab p ip vertices cross U (fun _ => isOpen_ball) inside D (by
      rintro ⟨_,j,rfl⟩; exact spokes _) (by
      intro i t ht
      apply ins
      change 0 < ((i.val:ℝ)+t.val)/N ∧ ((i.val:ℝ)+t.val)/N < 1
      have ht0 : 0 < t.val := ht.1
      have ht1 : t.val < 1 := ht.2
      have hN : (i.val:ℝ) + 1 ≤ N := by exact_mod_cast i.isLt
      exact ⟨div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) ht0) pn,(div_lt_one pn).mpr (by linarith)⟩)
  have fibers (i j : Fin N) (t u : unitInterval) : P i t = P j u ↔ p i t = p j u := by
    by_cases ij : i = j
    · subst j
      exact ⟨fun h => congrArg (p i) ((prop i).2.1 h),fun h => congrArg (P i) (ip i h)⟩
    have atEnds (i) {t : unitInterval} (e : t = 0 ∨ t = 1) : P i t = p i t :=
      e.elim (fun h => h ▸ (P i).source.trans (p i).source.symm)
        (fun h => h ▸ (P i).target.trans (p i).target.symm)
    constructor
    · intro h
      exact (atEnds i (pcross i j ij t u h)).symm.trans (h.trans (atEnds j (pcross j i (Ne.symm ij) u t h.symm)))
    · intro h
      exact (atEnds i (cross i j ij t u h)).trans (h.trans (atEnds j (cross j i (Ne.symm ij) u t h.symm)).symm)
  obtain ⟨q,poly,track⟩ := join_dyadic z P (fun i => (prop i).1) m 0 (by simp [N])
  have t0 : tick 0 = 0 := by apply Subtype.ext; rw [tickVal (Nat.zero_le _)]; simp
  have tN : tick (0+2^m) = 1 := by
    apply Subtype.ext
    rw [Nat.zero_add,tickVal (le_refl N)]; exact div_self pn.ne'
  let Q : Path x y := q.cast ((congrArg c t0).trans c.source).symm ((congrArg c tN).trans c.target).symm
  have tracks (t : unitInterval) : ∃ i s, Q t = P i s ∧ time i s = t := by
    obtain ⟨i,s,eq,he⟩ := track t
    refine ⟨i,s,eq,Subtype.ext ?_⟩
    change ((i.val:ℝ) + s.val)/N = t.val
    apply (div_eq_iff pn.ne').mpr
    rw [he, Nat.cast_zero,zero_add,castN,mul_comm]
  refine ⟨m,Q,(le_max_right k depth).trans (Nat.le_succ _),poly,?_,?_,?_,?_⟩
  · intro t u eq
    obtain ⟨i,s,et,st⟩ := tracks t
    obtain ⟨j,r,eu,ru⟩ := tracks u
    exact (congrArg c st.symm).trans (((fibers i j s r).mp (et.symm.trans (eq.trans eu))).trans (congrArg c ru))
  · intro t ht
    obtain ⟨i,s,eq,st⟩ := tracks t
    rw [eq]
    by_cases zero : s = 0
    · subst s
      rw [(P i).source]
      change c (tick i.val) ∈ interior D
      rw [(start i).symm.trans st]; exact ins t ht
    by_cases one : s = 1
    · subst s
      rw [(P i).target]
      change c (tick (i.val+1)) ∈ interior D
      rw [(finish i).symm.trans st]; exact ins t ht
    exact inner i s ⟨lt_of_le_of_ne bot_le (Ne.symm zero),lt_of_le_of_ne le_top one⟩
  · intro t
    obtain ⟨i,s,eq,st⟩ := tracks t
    rw [eq,← st]
    have left := (prop i).2.2 (mem_range_self s)
    have right := inside i (mem_range_self s)
    exact (dist_triangle_right _ _ (z i.val)).trans_lt ((add_lt_add left right).trans_eq (add_halves ε))
  · intro j t ht
    obtain ⟨i,s,eq,st⟩ := tracks t
    have raw : ((i.val:ℝ)+s.val)/N = (j:ℝ)/N := (congrArg Subtype.val st).trans (castN ▸ ht)
    rcases mesh_at_integer _ _ _ ((div_left_inj' pn.ne').mp raw) with rfl | rfl
    · exact eq.trans ((P i).source.trans (congrArg c ((start i).symm.trans st)))
    · exact eq.trans ((P i).target.trans (congrArg c ((finish i).symm.trans st)))


/-- Approximate an arbitrary parametrized simple closed curve by a simple
closed polygonal path at the same parameter values. All points of a
sufficiently fine dyadic subdivision are fixed. -/
theorem uniform_polygonal_loop_approx {x : E} (c : Path x x) (hi : InjOn c (Ico 0 1))
    {ε : ℝ} (pos : 0 < ε) (depth : ℕ) :
    ∃ (m : ℕ) (Q : Path x x), depth ≤ m ∧ IsPolygonalPath Q ∧ InjOn Q (Ico 0 1) ∧
      (∀ t, dist (Q t) (c t) < ε) ∧
      ∀ (j : ℕ) (t : unitInterval), t.val = (j : ℝ) / (2:ℝ)^m → Q t = c t := by
  obtain ⟨m,Q,level,poly,fibers,_,near,marks⟩ := approximate_parametrized_arc c
    (fun {_ _} h => closed_loop_fiber c hi h) univ (fun _ => convex_spokes convex_univ trivial) (by simp) pos depth
  exact ⟨m,Q,level,poly,fun _ hs _ ht eq => hi hs ht (fibers _ _ eq),near,marks⟩

private theorem approximate_simple_crosscut {x y : E} (c : Path x y) (ic : Injective c)
    {D : Set E} (spokes : ∀ t, HasInteriorSpokes D (c t))
    (ins : ∀ t ∈ Ioo (0:unitInterval) 1, c t ∈ interior D) {ε : ℝ} (pos : 0 < ε) (depth : ℕ) :
    ∃ (m : ℕ) (q : Path x y), depth ≤ m ∧ IsPolygonalPath q ∧ Injective q ∧
      (∀ t ∈ Ioo (0:unitInterval) 1, q t ∈ interior D) ∧ (∀ t, dist (q t) (c t) < ε) ∧
      ∀ (j : ℕ) (t : unitInterval), t.val = (j : ℝ)/(2:ℝ)^m → q t = c t := by
  obtain ⟨m,q,lev,poly,fib,inside,near,marks⟩ := approximate_parametrized_arc c
    (fun {_ _} h => Or.inl (ic h)) D spokes ins pos depth
  exact ⟨m,q,lev,poly,fun _ _ h => ic (fib _ _ h),inside,near,marks⟩


/-- A simple continuous crosscut of a convex set admits same-parameter
polygonal approximations inside the set with exact dyadic interpolation. -/
theorem uniform_polygonal_crosscut_approx {x y : E} (c : Path x y) (ic : Injective c)
    {D : Set E} (cv : Convex ℝ D) (hx : x ∈ D) (hy : y ∈ D)
    (ins : ∀ t ∈ Ioo (0:unitInterval) 1, c t ∈ interior D) {ε : ℝ} (pos : 0 < ε) (depth : ℕ) :
    ∃ (m : ℕ) (q : Path x y), depth ≤ m ∧ IsPolygonalPath q ∧ Injective q ∧
      (∀ t ∈ Ioo (0:unitInterval) 1, q t ∈ interior D) ∧ (∀ t, dist (q t) (c t) < ε) ∧
      ∀ (j : ℕ) (t : unitInterval), t.val = (j : ℝ)/(2:ℝ)^m → q t = c t := by
  have all (t : unitInterval) : c t ∈ D := by
    by_cases h : t = 0
    · simpa [h,c.source] using hx
    by_cases k : t = 1
    · simpa [k,c.target] using hy
    exact interior_subset (ins t ⟨lt_of_le_of_ne bot_le (Ne.symm h),lt_of_le_of_ne le_top k⟩)
  exact approximate_simple_crosscut c ic (fun t => convex_spokes cv (all t)) ins pos depth

private theorem unit_circle_traversal :
    ∃ z : ↥(sphere (0:Plane) 1), ∃ A : Path z z, Surjective A ∧ InjOn A (Ico 0 1) := by
  let M := Complex.orthonormalBasisOneI.repr
  have himg : M '' sphere (0 : ℂ) 1 = sphere 0 1 := by
    ext w
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact mem_sphere_zero_iff_norm.mpr ((M.norm_map u).trans (mem_sphere_zero_iff_norm.mp hu))
    · intro hw
      exact ⟨M.symm w,mem_sphere_zero_iff_norm.mpr ((M.symm.norm_map w).trans (mem_sphere_zero_iff_norm.mp hw)),
        M.apply_symm_apply w⟩
  let d := (M.toHomeomorph.image (sphere (0:ℂ) 1)).trans (Homeomorph.setCongr himg)
  let e := (AddCircle.homeomorphCircle (T := (1:ℝ)) one_ne_zero).trans d
  let A : Path (e 0) (e 0) := {
    toFun := fun t => e (t.val : UnitAddCircle)
    continuous_toFun := e.continuous.comp ((AddCircle.continuous_mk' (1:ℝ)).comp continuous_subtype_val)
    source' := congrArg e (by simp)
    target' := congrArg e (AddCircle.coe_period (1:ℝ)) }
  refine ⟨_,A,?_,?_⟩
  · intro z
    obtain ⟨t,ht,eq⟩ := (AddCircle.coe_image_Icc_eq (1:ℝ) 0).superset (mem_univ (e.symm z))
    exact ⟨⟨t,by simpa using ht⟩,(congrArg e eq).trans (e.apply_symm_apply z)⟩
  · intro s hs t ht eq
    apply Subtype.ext
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0:ℝ))
      (by simpa using (show s.val ∈ Ico 0 1 from hs))
      (by simpa using (show t.val ∈ Ico 0 1 from ht))).mp (e.injective eq)

private theorem loop_same {Y : Type*} [TopologicalSpace Y] {y : Y} (B : Path y y)
      {s t : unitInterval} (h : s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) : B s = B t := by
    rcases h with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · exact B.source.trans B.target.symm
    · exact B.target.trans B.source.symm

omit [NormedSpace ℝ E] in
private theorem identify_loop_boundary {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {z : X} (A : Path z z) (sur : Surjective A) (ia : InjOn A (Ico 0 1))
    {x : E} (Q : Path x x) (iq : InjOn Q (Ico 0 1)) :
    ∃ b : X ≃ₜ ↥(range Q), ∀ t, (b (A t)).val = Q t := by
  classical
  let pick (y : X) := Classical.choose (sur y)
  have spec y : A (pick y) = y := Classical.choose_spec (sur y)
  let f (y : X) : ↥(range Q) := ⟨Q (pick y),mem_range_self _⟩
  have agrees t : (f (A t)).val = Q t := loop_same Q (closed_loop_fiber A ia (spec _))
  have cf : Continuous f := by
    apply (A.continuous.isClosedMap.isQuotientMap A.continuous sur).continuous_iff.mpr
    apply (Q.continuous.subtype_mk (fun t => mem_range_self t)).congr
    exact fun t => Subtype.ext (agrees t).symm
  have bij : Bijective f := by
    constructor
    · intro y w eq
      exact (spec y).symm.trans ((loop_same A (closed_loop_fiber Q iq (congrArg Subtype.val eq))).trans (spec w))
    · rintro ⟨y,t,rfl⟩
      exact ⟨A t,Subtype.ext (agrees t)⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f bij) cf,agrees⟩

open Filter in
/-- Plane homeomorphisms with polygonal rims approximate the specified
Jordan parametrization uniformly on the entire source circle. -/
theorem jordan_charts_uniform_on_circle {K : Set Plane}
    (b : ↥(sphere (0:Plane) 1) ≃ₜ ↥K) :
    ∃ (H : ℕ → Plane ≃ₜ Plane) (m : ℕ → ℕ) (P : (n : ℕ) → SimplePolygonVertices Plane (m n)),
      (∀ n, H n '' sphere 0 1 = (P n).trace) ∧
      TendstoUniformly (fun n (w : ↥(sphere (0:Plane) 1)) => H n w.val) (fun w => (b w).val) atTop := by
  obtain ⟨z,A,sur,ia⟩ := unit_circle_traversal
  let c : Path (b z).val (b z).val := A.map (continuous_subtype_val.comp b.continuous)
  have ic : InjOn c (Ico 0 1) := fun _ hs _ ht h => ia hs ht (b.injective (Subtype.ext h))
  have oneChart (n : ℕ) : ∃ H : Plane ≃ₜ Plane, ∃ m, ∃ P : SimplePolygonVertices Plane m,
      H '' sphere 0 1 = P.trace ∧ ∀ w : ↥(sphere (0:Plane) 1), dist (H w.val) (b w).val < 1/((n:ℝ)+1) := by
    obtain ⟨_,Q,_,poly,iq,near,_⟩ := uniform_polygonal_loop_approx c ic
      (show 0 < 1/((n:ℝ)+1) by positivity) n
    obtain ⟨u,matchQ⟩ := identify_loop_boundary A sur ia Q iq
    obtain ⟨H,matchH⟩ := extend_boundary_of_polygonal_loop Q poly iq u
    obtain ⟨m,P,trace⟩ := exists_simplePolygonVertices Q poly iq
    refine ⟨H,m,P,?_,?_⟩
    · rw [trace]
      ext y
      constructor
      · rintro ⟨w,hw,rfl⟩
        rw [matchH ⟨w,hw⟩]; exact (u ⟨w,hw⟩).property
      · rintro ⟨t,rfl⟩
        exact ⟨_,(A t).property,(matchH (A t)).trans (matchQ t)⟩
    · intro w
      obtain ⟨t,rfl⟩ := sur w
      rw [matchH,matchQ]
      exact near t
  choose H m P trace near using oneChart
  refine ⟨H,m,P,trace,Metric.tendstoUniformly_iff.mpr ?_⟩
  intro ε pos
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const pos] with n small w
  exact (dist_comm _ _).trans_lt ((near n w).trans small)


private theorem rim_modulus {K : Set Plane} (e : ↥(sphere (0:Plane) 1) ≃ₜ ↥K)
    {ε : ℝ} (pos : 0 < ε) :
    ∃ δ > 0, ∀ x y, (dist x y < δ → dist (e x) (e y) < ε) ∧
      (dist (e x) (e y) < δ → dist x y < ε) := by
  letI : CompactSpace ↥K := e.compactSpace
  obtain ⟨u,hu,f⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous e.continuous) ε pos
  obtain ⟨v,hv,g⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous e.symm.continuous) ε pos
  refine ⟨min u v,lt_min hu hv,fun x y => ⟨fun h => f (h.trans_le (min_le_left _ _)),?_⟩⟩
  intro h
  simpa only [Homeomorph.symm_apply_apply] using g (h.trans_le (min_le_right _ _))

open Filter in
/-- For an arbitrary Jordan parametrization the polygonal plane charts can
be chosen with one modulus for both directions on all their corresponding
boundaries. The inverse estimate compares points on the same moving rim. -/
theorem jordan_charts_with_boundary_control {K : Set Plane}
    (b : ↥(sphere (0:Plane) 1) ≃ₜ ↥K) :
    ∃ (H : ℕ → Plane ≃ₜ Plane) (m : ℕ → ℕ) (P : (n : ℕ) → SimplePolygonVertices Plane (m n)),
      (∀ n, H n '' sphere 0 1 = (P n).trace) ∧
      TendstoUniformly (fun n (w : ↥(sphere (0:Plane) 1)) => H n w.val) (fun w => (b w).val) atTop ∧
      ∀ ε > 0, ∃ δ > 0, ∀ n (x y : ↥(sphere (0:Plane) 1)),
        (dist x y < δ → dist (H n x.val) (H n y.val) < ε) ∧
        (dist (H n x.val) (H n y.val) < δ → dist x y < ε) := by
  obtain ⟨H,m,P,eq,lim⟩ := jordan_charts_uniform_on_circle b
  refine ⟨H,m,P,eq,lim,?_⟩
  intro ε pos
  let good (n : ℕ) (d : ℝ) := ∀ x y : ↥(sphere (0:Plane) 1),
    (dist x y < d → dist (H n x.val) (H n y.val) < ε) ∧
    (dist (H n x.val) (H n y.val) < d → dist x y < ε)
  have shrink {n d e} (h : d ≤ e) (g : good n e) : good n d :=
    fun x y => ⟨fun k => (g x y).1 (k.trans_le h),fun k => (g x y).2 (k.trans_le h)⟩
  have first (N : ℕ) : ∃ d > 0, ∀ n < N, good n d := by
    induction N with
    | zero => exact ⟨1,one_pos,fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ N ih =>
      obtain ⟨u,hu,all⟩ := ih
      obtain ⟨v,hv,last⟩ := rim_modulus ((H N).image (sphere (0:Plane) 1)) pos
      refine ⟨min u v,lt_min hu hv,fun n hn => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hn with lt | rfl
      · exact shrink (min_le_left _ _) (all n lt)
      · exact shrink (min_le_right _ _) last
  obtain ⟨d,dp,hb⟩ := rim_modulus b (show 0 < ε/3 by positivity)
  obtain ⟨N,near⟩ := eventually_atTop.mp (Metric.tendstoUniformly_iff.mp lim (min (ε/3) (d/3))
    (lt_min (by positivity) (by positivity)))
  have tail (n) (hn : N ≤ n) : good n (d/3) := by
    intro x y
    have ex := near n hn x
    have ey := near n hn y
    constructor
    · intro h
      have between := (hb x y).1 (h.trans_le (by linarith : d/3 ≤ d))
      change dist (b x).val (b y).val < ε/3 at between
      have tri := dist_triangle4_right (H n x.val) (H n y.val) (b x).val (b y).val
      rw [dist_comm (H n x.val) (b x).val,dist_comm (H n y.val) (b y).val] at tri
      linarith [ex.trans_le (min_le_left _ _),ey.trans_le (min_le_left _ _)]
    · intro h
      have tri := dist_triangle4_right (b x).val (b y).val (H n x.val) (H n y.val)
      have between : dist (b x).val (b y).val < d := by
        linarith [ex.trans_le (min_le_right _ _),ey.trans_le (min_le_right _ _)]
      exact ((hb x y).2 between).trans (by linarith)
  obtain ⟨u,hu,small⟩ := first N
  exact ⟨min u (d/3),lt_min hu (by positivity),fun n => by
    rcases lt_or_ge n N with h | h
    · exact shrink (min_le_left _ _) (small n h)
    · exact shrink (min_le_right _ _) (tail n h)⟩

end PolygonalNetwork


section LocalPolygonMoves
open Metric

private theorem mapsTo_of_fixed_outside {X : Type*} {U : Set X} {H : X → X}
    (inj : Injective H) (fixed : ∀ x ∉ U, H x = x) : MapsTo H U U := by
  intro x hx
  by_contra hn
  have e : H x = x := inj (fixed _ hn)
  exact hn (e.symm ▸ hx)

private theorem confined_triangle_reduction {U K : Set Plane} (hU : IsOpen U)
    (conv : Convex ℝ U) (ears : EarDecomposition K) (sub : K ⊆ U) :
    ∃ (T : Affine.Triangle ℝ Plane) (H : Plane ≃ₜ Plane), (∀ x ∉ U, H x = x) ∧
      H '' K = segment ℝ (T.points 0) (T.points 2) ∪
        (segment ℝ (T.points 0) (T.points 1) ∪ segment ℝ (T.points 1) (T.points 2)) := by
  induction ears with
  | triangle T => exact ⟨T, Homeomorph.refl _, fun _ _ => rfl, image_id _⟩
  | attach T F closed clear _ ih =>
    let sides := segment ℝ (T.points 0) (T.points 1) ∪ segment ℝ (T.points 1) (T.points 2)
    let base := segment ℝ (T.points 0) (T.points 2)
    have h0 := sub (Or.inr (Or.inl (left_mem_segment ℝ (T.points 0) (T.points 1))))
    have h1 := sub (Or.inr (Or.inl (right_mem_segment ℝ (T.points 0) (T.points 1))))
    have h2 := sub (Or.inr (Or.inr (right_mem_segment ℝ (T.points 1) (T.points 2))))
    have hull : convexHull ℝ {T.points 0,T.points 1,T.points 2} ⊆ U :=
      convexHull_min (by simpa only [insert_subset_iff,singleton_subset_iff] using And.intro h0 (And.intro h1 h2)) conv
    have small : F ∪ base ⊆ U := union_subset (subset_union_left.trans sub) (conv.segment_subset h0 h2)
    obtain ⟨S,J,jfix,jmap⟩ := ih small
    obtain ⟨D,fix,hm⟩ := remove_triangle_ear T (F ∪ Uᶜ) (closed.union hU.isClosed_compl) (by
      intro z hz
      rcases hz.1 with h | h
      · exact clear ⟨h,hz.2⟩
      · exact (h (hull hz.2)).elim)
    have df : ∀ x ∉ U, D x = x := fun x hx => fix x (Or.inr hx)
    have inside := mapsTo_of_fixed_outside D.injective df
    have reduce : D '' (F ∪ sides) = F ∪ base := by
      change D '' ((F ∪ Uᶜ) ∪ sides) = (F ∪ Uᶜ) ∪ base at hm
      apply Subset.antisymm
      · rintro _ ⟨y,hy,rfl⟩
        have hy' : y ∈ (F ∪ Uᶜ) ∪ sides := hy.elim (fun h => Or.inl (Or.inl h)) Or.inr
        have zout := inside (sub hy)
        rcases hm.subset (mem_image_of_mem D hy') with (h | h) | h
        · exact Or.inl h
        · exact (h zout).elim
        · exact Or.inr h
      · intro z hz
        have hz' : z ∈ (F ∪ Uᶜ) ∪ base := hz.elim (fun h => Or.inl (Or.inl h)) Or.inr
        obtain ⟨y,hy,eq⟩ := hm.symm.subset hz'
        refine ⟨y,?_,eq⟩
        rcases hy with (h | h) | h
        · exact Or.inl h
        · exact (h (((df y h).symm.trans eq).symm ▸ small hz)).elim
        · exact Or.inr h
    exact ⟨S,D.trans J,fun x hx => (congrArg J (df x hx)).trans (jfix x hx),
      (image_comp J D _).trans ((congrArg (Set.image J) reduce).trans jmap)⟩

/-- The whole ear reduction of a polygon in a bounded open convex region
can be made inside that region. Both directions move each point by at most
its diameter, independently of the number of ears. -/
theorem polygonal_loop_to_triangle_in {x : Plane} (c : Path x x) (poly : IsPolygonalPath c)
    (simple : InjOn c (Ico 0 1)) {U : Set Plane} (hU : IsOpen U) (conv : Convex ℝ U)
    (bounded : Bornology.IsBounded U) (sub : range c ⊆ U) :
    ∃ (T : Affine.Triangle ℝ Plane) (H : Plane ≃ₜ Plane),
      H '' range c = segment ℝ (T.points 0) (T.points 2) ∪
        (segment ℝ (T.points 0) (T.points 1) ∪ segment ℝ (T.points 1) (T.points 2)) ∧
      (∀ z ∉ U, H z = z) ∧ ∀ z, dist (H z) z ≤ diam U ∧ dist (H.symm z) z ≤ diam U := by
  obtain ⟨T,H,fix,trace⟩ := confined_triangle_reduction hU conv (polygonal_loop_ears c poly simple) sub
  have bound (z : Plane) : dist (H z) z ≤ diam U := by
    by_cases hz : z ∈ U
    · exact dist_le_diam_of_mem bounded (mapsTo_of_fixed_outside H.injective fix hz) hz
    · simpa only [fix z hz,dist_self] using (diam_nonneg : 0 ≤ diam U)
  exact ⟨T,H,trace,fix,fun z => ⟨bound z,by
    simpa only [H.apply_symm_apply,dist_comm z] using bound (H.symm z)⟩⟩

private theorem combine_disjoint_moves {X ι : Type*} [TopologicalSpace X] [Finite ι]
    (U : ι → Set X) (dis : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (J : ι → X ≃ₜ X) (fix : ∀ i x, x ∉ U i → J i x = x) :
    ∃ H : X ≃ₜ X, (∀ i x, x ∈ U i → H x = J i x) ∧ (∀ x ∉ ⋃ i, U i, H x = x) := by
  classical
  letI := Fintype.ofFinite ι
  have build (s : Finset ι) : ∃ H : X ≃ₜ X,
      (∀ i ∈ s, ∀ x ∈ U i, H x = J i x) ∧ (∀ x, (∀ i ∈ s, x ∉ U i) → H x = x) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨Homeomorph.refl _,by simp,fun _ _ => rfl⟩
    | @insert j s fresh ih =>
      obtain ⟨H,matchH,fixH⟩ := ih
      refine ⟨H.trans (J j),?_,?_⟩
      · intro i hi x hx
        change J j (H x) = J i x
        rcases Finset.mem_insert.mp hi with rfl | old
        · rw [fixH x (fun k hk => disjoint_left.mp (dis i k (fun e => fresh (e.symm ▸ hk))) hx)]
        have ne : i ≠ j := fun e => fresh (e ▸ old)
        rw [matchH i old x hx]
        exact fix j _ (disjoint_left.mp (dis i j ne) (mapsTo_of_fixed_outside (J i).injective (fix i) hx))
      · intro x outside
        change J j (H x) = x
        rw [fixH x (fun i hi => outside i (Finset.mem_insert_of_mem hi))]
        exact fix j x (outside j (Finset.mem_insert_self _ _))
  obtain ⟨H,matchH,fixH⟩ := build Finset.univ
  exact ⟨H,fun i => matchH i (Finset.mem_univ i),fun x hx => fixH x (fun i _ hi => hx (mem_iUnion.mpr ⟨i,hi⟩))⟩

/-- Simultaneous reductions in disjoint convex regions have the same
displacement bound as one region, in both directions on the whole plane. -/
theorem disjoint_polygonal_loops_to_triangles {ι : Type*} [Finite ι] (x : ι → Plane)
    (c : (i : ι) → Path (x i) (x i)) (poly : ∀ i, IsPolygonalPath (c i))
    (simple : ∀ i, InjOn (c i) (Ico 0 1)) (U : ι → Set Plane) (ho : ∀ i, IsOpen (U i))
    (conv : ∀ i, Convex ℝ (U i)) (bounded : ∀ i, Bornology.IsBounded (U i))
    (sub : ∀ i, range (c i) ⊆ U i) (dis : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    {ε : ℝ} (pos : 0 ≤ ε) (mesh : ∀ i, diam (U i) ≤ ε) :
    ∃ (T : ι → Affine.Triangle ℝ Plane) (H : Plane ≃ₜ Plane),
      (∀ i, H '' range (c i) = segment ℝ ((T i).points 0) ((T i).points 2) ∪
        (segment ℝ ((T i).points 0) ((T i).points 1) ∪ segment ℝ ((T i).points 1) ((T i).points 2))) ∧
      (∀ z ∉ ⋃ i, U i, H z = z) ∧ ∀ z, dist (H z) z ≤ ε ∧ dist (H.symm z) z ≤ ε := by
  classical
  choose T J trace fix move using fun i => polygonal_loop_to_triangle_in (c i) (poly i) (simple i)
    (ho i) (conv i) (bounded i) (sub i)
  obtain ⟨H,eq,fixed⟩ := combine_disjoint_moves U dis J fix
  have bound (z : Plane) : dist (H z) z ≤ ε := by
    by_cases h : z ∈ ⋃ i, U i
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      rw [eq i z hi]
      exact ((move i z).1).trans (mesh i)
    · simpa only [fixed z h,dist_self] using pos
  exact ⟨T,H,fun i => (image_congr (fun z hz => eq i z (sub i hz))).trans (trace i),
    fixed,fun z => ⟨bound z,by simpa only [H.apply_symm_apply,dist_comm z] using bound (H.symm z)⟩⟩

end LocalPolygonMoves


section JordanSeparation
open Set Function Metric Filter
open scoped Topology unitInterval

private theorem circle_lift {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocPathConnectedSpace X] (f : C(X,Circle)) (x : X) :
    ∃ g : C(X,ℝ), ∀ y, Circle.exp (g y) = f y := by
  obtain ⟨g,h,_⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f x _ (Circle.exp_arg (f x))
  exact ⟨g,congrFun h.2⟩

private theorem zpow_no_lift (k : ℤ) (g : C(Circle,ℝ))
    (lift : ∀ z, Circle.exp (g z) = z^k) : k = 0 := by
  let d (t : ℝ) := g (Circle.exp t) - k*t
  have cd : Continuous d := (g.continuous.comp Circle.exp.continuous).sub (continuous_const.mul continuous_id)
  have one (t) : Circle.exp (d t) = 1 := by
    dsimp only [d]
    rw [Circle.exp_sub,lift,← zsmul_eq_mul, Circle.exp_zsmul,div_self']
  have eq := Circle.isCoveringMap_exp.const_of_comp cd (fun s t => (one s).trans (one t).symm)
    (2*Real.pi) 0
  change g (Circle.exp (2*Real.pi)) - k*(2*Real.pi) = g (Circle.exp 0) - k*0 at eq
  rw [show Circle.exp (2*Real.pi) = 1 by simp,Circle.exp_zero,mul_zero,sub_zero] at eq
  have h : (k : ℝ) * (2 * Real.pi) = 0 := by linarith
  exact_mod_cast (mul_eq_zero.mp h).resolve_right (by positivity : 2*Real.pi ≠ 0)

private noncomputable def direction (p z : ℂ) : Circle :=
  if h : z = p then 1 else ⟨(z-p) / (‖z-p‖ : ℂ),mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))])⟩

private theorem direction_cont {p : ℂ} {S : Set ℂ} (away : p ∉ S) : ContinuousOn (direction p) S := by
  apply continuousOn_iff_continuous_restrict.mpr
  apply Continuous.subtype_mk
  have e : (fun z : S => (direction p z : ℂ)) = fun z : S => ((z : ℂ)-p)/(‖(z:ℂ)-p‖ : ℂ) := by
    funext z
    simp only [direction,dif_neg (show (z:ℂ) ≠ p from fun h => away (h ▸ z.property))]
  change Continuous (fun z : S => (direction p z : ℂ))
  rw [e]
  exact (continuous_subtype_val.sub continuous_const).div
    (Complex.continuous_ofReal.comp (continuous_subtype_val.sub continuous_const).norm)
    (fun z => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h => away (h ▸ z.property))))

private theorem direction_radius (p : ℂ) (r : ℝ) (hr : 0 < r) (z : Circle) :
    direction p (p + (r:ℂ)*z) = z := by
  have nonzero : (r:ℂ) * (z:ℂ) ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') z.coe_ne_zero
  have off : p + (r:ℂ)*z ≠ p := fun h => nonzero (add_left_cancel (h.trans (add_zero p).symm))
  apply Circle.ext
  simp only [direction,dif_neg off,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le,
    Circle.norm_coe,mul_one]
  field_simp [Complex.ofReal_ne_zero.mpr hr.ne']

private theorem component_frontier {K : Set ℂ} (closed : IsClosed K) {p : ℂ} :
    frontier (connectedComponentIn Kᶜ p) ⊆ K := by
  intro x hx
  by_contra off
  let V := connectedComponentIn Kᶜ x
  have vx : x ∈ V := mem_connectedComponentIn (show x ∈ Kᶜ from off)
  have vo : IsOpen V := closed.isOpen_compl.connectedComponentIn
  obtain ⟨w,wv,wu⟩ := mem_closure_iff.mp hx.1 V vo vx
  have eq := (connectedComponentIn_eq wv).trans (connectedComponentIn_eq wu).symm
  exact hx.2 (mem_interior_iff_mem_nhds.mpr (eq ▸ vo.mem_nhds vx))

private theorem no_extension_around_point {p : ℂ} {U : Set ℂ} (op : IsOpen U)
    (bound : Bornology.IsBounded U) (hp : p ∈ U) (k : ℤ)
    (f : ℂ → Circle) (cf : ContinuousOn f (closure U))
    (rim : ∀ z ∈ frontier U, f z = (direction p z)^k) : k = 0 := by
  classical
  let G (z : ℂ) := if z ∈ U then f z else (direction p z)^k
  have cont : Continuous G := continuous_if (p := fun z => z ∈ U) rim cf (by
    change ContinuousOn _ (closure Uᶜ)
    rw [op.isClosed_compl.closure_eq]
    exact (direction_cont (show p ∉ Uᶜ from fun h => h hp)).zpow k)
  obtain ⟨g,hg⟩ := circle_lift ⟨G,cont⟩ p
  obtain ⟨r,hr,sub⟩ := bound.subset_ball_lt 0 p
  let a (z : Circle) := p+(r:ℂ)*z
  have far (z : Circle) : a z ∉ U := by
    intro here
    have near := mem_ball.mp (sub here)
    rw [dist_eq_norm] at near
    change ‖p+(r:ℂ)*z-p‖ < r at near
    rw [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le,Circle.norm_coe,mul_one] at near
    exact near.false
  apply zpow_no_lift k ⟨fun z => g (a z),g.continuous.comp (continuous_const.add (continuous_const.mul continuous_subtype_val))⟩
  intro z
  exact (hg (a z)).trans ((if_neg (far z)).trans (congrArg (· ^ k) (direction_radius p r hr z)))

/-- A continuous circle map has an integral winding and a periodic angular remainder. -/
private theorem winding_decomposition (f : C(Circle,Circle)) :
    ∃ (k : ℤ) (g : C(Circle,ℝ)), ∀ z, f z = Circle.exp (g z) * z ^ k := by
  obtain ⟨L,lift⟩ := circle_lift (f.comp Circle.exp) 0
  let P := 2 * Real.pi
  have lp (t) : Circle.exp (L (t+P)) = Circle.exp (L t) := by
    rw [lift,lift]; change f (Circle.exp (t+P)) = _; rw [Circle.periodic_exp t]; rfl
  obtain ⟨k,hk⟩ := Circle.exp_eq_exp.mp (lp 0)
  let d (t : ℝ) := L (t+P) - L t
  have cd : Continuous d := (L.continuous.comp (continuous_id.add continuous_const)).sub L.continuous
  have one (t) : Circle.exp (d t) = 1 := by rw [show d t = _ from rfl,Circle.exp_sub,lp,div_self']
  have shift (t) : d t = k*P := by
    have h := Circle.isCoveringMap_exp.const_of_comp cd (fun s u => (one s).trans (one u).symm) t 0
    change d t = L (0+P) - L 0 at h
    rw [hk] at h; linarith
  let m (t : ℝ) := L t - k*t
  have cm : Continuous m := L.continuous.sub (continuous_const.mul continuous_id)
  have per : Periodic m P := by
    intro t; have h := shift t
    change L (t+P)-L t = k*P at h
    dsimp only [m]; linarith [mul_add (k:ℝ) t P]
  let g (z : Circle) := m (Complex.arg z)
  have desc (t) : g (Circle.exp t) = m t := by
    obtain ⟨j,h⟩ := Circle.exp_eq_exp.mp (Circle.exp_arg (Circle.exp t))
    change m (Complex.arg _) = m t
    rw [h]; exact per.int_mul j t
  have cg : Continuous g := (Circle.isCoveringMap_exp.isQuotientMap (fun z => ⟨_,Circle.exp_arg z⟩)).continuous_iff.mpr
    (by simpa only [Function.comp_def,desc] using cm)
  refine ⟨k,⟨g,cg⟩,?_⟩
  intro z
  obtain ⟨t,rfl⟩ : ∃ t, Circle.exp t = z := ⟨_,Circle.exp_arg z⟩
  change f (Circle.exp t) = Circle.exp (g (Circle.exp t)) * _
  rw [desc,← Circle.exp_zsmul,← Circle.exp_add, zsmul_eq_mul]
  simpa [m] using (lift t).symm

private theorem exterior_component {K : Set ℂ} (compact : IsCompact K) :
    ∃ o ∈ Kᶜ, ¬ Bornology.IsBounded (connectedComponentIn Kᶜ o) ∧
      ∀ x ∈ Kᶜ, connectedComponentIn Kᶜ x ≠ connectedComponentIn Kᶜ o →
        Bornology.IsBounded (connectedComponentIn Kᶜ x) := by
  obtain ⟨R,pos,sub⟩ := compact.isBounded.subset_closedBall_lt 0 (0:ℂ)
  let V := (closedBall (0:ℂ) R)ᶜ
  let polar (w : ℝ × Circle) := (w.1:ℂ)*(w.2:ℂ)
  have cv : Continuous polar := (Complex.continuous_ofReal.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)
  have all : polar '' (Ioi R ×ˢ (univ : Set Circle)) = V := by
    ext z
    constructor
    · rintro ⟨⟨r,u⟩,⟨hr,_⟩,rfl⟩
      change ¬ dist _ 0 ≤ R
      rw [dist_zero_right]; dsimp only [polar]
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (pos.trans hr).le,Circle.norm_coe,mul_one]
      exact hr.not_ge
    · intro hz
      have hr : R < ‖z‖ := lt_of_not_ge (by simpa only [V,mem_compl_iff,mem_closedBall,dist_zero_right] using hz)
      have ne := (pos.trans hr).ne'
      refine ⟨⟨‖z‖,direction 0 z⟩,⟨hr,trivial⟩,?_⟩
      dsimp only [polar]
      simp only [direction,dif_neg (norm_ne_zero_iff.mp ne),sub_zero]
      field_simp [Complex.ofReal_ne_zero.mpr ne]
  have circleConn : IsPreconnected (univ : Set Circle) := by
    rw [← (show Surjective Circle.exp from fun z => ⟨_,Circle.exp_arg z⟩).range_eq]
    exact isPreconnected_range Circle.exp.continuous
  have conn : IsPreconnected V := all ▸ (isPreconnected_Ioi.prod circleConn).image polar cv.continuousOn
  have outside : V ⊆ Kᶜ := compl_subset_compl.mpr sub
  have unbounded : ¬ Bornology.IsBounded V := by
    intro b
    obtain ⟨r,k⟩ := b.subset_closedBall (0:ℂ)
    obtain ⟨z,hz⟩ := NormedSpace.exists_lt_norm ℝ ℂ (max r R)
    have vz : z ∈ V := by simpa [V] using (le_max_right r R).trans_lt hz
    have zr := mem_closedBall.mp (k vz); rw [dist_zero_right] at zr
    exact (lt_of_le_of_lt (le_max_left r R) hz).not_ge zr
  have nonempty : V.Nonempty := nonempty_iff_ne_empty.mpr (fun e => unbounded (by rw [e]; exact Bornology.isBounded_empty))
  obtain ⟨o,ho⟩ := nonempty
  have whole := conn.subset_connectedComponentIn ho outside
  refine ⟨o,outside ho,fun h => unbounded (h.subset whole),fun x _ diff => (isBounded_closedBall (x := (0:ℂ)) (r := R)).subset ?_⟩
  intro z hz
  by_contra far
  exact diff ((connectedComponentIn_eq hz).trans (connectedComponentIn_eq (whole far)).symm)

private theorem connected_of_angles {K : Set ℂ} (ck : IsCompact K)
    (angles : ∀ p ∉ K, ∃ G : C(ℂ,ℝ), ∀ z ∈ K, Circle.exp (G z) = direction p z) :
    IsPathConnected Kᶜ := by
  obtain ⟨o,ho,_,ext⟩ := exterior_component ck
  have full : connectedComponentIn Kᶜ o = Kᶜ := by
    refine Subset.antisymm (connectedComponentIn_subset _ _) ?_
    intro p hp
    by_contra notIn
    let U := connectedComponentIn Kᶜ p
    have pu : p ∈ U := mem_connectedComponentIn hp
    have bound := ext p hp (fun eq => notIn (eq ▸ pu))
    obtain ⟨G,hG⟩ := angles p hp
    have zero := no_extension_around_point ck.isClosed.isOpen_compl.connectedComponentIn bound pu 1
      (fun x => Circle.exp (G x)) (Circle.exp.continuous.comp G.continuous).continuousOn (by
        intro z hz; simpa only [zpow_one] using hG z (component_frontier ck.isClosed hz))
    exact one_ne_zero zero
  exact ck.isClosed.isOpen_compl.isConnected_iff_isPathConnected.mp
    (full ▸ isConnected_connectedComponentIn_iff.mpr ho)


/-- The complement of an arbitrary embedded compact arc is path connected. -/
theorem isPathConnected_compl_embedded_arc {a b : ℂ} (c : Path a b) (ic : Injective c) :
    IsPathConnected (range c)ᶜ := by
  apply connected_of_angles (isCompact_range c.continuous)
  intro p hp
  have cf : Continuous (direction p ∘ c) := (direction_cont hp).comp_continuous c.continuous (fun t => mem_range_self t)
  obtain ⟨g,lifts,_⟩ := Circle.isCoveringMap_exp.exists_path_lifts ⟨_,cf⟩ _ (Circle.exp_arg _).symm
  have hg := congrFun lifts
  obtain ⟨G,hG⟩ := g.exists_extension' (Continuous.isClosedEmbedding c.continuous ic)
  refine ⟨G,?_⟩
  rintro _ ⟨t,rfl⟩
  rw [show G (c t) = g t from congrFun hG t]; exact hg t

private theorem boundary_winding {K : Set ℂ} (b : Circle ≃ₜ K) (closed : IsClosed K) {p : ℂ} (hp : p ∉ K) :
    ∃ (k : ℤ) (g : C(ℂ,ℝ)), ∀ z : K, direction p z = Circle.exp (g z) * (b.symm z)^k := by
  let f : C(Circle,Circle) := ⟨fun t => direction p (b t),
    (direction_cont hp).comp_continuous (continuous_subtype_val.comp b.continuous) (fun t => (b t).property)⟩
  obtain ⟨k,g,h⟩ := winding_decomposition f
  obtain ⟨G,agree⟩ := (g.comp ⟨b.symm,b.symm.continuous⟩).exists_restrict_eq closed
  refine ⟨k,G,?_⟩
  intro z
  have val : G z.val = g (b.symm z) := DFunLike.congr_fun agree z
  have eq := h (b.symm z)
  change direction p (b (b.symm z)) = _ at eq
  simpa only [b.apply_symm_apply,val] using eq

private theorem at_most_one_bounded {K : Set ℂ} (b : Circle ≃ₜ K) (closed : IsClosed K)
    {p q : ℂ} (hp : p ∉ K) (hq : q ∉ K)
    (bp : Bornology.IsBounded (connectedComponentIn Kᶜ p)) (bq : Bornology.IsBounded (connectedComponentIn Kᶜ q)) :
    connectedComponentIn Kᶜ p = connectedComponentIn Kᶜ q := by
  by_contra diff
  let U := connectedComponentIn Kᶜ p
  have away : q ∉ closure U := by
    intro h
    by_cases inside : q ∈ U
    · exact diff (connectedComponentIn_eq inside)
    exact hq (component_frontier closed ⟨h,fun hi => inside (interior_subset hi)⟩)
  obtain ⟨m,g,gm⟩ := boundary_winding b closed hp
  obtain ⟨n,h,hn⟩ := boundary_winding b closed hq
  have nz : n ≠ 0 := by
    intro zero
    have contradiction := no_extension_around_point closed.isOpen_compl.connectedComponentIn bq
      (mem_connectedComponentIn (show q ∈ Kᶜ from hq)) 1 (fun z => Circle.exp (h z))
      (Circle.exp.continuous.comp h.continuous).continuousOn (by
        intro z hz; simpa only [zero,zpow_zero,mul_one,zpow_one] using (hn ⟨z,component_frontier closed hz⟩).symm)
    exact one_ne_zero contradiction
  apply nz
  let G (z : ℂ) := (Circle.exp ((n:ℝ)*g z-(m:ℝ)*h z)) * (direction q z)^m
  apply no_extension_around_point closed.isOpen_compl.connectedComponentIn bp (mem_connectedComponentIn hp) n G
  · exact (Circle.exp.continuous.comp ((continuous_const.mul g.continuous).sub
      (continuous_const.mul h.continuous))).continuousOn.mul ((direction_cont away).zpow m)
  · intro z hz
    let w : K := ⟨z,component_frontier closed hz⟩
    change Circle.exp ((n:ℝ)*g z-(m:ℝ)*h z) * (direction q w)^m = (direction p w)^n
    rw [gm w,hn w,Circle.exp_sub,← zsmul_eq_mul,← zsmul_eq_mul,Circle.exp_zsmul,Circle.exp_zsmul,
      mul_zpow,mul_zpow,zpow_comm (b.symm w) n m]
    dsimp only [w]
    group
    rw [div_mul_cancel]

private theorem angle_change {a b : ℂ} (c : Path a b) :
    ∃ g : ℂ → ℝ, ContinuousOn g (range c)ᶜ ∧
      ∀ z ∉ range c, Circle.exp (g z) = direction b z / direction a z := by
  classical
  let X := ↥(range c)ᶜ
  let H (w : unitInterval × X) := direction (c w.1) w.2.val / direction a w.2.val
  have nonzero (w : unitInterval × X) : w.2.val - c w.1 ≠ 0 :=
    sub_ne_zero.mpr fun e => w.2.property ⟨w.1,e.symm⟩
  have den : a ∉ (range c)ᶜ := fun h => h ⟨0,c.source⟩
  have cf : Continuous (fun w : unitInterval × X => direction (c w.1) w.2.val) := by
    apply Continuous.subtype_mk
    change Continuous (fun w : unitInterval × X => (direction (c w.1) w.2.val : ℂ))
    have eq (w : unitInterval × X) : (direction (c w.1) w.2.val : ℂ) =
        (w.2.val - c w.1) / (‖w.2.val - c w.1‖ : ℂ) := by
      simp only [direction,dif_neg (sub_ne_zero.mp (nonzero w))]
    simp_rw [eq]
    have v := (continuous_subtype_val.comp (continuous_snd (X := unitInterval) (Y := X))).sub (c.continuous.comp continuous_fst)
    exact v.div (Complex.continuous_ofReal.comp v.norm) fun w =>
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (nonzero w))
  let P : C(unitInterval × X,Circle) := ⟨H,cf.div'
    ((continuousOn_iff_continuous_restrict.mp (direction_cont den)).comp continuous_snd)⟩
  let f : C(X,ℝ) := .const X 0
  have start (x : X) : P (0,x) = Circle.exp (f x) := by
    change direction (c 0) _ / direction a _ = Circle.exp 0
    rw [c.source,div_self',Circle.exp_zero]
  let L := Circle.isCoveringMap_exp.liftHomotopy P f start
  let g (z : ℂ) := if hz : z ∈ (range c)ᶜ then L (1,⟨z,hz⟩) else 0
  refine ⟨g,continuousOn_iff_continuous_restrict.mpr ?_,?_⟩
  · change Continuous (fun z : X => g z.val)
    simpa only [g,dif_pos (Subtype.property _)] using
      L.continuous.comp (continuous_const.prodMk (continuous_id (X := X)) : Continuous (fun z : X => ((1:unitInterval),z)))
  · intro z hz
    have e := congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts P f start) ((1:unitInterval),⟨z,hz⟩)
    change Circle.exp (L _) = direction (c 1) z / direction a z at e
    have hh : z ∈ (range c)ᶜ := hz
    simpa only [g,dif_pos hh,c.target] using e

/-- Two arcs joining the same distinct points, with no other mutual contacts,
separate the plane. An angle for the ratio of the two endpoint directions
exists off either arc. On a connected overlap those angles differ by a
constant and would give an angle going once around the second endpoint. -/
private theorem two_arcs_separate {a b : ℂ} (c d : Path a b) (ab : a ≠ b)
    (meet : range c ∩ range d ⊆ {a,b}) : ¬ IsPreconnected (range c ∪ range d)ᶜ := by
  classical
  intro conn
  let A := (range c)ᶜ
  let B := (range d)ᶜ
  let W := (range c ∪ range d)ᶜ
  have ao : IsOpen A := (isCompact_range c.continuous).isClosed.isOpen_compl
  have bo : IsOpen B := (isCompact_range d.continuous).isClosed.isOpen_compl
  have wa : W ⊆ A := compl_subset_compl.mpr subset_union_left
  have wb : W ⊆ B := compl_subset_compl.mpr subset_union_right
  obtain ⟨u,cu,eu⟩ := angle_change c
  obtain ⟨v,cv,ev⟩ := angle_change d
  obtain ⟨o,ho⟩ := nonempty_compl.mpr ((isCompact_range c.continuous).union (isCompact_range d.continuous)).ne_univ
  let k := u o-v o
  have constant (z) (hz : z ∈ W) : u z-v z = k := by
    apply Circle.isCoveringMap_exp.constOn_of_comp conn ((cu.mono wa).sub (cv.mono wb)) _ hz ho
    intro x hx y hy
    simp only [Circle.exp_sub,eu _ (wa hx),ev _ (wb hx),eu _ (wa hy),ev _ (wb hy),div_self']
  let F (z : ℂ) := if z ∈ A then u z else v z+k
  have agrees : EqOn F (fun z => v z+k) B := by
    intro z hz
    by_cases ha : z ∈ A
    · have h := constant z (show z ∈ W from not_or.mpr ⟨ha,hz⟩)
      change (if z ∈ A then u z else _) = _
      rw [if_pos ha]; linarith
    · exact if_neg ha
  have cf : ContinuousOn F (A ∪ B) := (cu.congr (fun _ hz => if_pos hz)).union_of_isOpen
    ((cv.add continuousOn_const).congr agrees) ao bo
  have ek : Circle.exp k = 1 := by
    simp only [k,Circle.exp_sub,eu _ (wa ho),ev _ (wb ho),div_self']
  have lifted (z) (hz : z ∈ A ∪ B) : Circle.exp (F z) = direction b z / direction a z := by
    rcases hz with h | h
    · simpa only [F,if_pos h] using eu z h
    · rw [agrees h,Circle.exp_add,ek,mul_one,ev _ h]
  let r := dist a b / 2
  have pos : 0 < r := half_pos (dist_pos.mpr ab)
  have small : r < dist a b := half_lt_self (dist_pos.mpr ab)
  have away : a ∉ closedBall b r := fun h => small.not_ge h
  have rim : sphere b r ⊆ A ∪ B := by
    intro z hz
    by_contra h
    have both : z ∈ range c ∩ range d := ⟨by by_contra n; exact h (Or.inl n),by by_contra n; exact h (Or.inr n)⟩
    rcases meet both with e | e
    · exact away (e ▸ sphere_subset_closedBall hz)
    · obtain rfl := mem_singleton_iff.mp e
      exact pos.ne' (by simpa only [mem_sphere,dist_self] using hz.symm)
  let f : C(↥(sphere b r),ℝ) := ⟨_,continuousOn_iff_continuous_restrict.mp (cf.mono rim)⟩
  obtain ⟨G,hG⟩ := f.exists_restrict_eq isClosed_sphere
  have zero := no_extension_around_point isOpen_ball isBounded_ball (mem_ball_self pos) 1
    (fun z => Circle.exp (G z) * direction a z) (by
      rw [closure_ball _ pos.ne']; exact (Circle.exp.continuous.comp G.continuous).continuousOn.mul (direction_cont away))
    (by intro z hz
        rw [frontier_ball _ pos.ne'] at hz
        have eq : G z = F z := DFunLike.congr_fun hG ⟨z,hz⟩
        change Circle.exp (G z) * direction a z = _
        rw [eq,lifted z (rim hz),div_mul_cancel,zpow_one])
  exact one_ne_zero zero

private theorem lift_on_proper_closed_part {K F : Set ℂ} (b : Circle ≃ₜ K) (ck : IsClosed K)
    (cl : IsClosed F) (sub : F ⊆ K) (proper : F ≠ K) {p : ℂ} (hp : p ∉ K) :
    ∃ G : C(ℂ,ℝ), ∀ z ∈ F, Circle.exp (G z) = direction p z := by
  obtain ⟨w,hw,miss⟩ := not_subset.mp (show ¬ K ⊆ F from fun h => proper (sub.antisymm h))
  let j (z : F) : Circle := b.symm ⟨z.val,sub z.property⟩
  have cj : Continuous j := b.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
  let v := b.symm ⟨w,hw⟩
  let s := Circle.exp Real.pi / v
  have slit (z : F) : ((s*j z : Circle) : ℂ) ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_iff_arg.mpr ⟨?_,(s*j z).coe_ne_zero⟩
    intro eq
    have e : s*j z = Circle.exp Real.pi := (Circle.exp_arg _).symm.trans (congrArg Circle.exp eq)
    have vj : j z = v := mul_left_cancel (e.trans (div_mul_cancel (Circle.exp Real.pi) v).symm)
    have same : z.val = w := congrArg Subtype.val (b.symm.injective vj)
    exact miss (same ▸ z.property)
  let angle (z : F) := Complex.arg ((s*j z : Circle):ℂ) - Complex.arg s
  have ca : Continuous angle := ((Complex.continuousOn_arg.comp_continuous
    (continuous_subtype_val.comp (continuous_const.mul cj)) slit)).sub continuous_const
  have ea z : Circle.exp (angle z) = j z := by
    dsimp only [angle]; rw [Circle.exp_sub,Circle.exp_arg,Circle.exp_arg]; exact mul_div_cancel_left _ _
  obtain ⟨k,g,hg⟩ := boundary_winding b ck hp
  let f : C(F,ℝ) := ⟨fun z => g z.val + (k:ℝ)*angle z,
    (g.continuous.comp continuous_subtype_val).add (continuous_const.mul ca)⟩
  obtain ⟨G,hG⟩ := f.exists_restrict_eq cl
  refine ⟨G,fun z hz => ?_⟩
  have val : G z = g z+(k:ℝ)*angle ⟨z,hz⟩ := DFunLike.congr_fun hG ⟨z,hz⟩
  rw [val,Circle.exp_add,← zsmul_eq_mul,Circle.exp_zsmul,ea]
  exact (hg ⟨z,sub hz⟩).symm

private theorem entire_rim {K U : Set ℂ} (b : Circle ≃ₜ K) (ck : IsClosed K)
    (op : IsOpen U) (bound : Bornology.IsBounded U) {p : ℂ} (pu : p ∈ U) (pk : p ∉ K)
    (sub : frontier U ⊆ K) : frontier U = K := by
  by_contra proper
  obtain ⟨G,hG⟩ := lift_on_proper_closed_part b ck isClosed_frontier sub proper pk
  have bad := no_extension_around_point op bound pu 1 (fun x => Circle.exp (G x))
    (Circle.exp.continuous.comp G.continuous).continuousOn (by simpa only [zpow_one] using hG)
  exact one_ne_zero bad

/-- The Jordan curve theorem for a parametrized curve in the complex plane.
Its two complementary components are open and have the given curve as their
common frontier. Exactly one of them is bounded. -/
theorem jordan_curve_components {K : Set ℂ} (b : Circle ≃ₜ K) :
    ∃ p ∈ Kᶜ, ∃ q ∈ Kᶜ,
      let U := connectedComponentIn Kᶜ p
      let V := connectedComponentIn Kᶜ q
      Disjoint U V ∧ U ∪ V = Kᶜ ∧ IsOpen U ∧ IsOpen V ∧
      Bornology.IsBounded U ∧ ¬ Bornology.IsBounded V ∧ frontier U = K ∧ frontier V = K := by
  let f (z : Circle) := (b z).val
  have cf : Continuous f := continuous_subtype_val.comp b.continuous
  have image : range f = K := by
    ext z; exact ⟨fun ⟨t,e⟩ => e ▸ (b t).property,fun h => ⟨b.symm ⟨z,h⟩,congrArg Subtype.val (b.apply_symm_apply _)⟩⟩
  have ck : IsCompact K := image ▸ isCompact_range cf
  obtain ⟨a,d,c,e,ic,_,meet,covers⟩ := circle_halves f cf (Subtype.val_injective.comp b.injective)
  have sep : ¬ IsPreconnected Kᶜ := by
    rw [← image,covers]
    exact two_arcs_separate c e (fun eq => zero_ne_one (ic (c.source.trans (eq.trans c.target.symm)))) meet
  obtain ⟨q,hq,unbounded,ext⟩ := exterior_component ck
  let V := connectedComponentIn Kᶜ q
  have notFull : ¬ Kᶜ ⊆ V := fun h => sep ((connectedComponentIn_subset _ _).antisymm h ▸ isPreconnected_connectedComponentIn)
  obtain ⟨p,hp,diff⟩ := not_subset.mp notFull
  let U := connectedComponentIn Kᶜ p
  have pu : p ∈ U := mem_connectedComponentIn hp
  have bounded := ext p hp (fun e => diff (e.subset pu))
  have uo : IsOpen U := ck.isClosed.isOpen_compl.connectedComponentIn
  have vo : IsOpen V := ck.isClosed.isOpen_compl.connectedComponentIn
  have dis : Disjoint U V := disjoint_left.mpr fun z zu zv =>
    diff (((connectedComponentIn_eq zu).trans (connectedComponentIn_eq zv).symm).subset pu)
  have cover : U ∪ V = Kᶜ := by
    refine Subset.antisymm (union_subset (connectedComponentIn_subset _ _) (connectedComponentIn_subset _ _)) ?_
    intro z hz
    by_cases h : z ∈ V
    · exact Or.inr h
    have bz := ext z hz (fun e => h (e.subset (mem_connectedComponentIn hz)))
    exact Or.inl ((at_most_one_bounded b ck.isClosed hz hp bz bounded).subset (mem_connectedComponentIn hz))
  have ov : IsOpen (closure V)ᶜ := isClosed_closure.isOpen_compl
  have bv : Bornology.IsBounded (closure V)ᶜ := (ck.isBounded.union bounded).subset (by
    intro z hz
    by_cases zk : z ∈ K
    · exact Or.inl zk
    · exact Or.inr ((cover.symm.subset zk).resolve_right fun zv => hz (subset_closure zv)))
  have outer := entire_rim b ck.isClosed ov bv (disjoint_left.mp (dis.closure_right uo) pu) hp
    (by rw [frontier_compl]; exact frontier_closure_subset.trans (component_frontier ck.isClosed))
  refine ⟨p,hp,q,hq,dis,cover,uo,vo,bounded,unbounded,
    entire_rim b ck.isClosed uo bounded pu hp (component_frontier ck.isClosed),?_⟩
  rw [frontier_compl] at outer
  exact (component_frontier ck.isClosed).antisymm (outer.symm.subset.trans frontier_closure_subset)

private theorem exterior_angle {K : Set ℂ} (ck : IsCompact K) (conn : IsPathConnected Kᶜ)
    {p : ℂ} (hp : p ∉ K) : ∃ g : C(ℂ,ℝ), ∀ z ∈ K, Circle.exp (g z) = direction p z := by
  obtain ⟨r,pos,fit⟩ := ck.isBounded.subset_ball_lt 0 (0:ℂ)
  let B := ball (0:ℂ) r
  obtain ⟨q,far⟩ := NormedSpace.exists_lt_norm ℝ ℂ r
  have away : q ∉ B := fun h => far.not_ge (le_of_lt (by simpa only [B,mem_ball,dist_zero_right] using h))
  letI : LocPathConnectedSpace B := isOpen_ball.locPathConnectedSpace
  letI : ContractibleSpace B := (convex_ball (0:ℂ) r).contractibleSpace ⟨0,mem_ball_self pos⟩
  obtain ⟨l,hl⟩ := circle_lift ⟨_,continuousOn_iff_continuous_restrict.mp (direction_cont away)⟩
    (⟨0,mem_ball_self pos⟩ : B)
  obtain ⟨c,hc⟩ := conn.joinedIn q (show q ∈ Kᶜ from fun h => away (fit h)) p hp
  obtain ⟨g,cg,hg⟩ := angle_change c
  have safe : K ⊆ (range c)ᶜ := fun z hz ⟨t,eq⟩ => hc t (eq ▸ hz)
  let f : C(K,ℝ) := ⟨fun z => g z.val + l ⟨z.val,fit z.property⟩,
    (continuousOn_iff_continuous_restrict.mp (cg.mono safe)).add
      (l.continuous.comp (continuous_subtype_val.subtype_mk _))⟩
  obtain ⟨G,ext⟩ := f.exists_restrict_eq ck.isClosed
  refine ⟨G,fun z hz => ?_⟩
  have eq : G z = g z + l ⟨z,fit hz⟩ := DFunLike.congr_fun ext ⟨z,hz⟩
  rw [eq,Circle.exp_add,hg _ (safe hz),hl]
  exact div_mul_cancel _ _

private theorem nonseparating_union {A B : Set ℂ} (ca : IsCompact A) (cb : IsCompact B)
    (pa : IsPathConnected Aᶜ) (pb : IsPathConnected Bᶜ) (meet : IsConnected (A ∩ B)) :
    IsPathConnected (A ∪ B)ᶜ := by
  classical
  apply connected_of_angles (ca.union cb)
  intro p hp
  obtain ⟨g,hg⟩ := exterior_angle ca pa (not_or.mp hp).1
  obtain ⟨h,hh⟩ := exterior_angle cb pb (not_or.mp hp).2
  obtain ⟨o,oa,ob⟩ := meet.nonempty
  let k := g o-h o
  have eq (x) (hx : x ∈ A ∩ B) : g x-h x = k := by
    apply Circle.isCoveringMap_exp.constOn_of_comp meet.isPreconnected (g.continuous.sub h.continuous).continuousOn _ hx ⟨oa,ob⟩
    intro u hu v hv
    simp only [Circle.exp_sub,hg _ hu.1,hh _ hu.2,hg _ hv.1,hh _ hv.2,div_self']
  let f (z : ℂ) := if z ∈ A then g z else h z+k
  have onA : EqOn f g A := fun _ hz => if_pos hz
  have onB : EqOn f (fun z => h z+k) B := by
    intro z hb; by_cases ha : z ∈ A
    · have w := eq z ⟨ha,hb⟩
      change (if z ∈ A then g z else _) = _
      rw [if_pos ha]; linarith
    · exact if_neg ha
  have cf : ContinuousOn f (A ∪ B) := (g.continuous.continuousOn.congr onA).union_of_isClosed
    ((h.continuous.add continuous_const).continuousOn.congr onB) ca.isClosed cb.isClosed
  obtain ⟨G,ext⟩ := (ContinuousMap.mk _ (continuousOn_iff_continuous_restrict.mp cf)).exists_restrict_eq (ca.union cb).isClosed
  refine ⟨G,fun z hz => ?_⟩
  have w : G z = f z := DFunLike.congr_fun ext ⟨z,hz⟩
  rw [w]
  rcases hz with hA | hB
  · rw [onA hA,hg _ hA]
  · rw [onB hB,Circle.exp_add,show Circle.exp k = 1 by simp only [k,Circle.exp_sub,hg _ oa,hh _ ob,div_self'],mul_one,hh _ hB]

private noncomputable def complexPlaneCircle : Circle ≃ₜ ↥(sphere (0:Plane) 1) := by
  let M := Complex.orthonormalBasisOneI.repr
  have e : M '' sphere (0:ℂ) 1 = sphere (0:Plane) 1 := by
    change M.toIsometryEquiv '' sphere 0 1 = sphere 0 1
    rw [M.toIsometryEquiv.image_sphere,show M.toIsometryEquiv 0 = 0 from M.map_zero]
  exact (M.toHomeomorph.image (sphere (0:ℂ) 1)).trans (Homeomorph.setCongr e)

/-- The two sides of a Jordan curve in the coordinates used for stereographic
projection. Both are path connected, and every point of the curve is on both frontiers. -/
theorem planar_jordan_regions {K : Set Plane} (b : ↥(sphere (0:Plane) 1) ≃ₜ K) :
    ∃ U V : Set Plane, Disjoint U V ∧ U ∪ V = Kᶜ ∧ IsOpen U ∧ IsOpen V ∧
      IsPathConnected U ∧ IsPathConnected V ∧ Bornology.IsBounded U ∧ ¬ Bornology.IsBounded V ∧
      frontier U = K ∧ frontier V = K := by
  let M := Complex.orthonormalBasisOneI.repr
  let e := M.toHomeomorph
  let L := e.symm '' K
  have undo (S : Set Plane) : e '' (e.symm '' S) = S := by
    rw [e.image_symm, e.image_preimage]
  have undo' (S : Set ℂ) : e.symm '' (e '' S) = S := by
    rw [e.image_symm,e.preimage_image]
  let d : Circle ≃ₜ L := (complexPlaneCircle.trans b).trans (e.symm.image K)
  obtain ⟨p,hp,q,hq,dis,cover,op,oq,bp,bq,fp,fq⟩ := jordan_curve_components d
  let U := connectedComponentIn Lᶜ p
  let V := connectedComponentIn Lᶜ q
  refine ⟨e '' U,e '' V,?_,?_,e.isOpenMap _ op,e.isOpenMap _ oq,
    (op.isConnected_iff_isPathConnected.mp (isConnected_connectedComponentIn_iff.mpr hp)).image e.continuous,
    (oq.isConnected_iff_isPathConnected.mp (isConnected_connectedComponentIn_iff.mpr hq)).image e.continuous,
    M.isometry.lipschitz.isBounded_image bp,fun h => bq (show Bornology.IsBounded V from (undo' V) ▸ M.symm.isometry.lipschitz.isBounded_image h),?_,?_⟩
  · exact disjoint_left.mpr fun _ ⟨x,hx,ex⟩ ⟨y,hy,ey⟩ =>
      disjoint_left.mp dis hx ((e.injective (ex.trans ey.symm)).symm ▸ hy)
  · rw [← image_union,show U ∪ V = Lᶜ from cover,e.image_compl,undo]
  · rw [← e.image_frontier,show frontier U = L from fp,undo]
  · rw [← e.image_frontier,show frontier V = L from fq,undo]

private theorem nonseparating_union_plane {A B : Set Plane} (ca : IsCompact A) (cb : IsCompact B)
    (pa : IsPathConnected Aᶜ) (pb : IsPathConnected Bᶜ) (meet : IsConnected (A ∩ B)) :
    IsPathConnected (A ∪ B)ᶜ := by
  let e := Complex.orthonormalBasisOneI.repr.symm.toHomeomorph
  have h := nonseparating_union (ca.image e.continuous) (cb.image e.continuous)
    (e.image_compl A ▸ pa.image e.continuous) (e.image_compl B ▸ pb.image e.continuous)
    (by rw [← image_inter e.injective]; exact meet.image e e.continuous.continuousOn)
  have eq : e.symm '' (e '' (A ∪ B)ᶜ) = (A ∪ B)ᶜ := by rw [e.image_symm,e.preimage_image]
  rw [← image_union,← e.image_compl] at h
  exact eq ▸ h.image e.symm.continuous

end JordanSeparation

section PolygonalCrosscuts
open Function Set Metric
open scoped Topology unitInterval

private structure JordanClosure (D K : Set Plane) : Prop where
  compact : IsCompact D
  regular : D ⊆ closure (interior D)
  rim : frontier D = K
  inside : IsPreconnected (interior D)
  outside : IsPreconnected Dᶜ

private theorem chart_disk_side (H : Plane ≃ₜ Plane) :
    JordanClosure (H '' closedBall 0 1) (H '' sphere 0 1) := by
  have C : interior (closedBall (0:Plane) 1) = ball 0 1 := interior_closedBall _ one_ne_zero
  refine ⟨(isCompact_closedBall _ _).image H.continuous,?_,?_,?_,?_⟩
  · rw [← H.image_interior,← H.image_closure,C,closure_ball _ one_ne_zero]
  · rw [← H.image_frontier,frontier_closedBall _ one_ne_zero]
  · rw [← H.image_interior,C]
    exact (convex_ball (0:Plane) 1).isPreconnected.image _ H.continuous.continuousOn
  · obtain ⟨z,A,sur,_⟩ := unit_circle_traversal
    have all : range (fun t => (A t).val) = sphere (0:Plane) 1 := by
      ext w; exact ⟨fun ⟨t,e⟩ => e ▸ (A t).property, fun h => by
        obtain ⟨t,eq⟩ := sur ⟨w,h⟩; exact ⟨t,congrArg Subtype.val eq⟩⟩
    have sph := isPreconnected_range (continuous_subtype_val.comp A.continuous)
    change IsPreconnected (range (fun t => (A t).val)) at sph
    rw [all] at sph
    let f (p : ℝ × Plane) := p.1 • p.2
    have img : f '' (Ioi (1:ℝ) ×ˢ sphere (0:Plane) 1) = (closedBall (0:Plane) 1)ᶜ := by
      ext w
      constructor
      · rintro ⟨⟨r,u⟩,⟨hr,hu⟩,rfl⟩
        change ¬ dist (r • u) 0 ≤ 1
        rw [dist_zero_right,norm_smul,mem_sphere_zero_iff_norm.mp hu,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans hr),mul_one]
        exact hr.not_ge
      · intro h
        have big : 1 < ‖w‖ := lt_of_not_ge (by simpa only [mem_compl_iff,mem_closedBall,dist_zero_right] using h)
        have nw := (zero_lt_one.trans big).ne'
        refine ⟨(‖w‖,‖w‖⁻¹ • w),⟨big,mem_sphere_zero_iff_norm.mpr ?_⟩,?_⟩
        · rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ nw]
        · change ‖w‖ • ‖w‖⁻¹ • w = w; rw [smul_smul,mul_inv_cancel₀ nw,one_smul]
    rw [← H.image_compl,← img]
    exact ((isPreconnected_Ioi.prod sph).image f (continuous_fst.smul continuous_snd).continuousOn).image _ H.continuous.continuousOn


private theorem compact_inside_disk {C K D : Set Plane} (cell : JordanClosure C K)
    (compact : IsCompact D) (sub : frontier D ⊆ C) : D ⊆ C := by
  obtain ⟨w,hw⟩ := nonempty_compl.mpr (cell.compact.union compact).ne_univ
  have avoids : Disjoint Cᶜ (frontier D) := disjoint_left.mpr fun x h k => h (sub k)
  have far : (Cᶜ ∩ Dᶜ).Nonempty := ⟨w,fun h => hw (Or.inl h),fun h => hw (Or.inr h)⟩
  have outside := SimplePolygonVertices.outside_of_frontier cell.outside compact.isClosed avoids far
  exact fun x hx => Classical.byContradiction (fun h => outside h hx)

private theorem side_of_two_arcs {a b : Plane} (A B : Path a b) (ia : Injective A) (ib : Injective B)
    (meet : range A ∩ range B ⊆ {a,b}) : ∃ D, JordanClosure D (range A ∪ range B) := by
  let c := A.trans B.symm
  obtain ⟨ic,trace⟩ := two_arc_loop A B ia ib meet
  obtain ⟨z,t,sur,it⟩ := unit_circle_traversal
  obtain ⟨d,_⟩ := identify_loop_boundary t sur it c ic
  let K := range A ∪ range B
  obtain ⟨U,V,dis,cover,uo,_,up,vp,ub,_,uf,vf⟩ := planar_jordan_regions (d.trans (Homeomorph.setCongr trace))
  have side {X Y : Set Plane} (xy : Disjoint X Y) (all : X ∪ Y = Kᶜ) (rim : frontier X = K) :
      closure X = Yᶜ := by
    rw [closure_eq_self_union_frontier,rim]
    ext w
    have pair : w ∈ X ∨ w ∈ Y ↔ w ∉ K := Set.ext_iff.mp all w
    have apart : w ∈ X → w ∉ Y := fun hx => disjoint_left.mp xy hx
    change (w ∈ X ∨ w ∈ K) ↔ w ∉ Y
    tauto
  have left := side dis cover uf
  have right := side dis.symm ((union_comm V U).trans cover) vf
  have inside : interior (closure U) = U := by rw [left,interior_compl,right,compl_compl]
  refine ⟨closure U,ub.isCompact_closure,?_,?_,by rw [inside]; exact up.isConnected.isPreconnected,?_⟩
  · rw [inside]
  · rw [frontier,closure_closure,inside,← uo.frontier_eq]; exact uf
  · rw [left,compl_compl]; exact vp.isConnected.isPreconnected

private theorem cell_of_arc_rim {a b : Plane} {C : Set Plane} (compact : IsCompact C)
    (nonempty : (interior C).Nonempty) (A B : Path a b) (ia : Injective A) (ib : Injective B)
    (rim : frontier C = range A ∪ range B) (ends : range A ∩ range B ⊆ {a,b}) :
    JordanClosure C (range A ∪ range B) := by
  obtain ⟨D,side⟩ := side_of_two_arcs A B ia ib ends
  have front : frontier C = frontier D := rim.trans side.rim.symm
  have sub := compact_inside_disk side compact (front ▸ side.compact.isClosed.frontier_subset)
  have avoids : Disjoint (interior D) (frontier C) := disjoint_left.mpr (fun x hi hf => (front ▸ hf).2 hi)
  obtain ⟨w,hw⟩ := nonempty
  have inner := SimplePolygonVertices.interior_of_frontier side.inside compact.isClosed avoids
    ⟨w,interior_mono sub hw,hw⟩
  have eq : D = C := Subset.antisymm (side.regular.trans
    (closure_minimal (inner.trans interior_subset) compact.isClosed)) sub
  exact eq ▸ side

/-- The bounded sides of the two Jordan curves cut out by one crosscut
cover the bounded region and meet precisely on the crosscut. -/
private theorem split_crosscut_cell {C P A B L R : Set Plane}
    (cell : JordanClosure C (A ∪ B))
    (connP : IsConnected P) (pC : P ⊆ C) (ab : A ∩ B ⊆ P) (free : (A \ (P ∪ B)).Nonempty)
    (left : JordanClosure L (P ∪ A)) (right : JordanClosure R (P ∪ B)) :
    L ∪ R = C ∧ L ∩ R = P := by
  have compact := cell.compact
  have rim := cell.rim
  have closed := compact.isClosed
  have onA : A ⊆ frontier C := rim ▸ subset_union_left
  have onB : B ⊆ frontier C := rim ▸ subset_union_right
  have lc := compact_inside_disk cell left.compact (left.rim ▸ union_subset pC (onA.trans closed.frontier_subset))
  have rc := compact_inside_disk cell right.compact (right.rim ▸ union_subset pC (onB.trans closed.frontier_subset))
  have il := interior_mono lc
  have ir := interior_mono rc
  have pl : P ⊆ L := (show P ⊆ frontier L from left.rim ▸ subset_union_left).trans left.compact.isClosed.frontier_subset
  have pr : P ⊆ R := (show P ⊆ frontier R from right.rim ▸ subset_union_left).trans right.compact.isClosed.frontier_subset
  have al : A ⊆ L := (show A ⊆ frontier L from left.rim ▸ subset_union_right).trans left.compact.isClosed.frontier_subset
  have br : B ⊆ R := (show B ⊆ frontier R from right.rim ▸ subset_union_right).trans right.compact.isClosed.frontier_subset
  have notInside {S : Set Plane} {z : Plane} (h : z ∈ frontier S) : z ∉ interior S := h.2
  have off : Disjoint (interior L) (frontier R) := by
    rw [right.rim]
    apply disjoint_left.mpr
    rintro z hz (p | b)
    · exact (notInside (left.rim ▸ Or.inl p)) hz
    · exact (notInside (onB b)) (il hz)
  obtain ⟨x,xa,away⟩ := free
  have xr : x ∉ R := by
    intro h
    apply away
    rw [← right.rim]
    exact (mem_frontier_iff_notMem_interior h).mpr (fun k => notInside (onA xa) (ir k))
  obtain ⟨w,wr,wl⟩ := mem_closure_iff.mp (left.regular (al xa)) Rᶜ right.compact.isClosed.isOpen_compl xr
  have LR := SimplePolygonVertices.outside_of_frontier left.inside right.compact.isClosed off ⟨w,wl,wr⟩
  have RL : Disjoint L (interior R) := by
    apply disjoint_left.mpr
    intro z hz h
    obtain ⟨u,ur,ul⟩ := mem_closure_iff.mp (left.regular hz) (interior R) isOpen_interior h
    exact LR ul (interior_subset ur)
  have meet : L ∩ R = P := by
    apply Subset.antisymm _ (subset_inter pl pr)
    rintro z ⟨hl,hr⟩
    have el := (mem_frontier_iff_notMem_interior hl).mpr (fun h => LR h hr)
    have er := (mem_frontier_iff_notMem_interior hr).mpr (disjoint_left.mp RL hl)
    rw [left.rim] at el; rw [right.rim] at er
    exact el.elim id (fun a => er.elim id (fun b => ab ⟨a,b⟩))
  have path {D K : Set Plane} (d : JordanClosure D K) : IsPathConnected Dᶜ :=
    d.compact.isClosed.isOpen_compl.isConnected_iff_isPathConnected.mp ⟨nonempty_compl.mpr d.compact.ne_univ,d.outside⟩
  have outside := nonseparating_union_plane left.compact right.compact (path left) (path right) (by rwa [meet])
  have boundary : frontier C ⊆ L ∪ R := by rw [rim]; exact union_subset_union al br
  obtain ⟨z,hz⟩ := nonempty_compl.mpr compact.ne_univ
  have clear := SimplePolygonVertices.outside_of_frontier outside.isConnected.isPreconnected closed
    (disjoint_left.mpr fun x hx edge => hx (boundary edge))
    ⟨z,fun h => hz ((union_subset lc rc) h),hz⟩
  exact ⟨(union_subset lc rc).antisymm (fun x hx => Classical.byContradiction fun off => clear off hx),meet⟩

private theorem match_arc_pairs {a b c d : Plane} (p r : Path a b) (q s : Path c d)
    (ip : Injective p) (ir : Injective r) (iq : Injective q) (iss : Injective s)
    (pm : range p ∩ range r ⊆ {a,b}) (qm : range q ∩ range s ⊆ {c,d}) :
    ∃ e : ↥(range p ∪ range r) ≃ₜ ↥(range q ∪ range s),
      (∀ t, (e ⟨p t,Or.inl (mem_range_self t)⟩).val = q t) ∧
      ∀ t, (e ⟨r t,Or.inr (mem_range_self t)⟩).val = s t := by
  classical
  let A {a b : Plane} (s r : Path a b) : Bool × unitInterval → ↥(range s ∪ range r) :=
    fun k => if k.1 then ⟨r k.2,Or.inr (mem_range_self _)⟩ else ⟨s k.2,Or.inl (mem_range_self _)⟩
  have cont {a b : Plane} (s r : Path a b) : Continuous (A s r) := by
    apply continuous_prod_of_discrete_left.mpr
    intro j; cases j
    · exact s.continuous.subtype_mk _
    · exact r.continuous.subtype_mk _
  have sur {a b : Plane} (s r : Path a b) : Surjective (A s r) := by
    rintro ⟨z,hz⟩
    rcases hz with ⟨t,rfl⟩ | ⟨t,rfl⟩
    · exact ⟨(false,t),rfl⟩
    · exact ⟨(true,t),rfl⟩
  have mixed {a b : Plane} {s r : Path a b} (is : Injective s) (ir : Injective r) (m : range s ∩ range r ⊆ {a,b})
      {t u : unitInterval} (eq : s t = r u) : (t = 0 ∧ u = 0) ∨ (t = 1 ∧ u = 1) := by
    rcases m (show s t ∈ range s ∩ range r from ⟨mem_range_self _,⟨u,eq.symm⟩⟩) with e | e
    · exact Or.inl ⟨is (e.trans s.source.symm),ir (eq.symm.trans (e.trans r.source.symm))⟩
    · have h := mem_singleton_iff.mp e
      exact Or.inr ⟨is (h.trans s.target.symm),ir (eq.symm.trans (h.trans r.target.symm))⟩
  have forward {a b c d : Plane} (s r : Path a b) (v w : Path c d) (is : Injective s) (ir : Injective r) (m : range s ∩ range r ⊆ {a,b}) :
      Function.FactorsThrough (A v w) (A s r) := by
    rintro ⟨i,t⟩ ⟨j,u⟩ eq
    have agree {t u} (eq : s t = r u) : v t = w u := by
      rcases mixed is ir m eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact v.source.trans w.source.symm
      · exact v.target.trans w.target.symm
    apply Subtype.ext
    cases i <;> cases j
    · exact congrArg v (is (congrArg Subtype.val eq))
    · exact agree (congrArg Subtype.val eq)
    · exact (agree (congrArg Subtype.val eq.symm)).symm
    · exact congrArg w (ir (congrArg Subtype.val eq))
  let src : C(Bool × unitInterval, ↥(range p ∪ range r)) := ⟨A p r,cont p r⟩
  let tgt : C(Bool × unitInterval, ↥(range q ∪ range s)) := ⟨A q s,cont q s⟩
  have quot := (cont p r).isClosedMap.isQuotientMap (cont p r) (sur p r)
  let f := quot.lift (f := src) tgt (forward p r q s ip ir pm)
  have value k : f (A p r k) = A q s k :=
    congrArg (fun h : C(_,_) => h k) (quot.lift_comp (f := src) tgt (forward p r q s ip ir pm))
  have bij : Bijective f := by
    constructor
    · intro x y eq
      obtain ⟨v,rfl⟩ := sur p r x; obtain ⟨w,rfl⟩ := sur p r y
      rw [value,value] at eq
      exact forward q s p r iq iss qm eq
    · intro y
      obtain ⟨w,rfl⟩ := sur q s y; exact ⟨_,value w⟩
  letI : CompactSpace ↥(range p ∪ range r) := isCompact_iff_compactSpace.mp
    ((isCompact_range p.continuous).union (isCompact_range r.continuous))
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f bij) f.continuous,
    fun t => congrArg Subtype.val (value (false,t)),fun t => congrArg Subtype.val (value (true,t))⟩

private theorem match_two_rims {a b : Plane} (p q r : Path a b)
    (ip : Injective p) (iq : Injective q) (ir : Injective r)
    (pm : range p ∩ range r ⊆ {a,b}) (qm : range q ∩ range r ⊆ {a,b}) :
    ∃ e : ↥(range p ∪ range r) ≃ₜ ↥(range q ∪ range r),
      (∀ t, (e ⟨p t,Or.inl (mem_range_self t)⟩).val = q t) ∧
      ∀ t, (e ⟨r t,Or.inr (mem_range_self t)⟩).val = r t :=
  match_arc_pairs p r q r ip ir iq ir pm qm

private theorem chart_of_two_arcs {a b : Plane} (r : Path a b) (ir : Injective r) (pr : IsPolygonalPath r)
    (s : Path a b) (is : Injective s) (ps : IsPolygonalPath s) (m : range s ∩ range r ⊆ {a,b}) :
      ∃ H : Plane ≃ₜ Plane, H '' sphere 0 1 = range s ∪ range r := by
  obtain ⟨c,pc,ic,eq⟩ := close_polygon s r ps pr is ir m
  obtain ⟨H,h⟩ := polygonal_loop_straightening c pc ic
  exact ⟨H,h.trans eq⟩

private theorem align_side {a b : Plane} (p q r : Path a b)
    (ip : Injective p) (iq : Injective q) (ir : Injective r)
    (pp : IsPolygonalPath p) (pq : IsPolygonalPath q) (pr : IsPolygonalPath r)
    (pm : range p ∩ range r ⊆ {a,b}) (qm : range q ∩ range r ⊆ {a,b}) :
    ∃ (F : Plane ≃ₜ Plane) (D : Set Plane),
      JordanClosure D (range p ∪ range r) ∧ JordanClosure (F '' D) (range q ∪ range r) ∧
      (∀ t, F (p t) = q t) ∧ ∀ t, F (r t) = r t := by
  obtain ⟨e,ep,er⟩ := match_two_rims p q r ip iq ir pm qm
  obtain ⟨H,h⟩ := chart_of_two_arcs r ir pr p ip pp pm
  obtain ⟨J,j⟩ := chart_of_two_arcs r ir pr q iq pq qm
  let B := ((H.image (sphere 0 1)).trans (Homeomorph.setCongr h)).trans e
  obtain ⟨T,onRim⟩ := extend_prescribed_sphere_map J j B
  have trim : T '' sphere 0 1 = range q ∪ range r := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩; rw [onRim ⟨z,hz⟩]; exact (B ⟨z,hz⟩).property
    · intro hy
      obtain ⟨z,ez⟩ := B.surjective ⟨y,hy⟩
      exact ⟨z.val,z.property,(onRim z).trans (congrArg Subtype.val ez)⟩
  let F := H.symm.trans T
  have mapD : F '' (H '' closedBall 0 1) = T '' closedBall 0 1 := by
    rw [← image_comp]
    apply image_congr
    intro z _; exact congrArg T (H.symm_apply_apply z)
  have action (z) (hz : z ∈ range p ∪ range r) : F z = (e ⟨z,hz⟩).val := by
    obtain ⟨w,hw,rfl⟩ := h.symm.subset hz
    change T (H.symm (H w)) = _
    rw [H.symm_apply_apply]
    exact onRim ⟨w,hw⟩
  exact ⟨F,H '' closedBall 0 1,h ▸ chart_disk_side H,
    mapD.symm ▸ (trim ▸ chart_disk_side T),fun t => (action _ (Or.inl (mem_range_self t))).trans (ep t),
    fun t => (action _ (Or.inr (mem_range_self t))).trans (er t)⟩

private theorem paste_on_cell {C L R : Set Plane} (cl : IsClosed L) (cr : IsClosed R) (cover : L ∪ R = C)
    (F G : Plane ≃ₜ Plane) (matchOn : EqOn F G (L ∩ R))
    (fx : EqOn F id (L ∩ frontier C)) (gx : EqOn G id (R ∩ frontier C)) :
    ∃ f : C(Plane,Plane), EqOn f F L ∧ EqOn f G R ∧ EqOn f id (interior C)ᶜ := by
  classical
  let h (z : Plane) := if z ∈ L then F z else if z ∈ R then G z else z
  have hl : EqOn h F L := fun _ hz => if_pos hz
  have hr : EqOn h G R := by
    intro z hz
    by_cases l : z ∈ L
    · exact (hl l).trans (matchOn ⟨l,hz⟩)
    · simp [h,l,hz]
  have he : EqOn h id (interior C)ᶜ := by
    intro z hz
    by_cases l : z ∈ L
    · exact (hl l).trans (fx ⟨l,(mem_frontier_iff_notMem_interior (cover ▸ Or.inl l)).mpr hz⟩)
    by_cases r : z ∈ R
    · exact (hr r).trans (gx ⟨r,(mem_frontier_iff_notMem_interior (cover ▸ Or.inr r)).mpr hz⟩)
    · simp [h,l,r]
  have all : (L ∪ R) ∪ (interior C)ᶜ = univ := by
    rw [cover,eq_univ_iff_forall]
    intro x
    by_cases hx : x ∈ interior C
    · exact Or.inl (interior_subset hx)
    · exact Or.inr hx
  have hc := ((F.continuous.continuousOn.congr hl).union_of_isClosed
    (G.continuous.continuousOn.congr hr) cl cr).union_of_isClosed
    (continuous_id.continuousOn.congr he) (cl.union cr) isOpen_interior.isClosed_compl
  exact ⟨⟨h,continuousOn_univ.mp (all ▸ hc)⟩,hl,hr,he⟩

private theorem arc_hits_ends {a b : Plane} (p : Path a b) {C : Set Plane}
    (inside : ∀ t ∈ Ioo (0:unitInterval) 1, p t ∈ interior C) {t : unitInterval}
    (boundary : p t ∈ frontier C) : t = 0 ∨ t = 1 := by
  by_cases h : t = 0
  · exact Or.inl h
  · exact Or.inr (by
      by_contra k
      exact boundary.2 (inside t ⟨lt_of_le_of_ne bot_le (Ne.symm h),lt_of_le_of_ne le_top k⟩))

private theorem outer_fixed {a b : Plane} {p q r : Path a b}
    {C D : Set Plane} (d : JordanClosure D (range p ∪ range r)) (dc : D ⊆ C)
    (inside : ∀ t ∈ Ioo (0:unitInterval) 1, p t ∈ interior C)
    (F : Plane ≃ₜ Plane) (fp : ∀ t, F (p t) = q t) (fr : ∀ t, F (r t) = r t) :
    EqOn F id (D ∩ frontier C) := by
  rintro z ⟨hz,bound⟩
  have edge := (mem_frontier_iff_notMem_interior hz).mpr fun h => bound.2 (interior_mono dc h)
  rw [d.rim] at edge
  rcases edge with ⟨t,rfl⟩ | ⟨t,rfl⟩
  · rcases arc_hits_ends p inside bound with rfl | rfl
    · exact (fp 0).trans (q.source.trans p.source.symm)
    · exact (fp 1).trans (q.target.trans p.target.symm)
  · exact fr t

private theorem crosscut_in_cell {a b : Plane} {C : Set Plane} (src : a ∈ C) (dst : b ∈ C)
    (u : Path a b) (ins : ∀ t ∈ Ioo (0:unitInterval) 1, u t ∈ interior C) : range u ⊆ C := by
    rintro _ ⟨t,rfl⟩
    by_cases h : t = 0
    · simpa [h,u.source] using src
    by_cases k : t = 1
    · simpa [k,u.target] using dst
    exact interior_subset (ins t ⟨lt_of_le_of_ne bot_le (Ne.symm h),lt_of_le_of_ne le_top k⟩)

private theorem crosscut_contacts {a b : Plane} {C : Set Plane} (u : Path a b) (ins : ∀ t ∈ Ioo (0:unitInterval) 1, u t ∈ interior C)
      {Z : Set Plane} (zf : Z ⊆ frontier C) : range u ∩ Z ⊆ {a,b} := by
  rintro _ ⟨⟨t,rfl⟩,h⟩
  rcases arc_hits_ends u ins (zf h) with rfl | rfl
  · exact Or.inl u.source
  · exact Or.inr u.target

private theorem split_along_arc {a b : Plane} {C : Set Plane} {A B : Path a b}
    (cell : JordanClosure C (range A ∪ range B)) (ia : Injective A) (ends : range A ∩ range B ⊆ {a,b})
    (u : Path a b) (ins : ∀ t ∈ Ioo (0:unitInterval) 1, u t ∈ interior C)
      {L R} (l : JordanClosure L (range u ∪ range A)) (r : JordanClosure R (range u ∪ range B)) :
      L ∪ R = C ∧ L ∩ R = range u := by
  have af : range A ⊆ frontier C := cell.rim ▸ subset_union_left
  have src := cell.compact.isClosed.frontier_subset (af ⟨0,A.source⟩)
  have dst := cell.compact.isClosed.frontier_subset (af ⟨1,A.target⟩)
  have ep : {a,b} ⊆ range u := by
    rintro z (h | h)
    · exact ⟨0,u.source.trans h.symm⟩
    · exact ⟨1,u.target.trans (mem_singleton_iff.mp h).symm⟩
  obtain ⟨t,ht,ht'⟩ := exists_between (show (0:unitInterval) < 1 from zero_lt_one)
  have notEnds : A t ∉ ({a,b} : Set Plane) := by
    rintro (h | h)
    · exact ht.ne' (ia (h.trans A.source.symm))
    · exact ht'.ne (ia ((mem_singleton_iff.mp h).trans A.target.symm))
  apply split_crosscut_cell cell (isConnected_range u.continuous) (crosscut_in_cell src dst u ins) (ends.trans ep) _ l r
  refine ⟨A t,mem_range_self t,?_⟩
  rintro (hu | hb)
  · exact notEnds (crosscut_contacts u ins af ⟨hu,mem_range_self t⟩)
  · exact notEnds (ends ⟨mem_range_self t,hb⟩)

private noncomputable def rim_parameter {K : Set Plane} (param : ↥(sphere (0:Plane) 1) ≃ₜ K) :
    UnitAddCircle ≃ₜ K :=
  ((AddCircle.homeomorphCircle (T := (1:ℝ)) one_ne_zero).trans complexPlaneCircle).trans param

private theorem period_norm_small {x : ℝ} (hx : 0 ≤ x) (small : x ≤ 1/2) :
    ‖(x : UnitAddCircle)‖ = x := by
  have h := (AddCircle.norm_coe_eq_abs_iff (p := (1:ℝ)) (x := x) one_ne_zero).mpr
    (by simpa only [abs_of_nonneg hx,abs_one] using small)
  rwa [abs_of_nonneg hx] at h

private theorem period_norm_large {x : ℝ} (hx : x ≤ 1) (large : 1/2 ≤ x) :
    ‖(x : UnitAddCircle)‖ = 1-x := by
  have eq : (((1-x : ℝ) : UnitAddCircle)) = -(x : UnitAddCircle) := by
    rw [QuotientAddGroup.mk_sub,AddCircle.coe_period,zero_sub]
  have h := period_norm_small (sub_nonneg.mpr hx) (by linarith : 1-x ≤ 1/2)
  rwa [eq,norm_neg] at h

private theorem boundary_arcs_between {K : Set Plane} (param : ↥(sphere (0:Plane) 1) ≃ₜ K)
    {a b : Plane} (ha : a ∈ K) (hb : b ∈ K) (ab : a ≠ b) :
    ∃ A B : Path a b, Injective A ∧ Injective B ∧
      K = range A ∪ range B ∧ range A ∩ range B ⊆ {a,b} ∧
      ∀ η ε : ℝ, dist ((rim_parameter param).symm ⟨b,hb⟩) ((rim_parameter param).symm ⟨a,ha⟩) < η →
        (∀ u v, dist u v < η → dist ((rim_parameter param) u).val ((rim_parameter param) v).val ≤ ε) →
        range A ⊆ closedBall a ε ∨ range B ⊆ closedBall a ε := by
  let e := rim_parameter param
  let k := e.symm ⟨a,ha⟩
  let f (x : ℝ) : Plane := (e ((x : UnitAddCircle) + k)).val
  have hf : Continuous f := continuous_subtype_val.comp (e.continuous.comp
    ((AddCircle.continuous_mk' (1:ℝ)).add continuous_const))
  have hit (w : K) : ∃ x ∈ Icc (0:ℝ) 1, f x = w.val := by
    obtain ⟨x,hx,eq⟩ := (AddCircle.coe_image_Icc_eq (1:ℝ) 0).superset (mem_univ (e.symm w - k))
    refine ⟨x,by simpa using hx,congrArg Subtype.val ?_⟩
    change e ((x : UnitAddCircle) + k) = w
    rw [eq,sub_add_cancel,e.apply_symm_apply]
  have f0 : f 0 = a := by simp [f,k]
  have f1 : f 1 = a := by
    change (e (((1:ℝ) : UnitAddCircle) + k)).val = a
    rw [AddCircle.coe_period,zero_add]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨a,ha⟩)
  obtain ⟨r,hr,fr⟩ := hit ⟨b,hb⟩
  have r0 := lt_of_le_of_ne hr.1 (fun eq => ab (f0.symm.trans (eq ▸ fr)))
  have r1 := lt_of_le_of_ne hr.2 (fun eq => ab (f1.symm.trans (eq ▸ fr)))
  have inj {lo x y : ℝ} (hx : x ∈ Ico lo (lo+1)) (hy : y ∈ Ico lo (lo+1)) (eq : f x = f y) : x = y := by
    apply (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1:ℝ)) hx hy).mp
    exact add_right_cancel (e.injective (Subtype.ext eq))
  let A := (((Path.segment (0:ℝ) r).map hf).cast f0.symm fr.symm)
  let B := (((Path.segment (1:ℝ) r).map hf).cast f1.symm fr.symm)
  have left (t : unitInterval) : Path.segment (0:ℝ) r t ∈ Icc 0 r :=
    (segment_eq_Icc hr.1 ▸ (Path.range_segment (0:ℝ) r ▸ mem_range_self t))
  have right (t : unitInterval) : Path.segment (1:ℝ) r t ∈ Icc r 1 := by
    have h : Path.segment (1:ℝ) r t ∈ segment ℝ 1 r := Path.range_segment (1:ℝ) r ▸ mem_range_self t
    simpa only [segment_symm ℝ (1:ℝ) r,segment_eq_Icc hr.2] using h
  have ra : range A = f '' Icc 0 r := by
    change range (f ∘ Path.segment (0:ℝ) r) = _
    rw [range_comp,Path.range_segment,segment_eq_Icc hr.1]
  have rb : range B = f '' Icc r 1 := by
    change range (f ∘ Path.segment (1:ℝ) r) = _
    rw [range_comp,Path.range_segment,segment_symm,segment_eq_Icc hr.2]
  refine ⟨A,B,?_,?_,?_,?_,?_⟩
  · intro s t eq
    apply segment_inj r0.ne
    exact inj (lo := 0) ⟨(left s).1,by linarith [(left s).2]⟩
      ⟨(left t).1,by linarith [(left t).2]⟩ eq
  · intro s t eq
    apply segment_inj r1.ne'
    exact inj (lo := r) ⟨(right s).1,by linarith [(right s).2]⟩
      ⟨(right t).1,by linarith [(right t).2]⟩ eq
  · rw [ra,rb,← image_union,Icc_union_Icc_eq_Icc hr.1 hr.2]
    exact Subset.antisymm (fun w hw => hit ⟨w,hw⟩) (by rintro _ ⟨x,_,rfl⟩; exact (e _).property)
  · rw [ra,rb]
    rintro _ ⟨⟨s,hs,rfl⟩,t,ht,eq⟩
    by_cases last : t = 1
    · exact Or.inl (eq.symm.trans ((congrArg f last).trans f1))
    have same : s = t := inj (lo := 0) ⟨hs.1,by linarith [hs.2]⟩
      ⟨hr.1.trans ht.1,by simpa using lt_of_le_of_ne ht.2 last⟩ eq.symm
    exact Or.inr ((congrArg f (hs.2.antisymm (same ▸ ht.1))).trans fr)
  · intro η ε close control
    have coord : e.symm ⟨b,hb⟩ = (r : UnitAddCircle) + k :=
      (e.symm_apply_eq.mpr (Subtype.ext fr.symm))
    have near : ‖(r : UnitAddCircle)‖ < η := by
      change dist (e.symm ⟨b,hb⟩) k < η at close
      rwa [coord,dist_eq_norm,add_sub_cancel_right] at close
    have bound (t : ℝ) (h : ‖(t : UnitAddCircle)‖ ≤ ‖(r : UnitAddCircle)‖) : f t ∈ closedBall a ε := by
      have hdist : dist ((t : UnitAddCircle) + k) k < η := by
        rw [dist_eq_norm,add_sub_cancel_right]; exact h.trans_lt near
      have value : dist (f t) (e k).val ≤ ε := control _ _ hdist
      have start : (e k).val = a := congrArg Subtype.val (e.apply_symm_apply ⟨a,ha⟩)
      exact mem_closedBall.mpr (start ▸ value)
    by_cases low : r ≤ 1/2
    · left; rw [ra]; rintro _ ⟨t,ht,rfl⟩
      exact bound t (by rw [period_norm_small ht.1 (ht.2.trans low),period_norm_small hr.1 low]; exact ht.2)
    · right; rw [rb]; rintro _ ⟨t,ht,rfl⟩
      rw [not_le] at low
      exact bound t (by rw [period_norm_large ht.2 (low.le.trans ht.1),period_norm_large hr.2 low.le]; linarith [ht.1])

/-- Near any boundary point of an open set one can enter it along a segment.
The endpoint is chosen in the prescribed neighbourhood. -/
private theorem segment_access {U O : Set Plane} (ou : IsOpen U) (oo : IsOpen O)
    (touch : (frontier U ∩ O).Nonempty) :
    ∃ a ∈ frontier U ∩ O, ∃ u ∈ U, segment ℝ u a ⊆ insert a U := by
  obtain ⟨z,fz,oz⟩ := touch
  obtain ⟨ε,pos,small⟩ := Metric.isOpen_iff.mp oo z oz
  obtain ⟨u,hu,close⟩ := Metric.mem_closure_iff.mp fz.1 (ε/2) (half_pos pos)
  have away : z ∈ Uᶜ := fun h => fz.2 (ou.interior_eq.symm ▸ h)
  obtain ⟨a,ha,near⟩ := ou.isClosed_compl.exists_infDist_eq_dist ⟨z,away⟩ u
  let r := dist a u
  have radius : infDist u Uᶜ = r := near.trans (dist_comm u a)
  have positive : 0 < r := dist_pos.mpr (fun eq => ha (eq ▸ hu))
  have ballIn : ball u r ⊆ U := by
    intro x hx
    by_contra h
    have bound : infDist u Uᶜ ≤ dist u x := infDist_le_dist_of_mem h
    rw [radius,dist_comm u x] at bound
    exact (mem_ball.mp hx).not_ge bound
  have fa : a ∈ frontier U := by
    refine ⟨closure_mono ballIn ?_,fun h => ha (interior_subset h)⟩
    rw [closure_ball u positive.ne']
    exact mem_closedBall.mpr le_rfl
  have ao : a ∈ O := by
    apply small
    have ru := infDist_le_dist_of_mem (x := u) away
    rw [radius,dist_comm u z] at ru
    have tr := dist_triangle a u z
    rw [dist_comm u z] at tr
    exact mem_ball.mpr (by dsimp [r] at ru; linarith)
  refine ⟨a,⟨fa,ao⟩,u,hu,?_⟩
  rw [← Path.range_segment]
  rintro _ ⟨t,rfl⟩
  by_cases last : t = 1
  · exact Or.inl ((congrArg (Path.segment u a) last).trans (Path.segment u a).target)
  apply Or.inr
  apply ballIn
  rw [mem_ball,radial_parameter (show dist a u = r from rfl)]
  exact mul_lt_of_lt_one_left positive (show t.val < 1 from lt_of_le_of_ne t.2.2 (fun h => last (Subtype.ext h)))

/-- An open connected plane region admits a simple polygonal crosscut with
endpoints in any two disjoint open sets meeting its frontier. -/
theorem exists_polygonal_crosscut_between {U O P : Set Plane} (ou : IsOpen U)
    (conn : IsPreconnected U) (oo : IsOpen O) (op : IsOpen P) (apart : Disjoint O P)
    (left : (frontier U ∩ O).Nonempty) (right : (frontier U ∩ P).Nonempty) :
    ∃ a ∈ frontier U ∩ O, ∃ b ∈ frontier U ∩ P, ∃ p : Path a b,
      IsPolygonalPath p ∧ Injective p ∧ ∀ t ∈ Ioo (0 : unitInterval) 1, p t ∈ U := by
  obtain ⟨a,ha,u,hu,ua⟩ := segment_access ou oo left
  obtain ⟨b,hb,v,hv,vb⟩ := segment_access ou op right
  let V := insert a (insert b U)
  have uv : U ⊆ V := fun _ h => Or.inr (Or.inr h)
  have au : segment ℝ a u ⊆ V := by
    rw [segment_symm]
    exact ua.trans (insert_subset (mem_insert _ _) uv)
  have seed : SimpleReach V a u := reach_extend (Or.inl rfl) au
  have reach := propagate_reach ou uv conn Subset.rfl hu hv seed
  have tail : segment ℝ v b ⊆ V :=
    vb.trans (insert_subset (Or.inr (mem_insert _ _)) uv)
  have ab : a ≠ b := fun e => disjoint_left.mp apart ha.2 (e ▸ hb.2)
  obtain ⟨p,pp,ip,pv⟩ := (reach_extend reach tail).resolve_left ab
  refine ⟨a,ha,b,hb,p,pp,ip,?_⟩
  intro t ht
  rcases pv (mem_range_self t) with h | h | h
  · exact (ht.1.ne' (ip (h.trans p.source.symm))).elim
  · exact (ht.2.ne (ip (h.trans p.target.symm))).elim
  · exact h

/-- A proper simple crosscut divides a bounded Jordan region into two Jordan
regions. The paths forming the outer boundary and the crosscut may all be
arbitrary continuous embedded arcs. -/
theorem split_jordan_region {a b : Plane} {C : Set Plane} (compact : IsCompact C)
    (A B p : Path a b) (ia : Injective A) (ib : Injective B) (ip : Injective p)
    (rim : frontier C = range A ∪ range B) (ends : range A ∩ range B ⊆ {a,b})
    (pin : ∀ t ∈ Ioo (0 : unitInterval) 1, p t ∈ interior C) :
    ∃ L R : Set Plane, IsOpen L ∧ IsOpen R ∧ IsPathConnected L ∧ IsPathConnected R ∧
      Disjoint L R ∧ L ∪ R = interior C \ range p ∧
      frontier L = range p ∪ range A ∧ frontier R = range p ∪ range B ∧
      closure L ∪ closure R = C ∧ closure L ∩ closure R = range p := by
  obtain ⟨t,ht,ht'⟩ := exists_between (show (0:unitInterval) < 1 from zero_lt_one)
  have cell := cell_of_arc_rim compact ⟨p t,pin t ⟨ht,ht'⟩⟩ A B ia ib rim ends
  have af : range A ⊆ frontier C := rim ▸ subset_union_left
  have bf : range B ⊆ frontier C := rim ▸ subset_union_right
  obtain ⟨D,l⟩ := side_of_two_arcs p A ip ia (crosscut_contacts p pin af)
  obtain ⟨E,r⟩ := side_of_two_arcs p B ip ib (crosscut_contacts p pin bf)
  obtain ⟨cover,meet⟩ := split_along_arc cell ia ends p pin l r
  have cl {S T : Set Plane} (s : JordanClosure S T) : closure (interior S) = S :=
    (closure_minimal interior_subset s.compact.isClosed).antisymm s.regular
  have front {S T : Set Plane} (s : JordanClosure S T) : frontier (interior S) = T := by
    rw [frontier,cl s,interior_interior,← s.compact.isClosed.frontier_eq,s.rim]
  have path {S : Set Plane} {Z : Set Plane} (s : JordanClosure S (range p ∪ Z)) :
      IsPathConnected (interior S) := by
    apply isOpen_interior.isConnected_iff_isPathConnected.mp
    refine ⟨nonempty_iff_ne_empty.mpr ?_,s.inside⟩
    intro empty
    have endpoint : p 0 ∈ frontier S := s.rim ▸ Or.inl (mem_range_self 0)
    have h := s.regular (s.compact.isClosed.frontier_subset endpoint)
    simp [empty] at h
  have classify {S Z : Set Plane} (s : JordanClosure S (range p ∪ Z)) (edge : Z ⊆ frontier C)
      {z} (hz : z ∈ S) (ci : z ∈ interior C) (off : z ∉ range p) : z ∈ interior S := by
    by_contra miss
    have w := s.rim.subset ((mem_frontier_iff_notMem_interior hz).mpr miss)
    exact (edge (w.resolve_left off)).2 ci
  have avoid {S Z : Set Plane} (s : JordanClosure S (range p ∪ Z)) {z} (hz : z ∈ interior S) : z ∉ range p :=
    fun h => (show z ∈ frontier S from s.rim ▸ Or.inl h).2 hz
  refine ⟨interior D,interior E,isOpen_interior,isOpen_interior,path l,path r,
    disjoint_left.mpr (fun z hd he => avoid l hd (meet.subset ⟨interior_subset hd,interior_subset he⟩)),?_,
    front l,front r,by rwa [cl l,cl r],by rwa [cl l,cl r]⟩
  refine Subset.antisymm (union_subset (fun _ hz => ⟨interior_mono (cover ▸ subset_union_left) hz,avoid l hz⟩)
    (fun _ hz => ⟨interior_mono (cover ▸ subset_union_right) hz,avoid r hz⟩)) ?_
  rintro z ⟨inside,off⟩
  exact (cover.symm.subset (interior_subset inside)).imp
    (fun h => classify l af h inside off) (fun h => classify r bf h inside off)

/-- A compact Jordan region can be cut recursively: choose two disjoint open
boundary neighbourhoods. A simple polygonal crosscut with an endpoint in each
splits it into two regions whose frontiers still have circle parametrizations. -/
theorem cut_jordan_region_between {C O P : Set Plane} (compact : IsCompact C)
    (nonempty : (interior C).Nonempty) (rim : ↥(sphere (0:Plane) 1) ≃ₜ ↥(frontier C))
    (oo : IsOpen O) (op : IsOpen P) (apart : Disjoint O P)
    (left : (frontier C ∩ O).Nonempty) (right : (frontier C ∩ P).Nonempty) :
    ∃ a ∈ frontier C ∩ O, ∃ b ∈ frontier C ∩ P, ∃ p : Path a b,
      IsPolygonalPath p ∧ Injective p ∧ (∀ t ∈ Ioo (0 : unitInterval) 1, p t ∈ interior C) ∧
      ∃ L R : Set Plane, IsOpen L ∧ IsOpen R ∧ IsPathConnected L ∧ IsPathConnected R ∧
        Disjoint L R ∧ L ∪ R = interior C \ range p ∧
        Nonempty (↥(sphere (0:Plane) 1) ≃ₜ ↥(frontier L)) ∧
        Nonempty (↥(sphere (0:Plane) 1) ≃ₜ ↥(frontier R)) ∧
        closure L ∪ closure R = C ∧ closure L ∩ closure R = range p := by
  obtain ⟨x,hx⟩ := left
  obtain ⟨y,hy⟩ := right
  obtain ⟨X,Y,ix,iy,cover,meets,_⟩ := boundary_arcs_between rim hx.1 hy.1
    (fun eq => disjoint_left.mp apart hx.2 (eq ▸ hy.2))
  have cell := cell_of_arc_rim compact nonempty X Y ix iy cover meets
  have reg := cell.regular.antisymm' (closure_minimal interior_subset compact.isClosed)
  have front : frontier (interior C) = frontier C := by
    rw [frontier,reg,interior_interior,← compact.isClosed.frontier_eq]
  obtain ⟨a,ha,b,hb,p,pp,ip,pin⟩ := exists_polygonal_crosscut_between isOpen_interior cell.inside oo op apart
    (front.symm ▸ (show (frontier C ∩ O).Nonempty from ⟨x,hx⟩))
    (front.symm ▸ (show (frontier C ∩ P).Nonempty from ⟨y,hy⟩))
  rw [front] at ha hb
  obtain ⟨A,B,ia,ib,ranges,ends,_⟩ := boundary_arcs_between rim ha.1 hb.1
    (fun eq => disjoint_left.mp apart ha.2 (eq ▸ hb.2))
  obtain ⟨L,R,lo,ro,lp,rp,dis,union,lf,rf,cu,ci⟩ := split_jordan_region compact A B p ia ib ip ranges ends pin
  have circle (q : Path a b) (iq : Injective q) (edge : range q ⊆ frontier C)
      {S : Set Plane} (eq : frontier S = range p ∪ range q) : Nonempty (↥(sphere (0:Plane) 1) ≃ₜ ↥(frontier S)) := by
    obtain ⟨inj,trace⟩ := two_arc_loop p q ip iq (crosscut_contacts p pin edge)
    obtain ⟨_,t,sur,it⟩ := unit_circle_traversal
    obtain ⟨d,_⟩ := identify_loop_boundary t sur it (p.trans q.symm) inj
    exact ⟨d.trans (Homeomorph.setCongr (trace.trans eq.symm))⟩
  exact ⟨a,ha,b,hb,p,pp,ip,pin,L,R,lo,ro,lp,rp,dis,union,
    circle A ia (ranges ▸ subset_union_left) lf,circle B ib (ranges ▸ subset_union_right) rf,cu,ci⟩

private theorem bounded_by_rim {D : Set Plane} (compact : IsCompact D) {z : Plane} {r : ℝ}
    (pos : 0 < r) (bound : frontier D ⊆ closedBall z r) : D ⊆ closedBall z r := by
  intro x hx
  obtain ⟨w,hw,maximal⟩ := compact.exists_isMaxOn ⟨x,hx⟩ (continuous_id.dist continuous_const).continuousOn
  have contains : D ⊆ closedBall z (dist w z) := fun _ h => mem_closedBall.mpr (maximal h)
  by_contra bad
  have far : r < dist w z := (lt_of_not_ge (fun h => bad (mem_closedBall.mpr h))).trans_le (maximal hx)
  have edge : w ∈ frontier D := (mem_frontier_iff_notMem_interior hw).mpr (by
    intro h
    have hh := interior_mono contains h
    rw [interior_closedBall _ (pos.trans far).ne'] at hh
    exact (lt_irrefl _ (mem_ball.mp hh)))
  exact far.not_ge (mem_closedBall.mp (bound edge))

/-- Uniform small-crosscut estimate. In a fixed compact Jordan region, every
proper crosscut of sufficiently small diameter cuts off a component whose
closure has diameter less than the prescribed tolerance. -/
theorem small_crosscut_cuts_off_small_region {C : Set Plane} (compact : IsCompact C)
    (rim : ↥(sphere (0:Plane) 1) ≃ₜ ↥(frontier C)) {ε : ℝ} (pos : 0 < ε) :
    ∃ δ > 0, ∀ {a b : Plane}, a ∈ frontier C → b ∈ frontier C →
      ∀ (p : Path a b), Injective p → (∀ t ∈ Ioo (0 : unitInterval) 1, p t ∈ interior C) →
      diam (range p) < δ → ∃ L R : Set Plane,
        IsOpen L ∧ IsOpen R ∧ IsPathConnected L ∧ IsPathConnected R ∧
        Disjoint L R ∧ L ∪ R = interior C \ range p ∧
        closure L ∪ closure R = C ∧ closure L ∩ closure R = range p ∧
        (diam (closure L) < ε ∨ diam (closure R) < ε) := by
  let e := rim_parameter rim
  letI : CompactSpace ↥(frontier C) := rim.compactSpace
  obtain ⟨η,good,forward⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous e.continuous) (ε/3) (by positivity)
  obtain ⟨δ,small,inverse⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous e.symm.continuous) η good
  refine ⟨min δ (ε/3),lt_min small (by positivity),?_⟩
  intro a b ha hb p ip pin size
  have memA : a ∈ range p := ⟨0,p.source⟩
  have distA {x : Plane} (h : x ∈ range p) : dist x a < min δ (ε/3) :=
    (dist_le_diam_of_mem (isCompact_range p.continuous).isBounded h memA).trans_lt size
  have near := distA (show b ∈ range p from ⟨1,p.target⟩)
  have ab : a ≠ b := fun eq => zero_ne_one (ip (p.source.trans (eq.trans p.target.symm)))
  obtain ⟨A,B,ia,ib,cover,ends,control⟩ := boundary_arcs_between rim ha hb ab
  have localArc := control η (ε/3)
    (inverse (a := (⟨b,hb⟩ : ↥(frontier C))) (b := ⟨a,ha⟩) (near.trans_le (min_le_left _ _)))
    (fun _ _ h => (forward h).le)
  obtain ⟨L,R,ol,or_,lp,rp,dis,union,lf,rf,cu,ci⟩ := split_jordan_region compact A B p ia ib ip cover ends pin
  have short (U : Set Plane) (inside : closure U ⊆ C) {Q : Set Plane}
      (eq : frontier U = range p ∪ Q) (hq : Q ⊆ closedBall a (ε/3)) : diam (closure U) < ε := by
    have edge : frontier (closure U) ⊆ closedBall a (ε/3) := frontier_closure_subset.trans (eq ▸
      union_subset (fun _ h => mem_closedBall.mpr ((distA h).le.trans (min_le_right _ _))) hq)
    have all := bounded_by_rim (compact.of_isClosed_subset isClosed_closure inside) (by positivity) edge
    exact (diam_mono all isBounded_closedBall).trans_lt ((diam_closedBall (by positivity)).trans_lt (by linarith))
  exact ⟨L,R,ol,or_,lp,rp,dis,union,cu,ci,localArc.imp
    (short L (cu ▸ subset_union_left) lf) (short R (cu ▸ subset_union_right) rf)⟩

/-- The trace of a simple polygonal arc whose endpoints lie on the frontier
and whose open arc lies in the interior. -/
def IsPolygonalCrosscut (C K : Set Plane) : Prop :=
  ∃ a ∈ frontier C, ∃ b ∈ frontier C, ∃ p : Path a b,
    IsPolygonalPath p ∧ Injective p ∧ (∀ t ∈ Ioo (0 : unitInterval) 1, p t ∈ interior C) ∧ range p = K

private theorem closed_side {S A B : Set Plane} (conn : IsPreconnected S)
    (a : IsClosed A) (b : IsClosed B) (cover : S ⊆ A ∪ B)
    (apart : ∀ x ∈ S, x ∈ A → x ∉ B) : S ⊆ A ∨ S ⊆ B := by
  apply isPreconnected_iff_subset_of_disjoint_closed.mp conn A B a b cover
  exact eq_empty_iff_forall_notMem.mpr fun x h => apart x h.1 h.2.1 h.2.2

private theorem opposite_boundary_arcs {x y a b : Plane} (X Y : Path x y) (A B : Path a b)
    (iB : Injective B) (old : range X ∩ range Y ⊆ {x,y})
    (new : range A ∩ range B ⊆ {a,b}) (inside : range B ⊆ range X ∪ range Y)
    (an : a ∉ range Y) (bn : b ∉ range X) : x ∈ range A → y ∉ range A := by
  intro hx hy
  let S := B '' Ioo (0 : unitInterval) 1
  have side := closed_side (S := S) (isPreconnected_Ioo.image B B.continuous.continuousOn)
    (isCompact_range X.continuous).isClosed (isCompact_range Y.continuous).isClosed
    ((image_subset_range ..).trans inside) (by
      rintro _ ⟨t,ht,rfl⟩ hX hY
      have hA : B t ∈ range A := (old ⟨hX,hY⟩).elim (fun h => h ▸ hx) (fun h => (mem_singleton_iff.mp h) ▸ hy)
      rcases new ⟨hA,mem_range_self t⟩ with h | h
      · exact ht.1.ne' (iB (h.trans B.source.symm))
      · exact ht.2.ne (iB ((mem_singleton_iff.mp h).trans B.target.symm)))
  have all : range B ⊆ closure S := by
    rintro _ ⟨t,rfl⟩
    apply B.continuous.continuousAt.continuousWithinAt.mem_closure_image
    rw [closure_Ioo (zero_ne_one : (0:unitInterval) ≠ 1)]
    exact ⟨bot_le,le_top⟩
  exact side.elim
    (fun h => bn (all.trans (closure_minimal h (isCompact_range X.continuous).isClosed) ⟨1,B.target⟩))
    (fun h => an (all.trans (closure_minimal h (isCompact_range Y.continuous).isClosed) ⟨0,B.source⟩))

/-- A proper polygonal crosscut strictly separates any two specified distinct
boundary points. Each point is outside the closure of the opposite side. -/
theorem separate_jordan_boundary_points {C : Set Plane} (compact : IsCompact C)
    (nonempty : (interior C).Nonempty) (rim : ↥(sphere (0:Plane) 1) ≃ₜ ↥(frontier C))
    {x y : Plane} (hx : x ∈ frontier C) (hy : y ∈ frontier C) (ne : x ≠ y) :
    ∃ K L R : Set Plane, IsPolygonalCrosscut C K ∧ IsOpen L ∧ IsOpen R ∧
      Disjoint L R ∧ L ∪ R = interior C \ K ∧ closure L ∪ closure R = C ∧
      x ∉ closure R ∧ y ∉ closure L := by
  obtain ⟨X,Y,ix,iy,edge,meet,_⟩ := boundary_arcs_between rim hx hy ne
  have cell := cell_of_arc_rim compact nonempty X Y ix iy edge meet
  have reg := cell.regular.antisymm' (closure_minimal interior_subset compact.isClosed)
  have fr : frontier (interior C) = frontier C := by rw [frontier,reg,interior_interior,← compact.isClosed.frontier_eq]
  obtain ⟨t,t0,t1⟩ := exists_between (show (0:unitInterval) < 1 from zero_lt_one)
  have mid (P : Path x y) (ip : Injective P) : P t ∉ ({x,y}:Set Plane) := by
    rintro (h | h)
    · exact t0.ne' (ip (h.trans P.source.symm))
    · exact t1.ne (ip ((mem_singleton_iff.mp h).trans P.target.symm))
  obtain ⟨O,P,oo,op,xt,yt,dis⟩ := t2_separation (show X t ≠ Y t from
    fun eq => mid X ix (meet ⟨mem_range_self t,⟨t,eq.symm⟩⟩))
  let U := O ∩ (range Y)ᶜ
  let V := P ∩ (range X)ᶜ
  obtain ⟨a,ha,b,hb,p,pp,ip,pin⟩ := exists_polygonal_crosscut_between isOpen_interior cell.inside
    (oo.inter (isCompact_range Y.continuous).isClosed.isOpen_compl)
    (op.inter (isCompact_range X.continuous).isClosed.isOpen_compl) (dis.mono inter_subset_left inter_subset_left)
    (show (frontier (interior C) ∩ U).Nonempty from
      ⟨X t,fr.symm ▸ edge.symm.subset (Or.inl (mem_range_self t)),xt,fun h => mid X ix (meet ⟨mem_range_self t,h⟩)⟩)
    (show (frontier (interior C) ∩ V).Nonempty from
      ⟨Y t,fr.symm ▸ edge.symm.subset (Or.inr (mem_range_self t)),yt,fun h => mid Y iy (meet ⟨h,mem_range_self t⟩)⟩)
  rw [fr] at ha hb
  have ab : a ≠ b := fun h => zero_ne_one (ip (p.source.trans (h.trans p.target.symm)))
  obtain ⟨A,B,ia,ib,outer,ends,_⟩ := boundary_arcs_between rim ha.1 hb.1 ab
  obtain ⟨L,R,lo,ro,_,_,apart,union,lf,rf,cu,_⟩ := split_jordan_region compact A B p ia ib ip outer ends pin
  have noP {z : Plane} (hz : z ∈ frontier C) (zX : z ∈ range X) (zY : z ∈ range Y) : z ∉ range p := by
    rintro ⟨s,rfl⟩
    by_cases h : s = 0
    · exact ha.2.2 (((congrArg p h).trans p.source) ▸ zY)
    by_cases h' : s = 1
    · exact hb.2.2 (((congrArg p h').trans p.target) ▸ zX)
    exact hz.2 (pin s ⟨lt_of_le_of_ne bot_le (Ne.symm h),lt_of_le_of_ne le_top h'⟩)
  have from_side {W : Set Plane} {Q : Path a b} (wf : frontier W = range p ∪ range Q)
      (sub : W ⊆ interior C) {z : Plane} (hz : z ∈ frontier C) (off : z ∉ range p)
      (h : z ∈ closure W) : z ∈ range Q := (wf.subset ⟨h,fun hi => hz.2 (sub (interior_subset hi))⟩).resolve_left off
  have lsub : L ⊆ interior C := subset_union_left.trans (union.subset.trans diff_subset)
  have rsub : R ⊆ interior C := subset_union_right.trans (union.subset.trans diff_subset)
  have xn := noP hx ⟨0,X.source⟩ ⟨0,Y.source⟩
  have yn := noP hy ⟨1,X.target⟩ ⟨1,Y.target⟩
  have sides : range A ∪ range B = range X ∪ range Y := outer.symm.trans edge
  have sepA := opposite_boundary_arcs X Y A B ib meet ends (subset_union_right.trans sides.subset) ha.2.2 hb.2.2
  have sepB := opposite_boundary_arcs X Y B A ia meet (inter_comm _ _ ▸ ends)
    (subset_union_left.trans sides.subset) ha.2.2 hb.2.2
  have cut : IsPolygonalCrosscut C (range p) := ⟨a,ha.1,b,hb.1,p,pp,ip,pin,rfl⟩
  rcases cu.symm.subset (compact.isClosed.frontier_subset hx) with h | h
  · have ynL := fun h' => sepA (from_side lf lsub hx xn h) (from_side lf lsub hy yn h')
    have yR := (cu.symm.subset (compact.isClosed.frontier_subset hy)).resolve_left ynL
    exact ⟨_,L,R,cut,lo,ro,apart,union,cu,
      fun h' => sepB (from_side rf rsub hx xn h') (from_side rf rsub hy yn yR),ynL⟩
  · have ynR := fun h' => sepB (from_side rf rsub hx xn h) (from_side rf rsub hy yn h')
    have yL := (cu.symm.subset (compact.isClosed.frontier_subset hy)).resolve_right ynR
    exact ⟨_,R,L,cut,ro,lo,apart.symm,(union_comm R L).trans union,
      (union_comm _ _).trans cu,fun h' => sepA (from_side lf lsub hx xn h') (from_side lf lsub hy yn yL),ynR⟩

/-- Extend a straight open segment in a compact region to a straight
crosscut by taking the first exit at each end of its supporting line. -/
theorem extend_segment_to_crosscut {C : Set Plane} (compact : IsCompact C) {a b : Plane}
    (ne : a ≠ b) (inside : openSegment ℝ a b ⊆ interior C) :
    ∃ u ∈ frontier C, ∃ v ∈ frontier C, u ≠ v ∧ openSegment ℝ u v ⊆ interior C ∧
      segment ℝ a b ⊆ segment ℝ u v := by
  let f := AffineMap.lineMap a b (k := ℝ)
  have cf : Continuous f := f.continuous_of_finiteDimensional
  obtain ⟨R,rpos,bound⟩ := compact.isBounded.subset_ball_lt 0 a
  have dpos : 0 < dist a b := dist_pos.mpr ne
  let T := max 2 (R / dist a b + 1)
  have t2 : 2 ≤ T := le_max_left ..
  have big : R < T * dist a b := (div_lt_iff₀ dpos).mp
    (lt_of_lt_of_le (lt_add_one _) (le_max_right ..))
  have far (t : ℝ) (ht : |t| = T) : f t ∉ interior C := by
    intro h
    have hh := mem_ball.mp (bound (interior_subset h))
    change dist (AffineMap.lineMap a b t) a < R at hh
    rw [dist_lineMap_left,Real.norm_eq_abs,ht] at hh
    exact big.not_gt hh
  let bad := f ⁻¹' (interior C)ᶜ
  have cb : IsClosed bad := isOpen_interior.isClosed_compl.preimage cf
  obtain ⟨l,hl,last⟩ := (isCompact_Icc.inter_right cb : IsCompact (Icc (-T) 0 ∩ bad)).exists_isGreatest
    ⟨-T,⟨le_rfl,by linarith⟩,far _ (by rw [abs_neg,abs_of_nonneg (by linarith : 0 ≤ T)])⟩
  obtain ⟨r,hr,first⟩ := (isCompact_Icc.inter_right cb : IsCompact (Icc 1 T ∩ bad)).exists_isLeast
    ⟨T,⟨by linarith,le_rfl⟩,far _ (abs_of_nonneg (by linarith))⟩
  have lr : l < r := lt_of_le_of_lt hl.1.2 (lt_of_lt_of_le zero_lt_one hr.1.1)
  have maps : MapsTo f (Ioo l r) (interior C) := by
    intro t ht
    by_contra miss
    by_cases left : t ≤ 0
    · exact ht.1.not_ge (last ⟨⟨hl.1.1.trans ht.1.le,left⟩,miss⟩)
    by_cases right : 1 ≤ t
    · exact ht.2.not_ge (first ⟨⟨right,ht.2.le.trans hr.1.2⟩,miss⟩)
    exact miss (inside (lineMap_mem_openSegment ℝ a b ⟨lt_of_not_ge left,lt_of_not_ge right⟩))
  have cl : MapsTo f (Icc l r) (closure C) := by
    rw [← closure_Ioo lr.ne]
    exact (maps.mono_right interior_subset).closure cf
  refine ⟨f l,⟨cl (left_mem_Icc.mpr lr.le),hl.2⟩,f r,⟨cl (right_mem_Icc.mpr lr.le),hr.2⟩,
    (AffineMap.lineMap_injective ℝ ne).ne lr.ne,?_,?_⟩
  · rw [← image_openSegment,openSegment_eq_Ioo lr]
    exact maps.image_subset
  · rw [segment_eq_image_lineMap,← image_segment,segment_eq_Icc lr.le]
    exact image_mono (Icc_subset_Icc hl.1.2 hr.1.1)

private abbrev PlaneEdge := Plane × Plane
private def edgeTraceSet (e : PlaneEdge) := segment ℝ e.1 e.2
private def edgeInterior (e : PlaneEdge) := openSegment ℝ e.1 e.2

private theorem cut_edges {C K : Set Plane} (cut : IsPolygonalCrosscut C K) :
    ∃ F : Finset PlaneEdge, (∀ e ∈ F, e.1 ≠ e.2 ∧ edgeInterior e ⊆ interior C) ∧
      ∀ x ∈ K, ∃ e ∈ F, x ∈ edgeTraceSet e := by
  classical
  obtain ⟨a,_,b,_,p,pp,ip,pin,rfl⟩ := cut
  obtain ⟨n,t,h0,h1,formula⟩ := pp.exists_ordered_vertices
  have hn : 0 < n := by
    by_contra! h
    obtain rfl : n = 0 := Nat.eq_zero_of_le_zero h
    exact zero_ne_one (h0.symm.trans ((congrArg t (show (0 : Fin (0+1)) = Fin.last 0 from rfl)).trans h1))
  let edge (i : Fin n) : PlaneEdge := (p (t i.castSucc),p (t i.succ))
  refine ⟨Finset.univ.image edge,?_,?_⟩
  · intro e he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    have order := t.strictMono (Fin.castSucc_lt_succ (i := i))
    have ne := ip.ne order.ne
    refine ⟨ne,?_⟩
    intro z hz
    obtain ⟨s,hs,rfl⟩ := (formula i).symm.subset (openSegment_subset_segment _ _ _ hz)
    have ep : p s ≠ p (t i.castSucc) ∧ p s ≠ p (t i.succ) := by
      have h := hz
      change p s ∈ openSegment ℝ (p (t i.castSucc)) (p (t i.succ)) at h
      rw [openSegment_eq_image_lineMap] at h
      obtain ⟨r,hr,er⟩ := h
      have inj := AffineMap.lineMap_injective ℝ ne
      exact ⟨fun eq => hr.1.ne' (inj (er.trans (eq.trans (AffineMap.lineMap_apply_zero ..).symm))),
        fun eq => hr.2.ne (inj (er.trans (eq.trans (AffineMap.lineMap_apply_one ..).symm)))⟩
    exact pin _ ⟨lt_of_le_of_lt bot_le (lt_of_le_of_ne hs.1 fun eq => ep.1 (congrArg p eq.symm)),
      lt_of_lt_of_le (lt_of_le_of_ne hs.2 fun eq => ep.2 (congrArg p eq)) le_top⟩
  · rintro _ ⟨s,rfl⟩
    obtain ⟨i,hi⟩ := adjacent_cover hn h0 h1 s
    exact ⟨_,Finset.mem_image_of_mem edge (Finset.mem_univ i),(formula i).subset (mem_image_of_mem _ hi)⟩

private theorem small_box {C : Set Plane} {x y : Plane} (hx : x ∈ interior C) (ne : x ≠ y) :
    ∃ D : Set Plane, IsClosed D ∧ x ∈ interior D ∧ y ∉ D ∧
      ∃ F : Finset PlaneEdge, (∀ e ∈ F, e.1 ≠ e.2 ∧ edgeInterior e ⊆ interior C) ∧
        ∀ z ∈ frontier D, ∃ e ∈ F, z ∈ edgeTraceSet e := by
  classical
  let g := Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.trans Complex.equivRealProdCLM
  let h := g.toHomeomorph
  let c := g x
  let W := interior C ∩ ({y}:Set Plane)ᶜ
  obtain ⟨r,hr,fit⟩ := Metric.isOpen_iff.mp (h.isOpenMap W (isOpen_interior.inter isClosed_singleton.isOpen_compl))
    c (mem_image_of_mem h (show x ∈ W from ⟨hx,ne⟩))
  let a := c.1-r/2
  let b := c.1+r/2
  let u := c.2-r/2
  let v := c.2+r/2
  let box := Icc a b ×ˢ Icc u v
  let D := h ⁻¹' box
  have ab : a < b := by dsimp [a,b]; linarith
  have uv : u < v := by dsimp [u,v]; linarith
  have fitD : D ⊆ W := by
    intro z hz
    have hb : h z ∈ closedBall c (r/2) := by
      change h z ∈ closedBall (c.1,c.2) (r/2)
      rwa [← closedBall_prod_same,Real.closedBall_eq_Icc,Real.closedBall_eq_Icc]
    exact (h.injective.mem_set_image).mp (fit (closedBall_subset_ball (half_lt_self hr) hb))
  let row (w : ℝ) : ℝ →ᵃ[ℝ] Plane :=
    g.symm.toLinearEquiv.toAffineEquiv.toAffineMap.comp ((AffineMap.id ℝ ℝ).prod (AffineMap.const ℝ ℝ w))
  let col (w : ℝ) : ℝ →ᵃ[ℝ] Plane :=
    g.symm.toLinearEquiv.toAffineEquiv.toAffineMap.comp ((AffineMap.const ℝ ℝ w).prod (AffineMap.id ℝ ℝ))
  let H (w : ℝ) : PlaneEdge := (row w a,row w b)
  let V (w : ℝ) : PlaneEdge := (col w u,col w v)
  have rows w : edgeTraceSet (H w) = row w '' Icc a b := by rw [← segment_eq_Icc ab.le,image_segment]; rfl
  have cols w : edgeTraceSet (V w) = col w '' Icc u v := by rw [← segment_eq_Icc uv.le,image_segment]; rfl
  have goodH w (hw : w ∈ Icc u v) : (H w).1 ≠ (H w).2 ∧ edgeInterior (H w) ⊆ interior C := by
    refine ⟨fun eq => ab.ne (congrArg Prod.fst (g.symm.injective eq)),?_⟩
    intro z hz
    obtain ⟨t,ht,rfl⟩ := (rows w).subset (openSegment_subset_segment _ _ _ hz)
    apply (fitD ?_).1
    change g (g.symm (t,w)) ∈ box
    rw [g.apply_symm_apply]; exact ⟨ht,hw⟩
  have goodV w (hw : w ∈ Icc a b) : (V w).1 ≠ (V w).2 ∧ edgeInterior (V w) ⊆ interior C := by
    refine ⟨fun eq => uv.ne (congrArg Prod.snd (g.symm.injective eq)),?_⟩
    intro z hz
    obtain ⟨t,ht,rfl⟩ := (cols w).subset (openSegment_subset_segment _ _ _ hz)
    apply (fitD ?_).1
    change g (g.symm (w,t)) ∈ box
    rw [g.apply_symm_apply]; exact ⟨hw,ht⟩
  refine ⟨D,(isClosed_Icc.prod isClosed_Icc).preimage h.continuous,?_,fun yy => (fitD yy).2 rfl,
    {H u,H v,V a,V b},?_,?_⟩
  · change x ∈ interior (h ⁻¹' (Icc a b ×ˢ Icc u v))
    rw [← h.preimage_interior,interior_prod_eq,interior_Icc,interior_Icc]
    change (a < c.1 ∧ c.1 < b) ∧ u < c.2 ∧ c.2 < v
    dsimp [a,b,u,v]; constructor <;> constructor <;> linarith
  · intro e he
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact goodH _ (left_mem_Icc.mpr uv.le)
    · exact goodH _ (right_mem_Icc.mpr uv.le)
    · exact goodV _ (left_mem_Icc.mpr ab.le)
    · exact goodV _ (right_mem_Icc.mpr ab.le)
  · intro z hz
    change z ∈ frontier (h ⁻¹' (Icc a b ×ˢ Icc u v)) at hz
    rw [← h.preimage_frontier] at hz
    change g z ∈ frontier (Icc a b ×ˢ Icc u v) at hz
    rw [frontier_prod_eq,frontier_Icc ab.le,frontier_Icc uv.le,isClosed_Icc.closure_eq,isClosed_Icc.closure_eq] at hz
    have row_hit (w) (s : (g z).2 = w) (zin : (g z).1 ∈ Icc a b) : z ∈ edgeTraceSet (H w) := by
      rw [rows]; refine ⟨_,zin,?_⟩
      change g.symm ((g z).1,w) = z
      rw [← s]; exact g.symm_apply_apply z
    have col_hit (w) (s : (g z).1 = w) (zin : (g z).2 ∈ Icc u v) : z ∈ edgeTraceSet (V w) := by
      rw [cols]; refine ⟨_,zin,?_⟩
      change g.symm (w,(g z).2) = z
      rw [← s]; exact g.symm_apply_apply z
    rcases hz with ⟨zin,lo | hi⟩ | ⟨lo | hi,zin⟩
    · exact ⟨H u,by simp,row_hit u lo zin⟩
    · exact ⟨H v,by simp,row_hit v hi zin⟩
    · exact ⟨V a,by simp,col_hit a lo zin⟩
    · exact ⟨V b,by simp,col_hit b hi zin⟩

private def SeparatesIn (C : Set Plane) (x y : Plane) (F : Finset PlaneEdge) : Prop :=
  ∃ U V : Set Plane, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧
    ∀ S ⊆ interior C, IsPreconnected S → (∀ e ∈ F, Disjoint S (edgeTraceSet e)) →
      closure S ⊆ Uᶜ ∨ closure S ⊆ Vᶜ

private theorem separate_pair {C : Set Plane} (compact : IsCompact C)
    (nonempty : (interior C).Nonempty) (rim : ↥(sphere (0:Plane) 1) ≃ₜ ↥(frontier C))
    {x y : Plane} (hx : x ∈ C) (hy : y ∈ C) (ne : x ≠ y) :
    ∃ F : Finset PlaneEdge, (∀ e ∈ F, e.1 ≠ e.2 ∧ edgeInterior e ⊆ interior C) ∧ SeparatesIn C x y F := by
  have box {z w : Plane} (hz : z ∈ interior C) (zw : z ≠ w) :
      ∃ F : Finset PlaneEdge, (∀ e ∈ F, e.1 ≠ e.2 ∧ edgeInterior e ⊆ interior C) ∧ SeparatesIn C z w F := by
    obtain ⟨D,cd,zd,wd,F,good,front⟩ := small_box hz zw
    refine ⟨F,good,interior D,Dᶜ,isOpen_interior,cd.isOpen_compl,zd,wd,?_⟩
    intro S _ conn off
    have sides : S ⊆ interior D ∪ Dᶜ := by
      intro p hp
      by_cases h : p ∈ D
      · left; by_contra hn
        obtain ⟨e,he,onEdge⟩ := front p ((mem_frontier_iff_notMem_interior h).mpr hn)
        exact disjoint_left.mp (off _ he) hp onEdge
      · exact Or.inr h
    exact (conn.subset_or_subset isOpen_interior cd.isOpen_compl (disjoint_compl_right.mono_left interior_subset) sides).symm.imp
      (fun h => closure_minimal (h.trans (compl_subset_compl.mpr interior_subset)) isOpen_interior.isClosed_compl)
      (fun h => by rw [compl_compl]; exact closure_minimal (h.trans interior_subset) cd)
  by_cases xi : x ∈ interior C
  · exact box xi ne
  by_cases yi : y ∈ interior C
  · obtain ⟨F,h,U,V,uo,vo,yy,xx,away⟩ := box yi ne.symm
    exact ⟨F,h,V,U,vo,uo,xx,yy,fun S sub conn off => (away S sub conn off).symm⟩
  obtain ⟨K,L,R,cut,lo,ro,apart,union,_,xl,yr⟩ := separate_jordan_boundary_points compact nonempty rim
    ((mem_frontier_iff_notMem_interior hx).mpr xi) ((mem_frontier_iff_notMem_interior hy).mpr yi) ne
  obtain ⟨F,valid,cover⟩ := cut_edges cut
  refine ⟨F,valid,(closure R)ᶜ,(closure L)ᶜ,isClosed_closure.isOpen_compl,isClosed_closure.isOpen_compl,xl,yr,?_⟩
  intro S sub conn off
  have sides : S ⊆ L ∪ R := by
    rw [union]; refine fun p hp => ⟨sub hp,fun h => ?_⟩
    obtain ⟨e,he,onEdge⟩ := cover _ h; exact disjoint_left.mp (off _ he) hp onEdge
  simpa only [compl_compl] using (conn.subset_or_subset lo ro apart sides).symm.imp closure_mono closure_mono

private theorem finite_mesh_edges {C : Set Plane} (compact : IsCompact C)
    (nonempty : (interior C).Nonempty) (rim : ↥(sphere (0:Plane) 1) ≃ₜ ↥(frontier C))
    {ε : ℝ} (pos : 0 < ε) : ∃ F : Finset PlaneEdge,
      (∀ e ∈ F, e.1 ≠ e.2 ∧ edgeInterior e ⊆ interior C) ∧
      ∀ S ⊆ interior C, IsPreconnected S → (∀ e ∈ F, Disjoint S (edgeTraceSet e)) → diam (closure S) < ε := by
  classical
  let D := (C ×ˢ C) ∩ {p : Plane × Plane | ε/2 ≤ dist p.1 p.2}
  have kd : IsCompact D := (compact.prod compact).inter_right (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
  have diff (z : D) : z.val.1 ≠ z.val.2 := fun eq => by
    have le := z.property.2; change ε/2 ≤ dist z.val.1 z.val.2 at le; rw [eq,dist_self] at le; linarith
  choose F good U V ou ov xx yy apart using fun z : D =>
    separate_pair compact nonempty rim z.property.1.1 z.property.1.2 (diff z)
  obtain ⟨T,hit⟩ := kd.elim_finite_subcover (fun z => U z ×ˢ V z) (fun z => (ou z).prod (ov z))
    (fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,xx _,yy _⟩)
  refine ⟨T.biUnion F,?_,?_⟩
  · intro e he; obtain ⟨z,_,he⟩ := Finset.mem_biUnion.mp he; exact good z e he
  · intro S sub conn off
    have closedSub : closure S ⊆ C := closure_minimal (sub.trans interior_subset) compact.isClosed
    apply lt_of_le_of_lt (diam_le_of_forall_dist_le (by positivity : 0 ≤ ε/2) ?_) (half_lt_self pos)
    intro x hx y hy
    by_contra! far
    obtain ⟨z,hz⟩ := mem_iUnion.mp (hit (show (x,y) ∈ D from ⟨⟨closedSub hx,closedSub hy⟩,far.le⟩))
    obtain ⟨zt,hU,hV⟩ := mem_iUnion.mp hz
    exact (apart z S sub conn (fun e he => off e (Finset.mem_biUnion.mpr ⟨z,zt,he⟩))).elim
      (fun h => h hx hU) (fun h => h hy hV)

private noncomputable def edgeLine (e : PlaneEdge) := affineSpan ℝ ({e.1,e.2} : Set Plane)

private theorem trace_in_line (e : PlaneEdge) : edgeTraceSet e ⊆ (edgeLine e : Set Plane) := by
  change segment ℝ e.1 e.2 ⊆ _
  rw [segment_eq_image_lineMap]
  rintro _ ⟨r,_,rfl⟩; exact AffineMap.lineMap_mem_affineSpan_pair r _ _

/-- Subdivide each edge at crossings of the other supporting lines. Open
elementary edges cannot straddle any later cutting line. -/
private theorem arrange_edge (e : PlaneEdge) (ne : e.1 ≠ e.2) (lines : Finset PlaneEdge) :
    ∃ G : Finset PlaneEdge, (∀ g ∈ G, g.1 ≠ g.2 ∧ edgeLine g = edgeLine e ∧
      edgeInterior g ⊆ edgeInterior e ∧ ∀ k ∈ lines, edgeLine g = edgeLine k ∨ Disjoint (edgeInterior g) (edgeLine k : Set Plane)) ∧
      ∀ x ∈ edgeTraceSet e, ∃ g ∈ G, x ∈ edgeTraceSet g := by
  classical
  let f := AffineMap.lineMap e.1 e.2 (k := ℝ)
  have inj : Injective f := AffineMap.lineMap_injective ℝ ne
  let cuts (k : PlaneEdge) := {t : unitInterval | edgeLine e ≠ edgeLine k ∧ f t.val ∈ edgeLine k}
  have finite l (_hl : l ∈ lines) : (cuts l).Finite := by
    apply Set.Subsingleton.finite
    intro s hs t ht
    by_contra diff
    have st : f s.val ≠ f t.val := inj.ne (fun h => diff (Subtype.ext h))
    have eq1 := affineSpan_pair_eq_of_mem_of_mem_of_ne (AffineMap.lineMap_mem_affineSpan_pair s.val e.1 e.2)
      (AffineMap.lineMap_mem_affineSpan_pair t.val e.1 e.2) st
    have eq2 := affineSpan_pair_eq_of_mem_of_mem_of_ne (show f s.val ∈ edgeLine l from hs.2)
      (show f t.val ∈ edgeLine l from ht.2) st
    exact hs.1 (eq1.symm.trans eq2)
  let B := (lines.finite_toSet.biUnion finite).toFinset
  let S := insert 0 (insert 1 B)
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr (show S.Nonempty from ⟨0,by simp [S]⟩))
  let t := S.orderEmbOfFin hn
  have hits : range t = S := S.range_orderEmbOfFin hn
  obtain ⟨j,hj⟩ := hits.symm.subset (show (0:unitInterval) ∈ S by simp [S])
  obtain ⟨k,hk⟩ := hits.symm.subset (show (1:unitInterval) ∈ S by simp [S])
  have t0 := le_antisymm ((t.monotone (Fin.zero_le j)).trans_eq hj) (show 0 ≤ t 0 from bot_le)
  have t1 := le_antisymm (show t (Fin.last n) ≤ 1 from le_top) (hk ▸ t.monotone (Fin.le_last k))
  have nn : 0 < n := by
    by_contra! neg
    obtain rfl : n = 0 := Nat.eq_zero_of_le_zero neg
    exact zero_ne_one (t0.symm.trans t1)
  let part (i : Fin n) : PlaneEdge := (f (t i.castSucc).val,f (t i.succ).val)
  have order (i : Fin n) : (t i.castSucc).val < (t i.succ).val := t.strictMono (Fin.castSucc_lt_succ (i := i))
  have inner i : edgeInterior (part i) = f '' Ioo (t i.castSucc).val (t i.succ).val := by
    rw [← openSegment_eq_Ioo (order i),image_openSegment]; rfl
  refine ⟨Finset.univ.image part,?_,?_⟩
  · intro g hg; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hg
    have different := inj.ne (order i).ne
    have same : edgeLine (part i) = edgeLine e := affineSpan_pair_eq_of_mem_of_mem_of_ne
      (AffineMap.lineMap_mem_affineSpan_pair _ _ _) (AffineMap.lineMap_mem_affineSpan_pair _ _ _) different
    refine ⟨different,same,?_,?_⟩
    · rw [inner]; rintro _ ⟨s,hs,rfl⟩
      exact lineMap_mem_openSegment ℝ _ _ ⟨(t i.castSucc).2.1.trans_lt hs.1,hs.2.trans_le (t i.succ).2.2⟩
    · intro l hl
      by_cases eq : edgeLine e = edgeLine l
      · exact Or.inl (same.trans eq)
      right; rw [inner]; apply disjoint_left.mpr
      rintro _ ⟨s,hs,rfl⟩ sl
      let w : unitInterval := ⟨s,(t i.castSucc).2.1.trans hs.1.le,hs.2.le.trans (t i.succ).2.2⟩
      have bw : w ∈ B := by
        apply (Set.Finite.mem_toFinset _).mpr
        exact mem_iUnion₂.mpr ⟨l,hl,⟨eq,sl⟩⟩
      obtain ⟨j,jw⟩ := hits.symm.subset (show w ∈ S by simp [S,bw])
      have less : i.castSucc < j := t.lt_iff_lt.mp (jw ▸ (show t i.castSucc < w from hs.1))
      have more : j < i.succ := t.lt_iff_lt.mp (jw ▸ (show w < t i.succ from hs.2))
      change i.val < j.val at less; change j.val < i.val+1 at more; omega
  · intro x hx
    change x ∈ segment ℝ e.1 e.2 at hx
    rw [segment_eq_image_lineMap] at hx
    obtain ⟨s,hs,rfl⟩ := hx
    obtain ⟨i,hi⟩ := adjacent_cover nn t0 t1 (⟨s,hs⟩ : unitInterval)
    refine ⟨part i,Finset.mem_image_of_mem part (Finset.mem_univ _),?_⟩
    change f s ∈ segment ℝ (f _) (f _)
    rw [← image_segment,segment_eq_Icc (order i).le]; exact mem_image_of_mem _ hi

private theorem jordan_interior {C : Set Plane} (compact : IsCompact C) (nonempty : (interior C).Nonempty)
    (param : ↥(sphere (0:Plane) 1) ≃ₜ ↥(frontier C)) :
    IsPreconnected (interior C) ∧ closure (interior C) = C := by
  let e := complexPlaneCircle.trans param
  let f (z : Circle) := (e z).val
  obtain ⟨a,b,A,B,ia,ib,ends,cover⟩ := circle_halves f (continuous_subtype_val.comp e.continuous)
    (Subtype.val_injective.comp e.injective)
  have full : range f = frontier C := Subset.antisymm (by rintro _ ⟨z,rfl⟩; exact (e z).property)
    (fun z h => ⟨e.symm ⟨z,h⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩)
  have cell := cell_of_arc_rim compact nonempty A B ia ib (full.symm.trans cover) ends
  exact ⟨cell.inside,(closure_minimal interior_subset compact.isClosed).antisymm cell.regular⟩

/-- Boundary arcs retained on the two sides of an oriented crosscut. -/
def RimOfCut (C L R : Set Plane) {a b : Plane} (p : Path a b) : Prop :=
  ∃ A B : Path a b, Injective A ∧ Injective B ∧ frontier C = range A ∪ range B ∧
    range A ∩ range B ⊆ {a,b} ∧ frontier L = range p ∪ range A ∧ frontier R = range p ∪ range B

/-- A finite binary subdivision by straight crosscuts. The leaves satisfy
`P`. Each split records the closed children, their common chord and their
open interiors; the boundary parametrizations are retained at every node. -/
inductive JordanCutTree (P : Set Plane → Prop) : Set Plane → Prop where
  | leaf {C} (compact : IsCompact C) (nonempty : (interior C).Nonempty)
      (rim : Nonempty (↥(sphere (0:Plane) 1) ≃ₜ ↥(frontier C))) (ok : P C) : JordanCutTree P C
  | cut {C L R : Set Plane} {a b : Plane}
      (rim : Nonempty (↥(sphere (0:Plane) 1) ≃ₜ ↥(frontier C))) (ha : a ∈ frontier C) (hb : b ∈ frontier C)
      (ne : a ≠ b) (proper : openSegment ℝ a b ⊆ interior C)
      (cover : L ∪ R = C) (meet : L ∩ R = segment ℝ a b)
      (apart : Disjoint (interior L) (interior R))
      (parts : interior L ∪ interior R = interior C \ segment ℝ a b)
      (sides : RimOfCut C L R (Path.segment a b))
      (left : JordanCutTree P L) (right : JordanCutTree P R) : JordanCutTree P C

theorem JordanCutTree.bind {P Q : Set Plane → Prop} {C : Set Plane} (t : JordanCutTree P C)
    (next : ∀ D ⊆ C, IsCompact D → (interior D).Nonempty →
      Nonempty (↥(sphere (0:Plane) 1) ≃ₜ ↥(frontier D)) → P D → JordanCutTree Q D) : JordanCutTree Q C := by
  induction t with
  | leaf h n r p => exact next _ Subset.rfl h n r p
  | cut r a b ne proper cover meet apart parts sides _ _ il ir =>
    exact .cut r a b ne proper cover meet apart parts sides
      (il fun D sub => next D (sub.trans (cover ▸ subset_union_left)))
      (ir fun D sub => next D (sub.trans (cover ▸ subset_union_right)))

private theorem arc_children {C : Set Plane} (compact : IsCompact C)
    {u v : Plane}
    (p : Path u v) (ip : Injective p)
    (pin : ∀ t ∈ Ioo (0:unitInterval) 1, p t ∈ interior C)
    (A B : Path u v) (ia : Injective A) (ib : Injective B)
    (edge : frontier C = range A ∪ range B) (ends : range A ∩ range B ⊆ {u,v}) :
    ∃ D E : Set Plane,
      (IsCompact D ∧ (interior D).Nonempty ∧ Nonempty (↥(sphere (0:Plane) 1) ≃ₜ ↥(frontier D))) ∧
      (IsCompact E ∧ (interior E).Nonempty ∧ Nonempty (↥(sphere (0:Plane) 1) ≃ₜ ↥(frontier E))) ∧
      D ∪ E = C ∧ D ∩ E = range p ∧ Disjoint (interior D) (interior E) ∧
      interior D ∪ interior E = interior C \ range p ∧
        frontier D = range p ∪ range A ∧ frontier E = range p ∪ range B := by
  obtain ⟨L,R,lo,ro,lp,rp,dis,union,lf,rf,cu,ci⟩ := split_jordan_region compact A B p ia ib ip edge ends pin
  have regular {U V : Set Plane} (uo : IsOpen U) (vo : IsOpen V) (apart : Disjoint U V)
      (both : U ∪ V = interior C \ range p) (covers : closure U ∪ closure V = C)
      (meets : closure U ∩ closure V = range p) : interior (closure U) = U := by
    refine Subset.antisymm ?_ (uo.subset_interior_iff.mpr subset_closure)
    intro z h
    have inC := interior_mono (show closure U ⊆ C from covers ▸ subset_union_left) h
    have avoid := (apart.closure_left vo).mono_left (interior_subset : interior (closure U) ⊆ closure U)
    have zV := disjoint_left.mp (avoid.closure_right isOpen_interior) h
    have off : z ∉ range p := fun k => zV (meets.symm.subset k).2
    exact (both.symm.subset ⟨inC,off⟩).resolve_right (fun v => zV (subset_closure v))
  have rl := regular lo ro dis union cu ci
  have rr := regular ro lo dis.symm ((union_comm R L).trans union) ((union_comm _ _).trans cu) ((inter_comm _ _).trans ci)
  have child {W : Set Plane} (q : Path u v) (iq : Injective q) (qe : range q ⊆ frontier C)
      (op : IsOpen W) (wp : IsPathConnected W) (sub : closure W ⊆ C) (reg : interior (closure W) = W)
      (fr : frontier W = range p ∪ range q) :
      IsCompact (closure W) ∧ (interior (closure W)).Nonempty ∧ Nonempty (↥(sphere (0:Plane) 1) ≃ₜ ↥(frontier (closure W))) := by
    have front : frontier (closure W) = range p ∪ range q := by
      rw [frontier,closure_closure,reg,← op.frontier_eq,fr]
    obtain ⟨inject,trace⟩ := two_arc_loop p q ip iq (crosscut_contacts p pin qe)
    obtain ⟨_,t,sur,it⟩ := unit_circle_traversal
    obtain ⟨d,_⟩ := identify_loop_boundary t sur it (p.trans q.symm) inject
    exact ⟨compact.of_isClosed_subset isClosed_closure sub,by rw [reg]; exact wp.nonempty,
      ⟨d.trans (Homeomorph.setCongr (trace.trans front.symm))⟩⟩
  refine ⟨closure L,closure R,child A ia (edge ▸ subset_union_left) lo lp (cu ▸ subset_union_left) rl lf,
    child B ib (edge ▸ subset_union_right) ro rp (cu ▸ subset_union_right) rr rf,cu,ci,by rwa [rl,rr],by rwa [rl,rr],?_,?_⟩
  · rw [frontier,closure_closure,rl,← lo.frontier_eq,lf]
  · rw [frontier,closure_closure,rr,← ro.frontier_eq,rf]

private theorem straight_children {C : Set Plane} (compact : IsCompact C)
    (rim : ↥(sphere (0:Plane) 1) ≃ₜ ↥(frontier C)) {u v : Plane} (hu : u ∈ frontier C) (hv : v ∈ frontier C)
    (ne : u ≠ v) (inside : openSegment ℝ u v ⊆ interior C) :
    ∃ D E : Set Plane,
      (IsCompact D ∧ (interior D).Nonempty ∧ Nonempty (↥(sphere (0:Plane) 1) ≃ₜ ↥(frontier D))) ∧
      (IsCompact E ∧ (interior E).Nonempty ∧ Nonempty (↥(sphere (0:Plane) 1) ≃ₜ ↥(frontier E))) ∧
      D ∪ E = C ∧ D ∩ E = segment ℝ u v ∧ Disjoint (interior D) (interior E) ∧
      interior D ∪ interior E = interior C \ segment ℝ u v ∧ RimOfCut C D E (Path.segment u v) := by
  let p := Path.segment u v
  obtain ⟨A,B,ia,ib,edge,ends,_⟩ := boundary_arcs_between rim hu hv ne
  obtain ⟨L,R,cl,cr,cover,meet,dis,parts,lf,rf⟩ := arc_children compact p (segment_inj ne)
    (fun t ht => inside (lineMap_mem_openSegment ℝ u v (show t.val ∈ Ioo 0 1 from ht))) A B ia ib edge ends
  exact ⟨L,R,cl,cr,cover,meet.trans (Path.range_segment u v),dis,by simpa only [p,Path.range_segment] using parts,
    A,B,ia,ib,edge,ends,lf,rf⟩

/-- An open interval lying on a cutting line and missing the two ends of
the chord either misses the chord altogether or lies entirely on it. -/
private theorem collinear_chord {g k : PlaneEdge} (same : edgeLine g = edgeLine k) (ne : k.1 ≠ k.2)
    (left : k.1 ∉ edgeInterior g) (right : k.2 ∉ edgeInterior g) :
    Disjoint (edgeInterior g) (edgeTraceSet k) ∨ edgeInterior g ⊆ edgeTraceSet k := by
  let f := AffineMap.lineMap k.1 k.2 (k := ℝ)
  have inj : Injective f := AffineMap.lineMap_injective ℝ ne
  obtain ⟨a,ha⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (show g.1 ∈ edgeLine k by rw [← same]; exact left_mem_affineSpan_pair ..)
  obtain ⟨b,hb⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (show g.2 ∈ edgeLine k by rw [← same]; exact right_mem_affineSpan_pair ..)
  let interval := openSegment ℝ a b
  have eq : edgeInterior g = f '' interval := by rw [show interval = openSegment ℝ a b from rfl,image_openSegment]; change _ = openSegment ℝ (f a) (f b); rw [ha,hb]; rfl
  have tk : edgeTraceSet k = f '' Icc 0 1 := segment_eq_image_lineMap ..
  have zero : (0:ℝ) ∉ interval := fun h => left (eq.symm.subset ⟨0,h,AffineMap.lineMap_apply_zero ..⟩)
  have one : (1:ℝ) ∉ interval := fun h => right (eq.symm.subset ⟨1,h,AffineMap.lineMap_apply_one ..⟩)
  by_cases apart : Disjoint (edgeInterior g) (edgeTraceSet k)
  · exact Or.inl apart
  obtain ⟨z,hg,hk⟩ := not_disjoint_iff_nonempty_inter.mp apart
  obtain ⟨t,ti,ht⟩ := eq.subset hg
  obtain ⟨s,hs,hs'⟩ := tk.subset hk
  have bounds : t ∈ Icc (0:ℝ) 1 := (inj (ht.trans hs'.symm)) ▸ hs
  have conn : IsPreconnected interval := (convex_openSegment (𝕜 := ℝ) a b).isPreconnected
  right; rw [eq,tk]; apply image_mono
  intro x hx
  have positive := conn.lt_of_ne (x := x) (f := id) (b := 0) continuous_id.continuousOn (fun x hx h => zero (h ▸ hx))
    (show ∃ x ∈ interval, (0:ℝ) < id x from ⟨t,ti,lt_of_le_of_ne bounds.1 (fun h => zero (h ▸ ti))⟩)
  have below := conn.gt_of_ne (x := x) (f := id) (b := 1) continuous_id.continuousOn (fun x hx h => one (h ▸ hx))
    (show ∃ x ∈ interval, id x < (1:ℝ) from ⟨t,ti,lt_of_le_of_ne bounds.2 (fun h => one (h ▸ ti))⟩)
  exact ⟨(positive hx).le,(below hx).le⟩

private theorem cut_arranged_edges (F : Finset PlaneEdge) (ne : ∀ e ∈ F, e.1 ≠ e.2)
    (compatible : ∀ e ∈ F, ∀ g ∈ F, edgeLine g = edgeLine e ∨ Disjoint (edgeInterior g) (edgeLine e : Set Plane))
    {C : Set Plane} (compact : IsCompact C) (nonempty : (interior C).Nonempty)
    (rim : ↥(sphere (0:Plane) 1) ≃ₜ ↥(frontier C))
    (position : ∀ e ∈ F, edgeInterior e ⊆ interior C ∨ Disjoint (edgeInterior e) (interior C)) :
    JordanCutTree (fun D => ∀ e ∈ F, Disjoint (edgeInterior e) (interior D)) C := by
  classical
  induction F using Finset.induction_on generalizing C with
  | empty => exact .leaf compact nonempty ⟨rim⟩ (by simp)
  | @insert e F _ ih =>
    have ins : e ∈ insert e F := Finset.mem_insert_self ..
    have keep {g : PlaneEdge} (hg : g ∈ F) : g ∈ insert e F := Finset.mem_insert_of_mem hg
    have recur := fun {D : Set Plane} (cd : IsCompact D) (nd : (interior D).Nonempty)
      (rd : ↥(sphere (0:Plane) 1) ≃ₜ ↥(frontier D))
      (pos : ∀ g ∈ F, edgeInterior g ⊆ interior D ∨ Disjoint (edgeInterior g) (interior D))
      (gone : Disjoint (edgeInterior e) (interior D)) => by
        have tr := ih (fun g hg => ne g (keep hg))
          (fun g hg j hj => compatible g (keep hg) j (keep hj)) cd nd rd pos
        apply tr.bind (Q := fun T => ∀ g ∈ insert e F, Disjoint (edgeInterior g) (interior T))
        intro T sub tc tn rt prev
        refine .leaf tc tn rt ?_
        intro g hg
        rcases Finset.mem_insert.mp hg with rfl | hg
        · exact gone.mono_right (interior_mono sub)
        · exact prev g hg
    rcases position e ins with inside | gone
    · obtain ⟨a,ha,b,hb,diff,proper,captures⟩ := extend_segment_to_crosscut compact (ne e ins) inside
      let k : PlaneEdge := (a,b)
      have span : edgeLine e = edgeLine k := affineSpan_pair_eq_of_mem_of_mem_of_ne
        (trace_in_line k (captures (left_mem_segment ..))) (trace_in_line k (captures (right_mem_segment ..))) (ne e ins)
      obtain ⟨L,R,⟨cl,nl,⟨rl⟩⟩,⟨cr,nr,⟨rr⟩⟩,cover,meet,apart,parts,sides⟩ :=
        straight_children compact rim ha hb diff proper
      have leL : interior L ⊆ interior C := interior_mono (cover ▸ subset_union_left)
      have leR : interior R ⊆ interior C := interior_mono (cover ▸ subset_union_right)
      have outL : Disjoint (edgeTraceSet k) (interior L) := disjoint_left.mpr fun z hz zl => (parts.subset (Or.inl zl)).2 hz
      have outR : Disjoint (edgeTraceSet k) (interior R) := disjoint_left.mpr fun z hz zr => (parts.subset (Or.inr zr)).2 hz
      have locate (g) (hg : g ∈ F) :
          (edgeInterior g ⊆ interior L ∨ Disjoint (edgeInterior g) (interior L)) ∧
          (edgeInterior g ⊆ interior R ∨ Disjoint (edgeInterior g) (interior R)) := by
        rcases position g (keep hg) with gc | off
        · have dich : Disjoint (edgeInterior g) (edgeTraceSet k) ∨ edgeInterior g ⊆ edgeTraceSet k := by
            rcases compatible e ins g (keep hg) with eq | dis
            · exact collinear_chord (eq.trans span) diff (fun h => ha.2 (gc h)) (fun h => hb.2 (gc h))
            · exact Or.inl (dis.mono_right (fun z hz => span.symm ▸ trace_in_line k hz))
          rcases dich with dis | caught
          · have all : edgeInterior g ⊆ interior L ∪ interior R := fun z hz =>
              parts.symm.subset ⟨gc hz,disjoint_left.mp dis hz⟩
            rcases (convex_openSegment (𝕜 := ℝ) g.1 g.2).isPreconnected.subset_or_subset isOpen_interior isOpen_interior apart all with h | h
            · exact ⟨Or.inl h,Or.inr (apart.mono_left h)⟩
            · exact ⟨Or.inr (apart.symm.mono_left h),Or.inl h⟩
          · exact ⟨Or.inr (outL.mono_left caught),Or.inr (outR.mono_left caught)⟩
        · exact ⟨Or.inr (off.mono_right leL),Or.inr (off.mono_right leR)⟩
      have caught : edgeInterior e ⊆ edgeTraceSet k := (openSegment_subset_segment ℝ e.1 e.2).trans captures
      exact .cut ⟨rim⟩ ha hb diff proper cover meet apart parts sides
        (recur cl nl rl (fun g hg => (locate g hg).1) (outL.mono_left caught))
        (recur cr nr rr (fun g hg => (locate g hg).2) (outR.mono_left caught))
    · exact recur compact nonempty rim (fun g hg => position g (keep hg)) gone

/-- Every compact Jordan region admits a finite binary subdivision by
straight crosscuts with all closed leaves of diameter less than `ε`. -/
theorem jordan_region_finite_small_subdivision {C : Set Plane} (compact : IsCompact C)
    (nonempty : (interior C).Nonempty) (rim : ↥(sphere (0:Plane) 1) ≃ₜ ↥(frontier C))
    {ε : ℝ} (pos : 0 < ε) : JordanCutTree (fun D => diam D < ε) C := by
  classical
  obtain ⟨F,valid,mesh⟩ := finite_mesh_edges compact nonempty rim pos
  choose P good covers using fun e : F => arrange_edge e.val (valid _ e.property).1 F
  let G := Finset.univ.biUnion P
  have parent {g} (hg : g ∈ G) : ∃ e : F, g ∈ P e := by
    obtain ⟨e,_,hm⟩ := Finset.mem_biUnion.mp hg; exact ⟨e,hm⟩
  have tree := cut_arranged_edges G (fun g hg => by
    obtain ⟨e,he⟩ := parent hg; exact (good e g he).1) (fun e he g hg => by
      obtain ⟨u,hu⟩ := parent he; obtain ⟨v,hv⟩ := parent hg
      rw [(good u e hu).2.1]
      exact (good v g hv).2.2.2 u.val u.property)
    compact nonempty rim (fun g hg => by
      obtain ⟨e,he⟩ := parent hg; exact Or.inl ((good e g he).2.2.1.trans (valid _ e.property).2))
  apply tree.bind
  intro D sub cd nd rd off
  obtain ⟨pc,reg⟩ := jordan_interior cd nd rd.some
  refine .leaf cd nd rd ?_
  rw [← reg]
  apply mesh _ (interior_mono sub) pc
  intro e he
  apply disjoint_left.mpr
  intro x hx onEdge
  obtain ⟨g,hg,inG⟩ := covers (⟨e,he⟩ : F) x onEdge
  have gone := (off g (Finset.mem_biUnion.mpr ⟨⟨e,he⟩,Finset.mem_univ _,hg⟩)).closure_left isOpen_interior
  rw [show closure (edgeInterior g) = edgeTraceSet g from closure_openSegment ..] at gone
  exact disjoint_left.mp gone inG hx

/-- The closed leaves form a finite cover with pairwise disjoint interiors. -/
theorem JordanCutTree.finite_cover {C : Set Plane} {P : Set Plane → Prop}
    (tree : JordanCutTree P C) :
    ∃ F : Finset (Set Plane), (∀ D ∈ F, D ⊆ C ∧ IsCompact D ∧ (interior D).Nonempty ∧
        Nonempty (↥(sphere (0:Plane) 1) ≃ₜ ↥(frontier D)) ∧ P D) ∧
      (∀ z ∈ C, ∃ D ∈ F, z ∈ D) ∧
      ∀ D ∈ F, ∀ E ∈ F, D ≠ E → Disjoint (interior D) (interior E) := by
  classical
  induction tree with
  | leaf c n r ok =>
    refine ⟨{_},?_,fun z hz => ⟨_,Finset.mem_singleton_self _,hz⟩,?_⟩
    · intro D hd; obtain rfl := Finset.mem_singleton.mp hd; exact ⟨Subset.rfl,c,n,r,ok⟩
    · intro D hd E he ne; exact (ne ((Finset.mem_singleton.mp hd).trans (Finset.mem_singleton.mp he).symm)).elim
  | cut _ _ _ _ _ cover _ apart _ _ _ _ iL iR =>
    obtain ⟨A,a,ca,da⟩ := iL
    obtain ⟨B,b,cb,db⟩ := iR
    refine ⟨A ∪ B,?_,?_,?_⟩
    · intro D hd
      rcases Finset.mem_union.mp hd with h | h
      · exact ⟨(a _ h).1.trans (cover ▸ subset_union_left),(a _ h).2⟩
      · exact ⟨(b _ h).1.trans (cover ▸ subset_union_right),(b _ h).2⟩
    · intro z hz; rcases cover.symm.subset hz with hl | hr
      · obtain ⟨D,hd,inD⟩ := ca _ hl; exact ⟨D,Finset.mem_union_left _ hd,inD⟩
      · obtain ⟨D,hd,inD⟩ := cb _ hr; exact ⟨D,Finset.mem_union_right _ hd,inD⟩
    · intro D hd E he ne
      rcases Finset.mem_union.mp hd with ad | bd <;> rcases Finset.mem_union.mp he with ae | be
      · exact da _ ad _ ae ne
      · exact apart.mono (interior_mono (a _ ad).1) (interior_mono (b _ be).1)
      · exact apart.symm.mono (interior_mono (b _ bd).1) (interior_mono (a _ ae).1)
      · exact db _ bd _ be ne

private theorem small_cell_at {C : Set Plane} (compact : IsCompact C) (nonempty : (interior C).Nonempty)
    (rim : ↥(sphere (0:Plane) 1) ≃ₜ ↥(frontier C)) {z : Plane} (hz : z ∈ C) {ε : ℝ} (pos : 0 < ε) :
    ∃ D ⊆ C, z ∈ D ∧ IsCompact D ∧ (interior D).Nonempty ∧
      Nonempty (↥(sphere (0:Plane) 1) ≃ₜ ↥(frontier D)) ∧ D ⊆ ball z ε := by
  obtain ⟨F,good,cover,_⟩ := (jordan_region_finite_small_subdivision compact nonempty rim pos).finite_cover
  obtain ⟨D,hd,zd⟩ := cover z hz
  obtain ⟨sub,cd,nd,rd,small⟩ := good D hd
  exact ⟨D,sub,zd,cd,nd,rd,fun w hw => mem_ball.mpr ((dist_le_diam_of_mem cd.isBounded hw zd).trans_lt small)⟩

open Filter
open scoped Topology

private theorem chain_arc {z : Plane} {P : ℕ → unitInterval → Plane} (cont : ∀ n, Continuous (P n))
    (join : ∀ n, P n 1 = P (n+1) 0) (simple : ∀ n, Injective (P n))
    (avoid : ∀ n t, P n t ≠ z)
    (apart : ∀ i j, i < j → ∀ s : unitInterval, s < 1 → ∀ t, P i s ≠ P j t)
    (small : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t, dist (P n t) z < ε) :
    ∃ p : Path (P 0 0) z, Injective p ∧ ∀ t : unitInterval, t < 1 → ∃ n s, p t = P n s := by
  classical
  let k (n : ℕ) : unitInterval := ⟨1-(1/2:ℝ)^n,by constructor
                                                  · exact sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
                                                  · exact sub_le_self _ (by positivity)⟩
  have inc : StrictMono k := strictMono_nat_of_lt_succ (fun n => by
    change 1-(1/2:ℝ)^n < 1-(1/2:ℝ)^(n+1)
    rw [pow_succ]; linarith [show (0:ℝ) < (1/2:ℝ)^n by positivity])
  have k0 : k 0 = 0 := Subtype.ext (by norm_num [k])
  have k1 n : k n < 1 := by change 1-(1/2:ℝ)^n < 1; linarith [show (0:ℝ) < (1/2:ℝ)^n by positivity]
  have find (t : unitInterval) (ht : t < 1) : ∃ n, k n ≤ t ∧ t < k (n+1) := by
    have lim : Tendsto (fun n : ℕ => (k n).val) atTop (𝓝 1) := by
      simpa only [k,sub_zero] using tendsto_const_nhds.sub
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num : (1/2:ℝ)<1))
    obtain ⟨m,hm⟩ := ((tendsto_order.mp lim).1 t.val ht).exists
    have ex : ∃ m, t < k m := ⟨m,hm⟩
    generalize hn : Nat.find ex = n
    have spec := Nat.find_spec ex
    cases n with
    | zero => rw [hn,k0] at spec; exact (not_lt_of_ge bot_le spec).elim
    | succ n =>
      refine ⟨n,le_of_not_gt (fun h => ?_),hn ▸ spec⟩
      have hle := Nat.find_min' ex h
      omega
  let atTime (n : ℕ) (t : unitInterval) := Set.projIcc 0 1 zero_le_one
    ((t.val-(k n).val)/((k (n+1)).val-(k n).val))
  have ct n : Continuous (atTime n) := continuous_projIcc.comp ((continuous_subtype_val.sub continuous_const).div_const _)
  have step n : 0 < (k (n+1)).val-(k n).val := sub_pos.mpr (inc (Nat.lt_succ_self n))
  have val {n t} (ht : t ∈ Icc (k n) (k (n+1))) :
      (atTime n t).val = (t.val-(k n).val)/((k (n+1)).val-(k n).val) := by
    apply congrArg Subtype.val (Set.projIcc_of_mem _ ?_)
    exact ⟨div_nonneg (sub_nonneg.mpr ht.1) (step n).le,
      (div_le_one (step n)).mpr (sub_le_sub_right (show t.val ≤ _ from ht.2) _)⟩
  have start n : atTime n (k n) = 0 := Subtype.ext (by rw [val ⟨le_rfl,(inc (Nat.lt_succ_self n)).le⟩]; simp)
  have finish n : atTime n (k (n+1)) = 1 := Subtype.ext (by rw [val ⟨(inc (Nat.lt_succ_self n)).le,le_rfl⟩]; exact div_self (step n).ne')
  let F (t : unitInterval) := if h : t < 1 then
    P (Classical.choose (find t h)) (atTime (Classical.choose (find t h)) t) else z
  have eval {t n} (ht : k n ≤ t) (ht' : t < k (n+1)) : F t = P n (atTime n t) := by
    have lt1 := ht'.trans (k1 _)
    have h := Classical.choose_spec (find t lt1)
    have le := inc.lt_iff_lt.mp (h.1.trans_lt ht')
    have ge := inc.lt_iff_lt.mp (ht.trans_lt h.2)
    have eq : Classical.choose (find t lt1) = n := by omega
    unfold F
    rw [dif_pos lt1]
    exact congrArg (fun j => P j (atTime j t)) eq
  have full {n t} (ht : t ∈ Icc (k n) (k (n+1))) : F t = P n (atTime n t) := by
    rcases ht.2.lt_or_eq with lt | rfl
    · exact eval ht.1 lt
    rw [eval le_rfl (inc (Nat.lt_succ_self _)),start,finish,join]
  have partialCont n : ContinuousOn F (Iic (k n)) := by
    induction n with
    | zero => rw [k0,show Iic (0:unitInterval) = {0} from Iic_bot]; exact continuousOn_singleton F 0
    | succ n ih =>
      have cover : Iic (k n) ∪ Icc (k n) (k (n+1)) = Iic (k (n+1)) := by
        ext t; exact ⟨fun h => h.elim (fun le => le.trans (inc (Nat.lt_succ_self n)).le) And.right,
          fun h => (le_total t (k n)).imp_right (fun ge => ⟨ge,h⟩)⟩
      rw [← cover]
      exact ih.union_of_isClosed (((cont n).comp (ct n)).continuousOn.congr fun _ h => full h) isClosed_Iic isClosed_Icc
  have last : F 1 = z := dif_neg (lt_irrefl _)
  have cF : Continuous F := continuous_iff_continuousAt.mpr (fun t => by
    rcases (show t ≤ 1 from le_top).lt_or_eq with lt | rfl
    · obtain ⟨n,_,later⟩ := find t lt
      exact (partialCont _).continuousAt (Iic_mem_nhds later)
    · apply Metric.continuousAt_iff.mpr
      intro ε pos
      obtain ⟨N,bound⟩ := small ε pos
      refine ⟨1-(k N).val,sub_pos.mpr (k1 N),?_⟩
      intro s hs
      rw [last]
      rcases (show s ≤ 1 from le_top).lt_or_eq with s1 | rfl
      · obtain ⟨n,hn,hn'⟩ := find s s1
        have sn : k N < s := by
          change |s.val-1| < 1-(k N).val at hs
          rw [abs_of_nonpos (sub_nonpos.mpr s.2.2)] at hs
          change (k N).val < s.val; linarith
        have cmp := inc.lt_iff_lt.mp (sn.trans hn')
        rw [eval hn hn']; exact bound n (by omega) _
      · simpa only [last,dist_self] using pos)
  have first : F 0 = P 0 0 := (congrArg F k0).symm.trans ((eval le_rfl (inc (Nat.lt_succ_self 0))).trans (congrArg (P 0) (start 0)))
  refine ⟨⟨⟨F,cF⟩,first,last⟩,?_,?_⟩
  · intro s t h
    change F s = F t at h
    by_cases s1 : s < 1
    · obtain ⟨i,hi,hi'⟩ := find s s1
      rw [eval hi hi'] at h
      by_cases t1 : t < 1
      · obtain ⟨j,hj,hj'⟩ := find t t1
        rw [eval hj hj'] at h
        have below {m v} (lo : k m ≤ v) (up : v < k (m+1)) : atTime m v < 1 := by
          change (atTime m v).val < 1
          rw [val ⟨lo,up.le⟩]; exact (div_lt_one (step m)).mpr (sub_lt_sub_right (show v.val < _ from up) _)
        rcases lt_trichotomy i j with ij | rfl | ji
        · exact (apart _ _ ij _ (below hi hi') _ h).elim
        · have eq := congrArg Subtype.val (simple i h)
          rw [val ⟨hi,hi'.le⟩,val ⟨hj,hj'.le⟩] at eq
          exact Subtype.ext (sub_left_injective (div_left_inj' (step i).ne' |>.mp eq))
        · exact (apart _ _ ji _ (below hj hj') _ h.symm).elim
      · have tEq : t = 1 := le_antisymm le_top (le_of_not_gt t1)
        exact (avoid _ _ (h.trans ((congrArg F tEq).trans last))).elim
    · have sEq : s = 1 := le_antisymm le_top (le_of_not_gt s1)
      by_cases t1 : t < 1
      · obtain ⟨j,hj,hj'⟩ := find t t1
        exact (avoid _ _ ((eval hj hj').symm.trans (h.symm.trans ((congrArg F sEq).trans last)))).elim
      · exact sEq.trans (le_antisymm (le_of_not_gt t1) le_top)
  · intro t ht; obtain ⟨n,lo,up⟩ := find t ht; exact ⟨n,_,eval lo up⟩

private theorem trim_arcs {a b c : Plane} (p : Path a b) (q : Path b c) (ip : Injective p) (iq : Injective q)
    (start : a ∉ range q) (last : c ∉ range p) :
    ∃ w : Plane, ∃ h : Path a w, ∃ t : Path w c,
      Injective h ∧ Injective t ∧ range h ⊆ range p ∧ range t ⊆ range q ∧
      ∀ s : unitInterval, s < 1 → h s ∉ range t := by
  obtain ⟨m,hm,first⟩ := ((isCompact_range q.continuous).isClosed.preimage p.continuous).isCompact.exists_isLeast
    (show (p ⁻¹' range q).Nonempty from ⟨1,0,q.source.trans p.target.symm⟩)
  obtain ⟨n,hn⟩ := hm
  have m0 : 0 ≠ m := fun eq => start ⟨n,hn.trans ((congrArg p eq.symm).trans p.source)⟩
  have n1 : n ≠ 1 := fun eq => last ⟨m,hn.symm.trans ((congrArg q eq).trans q.target)⟩
  let h := (p.subpath 0 m).cast p.source.symm rfl
  let t := (q.subpath n 1).cast hn.symm q.target.symm
  have ih : Injective h := part_inj ip m0
  have rt : range t ⊆ range q := by
    change range (q.subpath n 1) ⊆ _; rw [Path.range_subpath]; exact image_subset_range ..
  refine ⟨p m,h,t,ih,part_inj iq n1,?_,rt,?_⟩
  · change range (p.subpath 0 m) ⊆ _; rw [Path.range_subpath]; exact image_subset_range ..
  · intro s lt mem
    have le : m ≤ Icc.convexCombo 0 m s := first (rt mem)
    have ge : Icc.convexCombo 0 m s ≤ m := Icc.convexCombo_le (show (0:unitInterval) ≤ m from bot_le) s
    exact lt.ne (ih ((congrArg p (ge.antisymm le)).trans h.target.symm))

private structure Approach (C : Set Plane) (z : Plane) where
  cell : Set Plane
  sub : cell ⊆ C
  compact : IsCompact cell
  nonempty : (interior cell).Nonempty
  rim : ↥(sphere (0:Plane) 1) ≃ₜ ↥(frontier cell)
  contains : z ∈ cell
  a : Plane
  b : Plane
  arc : Path a b
  simple : Injective arc
  inside : range arc ⊆ interior C
  before : a ∉ cell
  entered : b ∈ interior cell

private theorem Approach.advance {C : Set Plane} {z : Plane} (hz : z ∈ frontier C)
    (u : Approach C z) (ε : ℝ) (pos : 0 < ε) :
    ∃ v : Approach C z, ∃ head : Path u.a v.a, Injective head ∧ range head ⊆ range u.arc ∧
      (∀ s : unitInterval, s < 1 → head s ∉ range v.arc) ∧
      v.cell ⊆ u.cell ∧ v.cell ⊆ ball z ε ∧ Disjoint (range u.arc) v.cell ∧ range v.arc ⊆ interior u.cell := by
  have off : z ∈ (range u.arc)ᶜ := fun h => hz.2 (u.inside h)
  obtain ⟨r,rpos,safe⟩ := Metric.isOpen_iff.mp (isCompact_range u.arc.continuous).isClosed.isOpen_compl _ off
  obtain ⟨D,sub,zd,cd,nonempty,⟨rim⟩,tiny⟩ := small_cell_at u.compact u.nonempty u.rim u.contains (lt_min rpos pos)
  have dis : Disjoint (range u.arc) D := disjoint_left.mpr (fun _ ha hD => safe
    (ball_subset_ball (min_le_left _ _) (tiny hD)) ha)
  obtain ⟨y,hy⟩ := nonempty
  obtain ⟨q,_,iq,im⟩ := exists_simple_polygonal_path_in_open isOpen_interior
    (jordan_interior u.compact u.nonempty u.rim).1 Subset.rfl u.entered (interior_mono sub hy)
    (fun eq => disjoint_left.mp dis ⟨1,u.arc.target⟩ (eq ▸ interior_subset hy))
  obtain ⟨w,h,t,ih,it,rh,rt,meet⟩ := trim_arcs u.arc q u.simple iq
    (fun ha => u.before (interior_subset (im ha))) (fun ha => disjoint_left.mp dis ha (interior_subset hy))
  have wmem := rh (show w ∈ range h from ⟨1,h.target⟩)
  let v : Approach C z := ⟨D,sub.trans u.sub,cd,⟨y,hy⟩,rim,zd,w,y,t,it,
    rt.trans (im.trans (interior_mono u.sub)),disjoint_left.mp dis wmem,hy⟩
  exact ⟨v,h,ih,rh,meet,sub,tiny.trans (ball_subset_ball (min_le_right _ _)),dis,rt.trans im⟩

/-- Every specified boundary point of a compact Jordan region can be reached
by a simple arc from any interior point, with the whole half-open arc in the interior. -/
theorem access_jordan_boundary_point {C : Set Plane} (compact : IsCompact C) (nonempty : (interior C).Nonempty)
    (rim : ↥(sphere (0:Plane) 1) ≃ₜ ↥(frontier C)) {a z : Plane} (aC : a ∈ interior C) (hz : z ∈ frontier C) :
    ∃ p : Path a z, Injective p ∧ ∀ t : unitInterval, t < 1 → p t ∈ interior C := by
  classical
  have ne : a ≠ z := fun eq => hz.2 (eq ▸ aC)
  obtain ⟨D,sub,zd,cd,nd,⟨rd⟩,tiny⟩ := small_cell_at compact nonempty rim (compact.isClosed.frontier_subset hz)
    (dist_pos.mpr ne)
  have away : a ∉ D := fun h => lt_irrefl _ (mem_ball.mp (tiny h))
  obtain ⟨b,hb⟩ := nd
  obtain ⟨p,_,ip,pin⟩ := exists_simple_polygonal_path_in_open isOpen_interior
    (jordan_interior compact nonempty rim).1 Subset.rfl aC (interior_mono sub hb)
    (fun eq => away (eq ▸ interior_subset hb))
  let initial : Approach C z := ⟨D,sub,cd,⟨b,hb⟩,rd,zd,a,b,p,ip,pin,away,hb⟩
  let step (n : ℕ) (u : Approach C z) := u.advance hz (1/((n:ℝ)+1)) (by positivity)
  let state : ℕ → Approach C z := Nat.rec initial (fun n u => (step n u).choose)
  let H n := (step n (state n)).choose_spec.choose
  have spec n := (step n (state n)).choose_spec.choose_spec
  have decrease : Antitone (fun n => (state n).cell) :=
    antitone_nat_of_succ_le fun n => (spec n).2.2.2.1
  have inArc n : range (H n) ⊆ range (state n).arc := (spec n).2.1
  have inCell n : range (state (n+1)).arc ⊆ (state n).cell := (spec n).2.2.2.2.2.2.trans interior_subset
  have nesting {i j : ℕ} (le : i < j) : range (H j) ⊆ (state i).cell := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    exact (inArc (j+1)).trans ((inCell j).trans (decrease (by omega : i ≤ j)))
  have joins (n : ℕ) : H n 1 = H (n+1) 0 := (H n).target.trans (H (n+1)).source.symm
  obtain ⟨q,iq,onPiece⟩ := chain_arc (z := z) (P := fun n => ⇑(H n)) (fun n => (H n).continuous) joins
    (fun n => (spec n).1) (fun n t eq => hz.2 (eq ▸ (state n).inside (inArc n (mem_range_self t))))
    (by
      intro i j lt s s1 t eq
      change H i s = H j t at eq
      rcases Nat.eq_or_lt_of_le (show i+1 ≤ j by omega) with rfl | gap
      · exact (spec i).2.2.1 _ s1 (by change H i s ∈ range (state (i+1)).arc; rw [eq]; exact inArc (i+1) (mem_range_self t))
      · exact disjoint_left.mp (spec i).2.2.2.2.2.1 (inArc i (mem_range_self _))
          (by change H i s ∈ (state (i+1)).cell; rw [eq]; exact nesting gap (mem_range_self t)))
    (by
      intro ε pos
      obtain ⟨n,hn⟩ := (eventually_atTop.mp ((tendsto_order.mp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).2 ε pos))
      refine ⟨n+2,fun j hj t => ?_⟩
      exact (mem_ball.mp ((spec n).2.2.2.2.1 (nesting (by omega : n+1 < j) (mem_range_self t)))).trans (hn n le_rfl))
  refine ⟨q.cast (H 0).source.symm rfl,iq,?_⟩
  intro t ht
  obtain ⟨n,s,eq⟩ := onPiece t ht
  change q t ∈ interior C
  change q t = H n s at eq
  rw [eq]; exact (state n).inside (inArc n (mem_range_self s))

private theorem join_trimmed {a b c : Plane} {p : Path a b} {q : Path b c} (ip : Injective p) (iq : Injective q)
    (start : a ∉ range q) (last : c ∉ range p) :
    ∃ r : Path a c, Injective r ∧ range r ⊆ range p ∪ range q := by
  obtain ⟨w,h,t,ih,it,rh,rt,meet⟩ := trim_arcs p q ip iq start last
  refine ⟨h.trans t,join_inj ih it (fun u v eq => ?_),by rw [Path.trans_range]; exact union_subset_union rh rt⟩
  by_cases endpt : u = 1
  · exact it (eq.symm.trans ((congrArg h endpt).trans (h.target.trans t.source.symm)))
  · exact (meet u (lt_of_le_of_ne le_top endpt) ⟨v,eq.symm⟩).elim

/-- Both endpoints of a crosscut may be prescribed, even on a nonpolygonal
Jordan boundary. Only its interior is required to lie in the region. -/
theorem jordan_crosscut_with_prescribed_ends {C : Set Plane} (compact : IsCompact C)
    (nonempty : (interior C).Nonempty) (rim : ↥(sphere (0:Plane) 1) ≃ₜ ↥(frontier C))
    {a b : Plane} (ha : a ∈ frontier C) (hb : b ∈ frontier C) (ne : a ≠ b) :
    ∃ p : Path a b, Injective p ∧ ∀ t ∈ Ioo (0:unitInterval) 1, p t ∈ interior C := by
  obtain ⟨U,V,ou,ov,au,bv,dis⟩ := t2_separation ne
  have side {w : Plane} (hw : w ∈ frontier C) {O : Set Plane} (op : IsOpen O) (wo : w ∈ O) :
      ∃ y : Plane, ∃ p : Path y w, Injective p ∧ y ∈ interior C ∧ range p ⊆ O ∧
        range p ⊆ insert w (interior C) := by
    obtain ⟨r,rpos,fit⟩ := Metric.isOpen_iff.mp op w wo
    obtain ⟨D,sub,wd,cd,nd,⟨rd⟩,tiny⟩ := small_cell_at compact nonempty rim (compact.isClosed.frontier_subset hw) rpos
    obtain ⟨y,hy⟩ := nd
    obtain ⟨p,ip,pin⟩ := access_jordan_boundary_point cd ⟨y,hy⟩ rd hy
      ((mem_frontier_iff_notMem_interior wd).mpr (fun h => hw.2 (interior_mono sub h)))
    have all (t : unitInterval) : p t = w ∨ p t ∈ interior D := by
      rcases (show t ≤ 1 from le_top).lt_or_eq with lt | rfl
      · exact Or.inr (pin t lt)
      · exact Or.inl p.target
    refine ⟨y,p,ip,interior_mono sub hy,?_,?_⟩
    · rintro _ ⟨t,rfl⟩; exact fit (tiny ((all t).elim (fun eq => by rw [eq]; exact wd) (fun h => interior_subset h)))
    · rintro _ ⟨t,rfl⟩; exact (all t).imp_right (fun h => interior_mono sub h)
  obtain ⟨x,P,ip,xc,pu,pa⟩ := side ha ou au
  obtain ⟨y,Q,iq,yc,qv,qb⟩ := side hb ov bv
  have xy : x ≠ y := fun eq => disjoint_left.mp dis (pu ⟨0,P.source⟩) (eq ▸ qv ⟨0,Q.source⟩)
  obtain ⟨T,_,it,tc⟩ := exists_simple_polygonal_path_in_open isOpen_interior (jordan_interior compact nonempty rim).1
    Subset.rfl xc yc xy
  obtain ⟨S,is,ss⟩ := join_trimmed (p := P.symm) (q := T) (ip.comp unitInterval.symm_bijective.injective) it
    (fun h => ha.2 (tc h)) (by rw [P.symm_range]; exact fun h => disjoint_left.mp dis (pu h) (qv ⟨0,Q.source⟩))
  rw [P.symm_range] at ss
  obtain ⟨p,inj,sub⟩ := join_trimmed is iq (fun h => disjoint_left.mp dis au (qv h))
    (fun h => (ss h).elim (fun k => disjoint_left.mp dis (pu k) bv) (fun k => hb.2 (tc k)))
  refine ⟨p,inj,?_⟩
  intro t ht
  have left : p t ≠ a := fun h => ht.1.ne' (inj (h.trans p.source.symm))
  have right : p t ≠ b := fun h => ht.2.ne (inj (h.trans p.target.symm))
  rcases sub (mem_range_self t) with hs | hq
  · exact (ss hs).elim (fun k => (pa k).resolve_left left) (fun k => tc k)
  · exact (qb hq).resolve_left right

noncomputable section PairedRegions
private structure JordanPair where
  X : Set Plane
  Y : Set Plane
  cx : IsCompact X
  cy : IsCompact Y
  nx : (interior X).Nonempty
  ny : (interior Y).Nonempty
  rx : Nonempty (↥(sphere (0:Plane) 1) ≃ₜ ↥(frontier X))
  ry : Nonempty (↥(sphere (0:Plane) 1) ≃ₜ ↥(frontier Y))
  rim : ↥(frontier X) ≃ₜ ↥(frontier Y)

local instance : DecidableEq JordanPair := Classical.decEq _

private def OnGraph {X Y : Set Plane} (f : X ≃ₜ Y) (x y : Plane) : Prop :=
  ∃ h : x ∈ X, (f ⟨x,h⟩).val = y

private theorem graph_symm {X Y : Set Plane} {f : X ≃ₜ Y} {x y : Plane} :
    OnGraph f.symm y x ↔ OnGraph f x y := by
  constructor
  · rintro ⟨h,eq⟩
    exact ⟨eq ▸ (f.symm ⟨y,h⟩).property,congrArg Subtype.val
      ((congrArg f (Subtype.ext eq.symm)).trans (f.apply_symm_apply ⟨y,h⟩))⟩
  · rintro ⟨h,eq⟩
    exact ⟨eq ▸ (f ⟨x,h⟩).property,congrArg Subtype.val
      ((congrArg f.symm (Subtype.ext eq.symm)).trans (f.symm_apply_apply ⟨x,h⟩))⟩

private def JordanPair.flip (p : JordanPair) : JordanPair :=
  ⟨p.Y,p.X,p.cy,p.cx,p.ny,p.nx,p.ry,p.rx,p.rim.symm⟩

private structure Subpair (c p : JordanPair) : Prop where
  xsub : c.X ⊆ p.X
  ysub : c.Y ⊆ p.Y
  left : ∀ {x y}, OnGraph p.rim x y → x ∈ c.X → OnGraph c.rim x y
  right : ∀ {x y}, OnGraph p.rim x y → y ∈ c.Y → OnGraph c.rim x y

private def Subpair.trans {a b c : JordanPair} (h : Subpair a b) (k : Subpair b c) : Subpair a c :=
  ⟨h.xsub.trans k.xsub,h.ysub.trans k.ysub,fun g x => h.left (k.left g (h.xsub x)) x,
    fun g y => h.right (k.right g (h.ysub y)) y⟩

private def Subpair.flip {a b : JordanPair} (h : Subpair a b) : Subpair a.flip b.flip :=
  ⟨h.ysub,h.xsub,fun g x => graph_symm.mpr (h.right (graph_symm.mp g) x),
    fun g y => graph_symm.mpr (h.left (graph_symm.mp g) y)⟩

private structure PairedCover (p : JordanPair) (S : Finset JordanPair) : Prop where
  within : ∀ c ∈ S, Subpair c p
  source : ∀ x ∈ p.X, ∃ c ∈ S, x ∈ c.X
  target : ∀ y ∈ p.Y, ∃ c ∈ S, y ∈ c.Y
  meetX : ∀ c ∈ S, ∀ d ∈ S, c ≠ d → ∀ x ∈ c.X ∩ d.X, ∃ y, OnGraph c.rim x y ∧ OnGraph d.rim x y
  meetY : ∀ c ∈ S, ∀ d ∈ S, c ≠ d → ∀ y ∈ c.Y ∩ d.Y, ∃ x, OnGraph c.rim x y ∧ OnGraph d.rim x y

private theorem PairedCover.single (p : JordanPair) : PairedCover p {p} := by
  classical
  refine ⟨?_,fun x hx => ⟨p,by simp,hx⟩,fun y hy => ⟨p,by simp,hy⟩,?_,?_⟩
  · intro c hc; obtain rfl := Finset.mem_singleton.mp hc
    exact ⟨Subset.rfl,Subset.rfl,fun h _ => h,fun h _ => h⟩
  all_goals intro c hc d hd ne; exact (ne ((Finset.mem_singleton.mp hc).trans (Finset.mem_singleton.mp hd).symm)).elim

private theorem PairedCover.reverse {p S} (cov : PairedCover p S) :
    PairedCover p.flip (Finset.image JordanPair.flip S) := by
  classical
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro c hc; obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hc; exact (cov.within _ hk).flip
  · intro y hy; obtain ⟨c,hc,h⟩ := cov.target _ hy; exact ⟨c.flip,Finset.mem_image_of_mem _ hc,h⟩
  · intro x hx; obtain ⟨c,hc,h⟩ := cov.source _ hx; exact ⟨c.flip,Finset.mem_image_of_mem _ hc,h⟩
  · intro c hc d hd ne y hy
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hc; obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨x,h,k⟩ := cov.meetY k hk l hl (fun eq => ne (congrArg _ eq)) _ hy
    exact ⟨x,graph_symm.mpr h,graph_symm.mpr k⟩
  · intro c hc d hd ne x hx
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hc; obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨y,h,k⟩ := cov.meetX k hk l hl (fun eq => ne (congrArg _ eq)) _ hx
    exact ⟨y,graph_symm.mpr h,graph_symm.mpr k⟩

private theorem PairedCover.compose {p S} (cov : PairedCover p S) (F : S → Finset JordanPair)
    (h : ∀ i : S, PairedCover i.val (F i)) :
    PairedCover p (Finset.univ.biUnion F) := by
  classical
  have source {c} (hc : c ∈ Finset.univ.biUnion F) : ∃ i, c ∈ F i := by
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hc; exact ⟨i,hi⟩
  have member {i c} (hc : c ∈ F i) : c ∈ Finset.univ.biUnion F := Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hc⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro c hc; obtain ⟨i,hi⟩ := source hc
    exact ((h i).within _ hi).trans (cov.within _ i.property)
  · intro x hx
    obtain ⟨c,hc,xc⟩ := cov.source _ hx
    obtain ⟨d,hd,xd⟩ := (h ⟨c,hc⟩).source _ xc
    exact ⟨d,member hd,xd⟩
  · intro y hy
    obtain ⟨c,hc,yc⟩ := cov.target _ hy
    obtain ⟨d,hd,yd⟩ := (h ⟨c,hc⟩).target _ yc
    exact ⟨d,member hd,yd⟩
  · intro c hc d hd ne x hx
    obtain ⟨i,hi⟩ := source hc; obtain ⟨j,hj⟩ := source hd
    by_cases eq : i = j
    · subst j; exact (h i).meetX _ hi _ hj ne _ hx
    obtain ⟨y,a,b⟩ := cov.meetX _ i.property _ j.property (fun e => eq (Subtype.ext e)) _
      ⟨((h i).within _ hi).xsub hx.1,((h j).within _ hj).xsub hx.2⟩
    exact ⟨y,((h i).within _ hi).left a hx.1,((h j).within _ hj).left b hx.2⟩
  · intro c hc d hd ne y hy
    obtain ⟨i,hi⟩ := source hc; obtain ⟨j,hj⟩ := source hd
    by_cases eq : i = j
    · subst j; exact (h i).meetY _ hi _ hj ne _ hy
    obtain ⟨x,a,b⟩ := cov.meetY _ i.property _ j.property (fun e => eq (Subtype.ext e)) _
      ⟨((h i).within _ hi).ysub hy.1,((h j).within _ hj).ysub hy.2⟩
    exact ⟨x,((h i).within _ hi).right a hy.1,((h j).within _ hj).right b hy.2⟩

end PairedRegions
noncomputable section MatchCuts
local instance : DecidableEq JordanPair := Classical.decEq _

private def pushedPath {X Y : Set Plane} (f : X ≃ₜ Y) {a b : Plane} (ha : a ∈ X) (hb : b ∈ X)
    (A : Path a b) (sub : range A ⊆ X) : Path (f ⟨a,ha⟩).val (f ⟨b,hb⟩).val where
  toFun t := (f ⟨A t,sub (mem_range_self t)⟩).val
  continuous_toFun := continuous_subtype_val.comp (f.continuous.comp (A.continuous.subtype_mk _))
  source' := congrArg Subtype.val (congrArg f (Subtype.ext A.source))
  target' := congrArg Subtype.val (congrArg f (Subtype.ext A.target))

private theorem lifted_injective {X Y : Set Plane} (f : X ≃ₜ Y) {a b : Plane} (ha : a ∈ X) (hb : b ∈ X)
    (A : Path a b) (sub : range A ⊆ X) (inj : Injective A) : Injective (pushedPath f ha hb A sub) :=
  fun _ _ h => inj (congrArg Subtype.val (f.injective (Subtype.ext h)))

private theorem inherited_arc {C L : Set Plane} {a b : Plane} (p A : Path a b)
    (pin : ∀ t ∈ Ioo (0:unitInterval) 1, p t ∈ interior C) (sub : L ⊆ C)
    (edge : frontier L = range p ∪ range A) {x : Plane} (hx : x ∈ frontier C) (xl : x ∈ L) :
    x ∈ range A := by
  have h : x ∈ frontier L := (mem_frontier_iff_notMem_interior xl).mpr (fun k => hx.2 (interior_mono sub k))
  rcases edge.subset h with ⟨t,rfl⟩ | k
  · rcases arc_hits_ends p pin hx with rfl | rfl
    · exact ⟨0,A.source.trans p.source.symm⟩
    · exact ⟨1,A.target.trans p.target.symm⟩
  · exact k

private theorem JordanCutTree.region {P C} (t : JordanCutTree P C) :
    IsCompact C ∧ (interior C).Nonempty ∧ Nonempty (↥(sphere (0:Plane) 1) ≃ₜ ↥(frontier C)) := by
  induction t with
  | leaf h n r _ => exact ⟨h,n,r⟩
  | cut r _ _ _ _ cover _ _ _ _ _ _ il ir =>
    exact ⟨cover ▸ il.1.union ir.1,il.2.1.mono (interior_mono (cover ▸ subset_union_left)),r⟩

private theorem pair_cut (c : JordanPair) {L R : Set Plane} {a b : Plane}
    (cl : IsCompact L ∧ (interior L).Nonempty ∧ Nonempty (↥(sphere (0:Plane) 1) ≃ₜ ↥(frontier L)))
    (cr : IsCompact R ∧ (interior R).Nonempty ∧ Nonempty (↥(sphere (0:Plane) 1) ≃ₜ ↥(frontier R)))
    (ha : a ∈ frontier c.X) (hb : b ∈ frontier c.X) (ne : a ≠ b)
    (p : Path a b) (ip : Injective p) (pin : ∀ t ∈ Ioo (0:unitInterval) 1, p t ∈ interior c.X)
    (cover : L ∪ R = c.X) (meet : L ∩ R = range p) (sides : RimOfCut c.X L R p) :
    ∃ l r : JordanPair, l.X = L ∧ r.X = R ∧ PairedCover c {l,r} := by
  classical
  obtain ⟨A,B,ia,ib,edge,ends,lf,rf⟩ := sides
  have asub : range A ⊆ frontier c.X := edge ▸ subset_union_left
  have bsub : range B ⊆ frontier c.X := edge ▸ subset_union_right
  let u := c.rim ⟨a,ha⟩
  let v := c.rim ⟨b,hb⟩
  let A' := pushedPath c.rim ha hb A asub
  let B' := pushedPath c.rim ha hb B bsub
  have ja := lifted_injective c.rim ha hb A asub ia
  have jb := lifted_injective c.rim ha hb B bsub ib
  have imem (s : Path a b) (sub : range s ⊆ frontier c.X) (w : ↥(frontier c.X)) :
      (c.rim w).val ∈ range (pushedPath c.rim ha hb s sub) ↔ w.val ∈ range s := by
    constructor
    · rintro ⟨t,ht⟩; exact ⟨t,congrArg Subtype.val (c.rim.injective (Subtype.ext ht))⟩
    · rintro ⟨t,ht⟩; exact ⟨t,congrArg Subtype.val (congrArg c.rim (Subtype.ext ht))⟩
  have full : frontier c.Y = range A' ∪ range B' := by
    apply Subset.antisymm
    · intro y hy
      obtain ⟨w,hw⟩ := c.rim.surjective ⟨y,hy⟩
      have e : (c.rim w).val = y := congrArg Subtype.val hw
      rw [← e]
      rcases edge.subset w.property with h | h
      · exact Or.inl ((imem A asub w).2 h)
      · exact Or.inr ((imem B bsub w).2 h)
    · rintro _ (⟨t,rfl⟩ | ⟨t,rfl⟩) <;> exact (c.rim _).property
  have ends' : range A' ∩ range B' ⊆ {u.val,v.val} := by
    rintro _ ⟨⟨t,rfl⟩,ht⟩
    have h := ends ⟨mem_range_self t,(imem B bsub ⟨A t,asub (mem_range_self t)⟩).1 ht⟩
    rcases h with h | h
    · exact Or.inl (congrArg Subtype.val (congrArg c.rim (Subtype.ext h)))
    · exact Or.inr (congrArg Subtype.val (congrArg c.rim (Subtype.ext h)))
  obtain ⟨q,iq,qin⟩ := jordan_crosscut_with_prescribed_ends c.cy c.ny c.ry.some u.property v.property
    (fun h => ne (congrArg Subtype.val (c.rim.injective (Subtype.ext h))))
  obtain ⟨U,V,cu,cv,cover',meet',_,_,lf',rf'⟩ := arc_children c.cy q iq qin A' B' ja jb full ends'
  have side {D E : Set Plane} (cd : IsCompact D ∧ (interior D).Nonempty ∧ Nonempty (↥(sphere (0:Plane) 1) ≃ₜ ↥(frontier D)))
      (ce : IsCompact E ∧ (interior E).Nonempty ∧ Nonempty (↥(sphere (0:Plane) 1) ≃ₜ ↥(frontier E)))
      (dsub : D ⊆ c.X) (esub : E ⊆ c.Y) (s : Path a b) (hs : range s ⊆ frontier c.X)
      (iss : Injective s) (hs' : range (pushedPath c.rim ha hb s hs) ⊆ frontier c.Y)
      (fd : frontier D = range p ∪ range s)
      (fe : frontier E = range q ∪ range (pushedPath c.rim ha hb s hs)) :
      ∃ k : JordanPair, k.X = D ∧ k.Y = E ∧ Subpair k c ∧ ∀ t, OnGraph k.rim (p t) (q t) := by
    let s' := pushedPath c.rim ha hb s hs
    obtain ⟨g,gp,gs⟩ := match_arc_pairs p s q s' ip iss iq (lifted_injective _ _ _ _ _ iss)
      (crosscut_contacts p pin hs) (crosscut_contacts q qin hs')
    let f := (Homeomorph.setCongr fd).trans (g.trans (Homeomorph.setCongr fe.symm))
    have along (t) : OnGraph f (s t) (s' t) :=
      ⟨fd.symm.subset (Or.inr (mem_range_self t)),gs t⟩
    refine ⟨⟨D,E,cd.1,ce.1,cd.2.1,ce.2.1,cd.2.2,ce.2.2,f⟩,rfl,rfl,⟨dsub,esub,?_,?_⟩,
      fun t => ⟨fd.symm.subset (Or.inl (mem_range_self t)),gp t⟩⟩
    · rintro x y ⟨hx,rfl⟩ xd
      obtain ⟨t,ht⟩ := inherited_arc p s pin dsub fd hx xd
      subst x; exact along t
    · rintro x y ⟨hx,rfl⟩ ye
      obtain ⟨t,ht⟩ := inherited_arc q s' qin esub fe (c.rim ⟨x,hx⟩).property ye
      have eq : s t = x := congrArg Subtype.val (c.rim.injective (Subtype.ext ht))
      subst x; exact along t
  obtain ⟨l,lx,ly,ls,lp⟩ := side cl cu (cover ▸ subset_union_left) (cover' ▸ subset_union_left)
    A asub ia (show range A' ⊆ frontier c.Y from subset_union_left.trans full.symm.subset) lf lf'
  obtain ⟨r,rx,ry,rs,rp⟩ := side cr cv (cover ▸ subset_union_right) (cover' ▸ subset_union_right)
    B bsub ib (show range B' ⊆ frontier c.Y from subset_union_right.trans full.symm.subset) rf rf'
  refine ⟨l,r,lx,rx,?_,?_,?_,?_,?_⟩
  · intro k hk; rcases Finset.mem_insert.mp hk with eq | eq
    · rw [eq]; exact ls
    · rw [Finset.mem_singleton.mp eq]; exact rs
  · intro x hx; rcases cover.symm.subset hx with h | h
    · exact ⟨l,by simp,lx.symm ▸ h⟩
    · exact ⟨r,by simp,rx.symm ▸ h⟩
  · intro y hy; rcases cover'.symm.subset hy with h | h
    · exact ⟨l,by simp,ly.symm ▸ h⟩
    · exact ⟨r,by simp,ry.symm ▸ h⟩
  · have cross {x} (h : x ∈ l.X ∩ r.X) : ∃ y, OnGraph l.rim x y ∧ OnGraph r.rim x y := by
      obtain ⟨t,rfl⟩ := meet.subset ⟨lx ▸ h.1,rx ▸ h.2⟩; exact ⟨q t,lp t,rp t⟩
    intro k hk m hm ne x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk hm
    rcases hk with rfl | rfl <;> rcases hm with rfl | rfl
    · exact (ne rfl).elim
    · exact cross hx
    · obtain ⟨y,h,j⟩ := cross ⟨hx.2,hx.1⟩; exact ⟨y,j,h⟩
    · exact (ne rfl).elim
  · have cross {y} (h : y ∈ l.Y ∩ r.Y) : ∃ x, OnGraph l.rim x y ∧ OnGraph r.rim x y := by
      obtain ⟨t,rfl⟩ := meet'.subset ⟨ly ▸ h.1,ry ▸ h.2⟩; exact ⟨p t,lp t,rp t⟩
    intro k hk m hm ne y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk hm
    rcases hk with rfl | rfl <;> rcases hm with rfl | rfl
    · exact (ne rfl).elim
    · exact cross hy
    · obtain ⟨x,h,j⟩ := cross ⟨hy.2,hy.1⟩; exact ⟨x,j,h⟩
    · exact (ne rfl).elim

end MatchCuts
noncomputable section MatchMesh
local instance : DecidableEq JordanPair := Classical.decEq _

private theorem match_tree {C P} (tree : JordanCutTree P C) (c : JordanPair) (eq : c.X = C) :
    ∃ S, PairedCover c S ∧ ∀ k ∈ S, P k.X := by
  classical
  induction tree generalizing c with
  | leaf compact n rim ok =>
    exact ⟨{c},PairedCover.single c,fun k hk => (Finset.mem_singleton.mp hk) ▸ eq.symm ▸ ok⟩
  | @cut C L R a b rim ha hb ne proper cover meet apart parts sides tl tr il ir =>
    obtain ⟨l,r,lx,rx,split⟩ := pair_cut c tl.region tr.region (eq.symm ▸ ha) (eq.symm ▸ hb) ne
      (Path.segment a b) (segment_inj ne)
      (fun t ht => eq.symm ▸ proper (lineMap_mem_openSegment ℝ a b (show t.val ∈ Ioo 0 1 from ht)))
      (cover.trans eq.symm) (meet.trans (Path.range_segment a b).symm) (eq.symm ▸ sides)
    have each (k : ↥({l,r} : Finset JordanPair)) : ∃ S, PairedCover k.val S ∧ ∀ d ∈ S, P d.X := by
      rcases Finset.mem_insert.mp k.property with h | h
      · exact il k.val ((congrArg JordanPair.X h).trans lx)
      · exact ir k.val ((congrArg JordanPair.X (Finset.mem_singleton.mp h)).trans rx)
    choose F hF small using each
    refine ⟨Finset.univ.biUnion F,split.compose F hF,?_⟩
    intro d hd
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hd
    exact small i d hi

private theorem fine_pair (c : JordanPair) {ε : ℝ} (hε : 0 < ε) :
    ∃ S, PairedCover c S ∧ ∀ d ∈ S, diam d.X < ε ∧ diam d.Y < ε := by
  classical
  have first (p : JordanPair) := match_tree (jordan_region_finite_small_subdivision p.cx p.nx p.rx.some hε) p rfl
  obtain ⟨S,hs,small⟩ := first c
  have each (k : S) : ∃ T, PairedCover k.val T ∧ ∀ d ∈ T, diam d.X < ε ∧ diam d.Y < ε := by
    obtain ⟨F,cov,tiny⟩ := first k.val.flip
    refine ⟨F.image JordanPair.flip,cov.reverse,?_⟩
    intro d hd
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hd
    exact ⟨(diam_mono (cov.within i hi).ysub k.val.cx.isBounded).trans_lt (small _ k.property),tiny i hi⟩
  choose F hF tiny using each
  refine ⟨Finset.univ.biUnion F,hs.compose F hF,?_⟩
  intro d hd
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hd
  exact tiny i d hi

end MatchMesh
noncomputable section ExtendCells
local instance : DecidableEq JordanPair := Classical.decEq _

private theorem paired_extension (p : JordanPair) :
    ∃ H : p.X ≃ₜ p.Y, ∀ x : ↥(frontier p.X),
      (H ⟨x.val,p.cx.isClosed.frontier_subset x.property⟩).val = (p.rim x).val := by
  classical
  let tol (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have pos (n) : 0 < tol n := by dsimp [tol]; positivity
  let children (n : ℕ) (c : JordanPair) := (fine_pair c (pos n)).choose
  have spec (n) (c : JordanPair) := (fine_pair c (pos n)).choose_spec
  let S : ℕ → Finset JordanPair := Nat.rec {p} (fun n A => Finset.univ.biUnion (fun k : ↥A => children n k.val))
  have level : ∀ n, PairedCover p (S n) := by
    intro n; induction n with
    | zero => exact PairedCover.single p
    | succ n ih => exact ih.compose _ (fun k => (spec n k.val).1)
  have prev (n) (c : ↥(S (n+1))) : ∃ k : ↥(S n), c.val ∈ children n k.val := by
    obtain ⟨k,_,hk⟩ := Finset.mem_biUnion.mp c.property; exact ⟨k,hk⟩
  have tiny (n) (c : ↥(S (n+1))) : diam c.val.X < tol n ∧ diam c.val.Y < tol n := by
    obtain ⟨k,hk⟩ := prev n c
    exact (spec n k.val).2 _ hk
  let idx (n : ℕ) := (S n).equivFin.symm
  let X (n) (i : Fin ((S n).card)) : Set ↥p.X := Subtype.val ⁻¹' (idx n i).val.X
  let Y (n) (i : Fin ((S n).card)) : Set ↥p.Y := Subtype.val ⁻¹' (idx n i).val.Y
  let D : MatchedCellRefinement p.X p.Y := {
    count := fun n => (S n).card
    source := X
    target := Y
    source_closed := fun n i => (idx n i).val.cx.isClosed.preimage continuous_subtype_val
    target_closed := fun n i => (idx n i).val.cy.isClosed.preimage continuous_subtype_val
    source_cover := by
      intro n x
      obtain ⟨c,hc,xc⟩ := (level n).source x.val x.property
      obtain ⟨i,hi⟩ := (idx n).surjective ⟨c,hc⟩
      exact ⟨i,by change x.val ∈ (idx n i).val.X; rw [hi]; exact xc⟩
    target_cover := by
      intro n y
      obtain ⟨c,hc,yc⟩ := (level n).target y.val y.property
      obtain ⟨i,hi⟩ := (idx n).surjective ⟨c,hc⟩
      exact ⟨i,by change y.val ∈ (idx n i).val.Y; rw [hi]; exact yc⟩
    overlap := by
      intro n i j
      let c := (idx n i).val
      let d := (idx n j).val
      have ic := (idx n i).property
      have id := (idx n j).property
      have xs {z} (hz : z ∈ c.X) := ((level n).within _ ic).xsub hz
      have ys {z} (hz : z ∈ c.Y) := ((level n).within _ ic).ysub hz
      have mem {k : JordanPair} {x y} (h : OnGraph k.rim x y) : x ∈ k.X ∧ y ∈ k.Y := by
        obtain ⟨hx,rfl⟩ := h; exact ⟨k.cx.isClosed.frontier_subset hx,k.cy.isClosed.frontier_subset (k.rim _).property⟩
      constructor
      · rintro ⟨x,xc,xd⟩
        suffices h : (c.Y ∩ d.Y).Nonempty by
          obtain ⟨z,hz⟩ := h; exact ⟨⟨z,ys hz.1⟩,hz⟩
        by_cases eq : c = d
        · rw [← eq,inter_self]; exact c.ny.mono interior_subset
        obtain ⟨y,h,k⟩ := (level n).meetX c ic d id eq x.val ⟨xc,xd⟩
        exact ⟨y,(mem h).2,(mem k).2⟩
      · rintro ⟨y,yc,yd⟩
        suffices h : (c.X ∩ d.X).Nonempty by
          obtain ⟨z,hz⟩ := h; exact ⟨⟨z,xs hz.1⟩,hz⟩
        by_cases eq : c = d
        · rw [← eq,inter_self]; exact c.nx.mono interior_subset
        obtain ⟨x,h,k⟩ := (level n).meetY c ic d id eq y.val ⟨yc,yd⟩
        exact ⟨x,(mem h).1,(mem k).1⟩
    refine_cell := by
      intro n i
      obtain ⟨k,hk⟩ := prev n (idx (n+1) i)
      have sub := (spec n k.val).1.within _ hk
      obtain ⟨j,rfl⟩ := (idx n).surjective k
      exact ⟨j,preimage_mono sub.xsub,preimage_mono sub.ysub⟩
    source_mesh := by
      intro ε hε
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
      exact ⟨n+1,fun i x hx y hy =>
        (dist_le_diam_of_mem (idx (n+1) i).val.cx.isBounded hx hy).trans_lt ((tiny n _).1.trans hn)⟩
    target_mesh := by
      intro ε hε
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
      exact ⟨n+1,fun i x hx y hy =>
        (dist_le_diam_of_mem (idx (n+1) i).val.cy.isBounded hx hy).trans_lt ((tiny n _).2.trans hn)⟩ }
  letI : CompactSpace ↥p.X := isCompact_iff_compactSpace.mp p.cx
  letI : CompactSpace ↥p.Y := isCompact_iff_compactSpace.mp p.cy
  obtain ⟨H,hH⟩ := D.exists_homeomorph
  refine ⟨H,fun x => ?_⟩
  let z : ↥p.X := ⟨x.val,p.cx.isClosed.frontier_subset x.property⟩
  let y : ↥p.Y := ⟨(p.rim x).val,p.cy.isClosed.frontier_subset (p.rim x).property⟩
  apply congrArg Subtype.val (a₁ := H z) (a₂ := y)
  apply (hH z y).2
  intro n
  obtain ⟨c,hc,xc⟩ := (level n).source z.val z.property
  have h := ((level n).within c hc).left (show OnGraph p.rim z.val y.val from ⟨x.property,rfl⟩) xc
  obtain ⟨u,hu⟩ := h
  have yc : y.val ∈ c.Y := hu ▸ c.cy.isClosed.frontier_subset (c.rim ⟨_,u⟩).property
  obtain ⟨i,hi⟩ := (idx n).surjective ⟨c,hc⟩
  apply mem_iUnion.mpr; use i
  change z.val ∈ (idx n i).val.X ∧ y.val ∈ (idx n i).val.Y
  rw [hi]; exact ⟨xc,yc⟩

/-- A prescribed homeomorphism of the frontiers of compact plane Jordan regions
extends to their closures, including its exact value at each boundary point. -/
theorem extend_jordan_region_boundary {C D : Set Plane} (cc : IsCompact C) (cd : IsCompact D)
    (nc : (interior C).Nonempty) (nd : (interior D).Nonempty)
    (circle : ↥(sphere (0:Plane) 1) ≃ₜ ↥(frontier C))
    (f : ↥(frontier C) ≃ₜ ↥(frontier D)) :
    ∃ H : C ≃ₜ D, ∀ x : ↥(frontier C), (H ⟨x.val,cc.isClosed.frontier_subset x.property⟩).val = (f x).val :=
  paired_extension ⟨C,D,cc,cd,nc,nd,⟨circle⟩,⟨circle.trans f⟩,f⟩

end ExtendCells
/-- A compact Jordan region contained in one open plane chart has a closed
unit-disk parametrization with the prescribed boundary values. -/
theorem closed_disk_chart_of_planar_chart {T : Type*} [TopologicalSpace T] {C : Set T}
    (compact : IsCompact C) (nonempty : (interior C).Nonempty)
    (j : Plane → T) (hj : Topology.IsOpenEmbedding j) (contained : C ⊆ range j)
    (closed : IsClosed C) (b : ↥(sphere (0:Plane) 1) ≃ₜ ↥(frontier C)) :
    ∃ H : ↥(closedBall (0:Plane) 1) ≃ₜ C, ∀ z : ↥(sphere (0:Plane) 1),
      (H ⟨z.val,sphere_subset_closedBall z.property⟩).val = (b z).val := by
  let D := j ⁻¹' C
  have eq : j '' D = C := image_preimage_eq_of_subset contained
  have cd : IsCompact D := hj.isEmbedding.isCompact_iff.mpr (eq.symm ▸ compact)
  have inner := hj.isOpenMap.preimage_interior_eq_interior_preimage hj.continuous C
  obtain ⟨x,hx⟩ := nonempty
  obtain ⟨a,rfl⟩ := contained (interior_subset hx)
  have nd : (interior D).Nonempty := ⟨a,inner.subset hx⟩
  have fr := hj.isOpenMap.preimage_frontier_eq_frontier_preimage hj.continuous C
  have edge : j '' frontier D = frontier C := by
    rw [← fr]; exact image_preimage_eq_of_subset (closed.frontier_subset.trans contained)
  let rim := (hj.isEmbedding.homeomorphImage (frontier D)).trans (Homeomorph.setCongr edge)
  let pull := b.trans rim.symm
  let B := closedBall (0:Plane) 1
  have fB : frontier B = sphere (0:Plane) 1 := frontier_closedBall _ one_ne_zero
  let unit := Homeomorph.setCongr fB.symm
  obtain ⟨g,hg⟩ := extend_jordan_region_boundary (isCompact_closedBall (0:Plane) 1) cd
    (show (interior B).Nonempty by rw [show interior B = ball 0 1 from interior_closedBall _ one_ne_zero]; exact ⟨0,mem_ball_self zero_lt_one⟩)
    nd unit (unit.symm.trans pull)
  let e := (hj.isEmbedding.homeomorphImage D).trans (Homeomorph.setCongr eq)
  refine ⟨g.trans e,fun z => ?_⟩
  have h : (g ⟨z.val,sphere_subset_closedBall z.property⟩).val = (pull z).val := hg (unit z)
  change j (g ⟨z.val,_⟩).val = (b z).val
  rw [h]; exact congrArg Subtype.val (rim.apply_symm_apply (b z))

/-- Jordan--Schönflies for a compact surface with punctured-plane charts.
A point outside the curve specifies the first chart. Each side comes with
a closed disk whose boundary values are the given parametrization. -/
theorem jordan_disk_charts_of_punctured_plane {T : Type*} [TopologicalSpace T] [T2Space T] [CompactSpace T]
    (atlas : ∀ p : T, ∃ j : Plane → T, Topology.IsOpenEmbedding j ∧ range j = {p}ᶜ)
    {K : Set T} (p : T) (hp : p ∉ K) (b : ↥(sphere (0:Plane) 1) ≃ₜ K) :
    ∃ U V : Set T, Disjoint U V ∧ U ∪ V = Kᶜ ∧
      ∀ W ∈ ({U,V} : Set (Set T)), IsOpen W ∧ IsConnected W ∧ closure W = W ∪ K ∧
        ∃ H : ↥(closedBall (0:Plane) 1) ≃ₜ ↥(closure W), ∀ z : ↥(sphere (0:Plane) 1),
          (H ⟨z.val,sphere_subset_closedBall z.property⟩).val = (b z).val := by
  classical
  obtain ⟨j,hj,jrange⟩ := atlas p
  let L := j ⁻¹' K
  have eq : j '' L = K := image_preimage_eq_of_subset (by
    rw [jrange]; exact fun x hx eq => hp ((show x = p from eq) ▸ hx))
  let liftRim := (hj.isEmbedding.homeomorphImage L).trans (Homeomorph.setCongr eq)
  obtain ⟨U,V,apart,cover,ou,ov,pu,_,bu,_,fu,fv⟩ := planar_jordan_regions (b.trans liftRim.symm)
  let A := j '' U
  let B := (closure A)ᶜ
  have oa : IsOpen A := hj.isOpenMap U ou
  have ob : IsOpen B := isClosed_closure.isOpen_compl
  have nonA : A.Nonempty := pu.nonempty.image j
  have cl : closure A = j '' closure U := Subset.antisymm
    (closure_minimal (image_mono subset_closure) (bu.isCompact_closure.image hj.continuous).isClosed)
    (image_closure_subset_closure_image hj.continuous)
  have traceA : closure A = A ∪ K := by
    rw [cl,closure_eq_self_union_frontier U,fu,image_union,eq]
  have offA : Disjoint A K := by
    rw [← eq]
    exact disjoint_left.mpr fun _ ⟨x,hx,he⟩ ⟨y,hy,h⟩ =>
      (cover.subset (Or.inl hx)) ((hj.injective (h.trans he.symm)) ▸ hy)
  have avoid : Disjoint (j '' V) (closure A) := by
    rw [traceA,← eq,disjoint_union_right]
    refine ⟨?_,?_⟩
    · exact disjoint_left.mpr fun _ ⟨x,hx,he⟩ ⟨y,hy,h⟩ =>
        disjoint_left.mp apart ((hj.injective (h.trans he.symm)) ▸ hy) hx
    · exact disjoint_left.mpr fun _ ⟨x,hx,he⟩ ⟨y,hy,h⟩ =>
        (cover.subset (Or.inr hx)) ((hj.injective (h.trans he.symm)) ▸ hy)
  have touched : K ⊆ closure (j '' V) := by
    rw [← eq,← fv]
    exact (image_mono frontier_subset_closure).trans (image_closure_subset_closure_image hj.continuous)
  have regular : interior (closure A) = A := by
    refine Subset.antisymm ?_ (oa.subset_interior_iff.mpr subset_closure)
    intro x hx
    rcases traceA.subset (interior_subset hx) with h | h
    · exact h
    · exact (disjoint_left.mp ((avoid.mono_right interior_subset).closure_left isOpen_interior) (touched h) hx).elim
  have clB : closure B = Aᶜ := by rw [show B = (closure A)ᶜ from rfl,closure_compl,regular]
  have regularB : interior (closure B) = B := by rw [clB,interior_compl]
  have traceB : closure B = B ∪ K := by
    rw [clB]; ext x
    change x ∉ A ↔ x ∉ closure A ∨ x ∈ K
    rw [traceA,mem_union]; have d : x ∈ A → x ∉ K := fun h => disjoint_left.mp offA h; tauto
  have split : A ∪ B = Kᶜ := by
    ext x; change x ∈ A ∨ x ∉ closure A ↔ x ∉ K
    rw [traceA,mem_union]
    have dis : x ∈ A → x ∉ K := fun h => disjoint_left.mp offA h; tauto
  have disAB : Disjoint A B := disjoint_left.mpr fun _ h k => k (subset_closure h)
  have side (W : Set T) (op : IsOpen W) (nw : W.Nonempty) (off : Disjoint W K)
      (reg : interior (closure W) = W) (tr : closure W = W ∪ K)
      (g : Plane → T) (hg : Topology.IsOpenEmbedding g) (dom : closure W ⊆ range g) :
      IsOpen W ∧ IsConnected W ∧ closure W = W ∪ K ∧
        ∃ H : ↥(closedBall (0:Plane) 1) ≃ₜ ↥(closure W), ∀ z : ↥(sphere (0:Plane) 1),
          (H ⟨z.val,sphere_subset_closedBall z.property⟩).val = (b z).val := by
    have edge : frontier (closure W) = K := by
      rw [isClosed_closure.frontier_eq,reg,tr]
      ext x; have d : x ∈ W → x ∉ K := fun h => disjoint_left.mp off h; simp only [mem_diff,mem_union]; tauto
    obtain ⟨H,hH⟩ := closed_disk_chart_of_planar_chart isClosed_closure.isCompact (reg.symm ▸ nw)
      g hg dom isClosed_closure (b.trans (Homeomorph.setCongr edge.symm))
    have connected : IsConnected W := by
      let ballMap (z : ↥(ball (0:Plane) 1)) : T := (H ⟨z.val,ball_subset_closedBall z.property⟩).val
      have cont : Continuous ballMap := continuous_subtype_val.comp (H.continuous.comp (continuous_subtype_val.subtype_mk _))
      have onto : range ballMap = W := by
        apply Subset.antisymm
        · rintro x ⟨z,rfl⟩
          have wz := tr.subset (H ⟨z.val,ball_subset_closedBall z.property⟩).property
          refine wz.resolve_right ?_
          intro k
          obtain ⟨u,hu⟩ := b.surjective ⟨_,k⟩
          have eqz : u.val = z.val := congrArg Subtype.val (H.injective (Subtype.ext ((hH u).trans (congrArg Subtype.val hu))))
          exact (mem_ball.mp z.property).ne ((congrArg (fun a => dist a 0) eqz.symm).trans u.property)
        · intro w hw
          obtain ⟨z,hz⟩ := H.surjective ⟨w,subset_closure hw⟩
          have strict : dist z.val 0 < 1 := lt_of_le_of_ne (mem_closedBall.mp z.property) (fun he => by
            have hk : w = (b ⟨z.val,he⟩).val := (congrArg Subtype.val hz).symm.trans (hH ⟨z.val,he⟩)
            exact disjoint_left.mp off hw (hk.symm ▸ (b ⟨z.val,he⟩).property))
          exact ⟨⟨z.val,strict⟩,congrArg Subtype.val hz⟩
      haveI : ConnectedSpace ↥(ball (0:Plane) 1) := isConnected_iff_connectedSpace.mp
        ((convex_ball (0:Plane) 1).isConnected ⟨0,mem_ball_self zero_lt_one⟩)
      exact onto ▸ isConnected_range cont
    exact ⟨op,connected,tr,H,hH⟩
  have pB : p ∈ B := by
    intro h
    have k : p ∈ range j := image_subset_range _ _ (cl.subset h)
    rw [jrange] at k; exact k rfl
  obtain ⟨q,hq⟩ := nonA
  obtain ⟨g,hg,gRange⟩ := atlas q
  refine ⟨A,B,disAB,split,?_⟩
  intro W hW
  rcases hW with hW | hW
  · subst W
    exact side A oa ⟨q,hq⟩ offA regular traceA j hj (cl ▸ image_subset_range ..)
  · have he : W = B := hW
    subst W
    exact side B ob ⟨p,pB⟩ (disjoint_left.mpr fun x hx k => hx (traceA.symm.subset (Or.inr k)))
      regularB traceB g hg (by rw [gRange,clB]; intro x hx h; exact hx ((show x = q from h).symm ▸ hq))

/-- A circle embedded in a surface with punctured-plane charts omits a point.
Removing two points leaves the surface connected and disconnects the circle. -/
theorem exists_point_outside_circle_of_punctured_plane {T : Type*} [TopologicalSpace T]
    (atlas : ∀ p : T, ∃ j : Plane → T, Topology.IsOpenEmbedding j ∧ range j = {p}ᶜ)
    {K : Set T} (b : Circle ≃ₜ K) : ∃ p, p ∉ K := by
  classical
  by_contra! all
  let f (u : Circle) := (b u).val
  let g (x : T) := b.symm ⟨x,all x⟩
  have gf (u) : g (f u) = u := b.symm_apply_apply u
  have fg (x) : f (g x) = x := congrArg Subtype.val (b.apply_symm_apply _)
  have cg : Continuous g := b.symm.continuous.comp (continuous_id.subtype_mk _)
  obtain ⟨j,hj,ran⟩ := atlas (f 1)
  let m : Circle := ⟨-1,mem_sphere_zero_iff_norm.mpr (by simp)⟩
  let D := j ⁻¹' {f m}
  have finite : D.Finite := (finite_singleton _).preimage hj.injective.injOn
  have dim : 1 < Module.rank ℝ Plane := by rw [← Module.finrank_eq_rank' ℝ Plane]; norm_num
  have conn := finite.countable.isConnected_compl_of_one_lt_rank dim
  let t (x : Plane) := (g (j x)).val.im
  have ct : Continuous t := Complex.continuous_im.comp (continuous_subtype_val.comp (cg.comp hj.continuous))
  let P : Set ℝ := t '' Dᶜ
  have hit (u : Circle) (h : u ≠ 1) (k : u ≠ m) : u.val.im ∈ P := by
    have fi : Injective f := Subtype.val_injective.comp b.injective
    have mem : f u ∈ range j := ran.symm.subset (fun eq => h (fi eq))
    obtain ⟨x,hx⟩ := mem
    refine ⟨x,fun hx' => k (fi (hx.symm.trans (show j x = f m from hx'))),?_⟩
    change (g (j x)).val.im = u.val.im; rw [hx,gf]
  let i : Circle := ⟨Complex.I,mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
  let k : Circle := ⟨-Complex.I,mem_sphere_zero_iff_norm.mpr (by simp)⟩
  have hn : (-1 : ℝ) ∈ P := by
    have a := hit k (by intro h; have e := congrArg (fun u : Circle => u.val.im) h; norm_num [k] at e)
      (by intro h; have e := congrArg (fun u : Circle => u.val.im) h; norm_num [k,m] at e)
    simpa [k] using a
  have hp : (1 : ℝ) ∈ P := by
    have a := hit i (by intro h; have e := congrArg (fun u : Circle => u.val.im) h; norm_num [i] at e)
      (by intro h; have e := congrArg (fun u : Circle => u.val.im) h; norm_num [i,m] at e)
    exact a
  obtain ⟨x,hx,zero⟩ := (conn.image t ct.continuousOn).isPreconnected.ordConnected.out hn hp
    (show (0:ℝ) ∈ Icc (-1) 1 by constructor <;> norm_num)
  let u := g (j x)
  have im : u.val.im = 0 := zero
  have norm : ‖u.val‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
  have realPart : u.val.re * u.val.re = 1 := by
    have sq := Complex.sq_norm u.val
    rw [norm,Complex.normSq_apply,im] at sq; linarith
  have cases : u = 1 ∨ u = m := by
    rcases mul_self_eq_one_iff.mp realPart with h | h
    · exact Or.inl (Subtype.ext (Complex.ext h im))
    · exact Or.inr (Subtype.ext (Complex.ext (by simpa [m] using h) (by simpa [m] using im)))
  rcases cases with h | h
  · have eq : j x = f 1 := (fg _).symm.trans (congrArg f h)
    exact (ran.subset (mem_range_self x)) eq
  · exact hx ((fg _).symm.trans (congrArg f h))

/-- The two boundary arcs of a compact polygonal cell, distinguished by the
proposed endpoints of a crosscut. -/
structure PolygonalCellBoundary (C : Set Plane) (a b : Plane) where
  compact : IsCompact C
  first : Path a b
  second : Path a b
  first_injective : Injective first
  second_injective : Injective second
  first_polygonal : IsPolygonalPath first
  second_polygonal : IsPolygonalPath second
  rim : frontier C = range first ∪ range second
  meet : range first ∩ range second ⊆ {a,b}

/-- A sufficiently short ray from the start of a simple polygonal arc
cannot cross that arc and then leave it. -/
private theorem radial_contact {a b : Plane} (A : Path a b) (ia : Injective A)
    (pa : IsPolygonalPath A) :
    ∃ r > 0, ∀ x ∈ ball a r, ∀ s ∈ Ioc (0:ℝ) 1,
      AffineMap.lineMap a x s ∈ range A → x ∈ range A := by
  obtain ⟨n,t,h₀,h₁,edges⟩ := pa.exists_ordered_vertices
  have pos : 0 < n := by
    by_contra! h
    obtain rfl : n = 0 := by omega
    exact zero_ne_one (h₀.symm.trans h₁)
  let k : Fin n := ⟨0,pos⟩
  let u := t k.succ
  have start : t k.castSucc = 0 := h₀
  have hu : 0 < u := start ▸ t.strictMono (Fin.castSucc_lt_succ (i := k))
  have edge : A '' Icc 0 u = segment ℝ a (A u) := by
    simpa only [start,A.source] using edges k
  let tail := A '' Icc u 1
  have miss : a ∉ tail := by
    rintro ⟨v,hv,e⟩
    have zero := ia (e.trans A.source.symm)
    exact hu.not_ge (zero ▸ hv.1)
  obtain ⟨r,hr,avoid⟩ := Metric.isOpen_iff.mp
    ((isCompact_Icc.image A.continuous).isClosed.isOpen_compl) a miss
  have radius : r ≤ dist (A u) a := le_of_not_gt (fun h => avoid h ⟨u,⟨le_rfl,le_top⟩,rfl⟩)
  refine ⟨r,hr,?_⟩
  intro x hx s hs hit
  let z := AffineMap.lineMap a x s
  have za : Wbtw ℝ a z x := ⟨s,⟨hs.1.le,hs.2⟩,rfl⟩
  have hz : z ∈ ball a r := (convex_ball a r).segment_subset (mem_ball_self hr) hx za.mem_segment
  obtain ⟨v,hv⟩ := hit
  have early : v ≤ u := le_of_not_ge (fun h => avoid hz ⟨v,⟨h,le_top⟩,hv⟩)
  have zb : Wbtw ℝ a z (A u) := mem_segment_iff_wbtw.mp (edge ▸ ⟨v,⟨bot_le,early⟩,hv⟩)
  by_cases same : a = x
  · exact ⟨0,A.source.trans same⟩
  have nz : z -ᵥ a ≠ 0 := by
    intro h
    have e : AffineMap.lineMap a x s = AffineMap.lineMap a x (0 : ℝ) :=
      (vsub_eq_zero_iff_eq.mp h).trans (AffineMap.lineMap_apply_zero a x).symm
    exact hs.1.ne' (AffineMap.lineMap_injective ℝ same e)
  have ray := za.sameRay_vsub_left.symm.trans zb.sameRay_vsub_left (fun h => (nz h).elim)
  rcases wbtw_total_of_sameRay_vsub_left ray with before | after
  · exact image_subset_range _ _ (edge.symm ▸ before.mem_segment)
  · have long : dist (A u) a ≤ dist a x := segment_subset_closedBall_left a x after.mem_segment
    have short := (mem_ball.mp hx).trans_le radius
    exact (short.not_ge ((dist_comm a x) ▸ long)).elim

private theorem cell_spokes_at_start {C : Set Plane} {a b : Plane}
    (d : PolygonalCellBoundary C a b) :
    ∃ r > 0, ∀ x ∈ ball a r, x ∈ interior C → openSegment ℝ a x ⊆ interior C := by
  obtain ⟨r,hr,A⟩ := radial_contact d.first d.first_injective d.first_polygonal
  obtain ⟨s,hs,B⟩ := radial_contact d.second d.second_injective d.second_polygonal
  refine ⟨min r s,lt_min hr hs,?_⟩
  intro x hx inside
  let S := AffineMap.lineMap a x '' Ioc (0:ℝ) 1
  have conn : IsPreconnected S := isPreconnected_Ioc.image _
    AffineMap.lineMap_continuous.continuousOn
  have tip : x ∈ S := ⟨1,⟨zero_lt_one,le_rfl⟩,AffineMap.lineMap_apply_one a x⟩
  have avoids : Disjoint S (frontier C) := by
    apply disjoint_left.mpr
    rintro z ⟨t,ht,rfl⟩ h
    have onRim : x ∈ frontier C := by
      rw [d.rim] at h ⊢
      exact h.elim (fun h => Or.inl (A x (ball_subset_ball (min_le_left _ _) hx) t ht h))
        (fun h => Or.inr (B x (ball_subset_ball (min_le_right _ _) hx) t ht h))
    exact onRim.2 inside
  apply Subset.trans _ (SimplePolygonVertices.interior_of_frontier conn d.compact.isClosed avoids ⟨x,tip,inside⟩)
  rw [openSegment_eq_image_lineMap]
  exact image_mono Ioo_subset_Ioc_self

private theorem cell_spokes_at_end {C : Set Plane} {a b : Plane}
    (d : PolygonalCellBoundary C a b) :
    ∃ r > 0, ∀ x ∈ ball b r, x ∈ interior C → openSegment ℝ b x ⊆ interior C := by
  apply cell_spokes_at_start (b := a)
  exact {
    compact := d.compact
    first := d.first.symm
    second := d.second.symm
    first_injective := fun _ _ h => unitInterval.symm_bijective.injective (d.first_injective h)
    second_injective := fun _ _ h => unitInterval.symm_bijective.injective (d.second_injective h)
    first_polygonal := reverse_polygonal _ d.first_polygonal
    second_polygonal := reverse_polygonal _ d.second_polygonal
    rim := by simpa only [Path.symm_range] using d.rim
    meet := by simpa only [Path.symm_range,pair_comm b a] using d.meet }
/-- Uniformly approximate an arbitrary continuous proper crosscut inside a
polygonal cell, including at a reflex corner. Prescribe a lower bound on
the dyadic interpolation depth. -/
theorem uniform_polygonal_cell_crosscut_approx {x y : Plane} (c : Path x y) (ic : Injective c)
    {D : Set Plane} (d : PolygonalCellBoundary D x y)
    (ins : ∀ t ∈ Ioo (0:unitInterval) 1, c t ∈ interior D) {ε : ℝ} (pos : 0 < ε) (depth : ℕ) :
    ∃ (m : ℕ) (q : Path x y), depth ≤ m ∧ IsPolygonalPath q ∧ Injective q ∧
      (∀ t ∈ Ioo (0:unitInterval) 1, q t ∈ interior D) ∧ (∀ t, dist (q t) (c t) < ε) ∧
      ∀ (j : ℕ) (t : unitInterval), t.val = (j : ℝ)/(2:ℝ)^m → q t = c t := by
  apply approximate_simple_crosscut c ic _ ins pos depth
  intro t
  by_cases zero : t = 0
  · rw [zero,c.source]; exact cell_spokes_at_start d
  by_cases one : t = 1
  · rw [one,c.target]; exact cell_spokes_at_end d
  exact interior_spokes (ins t ⟨lt_of_le_of_ne bot_le (Ne.symm zero),lt_of_le_of_ne le_top one⟩)

/-- Subdivision into two closed disks, with the crosscut as their
entire intersection. The two charts identify the specified boundary arcs. -/
theorem split_polygonal_cell {a b : Plane} {C : Set Plane} (d : PolygonalCellBoundary C a b)
    (p : Path a b) (ip : Injective p) (pp : IsPolygonalPath p)
    (pin : ∀ t ∈ Ioo (0:unitInterval) 1, p t ∈ interior C) :
    ∃ H J : Plane ≃ₜ Plane,
      H '' closedBall 0 1 ∪ J '' closedBall 0 1 = C ∧
      H '' closedBall 0 1 ∩ J '' closedBall 0 1 = range p ∧
      H '' sphere 0 1 = range p ∪ range d.first ∧ J '' sphere 0 1 = range p ∪ range d.second := by
  obtain ⟨u,hu,hu'⟩ := exists_between (show (0:unitInterval) < 1 from zero_lt_one)
  have cell := cell_of_arc_rim d.compact ⟨p u,pin u ⟨hu,hu'⟩⟩ d.first d.second
    d.first_injective d.second_injective d.rim d.meet
  obtain ⟨H,h⟩ := chart_of_two_arcs d.first d.first_injective d.first_polygonal p ip pp
    (crosscut_contacts p pin (d.rim ▸ subset_union_left))
  obtain ⟨J,j⟩ := chart_of_two_arcs d.second d.second_injective d.second_polygonal p ip pp
    (crosscut_contacts p pin (d.rim ▸ subset_union_right))
  obtain ⟨cover,meet⟩ := split_along_arc cell d.first_injective d.meet p pin (h ▸ chart_disk_side H) (j ▸ chart_disk_side J)
  exact ⟨H,J,cover,meet,h,j⟩

/-- Replace one simple polygonal crosscut by another in a compact
polygonal cell. They have common endpoints and their interiors lie in the
open cell. The homeomorphism matches every parameter and fixes the entire
complement of the open cell. The two crosscuts may intersect each other. -/
theorem match_polygonal_crosscuts {a b : Plane} {C : Set Plane}
    (d : PolygonalCellBoundary C a b) (p q : Path a b)
    (ip : Injective p) (iq : Injective q) (pp : IsPolygonalPath p) (pq : IsPolygonalPath q)
    (pin : ∀ t ∈ Ioo (0:unitInterval) 1, p t ∈ interior C)
    (qin : ∀ t ∈ Ioo (0:unitInterval) 1, q t ∈ interior C) :
    ∃ H : Plane ≃ₜ Plane, (∀ t, H (p t) = q t) ∧
      (∀ z ∉ interior C, H z = z) ∧ ∀ z, dist (H z) z ≤ diam C ∧ dist (H.symm z) z ≤ diam C := by
  obtain ⟨compact,A,B,ia,ib,pa,pb,rim,ends⟩ := d
  obtain ⟨u,hu,hu'⟩ := exists_between (show (0:unitInterval) < 1 from zero_lt_one)
  have cell := cell_of_arc_rim compact ⟨p u,pin u ⟨hu,hu'⟩⟩ A B ia ib rim ends
  have af : range A ⊆ frontier C := rim ▸ subset_union_left
  have bf : range B ⊆ frontier C := rim ▸ subset_union_right
  obtain ⟨F,L,l,fl,fp,fa⟩ := align_side p q A ip iq ia pp pq pa (crosscut_contacts p pin af) (crosscut_contacts q qin af)
  obtain ⟨G,R,r,gr,gp,gb⟩ := align_side p q B ip iq ib pp pq pb (crosscut_contacts p pin bf) (crosscut_contacts q qin bf)
  obtain ⟨cover,meet⟩ := split_along_arc cell ia ends p pin l r
  obtain ⟨cover',meet'⟩ := split_along_arc cell ia ends q qin fl gr
  have ic {D S : Set Plane} (e : D ∪ S = C) : D ⊆ C := e ▸ subset_union_left
  have jc {D S : Set Plane} (e : D ∪ S = C) : S ⊆ C := e ▸ subset_union_right
  have gp' (t) : G.symm (q t) = p t := G.symm_apply_eq.mpr (gp t).symm
  have fp' (t) : F.symm (q t) = p t := F.symm_apply_eq.mpr (fp t).symm
  obtain ⟨f,fL,fR,fE⟩ := paste_on_cell l.compact.isClosed r.compact.isClosed cover F G
    (fun z hz => by obtain ⟨t,rfl⟩ := meet.subset hz; exact (fp t).trans (gp t).symm)
    (outer_fixed l (ic cover) pin F fp fa) (outer_fixed r (jc cover) pin G gp gb)
  obtain ⟨g,gL,gR,gE⟩ := paste_on_cell fl.compact.isClosed gr.compact.isClosed cover' F.symm G.symm
    (fun z hz => by obtain ⟨t,rfl⟩ := meet'.subset hz; exact (fp' t).trans (gp' t).symm)
    (outer_fixed fl (ic cover') qin F.symm fp' (fun t => F.symm_apply_eq.mpr (fa t).symm))
    (outer_fixed gr (jc cover') qin G.symm gp' (fun t => G.symm_apply_eq.mpr (gb t).symm))
  let H : Plane ≃ₜ Plane := {
    toFun := f
    invFun := g
    continuous_toFun := f.continuous
    continuous_invFun := g.continuous
    left_inv := by
      intro z
      by_cases h : z ∈ C
      · rcases cover.symm.subset h with hl | hr
        · rw [fL hl,gL (mem_image_of_mem F hl),F.symm_apply_apply]
        · rw [fR hr,gR (mem_image_of_mem G hr),G.symm_apply_apply]
      · have hz : z ∉ interior C := fun hi => h (interior_subset hi)
        change g (f z) = z
        rw [fE hz]; exact gE hz
    right_inv := by
      intro z
      by_cases h : z ∈ C
      · rcases cover'.symm.subset h with ⟨w,hw,rfl⟩ | ⟨w,hw,rfl⟩
        · rw [gL (mem_image_of_mem F hw),F.symm_apply_apply,fL hw]
        · rw [gR (mem_image_of_mem G hw),G.symm_apply_apply,fR hw]
      · have hz : z ∉ interior C := fun hi => h (interior_subset hi)
        change f (g z) = z
        rw [gE hz]; exact fE hz }
  have fix : ∀ z ∉ interior C, H z = z := fun _ h => fE h
  have bound (z : Plane) : dist (H z) z ≤ diam C := by
    by_cases hz : z ∈ interior C
    · have stays : H z ∈ interior C := by
        by_contra out
        exact out ((H.injective (fix _ out)).symm ▸ hz)
      exact dist_le_diam_of_mem compact.isBounded (interior_subset stays) (interior_subset hz)
    · simpa only [fix z hz,dist_self] using (diam_nonneg : 0 ≤ diam C)
  refine ⟨H,fun t => (fL (show p t ∈ L from (meet.symm.subset (mem_range_self t)).1)).trans (fp t),fix,
    fun z => ⟨bound z,?_⟩⟩
  simpa only [H.apply_symm_apply,dist_comm z] using bound (H.symm z)

/-- Adjust a chart on a finite family of crosscuts. The diameters of the
cells control the chart adjustment, and the diameters of their preimages
under the old chart control the adjustment of its inverse. -/
theorem refine_chart_on_crosscuts {ι : Type*} [Finite ι] (T : Plane ≃ₜ Plane)
    (C : ι → Set Plane) (a b : ι → Plane) (d : ∀ i, PolygonalCellBoundary (C i) (a i) (b i))
    (p q : (i : ι) → Path (a i) (b i))
    (hp : ∀ i, Injective (p i) ∧ IsPolygonalPath (p i) ∧
      ∀ t ∈ Ioo (0 : unitInterval) 1, p i t ∈ interior (C i))
    (hq : ∀ i, Injective (q i) ∧ IsPolygonalPath (q i) ∧
      ∀ t ∈ Ioo (0 : unitInterval) 1, q i t ∈ interior (C i))
    (dis : ∀ i j, i ≠ j → Disjoint (interior (C i)) (interior (C j)))
    {ε η : ℝ} (he : 0 ≤ ε) (hn : 0 ≤ η)
    (target : ∀ i, diam (C i) ≤ ε) (source : ∀ i, diam (T.symm '' C i) ≤ η) :
    ∃ T' : Plane ≃ₜ Plane, (∀ i t, T' (T.symm (p i t)) = q i t) ∧
      (∀ x, T x ∉ ⋃ i, interior (C i) → T' x = T x) ∧
      ∀ x, dist (T' x) (T x) ≤ ε ∧ dist (T'.symm x) (T.symm x) ≤ η := by
  classical
  choose J path fix move using fun i => match_polygonal_crosscuts (d i) (p i) (q i)
    (hp i).1 (hq i).1 (hp i).2.1 (hq i).2.1 (hp i).2.2 (hq i).2.2
  obtain ⟨H,agree,out⟩ := combine_disjoint_moves (fun i => interior (C i)) dis J fix
  refine ⟨T.trans H, ?_, fun x hx => out (T x) hx, fun x => ⟨?_,?_⟩⟩
  · intro i t
    have e : EqOn (H ∘ p i) (q i) (Ioo 0 1) := fun u hu =>
      (agree i _ ((hp i).2.2 u hu)).trans (path i u)
    have ec := e.closure (H.continuous.comp (p i).continuous) (q i).continuous
    rw [closure_Ioo (zero_ne_one : (0 : unitInterval) ≠ 1)] at ec
    simpa only [Homeomorph.trans_apply,T.apply_symm_apply] using
      (show H (p i t) = q i t from ec ⟨bot_le,le_top⟩)
  · change dist (H (T x)) (T x) ≤ ε
    by_cases h : T x ∈ ⋃ i, interior (C i)
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      rw [agree i _ hi]
      exact ((move i _).1).trans (target i)
    · simpa only [out _ h,dist_self] using he
  · change dist (T.symm (H.symm x)) (T.symm x) ≤ η
    by_cases h : x ∈ ⋃ i, interior (C i)
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      have back : (J i).symm x ∈ interior (C i) := by
        by_contra bad
        have e : x = (J i).symm x := ((J i).apply_symm_apply x).symm.trans (fix i _ bad)
        exact bad (e ▸ hi)
      have same : H ((J i).symm x) = x := (agree i _ back).trans ((J i).apply_symm_apply x)
      rw [H.symm_apply_eq.mpr same.symm]
      exact (dist_le_diam_of_mem ((d i).compact.image T.symm.continuous).isBounded
        (mem_image_of_mem T.symm (interior_subset back))
        (mem_image_of_mem T.symm (interior_subset hi))).trans (source i)
    · have fixed : H.symm x = x := H.symm_apply_eq.mpr (out x h).symm
      simpa only [fixed,dist_self] using hn

/-- In polygonal cells the target crosscuts may be arbitrary continuous
embedded arcs. Achieve any prescribed parameter-wise accuracy, interpolating
a dyadic mesh exactly, with the same global bounds on the chart and inverse. -/
theorem refine_chart_toward_continuous_crosscuts {ι : Type*} [Finite ι] (T : Plane ≃ₜ Plane)
    (C : ι → Set Plane) (a b : ι → Plane) (d : ∀ i, PolygonalCellBoundary (C i) (a i) (b i))
    (p c : (i : ι) → Path (a i) (b i))
    (hp : ∀ i, Injective (p i) ∧ IsPolygonalPath (p i) ∧
      ∀ t ∈ Ioo (0 : unitInterval) 1, p i t ∈ interior (C i))
    (hc : ∀ i, Injective (c i) ∧ ∀ t ∈ Ioo (0 : unitInterval) 1, c i t ∈ interior (C i))
    (dis : ∀ i j, i ≠ j → Disjoint (interior (C i)) (interior (C j)))
    {ε η δ : ℝ} (he : 0 ≤ ε) (hn : 0 ≤ η) (hd : 0 < δ) (depth : ℕ)
    (target : ∀ i, diam (C i) ≤ ε) (source : ∀ i, diam (T.symm '' C i) ≤ η) :
    ∃ (T' : Plane ≃ₜ Plane) (m : ι → ℕ), (∀ i, depth ≤ m i) ∧
      (∀ i t, dist (T' (T.symm (p i t))) (c i t) < δ) ∧
      (∀ i (j : ℕ) (t : unitInterval), t.val = (j : ℝ)/(2:ℝ)^(m i) → T' (T.symm (p i t)) = c i t) ∧
      (∀ x, T x ∉ ⋃ i, interior (C i) → T' x = T x) ∧
      ∀ x, dist (T' x) (T x) ≤ ε ∧ dist (T'.symm x) (T.symm x) ≤ η := by
  classical
  choose m q level poly inj inside near marks using fun i =>
    uniform_polygonal_cell_crosscut_approx (c i) (hc i).1 (d i) (hc i).2 hd depth
  obtain ⟨T',matchArc,fixed,move⟩ := refine_chart_on_crosscuts T C a b d p q hp
    (fun i => ⟨inj i,poly i,inside i⟩) dis he hn target source
  exact ⟨T',m,level,fun i t => (matchArc i t).symm ▸ near i t,
    fun i j t h => (matchArc i t).trans (marks i j t h),fixed,move⟩

open Filter in
private theorem summable_step_limit (F : ℕ → Plane → Plane) (d : ℕ → ℝ) (sd : Summable d)
    (inc : ∀ n x, dist (F n x) (F (n+1) x) ≤ d n) :
    ∃ f : Plane → Plane, TendstoUniformly F f atTop := by
  have point (x : Plane) : ∃ y : Plane, Tendsto (fun n => F n x) atTop (𝓝 y) :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable d (fun n => inc n x) sd)
  choose f hf using point
  refine ⟨f,Metric.tendstoUniformly_iff.mpr ?_⟩
  intro ε pos
  filter_upwards [(tendsto_sum_nat_add d).eventually_lt_const pos] with n bound x
  have tail := dist_le_tsum_of_dist_le_of_tendsto d (fun k => inc k x) sd (hf x) n
  rw [dist_comm]
  exact tail.trans_lt (by simpa only [Nat.add_comm n] using bound)

open Filter in
/-- Summable bounds for successive chart changes, in both directions, give
uniform convergence on the plane to a homeomorphism and its inverse. -/
theorem limit_of_summable_chart_changes (T : ℕ → Plane ≃ₜ Plane) {e h : ℕ → ℝ}
    (se : Summable e) (sh : Summable h)
    (step : ∀ n x, dist (T (n+1) x) (T n x) ≤ e n ∧
      dist ((T (n+1)).symm x) ((T n).symm x) ≤ h n) :
    ∃ H : Plane ≃ₜ Plane, TendstoUniformly (fun n x => T n x) H atTop ∧
      TendstoUniformly (fun n x => (T n).symm x) H.symm atTop := by
  obtain ⟨f,hf⟩ := summable_step_limit (fun n x => T n x) e se (fun n x => by rw [dist_comm]; exact (step n x).1)
  obtain ⟨g,hg⟩ := summable_step_limit (fun n x => (T n).symm x) h sh (fun n x => by rw [dist_comm]; exact (step n x).2)
  have cf := hf.continuous (Frequently.of_forall fun n => (T n).continuous)
  have cg := hg.continuous (Frequently.of_forall fun n => (T n).symm.continuous)
  let H : Plane ≃ₜ Plane := {
    toFun := f
    invFun := g
    continuous_toFun := cf
    continuous_invFun := cg
    left_inv := fun x => tendsto_nhds_unique (hg.tendsto_comp cg.continuousAt (hf.tendsto_at x))
      (by simpa only [Homeomorph.symm_apply_apply] using (tendsto_const_nhds (x := x) (f := atTop)))
    right_inv := fun x => tendsto_nhds_unique (hf.tendsto_comp cf.continuousAt (hg.tendsto_at x))
      (by simpa only [Homeomorph.apply_symm_apply] using (tendsto_const_nhds (x := x) (f := atTop))) }
  exact ⟨H,hf,hg⟩

open Filter in
/-- Pointwise convergence to the prescribed circle parametrization suffices
once the forward and inverse chart changes are summably small. -/
theorem extend_boundary_of_summable_chart_changes {K : Set Plane}
    (b : ↥(sphere (0:Plane) 1) ≃ₜ ↥K) (T : ℕ → Plane ≃ₜ Plane) {e h : ℕ → ℝ}
    (se : Summable e) (sh : Summable h)
    (step : ∀ n x, dist (T (n+1) x) (T n x) ≤ e n ∧
      dist ((T (n+1)).symm x) ((T n).symm x) ≤ h n)
    (rim : ∀ z : ↥(sphere (0:Plane) 1), Tendsto (fun n => T n z.val) atTop (𝓝 (b z).val)) :
    ∃ H : Plane ≃ₜ Plane, ∀ z : ↥(sphere (0:Plane) 1), H z.val = (b z).val := by
  obtain ⟨H,converges,_⟩ := limit_of_summable_chart_changes T se sh step
  exact ⟨H,fun z => tendsto_nhds_unique (converges.tendsto_at z.val) (rim z)⟩

end PolygonalCrosscuts

end PolygonVertices

end GraphFormalization.Whitney.FaceOrbit.FaceRealization

end
