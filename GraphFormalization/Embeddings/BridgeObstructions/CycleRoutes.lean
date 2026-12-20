import GraphFormalization.Embeddings.BridgeObstructions.ConflictTriangles

/-!
# Routes for five-cycles in the bridge conflict graph

We construct subdivisions of `K₃,₃` from five crossing routes, first for ten
distinct endpoints and then for configurations with shared endpoints.
Further attachment patterns are treated in `FiveCycleCases`.
-/

section

set_option maxHeartbeats 200000000

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor

variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- The ten-distinct-endpoint realization of a five-cycle of crossing
bridge routes contains a subdivision of `K₃,₃`.

The cyclic endpoint word is

  0, 1, 4, 0, 3, 4, 2, 3, 1, 2,

so the five bridge routes are 0--3, 1--8, 6--9, 4--7, 2--5.
Their crossing graph is the five-cycle
0--1--2--3--4--0. -/
theorem hasTopologicalMinor_K33_of_ten_point_C5
    (f : Fin 10 ↪o Fin C.walk.length)
    (B : Fin 5 ↪ C.Bridge)
    (h03 : C.vertexAt (f 0) ∈ (B 0).attachments ∧
      C.vertexAt (f 3) ∈ (B 0).attachments)
    (h18 : C.vertexAt (f 1) ∈ (B 1).attachments ∧
      C.vertexAt (f 8) ∈ (B 1).attachments)
    (h69 : C.vertexAt (f 6) ∈ (B 2).attachments ∧
      C.vertexAt (f 9) ∈ (B 2).attachments)
    (h47 : C.vertexAt (f 4) ∈ (B 3).attachments ∧
      C.vertexAt (f 7) ∈ (B 3).attachments)
    (h25 : C.vertexAt (f 2) ∈ (B 4).attachments ∧
      C.vertexAt (f 5) ∈ (B 4).attachments) :
    HasTopologicalMinor G K33 := by
  classical

  let a : Fin 10 ↪ V := f.toEmbedding.trans C.vertexAt
  have ha (i : Fin 10) : a i ∈ C.vertices :=
    C.vertexAt_mem (f i)
  have hne (i j : Fin 10) (h : i ≠ j) : a i ≠ a j :=
    a.injective.ne h

  let P0 := (B 0).route h03.1 h03.2 (hne 0 3 (by decide))
  let P1 := (B 1).route h18.1 h18.2 (hne 1 8 (by decide))
  let P2 := (B 2).route h69.1 h69.2 (hne 6 9 (by decide))
  let P3 := (B 3).route h47.1 h47.2 (hne 4 7 (by decide))
  let P4 := (B 4).route h25.1 h25.2 (hne 2 5 (by decide))

  let A01 := C.forwardArc (f 0) (f 1) (f.monotone (by decide))
  let A12 := C.forwardArc (f 1) (f 2) (f.monotone (by decide))
  let A23 := C.forwardArc (f 2) (f 3) (f.monotone (by decide))
  let A34 := C.forwardArc (f 3) (f 4) (f.monotone (by decide))
  let A45 := C.forwardArc (f 4) (f 5) (f.monotone (by decide))
  let A56 := C.forwardArc (f 5) (f 6) (f.monotone (by decide))
  let A78 := C.forwardArc (f 7) (f 8) (f.monotone (by decide))
  let A90 := C.wrapArc (f 9) (f 0)

  /- The path through bridge 2 joins branch vertices 0 and 5:
       0 --cycle--> 9 --P₂--> 6 --cycle--> 5. -/
  have hA90P2 {x : V}
      (hxA : x ∈ A90.reverse.support)
      (hxP : x ∈ P2.walk.reverse.support) :
      x = a 9 := by
    have hxA' : x ∈ A90.support := by
      simpa only [Walk.support_reverse, List.mem_reverse] using hxA
    have hxP' : x ∈ P2.walk.support := by
      simpa only [Walk.support_reverse, List.mem_reverse] using hxP
    have hxC : x ∈ C.vertices := by
      obtain ⟨t, _, ht⟩ := C.mem_wrapArc_support hxA'
      exact ht ▸ C.vertexAt_mem t
    rcases (P2.on_cycle_iff_endpoint hxP').mp hxC with h6 | h9
    · subst x
      obtain ⟨t, ht, he⟩ := C.mem_wrapArc_support hxA'
      have ht6 : t = f 6 := by
        apply C.vertexAt.injective
        simpa [a] using he
      subst t
      rcases ht with ht | ht
      · exact (not_le_of_gt
          (f.strictMono (show (6 : Fin 10) < 9 by decide)) ht).elim
      · exact (not_le_of_gt
          (f.strictMono (show (0 : Fin 10) < 6 by decide)) ht).elim
    · exact h9

  let U1 := A90.reverse.append P2.walk.reverse

  have hU1 : U1.IsPath := by
    apply
      (C.wrapArc_isPath
        (f.strictMono (show (0 : Fin 10) < 9 by decide))).reverse
        |>.append_of_common_eq P2.isPath.reverse
    intro x hxA hxP
    exact hA90P2 hxA hxP

  have hU1A56 {x : V}
      (hxU : x ∈ U1.support)
      (hxA : x ∈ A56.reverse.support) :
      x = a 6 := by
    have hxA' : x ∈ A56.support := by
      simpa only [Walk.support_reverse, List.mem_reverse] using hxA
    rcases (Walk.mem_support_append_iff _ _).mp hxU with hx90 | hxP2
    · have hx90' : x ∈ A90.support := by
        simpa only [Walk.support_reverse, List.mem_reverse] using hx90
      obtain ⟨s, hs, hse⟩ := C.mem_wrapArc_support hx90'
      obtain ⟨t, h5t, ht6, hte⟩ :=
        C.mem_forwardArc_support _ hxA'
      have hst : s = t :=
        C.vertexAt.injective (hse.trans hte.symm)
      subst t
      rcases hs with hs | hs
      · exact (not_le_of_gt
          (lt_of_le_of_lt ht6
            (f.strictMono (show (6 : Fin 10) < 9 by decide))) hs).elim
      · exact (not_le_of_gt
          (lt_of_lt_of_le
            (f.strictMono (show (0 : Fin 10) < 5 by decide)) h5t) hs).elim
    · have hxP2' : x ∈ P2.walk.support := by
        simpa only [Walk.support_reverse, List.mem_reverse] using hxP2
      have hxC : x ∈ C.vertices := by
        obtain ⟨t, _, _, he⟩ := C.mem_forwardArc_support _ hxA'
        exact he ▸ C.vertexAt_mem t
      rcases (P2.on_cycle_iff_endpoint hxP2').mp hxC with h6 | h9
      · exact h6
      · subst x
        obtain ⟨t, _, ht6, he⟩ :=
          C.mem_forwardArc_support _ hxA'
        have ht9 : t = f 9 := by
          apply C.vertexAt.injective
          simpa [a] using he
        subst t
        exact (not_le_of_gt
          (f.strictMono (show (6 : Fin 10) < 9 by decide)) ht6).elim

  let U := U1.append A56.reverse

  have hU : U.IsPath := by
    apply hU1.append_of_common_eq
      (C.forwardArc_isPath (f 5) (f 6)
        (f.monotone (by decide))).reverse
    intro x hxU hxA
    exact hU1A56 hxU hxA

  /- The other long path joins branch vertices 1 and 4:
       1 --P₁--> 8 --cycle--> 7 --P₃--> 4. -/
  have hP1A78 {x : V}
      (hxP : x ∈ P1.walk.support)
      (hxA : x ∈ A78.reverse.support) :
      x = a 8 := by
    have hxA' : x ∈ A78.support := by
      simpa only [Walk.support_reverse, List.mem_reverse] using hxA
    have hxC : x ∈ C.vertices := by
      obtain ⟨t, _, _, he⟩ := C.mem_forwardArc_support _ hxA'
      exact he ▸ C.vertexAt_mem t
    rcases (P1.on_cycle_iff_endpoint hxP).mp hxC with h1 | h8
    · subst x
      obtain ⟨t, h7t, _, he⟩ :=
        C.mem_forwardArc_support _ hxA'
      have ht1 : t = f 1 := by
        apply C.vertexAt.injective
        simpa [a] using he
      subst t
      exact (not_le_of_gt
        (f.strictMono (show (1 : Fin 10) < 7 by decide)) h7t).elim
    · exact h8

  let V1 := P1.walk.append A78.reverse

  have hV1 : V1.IsPath := by
    apply P1.isPath.append_of_common_eq
      (C.forwardArc_isPath (f 7) (f 8)
        (f.monotone (by decide))).reverse
    intro x hxP hxA
    exact hP1A78 hxP hxA

  have h13B : B 1 ≠ B 3 :=
    fun h => (show (1 : Fin 5) ≠ 3 by decide) (B.injective h)

  have hP1P3 {x : V}
      (hx1 : x ∈ P1.walk.support)
      (hx3 : x ∈ P3.walk.support) :
      False := by
    by_cases hxC : x ∈ C.vertices
    · rcases (P1.on_cycle_iff_endpoint hx1).mp hxC with h1 | h8
      <;> rcases (P3.on_cycle_iff_endpoint hx3).mp hxC with h4 | h7
      · apply hne 1 4 (by decide)
        simpa [a] using h1.symm.trans h4
      · apply hne 1 7 (by decide)
        simpa [a] using h1.symm.trans h7
      · apply hne 8 4 (by decide)
        simpa [a] using h8.symm.trans h4
      · apply hne 8 7 (by decide)
        simpa [a] using h8.symm.trans h7
    · have hx1I : x ∈ (B 1).interior :=
        P1.internal_mem x hx1
          (fun h => hxC (h.symm ▸ ha 1))
          (fun h => hxC (h.symm ▸ ha 8))
      have hx3I : x ∈ (B 3).interior :=
        P3.internal_mem x hx3
          (fun h => hxC (h.symm ▸ ha 4))
          (fun h => hxC (h.symm ▸ ha 7))
      exact Set.disjoint_left.mp
        (Bridge.interiors_disjoint h13B) hx1I hx3I

  have hV1P3 {x : V}
      (hxV : x ∈ V1.support)
      (hxP : x ∈ P3.walk.reverse.support) :
      x = a 7 := by
    have hxP' : x ∈ P3.walk.support := by
      simpa only [Walk.support_reverse, List.mem_reverse] using hxP
    rcases (Walk.mem_support_append_iff _ _).mp hxV with hx1 | hx78
    · exact (hP1P3 hx1 hxP').elim
    · have hx78' : x ∈ A78.support := by
        simpa only [Walk.support_reverse, List.mem_reverse] using hx78
      have hxC : x ∈ C.vertices := by
        obtain ⟨t, _, _, he⟩ :=
          C.mem_forwardArc_support _ hx78'
        exact he ▸ C.vertexAt_mem t
      rcases (P3.on_cycle_iff_endpoint hxP').mp hxC with h4 | h7
      · subst x
        obtain ⟨t, h7t, _, he⟩ :=
          C.mem_forwardArc_support _ hx78'
        have ht4 : t = f 4 := by
          apply C.vertexAt.injective
          simpa [a] using he
        subst t
        exact (not_le_of_gt
          (f.strictMono (show (4 : Fin 10) < 7 by decide)) h7t).elim
      · exact h7

  let Vp := V1.append P3.walk.reverse

  have hV : Vp.IsPath := by
    apply hV1.append_of_common_eq P3.isPath.reverse
    intro x hxV hxP
    exact hV1P3 hxV hxP

  /- The nine K₃,₃ paths use eight cycle gaps, five bridge interiors,
  and the four joining vertices 9,6,8,7. -/
  let g : Fin 8 ↪ Fin 10 :=
    ⟨![0, 1, 2, 3, 4, 5, 7, 9], by decide⟩
  let jn : Fin 4 ↪ Fin 10 :=
    ⟨![9, 6, 8, 7], by decide⟩

  let region (t : Fin 17) (x : V) : Prop :=
    if ht : t.val < 8 then
      ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧ C.vertexAt k = x
    else if ht' : t.val < 13 then
      x ∈ (B ⟨t.val - 8, by omega⟩).interior
    else
      x = a (jn ⟨t.val - 13, by have := t.isLt; omega⟩)

  have gap_on_cycle {s : Fin 10} {x : V}
      (hx : ∃ k, C.Gap f s k ∧ C.vertexAt k = x) :
      x ∈ C.vertices := by
    obtain ⟨k, _, rfl⟩ := hx
    exact C.vertexAt_mem k

  have gap_avoids {s : Fin 10} {x : V}
      (hx : ∃ k, C.Gap f s k ∧ C.vertexAt k = x)
      (r : Fin 10) :
      x ≠ a r := by
    rintro rfl
    obtain ⟨k, hk, he⟩ := hx
    apply C.gap_avoids_marked f s r hk
    apply C.vertexAt.injective
    simpa [a] using he

  have hdisj {t u : Fin 17} (htu : t ≠ u) {x : V}
      (htx : region t x) (hux : region u x) :
      False := by
    by_cases ht8 : t.val < 8
    · have htxG :
          ∃ k, C.Gap f (g ⟨t.val, ht8⟩) k ∧
            C.vertexAt k = x := by
        simpa [region, ht8] using htx
      by_cases hu8 : u.val < 8
      · have huxG :
            ∃ k, C.Gap f (g ⟨u.val, hu8⟩) k ∧
              C.vertexAt k = x := by
          simpa [region, hu8] using hux
        obtain ⟨k, hk, hkx⟩ := htxG
        obtain ⟨l, hl, hlx⟩ := huxG
        have hkl : k = l :=
          C.vertexAt.injective (hkx.trans hlx.symm)
        subst l
        have hgu :
            g ⟨t.val, ht8⟩ ≠ g ⟨u.val, hu8⟩ := by
          intro he
          have hv : t.val = u.val := by
            simpa using congrArg Fin.val (g.injective he)
          exact htu (Fin.ext hv)
        exact C.gap_disjoint f hgu hk hl
      · by_cases hu13 : u.val < 13
        · have huxI :
              x ∈ (B ⟨u.val - 8, by omega⟩).interior := by
            simpa [region, hu8, hu13] using hux
          exact
            (B _).interior_not_on_cycle huxI
              (gap_on_cycle htxG)
        · have huxJ :
              x = a (jn ⟨u.val - 13,
                by have := u.isLt; omega⟩) := by
            simpa [region, hu8, hu13] using hux
          exact (gap_avoids htxG _) huxJ

    · by_cases ht13 : t.val < 13
      · have htxI :
            x ∈ (B ⟨t.val - 8, by omega⟩).interior := by
          simpa [region, ht8, ht13] using htx
        by_cases hu8 : u.val < 8
        · have huxG :
              ∃ k, C.Gap f (g ⟨u.val, hu8⟩) k ∧
                C.vertexAt k = x := by
            simpa [region, hu8] using hux
          exact
            (B _).interior_not_on_cycle htxI
              (gap_on_cycle huxG)
        · by_cases hu13 : u.val < 13
          · have huxI :
                x ∈ (B ⟨u.val - 8, by omega⟩).interior := by
              simpa [region, hu8, hu13] using hux
            have hB :=
              B.injective
                (Bridge.eq_of_common_interior htxI huxI)
            have hv := congrArg Fin.val hB
            apply htu
            apply Fin.ext
            change t.val = u.val
            change t.val - 8 = u.val - 8 at hv
            omega
          · have huxJ :
                x = a (jn ⟨u.val - 13,
                  by have := u.isLt; omega⟩) := by
              simpa [region, hu8, hu13] using hux
            exact
              (B _).interior_not_on_cycle htxI
                (huxJ ▸ ha _)

      · have htxJ :
            x = a (jn ⟨t.val - 13,
              by have := t.isLt; omega⟩) := by
          simpa [region, ht8, ht13] using htx
        by_cases hu8 : u.val < 8
        · have huxG :
              ∃ k, C.Gap f (g ⟨u.val, hu8⟩) k ∧
                C.vertexAt k = x := by
            simpa [region, hu8] using hux
          exact (gap_avoids huxG _) htxJ
        · by_cases hu13 : u.val < 13
          · have huxI :
                x ∈ (B ⟨u.val - 8, by omega⟩).interior := by
              simpa [region, hu8, hu13] using hux
            exact
              (B _).interior_not_on_cycle huxI
                (htxJ ▸ ha _)
          · have huxJ :
                x = a (jn ⟨u.val - 13,
                  by have := u.isLt; omega⟩) := by
              simpa [region, hu8, hu13] using hux
            have hj :
                (⟨t.val - 13,
                    by have := t.isLt; omega⟩ : Fin 4) =
                  ⟨u.val - 13,
                    by have := u.isLt; omega⟩ := by
              apply jn.injective
              apply a.injective
              exact htxJ.symm.trans huxJ
            have hv := congrArg Fin.val hj
            apply htu
            apply Fin.ext
            change t.val = u.val
            change t.val - 13 = u.val - 13 at hv
            omega

  let ix : Fin 3 ⊕ Fin 3 ↪ Fin 10 :=
    { toFun := Sum.elim ![0, 2, 4] ![1, 3, 5]
      inj' := by decide }

  let b : Fin 3 ⊕ Fin 3 ↪ V := ix.trans a

  have hix_lt_six (z : Fin 3 ⊕ Fin 3) : (ix z).val < 6 := by
    rcases z with z | z
    · fin_cases z <;> decide
    · fin_cases z <;> decide

  have hjn_ge_six (r : Fin 4) : 6 ≤ (jn r).val := by
    fin_cases r <;> decide

  have hav (t : Fin 17) {x : V}
      (hx : region t x) :
      x ∉ Set.range b := by
    rintro ⟨z, hz⟩
    change a (ix z) = x at hz
    by_cases ht8 : t.val < 8
    · have hxG :
          ∃ k, C.Gap f (g ⟨t.val, ht8⟩) k ∧
            C.vertexAt k = x := by
        simpa [region, ht8] using hx
      exact (gap_avoids hxG (ix z)) hz.symm
    · by_cases ht13 : t.val < 13
      · have hxI :
            x ∈ (B ⟨t.val - 8, by omega⟩).interior := by
          simpa [region, ht8, ht13] using hx
        exact
          (B _).interior_not_on_cycle hxI
            (hz ▸ ha (ix z))
      · let r : Fin 4 :=
          ⟨t.val - 13, by
            have ht := t.isLt
            omega⟩
        have hxJ : x = a (jn r) := by
          simpa [region, ht8, ht13, r] using hx
        have he : ix z = jn r := by
          apply a.injective
          exact hz.trans hxJ
        have hv : (ix z).val = (jn r).val :=
          congrArg Fin.val he
        have hlt : (ix z).val < 6 := hix_lt_six z
        have hge : 6 ≤ (jn r).val := hjn_ge_six r
        omega

  have hA01 {x : V} (hx : x ∈ internalVertexSet A01) :
      region 0 x := by
    obtain ⟨k, hik, hkj, hk⟩ := C.internal_forwardArc _ hx
    simpa [region, g, Gap] using
      (show ∃ t, C.Gap f 0 t ∧ C.vertexAt t = x from
        ⟨k, ⟨hik, hkj⟩, hk⟩)

  have hA12 {x : V} (hx : x ∈ internalVertexSet A12) :
      region 1 x := by
    obtain ⟨k, hik, hkj, hk⟩ := C.internal_forwardArc _ hx
    simpa [region, g, Gap] using
      (show ∃ t, C.Gap f 1 t ∧ C.vertexAt t = x from
        ⟨k, ⟨hik, hkj⟩, hk⟩)

  have hA23 {x : V} (hx : x ∈ internalVertexSet A23) :
      region 2 x := by
    obtain ⟨k, hik, hkj, hk⟩ := C.internal_forwardArc _ hx
    simpa [region, g, Gap] using
      (show ∃ t, C.Gap f 2 t ∧ C.vertexAt t = x from
        ⟨k, ⟨hik, hkj⟩, hk⟩)

  have hA34 {x : V} (hx : x ∈ internalVertexSet A34) :
      region 3 x := by
    obtain ⟨k, hik, hkj, hk⟩ := C.internal_forwardArc _ hx
    simpa [region, g, Gap] using
      (show ∃ t, C.Gap f 3 t ∧ C.vertexAt t = x from
        ⟨k, ⟨hik, hkj⟩, hk⟩)

  have hA45 {x : V} (hx : x ∈ internalVertexSet A45) :
      region 4 x := by
    obtain ⟨k, hik, hkj, hk⟩ := C.internal_forwardArc _ hx
    simpa [region, g, Gap] using
      (show ∃ t, C.Gap f 4 t ∧ C.vertexAt t = x from
        ⟨k, ⟨hik, hkj⟩, hk⟩)

  have hA56 {x : V} (hx : x ∈ internalVertexSet A56) :
      region 5 x := by
    obtain ⟨k, hik, hkj, hk⟩ := C.internal_forwardArc _ hx
    simpa [region, g, Gap] using
      (show ∃ t, C.Gap f 5 t ∧ C.vertexAt t = x from
        ⟨k, ⟨hik, hkj⟩, hk⟩)

  have hA78 {x : V} (hx : x ∈ internalVertexSet A78) :
      region 6 x := by
    obtain ⟨k, hik, hkj, hk⟩ := C.internal_forwardArc _ hx
    simpa [region, g, Gap] using
      (show ∃ t, C.Gap f 7 t ∧ C.vertexAt t = x from
        ⟨k, ⟨hik, hkj⟩, hk⟩)

  have hA90 {x : V} (hx : x ∈ internalVertexSet A90) :
      region 7 x := by
    obtain ⟨k, hk, he⟩ := C.internal_wrapArc hx
    simpa [region, g, Gap] using
      (show ∃ t, C.Gap f 9 t ∧ C.vertexAt t = x from
        ⟨k, hk, he⟩)

  have hP0 {x : V} (hx : x ∈ internalVertexSet P0.walk) :
      region 8 x := by
    simpa [region] using
      P0.internal_mem x hx.1 hx.2.1 hx.2.2

  have hP1 {x : V} (hx : x ∈ internalVertexSet P1.walk) :
      region 9 x := by
    simpa [region] using
      P1.internal_mem x hx.1 hx.2.1 hx.2.2

  have hP2 {x : V} (hx : x ∈ internalVertexSet P2.walk) :
      region 10 x := by
    simpa [region] using
      P2.internal_mem x hx.1 hx.2.1 hx.2.2

  have hP3 {x : V} (hx : x ∈ internalVertexSet P3.walk) :
      region 11 x := by
    simpa [region] using
      P3.internal_mem x hx.1 hx.2.1 hx.2.2

  have hP4 {x : V} (hx : x ∈ internalVertexSet P4.walk) :
      region 12 x := by
    simpa [region] using
      P4.internal_mem x hx.1 hx.2.1 hx.2.2

  have hJ9 : region 13 (a 9) := by
    simp [region, jn]
  have hJ6 : region 14 (a 6) := by
    simp [region, jn]
  have hJ8 : region 15 (a 8) := by
    simp [region, jn]
  have hJ7 : region 16 (a 7) := by
    simp [region, jn]

  have hUloc {x : V} (hx : x ∈ internalVertexSet U) :
      ∃ t ∈ ({5, 7, 10, 13, 14} : Finset (Fin 17)),
        region t x := by
    change x ∈ internalVertexSet (U1.append A56.reverse) at hx
    rcases (Walk.mem_support_append_iff _ _).mp hx.1 with hxU1 | hx56
    · rcases (Walk.mem_support_append_iff _ _).mp hxU1 with hx90 | hx2
      · have hx90' : x ∈ A90.support := by
          simpa only [Walk.support_reverse, List.mem_reverse] using hx90
        by_cases h9 : x = a 9
        · exact ⟨13, by simp, h9.symm ▸ hJ9⟩
        have h0 : x ≠ a 0 := hx.2.1
        have hxI : x ∈ internalVertexSet A90 :=
          ⟨hx90', h9, h0⟩
        exact ⟨7, by simp, hA90 hxI⟩
      · have hx2' : x ∈ P2.walk.support := by
          simpa only [Walk.support_reverse, List.mem_reverse] using hx2
        by_cases h9 : x = a 9
        · exact ⟨13, by simp, h9.symm ▸ hJ9⟩
        by_cases h6 : x = a 6
        · exact ⟨14, by simp, h6.symm ▸ hJ6⟩
        have hxI : x ∈ internalVertexSet P2.walk :=
          ⟨hx2', h6, h9⟩
        exact ⟨10, by simp, hP2 hxI⟩
    · have hx56' : x ∈ A56.support := by
        simpa only [Walk.support_reverse, List.mem_reverse] using hx56
      by_cases h6 : x = a 6
      · exact ⟨14, by simp, h6.symm ▸ hJ6⟩
      have h5 : x ≠ a 5 := hx.2.2
      have hxI : x ∈ internalVertexSet A56 :=
        ⟨hx56', h5, h6⟩
      exact ⟨5, by simp, hA56 hxI⟩

  have hVloc {x : V} (hx : x ∈ internalVertexSet Vp) :
      ∃ t ∈ ({6, 9, 11, 15, 16} : Finset (Fin 17)),
        region t x := by
    change x ∈ internalVertexSet (V1.append P3.walk.reverse) at hx
    rcases (Walk.mem_support_append_iff _ _).mp hx.1 with hxV1 | hx3
    · rcases (Walk.mem_support_append_iff _ _).mp hxV1 with hx1 | hx78
      · by_cases h8 : x = a 8
        · exact ⟨15, by simp, h8.symm ▸ hJ8⟩
        have h1 : x ≠ a 1 := hx.2.1
        have hxI : x ∈ internalVertexSet P1.walk :=
          ⟨hx1, h1, h8⟩
        exact ⟨9, by simp, hP1 hxI⟩
      · have hx78' : x ∈ A78.support := by
          simpa only [Walk.support_reverse, List.mem_reverse] using hx78
        by_cases h8 : x = a 8
        · exact ⟨15, by simp, h8.symm ▸ hJ8⟩
        by_cases h7 : x = a 7
        · exact ⟨16, by simp, h7.symm ▸ hJ7⟩
        have hxI : x ∈ internalVertexSet A78 :=
          ⟨hx78', h7, h8⟩
        exact ⟨6, by simp, hA78 hxI⟩
    · have hx3' : x ∈ P3.walk.support := by
        simpa only [Walk.support_reverse, List.mem_reverse] using hx3
      by_cases h7 : x = a 7
      · exact ⟨16, by simp, h7.symm ▸ hJ7⟩
      have h4 : x ≠ a 4 := hx.2.2
      have hxI : x ∈ internalVertexSet P3.walk :=
        ⟨hx3', h4, h7⟩
      exact ⟨11, by simp, hP3 hxI⟩

  let q : ∀ i j : Fin 3,
      G.Walk (b (.inl i)) (b (.inr j)) :=
    Fin.cases
      (Fin.cases A01
        (Fin.cases P0.walk
          (Fin.cases U (fun j => j.elim0))))
      (Fin.cases
        (Fin.cases A12.reverse
          (Fin.cases A23
            (Fin.cases P4.walk (fun j => j.elim0))))
        (Fin.cases
          (Fin.cases Vp.reverse
            (Fin.cases A34.reverse
              (Fin.cases A45 (fun j => j.elim0))))
          (fun i => i.elim0)))

  let labels : Fin 3 → Fin 3 → Finset (Fin 17) :=
    ![
      ![{0}, {8}, {5, 7, 10, 13, 14}],
      ![{1}, {2}, {12}],
      ![{6, 9, 11, 15, 16}, {3}, {4}]
    ]

  have hlabels :
      ∀ i j k l, (i, j) ≠ (k, l) →
        Disjoint (labels i j) (labels k l) := by
    decide

  have hq (i j : Fin 3) : (q i j).IsPath := by
    fin_cases i <;> fin_cases j
    · exact C.forwardArc_isPath (f 0) (f 1)
        (f.monotone (by decide))
    · exact P0.isPath
    · exact hU
    · exact (C.forwardArc_isPath (f 1) (f 2)
        (f.monotone (by decide))).reverse
    · exact C.forwardArc_isPath (f 2) (f 3)
        (f.monotone (by decide))
    · exact P4.isPath
    · exact hV.reverse
    · exact (C.forwardArc_isPath (f 3) (f 4)
        (f.monotone (by decide))).reverse
    · exact C.forwardArc_isPath (f 4) (f 5)
        (f.monotone (by decide))

  have hloc (i j : Fin 3) {x : V}
      (hx : x ∈ internalVertexSet (q i j)) :
      ∃ t ∈ labels i j, region t x := by
    fin_cases i <;> fin_cases j
    · exact ⟨0, by simp [labels], hA01 hx⟩
    · exact ⟨8, by simp [labels], hP0 hx⟩
    · exact hUloc hx
    · change x ∈ internalVertexSet A12.reverse at hx
      rw [internalVertexSet_reverse] at hx
      exact ⟨1, by simp [labels], hA12 hx⟩
    · exact ⟨2, by simp [labels], hA23 hx⟩
    · exact ⟨12, by simp [labels], hP4 hx⟩
    · change x ∈ internalVertexSet Vp.reverse at hx
      rw [internalVertexSet_reverse] at hx
      exact hVloc hx
    · change x ∈ internalVertexSet A34.reverse at hx
      rw [internalVertexSet_reverse] at hx
      exact ⟨3, by simp [labels], hA34 hx⟩
    · exact ⟨4, by simp [labels], hA45 hx⟩

  have havoid (i j : Fin 3) {x : V}
      (hx : x ∈ internalVertexSet (q i j)) :
      x ∉ Set.range b := by
    obtain ⟨t, _, htx⟩ := hloc i j hx
    exact hav t htx

  have hpaths_disjoint
      (i j k l : Fin 3)
      (hne' : (i, j) ≠ (k, l)) :
      Disjoint (internalVertexSet (q i j))
        (internalVertexSet (q k l)) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨t, ht, htx⟩ := hloc i j hx
    obtain ⟨u, hu, hux⟩ := hloc k l hy
    have htu : t ≠ u := by
      intro he
      subst u
      exact Finset.disjoint_left.mp
        (hlabels i j k l hne') ht hu
    exact hdisj htu htx hux

  exact ⟨Model.ofBipartitePaths b q hq
    (fun i j _ hx => havoid i j hx)
    hpaths_disjoint⟩

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor

variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- A ten-distinct-endpoint realization of `C₅` has one of four
linear endpoint orders once pair `0` starts first. -/
theorem five_pair_C5_order_of_minimal
    (l r : Fin 5 → Fin C.walk.length)
    (hlr : ∀ i, l i < r i)
    (hmin : ∀ i, l 0 ≤ l i)
    (hsep : ∀ i j, i ≠ j →
      l i ≠ l j ∧ l i ≠ r j ∧ r i ≠ l j ∧ r i ≠ r j)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates
          {C.vertexAt (l i), C.vertexAt (r i)}
          {C.vertexAt (l j), C.vertexAt (r j)} ↔
        finRotate 5 i = j ∨ finRotate 5 j = i)) :
    (l 0 < l 1 ∧ l 1 < l 4 ∧ l 4 < r 0 ∧ r 0 < l 3 ∧
      l 3 < r 4 ∧ r 4 < l 2 ∧ l 2 < r 3 ∧ r 3 < r 1 ∧ r 1 < r 2) ∨
    (l 0 < l 2 ∧ l 2 < l 1 ∧ l 1 < l 3 ∧ l 3 < r 2 ∧
      r 2 < l 4 ∧ l 4 < r 3 ∧ r 3 < r 0 ∧ r 0 < r 4 ∧ r 4 < r 1) ∨
    (l 0 < l 3 ∧ l 3 < l 4 ∧ l 4 < l 2 ∧ l 2 < r 3 ∧
      r 3 < l 1 ∧ l 1 < r 2 ∧ r 2 < r 0 ∧ r 0 < r 1 ∧ r 1 < r 4) ∨
    (l 0 < l 4 ∧ l 4 < l 1 ∧ l 1 < r 0 ∧ r 0 < l 2 ∧
      l 2 < r 1 ∧ r 1 < l 3 ∧ l 3 < r 2 ∧ r 2 < r 4 ∧ r 4 < r 3) := by
  classical
  have cross (i j : Fin 5) (hij : i ≠ j)
      (hc : finRotate 5 i = j ∨ finRotate 5 j = i) :
      (l i < l j ∧ l j < r i ∧ r i < r j) ∨
      (l j < l i ∧ l i < r j ∧ r j < r i) :=
    (C.alternates_pairs_iff
      (l i) (r i) (l j) (r j) (hlr i) (hlr j)).1
        ((hAlt i j hij).2 hc)

  have noncross (i j : Fin 5) (hij : i ≠ j)
      (hc : ¬(finRotate 5 i = j ∨ finRotate 5 j = i)) :
      ¬((l i < l j ∧ l j < r i ∧ r i < r j) ∨
        (l j < l i ∧ l i < r j ∧ r j < r i)) := by
    intro h
    exact hc ((hAlt i j hij).1
      ((C.alternates_pairs_iff
        (l i) (r i) (l j) (r j) (hlr i) (hlr j)).2 h))

  have c01 := cross 0 1 (by decide) (by decide)
  have c12 := cross 1 2 (by decide) (by decide)
  have c23 := cross 2 3 (by decide) (by decide)
  have c34 := cross 3 4 (by decide) (by decide)
  have c04 := cross 0 4 (by decide) (by decide)

  have nc02 := noncross 0 2 (by decide) (by decide)
  have nc03 := noncross 0 3 (by decide) (by decide)
  have nc13 := noncross 1 3 (by decide) (by decide)
  have nc14 := noncross 1 4 (by decide) (by decide)
  have nc24 := noncross 2 4 (by decide) (by decide)

  have hs02 := hsep 0 2 (by decide)
  have hs03 := hsep 0 3 (by decide)
  have hs13 := hsep 1 3 (by decide)
  have hs14 := hsep 1 4 (by decide)
  have hs24 := hsep 2 4 (by decide)

  have hm1 := hmin 1
  have hm2 := hmin 2
  have hm3 := hmin 3
  have hm4 := hmin 4

  rcases c01 with c01 | c01 <;>
    rcases c12 with c12 | c12 <;>
    rcases c23 with c23 | c23 <;>
    rcases c34 with c34 | c34 <;>
    rcases c04 with c04 | c04

  all_goals
    first
    | exact Or.inl (by omega)
    | exact Or.inr (Or.inl (by omega))
    | exact Or.inr (Or.inr (Or.inl (by omega)))
    | exact Or.inr (Or.inr (Or.inr (by omega)))

/-- The shifted ten-endpoint `C₅` word

  0 2 1 3 2 4 3 0 4 1

contains a subdivision of `K₃,₃`. -/
theorem hasTopologicalMinor_K33_of_shifted_ten_point_C5
    (f : Fin 10 ↪o Fin C.walk.length)
    (B : Fin 5 ↪ C.Bridge)
    (h07 : C.vertexAt (f 0) ∈ (B 0).attachments ∧
      C.vertexAt (f 7) ∈ (B 0).attachments)
    (h29 : C.vertexAt (f 2) ∈ (B 1).attachments ∧
      C.vertexAt (f 9) ∈ (B 1).attachments)
    (h14 : C.vertexAt (f 1) ∈ (B 2).attachments ∧
      C.vertexAt (f 4) ∈ (B 2).attachments)
    (h36 : C.vertexAt (f 3) ∈ (B 3).attachments ∧
      C.vertexAt (f 6) ∈ (B 3).attachments)
    (h58 : C.vertexAt (f 5) ∈ (B 4).attachments ∧
      C.vertexAt (f 8) ∈ (B 4).attachments) :
    HasTopologicalMinor G K33 := by
  classical
  let a : Fin 10 ↪ V := f.toEmbedding.trans C.vertexAt
  have ha (i : Fin 10) : a i ∈ C.vertices := C.vertexAt_mem (f i)
  have hne (i j : Fin 10) (h : i ≠ j) : a i ≠ a j := a.injective.ne h
  let P0 := (B 0).route h07.1 h07.2 (hne 0 7 (by decide))
  let P1 := (B 1).route h29.1 h29.2 (hne 2 9 (by decide))
  let P2 := (B 2).route h14.1 h14.2 (hne 1 4 (by decide))
  let P3 := (B 3).route h36.1 h36.2 (hne 3 6 (by decide))
  let P4 := (B 4).route h58.1 h58.2 (hne 5 8 (by decide))
  let A01 := C.forwardArc (f 0) (f 1) (f.monotone (by decide))
  let A23 := C.forwardArc (f 2) (f 3) (f.monotone (by decide))
  let A34 := C.forwardArc (f 3) (f 4) (f.monotone (by decide))
  let A45 := C.forwardArc (f 4) (f 5) (f.monotone (by decide))
  let A56 := C.forwardArc (f 5) (f 6) (f.monotone (by decide))
  let A67 := C.forwardArc (f 6) (f 7) (f.monotone (by decide))
  let A78 := C.forwardArc (f 7) (f 8) (f.monotone (by decide))
  let A89 := C.forwardArc (f 8) (f 9) (f.monotone (by decide))

  /- 4 --B₂--> 1 --C--> 0 --B₀--> 7. -/
  let Lraw : G.Walk (a 4) (a 7) :=
    P2.walk.reverse.append (A01.reverse.append P0.walk)
  let L : G.Walk (a 4) (a 7) := Lraw.toPath.val
  have hL : L.IsPath := Lraw.toPath.property

  /- 3 --C--> 2 --B₁--> 9 --C--> 8. -/
  let Mraw : G.Walk (a 3) (a 8) :=
    A23.reverse.append (P1.walk.append A89.reverse)
  let M : G.Walk (a 3) (a 8) := Mraw.toPath.val
  have hM : M.IsPath := Mraw.toPath.property

  let g : Fin 8 ↪ Fin 10 := ⟨![0, 2, 3, 4, 5, 6, 7, 8], by decide⟩
  let jn : Fin 4 ↪ Fin 10 := ⟨![1, 0, 2, 9], by decide⟩
  let region (t : Fin 17) (x : V) : Prop :=
    if ht : t.val < 8 then
      ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧ C.vertexAt k = x
    else if ht' : t.val < 13 then
      x ∈ (B ⟨t.val - 8, by omega⟩).interior
    else
      x = a (jn ⟨t.val - 13, by have := t.isLt; omega⟩)

  have gap_on_cycle {s : Fin 10} {x : V}
      (hx : ∃ k, C.Gap f s k ∧ C.vertexAt k = x) :
      x ∈ C.vertices := by
    obtain ⟨k, _, rfl⟩ := hx
    exact C.vertexAt_mem k

  have gap_avoids {s : Fin 10} {x : V}
      (hx : ∃ k, C.Gap f s k ∧ C.vertexAt k = x)
      (r : Fin 10) :
      x ≠ a r := by
    rintro rfl
    obtain ⟨k, hk, he⟩ := hx
    apply C.gap_avoids_marked f s r hk
    apply C.vertexAt.injective
    simpa [a] using he

  have hdisj {t u : Fin 17} (htu : t ≠ u) {x : V}
      (htx : region t x) (hux : region u x) :
      False := by
    by_cases ht8 : t.val < 8
    · have htxG :
          ∃ k, C.Gap f (g ⟨t.val, ht8⟩) k ∧ C.vertexAt k = x := by
        simpa [region, ht8] using htx
      by_cases hu8 : u.val < 8
      · have huxG :
            ∃ k, C.Gap f (g ⟨u.val, hu8⟩) k ∧ C.vertexAt k = x := by
          simpa [region, hu8] using hux
        obtain ⟨k, hk, hkx⟩ := htxG
        obtain ⟨l, hl, hlx⟩ := huxG
        have hkl : k = l :=
          C.vertexAt.injective (hkx.trans hlx.symm)
        subst l
        have hgu :
            g ⟨t.val, ht8⟩ ≠ g ⟨u.val, hu8⟩ := by
          intro he
          have hv : t.val = u.val := by
            simpa using congrArg Fin.val (g.injective he)
          exact htu (Fin.ext hv)
        exact C.gap_disjoint f hgu hk hl
      · by_cases hu13 : u.val < 13
        · have huxI :
              x ∈ (B ⟨u.val - 8, by omega⟩).interior := by
            simpa [region, hu8, hu13] using hux
          exact
            (B _).interior_not_on_cycle huxI
              (gap_on_cycle htxG)
        · have huxJ :
              x = a (jn ⟨u.val - 13,
                by have := u.isLt; omega⟩) := by
            simpa [region, hu8, hu13] using hux
          exact (gap_avoids htxG _) huxJ
    · by_cases ht13 : t.val < 13
      · have htxI :
            x ∈ (B ⟨t.val - 8, by omega⟩).interior := by
          simpa [region, ht8, ht13] using htx
        by_cases hu8 : u.val < 8
        · have huxG :
              ∃ k, C.Gap f (g ⟨u.val, hu8⟩) k ∧ C.vertexAt k = x := by
            simpa [region, hu8] using hux
          exact
            (B _).interior_not_on_cycle htxI
              (gap_on_cycle huxG)
        · by_cases hu13 : u.val < 13
          · have huxI :
                x ∈ (B ⟨u.val - 8, by omega⟩).interior := by
              simpa [region, hu8, hu13] using hux
            have hB :=
              B.injective
                (Bridge.eq_of_common_interior htxI huxI)
            have hv := congrArg Fin.val hB
            apply htu
            apply Fin.ext
            change t.val = u.val
            change t.val - 8 = u.val - 8 at hv
            omega
          · have huxJ :
                x = a (jn ⟨u.val - 13,
                  by have := u.isLt; omega⟩) := by
              simpa [region, hu8, hu13] using hux
            exact
              (B _).interior_not_on_cycle htxI
                (huxJ ▸ ha _)
      · have htxJ :
            x = a (jn ⟨t.val - 13,
              by have := t.isLt; omega⟩) := by
          simpa [region, ht8, ht13] using htx
        by_cases hu8 : u.val < 8
        · have huxG :
              ∃ k, C.Gap f (g ⟨u.val, hu8⟩) k ∧ C.vertexAt k = x := by
            simpa [region, hu8] using hux
          exact (gap_avoids huxG _) htxJ
        · by_cases hu13 : u.val < 13
          · have huxI :
                x ∈ (B ⟨u.val - 8, by omega⟩).interior := by
              simpa [region, hu8, hu13] using hux
            exact
              (B _).interior_not_on_cycle huxI
                (htxJ ▸ ha _)
          · have huxJ :
                x = a (jn ⟨u.val - 13,
                  by have := u.isLt; omega⟩) := by
              simpa [region, hu8, hu13] using hux
            have hj :
                (⟨t.val - 13,
                    by have := t.isLt; omega⟩ : Fin 4) =
                  ⟨u.val - 13,
                    by have := u.isLt; omega⟩ := by
              apply jn.injective
              apply a.injective
              exact htxJ.symm.trans huxJ
            have hv := congrArg Fin.val hj
            apply htu
            apply Fin.ext
            change t.val = u.val
            change t.val - 13 = u.val - 13 at hv
            omega

  let ix : Fin 3 ⊕ Fin 3 ↪ Fin 10 :=
    { toFun := Sum.elim ![4, 6, 8] ![3, 5, 7]
      inj' := by decide }
  let b : Fin 3 ⊕ Fin 3 ↪ V := ix.trans a

  have hix_mid (z : Fin 3 ⊕ Fin 3) :
      3 ≤ (ix z).val ∧ (ix z).val ≤ 8 := by
    rcases z with z | z <;> fin_cases z <;> decide

  have hjn_out (r : Fin 4) :
      (jn r).val < 3 ∨ 8 < (jn r).val := by
    fin_cases r <;> decide

  have hav (t : Fin 17) {x : V}
      (hx : region t x) :
      x ∉ Set.range b := by
    rintro ⟨z, hz⟩
    change a (ix z) = x at hz
    by_cases ht8 : t.val < 8
    · have hxG :
          ∃ k, C.Gap f (g ⟨t.val, ht8⟩) k ∧
            C.vertexAt k = x := by
        simpa [region, ht8] using hx
      exact (gap_avoids hxG (ix z)) hz.symm
    · by_cases ht13 : t.val < 13
      · have hxI :
            x ∈ (B ⟨t.val - 8, by omega⟩).interior := by
          simpa [region, ht8, ht13] using hx
        exact
          (B _).interior_not_on_cycle hxI
            (hz ▸ ha (ix z))
      · let r : Fin 4 :=
          ⟨t.val - 13, by
            have ht := t.isLt
            omega⟩
        have hxJ : x = a (jn r) := by
          simpa [region, ht8, ht13, r] using hx
        have he : ix z = jn r := by
          apply a.injective
          exact hz.trans hxJ
        have hv : (ix z).val = (jn r).val :=
          congrArg Fin.val he
        have hm := hix_mid z
        rcases hjn_out r with h | h <;> omega

  have hA01 {x : V}
      (hx : x ∈ internalVertexSet A01) :
      region 0 x := by
    obtain ⟨k, h0k, hk1, hk⟩ := C.internal_forwardArc _ hx
    simpa [region, g, Gap] using
      (show ∃ q, C.Gap f 0 q ∧ C.vertexAt q = x from
        ⟨k, ⟨h0k, hk1⟩, hk⟩)

  have hA23 {x : V}
      (hx : x ∈ internalVertexSet A23) :
      region 1 x := by
    obtain ⟨k, h2k, hk3, hk⟩ := C.internal_forwardArc _ hx
    simpa [region, g, Gap] using
      (show ∃ q, C.Gap f 2 q ∧ C.vertexAt q = x from
        ⟨k, ⟨h2k, hk3⟩, hk⟩)

  have hA34 {x : V}
      (hx : x ∈ internalVertexSet A34) :
      region 2 x := by
    obtain ⟨k, h3k, hk4, hk⟩ := C.internal_forwardArc _ hx
    simpa [region, g, Gap] using
      (show ∃ q, C.Gap f 3 q ∧ C.vertexAt q = x from
        ⟨k, ⟨h3k, hk4⟩, hk⟩)

  have hA45 {x : V}
      (hx : x ∈ internalVertexSet A45) :
      region 3 x := by
    obtain ⟨k, h4k, hk5, hk⟩ := C.internal_forwardArc _ hx
    simpa [region, g, Gap] using
      (show ∃ q, C.Gap f 4 q ∧ C.vertexAt q = x from
        ⟨k, ⟨h4k, hk5⟩, hk⟩)

  have hA56 {x : V}
      (hx : x ∈ internalVertexSet A56) :
      region 4 x := by
    obtain ⟨k, h5k, hk6, hk⟩ := C.internal_forwardArc _ hx
    simpa [region, g, Gap] using
      (show ∃ q, C.Gap f 5 q ∧ C.vertexAt q = x from
        ⟨k, ⟨h5k, hk6⟩, hk⟩)

  have hA67 {x : V}
      (hx : x ∈ internalVertexSet A67) :
      region 5 x := by
    obtain ⟨k, h6k, hk7, hk⟩ := C.internal_forwardArc _ hx
    simpa [region, g, Gap] using
      (show ∃ q, C.Gap f 6 q ∧ C.vertexAt q = x from
        ⟨k, ⟨h6k, hk7⟩, hk⟩)

  have hA78 {x : V}
      (hx : x ∈ internalVertexSet A78) :
      region 6 x := by
    obtain ⟨k, h7k, hk8, hk⟩ := C.internal_forwardArc _ hx
    simpa [region, g, Gap] using
      (show ∃ q, C.Gap f 7 q ∧ C.vertexAt q = x from
        ⟨k, ⟨h7k, hk8⟩, hk⟩)

  have hA89 {x : V}
      (hx : x ∈ internalVertexSet A89) :
      region 7 x := by
    obtain ⟨k, h8k, hk9, hk⟩ := C.internal_forwardArc _ hx
    simpa [region, g, Gap] using
      (show ∃ q, C.Gap f 8 q ∧ C.vertexAt q = x from
        ⟨k, ⟨h8k, hk9⟩, hk⟩)

  have hP0 {x : V}
      (hx : x ∈ internalVertexSet P0.walk) :
      region 8 x := by
    simpa [region] using
      P0.internal_mem x hx.1 hx.2.1 hx.2.2

  have hP1 {x : V}
      (hx : x ∈ internalVertexSet P1.walk) :
      region 9 x := by
    simpa [region] using
      P1.internal_mem x hx.1 hx.2.1 hx.2.2

  have hP2 {x : V}
      (hx : x ∈ internalVertexSet P2.walk) :
      region 10 x := by
    simpa [region] using
      P2.internal_mem x hx.1 hx.2.1 hx.2.2

  have hP3 {x : V}
      (hx : x ∈ internalVertexSet P3.walk) :
      region 11 x := by
    simpa [region] using
      P3.internal_mem x hx.1 hx.2.1 hx.2.2

  have hP4 {x : V}
      (hx : x ∈ internalVertexSet P4.walk) :
      region 12 x := by
    simpa [region] using
      P4.internal_mem x hx.1 hx.2.1 hx.2.2

  have hJ1 : region 13 (a 1) := by simp [region, jn]
  have hJ0 : region 14 (a 0) := by simp [region, jn]
  have hJ2 : region 15 (a 2) := by simp [region, jn]
  have hJ9 : region 16 (a 9) := by simp [region, jn]

  have hLloc {x : V}
      (hx : x ∈ internalVertexSet L) :
      ∃ t ∈ ({0, 8, 10, 13, 14} : Finset (Fin 17)),
        region t x := by
    have hx' : x ∈ Lraw.support := by
      apply Walk.support_toPath_subset Lraw
      simpa [L] using hx.1
    rcases (Walk.mem_support_append_iff _ _).mp hx' with hx2 | hx'
    · change x ∈ P2.walk.reverse.support at hx2
      have hx2' : x ∈ P2.walk.support := by
        simpa only [Walk.support_reverse, List.mem_reverse] using hx2
      by_cases h1 : x = a 1
      · exact ⟨13, by simp, h1.symm ▸ hJ1⟩
      have h4 : x ≠ a 4 := hx.2.1
      exact ⟨10, by simp, hP2 ⟨hx2', h1, h4⟩⟩
    · rcases (Walk.mem_support_append_iff _ _).mp hx' with hx01 | hx0
      · change x ∈ A01.reverse.support at hx01
        have hx01' : x ∈ A01.support := by
          simpa only [Walk.support_reverse, List.mem_reverse] using hx01
        by_cases h1 : x = a 1
        · exact ⟨13, by simp, h1.symm ▸ hJ1⟩
        by_cases h0 : x = a 0
        · exact ⟨14, by simp, h0.symm ▸ hJ0⟩
        exact ⟨0, by simp, hA01 ⟨hx01', h0, h1⟩⟩
      · change x ∈ P0.walk.support at hx0
        by_cases h0 : x = a 0
        · exact ⟨14, by simp, h0.symm ▸ hJ0⟩
        have h7 : x ≠ a 7 := hx.2.2
        exact ⟨8, by simp, hP0 ⟨hx0, h0, h7⟩⟩

  have hMloc {x : V}
      (hx : x ∈ internalVertexSet M) :
      ∃ t ∈ ({1, 7, 9, 15, 16} : Finset (Fin 17)),
        region t x := by
    have hx' : x ∈ Mraw.support := by
      apply Walk.support_toPath_subset Mraw
      simpa [M] using hx.1
    rcases (Walk.mem_support_append_iff _ _).mp hx' with hx23 | hx'
    · change x ∈ A23.reverse.support at hx23
      have hx23' : x ∈ A23.support := by
        simpa only [Walk.support_reverse, List.mem_reverse] using hx23
      by_cases h2 : x = a 2
      · exact ⟨15, by simp, h2.symm ▸ hJ2⟩
      have h3 : x ≠ a 3 := hx.2.1
      exact ⟨1, by simp, hA23 ⟨hx23', h2, h3⟩⟩
    · rcases (Walk.mem_support_append_iff _ _).mp hx' with hx1 | hx89
      · change x ∈ P1.walk.support at hx1
        by_cases h2 : x = a 2
        · exact ⟨15, by simp, h2.symm ▸ hJ2⟩
        by_cases h9 : x = a 9
        · exact ⟨16, by simp, h9.symm ▸ hJ9⟩
        exact ⟨9, by simp, hP1 ⟨hx1, h2, h9⟩⟩
      · change x ∈ A89.reverse.support at hx89
        have hx89' : x ∈ A89.support := by
          simpa only [Walk.support_reverse, List.mem_reverse] using hx89
        by_cases h9 : x = a 9
        · exact ⟨16, by simp, h9.symm ▸ hJ9⟩
        have h8 : x ≠ a 8 := hx.2.2
        exact ⟨7, by simp, hA89 ⟨hx89', h8, h9⟩⟩

  let q : ∀ i j : Fin 3,
      G.Walk (b (.inl i)) (b (.inr j)) :=
    Fin.cases
      (Fin.cases A34.reverse
        (Fin.cases A45
          (Fin.cases L (fun j => j.elim0))))
      (Fin.cases
        (Fin.cases P3.walk.reverse
          (Fin.cases A56.reverse
            (Fin.cases A67 (fun j => j.elim0))))
        (Fin.cases
          (Fin.cases M.reverse
            (Fin.cases P4.walk.reverse
              (Fin.cases A78.reverse (fun j => j.elim0))))
          (fun i => i.elim0)))

  let labels : Fin 3 → Fin 3 → Finset (Fin 17) :=
    ![
      ![{2}, {3}, {0, 8, 10, 13, 14}],
      ![{11}, {4}, {5}],
      ![{1, 7, 9, 15, 16}, {12}, {6}]
    ]

  have hlabels :
      ∀ i j k l, (i, j) ≠ (k, l) →
        Disjoint (labels i j) (labels k l) := by
    decide

  have hq (i j : Fin 3) :
      (q i j).IsPath := by
    fin_cases i <;> fin_cases j
    · exact
        (C.forwardArc_isPath
          (f 3) (f 4) (f.monotone (by decide))).reverse
    · exact
        C.forwardArc_isPath
          (f 4) (f 5) (f.monotone (by decide))
    · exact hL
    · exact P3.isPath.reverse
    · exact
        (C.forwardArc_isPath
          (f 5) (f 6) (f.monotone (by decide))).reverse
    · exact
        C.forwardArc_isPath
          (f 6) (f 7) (f.monotone (by decide))
    · exact hM.reverse
    · exact P4.isPath.reverse
    · exact
        (C.forwardArc_isPath
          (f 7) (f 8) (f.monotone (by decide))).reverse

  have hloc (i j : Fin 3) {x : V}
      (hx : x ∈ internalVertexSet (q i j)) :
      ∃ t ∈ labels i j, region t x := by
    fin_cases i <;> fin_cases j
    · change x ∈ internalVertexSet A34.reverse at hx
      rw [internalVertexSet_reverse] at hx
      exact ⟨2, by simp [labels], hA34 hx⟩
    · exact ⟨3, by simp [labels], hA45 hx⟩
    · exact hLloc hx
    · change x ∈ internalVertexSet P3.walk.reverse at hx
      rw [internalVertexSet_reverse] at hx
      exact ⟨11, by simp [labels], hP3 hx⟩
    · change x ∈ internalVertexSet A56.reverse at hx
      rw [internalVertexSet_reverse] at hx
      exact ⟨4, by simp [labels], hA56 hx⟩
    · exact ⟨5, by simp [labels], hA67 hx⟩
    · change x ∈ internalVertexSet M.reverse at hx
      rw [internalVertexSet_reverse] at hx
      exact hMloc hx
    · change x ∈ internalVertexSet P4.walk.reverse at hx
      rw [internalVertexSet_reverse] at hx
      exact ⟨12, by simp [labels], hP4 hx⟩
    · change x ∈ internalVertexSet A78.reverse at hx
      rw [internalVertexSet_reverse] at hx
      exact ⟨6, by simp [labels], hA78 hx⟩

  have havoid (i j : Fin 3) {x : V}
      (hx : x ∈ internalVertexSet (q i j)) :
      x ∉ Set.range b := by
    obtain ⟨t, _, ht⟩ := hloc i j hx
    exact hav t ht

  have hd (i j k l : Fin 3)
      (hne' : (i, j) ≠ (k, l)) :
      Disjoint
        (internalVertexSet (q i j))
        (internalVertexSet (q k l)) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨t, ht, htx⟩ := hloc i j hx
    obtain ⟨u, hu, hux⟩ := hloc k l hy
    have htu : t ≠ u := by
      intro he
      subst u
      exact
        Finset.disjoint_left.mp
          (hlabels i j k l hne') ht hu
    exact hdisj htu htx hux

  exact ⟨Model.ofBipartitePaths b q hq
    (fun i j _ hx => havoid i j hx) hd⟩

/-- Five disjoint endpoint pairs with crossing graph `C₅` contain `K₃,₃`
once pair `0` has the first left endpoint. -/
theorem hasTopologicalMinor_K33_of_five_pair_C5_minimal
    (B : Fin 5 ↪ C.Bridge)
    (l r : Fin 5 → Fin C.walk.length)
    (hlr : ∀ i, l i < r i)
    (hmin : ∀ i, l 0 ≤ l i)
    (hsep : ∀ i j, i ≠ j →
      l i ≠ l j ∧ l i ≠ r j ∧ r i ≠ l j ∧ r i ≠ r j)
    (hl : ∀ i, C.vertexAt (l i) ∈ (B i).attachments)
    (hr : ∀ i, C.vertexAt (r i) ∈ (B i).attachments)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates
          {C.vertexAt (l i), C.vertexAt (r i)}
          {C.vertexAt (l j), C.vertexAt (r j)} ↔
        finRotate 5 i = j ∨ finRotate 5 j = i)) :
    HasTopologicalMinor G K33 := by
  classical
  rcases C.five_pair_C5_order_of_minimal
    l r hlr hmin hsep hAlt with hA | hB | hC | hD

  · rcases hA with
      ⟨h01, h14, h40, h03, h34, h42, h23, h31, h12⟩
    let w : Fin 10 → Fin C.walk.length :=
      ![l 0, l 1, l 4, r 0, l 3, r 4, l 2, r 3, r 1, r 2]
    have hw : StrictMono w := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      fin_cases i <;> assumption
    let f : Fin 10 ↪o Fin C.walk.length :=
      OrderEmbedding.ofStrictMono w hw
    apply C.hasTopologicalMinor_K33_of_ten_point_C5 f B
    · exact ⟨by simpa [f, w] using hl 0,
        by simpa [f, w] using hr 0⟩
    · exact ⟨by simpa [f, w] using hl 1,
        by simpa [f, w] using hr 1⟩
    · exact ⟨by simpa [f, w] using hl 2,
        by simpa [f, w] using hr 2⟩
    · exact ⟨by simpa [f, w] using hl 3,
        by simpa [f, w] using hr 3⟩
    · exact ⟨by simpa [f, w] using hl 4,
        by simpa [f, w] using hr 4⟩

  · rcases hB with
      ⟨h02, h21, h13, h32, h24, h43, h30, h04, h41⟩
    let w : Fin 10 → Fin C.walk.length :=
      ![l 0, l 2, l 1, l 3, r 2, l 4, r 3, r 0, r 4, r 1]
    have hw : StrictMono w := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      fin_cases i <;> assumption
    let f : Fin 10 ↪o Fin C.walk.length :=
      OrderEmbedding.ofStrictMono w hw
    apply C.hasTopologicalMinor_K33_of_shifted_ten_point_C5 f B
    · exact ⟨by simpa [f, w] using hl 0,
        by simpa [f, w] using hr 0⟩
    · exact ⟨by simpa [f, w] using hl 1,
        by simpa [f, w] using hr 1⟩
    · exact ⟨by simpa [f, w] using hl 2,
        by simpa [f, w] using hr 2⟩
    · exact ⟨by simpa [f, w] using hl 3,
        by simpa [f, w] using hr 3⟩
    · exact ⟨by simpa [f, w] using hl 4,
        by simpa [f, w] using hr 4⟩

  · rcases hC with
      ⟨h03, h34, h42, h23, h31, h12, h20, h01, h14⟩
    let w : Fin 10 → Fin C.walk.length :=
      ![l 0, l 3, l 4, l 2, r 3, l 1, r 2, r 0, r 1, r 4]
    have hw : StrictMono w := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      fin_cases i <;> assumption
    let f : Fin 10 ↪o Fin C.walk.length :=
      OrderEmbedding.ofStrictMono w hw
    let e : Fin 5 ↪ Fin 5 := ⟨![0, 4, 3, 2, 1], by decide⟩
    apply
      C.hasTopologicalMinor_K33_of_shifted_ten_point_C5
        f (e.trans B)
    · exact ⟨by simpa [f, w, e] using hl 0,
        by simpa [f, w, e] using hr 0⟩
    · exact ⟨by simpa [f, w, e] using hl 4,
        by simpa [f, w, e] using hr 4⟩
    · exact ⟨by simpa [f, w, e] using hl 3,
        by simpa [f, w, e] using hr 3⟩
    · exact ⟨by simpa [f, w, e] using hl 2,
        by simpa [f, w, e] using hr 2⟩
    · exact ⟨by simpa [f, w, e] using hl 1,
        by simpa [f, w, e] using hr 1⟩

  · rcases hD with
      ⟨h04, h41, h10, h02, h21, h13, h32, h24, h43⟩
    let w : Fin 10 → Fin C.walk.length :=
      ![l 0, l 4, l 1, r 0, l 2, r 1, l 3, r 2, r 4, r 3]
    have hw : StrictMono w := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      fin_cases i <;> assumption
    let f : Fin 10 ↪o Fin C.walk.length :=
      OrderEmbedding.ofStrictMono w hw
    let e : Fin 5 ↪ Fin 5 := ⟨![0, 4, 3, 2, 1], by decide⟩
    apply C.hasTopologicalMinor_K33_of_ten_point_C5 f (e.trans B)
    · exact ⟨by simpa [f, w, e] using hl 0,
        by simpa [f, w, e] using hr 0⟩
    · exact ⟨by simpa [f, w, e] using hl 4,
        by simpa [f, w, e] using hr 4⟩
    · exact ⟨by simpa [f, w, e] using hl 3,
        by simpa [f, w, e] using hr 3⟩
    · exact ⟨by simpa [f, w, e] using hl 2,
        by simpa [f, w, e] using hr 2⟩
    · exact ⟨by simpa [f, w, e] using hl 1,
        by simpa [f, w, e] using hr 1⟩

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor

variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- Five pairwise-disjoint endpoint pairs whose crossing graph is `C₅`
contain a `K₃,₃` subdivision. No pair is required in advance to contain
the first endpoint in the chosen linearization of the cycle. -/
theorem hasTopologicalMinor_K33_of_five_pair_C5
    (B : Fin 5 ↪ C.Bridge)
    (l r : Fin 5 → Fin C.walk.length)
    (hlr : ∀ i, l i < r i)
    (hsep : ∀ i j, i ≠ j →
      l i ≠ l j ∧ l i ≠ r j ∧ r i ≠ l j ∧ r i ≠ r j)
    (hl : ∀ i, C.vertexAt (l i) ∈ (B i).attachments)
    (hr : ∀ i, C.vertexAt (r i) ∈ (B i).attachments)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates
          {C.vertexAt (l i), C.vertexAt (r i)}
          {C.vertexAt (l j), C.vertexAt (r j)} ↔
        finRotate 5 i = j ∨ finRotate 5 j = i)) :
    HasTopologicalMinor G K33 := by
  classical

  /- Compute an index whose left endpoint is minimal. -/
  let k01 : Fin 5 := if l 0 ≤ l 1 then 0 else 1
  let k012 : Fin 5 := if l k01 ≤ l 2 then k01 else 2
  let k0123 : Fin 5 := if l k012 ≤ l 3 then k012 else 3
  let k : Fin 5 := if l k0123 ≤ l 4 then k0123 else 4

  have hk01 : l k01 ≤ l 0 ∧ l k01 ≤ l 1 := by
    dsimp [k01]
    split_ifs with h
    · exact ⟨le_rfl, h⟩
    · constructor <;> omega

  have hk012 :
      l k012 ≤ l 0 ∧ l k012 ≤ l 1 ∧ l k012 ≤ l 2 := by
    dsimp [k012]
    split_ifs with h
    · exact ⟨hk01.1, hk01.2, h⟩
    · have h2 : l 2 ≤ l k01 := by omega
      exact ⟨h2.trans hk01.1, h2.trans hk01.2, le_rfl⟩

  have hk0123 :
      l k0123 ≤ l 0 ∧ l k0123 ≤ l 1 ∧
        l k0123 ≤ l 2 ∧ l k0123 ≤ l 3 := by
    dsimp [k0123]
    split_ifs with h
    · exact ⟨hk012.1, hk012.2.1, hk012.2.2, h⟩
    · have h3 : l 3 ≤ l k012 := by omega
      exact ⟨h3.trans hk012.1, h3.trans hk012.2.1,
        h3.trans hk012.2.2, le_rfl⟩

  have hkall :
      l k ≤ l 0 ∧ l k ≤ l 1 ∧ l k ≤ l 2 ∧
        l k ≤ l 3 ∧ l k ≤ l 4 := by
    dsimp [k]
    split_ifs with h
    · exact ⟨hk0123.1, hk0123.2.1, hk0123.2.2.1,
        hk0123.2.2.2, h⟩
    · have h4 : l 4 ≤ l k0123 := by omega
      exact ⟨h4.trans hk0123.1, h4.trans hk0123.2.1,
        h4.trans hk0123.2.2.1, h4.trans hk0123.2.2.2, le_rfl⟩

  have hminK (i : Fin 5) : l k ≤ l i := by
    fin_cases i
    · exact hkall.1
    · exact hkall.2.1
    · exact hkall.2.2.1
    · exact hkall.2.2.2.1
    · exact hkall.2.2.2.2

  /- Cyclic relabelling preserves the `C₅` crossing relation. -/
  have relabel
      (e : Fin 5 ↪ Fin 5)
      (he0 : e 0 = k)
      (hrot : ∀ i, e (finRotate 5 i) = finRotate 5 (e i)) :
      HasTopologicalMinor G K33 := by
    let B' : Fin 5 ↪ C.Bridge := e.trans B
    let l' : Fin 5 → Fin C.walk.length := fun i => l (e i)
    let r' : Fin 5 → Fin C.walk.length := fun i => r (e i)

    have hlr' (i : Fin 5) : l' i < r' i := by
      change l (e i) < r (e i)
      exact hlr (e i)

    have hmin' (i : Fin 5) : l' 0 ≤ l' i := by
      change l (e 0) ≤ l (e i)
      rw [he0]
      exact hminK (e i)

    have hsep' :
        ∀ i j, i ≠ j →
          l' i ≠ l' j ∧ l' i ≠ r' j ∧
            r' i ≠ l' j ∧ r' i ≠ r' j := by
      intro i j hij
      change l (e i) ≠ l (e j) ∧ l (e i) ≠ r (e j) ∧
        r (e i) ≠ l (e j) ∧ r (e i) ≠ r (e j)
      exact hsep (e i) (e j) (fun h => hij (e.injective h))

    have hl' (i : Fin 5) :
        C.vertexAt (l' i) ∈ (B' i).attachments := by
      change C.vertexAt (l (e i)) ∈ (B (e i)).attachments
      exact hl (e i)

    have hr' (i : Fin 5) :
        C.vertexAt (r' i) ∈ (B' i).attachments := by
      change C.vertexAt (r (e i)) ∈ (B (e i)).attachments
      exact hr (e i)

    have hAlt' :
        ∀ i j, i ≠ j →
          (C.Alternates
              {C.vertexAt (l' i), C.vertexAt (r' i)}
              {C.vertexAt (l' j), C.vertexAt (r' j)} ↔
            finRotate 5 i = j ∨ finRotate 5 j = i) := by
      intro i j hij
      change
        (C.Alternates
            {C.vertexAt (l (e i)), C.vertexAt (r (e i))}
            {C.vertexAt (l (e j)), C.vertexAt (r (e j))} ↔
          finRotate 5 i = j ∨ finRotate 5 j = i)
      have hij' : e i ≠ e j := fun h => hij (e.injective h)
      constructor
      · intro h
        rcases (hAlt (e i) (e j) hij').1 h with h | h
        · left
          apply e.injective
          rw [hrot i]
          exact h
        · right
          apply e.injective
          rw [hrot j]
          exact h
      · rintro (h | h)
        · apply (hAlt (e i) (e j) hij').2
          left
          exact (hrot i).symm.trans (congrArg e h)
        · apply (hAlt (e i) (e j) hij').2
          right
          exact (hrot j).symm.trans (congrArg e h)

    exact C.hasTopologicalMinor_K33_of_five_pair_C5_minimal
      B' l' r' hlr' hmin' hsep' hl' hr' hAlt'

  have hkval :
      k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨
        k.val = 3 ∨ k.val = 4 := by
    have hklt := k.isLt
    omega

  rcases hkval with hk | hk | hk | hk | hk
  · let e : Fin 5 ↪ Fin 5 := ⟨![0, 1, 2, 3, 4], by decide⟩
    have he0 : e 0 = k := by
      apply Fin.ext
      simpa [e] using hk.symm
    have hrot (i : Fin 5) :
        e (finRotate 5 i) = finRotate 5 (e i) := by
      fin_cases i <;> decide
    exact relabel e he0 hrot

  · let e : Fin 5 ↪ Fin 5 := ⟨![1, 2, 3, 4, 0], by decide⟩
    have he0 : e 0 = k := by
      apply Fin.ext
      simpa [e] using hk.symm
    have hrot (i : Fin 5) :
        e (finRotate 5 i) = finRotate 5 (e i) := by
      fin_cases i <;> decide
    exact relabel e he0 hrot

  · let e : Fin 5 ↪ Fin 5 := ⟨![2, 3, 4, 0, 1], by decide⟩
    have he0 : e 0 = k := by
      apply Fin.ext
      simpa [e] using hk.symm
    have hrot (i : Fin 5) :
        e (finRotate 5 i) = finRotate 5 (e i) := by
      fin_cases i <;> decide
    exact relabel e he0 hrot

  · let e : Fin 5 ↪ Fin 5 := ⟨![3, 4, 0, 1, 2], by decide⟩
    have he0 : e 0 = k := by
      apply Fin.ext
      simpa [e] using hk.symm
    have hrot (i : Fin 5) :
        e (finRotate 5 i) = finRotate 5 (e i) := by
      fin_cases i <;> decide
    exact relabel e he0 hrot

  · let e : Fin 5 ↪ Fin 5 := ⟨![4, 0, 1, 2, 3], by decide⟩
    have he0 : e 0 = k := by
      apply Fin.ext
      simpa [e] using hk.symm
    have hrot (i : Fin 5) :
        e (finRotate 5 i) = finRotate 5 (e i) := by
      fin_cases i <;> decide
    exact relabel e he0 hrot

/-- A `C₅` family of five bridge endpoint pairs with ten distinct actual
cycle vertices contains a `K₃,₃` subdivision. The endpoint indices and
their orientation are constructed internally. -/
theorem hasTopologicalMinor_K33_of_five_endpoint_C5
    (B : Fin 5 ↪ C.Bridge)
    (x y : Fin 5 → V)
    (hx : ∀ i, x i ∈ (B i).attachments)
    (hy : ∀ i, y i ∈ (B i).attachments)
    (hxy : ∀ i, x i ≠ y i)
    (hsep : ∀ i j, i ≠ j →
      x i ≠ x j ∧ x i ≠ y j ∧ y i ≠ x j ∧ y i ≠ y j)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates {x i, y i} {x j, y j} ↔
        finRotate 5 i = j ∨ finRotate 5 j = i)) :
    HasTopologicalMinor G K33 := by
  classical

  have hxC (i : Fin 5) : x i ∈ C.vertices :=
    (B i).attachments_subset (hx i)
  have hyC (i : Fin 5) : y i ∈ C.vertices :=
    (B i).attachments_subset (hy i)

  have exu : ∀ i : Fin 5, ∃ k : Fin C.walk.length,
      C.vertexAt k = x i := by
    intro i
    rw [← C.range_vertexAt] at hxC
    exact hxC i

  have exv : ∀ i : Fin 5, ∃ k : Fin C.walk.length,
      C.vertexAt k = y i := by
    intro i
    rw [← C.range_vertexAt] at hyC
    exact hyC i

  choose u hu using exu
  choose v hv using exv

  have huv_ne (i : Fin 5) : u i ≠ v i := by
    intro h
    apply hxy i
    rw [← hu i, ← hv i, h]

  let l : Fin 5 → Fin C.walk.length :=
    fun i => if u i < v i then u i else v i
  let r : Fin 5 → Fin C.walk.length :=
    fun i => if u i < v i then v i else u i

  have hlr (i : Fin 5) : l i < r i := by
    by_cases h : u i < v i
    · simp [l, r, h]
    · have h' : v i < u i := by
        have hn := huv_ne i
        omega
      simpa [l, r, h] using h'

  have hl (i : Fin 5) :
      C.vertexAt (l i) ∈ (B i).attachments := by
    by_cases h : u i < v i
    · simpa [l, h, hu i] using hx i
    · simpa [l, h, hv i] using hy i

  have hr (i : Fin 5) :
      C.vertexAt (r i) ∈ (B i).attachments := by
    by_cases h : u i < v i
    · simpa [r, h, hv i] using hy i
    · simpa [r, h, hu i] using hx i

  have hpair (i : Fin 5) :
      ({C.vertexAt (l i), C.vertexAt (r i)} : Set V) =
        ({x i, y i} : Set V) := by
    by_cases h : u i < v i
    · simp [l, r, h, hu i, hv i]
    · ext z
      simp [l, r, h, hu i, hv i, or_comm]

  have hsep' :
      ∀ i j, i ≠ j →
        l i ≠ l j ∧ l i ≠ r j ∧
          r i ≠ l j ∧ r i ≠ r j := by
    intro i j hij
    obtain ⟨hxx, hxy', hyx, hyy⟩ := hsep i j hij

    have huu : u i ≠ u j := by
      intro h
      apply hxx
      rw [← hu i, ← hu j, h]

    have huv : u i ≠ v j := by
      intro h
      apply hxy'
      rw [← hu i, ← hv j, h]

    have hvu : v i ≠ u j := by
      intro h
      apply hyx
      rw [← hv i, ← hu j, h]

    have hvv : v i ≠ v j := by
      intro h
      apply hyy
      rw [← hv i, ← hv j, h]

    by_cases hi : u i < v i
    · by_cases hj : u j < v j
      · simpa [l, r, hi, hj] using
          (show u i ≠ u j ∧ u i ≠ v j ∧
              v i ≠ u j ∧ v i ≠ v j from
            ⟨huu, huv, hvu, hvv⟩)
      · simpa [l, r, hi, hj] using
          (show u i ≠ v j ∧ u i ≠ u j ∧
              v i ≠ v j ∧ v i ≠ u j from
            ⟨huv, huu, hvv, hvu⟩)
    · by_cases hj : u j < v j
      · simpa [l, r, hi, hj] using
          (show v i ≠ u j ∧ v i ≠ v j ∧
              u i ≠ u j ∧ u i ≠ v j from
            ⟨hvu, hvv, huu, huv⟩)
      · simpa [l, r, hi, hj] using
          (show v i ≠ v j ∧ v i ≠ u j ∧
              u i ≠ v j ∧ u i ≠ u j from
            ⟨hvv, hvu, huv, huu⟩)

  have hAlt' :
      ∀ i j, i ≠ j →
        (C.Alternates
            {C.vertexAt (l i), C.vertexAt (r i)}
            {C.vertexAt (l j), C.vertexAt (r j)} ↔
          finRotate 5 i = j ∨ finRotate 5 j = i) := by
    intro i j hij
    rw [hpair i, hpair j]
    exact hAlt i j hij

  exact C.hasTopologicalMinor_K33_of_five_pair_C5
    B l r hlr hsep' hl hr hAlt'

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor

variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- Interleaving ordered endpoint pairs have no common cycle index. -/
lemma pair_indices_ne_of_alternates
    {i j k l : Fin C.walk.length}
    (hij : i < j) (hkl : k < l)
    (hAlt :
      C.Alternates
        ({C.vertexAt i, C.vertexAt j} : Set V)
        ({C.vertexAt k, C.vertexAt l} : Set V)) :
    i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l := by
  rcases
      (C.alternates_pairs_iff i j k l hij hkl).1 hAlt with h | h
  · omega
  · omega

/-- Two two-element subsets of the cycle that alternate are disjoint.

This is stronger than endpoint distinctness inside each pair: alternation
forces all four endpoints to occur at four distinct cycle positions. -/
lemma disjoint_of_alternates_pairs_on_cycle
    {a b c d : V}
    (ha : a ∈ C.vertices) (hb : b ∈ C.vertices)
    (hc : c ∈ C.vertices) (hd : d ∈ C.vertices)
    (hAlt :
      C.Alternates
        ({a, b} : Set V) ({c, d} : Set V)) :
    Disjoint ({a, b} : Set V) ({c, d} : Set V) := by
  classical
  have hab : a ≠ b :=
    C.left_ne_of_alternates_pair hAlt
  have hcd : c ≠ d :=
    C.left_ne_of_alternates_pair (C.alternates_symm hAlt)

  have ha' := ha
  have hb' := hb
  have hc' := hc
  have hd' := hd
  rw [← C.range_vertexAt] at ha' hb' hc' hd'
  obtain ⟨ia, hia⟩ := ha'
  obtain ⟨ib, hib⟩ := hb'
  obtain ⟨ic, hic⟩ := hc'
  obtain ⟨id, hid⟩ := hd'

  have hiab : ia ≠ ib := by
    intro h
    apply hab
    exact hia.symm.trans ((congrArg C.vertexAt h).trans hib)

  have hicd : ic ≠ id := by
    intro h
    apply hcd
    exact hic.symm.trans ((congrArg C.vertexAt h).trans hid)

  let p₀ : Fin C.walk.length :=
    if ia < ib then ia else ib
  let p₁ : Fin C.walk.length :=
    if ia < ib then ib else ia
  let q₀ : Fin C.walk.length :=
    if ic < id then ic else id
  let q₁ : Fin C.walk.length :=
    if ic < id then id else ic

  have hp : p₀ < p₁ := by
    by_cases h : ia < ib
    · simp [p₀, p₁, h]
    · have hle : ib ≤ ia := le_of_not_gt h
      have hlt : ib < ia :=
        lt_of_le_of_ne hle (Ne.symm hiab)
      simpa [p₀, p₁, h] using hlt

  have hq : q₀ < q₁ := by
    by_cases h : ic < id
    · simp [q₀, q₁, h]
    · have hle : id ≤ ic := le_of_not_gt h
      have hlt : id < ic :=
        lt_of_le_of_ne hle (Ne.symm hicd)
      simpa [q₀, q₁, h] using hlt

  have hpSet :
      ({C.vertexAt p₀, C.vertexAt p₁} : Set V) =
        ({a, b} : Set V) := by
    by_cases h : ia < ib
    · simp [p₀, p₁, h, hia, hib]
    · ext z
      simp [p₀, p₁, h, hia, hib, or_comm]

  have hqSet :
      ({C.vertexAt q₀, C.vertexAt q₁} : Set V) =
        ({c, d} : Set V) := by
    by_cases h : ic < id
    · simp [q₀, q₁, h, hic, hid]
    · ext z
      simp [q₀, q₁, h, hic, hid, or_comm]

  have hAlt' :
      C.Alternates
        ({C.vertexAt p₀, C.vertexAt p₁} : Set V)
        ({C.vertexAt q₀, C.vertexAt q₁} : Set V) := by
    rw [hpSet, hqSet]
    exact hAlt

  have hne :=
    C.pair_indices_ne_of_alternates hp hq hAlt'

  apply Set.disjoint_left.mpr
  intro z hzP hzQ
  rw [← hpSet] at hzP
  rw [← hqSet] at hzQ
  have hzP' :
      z = C.vertexAt p₀ ∨ z = C.vertexAt p₁ := by
    simpa using hzP
  have hzQ' :
      z = C.vertexAt q₀ ∨ z = C.vertexAt q₁ := by
    simpa using hzQ
  rcases hzP' with hp0 | hp1 <;>
    rcases hzQ' with hq0 | hq1
  · exact hne.1
      (C.vertexAt.injective (hp0.symm.trans hq0))
  · exact hne.2.1
      (C.vertexAt.injective (hp0.symm.trans hq1))
  · exact hne.2.2.1
      (C.vertexAt.injective (hp1.symm.trans hq0))
  · exact hne.2.2.2
      (C.vertexAt.injective (hp1.symm.trans hq1))

/-- Consecutive endpoint pairs in a `C₅` crossing family are disjoint. -/
theorem consecutive_endpoint_pairs_disjoint_of_C5
    (B : Fin 5 ↪ C.Bridge)
    (x y : Fin 5 → V)
    (hx : ∀ i, x i ∈ (B i).attachments)
    (hy : ∀ i, y i ∈ (B i).attachments)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates
          ({x i, y i} : Set V)
          ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i)) :
    ∀ i j, i ≠ j →
      (finRotate 5 i = j ∨ finRotate 5 j = i) →
      Disjoint
        ({x i, y i} : Set V)
        ({x j, y j} : Set V) := by
  intro i j hij hcon
  exact C.disjoint_of_alternates_pairs_on_cycle
    ((B i).attachments_subset (hx i))
    ((B i).attachments_subset (hy i))
    ((B j).attachments_subset (hx j))
    ((B j).attachments_subset (hy j))
    ((hAlt i j hij).2 hcon)

/-- An overlap between two distinct endpoint pairs in a `C₅` crossing
family can occur only between nonconsecutive indices. -/
theorem overlap_only_nonconsecutive_of_five_endpoint_C5
    (B : Fin 5 ↪ C.Bridge)
    (x y : Fin 5 → V)
    (hx : ∀ i, x i ∈ (B i).attachments)
    (hy : ∀ i, y i ∈ (B i).attachments)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates
          ({x i, y i} : Set V)
          ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i))
    {i j : Fin 5} (hij : i ≠ j)
    (hov :
      ¬ Disjoint
        ({x i, y i} : Set V)
        ({x j, y j} : Set V)) :
    finRotate 5 i ≠ j ∧ finRotate 5 j ≠ i := by
  constructor
  · intro h
    apply hov
    exact C.consecutive_endpoint_pairs_disjoint_of_C5
      B x y hx hy hAlt i j hij (Or.inl h)
  · intro h
    apply hov
    exact C.consecutive_endpoint_pairs_disjoint_of_C5
      B x y hx hy hAlt i j hij (Or.inr h)

/-- A five-pair `C₅` endpoint family is either globally ten-distinct,
or some nonconsecutive pair of bridges shares a selected endpoint.

Thus all remaining endpoint-overlap analysis is confined to the five
distance-two pairs of the conflict cycle. -/
theorem five_endpoint_C5_distinct_or_nonconsecutive_overlap
    (B : Fin 5 ↪ C.Bridge)
    (x y : Fin 5 → V)
    (hx : ∀ i, x i ∈ (B i).attachments)
    (hy : ∀ i, y i ∈ (B i).attachments)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates
          ({x i, y i} : Set V)
          ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i)) :
    (∀ i j, i ≠ j →
      x i ≠ x j ∧ x i ≠ y j ∧
        y i ≠ x j ∧ y i ≠ y j) ∨
    ∃ i j : Fin 5,
      i ≠ j ∧
      finRotate 5 i ≠ j ∧
      finRotate 5 j ≠ i ∧
      ¬ Disjoint
        ({x i, y i} : Set V)
        ({x j, y j} : Set V) := by
  classical

  by_cases hs :
      ∀ i j, i ≠ j →
        x i ≠ x j ∧ x i ≠ y j ∧
          y i ≠ x j ∧ y i ≠ y j
  · exact Or.inl hs

  · right
    push Not at hs
    obtain ⟨i, j, hij, hbad⟩ := hs

    have hov :
        ¬ Disjoint
          ({x i, y i} : Set V)
          ({x j, y j} : Set V) := by
      intro hd
      have H := Set.disjoint_left.mp hd

      have hxx : x i ≠ x j := by
        intro h
        exact H
          (show x i ∈ ({x i, y i} : Set V) by simp)
          (show x i ∈ ({x j, y j} : Set V) by
            simp [h])

      have hxy : x i ≠ y j := by
        intro h
        exact H
          (show x i ∈ ({x i, y i} : Set V) by simp)
          (show x i ∈ ({x j, y j} : Set V) by
            simp [h])

      have hyx : y i ≠ x j := by
        intro h
        exact H
          (show y i ∈ ({x i, y i} : Set V) by simp)
          (show y i ∈ ({x j, y j} : Set V) by
            simp [h])

      have hyy : y i ≠ y j := by
        intro h
        exact H
          (show y i ∈ ({x i, y i} : Set V) by simp)
          (show y i ∈ ({x j, y j} : Set V) by
            simp [h])

      exact hyy (hbad hxx hxy hyx)

    have hn :=
      C.overlap_only_nonconsecutive_of_five_endpoint_C5
        B x y hx hy hAlt hij hov

    exact ⟨i, j, hij, hn.1, hn.2, hov⟩

/-- For five pairs, distinguish ten distinct endpoints from an overlap of
nonconsecutive pairs. -/
theorem hasTopologicalMinor_K33_or_nonconsecutive_overlap_of_five_endpoint_C5
    (B : Fin 5 ↪ C.Bridge)
    (x y : Fin 5 → V)
    (hx : ∀ i, x i ∈ (B i).attachments)
    (hy : ∀ i, y i ∈ (B i).attachments)
    (hxy : ∀ i, x i ≠ y i)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates
          ({x i, y i} : Set V)
          ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i)) :
    HasTopologicalMinor G K33 ∨
    ∃ i j : Fin 5,
      i ≠ j ∧
      finRotate 5 i ≠ j ∧
      finRotate 5 j ≠ i ∧
      ¬ Disjoint
        ({x i, y i} : Set V)
        ({x j, y j} : Set V) := by
  rcases
      C.five_endpoint_C5_distinct_or_nonconsecutive_overlap
        B x y hx hy hAlt with hsep | hov
  · exact Or.inl
      (C.hasTopologicalMinor_K33_of_five_endpoint_C5
        B x y hx hy hxy hsep hAlt)
  · exact Or.inr hov

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor

variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- Distinct vertices of `C₅` have different cyclic neighborhoods. -/
private lemma exists_C5_separating_neighbor
    (i j : Fin 5) (hij : i ≠ j) :
    ∃ k : Fin 5,
      k ≠ i ∧ k ≠ j ∧
      (((finRotate 5 i = k ∨ finRotate 5 k = i) ∧
          ¬ (finRotate 5 j = k ∨ finRotate 5 k = j)) ∨
        ((finRotate 5 j = k ∨ finRotate 5 k = j) ∧
          ¬ (finRotate 5 i = k ∨ finRotate 5 k = i))) := by
  fin_cases i <;> fin_cases j <;>
    simp_all [finRotate_apply] <;> decide

theorem five_endpoint_pair_sets_injective_of_C5
    (x y : Fin 5 → V)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates ({x i, y i} : Set V) ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i)) :
    Function.Injective (fun i : Fin 5 => ({x i, y i} : Set V)) := by
  intro i j heq
  change ({x i, y i} : Set V) = ({x j, y j} : Set V) at heq
  by_contra hij
  obtain ⟨k, hki, hkj, hsep⟩ :=
    exists_C5_separating_neighbor i j hij
  rcases hsep with ⟨hik, hjk⟩ | ⟨hjk, hik⟩
  · have hi :=
      (hAlt i k hki.symm).2 hik
    have hj : C.Alternates ({x j, y j} : Set V)
        ({x k, y k} : Set V) := by
      simpa only [← heq] using hi
    exact hjk ((hAlt j k hkj.symm).1 hj)
  · have hj :=
      (hAlt j k hkj.symm).2 hjk
    have hi : C.Alternates ({x i, y i} : Set V)
        ({x k, y k} : Set V) := by
      simpa only [heq] using hj
    exact hik ((hAlt i k hki.symm).1 hi)

/-- Every selected pair in an exact `C₅` crossing family has two distinct
endpoints. This follows already from alternation with its successor. -/
theorem five_endpoint_pair_ne_of_C5
    (x y : Fin 5 → V)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates
          ({x i, y i} : Set V)
          ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i)) :
    ∀ i, x i ≠ y i := by
  intro i

  have hs :
      i ≠ finRotate 5 i := by
    fin_cases i <;> decide

  have h :
      C.Alternates
        ({x i, y i} : Set V)
        ({x (finRotate 5 i), y (finRotate 5 i)} : Set V) :=
    (hAlt i (finRotate 5 i) hs).2 (Or.inl rfl)

  exact C.left_ne_of_alternates_pair h

/-- Two different labels in a `C₅` endpoint family cannot identify both
selected endpoints, either with the same orientation or with reversed
orientation. -/
theorem no_double_endpoint_overlap_of_C5
    (x y : Fin 5 → V)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates
          ({x i, y i} : Set V)
          ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i))
    {i j : Fin 5} (hij : i ≠ j) :
    ¬ ((x i = x j ∧ y i = y j) ∨
       (x i = y j ∧ y i = x j)) := by
  intro h

  have hset :
      ({x i, y i} : Set V) =
        ({x j, y j} : Set V) := by
    rcases h with ⟨hxx, hyy⟩ | ⟨hxy, hyx⟩
    · ext z
      simp [hxx, hyy]
    · ext z
      simp [hxy, hyx, or_comm]

  exact hij
    (C.five_endpoint_pair_sets_injective_of_C5
      x y hAlt hset)

/-- If two different selected pairs share one endpoint, they cannot share
the other endpoint as well. Thus every genuine overlap of selected pairs
in an exact `C₅` family is a single-endpoint overlap. -/
theorem second_endpoint_ne_of_common_first_C5
    (x y : Fin 5 → V)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates
          ({x i, y i} : Set V)
          ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i))
    {i j : Fin 5} (hij : i ≠ j)
    (hxx : x i = x j) :
    y i ≠ y j := by
  intro hyy
  exact C.no_double_endpoint_overlap_of_C5
    x y hAlt hij (Or.inl ⟨hxx, hyy⟩)

/-- The same single-overlap conclusion for the crossed orientation. -/
theorem second_endpoint_ne_of_crossed_common_C5
    (x y : Fin 5 → V)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates
          ({x i, y i} : Set V)
          ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i))
    {i j : Fin 5} (hij : i ≠ j)
    (hxy : x i = y j) :
    y i ≠ x j := by
  intro hyx
  exact C.no_double_endpoint_overlap_of_C5
    x y hAlt hij (Or.inr ⟨hxy, hyx⟩)

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle.Bridge.Route

universe u
open _root_.SimpleGraph
open TopologicalMinor

variable {V : Type u} {G : SimpleGraph V} {C : Cycle G}
variable {B D : C.Bridge} {a z b : V}

/-- Routes in distinct bridges sharing exactly one endpoint concatenate
to a simple path when their other endpoints are distinct. -/
theorem append_isPath_of_common_endpoint
    (P : B.Route a z) (Q : D.Route z b)
    (hBD : B ≠ D) (hab : a ≠ b) :
    (P.walk.append Q.walk).IsPath := by
  apply P.isPath.append_of_common_eq Q.isPath
  intro x hxP hxQ
  rcases P.common_vertex_is_endpoint Q hBD hxP hxQ with ⟨hP, hQ⟩
  rcases hP with rfl | rfl
  · rcases hQ with h | h
    · exact (P.endpoints_ne h).elim
    · exact (hab h).elim
  · rcases hQ with h | h
    · rfl
    · exact (Q.endpoints_ne h).elim

/-- The concatenated route meets the cycle only at its two outer endpoints
and at the common endpoint. -/
lemma mem_cycle_append_iff
    (P : B.Route a z) (Q : D.Route z b) {x : V}
    (hx : x ∈ (P.walk.append Q.walk).support) :
    x ∈ C.vertices ↔ x = a ∨ x = z ∨ x = b := by
  constructor
  · intro hc
    rcases (Walk.mem_support_append_iff P.walk Q.walk).mp hx with hp | hq
    · rcases (P.on_cycle_iff_endpoint hp).mp hc with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases (Q.on_cycle_iff_endpoint hq).mp hc with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  · rintro (rfl | rfl | rfl)
    · exact B.attachments_subset P.left_attachment
    · exact B.attachments_subset P.right_attachment
    · exact D.attachments_subset Q.right_attachment

/-- The common endpoint is the only cycle vertex that can be internal
to the concatenated path. -/
lemma internal_cycle_eq_common
    (P : B.Route a z) (Q : D.Route z b) {x : V}
    (hx : x ∈ internalVertexSet (P.walk.append Q.walk))
    (hc : x ∈ C.vertices) : x = z := by
  rcases (P.mem_cycle_append_iff Q hx.1).mp hc with h | h | h
  · exact (hx.2.1 h).elim
  · exact h
  · exact (hx.2.2 h).elim

end GraphFormalization.CycleBridge.Cycle.Bridge.Route

namespace GraphFormalization.CycleBridge.Cycle

universe u
open _root_.SimpleGraph
open TopologicalMinor

variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- If two distinct `C₅` endpoint pairs share their first endpoint, their
two bridge routes splice to a simple path between the remaining endpoints.
The shared endpoint is its unique internal cycle vertex. -/
theorem exists_spliced_path_of_common_first_C5
    (B : Fin 5 ↪ C.Bridge)
    (x y : Fin 5 → V)
    (hx : ∀ i, x i ∈ (B i).attachments)
    (hy : ∀ i, y i ∈ (B i).attachments)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates ({x i, y i} : Set V) ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i))
    {i j : Fin 5} (hij : i ≠ j) (hxx : x i = x j) :
    ∃ p : G.Walk (y i) (y j),
      p.IsPath ∧
      x i ∈ internalVertexSet p ∧
      ∀ z, z ∈ internalVertexSet p →
        z ∈ C.vertices → z = x i := by
  have hpair := C.five_endpoint_pair_ne_of_C5 x y hAlt
  have hBD : B i ≠ B j := fun h => hij (B.injective h)
  have hyij : y i ≠ y j :=
    C.second_endpoint_ne_of_common_first_C5 x y hAlt hij hxx

  let P := (B i).route (hy i) (hx i) (hpair i).symm
  let Q : (B j).Route (x i) (y j) := by
    rw [hxx]
    exact (B j).route (hx j) (hy j) (hpair j)

  let p := P.walk.append Q.walk
  have hp : p.IsPath :=
    P.append_isPath_of_common_endpoint Q hBD hyij

  have hright : x i ≠ y j := by
    intro h
    exact hpair j (hxx.symm.trans h)

  have hz :
      x i ∈ internalVertexSet p := by
    refine ⟨?_, hpair i, hright⟩
    exact (Walk.mem_support_append_iff P.walk Q.walk).2
      (Or.inl P.walk.end_mem_support)

  refine ⟨p, hp, hz, ?_⟩
  intro z hz' hzC
  exact P.internal_cycle_eq_common Q hz' hzC

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle

universe u
open _root_.SimpleGraph
open TopologicalMinor

variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- The standard nine-point single-overlap `C₅` word
`(0/2),1,4,0,3,4,2,3,1` contains a subdivision of `K₃,₃`. -/
theorem hasTopologicalMinor_K33_of_nine_point_C5_overlap_02
    (f : Fin 9 ↪o Fin C.walk.length) (B : Fin 5 ↪ C.Bridge)
    (h03 : C.vertexAt (f 0) ∈ (B 0).attachments ∧ C.vertexAt (f 3) ∈ (B 0).attachments)
    (h18 : C.vertexAt (f 1) ∈ (B 1).attachments ∧ C.vertexAt (f 8) ∈ (B 1).attachments)
    (h60 : C.vertexAt (f 6) ∈ (B 2).attachments ∧ C.vertexAt (f 0) ∈ (B 2).attachments)
    (h47 : C.vertexAt (f 4) ∈ (B 3).attachments ∧ C.vertexAt (f 7) ∈ (B 3).attachments)
    (h25 : C.vertexAt (f 2) ∈ (B 4).attachments ∧ C.vertexAt (f 5) ∈ (B 4).attachments) :
    HasTopologicalMinor G K33 := by
  classical

  let a : Fin 9 ↪ V := f.toEmbedding.trans C.vertexAt
  have ha (i : Fin 9) : a i ∈ C.vertices := C.vertexAt_mem (f i)
  have hne (i j : Fin 9) (h : i ≠ j) : a i ≠ a j := a.injective.ne h

  let P0 := (B 0).route h03.1 h03.2 (hne 0 3 (by decide))
  let P1 := (B 1).route h18.1 h18.2 (hne 1 8 (by decide))
  let P2 := (B 2).route h60.1 h60.2 (hne 6 0 (by decide))
  let P3 := (B 3).route h47.1 h47.2 (hne 4 7 (by decide))
  let P4 := (B 4).route h25.1 h25.2 (hne 2 5 (by decide))

  let A01 := C.forwardArc (f 0) (f 1) (f.monotone (by decide))
  let A12 := C.forwardArc (f 1) (f 2) (f.monotone (by decide))
  let A23 := C.forwardArc (f 2) (f 3) (f.monotone (by decide))
  let A34 := C.forwardArc (f 3) (f 4) (f.monotone (by decide))
  let A45 := C.forwardArc (f 4) (f 5) (f.monotone (by decide))
  let A56 := C.forwardArc (f 5) (f 6) (f.monotone (by decide))
  let A78 := C.forwardArc (f 7) (f 8) (f.monotone (by decide))

  have hP2A56 {x : V} (hxP : x ∈ P2.walk.reverse.support)
      (hxA : x ∈ A56.reverse.support) : x = a 6 := by
    have hxP' : x ∈ P2.walk.support := by
      simpa only [Walk.support_reverse, List.mem_reverse] using hxP
    have hxA' : x ∈ A56.support := by
      simpa only [Walk.support_reverse, List.mem_reverse] using hxA
    have hxC : x ∈ C.vertices := by
      obtain ⟨t, _, _, he⟩ := C.mem_forwardArc_support _ hxA'
      exact he ▸ C.vertexAt_mem t
    rcases (P2.on_cycle_iff_endpoint hxP').mp hxC with h6 | h0
    · exact h6
    · subst x
      obtain ⟨t, h5t, _, he⟩ := C.mem_forwardArc_support _ hxA'
      have ht0 : t = f 0 := by
        apply C.vertexAt.injective
        simpa [a] using he
      subst t
      exact (not_le_of_gt (f.strictMono (show (0 : Fin 9) < 5 by decide)) h5t).elim

  let U := P2.walk.reverse.append A56.reverse
  have hU : U.IsPath := by
    apply P2.isPath.reverse.append_of_common_eq
      (C.forwardArc_isPath (f 5) (f 6) (f.monotone (by decide))).reverse
    intro x hxP hxA
    exact hP2A56 hxP hxA

  have hP1A78 {x : V} (hxP : x ∈ P1.walk.support)
      (hxA : x ∈ A78.reverse.support) : x = a 8 := by
    have hxA' : x ∈ A78.support := by
      simpa only [Walk.support_reverse, List.mem_reverse] using hxA
    have hxC : x ∈ C.vertices := by
      obtain ⟨t, _, _, he⟩ := C.mem_forwardArc_support _ hxA'
      exact he ▸ C.vertexAt_mem t
    rcases (P1.on_cycle_iff_endpoint hxP).mp hxC with h1 | h8
    · subst x
      obtain ⟨t, h7t, _, he⟩ := C.mem_forwardArc_support _ hxA'
      have ht1 : t = f 1 := by
        apply C.vertexAt.injective
        simpa [a] using he
      subst t
      exact (not_le_of_gt (f.strictMono (show (1 : Fin 9) < 7 by decide)) h7t).elim
    · exact h8

  let V1 := P1.walk.append A78.reverse
  have hV1 : V1.IsPath := by
    apply P1.isPath.append_of_common_eq
      (C.forwardArc_isPath (f 7) (f 8) (f.monotone (by decide))).reverse
    intro x hxP hxA
    exact hP1A78 hxP hxA

  have h13B : B 1 ≠ B 3 :=
    fun h => (show (1 : Fin 5) ≠ 3 by decide) (B.injective h)

  have hP1P3 {x : V} (hx1 : x ∈ P1.walk.support)
      (hx3 : x ∈ P3.walk.support) : False := by
    by_cases hxC : x ∈ C.vertices
    · rcases (P1.on_cycle_iff_endpoint hx1).mp hxC with h1 | h8 <;>
        rcases (P3.on_cycle_iff_endpoint hx3).mp hxC with h4 | h7
      · apply hne 1 4 (by decide); simpa [a] using h1.symm.trans h4
      · apply hne 1 7 (by decide); simpa [a] using h1.symm.trans h7
      · apply hne 8 4 (by decide); simpa [a] using h8.symm.trans h4
      · apply hne 8 7 (by decide); simpa [a] using h8.symm.trans h7
    · have hx1I : x ∈ (B 1).interior :=
        P1.internal_mem x hx1
          (fun h => hxC (h.symm ▸ ha 1)) (fun h => hxC (h.symm ▸ ha 8))
      have hx3I : x ∈ (B 3).interior :=
        P3.internal_mem x hx3
          (fun h => hxC (h.symm ▸ ha 4)) (fun h => hxC (h.symm ▸ ha 7))
      exact Set.disjoint_left.mp (Bridge.interiors_disjoint h13B) hx1I hx3I

  have hV1P3 {x : V} (hxV : x ∈ V1.support)
      (hxP : x ∈ P3.walk.reverse.support) : x = a 7 := by
    have hxP' : x ∈ P3.walk.support := by
      simpa only [Walk.support_reverse, List.mem_reverse] using hxP
    rcases (Walk.mem_support_append_iff _ _).mp hxV with hx1 | hx78
    · exact (hP1P3 hx1 hxP').elim
    · have hx78' : x ∈ A78.support := by
        simpa only [Walk.support_reverse, List.mem_reverse] using hx78
      have hxC : x ∈ C.vertices := by
        obtain ⟨t, _, _, he⟩ := C.mem_forwardArc_support _ hx78'
        exact he ▸ C.vertexAt_mem t
      rcases (P3.on_cycle_iff_endpoint hxP').mp hxC with h4 | h7
      · subst x
        obtain ⟨t, h7t, _, he⟩ := C.mem_forwardArc_support _ hx78'
        have ht4 : t = f 4 := by
          apply C.vertexAt.injective
          simpa [a] using he
        subst t
        exact (not_le_of_gt (f.strictMono (show (4 : Fin 9) < 7 by decide)) h7t).elim
      · exact h7

  let Vp := V1.append P3.walk.reverse
  have hV : Vp.IsPath := by
    apply hV1.append_of_common_eq P3.isPath.reverse
    intro x hxV hxP
    exact hV1P3 hxV hxP

  let g : Fin 7 ↪ Fin 9 := ⟨![0, 1, 2, 3, 4, 5, 7], by decide⟩
  let jn : Fin 3 ↪ Fin 9 := ⟨![6, 8, 7], by decide⟩
  let region (t : Fin 15) (x : V) : Prop :=
    if ht : t.val < 7 then
      ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧ C.vertexAt k = x
    else if _ : t.val < 12 then
      x ∈ (B ⟨t.val - 7, by omega⟩).interior
    else
      x = a (jn ⟨t.val - 12, by have := t.isLt; omega⟩)

  have gap_on_cycle {s : Fin 9} {x : V}
      (hx : ∃ k, C.Gap f s k ∧ C.vertexAt k = x) : x ∈ C.vertices := by
    obtain ⟨k, _, rfl⟩ := hx
    exact C.vertexAt_mem k

  have gap_avoids {s : Fin 9} {x : V}
      (hx : ∃ k, C.Gap f s k ∧ C.vertexAt k = x) (r : Fin 9) :
      x ≠ a r := by
    rintro rfl
    obtain ⟨k, hk, he⟩ := hx
    apply C.gap_avoids_marked f s r hk
    apply C.vertexAt.injective
    simpa [a] using he

  have hdisj {t u : Fin 15} (htu : t ≠ u) {x : V}
      (htx : region t x) (hux : region u x) : False := by
    by_cases ht7 : t.val < 7
    · have htxG : ∃ k, C.Gap f (g ⟨t.val, ht7⟩) k ∧ C.vertexAt k = x := by
        simpa [region, ht7] using htx
      by_cases hu7 : u.val < 7
      · have huxG : ∃ k, C.Gap f (g ⟨u.val, hu7⟩) k ∧ C.vertexAt k = x := by
          simpa [region, hu7] using hux
        obtain ⟨k, hk, hkx⟩ := htxG
        obtain ⟨l, hl, hlx⟩ := huxG
        have hkl : k = l := C.vertexAt.injective (hkx.trans hlx.symm)
        subst l
        have hgu : g ⟨t.val, ht7⟩ ≠ g ⟨u.val, hu7⟩ := by
          intro he
          have hv : t.val = u.val := by
            simpa using congrArg Fin.val (g.injective he)
          exact htu (Fin.ext hv)
        exact C.gap_disjoint f hgu hk hl
      · by_cases hu12 : u.val < 12
        · have huxI : x ∈ (B ⟨u.val - 7, by omega⟩).interior := by
            simpa [region, hu7, hu12] using hux
          exact (B _).interior_not_on_cycle huxI (gap_on_cycle htxG)
        · have huxJ :
              x = a (jn ⟨u.val - 12, by have := u.isLt; omega⟩) := by
            simpa [region, hu7, hu12] using hux
          exact (gap_avoids htxG _) huxJ
    · by_cases ht12 : t.val < 12
      · have htxI : x ∈ (B ⟨t.val - 7, by omega⟩).interior := by
          simpa [region, ht7, ht12] using htx
        by_cases hu7 : u.val < 7
        · have huxG : ∃ k, C.Gap f (g ⟨u.val, hu7⟩) k ∧ C.vertexAt k = x := by
            simpa [region, hu7] using hux
          exact (B _).interior_not_on_cycle htxI (gap_on_cycle huxG)
        · by_cases hu12 : u.val < 12
          · have huxI : x ∈ (B ⟨u.val - 7, by omega⟩).interior := by
              simpa [region, hu7, hu12] using hux
            have hB := B.injective (Bridge.eq_of_common_interior htxI huxI)
            have hv := congrArg Fin.val hB
            apply htu
            apply Fin.ext
            change t.val = u.val
            change t.val - 7 = u.val - 7 at hv
            omega
          · have huxJ :
                x = a (jn ⟨u.val - 12, by have := u.isLt; omega⟩) := by
              simpa [region, hu7, hu12] using hux
            exact (B _).interior_not_on_cycle htxI (huxJ ▸ ha _)
      · have htxJ :
            x = a (jn ⟨t.val - 12, by have := t.isLt; omega⟩) := by
          simpa [region, ht7, ht12] using htx
        by_cases hu7 : u.val < 7
        · have huxG : ∃ k, C.Gap f (g ⟨u.val, hu7⟩) k ∧ C.vertexAt k = x := by
            simpa [region, hu7] using hux
          exact (gap_avoids huxG _) htxJ
        · by_cases hu12 : u.val < 12
          · have huxI : x ∈ (B ⟨u.val - 7, by omega⟩).interior := by
              simpa [region, hu7, hu12] using hux
            exact (B _).interior_not_on_cycle huxI (htxJ ▸ ha _)
          · have huxJ :
                x = a (jn ⟨u.val - 12, by have := u.isLt; omega⟩) := by
              simpa [region, hu7, hu12] using hux
            have hj :
                (⟨t.val - 12, by have := t.isLt; omega⟩ : Fin 3) =
                ⟨u.val - 12, by have := u.isLt; omega⟩ := by
              apply jn.injective
              apply a.injective
              exact htxJ.symm.trans huxJ
            have hv := congrArg Fin.val hj
            apply htu
            apply Fin.ext
            change t.val = u.val
            change t.val - 12 = u.val - 12 at hv
            omega

  let ix : Fin 3 ⊕ Fin 3 ↪ Fin 9 :=
    { toFun := Sum.elim ![0, 2, 4] ![1, 3, 5], inj' := by decide }
  let b : Fin 3 ⊕ Fin 3 ↪ V := ix.trans a

  have hix_lt_six (z : Fin 3 ⊕ Fin 3) : (ix z).val < 6 := by
    rcases z with z | z <;> fin_cases z <;> decide
  have hjn_ge_six (r : Fin 3) : 6 ≤ (jn r).val := by
    fin_cases r <;> decide

  have hav (t : Fin 15) {x : V} (hx : region t x) : x ∉ Set.range b := by
    rintro ⟨z, hz⟩
    change a (ix z) = x at hz
    by_cases ht7 : t.val < 7
    · have hxG : ∃ k, C.Gap f (g ⟨t.val, ht7⟩) k ∧ C.vertexAt k = x := by
        simpa [region, ht7] using hx
      exact (gap_avoids hxG (ix z)) hz.symm
    · by_cases ht12 : t.val < 12
      · have hxI : x ∈ (B ⟨t.val - 7, by omega⟩).interior := by
          simpa [region, ht7, ht12] using hx
        exact (B _).interior_not_on_cycle hxI (hz ▸ ha (ix z))
      · let r : Fin 3 := ⟨t.val - 12, by have := t.isLt; omega⟩
        have hxJ : x = a (jn r) := by
          simpa [region, ht7, ht12, r] using hx
        have he : ix z = jn r := by
          apply a.injective
          exact hz.trans hxJ
        have hv := congrArg Fin.val he
        have hlt := hix_lt_six z
        have hge := hjn_ge_six r
        omega

  have hA01 {x : V} (hx : x ∈ internalVertexSet A01) : region 0 x := by
    obtain ⟨k, hik, hkj, hk⟩ := C.internal_forwardArc _ hx
    simpa [region, g, Gap] using
      (show ∃ t, C.Gap f 0 t ∧ C.vertexAt t = x from ⟨k, ⟨hik, hkj⟩, hk⟩)
  have hA12 {x : V} (hx : x ∈ internalVertexSet A12) : region 1 x := by
    obtain ⟨k, hik, hkj, hk⟩ := C.internal_forwardArc _ hx
    simpa [region, g, Gap] using
      (show ∃ t, C.Gap f 1 t ∧ C.vertexAt t = x from ⟨k, ⟨hik, hkj⟩, hk⟩)
  have hA23 {x : V} (hx : x ∈ internalVertexSet A23) : region 2 x := by
    obtain ⟨k, hik, hkj, hk⟩ := C.internal_forwardArc _ hx
    simpa [region, g, Gap] using
      (show ∃ t, C.Gap f 2 t ∧ C.vertexAt t = x from ⟨k, ⟨hik, hkj⟩, hk⟩)
  have hA34 {x : V} (hx : x ∈ internalVertexSet A34) : region 3 x := by
    obtain ⟨k, hik, hkj, hk⟩ := C.internal_forwardArc _ hx
    simpa [region, g, Gap] using
      (show ∃ t, C.Gap f 3 t ∧ C.vertexAt t = x from ⟨k, ⟨hik, hkj⟩, hk⟩)
  have hA45 {x : V} (hx : x ∈ internalVertexSet A45) : region 4 x := by
    obtain ⟨k, hik, hkj, hk⟩ := C.internal_forwardArc _ hx
    simpa [region, g, Gap] using
      (show ∃ t, C.Gap f 4 t ∧ C.vertexAt t = x from ⟨k, ⟨hik, hkj⟩, hk⟩)
  have hA56 {x : V} (hx : x ∈ internalVertexSet A56) : region 5 x := by
    obtain ⟨k, hik, hkj, hk⟩ := C.internal_forwardArc _ hx
    simpa [region, g, Gap] using
      (show ∃ t, C.Gap f 5 t ∧ C.vertexAt t = x from ⟨k, ⟨hik, hkj⟩, hk⟩)
  have hA78 {x : V} (hx : x ∈ internalVertexSet A78) : region 6 x := by
    obtain ⟨k, hik, hkj, hk⟩ := C.internal_forwardArc _ hx
    simpa [region, g, Gap] using
      (show ∃ t, C.Gap f 7 t ∧ C.vertexAt t = x from ⟨k, ⟨hik, hkj⟩, hk⟩)

  have hP0 {x : V} (hx : x ∈ internalVertexSet P0.walk) : region 7 x := by
    simpa [region] using P0.internal_mem x hx.1 hx.2.1 hx.2.2
  have hP1 {x : V} (hx : x ∈ internalVertexSet P1.walk) : region 8 x := by
    simpa [region] using P1.internal_mem x hx.1 hx.2.1 hx.2.2
  have hP2 {x : V} (hx : x ∈ internalVertexSet P2.walk) : region 9 x := by
    simpa [region] using P2.internal_mem x hx.1 hx.2.1 hx.2.2
  have hP3 {x : V} (hx : x ∈ internalVertexSet P3.walk) : region 10 x := by
    simpa [region] using P3.internal_mem x hx.1 hx.2.1 hx.2.2
  have hP4 {x : V} (hx : x ∈ internalVertexSet P4.walk) : region 11 x := by
    simpa [region] using P4.internal_mem x hx.1 hx.2.1 hx.2.2

  have hJ6 : region 12 (a 6) := by simp [region, jn]
  have hJ8 : region 13 (a 8) := by simp [region, jn]
  have hJ7 : region 14 (a 7) := by simp [region, jn]

  have hUloc {x : V} (hx : x ∈ internalVertexSet U) :
      ∃ t ∈ ({5, 9, 12} : Finset (Fin 15)), region t x := by
    change x ∈ internalVertexSet (P2.walk.reverse.append A56.reverse) at hx
    rcases (Walk.mem_support_append_iff _ _).mp hx.1 with hx2 | hx56
    · have hx2' : x ∈ P2.walk.support := by
        simpa only [Walk.support_reverse, List.mem_reverse] using hx2
      by_cases h6 : x = a 6
      · exact ⟨12, by simp, h6.symm ▸ hJ6⟩
      have h0 : x ≠ a 0 := hx.2.1
      exact ⟨9, by simp, hP2 ⟨hx2', h6, h0⟩⟩
    · have hx56' : x ∈ A56.support := by
        simpa only [Walk.support_reverse, List.mem_reverse] using hx56
      by_cases h6 : x = a 6
      · exact ⟨12, by simp, h6.symm ▸ hJ6⟩
      have h5 : x ≠ a 5 := hx.2.2
      exact ⟨5, by simp, hA56 ⟨hx56', h5, h6⟩⟩

  have hVloc {x : V} (hx : x ∈ internalVertexSet Vp) :
      ∃ t ∈ ({6, 8, 10, 13, 14} : Finset (Fin 15)), region t x := by
    change x ∈ internalVertexSet (V1.append P3.walk.reverse) at hx
    rcases (Walk.mem_support_append_iff _ _).mp hx.1 with hxV1 | hx3
    · rcases (Walk.mem_support_append_iff _ _).mp hxV1 with hx1 | hx78
      · by_cases h8 : x = a 8
        · exact ⟨13, by simp, h8.symm ▸ hJ8⟩
        exact ⟨8, by simp, hP1 ⟨hx1, hx.2.1, h8⟩⟩
      · have hx78' : x ∈ A78.support := by
          simpa only [Walk.support_reverse, List.mem_reverse] using hx78
        by_cases h8 : x = a 8
        · exact ⟨13, by simp, h8.symm ▸ hJ8⟩
        by_cases h7 : x = a 7
        · exact ⟨14, by simp, h7.symm ▸ hJ7⟩
        exact ⟨6, by simp, hA78 ⟨hx78', h7, h8⟩⟩
    · have hx3' : x ∈ P3.walk.support := by
        simpa only [Walk.support_reverse, List.mem_reverse] using hx3
      by_cases h7 : x = a 7
      · exact ⟨14, by simp, h7.symm ▸ hJ7⟩
      exact ⟨10, by simp, hP3 ⟨hx3', hx.2.2, h7⟩⟩

  let q : ∀ i j : Fin 3, G.Walk (b (.inl i)) (b (.inr j)) :=
    Fin.cases
      (Fin.cases A01 (Fin.cases P0.walk (Fin.cases U (fun j => j.elim0))))
      (Fin.cases
        (Fin.cases A12.reverse (Fin.cases A23 (Fin.cases P4.walk (fun j => j.elim0))))
        (Fin.cases
          (Fin.cases Vp.reverse
            (Fin.cases A34.reverse (Fin.cases A45 (fun j => j.elim0))))
          (fun i => i.elim0)))

  let labels : Fin 3 → Fin 3 → Finset (Fin 15) :=
    ![
      ![{0}, {7}, {5, 9, 12}],
      ![{1}, {2}, {11}],
      ![{6, 8, 10, 13, 14}, {3}, {4}]
    ]

  have hlabels : ∀ i j k l, (i, j) ≠ (k, l) →
      Disjoint (labels i j) (labels k l) := by decide

  have hq (i j : Fin 3) : (q i j).IsPath := by
    fin_cases i <;> fin_cases j
    · exact C.forwardArc_isPath (f 0) (f 1) (f.monotone (by decide))
    · exact P0.isPath
    · exact hU
    · exact (C.forwardArc_isPath (f 1) (f 2) (f.monotone (by decide))).reverse
    · exact C.forwardArc_isPath (f 2) (f 3) (f.monotone (by decide))
    · exact P4.isPath
    · exact hV.reverse
    · exact (C.forwardArc_isPath (f 3) (f 4) (f.monotone (by decide))).reverse
    · exact C.forwardArc_isPath (f 4) (f 5) (f.monotone (by decide))

  have hloc (i j : Fin 3) {x : V} (hx : x ∈ internalVertexSet (q i j)) :
      ∃ t ∈ labels i j, region t x := by
    fin_cases i <;> fin_cases j
    · exact ⟨0, by simp [labels], hA01 hx⟩
    · exact ⟨7, by simp [labels], hP0 hx⟩
    · exact hUloc hx
    · change x ∈ internalVertexSet A12.reverse at hx
      rw [internalVertexSet_reverse] at hx
      exact ⟨1, by simp [labels], hA12 hx⟩
    · exact ⟨2, by simp [labels], hA23 hx⟩
    · exact ⟨11, by simp [labels], hP4 hx⟩
    · change x ∈ internalVertexSet Vp.reverse at hx
      rw [internalVertexSet_reverse] at hx
      exact hVloc hx
    · change x ∈ internalVertexSet A34.reverse at hx
      rw [internalVertexSet_reverse] at hx
      exact ⟨3, by simp [labels], hA34 hx⟩
    · exact ⟨4, by simp [labels], hA45 hx⟩

  have havoid (i j : Fin 3) {x : V} (hx : x ∈ internalVertexSet (q i j)) :
      x ∉ Set.range b := by
    obtain ⟨t, _, htx⟩ := hloc i j hx
    exact hav t htx

  have hd (i j k l : Fin 3) (hne' : (i, j) ≠ (k, l)) :
      Disjoint (internalVertexSet (q i j)) (internalVertexSet (q k l)) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨t, ht, htx⟩ := hloc i j hx
    obtain ⟨u, hu, hux⟩ := hloc k l hy
    have htu : t ≠ u := by
      intro he
      subst u
      exact Finset.disjoint_left.mp (hlabels i j k l hne') ht hu
    exact hdisj htu htx hux

  exact ⟨Model.ofBipartitePaths b q hq (fun i j _ hx => havoid i j hx) hd⟩

/-- The other nine-point order is the dihedral relabelling
`0 ↔ 2`, `3 ↔ 4`, with `1` fixed. -/
theorem hasTopologicalMinor_K33_of_alternate_nine_point_C5_overlap_02
    (f : Fin 9 ↪o Fin C.walk.length) (B : Fin 5 ↪ C.Bridge)
    (h06 : C.vertexAt (f 0) ∈ (B 0).attachments ∧ C.vertexAt (f 6) ∈ (B 0).attachments)
    (h18 : C.vertexAt (f 1) ∈ (B 1).attachments ∧ C.vertexAt (f 8) ∈ (B 1).attachments)
    (h30 : C.vertexAt (f 3) ∈ (B 2).attachments ∧ C.vertexAt (f 0) ∈ (B 2).attachments)
    (h25 : C.vertexAt (f 2) ∈ (B 3).attachments ∧ C.vertexAt (f 5) ∈ (B 3).attachments)
    (h47 : C.vertexAt (f 4) ∈ (B 4).attachments ∧ C.vertexAt (f 7) ∈ (B 4).attachments) :
    HasTopologicalMinor G K33 := by
  let e : Fin 5 ↪ Fin 5 := ⟨![2, 1, 0, 4, 3], by decide⟩
  apply C.hasTopologicalMinor_K33_of_nine_point_C5_overlap_02 f (e.trans B)
  · exact ⟨by simpa [e] using h30.2, by simpa [e] using h30.1⟩
  · exact ⟨by simpa [e] using h18.1, by simpa [e] using h18.2⟩
  · exact ⟨by simpa [e] using h06.2, by simpa [e] using h06.1⟩
  · exact ⟨by simpa [e] using h47.1, by simpa [e] using h47.2⟩
  · exact ⟨by simpa [e] using h25.1, by simpa [e] using h25.2⟩

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle

universe u
open _root_.SimpleGraph
open TopologicalMinor

variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- Two adjacent endpoint identifications in the complementary `C₅`
still leave a `K₃,₃` subdivision.  The cyclic word is
`(0/2),1,4,(0/3),4,2,3,1`. -/
theorem hasTopologicalMinor_K33_of_eight_point_C5_adjacent_overlaps
    (f : Fin 8 ↪o Fin C.walk.length) (B : Fin 5 ↪ C.Bridge)
    (h03 : C.vertexAt (f 0) ∈ (B 0).attachments ∧
      C.vertexAt (f 3) ∈ (B 0).attachments)
    (h17 : C.vertexAt (f 1) ∈ (B 1).attachments ∧
      C.vertexAt (f 7) ∈ (B 1).attachments)
    (h50 : C.vertexAt (f 5) ∈ (B 2).attachments ∧
      C.vertexAt (f 0) ∈ (B 2).attachments)
    (h36 : C.vertexAt (f 3) ∈ (B 3).attachments ∧
      C.vertexAt (f 6) ∈ (B 3).attachments)
    (h24 : C.vertexAt (f 2) ∈ (B 4).attachments ∧
      C.vertexAt (f 4) ∈ (B 4).attachments) :
    HasTopologicalMinor G K33 := by
  classical
  let a : Fin 8 ↪ V := f.toEmbedding.trans C.vertexAt
  have ha (i : Fin 8) : a i ∈ C.vertices := C.vertexAt_mem (f i)
  have hne (i j : Fin 8) (h : i ≠ j) : a i ≠ a j := a.injective.ne h

  let P0 := (B 0).route h03.1 h03.2 (hne 0 3 (by decide))
  let P1 := (B 1).route h17.1 h17.2 (hne 1 7 (by decide))
  let P2 := (B 2).route h50.1 h50.2 (hne 5 0 (by decide))
  let P3 := (B 3).route h36.1 h36.2 (hne 3 6 (by decide))
  let P4 := (B 4).route h24.1 h24.2 (hne 2 4 (by decide))

  let A01 := C.forwardArc (f 0) (f 1) (f.monotone (by decide))
  let A12 := C.forwardArc (f 1) (f 2) (f.monotone (by decide))
  let A23 := C.forwardArc (f 2) (f 3) (f.monotone (by decide))
  let A45 := C.forwardArc (f 4) (f 5) (f.monotone (by decide))
  let A56 := C.forwardArc (f 5) (f 6) (f.monotone (by decide))
  let A67 := C.forwardArc (f 6) (f 7) (f.monotone (by decide))

  have hP4A45 {x : V} (hp : x ∈ P4.walk.support)
      (hc : x ∈ A45.support) : x = a 4 := by
    have hxC : x ∈ C.vertices := by
      obtain ⟨t, _, _, he⟩ := C.mem_forwardArc_support _ hc
      exact he ▸ C.vertexAt_mem t
    rcases (P4.on_cycle_iff_endpoint hp).mp hxC with h2 | h4
    · subst x
      obtain ⟨t, h4t, _, he⟩ := C.mem_forwardArc_support _ hc
      have ht : t = f 2 := by
        apply C.vertexAt.injective
        simpa [a] using he
      subst t
      exact (not_le_of_gt (f.strictMono (show (2 : Fin 8) < 4 by decide)) h4t).elim
    · exact h4

  let U := P4.walk.append A45
  have hU : U.IsPath := by
    apply P4.isPath.append_of_common_eq
      (C.forwardArc_isPath (f 4) (f 5) (f.monotone (by decide)))
    intro x hp hc
    exact hP4A45 hp hc

  have hA67P1 {x : V} (hc : x ∈ A67.support)
      (hp : x ∈ P1.walk.reverse.support) : x = a 7 := by
    have hp' : x ∈ P1.walk.support := by
      simpa only [Walk.support_reverse, List.mem_reverse] using hp
    have hxC : x ∈ C.vertices := by
      obtain ⟨t, _, _, he⟩ := C.mem_forwardArc_support _ hc
      exact he ▸ C.vertexAt_mem t
    rcases (P1.on_cycle_iff_endpoint hp').mp hxC with h1 | h7
    · subst x
      obtain ⟨t, h6t, _, he⟩ := C.mem_forwardArc_support _ hc
      have ht : t = f 1 := by
        apply C.vertexAt.injective
        simpa [a] using he
      subst t
      exact (not_le_of_gt (f.strictMono (show (1 : Fin 8) < 6 by decide)) h6t).elim
    · exact h7

  let W := A67.append P1.walk.reverse
  have hW : W.IsPath := by
    apply (C.forwardArc_isPath (f 6) (f 7) (f.monotone (by decide))).append_of_common_eq
      P1.isPath.reverse
    intro x hc hp
    exact hA67P1 hc hp

  let g : Fin 6 ↪ Fin 8 := ⟨![0, 1, 2, 4, 5, 6], by decide⟩
  let jn : Fin 2 ↪ Fin 8 := ⟨![4, 7], by decide⟩
  let region (t : Fin 13) (x : V) : Prop :=
    if ht : t.val < 6 then
      ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧ C.vertexAt k = x
    else if _ : t.val < 11 then x ∈ (B ⟨t.val - 6, by omega⟩).interior
    else x = a (jn ⟨t.val - 11, by have := t.isLt; omega⟩)

  have gapC {s : Fin 8} {x : V}
      (hx : ∃ k, C.Gap f s k ∧ C.vertexAt k = x) : x ∈ C.vertices := by
    obtain ⟨k, _, rfl⟩ := hx
    exact C.vertexAt_mem k
  have gapN {s : Fin 8} {x : V}
      (hx : ∃ k, C.Gap f s k ∧ C.vertexAt k = x) (r : Fin 8) : x ≠ a r := by
    rintro rfl
    obtain ⟨k, hk, he⟩ := hx
    apply C.gap_avoids_marked f s r hk
    apply C.vertexAt.injective
    simpa [a] using he

  have hdisj {t u : Fin 13} (htu : t ≠ u) {x : V}
      (ht : region t x) (hu : region u x) : False := by
    by_cases ht6 : t.val < 6
    · have htG : ∃ k, C.Gap f (g ⟨t.val, ht6⟩) k ∧ C.vertexAt k = x := by
        simpa [region, ht6] using ht
      by_cases hu6 : u.val < 6
      · have huG : ∃ k, C.Gap f (g ⟨u.val, hu6⟩) k ∧ C.vertexAt k = x := by
          simpa [region, hu6] using hu
        obtain ⟨k, hk, hkx⟩ := htG
        obtain ⟨l, hl, hlx⟩ := huG
        have hkl : k = l := C.vertexAt.injective (hkx.trans hlx.symm)
        subst l
        have hgu : g ⟨t.val, ht6⟩ ≠ g ⟨u.val, hu6⟩ := by
          intro h
          have hv : t.val = u.val := by simpa using congrArg Fin.val (g.injective h)
          exact htu (Fin.ext hv)
        exact C.gap_disjoint f hgu hk hl
      · by_cases hu11 : u.val < 11
        · have huI : x ∈ (B ⟨u.val - 6, by omega⟩).interior := by
            simpa [region, hu6, hu11] using hu
          exact (B _).interior_not_on_cycle huI (gapC htG)
        · have huJ : x = a (jn ⟨u.val - 11, by have := u.isLt; omega⟩) := by
            simpa [region, hu6, hu11] using hu
          exact (gapN htG _) huJ
    · by_cases ht11 : t.val < 11
      · have htI : x ∈ (B ⟨t.val - 6, by omega⟩).interior := by
          simpa [region, ht6, ht11] using ht
        by_cases hu6 : u.val < 6
        · have huG : ∃ k, C.Gap f (g ⟨u.val, hu6⟩) k ∧ C.vertexAt k = x := by
            simpa [region, hu6] using hu
          exact (B _).interior_not_on_cycle htI (gapC huG)
        · by_cases hu11 : u.val < 11
          · have huI : x ∈ (B ⟨u.val - 6, by omega⟩).interior := by
              simpa [region, hu6, hu11] using hu
            have hB := B.injective (Bridge.eq_of_common_interior htI huI)
            have hv := congrArg Fin.val hB
            apply htu
            apply Fin.ext
            change t.val = u.val
            change t.val - 6 = u.val - 6 at hv
            omega
          · have huJ : x = a (jn ⟨u.val - 11, by have := u.isLt; omega⟩) := by
              simpa [region, hu6, hu11] using hu
            exact (B _).interior_not_on_cycle htI (huJ ▸ ha _)
      · have htJ : x = a (jn ⟨t.val - 11, by have := t.isLt; omega⟩) := by
          simpa [region, ht6, ht11] using ht
        by_cases hu6 : u.val < 6
        · have huG : ∃ k, C.Gap f (g ⟨u.val, hu6⟩) k ∧ C.vertexAt k = x := by
            simpa [region, hu6] using hu
          exact (gapN huG _) htJ
        · by_cases hu11 : u.val < 11
          · have huI : x ∈ (B ⟨u.val - 6, by omega⟩).interior := by
              simpa [region, hu6, hu11] using hu
            exact (B _).interior_not_on_cycle huI (htJ ▸ ha _)
          · have huJ : x = a (jn ⟨u.val - 11, by have := u.isLt; omega⟩) := by
              simpa [region, hu6, hu11] using hu
            have he :
                (⟨t.val - 11, by have := t.isLt; omega⟩ : Fin 2) =
                ⟨u.val - 11, by have := u.isLt; omega⟩ := by
              apply jn.injective
              apply a.injective
              exact htJ.symm.trans huJ
            have hv := congrArg Fin.val he
            apply htu
            apply Fin.ext
            change t.val = u.val
            change t.val - 11 = u.val - 11 at hv
            omega

  let ix : Fin 3 ⊕ Fin 3 ↪ Fin 8 :=
    { toFun := Sum.elim ![0, 6, 2] ![5, 1, 3], inj' := by decide }
  let b : Fin 3 ⊕ Fin 3 ↪ V := ix.trans a
  have hixjn (z : Fin 3 ⊕ Fin 3) (r : Fin 2) : ix z ≠ jn r := by
    rcases z with z | z <;> fin_cases z <;> fin_cases r <;> decide

  have hav (t : Fin 13) {x : V} (hx : region t x) : x ∉ Set.range b := by
    rintro ⟨z, hz⟩
    change a (ix z) = x at hz
    by_cases ht6 : t.val < 6
    · have hxG : ∃ k, C.Gap f (g ⟨t.val, ht6⟩) k ∧ C.vertexAt k = x := by
        simpa [region, ht6] using hx
      exact (gapN hxG (ix z)) hz.symm
    · by_cases ht11 : t.val < 11
      · have hxI : x ∈ (B ⟨t.val - 6, by omega⟩).interior := by
          simpa [region, ht6, ht11] using hx
        exact (B _).interior_not_on_cycle hxI (hz ▸ ha _)
      · let r : Fin 2 := ⟨t.val - 11, by have := t.isLt; omega⟩
        have hxJ : x = a (jn r) := by simpa [region, ht6, ht11, r] using hx
        exact hixjn z r (a.injective (hz.trans hxJ))

  have hA01 {x : V} (h : x ∈ internalVertexSet A01) : region 0 x := by
    obtain ⟨k, h0, h1, hk⟩ := C.internal_forwardArc _ h
    exact ⟨k, by simpa [g, Gap] using (show C.Gap f 0 k from ⟨h0, h1⟩), hk⟩
  have hA12 {x : V} (h : x ∈ internalVertexSet A12) : region 1 x := by
    obtain ⟨k, h1, h2, hk⟩ := C.internal_forwardArc _ h
    exact ⟨k, by simpa [g, Gap] using (show C.Gap f 1 k from ⟨h1, h2⟩), hk⟩
  have hA23 {x : V} (h : x ∈ internalVertexSet A23) : region 2 x := by
    obtain ⟨k, h2, h3, hk⟩ := C.internal_forwardArc _ h
    exact ⟨k, by simpa [g, Gap] using (show C.Gap f 2 k from ⟨h2, h3⟩), hk⟩
  have hA45 {x : V} (h : x ∈ internalVertexSet A45) : region 3 x := by
    obtain ⟨k, h4, h5, hk⟩ := C.internal_forwardArc _ h
    exact ⟨k, by simpa [g, Gap] using (show C.Gap f 4 k from ⟨h4, h5⟩), hk⟩
  have hA56 {x : V} (h : x ∈ internalVertexSet A56) : region 4 x := by
    obtain ⟨k, h5, h6, hk⟩ := C.internal_forwardArc _ h
    exact ⟨k, by simpa [g, Gap] using (show C.Gap f 5 k from ⟨h5, h6⟩), hk⟩
  have hA67 {x : V} (h : x ∈ internalVertexSet A67) : region 5 x := by
    obtain ⟨k, h6, h7, hk⟩ := C.internal_forwardArc _ h
    exact ⟨k, by simpa [g, Gap] using (show C.Gap f 6 k from ⟨h6, h7⟩), hk⟩

  have hP0 {x : V} (h : x ∈ internalVertexSet P0.walk) : region 6 x := by
    simpa [region] using P0.internal_mem x h.1 h.2.1 h.2.2
  have hP1 {x : V} (h : x ∈ internalVertexSet P1.walk) : region 7 x := by
    simpa [region] using P1.internal_mem x h.1 h.2.1 h.2.2
  have hP2 {x : V} (h : x ∈ internalVertexSet P2.walk) : region 8 x := by
    simpa [region] using P2.internal_mem x h.1 h.2.1 h.2.2
  have hP3 {x : V} (h : x ∈ internalVertexSet P3.walk) : region 9 x := by
    simpa [region] using P3.internal_mem x h.1 h.2.1 h.2.2
  have hP4 {x : V} (h : x ∈ internalVertexSet P4.walk) : region 10 x := by
    simpa [region] using P4.internal_mem x h.1 h.2.1 h.2.2
  have hJ4 : region 11 (a 4) := by simp [region, jn]
  have hJ7 : region 12 (a 7) := by simp [region, jn]

  have hUloc {x : V} (h : x ∈ internalVertexSet U) :
      ∃ t ∈ ({3, 10, 11} : Finset (Fin 13)), region t x := by
    change x ∈ internalVertexSet (P4.walk.append A45) at h
    rcases (Walk.mem_support_append_iff _ _).mp h.1 with hp | hc
    · by_cases h4 : x = a 4
      · exact ⟨11, by simp, h4.symm ▸ hJ4⟩
      · exact ⟨10, by simp, hP4 ⟨hp, h.2.1, h4⟩⟩
    · by_cases h4 : x = a 4
      · exact ⟨11, by simp, h4.symm ▸ hJ4⟩
      · exact ⟨3, by simp, hA45 ⟨hc, h4, h.2.2⟩⟩

  have hWloc {x : V} (h : x ∈ internalVertexSet W) :
      ∃ t ∈ ({5, 7, 12} : Finset (Fin 13)), region t x := by
    change x ∈ internalVertexSet (A67.append P1.walk.reverse) at h
    rcases (Walk.mem_support_append_iff _ _).mp h.1 with hc | hp
    · by_cases h7 : x = a 7
      · exact ⟨12, by simp, h7.symm ▸ hJ7⟩
      · exact ⟨5, by simp, hA67 ⟨hc, h.2.1, h7⟩⟩
    · have hp' : x ∈ P1.walk.support := by
        simpa only [Walk.support_reverse, List.mem_reverse] using hp
      by_cases h7 : x = a 7
      · exact ⟨12, by simp, h7.symm ▸ hJ7⟩
      · exact ⟨7, by simp, hP1 ⟨hp', h.2.2, h7⟩⟩

  let q : ∀ i j : Fin 3, G.Walk (b (.inl i)) (b (.inr j)) :=
    Fin.cases
      (Fin.cases P2.walk.reverse (Fin.cases A01 (Fin.cases P0.walk (fun j => j.elim0))))
      (Fin.cases
        (Fin.cases A56.reverse (Fin.cases W (Fin.cases P3.walk.reverse (fun j => j.elim0))))
        (Fin.cases
          (Fin.cases U (Fin.cases A12.reverse (Fin.cases A23 (fun j => j.elim0))))
          (fun i => i.elim0)))

  let labels : Fin 3 → Fin 3 → Finset (Fin 13) :=
    ![
      ![{8}, {0}, {6}],
      ![{4}, {5, 7, 12}, {9}],
      ![{3, 10, 11}, {1}, {2}]
    ]
  have hlabels : ∀ i j k l, (i, j) ≠ (k, l) →
      Disjoint (labels i j) (labels k l) := by decide

  have hq (i j : Fin 3) : (q i j).IsPath := by
    fin_cases i <;> fin_cases j
    · exact P2.isPath.reverse
    · exact C.forwardArc_isPath (f 0) (f 1) (f.monotone (by decide))
    · exact P0.isPath
    · exact (C.forwardArc_isPath (f 5) (f 6) (f.monotone (by decide))).reverse
    · exact hW
    · exact P3.isPath.reverse
    · exact hU
    · exact (C.forwardArc_isPath (f 1) (f 2) (f.monotone (by decide))).reverse
    · exact C.forwardArc_isPath (f 2) (f 3) (f.monotone (by decide))

  have hloc (i j : Fin 3) {x : V} (h : x ∈ internalVertexSet (q i j)) :
      ∃ t ∈ labels i j, region t x := by
    fin_cases i <;> fin_cases j
    · change x ∈ internalVertexSet P2.walk.reverse at h
      rw [internalVertexSet_reverse] at h
      exact ⟨8, by simp [labels], hP2 h⟩
    · exact ⟨0, by simp [labels], hA01 h⟩
    · exact ⟨6, by simp [labels], hP0 h⟩
    · change x ∈ internalVertexSet A56.reverse at h
      rw [internalVertexSet_reverse] at h
      exact ⟨4, by simp [labels], hA56 h⟩
    · exact hWloc h
    · change x ∈ internalVertexSet P3.walk.reverse at h
      rw [internalVertexSet_reverse] at h
      exact ⟨9, by simp [labels], hP3 h⟩
    · exact hUloc h
    · change x ∈ internalVertexSet A12.reverse at h
      rw [internalVertexSet_reverse] at h
      exact ⟨1, by simp [labels], hA12 h⟩
    · exact ⟨2, by simp [labels], hA23 h⟩

  have havoid (i j : Fin 3) {x : V} (h : x ∈ internalVertexSet (q i j)) :
      x ∉ Set.range b := by
    obtain ⟨t, _, ht⟩ := hloc i j h
    exact hav t ht

  have hd (i j k l : Fin 3) (hne' : (i, j) ≠ (k, l)) :
      Disjoint (internalVertexSet (q i j)) (internalVertexSet (q k l)) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨t, ht, htx⟩ := hloc i j hx
    obtain ⟨u, hu, hux⟩ := hloc k l hy
    have htu : t ≠ u := by
      intro he
      subst u
      exact Finset.disjoint_left.mp (hlabels i j k l hne') ht hu
    exact hdisj htu htx hux

  exact ⟨Model.ofBipartitePaths b q hq (fun i j _ h => havoid i j h) hd⟩

/-- Two nonadjacent identifications in the complementary `C₅` also leave a
`K₃,₃` subdivision.  The cyclic word is
`(0/2),1,4,0,3,4,2,(3/1)`. -/
theorem hasTopologicalMinor_K33_of_eight_point_C5_nonadjacent_overlaps
    (f : Fin 8 ↪o Fin C.walk.length) (B : Fin 5 ↪ C.Bridge)
    (h03 : C.vertexAt (f 0) ∈ (B 0).attachments ∧
      C.vertexAt (f 3) ∈ (B 0).attachments)
    (h17 : C.vertexAt (f 1) ∈ (B 1).attachments ∧
      C.vertexAt (f 7) ∈ (B 1).attachments)
    (h60 : C.vertexAt (f 6) ∈ (B 2).attachments ∧
      C.vertexAt (f 0) ∈ (B 2).attachments)
    (h47 : C.vertexAt (f 4) ∈ (B 3).attachments ∧
      C.vertexAt (f 7) ∈ (B 3).attachments)
    (h25 : C.vertexAt (f 2) ∈ (B 4).attachments ∧
      C.vertexAt (f 5) ∈ (B 4).attachments) :
    HasTopologicalMinor G K33 := by
  classical
  let a : Fin 8 ↪ V := f.toEmbedding.trans C.vertexAt
  have ha (i : Fin 8) : a i ∈ C.vertices := C.vertexAt_mem (f i)
  have hne (i j : Fin 8) (h : i ≠ j) : a i ≠ a j := a.injective.ne h

  let P0 := (B 0).route h03.1 h03.2 (hne 0 3 (by decide))
  let P1 := (B 1).route h17.1 h17.2 (hne 1 7 (by decide))
  let P2 := (B 2).route h60.1 h60.2 (hne 6 0 (by decide))
  let P3 := (B 3).route h47.1 h47.2 (hne 4 7 (by decide))
  let P4 := (B 4).route h25.1 h25.2 (hne 2 5 (by decide))
  let Q1 := (B 1).route h17.2 h17.1 (hne 7 1 (by decide))

  let A01 := C.forwardArc (f 0) (f 1) (f.monotone (by decide))
  let A12 := C.forwardArc (f 1) (f 2) (f.monotone (by decide))
  let A23 := C.forwardArc (f 2) (f 3) (f.monotone (by decide))
  let A34 := C.forwardArc (f 3) (f 4) (f.monotone (by decide))
  let A45 := C.forwardArc (f 4) (f 5) (f.monotone (by decide))
  let A56 := C.forwardArc (f 5) (f 6) (f.monotone (by decide))

  have hP2A56 {x : V} (hp : x ∈ P2.walk.reverse.support)
      (hc : x ∈ A56.reverse.support) : x = a 6 := by
    have hp' : x ∈ P2.walk.support := by
      simpa only [Walk.support_reverse, List.mem_reverse] using hp
    have hc' : x ∈ A56.support := by
      simpa only [Walk.support_reverse, List.mem_reverse] using hc
    have hxC : x ∈ C.vertices := by
      obtain ⟨t, _, _, he⟩ := C.mem_forwardArc_support _ hc'
      exact he ▸ C.vertexAt_mem t
    rcases (P2.on_cycle_iff_endpoint hp').mp hxC with h6 | h0
    · exact h6
    · subst x
      obtain ⟨t, h5t, _, he⟩ := C.mem_forwardArc_support _ hc'
      have ht : t = f 0 := by
        apply C.vertexAt.injective
        simpa [a] using he
      subst t
      exact (not_le_of_gt (f.strictMono (show (0 : Fin 8) < 5 by decide)) h5t).elim

  let U := P2.walk.reverse.append A56.reverse
  have hU : U.IsPath := by
    apply P2.isPath.reverse.append_of_common_eq
      (C.forwardArc_isPath (f 5) (f 6) (f.monotone (by decide))).reverse
    intro x hp hc
    exact hP2A56 hp hc

  have h31 : B 3 ≠ B 1 :=
    fun h => (show (3 : Fin 5) ≠ 1 by decide) (B.injective h)
  let W := P3.walk.append Q1.walk
  have hW : W.IsPath :=
    P3.append_isPath_of_common_endpoint Q1 h31 (hne 4 1 (by decide))

  let g : Fin 6 ↪ Fin 8 := ⟨![0, 1, 2, 3, 4, 5], by decide⟩
  let jn : Fin 2 ↪ Fin 8 := ⟨![6, 7], by decide⟩
  let region (t : Fin 13) (x : V) : Prop :=
    if ht : t.val < 6 then
      ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧ C.vertexAt k = x
    else if _ : t.val < 11 then x ∈ (B ⟨t.val - 6, by omega⟩).interior
    else x = a (jn ⟨t.val - 11, by have := t.isLt; omega⟩)

  have gapC {s : Fin 8} {x : V}
      (h : ∃ k, C.Gap f s k ∧ C.vertexAt k = x) : x ∈ C.vertices := by
    obtain ⟨k, _, rfl⟩ := h
    exact C.vertexAt_mem k
  have gapN {s : Fin 8} {x : V}
      (h : ∃ k, C.Gap f s k ∧ C.vertexAt k = x) (r : Fin 8) : x ≠ a r := by
    rintro rfl
    obtain ⟨k, hk, he⟩ := h
    apply C.gap_avoids_marked f s r hk
    apply C.vertexAt.injective
    simpa [a] using he

  have hdisj {t u : Fin 13} (htu : t ≠ u) {x : V}
      (ht : region t x) (hu : region u x) : False := by
    by_cases ht6 : t.val < 6
    · have htG : ∃ k, C.Gap f (g ⟨t.val, ht6⟩) k ∧ C.vertexAt k = x := by
        simpa [region, ht6] using ht
      by_cases hu6 : u.val < 6
      · have huG : ∃ k, C.Gap f (g ⟨u.val, hu6⟩) k ∧ C.vertexAt k = x := by
          simpa [region, hu6] using hu
        obtain ⟨k, hk, hkx⟩ := htG
        obtain ⟨l, hl, hlx⟩ := huG
        have hkl : k = l := C.vertexAt.injective (hkx.trans hlx.symm)
        subst l
        have hgu : g ⟨t.val, ht6⟩ ≠ g ⟨u.val, hu6⟩ := by
          intro h
          have hv : t.val = u.val := by simpa using congrArg Fin.val (g.injective h)
          exact htu (Fin.ext hv)
        exact C.gap_disjoint f hgu hk hl
      · by_cases hu11 : u.val < 11
        · have huI : x ∈ (B ⟨u.val - 6, by omega⟩).interior := by
            simpa [region, hu6, hu11] using hu
          exact (B _).interior_not_on_cycle huI (gapC htG)
        · have huJ : x = a (jn ⟨u.val - 11, by have := u.isLt; omega⟩) := by
            simpa [region, hu6, hu11] using hu
          exact (gapN htG _) huJ
    · by_cases ht11 : t.val < 11
      · have htI : x ∈ (B ⟨t.val - 6, by omega⟩).interior := by
          simpa [region, ht6, ht11] using ht
        by_cases hu6 : u.val < 6
        · have huG : ∃ k, C.Gap f (g ⟨u.val, hu6⟩) k ∧ C.vertexAt k = x := by
            simpa [region, hu6] using hu
          exact (B _).interior_not_on_cycle htI (gapC huG)
        · by_cases hu11 : u.val < 11
          · have huI : x ∈ (B ⟨u.val - 6, by omega⟩).interior := by
              simpa [region, hu6, hu11] using hu
            have hB := B.injective (Bridge.eq_of_common_interior htI huI)
            have hv := congrArg Fin.val hB
            apply htu
            apply Fin.ext
            change t.val = u.val
            change t.val - 6 = u.val - 6 at hv
            omega
          · have huJ : x = a (jn ⟨u.val - 11, by have := u.isLt; omega⟩) := by
              simpa [region, hu6, hu11] using hu
            exact (B _).interior_not_on_cycle htI (huJ ▸ ha _)
      · have htJ : x = a (jn ⟨t.val - 11, by have := t.isLt; omega⟩) := by
          simpa [region, ht6, ht11] using ht
        by_cases hu6 : u.val < 6
        · have huG : ∃ k, C.Gap f (g ⟨u.val, hu6⟩) k ∧ C.vertexAt k = x := by
            simpa [region, hu6] using hu
          exact (gapN huG _) htJ
        · by_cases hu11 : u.val < 11
          · have huI : x ∈ (B ⟨u.val - 6, by omega⟩).interior := by
              simpa [region, hu6, hu11] using hu
            exact (B _).interior_not_on_cycle huI (htJ ▸ ha _)
          · have huJ : x = a (jn ⟨u.val - 11, by have := u.isLt; omega⟩) := by
              simpa [region, hu6, hu11] using hu
            have he :
                (⟨t.val - 11, by have := t.isLt; omega⟩ : Fin 2) =
                ⟨u.val - 11, by have := u.isLt; omega⟩ := by
              apply jn.injective
              apply a.injective
              exact htJ.symm.trans huJ
            have hv := congrArg Fin.val he
            apply htu
            apply Fin.ext
            change t.val = u.val
            change t.val - 11 = u.val - 11 at hv
            omega

  let ix : Fin 3 ⊕ Fin 3 ↪ Fin 8 :=
    { toFun := Sum.elim ![2, 0, 4] ![1, 3, 5], inj' := by decide }
  let b : Fin 3 ⊕ Fin 3 ↪ V := ix.trans a
  have hix (z : Fin 3 ⊕ Fin 3) : (ix z).val < 6 := by
    rcases z with z | z <;> fin_cases z <;> decide
  have hjn (r : Fin 2) : 6 ≤ (jn r).val := by fin_cases r <;> decide

  have hav (t : Fin 13) {x : V} (hx : region t x) : x ∉ Set.range b := by
    rintro ⟨z, hz⟩
    change a (ix z) = x at hz
    by_cases ht6 : t.val < 6
    · have hxG : ∃ k, C.Gap f (g ⟨t.val, ht6⟩) k ∧ C.vertexAt k = x := by
        simpa [region, ht6] using hx
      exact (gapN hxG (ix z)) hz.symm
    · by_cases ht11 : t.val < 11
      · have hxI : x ∈ (B ⟨t.val - 6, by omega⟩).interior := by
          simpa [region, ht6, ht11] using hx
        exact (B _).interior_not_on_cycle hxI (hz ▸ ha _)
      · let r : Fin 2 := ⟨t.val - 11, by have := t.isLt; omega⟩
        have hxJ : x = a (jn r) := by simpa [region, ht6, ht11, r] using hx
        have he : ix z = jn r := a.injective (hz.trans hxJ)
        have hv := congrArg Fin.val he
        have h1 := hix z
        have h2 := hjn r
        omega

  have hA01 {x : V} (h : x ∈ internalVertexSet A01) : region 0 x := by
    obtain ⟨k, h0, h1, hk⟩ := C.internal_forwardArc _ h
    simpa [region, g, Gap] using
      (show ∃ t, C.Gap f 0 t ∧ C.vertexAt t = x from ⟨k, ⟨h0, h1⟩, hk⟩)
  have hA12 {x : V} (h : x ∈ internalVertexSet A12) : region 1 x := by
    obtain ⟨k, h1, h2, hk⟩ := C.internal_forwardArc _ h
    simpa [region, g, Gap] using
      (show ∃ t, C.Gap f 1 t ∧ C.vertexAt t = x from ⟨k, ⟨h1, h2⟩, hk⟩)
  have hA23 {x : V} (h : x ∈ internalVertexSet A23) : region 2 x := by
    obtain ⟨k, h2, h3, hk⟩ := C.internal_forwardArc _ h
    simpa [region, g, Gap] using
      (show ∃ t, C.Gap f 2 t ∧ C.vertexAt t = x from ⟨k, ⟨h2, h3⟩, hk⟩)
  have hA34 {x : V} (h : x ∈ internalVertexSet A34) : region 3 x := by
    obtain ⟨k, h3, h4, hk⟩ := C.internal_forwardArc _ h
    simpa [region, g, Gap] using
      (show ∃ t, C.Gap f 3 t ∧ C.vertexAt t = x from ⟨k, ⟨h3, h4⟩, hk⟩)
  have hA45 {x : V} (h : x ∈ internalVertexSet A45) : region 4 x := by
    obtain ⟨k, h4, h5, hk⟩ := C.internal_forwardArc _ h
    simpa [region, g, Gap] using
      (show ∃ t, C.Gap f 4 t ∧ C.vertexAt t = x from ⟨k, ⟨h4, h5⟩, hk⟩)
  have hA56 {x : V} (h : x ∈ internalVertexSet A56) : region 5 x := by
    obtain ⟨k, h5, h6, hk⟩ := C.internal_forwardArc _ h
    simpa [region, g, Gap] using
      (show ∃ t, C.Gap f 5 t ∧ C.vertexAt t = x from ⟨k, ⟨h5, h6⟩, hk⟩)

  have hP0 {x : V} (h : x ∈ internalVertexSet P0.walk) : region 6 x := by
    simpa [region] using P0.internal_mem x h.1 h.2.1 h.2.2
  have hQ1 {x : V} (h : x ∈ internalVertexSet Q1.walk) : region 7 x := by
    simpa [region] using Q1.internal_mem x h.1 h.2.1 h.2.2
  have hP2 {x : V} (h : x ∈ internalVertexSet P2.walk) : region 8 x := by
    simpa [region] using P2.internal_mem x h.1 h.2.1 h.2.2
  have hP3 {x : V} (h : x ∈ internalVertexSet P3.walk) : region 9 x := by
    simpa [region] using P3.internal_mem x h.1 h.2.1 h.2.2
  have hP4 {x : V} (h : x ∈ internalVertexSet P4.walk) : region 10 x := by
    simpa [region] using P4.internal_mem x h.1 h.2.1 h.2.2
  have hJ6 : region 11 (a 6) := by simp [region, jn]
  have hJ7 : region 12 (a 7) := by simp [region, jn]

  have hUloc {x : V} (h : x ∈ internalVertexSet U) :
      ∃ t ∈ ({5, 8, 11} : Finset (Fin 13)), region t x := by
    change x ∈ internalVertexSet (P2.walk.reverse.append A56.reverse) at h
    rcases (Walk.mem_support_append_iff _ _).mp h.1 with hp | hc
    · have hp' : x ∈ P2.walk.support := by
        simpa only [Walk.support_reverse, List.mem_reverse] using hp
      by_cases h6 : x = a 6
      · exact ⟨11, by simp, h6.symm ▸ hJ6⟩
      · exact ⟨8, by simp, hP2 ⟨hp', h6, h.2.1⟩⟩
    · have hc' : x ∈ A56.support := by
        simpa only [Walk.support_reverse, List.mem_reverse] using hc
      by_cases h6 : x = a 6
      · exact ⟨11, by simp, h6.symm ▸ hJ6⟩
      · exact ⟨5, by simp, hA56 ⟨hc', h.2.2, h6⟩⟩

  have hWloc {x : V} (h : x ∈ internalVertexSet W) :
      ∃ t ∈ ({7, 9, 12} : Finset (Fin 13)), region t x := by
    change x ∈ internalVertexSet (P3.walk.append Q1.walk) at h
    rcases (Walk.mem_support_append_iff _ _).mp h.1 with h3 | h1
    · by_cases h7 : x = a 7
      · exact ⟨12, by simp, h7.symm ▸ hJ7⟩
      · exact ⟨9, by simp, hP3 ⟨h3, h.2.1, h7⟩⟩
    · by_cases h7 : x = a 7
      · exact ⟨12, by simp, h7.symm ▸ hJ7⟩
      · exact ⟨7, by simp, hQ1 ⟨h1, h7, h.2.2⟩⟩

  let q : ∀ i j : Fin 3, G.Walk (b (.inl i)) (b (.inr j)) :=
    Fin.cases
      (Fin.cases A12.reverse (Fin.cases A23 (Fin.cases P4.walk (fun j => j.elim0))))
      (Fin.cases
        (Fin.cases A01 (Fin.cases P0.walk (Fin.cases U (fun j => j.elim0))))
        (Fin.cases
          (Fin.cases W (Fin.cases A34.reverse (Fin.cases A45 (fun j => j.elim0))))
          (fun i => i.elim0)))

  let labels : Fin 3 → Fin 3 → Finset (Fin 13) :=
    ![
      ![{1}, {2}, {10}],
      ![{0}, {6}, {5, 8, 11}],
      ![{7, 9, 12}, {3}, {4}]
    ]
  have hlabels : ∀ i j k l, (i, j) ≠ (k, l) →
      Disjoint (labels i j) (labels k l) := by decide

  have hq (i j : Fin 3) : (q i j).IsPath := by
    fin_cases i <;> fin_cases j
    · exact (C.forwardArc_isPath (f 1) (f 2) (f.monotone (by decide))).reverse
    · exact C.forwardArc_isPath (f 2) (f 3) (f.monotone (by decide))
    · exact P4.isPath
    · exact C.forwardArc_isPath (f 0) (f 1) (f.monotone (by decide))
    · exact P0.isPath
    · exact hU
    · exact hW
    · exact (C.forwardArc_isPath (f 3) (f 4) (f.monotone (by decide))).reverse
    · exact C.forwardArc_isPath (f 4) (f 5) (f.monotone (by decide))

  have hloc (i j : Fin 3) {x : V} (h : x ∈ internalVertexSet (q i j)) :
      ∃ t ∈ labels i j, region t x := by
    fin_cases i <;> fin_cases j
    · change x ∈ internalVertexSet A12.reverse at h
      rw [internalVertexSet_reverse] at h
      exact ⟨1, by simp [labels], hA12 h⟩
    · exact ⟨2, by simp [labels], hA23 h⟩
    · exact ⟨10, by simp [labels], hP4 h⟩
    · exact ⟨0, by simp [labels], hA01 h⟩
    · exact ⟨6, by simp [labels], hP0 h⟩
    · exact hUloc h
    · exact hWloc h
    · change x ∈ internalVertexSet A34.reverse at h
      rw [internalVertexSet_reverse] at h
      exact ⟨3, by simp [labels], hA34 h⟩
    · exact ⟨4, by simp [labels], hA45 h⟩

  have havoid (i j : Fin 3) {x : V} (h : x ∈ internalVertexSet (q i j)) :
      x ∉ Set.range b := by
    obtain ⟨t, _, ht⟩ := hloc i j h
    exact hav t ht

  have hd (i j k l : Fin 3) (hne' : (i, j) ≠ (k, l)) :
      Disjoint (internalVertexSet (q i j)) (internalVertexSet (q k l)) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨t, ht, htx⟩ := hloc i j hx
    obtain ⟨u, hu, hux⟩ := hloc k l hy
    have htu : t ≠ u := by
      intro he
      subst u
      exact Finset.disjoint_left.mp (hlabels i j k l hne') ht hu
    exact hdisj htu htx hux

  exact ⟨Model.ofBipartitePaths b q hq (fun i j _ h => havoid i j h) hd⟩

end GraphFormalization.CycleBridge.Cycle

end
