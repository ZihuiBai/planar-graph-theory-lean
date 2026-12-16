import GraphFormalization.Embeddings.BridgeObstructions.CycleRoutes

section

set_option maxHeartbeats 200000000

namespace GraphFormalization.CycleBridge.Cycle

universe u
open _root_.SimpleGraph
open TopologicalMinor

variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-!
# Five-cycle attachment patterns

## Reindexing the five bridges
-/

/-- The step-two permutation of the five cyclic positions:
`0, 2, 4, 1, 3`. -/
private abbrev c5StepTwoEmbedding : Fin 5 ↪ Fin 5 :=
  ⟨![0, 2, 4, 1, 3], by decide⟩

/-- The order reversal fixing position zero:
`0, 4, 3, 2, 1`. -/
private abbrev c5ReverseEmbedding : Fin 5 ↪ Fin 5 :=
  ⟨![0, 4, 3, 2, 1], by decide⟩

/-- The same reversed cyclic order starting at position three:
`3, 2, 1, 0, 4`. -/
private abbrev c5ReverseFromThreeEmbedding : Fin 5 ↪ Fin 5 :=
  ⟨![3, 2, 1, 0, 4], by decide⟩

/-- Equality after subtracting a common lower offset determines a
`Fin` index once both indices are known to lie above that offset. -/
private theorem fin_eq_of_sub_val_eq
    {n k : ℕ} {i j : Fin n}
    (hi : k ≤ i.val) (hj : k ≤ j.val)
    (h : i.val - k = j.val - k) : i = j := by
  apply Fin.ext
  omega

/-- Three consecutive overlap edges in the complementary `C₅`.
The seven-point word is `(0/2),1,4,(0/3),4,2,(3/1)`. -/
theorem hasTopologicalMinor_K33_of_seven_point_C5_three_consecutive_overlaps
    (f : Fin 7 ↪o Fin C.walk.length) (B : Fin 5 ↪ C.Bridge)
    (h03 : C.vertexAt (f 0) ∈ (B 0).attachments ∧
      C.vertexAt (f 3) ∈ (B 0).attachments)
    (h16 : C.vertexAt (f 1) ∈ (B 1).attachments ∧
      C.vertexAt (f 6) ∈ (B 1).attachments)
    (h50 : C.vertexAt (f 5) ∈ (B 2).attachments ∧
      C.vertexAt (f 0) ∈ (B 2).attachments)
    (h36 : C.vertexAt (f 3) ∈ (B 3).attachments ∧
      C.vertexAt (f 6) ∈ (B 3).attachments)
    (h24 : C.vertexAt (f 2) ∈ (B 4).attachments ∧
      C.vertexAt (f 4) ∈ (B 4).attachments) :
    HasTopologicalMinor G K33 := by
  classical
  let a : Fin 7 ↪ V := f.toEmbedding.trans C.vertexAt
  have ha (i : Fin 7) : a i ∈ C.vertices := C.vertexAt_mem (f i)
  have hne (i j : Fin 7) (h : i ≠ j) : a i ≠ a j := a.injective.ne h

  let P0 := (B 0).route h03.1 h03.2 (hne 0 3 (by decide))
  let P1 := (B 1).route h16.1 h16.2 (hne 1 6 (by decide))
  let P2 := (B 2).route h50.1 h50.2 (hne 5 0 (by decide))
  let P3 := (B 3).route h36.1 h36.2 (hne 3 6 (by decide))
  let P4 := (B 4).route h24.1 h24.2 (hne 2 4 (by decide))

  let A01 := C.forwardArc (f 0) (f 1) (f.monotone (by decide))
  let A12 := C.forwardArc (f 1) (f 2) (f.monotone (by decide))
  let A23 := C.forwardArc (f 2) (f 3) (f.monotone (by decide))
  let A45 := C.forwardArc (f 4) (f 5) (f.monotone (by decide))
  let A56 := C.forwardArc (f 5) (f 6) (f.monotone (by decide))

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
      exact (not_le_of_gt (f.strictMono (show (2 : Fin 7) < 4 by decide)) h4t).elim
    · exact h4

  let U := P4.walk.append A45
  have hU : U.IsPath := by
    apply P4.isPath.append_of_common_eq
      (C.forwardArc_isPath (f 4) (f 5) (f.monotone (by decide)))
    intro x hp hc
    exact hP4A45 hp hc

  let g : Fin 5 ↪ Fin 7 := ⟨![0, 1, 2, 4, 5], by decide⟩
  let region (t : Fin 11) (x : V) : Prop :=
    if ht : t.val < 5 then
      ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧ C.vertexAt k = x
    else if _ : t.val < 10 then
      x ∈ (B ⟨t.val - 5, by omega⟩).interior
    else x = a 4

  have gapC {s : Fin 7} {x : V}
      (h : ∃ k, C.Gap f s k ∧ C.vertexAt k = x) : x ∈ C.vertices := by
    obtain ⟨k, _, rfl⟩ := h
    exact C.vertexAt_mem k
  have gapN {s : Fin 7} {x : V}
      (h : ∃ k, C.Gap f s k ∧ C.vertexAt k = x) (r : Fin 7) : x ≠ a r := by
    rintro rfl
    obtain ⟨k, hk, he⟩ := h
    apply C.gap_avoids_marked f s r hk
    apply C.vertexAt.injective
    simpa [a] using he

  have hdisj {t u : Fin 11} (htu : t ≠ u) {x : V}
      (ht : region t x) (hu : region u x) : False := by
    by_cases ht5 : t.val < 5
    · have htG : ∃ k, C.Gap f (g ⟨t.val, ht5⟩) k ∧ C.vertexAt k = x := by
        simpa [region, ht5] using ht
      by_cases hu5 : u.val < 5
      · have huG : ∃ k, C.Gap f (g ⟨u.val, hu5⟩) k ∧ C.vertexAt k = x := by
          simpa [region, hu5] using hu
        obtain ⟨k, hk, hkx⟩ := htG
        obtain ⟨l, hl, hlx⟩ := huG
        have hkl : k = l := C.vertexAt.injective (hkx.trans hlx.symm)
        subst l
        have hgu : g ⟨t.val, ht5⟩ ≠ g ⟨u.val, hu5⟩ := by
          intro h
          have hv : t.val = u.val := by
            simpa using congrArg Fin.val (g.injective h)
          exact htu (Fin.ext hv)
        exact C.gap_disjoint f hgu hk hl
      · by_cases hu10 : u.val < 10
        · have huI : x ∈ (B ⟨u.val - 5, by omega⟩).interior := by
            simpa [region, hu5, hu10] using hu
          exact (B _).interior_not_on_cycle huI (gapC htG)
        · have huJ : x = a 4 := by simpa [region, hu5, hu10] using hu
          exact (gapN htG 4) huJ
    · by_cases ht10 : t.val < 10
      · have htI : x ∈ (B ⟨t.val - 5, by omega⟩).interior := by
          simpa [region, ht5, ht10] using ht
        by_cases hu5 : u.val < 5
        · have huG : ∃ k, C.Gap f (g ⟨u.val, hu5⟩) k ∧ C.vertexAt k = x := by
            simpa [region, hu5] using hu
          exact (B _).interior_not_on_cycle htI (gapC huG)
        · by_cases hu10 : u.val < 10
          · have huI : x ∈ (B ⟨u.val - 5, by omega⟩).interior := by
              simpa [region, hu5, hu10] using hu
            have hB := B.injective (Bridge.eq_of_common_interior htI huI)
            have hv := congrArg Fin.val hB
            have hsub : t.val - 5 = u.val - 5 := by
              simpa using hv
            exact htu
              (fin_eq_of_sub_val_eq (by omega) (by omega) hsub)
          · have huJ : x = a 4 := by simpa [region, hu5, hu10] using hu
            exact (B _).interior_not_on_cycle htI (huJ ▸ ha 4)
      · have htJ : x = a 4 := by simpa [region, ht5, ht10] using ht
        by_cases hu5 : u.val < 5
        · have huG : ∃ k, C.Gap f (g ⟨u.val, hu5⟩) k ∧ C.vertexAt k = x := by
            simpa [region, hu5] using hu
          exact (gapN huG 4) htJ
        · by_cases hu10 : u.val < 10
          · have huI : x ∈ (B ⟨u.val - 5, by omega⟩).interior := by
              simpa [region, hu5, hu10] using hu
            exact (B _).interior_not_on_cycle huI (htJ ▸ ha 4)
          · exact htu (Fin.ext (by have := t.isLt; have := u.isLt; omega))

  let ix : Fin 3 ⊕ Fin 3 ↪ Fin 7 :=
    { toFun := Sum.elim ![0, 2, 6] ![1, 3, 5], inj' := by decide }
  let b : Fin 3 ⊕ Fin 3 ↪ V := ix.trans a
  have hix4 (z : Fin 3 ⊕ Fin 3) : ix z ≠ 4 := by
    rcases z with z | z <;> fin_cases z <;> decide

  have hav (t : Fin 11) {x : V} (h : region t x) : x ∉ Set.range b := by
    rintro ⟨z, hz⟩
    change a (ix z) = x at hz
    by_cases ht5 : t.val < 5
    · have hG : ∃ k, C.Gap f (g ⟨t.val, ht5⟩) k ∧ C.vertexAt k = x := by
        simpa [region, ht5] using h
      exact (gapN hG (ix z)) hz.symm
    · by_cases ht10 : t.val < 10
      · have hI : x ∈ (B ⟨t.val - 5, by omega⟩).interior := by
          simpa [region, ht5, ht10] using h
        exact (B _).interior_not_on_cycle hI (hz ▸ ha _)
      · have hJ : x = a 4 := by simpa [region, ht5, ht10] using h
        exact hix4 z (a.injective (hz.trans hJ))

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
  have hA45 {x : V} (h : x ∈ internalVertexSet A45) : region 3 x := by
    obtain ⟨k, h4, h5, hk⟩ := C.internal_forwardArc _ h
    simpa [region, g, Gap] using
      (show ∃ t, C.Gap f 4 t ∧ C.vertexAt t = x from ⟨k, ⟨h4, h5⟩, hk⟩)
  have hA56 {x : V} (h : x ∈ internalVertexSet A56) : region 4 x := by
    obtain ⟨k, h5, h6, hk⟩ := C.internal_forwardArc _ h
    simpa [region, g, Gap] using
      (show ∃ t, C.Gap f 5 t ∧ C.vertexAt t = x from ⟨k, ⟨h5, h6⟩, hk⟩)

  have hP0 {x : V} (h : x ∈ internalVertexSet P0.walk) : region 5 x := by
    simpa [region] using P0.internal_mem x h.1 h.2.1 h.2.2
  have hP1 {x : V} (h : x ∈ internalVertexSet P1.walk) : region 6 x := by
    simpa [region] using P1.internal_mem x h.1 h.2.1 h.2.2
  have hP2 {x : V} (h : x ∈ internalVertexSet P2.walk) : region 7 x := by
    simpa [region] using P2.internal_mem x h.1 h.2.1 h.2.2
  have hP3 {x : V} (h : x ∈ internalVertexSet P3.walk) : region 8 x := by
    simpa [region] using P3.internal_mem x h.1 h.2.1 h.2.2
  have hP4 {x : V} (h : x ∈ internalVertexSet P4.walk) : region 9 x := by
    simpa [region] using P4.internal_mem x h.1 h.2.1 h.2.2
  have hJ4 : region 10 (a 4) := by simp [region]

  have hUloc {x : V} (h : x ∈ internalVertexSet U) :
      ∃ t ∈ ({3, 9, 10} : Finset (Fin 11)), region t x := by
    change x ∈ internalVertexSet (P4.walk.append A45) at h
    rcases (Walk.mem_support_append_iff _ _).mp h.1 with hp | hc
    · by_cases h4 : x = a 4
      · exact ⟨10, by simp, h4.symm ▸ hJ4⟩
      · exact ⟨9, by simp, hP4 ⟨hp, h.2.1, h4⟩⟩
    · by_cases h4 : x = a 4
      · exact ⟨10, by simp, h4.symm ▸ hJ4⟩
      · exact ⟨3, by simp, hA45 ⟨hc, h4, h.2.2⟩⟩

  let q : ∀ i j : Fin 3, G.Walk (b (.inl i)) (b (.inr j)) :=
    Fin.cases
      (Fin.cases A01
        (Fin.cases P0.walk (Fin.cases P2.walk.reverse (fun j => j.elim0))))
      (Fin.cases
        (Fin.cases A12.reverse
          (Fin.cases A23 (Fin.cases U (fun j => j.elim0))))
        (Fin.cases
          (Fin.cases P1.walk.reverse
            (Fin.cases P3.walk.reverse (Fin.cases A56.reverse (fun j => j.elim0))))
          (fun i => i.elim0)))

  let labels : Fin 3 → Fin 3 → Finset (Fin 11) :=
    ![
      ![{0}, {5}, {7}],
      ![{1}, {2}, {3, 9, 10}],
      ![{6}, {8}, {4}]
    ]
  have hlabels : ∀ i j k l, (i, j) ≠ (k, l) →
      Disjoint (labels i j) (labels k l) := by decide

  have hq (i j : Fin 3) : (q i j).IsPath := by
    fin_cases i <;> fin_cases j
    · exact C.forwardArc_isPath (f 0) (f 1) (f.monotone (by decide))
    · exact P0.isPath
    · exact P2.isPath.reverse
    · exact (C.forwardArc_isPath (f 1) (f 2) (f.monotone (by decide))).reverse
    · exact C.forwardArc_isPath (f 2) (f 3) (f.monotone (by decide))
    · exact hU
    · exact P1.isPath.reverse
    · exact P3.isPath.reverse
    · exact (C.forwardArc_isPath (f 5) (f 6) (f.monotone (by decide))).reverse

  have hloc (i j : Fin 3) {x : V} (h : x ∈ internalVertexSet (q i j)) :
      ∃ t ∈ labels i j, region t x := by
    fin_cases i <;> fin_cases j
    · exact ⟨0, by simp [labels], hA01 h⟩
    · exact ⟨5, by simp [labels], hP0 h⟩
    · change x ∈ internalVertexSet P2.walk.reverse at h
      rw [internalVertexSet_reverse] at h
      exact ⟨7, by simp [labels], hP2 h⟩
    · change x ∈ internalVertexSet A12.reverse at h
      rw [internalVertexSet_reverse] at h
      exact ⟨1, by simp [labels], hA12 h⟩
    · exact ⟨2, by simp [labels], hA23 h⟩
    · exact hUloc h
    · change x ∈ internalVertexSet P1.walk.reverse at h
      rw [internalVertexSet_reverse] at h
      exact ⟨6, by simp [labels], hP1 h⟩
    · change x ∈ internalVertexSet P3.walk.reverse at h
      rw [internalVertexSet_reverse] at h
      exact ⟨8, by simp [labels], hP3 h⟩
    · change x ∈ internalVertexSet A56.reverse at h
      rw [internalVertexSet_reverse] at h
      exact ⟨4, by simp [labels], hA56 h⟩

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
      intro e
      subst u
      exact Finset.disjoint_left.mp (hlabels i j k l hne') ht hu
    exact hdisj htu htx hux

  exact ⟨Model.ofBipartitePaths b q hq (fun i j _ h => havoid i j h) hd⟩

/-- The other three-overlap type: an adjacent pair plus one isolated overlap.
The seven-point word is `(0/2),(1/4),(0/3),4,2,3,1`. -/
theorem hasTopologicalMinor_K33_of_seven_point_C5_split_three_overlaps
    (f : Fin 7 ↪o Fin C.walk.length) (B : Fin 5 ↪ C.Bridge)
    (h02 : C.vertexAt (f 0) ∈ (B 0).attachments ∧
      C.vertexAt (f 2) ∈ (B 0).attachments)
    (h16 : C.vertexAt (f 1) ∈ (B 1).attachments ∧
      C.vertexAt (f 6) ∈ (B 1).attachments)
    (h40 : C.vertexAt (f 4) ∈ (B 2).attachments ∧
      C.vertexAt (f 0) ∈ (B 2).attachments)
    (h25 : C.vertexAt (f 2) ∈ (B 3).attachments ∧
      C.vertexAt (f 5) ∈ (B 3).attachments)
    (h13 : C.vertexAt (f 1) ∈ (B 4).attachments ∧
      C.vertexAt (f 3) ∈ (B 4).attachments) :
    HasTopologicalMinor G K33 := by
  classical
  let a : Fin 7 ↪ V := f.toEmbedding.trans C.vertexAt
  have ha (i : Fin 7) : a i ∈ C.vertices := C.vertexAt_mem (f i)
  have hne (i j : Fin 7) (h : i ≠ j) : a i ≠ a j := a.injective.ne h

  let P0 := (B 0).route h02.1 h02.2 (hne 0 2 (by decide))
  let P1 := (B 1).route h16.1 h16.2 (hne 1 6 (by decide))
  let P2 := (B 2).route h40.1 h40.2 (hne 4 0 (by decide))
  let P3 := (B 3).route h25.1 h25.2 (hne 2 5 (by decide))
  let P4 := (B 4).route h13.1 h13.2 (hne 1 3 (by decide))

  let A01 := C.forwardArc (f 0) (f 1) (f.monotone (by decide))
  let A23 := C.forwardArc (f 2) (f 3) (f.monotone (by decide))
  let A34 := C.forwardArc (f 3) (f 4) (f.monotone (by decide))
  let A45 := C.forwardArc (f 4) (f 5) (f.monotone (by decide))
  let A56 := C.forwardArc (f 5) (f 6) (f.monotone (by decide))

  have hA56P1 {x : V} (hc : x ∈ A56.support)
      (hp : x ∈ P1.walk.reverse.support) : x = a 6 := by
    have hp' : x ∈ P1.walk.support := by
      simpa only [Walk.support_reverse, List.mem_reverse] using hp
    have hxC : x ∈ C.vertices := by
      obtain ⟨t, _, _, he⟩ := C.mem_forwardArc_support _ hc
      exact he ▸ C.vertexAt_mem t
    rcases (P1.on_cycle_iff_endpoint hp').mp hxC with h1 | h6
    · subst x
      obtain ⟨t, h5t, _, he⟩ := C.mem_forwardArc_support _ hc
      have ht : t = f 1 := by
        apply C.vertexAt.injective
        simpa [a] using he
      subst t
      exact (not_le_of_gt (f.strictMono (show (1 : Fin 7) < 5 by decide)) h5t).elim
    · exact h6

  let W := A56.append P1.walk.reverse
  have hW : W.IsPath := by
    apply (C.forwardArc_isPath (f 5) (f 6) (f.monotone (by decide))).append_of_common_eq
      P1.isPath.reverse
    intro x hc hp
    exact hA56P1 hc hp

  let g : Fin 5 ↪ Fin 7 := ⟨![0, 2, 3, 4, 5], by decide⟩
  let region (t : Fin 11) (x : V) : Prop :=
    if ht : t.val < 5 then
      ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧ C.vertexAt k = x
    else if _ : t.val < 10 then
      x ∈ (B ⟨t.val - 5, by omega⟩).interior
    else x = a 6

  have gapC {s : Fin 7} {x : V}
      (h : ∃ k, C.Gap f s k ∧ C.vertexAt k = x) : x ∈ C.vertices := by
    obtain ⟨k, _, rfl⟩ := h
    exact C.vertexAt_mem k
  have gapN {s : Fin 7} {x : V}
      (h : ∃ k, C.Gap f s k ∧ C.vertexAt k = x) (r : Fin 7) : x ≠ a r := by
    rintro rfl
    obtain ⟨k, hk, he⟩ := h
    apply C.gap_avoids_marked f s r hk
    apply C.vertexAt.injective
    simpa [a] using he

  have hdisj {t u : Fin 11} (htu : t ≠ u) {x : V}
      (ht : region t x) (hu : region u x) : False := by
    by_cases ht5 : t.val < 5
    · have htG : ∃ k, C.Gap f (g ⟨t.val, ht5⟩) k ∧ C.vertexAt k = x := by
        simpa [region, ht5] using ht
      by_cases hu5 : u.val < 5
      · have huG : ∃ k, C.Gap f (g ⟨u.val, hu5⟩) k ∧ C.vertexAt k = x := by
          simpa [region, hu5] using hu
        obtain ⟨k, hk, hkx⟩ := htG
        obtain ⟨l, hl, hlx⟩ := huG
        have hkl : k = l := C.vertexAt.injective (hkx.trans hlx.symm)
        subst l
        have hgu : g ⟨t.val, ht5⟩ ≠ g ⟨u.val, hu5⟩ := by
          intro h
          have hv : t.val = u.val := by
            simpa using congrArg Fin.val (g.injective h)
          exact htu (Fin.ext hv)
        exact C.gap_disjoint f hgu hk hl
      · by_cases hu10 : u.val < 10
        · have huI : x ∈ (B ⟨u.val - 5, by omega⟩).interior := by
            simpa [region, hu5, hu10] using hu
          exact (B _).interior_not_on_cycle huI (gapC htG)
        · have huJ : x = a 6 := by simpa [region, hu5, hu10] using hu
          exact (gapN htG 6) huJ
    · by_cases ht10 : t.val < 10
      · have htI : x ∈ (B ⟨t.val - 5, by omega⟩).interior := by
          simpa [region, ht5, ht10] using ht
        by_cases hu5 : u.val < 5
        · have huG : ∃ k, C.Gap f (g ⟨u.val, hu5⟩) k ∧ C.vertexAt k = x := by
            simpa [region, hu5] using hu
          exact (B _).interior_not_on_cycle htI (gapC huG)
        · by_cases hu10 : u.val < 10
          · have huI : x ∈ (B ⟨u.val - 5, by omega⟩).interior := by
              simpa [region, hu5, hu10] using hu
            have hB := B.injective (Bridge.eq_of_common_interior htI huI)
            have hv := congrArg Fin.val hB
            have hsub : t.val - 5 = u.val - 5 := by
              simpa using hv
            exact htu
              (fin_eq_of_sub_val_eq (by omega) (by omega) hsub)
          · have huJ : x = a 6 := by simpa [region, hu5, hu10] using hu
            exact (B _).interior_not_on_cycle htI (huJ ▸ ha 6)
      · have htJ : x = a 6 := by simpa [region, ht5, ht10] using ht
        by_cases hu5 : u.val < 5
        · have huG : ∃ k, C.Gap f (g ⟨u.val, hu5⟩) k ∧ C.vertexAt k = x := by
            simpa [region, hu5] using hu
          exact (gapN huG 6) htJ
        · by_cases hu10 : u.val < 10
          · have huI : x ∈ (B ⟨u.val - 5, by omega⟩).interior := by
              simpa [region, hu5, hu10] using hu
            exact (B _).interior_not_on_cycle huI (htJ ▸ ha 6)
          · exact htu (Fin.ext (by have := t.isLt; have := u.isLt; omega))

  let ix : Fin 3 ⊕ Fin 3 ↪ Fin 7 :=
    { toFun := Sum.elim ![0, 3, 5] ![1, 2, 4], inj' := by decide }
  let b : Fin 3 ⊕ Fin 3 ↪ V := ix.trans a
  have hix6 (z : Fin 3 ⊕ Fin 3) : ix z ≠ 6 := by
    rcases z with z | z <;> fin_cases z <;> decide

  have hav (t : Fin 11) {x : V} (h : region t x) : x ∉ Set.range b := by
    rintro ⟨z, hz⟩
    change a (ix z) = x at hz
    by_cases ht5 : t.val < 5
    · have hG : ∃ k, C.Gap f (g ⟨t.val, ht5⟩) k ∧ C.vertexAt k = x := by
        simpa [region, ht5] using h
      exact (gapN hG (ix z)) hz.symm
    · by_cases ht10 : t.val < 10
      · have hI : x ∈ (B ⟨t.val - 5, by omega⟩).interior := by
          simpa [region, ht5, ht10] using h
        exact (B _).interior_not_on_cycle hI (hz ▸ ha _)
      · have hJ : x = a 6 := by simpa [region, ht5, ht10] using h
        exact hix6 z (a.injective (hz.trans hJ))

  have hA01 {x : V} (h : x ∈ internalVertexSet A01) : region 0 x := by
    obtain ⟨k, h0, h1, hk⟩ := C.internal_forwardArc _ h
    simpa [region, g, Gap] using
      (show ∃ t, C.Gap f 0 t ∧ C.vertexAt t = x from ⟨k, ⟨h0, h1⟩, hk⟩)
  have hA23 {x : V} (h : x ∈ internalVertexSet A23) : region 1 x := by
    obtain ⟨k, h2, h3, hk⟩ := C.internal_forwardArc _ h
    simpa [region, g, Gap] using
      (show ∃ t, C.Gap f 2 t ∧ C.vertexAt t = x from ⟨k, ⟨h2, h3⟩, hk⟩)
  have hA34 {x : V} (h : x ∈ internalVertexSet A34) : region 2 x := by
    obtain ⟨k, h3, h4, hk⟩ := C.internal_forwardArc _ h
    simpa [region, g, Gap] using
      (show ∃ t, C.Gap f 3 t ∧ C.vertexAt t = x from ⟨k, ⟨h3, h4⟩, hk⟩)
  have hA45 {x : V} (h : x ∈ internalVertexSet A45) : region 3 x := by
    obtain ⟨k, h4, h5, hk⟩ := C.internal_forwardArc _ h
    simpa [region, g, Gap] using
      (show ∃ t, C.Gap f 4 t ∧ C.vertexAt t = x from ⟨k, ⟨h4, h5⟩, hk⟩)
  have hA56 {x : V} (h : x ∈ internalVertexSet A56) : region 4 x := by
    obtain ⟨k, h5, h6, hk⟩ := C.internal_forwardArc _ h
    simpa [region, g, Gap] using
      (show ∃ t, C.Gap f 5 t ∧ C.vertexAt t = x from ⟨k, ⟨h5, h6⟩, hk⟩)

  have hP0 {x : V} (h : x ∈ internalVertexSet P0.walk) : region 5 x := by
    simpa [region] using P0.internal_mem x h.1 h.2.1 h.2.2
  have hP1 {x : V} (h : x ∈ internalVertexSet P1.walk) : region 6 x := by
    simpa [region] using P1.internal_mem x h.1 h.2.1 h.2.2
  have hP2 {x : V} (h : x ∈ internalVertexSet P2.walk) : region 7 x := by
    simpa [region] using P2.internal_mem x h.1 h.2.1 h.2.2
  have hP3 {x : V} (h : x ∈ internalVertexSet P3.walk) : region 8 x := by
    simpa [region] using P3.internal_mem x h.1 h.2.1 h.2.2
  have hP4 {x : V} (h : x ∈ internalVertexSet P4.walk) : region 9 x := by
    simpa [region] using P4.internal_mem x h.1 h.2.1 h.2.2
  have hJ6 : region 10 (a 6) := by simp [region]

  have hWloc {x : V} (h : x ∈ internalVertexSet W) :
      ∃ t ∈ ({4, 6, 10} : Finset (Fin 11)), region t x := by
    change x ∈ internalVertexSet (A56.append P1.walk.reverse) at h
    rcases (Walk.mem_support_append_iff _ _).mp h.1 with hc | hp
    · by_cases h6 : x = a 6
      · exact ⟨10, by simp, h6.symm ▸ hJ6⟩
      · exact ⟨4, by simp, hA56 ⟨hc, h.2.1, h6⟩⟩
    · have hp' : x ∈ P1.walk.support := by
        simpa only [Walk.support_reverse, List.mem_reverse] using hp
      by_cases h6 : x = a 6
      · exact ⟨10, by simp, h6.symm ▸ hJ6⟩
      · exact ⟨6, by simp, hP1 ⟨hp', h.2.2, h6⟩⟩

  let q : ∀ i j : Fin 3, G.Walk (b (.inl i)) (b (.inr j)) :=
    Fin.cases
      (Fin.cases A01
        (Fin.cases P0.walk (Fin.cases P2.walk.reverse (fun j => j.elim0))))
      (Fin.cases
        (Fin.cases P4.walk.reverse
          (Fin.cases A23.reverse (Fin.cases A34 (fun j => j.elim0))))
        (Fin.cases
          (Fin.cases W
            (Fin.cases P3.walk.reverse (Fin.cases A45.reverse (fun j => j.elim0))))
          (fun i => i.elim0)))

  let labels : Fin 3 → Fin 3 → Finset (Fin 11) :=
    ![
      ![{0}, {5}, {7}],
      ![{9}, {1}, {2}],
      ![{4, 6, 10}, {8}, {3}]
    ]
  have hlabels : ∀ i j k l, (i, j) ≠ (k, l) →
      Disjoint (labels i j) (labels k l) := by decide

  have hq (i j : Fin 3) : (q i j).IsPath := by
    fin_cases i <;> fin_cases j
    · exact C.forwardArc_isPath (f 0) (f 1) (f.monotone (by decide))
    · exact P0.isPath
    · exact P2.isPath.reverse
    · exact P4.isPath.reverse
    · exact (C.forwardArc_isPath (f 2) (f 3) (f.monotone (by decide))).reverse
    · exact C.forwardArc_isPath (f 3) (f 4) (f.monotone (by decide))
    · exact hW
    · exact P3.isPath.reverse
    · exact (C.forwardArc_isPath (f 4) (f 5) (f.monotone (by decide))).reverse

  have hloc (i j : Fin 3) {x : V} (h : x ∈ internalVertexSet (q i j)) :
      ∃ t ∈ labels i j, region t x := by
    fin_cases i <;> fin_cases j
    · exact ⟨0, by simp [labels], hA01 h⟩
    · exact ⟨5, by simp [labels], hP0 h⟩
    · change x ∈ internalVertexSet P2.walk.reverse at h
      rw [internalVertexSet_reverse] at h
      exact ⟨7, by simp [labels], hP2 h⟩
    · change x ∈ internalVertexSet P4.walk.reverse at h
      rw [internalVertexSet_reverse] at h
      exact ⟨9, by simp [labels], hP4 h⟩
    · change x ∈ internalVertexSet A23.reverse at h
      rw [internalVertexSet_reverse] at h
      exact ⟨1, by simp [labels], hA23 h⟩
    · exact ⟨2, by simp [labels], hA34 h⟩
    · exact hWloc h
    · change x ∈ internalVertexSet P3.walk.reverse at h
      rw [internalVertexSet_reverse] at h
      exact ⟨8, by simp [labels], hP3 h⟩
    · change x ∈ internalVertexSet A45.reverse at h
      rw [internalVertexSet_reverse] at h
      exact ⟨3, by simp [labels], hA45 h⟩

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
      intro e
      subst u
      exact Finset.disjoint_left.mp (hlabels i j k l hne') ht hu
    exact hdisj htu htx hux

  exact ⟨Model.ofBipartitePaths b q hq (fun i j _ h => havoid i j h) hd⟩

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle

universe u
open _root_.SimpleGraph
open TopologicalMinor

variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- Four of the five possible nonconsecutive endpoint overlaps collapse the
ten-point `C₅` word to six points:
`(0/2),(1/4),(0/3),4,2,(3/1)`.

On these six vertices the four surviving cycle arcs together with the five
bridge routes form `K₃,₃` with bipartition `{0,3,5} | {1,2,4}`. -/
theorem hasTopologicalMinor_K33_of_six_point_C5_four_overlaps
    (f : Fin 6 ↪o Fin C.walk.length) (B : Fin 5 ↪ C.Bridge)
    (h02 : C.vertexAt (f 0) ∈ (B 0).attachments ∧
      C.vertexAt (f 2) ∈ (B 0).attachments)
    (h15 : C.vertexAt (f 1) ∈ (B 1).attachments ∧
      C.vertexAt (f 5) ∈ (B 1).attachments)
    (h40 : C.vertexAt (f 4) ∈ (B 2).attachments ∧
      C.vertexAt (f 0) ∈ (B 2).attachments)
    (h25 : C.vertexAt (f 2) ∈ (B 3).attachments ∧
      C.vertexAt (f 5) ∈ (B 3).attachments)
    (h13 : C.vertexAt (f 1) ∈ (B 4).attachments ∧
      C.vertexAt (f 3) ∈ (B 4).attachments) :
    HasTopologicalMinor G K33 := by
  classical
  let a : Fin 6 ↪ V := f.toEmbedding.trans C.vertexAt
  have ha (i : Fin 6) : a i ∈ C.vertices := C.vertexAt_mem (f i)
  have hne (i j : Fin 6) (h : i ≠ j) : a i ≠ a j := a.injective.ne h

  let P0 := (B 0).route h02.1 h02.2 (hne 0 2 (by decide))
  let P1 := (B 1).route h15.1 h15.2 (hne 1 5 (by decide))
  let P2 := (B 2).route h40.1 h40.2 (hne 4 0 (by decide))
  let P3 := (B 3).route h25.1 h25.2 (hne 2 5 (by decide))
  let P4 := (B 4).route h13.1 h13.2 (hne 1 3 (by decide))

  let A01 := C.forwardArc (f 0) (f 1) (f.monotone (by decide))
  let A23 := C.forwardArc (f 2) (f 3) (f.monotone (by decide))
  let A34 := C.forwardArc (f 3) (f 4) (f.monotone (by decide))
  let A45 := C.forwardArc (f 4) (f 5) (f.monotone (by decide))

  let g : Fin 4 ↪ Fin 6 := ⟨![0, 2, 3, 4], by decide⟩
  let region (t : Fin 9) (x : V) : Prop :=
    if ht : t.val < 4 then
      ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧ C.vertexAt k = x
    else x ∈ (B ⟨t.val - 4, by have := t.isLt; omega⟩).interior

  have gapC {s : Fin 6} {x : V}
      (h : ∃ k, C.Gap f s k ∧ C.vertexAt k = x) : x ∈ C.vertices := by
    obtain ⟨k, _, rfl⟩ := h
    exact C.vertexAt_mem k
  have gapN {s : Fin 6} {x : V}
      (h : ∃ k, C.Gap f s k ∧ C.vertexAt k = x) (r : Fin 6) : x ≠ a r := by
    rintro rfl
    obtain ⟨k, hk, he⟩ := h
    apply C.gap_avoids_marked f s r hk
    apply C.vertexAt.injective
    simpa [a] using he

  have hdisj {t u : Fin 9} (htu : t ≠ u) {x : V}
      (ht : region t x) (hu : region u x) : False := by
    by_cases ht4 : t.val < 4
    · have htG : ∃ k, C.Gap f (g ⟨t.val, ht4⟩) k ∧ C.vertexAt k = x := by
        simpa [region, ht4] using ht
      by_cases hu4 : u.val < 4
      · have huG : ∃ k, C.Gap f (g ⟨u.val, hu4⟩) k ∧ C.vertexAt k = x := by
          simpa [region, hu4] using hu
        obtain ⟨k, hk, hkx⟩ := htG
        obtain ⟨l, hl, hlx⟩ := huG
        have hkl : k = l := C.vertexAt.injective (hkx.trans hlx.symm)
        subst l
        have hgu : g ⟨t.val, ht4⟩ ≠ g ⟨u.val, hu4⟩ := by
          intro h
          have hv : t.val = u.val := by
            simpa using congrArg Fin.val (g.injective h)
          exact htu (Fin.ext hv)
        exact C.gap_disjoint f hgu hk hl
      · have huI : x ∈ (B ⟨u.val - 4, by have := u.isLt; omega⟩).interior := by
          simpa [region, hu4] using hu
        exact (B _).interior_not_on_cycle huI (gapC htG)
    · have htI : x ∈ (B ⟨t.val - 4, by have := t.isLt; omega⟩).interior := by
        simpa [region, ht4] using ht
      by_cases hu4 : u.val < 4
      · have huG : ∃ k, C.Gap f (g ⟨u.val, hu4⟩) k ∧ C.vertexAt k = x := by
          simpa [region, hu4] using hu
        exact (B _).interior_not_on_cycle htI (gapC huG)
      · have huI : x ∈ (B ⟨u.val - 4, by have := u.isLt; omega⟩).interior := by
          simpa [region, hu4] using hu
        have hB := B.injective (Bridge.eq_of_common_interior htI huI)
        have hv := congrArg Fin.val hB
        have hsub : t.val - 4 = u.val - 4 := by
          simpa using hv
        exact htu
          (fin_eq_of_sub_val_eq (by omega) (by omega) hsub)

  let ix : Fin 3 ⊕ Fin 3 ↪ Fin 6 :=
    { toFun := Sum.elim ![0, 3, 5] ![1, 2, 4], inj' := by decide }
  let b : Fin 3 ⊕ Fin 3 ↪ V := ix.trans a

  have hav (t : Fin 9) {x : V} (h : region t x) : x ∉ Set.range b := by
    rintro ⟨z, hz⟩
    change a (ix z) = x at hz
    by_cases ht4 : t.val < 4
    · have hG : ∃ k, C.Gap f (g ⟨t.val, ht4⟩) k ∧ C.vertexAt k = x := by
        simpa [region, ht4] using h
      exact (gapN hG (ix z)) hz.symm
    · have hI : x ∈ (B ⟨t.val - 4, by have := t.isLt; omega⟩).interior := by
        simpa [region, ht4] using h
      exact (B _).interior_not_on_cycle hI (hz ▸ ha _)

  have hA01 {x : V} (h : x ∈ internalVertexSet A01) : region 0 x := by
    obtain ⟨k, h0, h1, hk⟩ := C.internal_forwardArc _ h
    simpa [region, g, Gap] using
      (show ∃ t, C.Gap f 0 t ∧ C.vertexAt t = x from ⟨k, ⟨h0, h1⟩, hk⟩)
  have hA23 {x : V} (h : x ∈ internalVertexSet A23) : region 1 x := by
    obtain ⟨k, h2, h3, hk⟩ := C.internal_forwardArc _ h
    simpa [region, g, Gap] using
      (show ∃ t, C.Gap f 2 t ∧ C.vertexAt t = x from ⟨k, ⟨h2, h3⟩, hk⟩)
  have hA34 {x : V} (h : x ∈ internalVertexSet A34) : region 2 x := by
    obtain ⟨k, h3, h4, hk⟩ := C.internal_forwardArc _ h
    simpa [region, g, Gap] using
      (show ∃ t, C.Gap f 3 t ∧ C.vertexAt t = x from ⟨k, ⟨h3, h4⟩, hk⟩)
  have hA45 {x : V} (h : x ∈ internalVertexSet A45) : region 3 x := by
    obtain ⟨k, h4, h5, hk⟩ := C.internal_forwardArc _ h
    simpa [region, g, Gap] using
      (show ∃ t, C.Gap f 4 t ∧ C.vertexAt t = x from ⟨k, ⟨h4, h5⟩, hk⟩)

  have hP0 {x : V} (h : x ∈ internalVertexSet P0.walk) : region 4 x := by
    simpa [region] using P0.internal_mem x h.1 h.2.1 h.2.2
  have hP1 {x : V} (h : x ∈ internalVertexSet P1.walk) : region 5 x := by
    simpa [region] using P1.internal_mem x h.1 h.2.1 h.2.2
  have hP2 {x : V} (h : x ∈ internalVertexSet P2.walk) : region 6 x := by
    simpa [region] using P2.internal_mem x h.1 h.2.1 h.2.2
  have hP3 {x : V} (h : x ∈ internalVertexSet P3.walk) : region 7 x := by
    simpa [region] using P3.internal_mem x h.1 h.2.1 h.2.2
  have hP4 {x : V} (h : x ∈ internalVertexSet P4.walk) : region 8 x := by
    simpa [region] using P4.internal_mem x h.1 h.2.1 h.2.2

  let q : ∀ i j : Fin 3, G.Walk (b (.inl i)) (b (.inr j)) :=
    Fin.cases
      (Fin.cases A01
        (Fin.cases P0.walk (Fin.cases P2.walk.reverse (fun j => j.elim0))))
      (Fin.cases
        (Fin.cases P4.walk.reverse
          (Fin.cases A23.reverse (Fin.cases A34 (fun j => j.elim0))))
        (Fin.cases
          (Fin.cases P1.walk.reverse
            (Fin.cases P3.walk.reverse (Fin.cases A45.reverse (fun j => j.elim0))))
          (fun i => i.elim0)))

  let label : Fin 3 → Fin 3 → Fin 9 :=
    ![![0, 4, 6], ![8, 1, 2], ![5, 7, 3]]

  have hlabel : ∀ i j k l, (i, j) ≠ (k, l) →
      label i j ≠ label k l := by decide

  have hq (i j : Fin 3) : (q i j).IsPath := by
    fin_cases i <;> fin_cases j
    · exact C.forwardArc_isPath (f 0) (f 1) (f.monotone (by decide))
    · exact P0.isPath
    · exact P2.isPath.reverse
    · exact P4.isPath.reverse
    · exact (C.forwardArc_isPath (f 2) (f 3) (f.monotone (by decide))).reverse
    · exact C.forwardArc_isPath (f 3) (f 4) (f.monotone (by decide))
    · exact P1.isPath.reverse
    · exact P3.isPath.reverse
    · exact (C.forwardArc_isPath (f 4) (f 5) (f.monotone (by decide))).reverse

  have hloc (i j : Fin 3) {x : V}
      (h : x ∈ internalVertexSet (q i j)) : region (label i j) x := by
    fin_cases i <;> fin_cases j
    · exact hA01 h
    · exact hP0 h
    · change x ∈ internalVertexSet P2.walk.reverse at h
      rw [internalVertexSet_reverse] at h
      exact hP2 h
    · change x ∈ internalVertexSet P4.walk.reverse at h
      rw [internalVertexSet_reverse] at h
      exact hP4 h
    · change x ∈ internalVertexSet A23.reverse at h
      rw [internalVertexSet_reverse] at h
      exact hA23 h
    · exact hA34 h
    · change x ∈ internalVertexSet P1.walk.reverse at h
      rw [internalVertexSet_reverse] at h
      exact hP1 h
    · change x ∈ internalVertexSet P3.walk.reverse at h
      rw [internalVertexSet_reverse] at h
      exact hP3 h
    · change x ∈ internalVertexSet A45.reverse at h
      rw [internalVertexSet_reverse] at h
      exact hA45 h

  have havoid (i j : Fin 3) {x : V}
      (h : x ∈ internalVertexSet (q i j)) : x ∉ Set.range b :=
    hav _ (hloc i j h)

  have hd (i j k l : Fin 3) (h : (i, j) ≠ (k, l)) :
      Disjoint (internalVertexSet (q i j))
        (internalVertexSet (q k l)) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hdisj (hlabel i j k l h) (hloc i j hx) (hloc k l hy)

  exact ⟨Model.ofBipartitePaths b q hq
    (fun i j _ h => havoid i j h) hd⟩

/-- If all five nonconsecutive pairs share an endpoint, the five remaining vertices
form a pentagon. The five bridges realize its diagonals, giving a K₅ subdivision. -/
theorem hasTopologicalMinor_K5_of_five_point_C5_all_overlaps
    (f : Fin 5 ↪o Fin C.walk.length) (B : Fin 5 ↪ C.Bridge)
    (hB0 : C.vertexAt (f 0) ∈ (B 0).attachments ∧
      C.vertexAt (f 2) ∈ (B 0).attachments)
    (hB1 : C.vertexAt (f 1) ∈ (B 1).attachments ∧
      C.vertexAt (f 4) ∈ (B 1).attachments)
    (hB2 : C.vertexAt (f 3) ∈ (B 2).attachments ∧
      C.vertexAt (f 0) ∈ (B 2).attachments)
    (hB3 : C.vertexAt (f 2) ∈ (B 3).attachments ∧
      C.vertexAt (f 4) ∈ (B 3).attachments)
    (hB4 : C.vertexAt (f 1) ∈ (B 4).attachments ∧
      C.vertexAt (f 3) ∈ (B 4).attachments) :
    HasTopologicalMinor G K5 := by
  let e : Fin 5 ↪ Fin 5 := c5StepTwoEmbedding
  apply C.hasTopologicalMinor_K5_of_five_bridges f (e.trans B)
  · exact ⟨by simpa [e, c5StepTwoEmbedding] using hB0.1, by simpa [e, c5StepTwoEmbedding] using hB0.2⟩
  · exact ⟨by simpa [e, c5StepTwoEmbedding] using hB2.2, by simpa [e, c5StepTwoEmbedding] using hB2.1⟩
  · exact ⟨by simpa [e, c5StepTwoEmbedding] using hB4.1, by simpa [e, c5StepTwoEmbedding] using hB4.2⟩
  · exact ⟨by simpa [e, c5StepTwoEmbedding] using hB1.1, by simpa [e, c5StepTwoEmbedding] using hB1.2⟩
  · exact ⟨by simpa [e, c5StepTwoEmbedding] using hB3.1, by simpa [e, c5StepTwoEmbedding] using hB3.2⟩

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle

universe u
open _root_.SimpleGraph
open TopologicalMinor

variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- The distance-two neighbour in `C₅`. These are exactly the possible
partners of a nonconsecutive overlap. -/
private def c5Second : Fin 5 → Fin 5 := ![2, 3, 4, 0, 1]

@[simp] private lemma c5Second_eq (i : Fin 5) :
    c5Second i = finRotate 5 (finRotate 5 i) := by
  fin_cases i <;> decide

/-- Two distinct nonconsecutive vertices of `C₅` are distance two apart
in one of the two directions. -/
private lemma c5Second_eq_of_nonconsecutive
    (i j : Fin 5) (hij : i ≠ j)
    (hi : finRotate 5 i ≠ j)
    (hj : finRotate 5 j ≠ i) :
    c5Second i = j ∨ c5Second j = i := by
  fin_cases i <;> fin_cases j <;>
    simp_all [c5Second, finRotate_apply]

/-- Among three distinct vertices of `C₅`, at least two are consecutive. -/
private lemma three_distinct_C5_indices_have_consecutive_pair
    (i j k : Fin 5) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (finRotate 5 i = j ∨ finRotate 5 j = i) ∨
    (finRotate 5 i = k ∨ finRotate 5 k = i) ∨
    (finRotate 5 j = k ∨ finRotate 5 k = j) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp_all [finRotate_apply]

/-- No selected endpoint can belong to three different pairs of an exact
`C₅` crossing family. Hence every endpoint identification is genuinely
pairwise: triple identifications cannot occur. -/
theorem no_three_C5_endpoint_pairs_share_a_vertex
    (B : Fin 5 ↪ C.Bridge)
    (x y : Fin 5 → V)
    (hx : ∀ i, x i ∈ (B i).attachments)
    (hy : ∀ i, y i ∈ (B i).attachments)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates
          ({x i, y i} : Set V)
          ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i))
    {i j k : Fin 5}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ¬ ∃ z : V,
      z ∈ ({x i, y i} : Set V) ∧
      z ∈ ({x j, y j} : Set V) ∧
      z ∈ ({x k, y k} : Set V) := by
  rintro ⟨z, hi, hj, hk⟩
  rcases three_distinct_C5_indices_have_consecutive_pair
      i j k hij hik hjk with h | h | h
  · exact Set.disjoint_left.mp
      (C.consecutive_endpoint_pairs_disjoint_of_C5
        B x y hx hy hAlt i j hij h) hi hj
  · exact Set.disjoint_left.mp
      (C.consecutive_endpoint_pairs_disjoint_of_C5
        B x y hx hy hAlt i k hik h) hi hk
  · exact Set.disjoint_left.mp
      (C.consecutive_endpoint_pairs_disjoint_of_C5
        B x y hx hy hAlt j k hjk h) hj hk

/-- Every actual overlap in an exact `C₅` family is one of the five
distance-two overlap edges. -/
theorem C5_overlap_is_distance_two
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
    (hov : ¬ Disjoint
      ({x i, y i} : Set V)
      ({x j, y j} : Set V)) :
    c5Second i = j ∨ c5Second j = i := by
  have h :=
    C.overlap_only_nonconsecutive_of_five_endpoint_C5
      B x y hx hy hAlt hij hov
  exact c5Second_eq_of_nonconsecutive i j hij h.1 h.2

/-- Cyclic relabelling preserves both the conflict `C₅` and its
distance-two overlap cycle. -/
private lemma c5_rotation_data :
    ∀ a : Fin 5,
      ∃ e : Fin 5 ↪ Fin 5,
        e 0 = a ∧
        (∀ i, e (finRotate 5 i) = finRotate 5 (e i)) ∧
        (∀ i, e (c5Second i) = c5Second (e i)) := by
  intro a
  fin_cases a
  · let e : Fin 5 ↪ Fin 5 := ⟨![0, 1, 2, 3, 4], by decide⟩
    refine ⟨e, rfl, ?_, ?_⟩
    · intro i; fin_cases i <;> decide
    · intro i; fin_cases i <;> decide
  · let e : Fin 5 ↪ Fin 5 := ⟨![1, 2, 3, 4, 0], by decide⟩
    refine ⟨e, rfl, ?_, ?_⟩
    · intro i; fin_cases i <;> decide
    · intro i; fin_cases i <;> decide
  · let e : Fin 5 ↪ Fin 5 := ⟨![2, 3, 4, 0, 1], by decide⟩
    refine ⟨e, rfl, ?_, ?_⟩
    · intro i; fin_cases i <;> decide
    · intro i; fin_cases i <;> decide
  · let e : Fin 5 ↪ Fin 5 := ⟨![3, 4, 0, 1, 2], by decide⟩
    refine ⟨e, rfl, ?_, ?_⟩
    · intro i; fin_cases i <;> decide
    · intro i; fin_cases i <;> decide
  · let e : Fin 5 ↪ Fin 5 := ⟨![4, 0, 1, 2, 3], by decide⟩
    refine ⟨e, rfl, ?_, ?_⟩
    · intro i; fin_cases i <;> decide
    · intro i; fin_cases i <;> decide

theorem five_endpoint_C5_overlap_rotation_normal_form
    (B : Fin 5 ↪ C.Bridge) (x y : Fin 5 → V)
    (hx : ∀ i, x i ∈ (B i).attachments)
    (hy : ∀ i, y i ∈ (B i).attachments)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates ({x i, y i} : Set V) ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i)) :
    ∃ e : Fin 5 ↪ Fin 5,
      (∀ i, e (finRotate 5 i) = finRotate 5 (e i)) ∧
      (∀ i, e (c5Second i) = c5Second (e i)) ∧
      (∀ i j, i ≠ j →
        ¬ Disjoint ({x (e i), y (e i)} : Set V)
          ({x (e j), y (e j)} : Set V) →
        c5Second i = j ∨ c5Second j = i) ∧
      let O : Fin 5 → Prop := fun i =>
        ¬ Disjoint ({x (e i), y (e i)} : Set V)
          ({x (e (c5Second i)), y (e (c5Second i))} : Set V)
      (¬ O 0 ∧ ¬ O 1 ∧ ¬ O 2 ∧ ¬ O 3 ∧ ¬ O 4) ∨
      ( O 0 ∧ ¬ O 1 ∧ ¬ O 2 ∧ ¬ O 3 ∧ ¬ O 4) ∨
      ( O 0 ∧ ¬ O 1 ∧ ¬ O 2 ∧  O 3 ∧ ¬ O 4) ∨
      ( O 0 ∧  O 1 ∧ ¬ O 2 ∧ ¬ O 3 ∧ ¬ O 4) ∨
      ( O 0 ∧  O 1 ∧ ¬ O 2 ∧  O 3 ∧ ¬ O 4) ∨
      ( O 0 ∧ ¬ O 1 ∧ ¬ O 2 ∧  O 3 ∧  O 4) ∨
      ( O 0 ∧  O 1 ∧ ¬ O 2 ∧  O 3 ∧  O 4) ∨
      ( O 0 ∧  O 1 ∧  O 2 ∧  O 3 ∧  O 4) := by
  classical

  let P : Fin 5 → Set V := fun i => {x i, y i}
  let O : Fin 5 → Prop := fun i =>
    ¬ Disjoint (P i) (P (c5Second i))

  let pat (q0 q1 q2 q3 q4 : Prop) : Prop :=
    (¬q0 ∧ ¬q1 ∧ ¬q2 ∧ ¬q3 ∧ ¬q4) ∨
    ( q0 ∧ ¬q1 ∧ ¬q2 ∧ ¬q3 ∧ ¬q4) ∨
    ( q0 ∧ ¬q1 ∧ ¬q2 ∧  q3 ∧ ¬q4) ∨
    ( q0 ∧  q1 ∧ ¬q2 ∧ ¬q3 ∧ ¬q4) ∨
    ( q0 ∧  q1 ∧ ¬q2 ∧  q3 ∧ ¬q4) ∨
    ( q0 ∧ ¬q1 ∧ ¬q2 ∧  q3 ∧  q4) ∨
    ( q0 ∧  q1 ∧ ¬q2 ∧  q3 ∧  q4) ∨
    ( q0 ∧  q1 ∧  q2 ∧  q3 ∧  q4)

  /- Every five-bit pattern has one of the eight cyclic normal forms. -/
  have classify (q0 q1 q2 q3 q4 : Prop) :
      pat q0 q1 q2 q3 q4 ∨
      pat q1 q2 q3 q4 q0 ∨
      pat q2 q3 q4 q0 q1 ∨
      pat q3 q4 q0 q1 q2 ∨
      pat q4 q0 q1 q2 q3 := by
    by_cases h0 : q0 <;> by_cases h1 : q1 <;>
      by_cases h2 : q2 <;> by_cases h3 : q3 <;>
      by_cases h4 : q4 <;> simp_all [pat]

  let rot : Fin 5 → (Fin 5 ↪ Fin 5) :=
    ![
      ⟨![0, 1, 2, 3, 4], by decide⟩,
      ⟨![1, 2, 3, 4, 0], by decide⟩,
      ⟨![2, 3, 4, 0, 1], by decide⟩,
      ⟨![3, 4, 0, 1, 2], by decide⟩,
      ⟨![4, 0, 1, 2, 3], by decide⟩
    ]

  have hrot (a i : Fin 5) :
      rot a (finRotate 5 i) = finRotate 5 (rot a i) := by
    fin_cases a <;> fin_cases i <;> decide

  have hsecond (a i : Fin 5) :
      rot a (c5Second i) = c5Second (rot a i) := by
    fin_cases a <;> fin_cases i <;> decide

  have hall (e : Fin 5 ↪ Fin 5)
      (hs : ∀ i, e (c5Second i) = c5Second (e i)) :
      ∀ i j, i ≠ j →
        ¬ Disjoint ({x (e i), y (e i)} : Set V)
          ({x (e j), y (e j)} : Set V) →
        c5Second i = j ∨ c5Second j = i := by
    intro i j hij hov
    have hij' : e i ≠ e j := fun h => hij (e.injective h)
    have hn := C.overlap_only_nonconsecutive_of_five_endpoint_C5
      B x y hx hy hAlt hij' hov
    rcases c5Second_eq_of_nonconsecutive
        (e i) (e j) hij' hn.1 hn.2 with h | h
    · left; apply e.injective; exact (hs i).trans h
    · right; apply e.injective; exact (hs j).trans h

  have hrelabel (e : Fin 5 ↪ Fin 5)
      (hs : ∀ i, e (c5Second i) = c5Second (e i)) (i : Fin 5) :
      (¬ Disjoint ({x (e i), y (e i)} : Set V)
        ({x (e (c5Second i)), y (e (c5Second i))} : Set V)) ↔
      O (e i) := by
    rw [hs i]

  have finish (a : Fin 5)
      (hp : pat
        (O (rot a 0)) (O (rot a 1)) (O (rot a 2))
        (O (rot a 3)) (O (rot a 4))) :
      ∃ e : Fin 5 ↪ Fin 5,
        (∀ i, e (finRotate 5 i) = finRotate 5 (e i)) ∧
        (∀ i, e (c5Second i) = c5Second (e i)) ∧
        (∀ i j, i ≠ j →
          ¬ Disjoint ({x (e i), y (e i)} : Set V)
            ({x (e j), y (e j)} : Set V) →
          c5Second i = j ∨ c5Second j = i) ∧
        let O : Fin 5 → Prop := fun i =>
          ¬ Disjoint ({x (e i), y (e i)} : Set V)
            ({x (e (c5Second i)), y (e (c5Second i))} : Set V)
        (¬ O 0 ∧ ¬ O 1 ∧ ¬ O 2 ∧ ¬ O 3 ∧ ¬ O 4) ∨
        ( O 0 ∧ ¬ O 1 ∧ ¬ O 2 ∧ ¬ O 3 ∧ ¬ O 4) ∨
        ( O 0 ∧ ¬ O 1 ∧ ¬ O 2 ∧  O 3 ∧ ¬ O 4) ∨
        ( O 0 ∧  O 1 ∧ ¬ O 2 ∧ ¬ O 3 ∧ ¬ O 4) ∨
        ( O 0 ∧  O 1 ∧ ¬ O 2 ∧  O 3 ∧ ¬ O 4) ∨
        ( O 0 ∧ ¬ O 1 ∧ ¬ O 2 ∧  O 3 ∧  O 4) ∨
        ( O 0 ∧  O 1 ∧ ¬ O 2 ∧  O 3 ∧  O 4) ∨
        ( O 0 ∧  O 1 ∧  O 2 ∧  O 3 ∧  O 4) := by
    refine ⟨rot a, hrot a, hsecond a, hall (rot a) (hsecond a), ?_⟩
    simpa only [pat, hrelabel (rot a) (hsecond a)] using hp

  rcases classify (O 0) (O 1) (O 2) (O 3) (O 4) with
    h | h | h | h | h
  · exact finish 0 (by simpa [rot] using h)
  · exact finish 1 (by simpa [rot] using h)
  · exact finish 2 (by simpa [rot] using h)
  · exact finish 3 (by simpa [rot] using h)
  · exact finish 4 (by simpa [rot] using h)

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle

universe u
open _root_.SimpleGraph
open TopologicalMinor

variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- If every distance-two pair in an exact `C₅` endpoint family overlaps,
the five overlap vertices form a cyclic pentagon and the bridges are its
five diagonals. Hence the host graph contains a subdivision of `K₅`. -/
theorem hasTopologicalMinor_K5_of_exact_C5_all_overlaps
    (B : Fin 5 ↪ C.Bridge) (x y : Fin 5 → V)
    (hx : ∀ i, x i ∈ (B i).attachments)
    (hy : ∀ i, y i ∈ (B i).attachments)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates ({x i, y i} : Set V) ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i))
    (hov : ∀ i, ¬ Disjoint
      ({x i, y i} : Set V)
      ({x (c5Second i), y (c5Second i)} : Set V)) :
    HasTopologicalMinor G K5 := by
  classical

  let P : Fin 5 → Set V := fun i => {x i, y i}
  have hPsub (i : Fin 5) : P i ⊆ (B i).attachments := by
    intro z hz
    rcases (show z = x i ∨ z = y i by simpa [P] using hz) with rfl | rfl
    · exact hx i
    · exact hy i

  have hex (i : Fin 5) :
      ∃ z, z ∈ P i ∧ z ∈ P (c5Second i) := by
    by_contra h
    apply hov i
    apply Set.disjoint_left.mpr
    intro z hi hj
    exact h ⟨z, hi, hj⟩

  choose z hz using hex
  have hzL (i : Fin 5) : z i ∈ P i := (hz i).1
  have hzR (i : Fin 5) : z i ∈ P (c5Second i) := (hz i).2

  let back : Fin 5 → Fin 5 := ![3, 4, 0, 1, 2]
  have hsback (i : Fin 5) : c5Second (back i) = i := by
    fin_cases i <;> decide
  have hback_ne (i : Fin 5) : back i ≠ i := by
    fin_cases i <;> decide
  have hs_ne (i : Fin 5) : i ≠ c5Second i := by
    fin_cases i <;> decide
  have hss_ne (i : Fin 5) : i ≠ c5Second (c5Second i) := by
    fin_cases i <;> decide

  have hzBack (i : Fin 5) : z (back i) ∈ P i := by
    have h := hzR (back i)
    rwa [hsback i] at h

  /- An overlap vertex cannot be reused by another overlap edge:
  that would put one cycle vertex in three different endpoint pairs. -/
  have zinj : Function.Injective z := by
    intro i j h
    by_contra hij
    by_cases hj : j = c5Second i
    · subst j
      apply C.no_three_C5_endpoint_pairs_share_a_vertex
        B x y hx hy hAlt
        (i := i) (j := c5Second i)
        (k := c5Second (c5Second i))
        (hs_ne i) (hss_ne i) (hs_ne (c5Second i))
      refine ⟨z i, hzL i, hzR i, ?_⟩
      rw [h]
      exact hzR (c5Second i)
    · apply C.no_three_C5_endpoint_pairs_share_a_vertex
        B x y hx hy hAlt
        (i := i) (j := c5Second i) (k := j)
        (hs_ne i) hij (Ne.symm hj)
      refine ⟨z i, hzL i, hzR i, ?_⟩
      rw [h]
      exact hzL j

  have pair_eq {a b u v : V}
      (hu : u ∈ ({a, b} : Set V))
      (hv : v ∈ ({a, b} : Set V)) (huv : u ≠ v) :
      ({a, b} : Set V) = {u, v} := by
    have hu' : u = a ∨ u = b := by simpa using hu
    have hv' : v = a ∨ v = b := by simpa using hv
    rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
    · exact (huv rfl).elim
    · rfl
    · exact Set.pair_comm _ _
    · exact (huv rfl).elim

  /- Pair i consists exactly of the overlap with i+2 and the overlap with i-2. -/
  have hPair (i : Fin 5) : P i = {z i, z (back i)} := by
    have hzi : z i ∈ ({x i, y i} : Set V) := by
      simpa [P] using hzL i
    have hzb : z (back i) ∈ ({x i, y i} : Set V) := by
      simpa [P] using hzBack i
    simpa [P] using
      (pair_eq hzi hzb
        (zinj.ne (Ne.symm (hback_ne i))))

  have hzC (i : Fin 5) : z i ∈ C.vertices :=
    (B i).attachments_subset (hPsub i (hzL i))

  have hpos (i : Fin 5) :
      ∃ p : Fin C.walk.length, C.vertexAt p = z i := by
    change z i ∈ Set.range C.vertexAt
    rw [C.range_vertexAt]
    exact hzC i

  choose p hp using hpos
  have pinj : Function.Injective p := by
    intro i j h
    apply zinj
    exact (hp i).symm.trans ((congrArg C.vertexAt h).trans (hp j))

  /- Choose the first overlap vertex in the linear representation of C. -/
  let k01 : Fin 5 := if p 0 ≤ p 1 then 0 else 1
  let k012 : Fin 5 := if p k01 ≤ p 2 then k01 else 2
  let k0123 : Fin 5 := if p k012 ≤ p 3 then k012 else 3
  let k : Fin 5 := if p k0123 ≤ p 4 then k0123 else 4

  have hk01 : p k01 ≤ p 0 ∧ p k01 ≤ p 1 := by
    dsimp [k01]
    split_ifs with h
    · exact ⟨le_rfl, h⟩
    · constructor <;> omega
  have hk012 :
      p k012 ≤ p 0 ∧ p k012 ≤ p 1 ∧ p k012 ≤ p 2 := by
    dsimp [k012]
    split_ifs with h
    · exact ⟨hk01.1, hk01.2, h⟩
    · have h2 : p 2 ≤ p k01 := by omega
      exact ⟨h2.trans hk01.1, h2.trans hk01.2, le_rfl⟩
  have hk0123 :
      p k0123 ≤ p 0 ∧ p k0123 ≤ p 1 ∧
        p k0123 ≤ p 2 ∧ p k0123 ≤ p 3 := by
    dsimp [k0123]
    split_ifs with h
    · exact ⟨hk012.1, hk012.2.1, hk012.2.2, h⟩
    · have h3 : p 3 ≤ p k012 := by omega
      exact ⟨h3.trans hk012.1, h3.trans hk012.2.1,
        h3.trans hk012.2.2, le_rfl⟩
  have hk :
      p k ≤ p 0 ∧ p k ≤ p 1 ∧ p k ≤ p 2 ∧
        p k ≤ p 3 ∧ p k ≤ p 4 := by
    dsimp [k]
    split_ifs with h
    · exact ⟨hk0123.1, hk0123.2.1, hk0123.2.2.1,
        hk0123.2.2.2, h⟩
    · have h4 : p 4 ≤ p k0123 := by omega
      exact ⟨h4.trans hk0123.1, h4.trans hk0123.2.1,
        h4.trans hk0123.2.2.1, h4.trans hk0123.2.2.2, le_rfl⟩
  have hmin (i : Fin 5) : p k ≤ p i := by
    fin_cases i
    · exact hk.1
    · exact hk.2.1
    · exact hk.2.2.1
    · exact hk.2.2.2.1
    · exact hk.2.2.2.2

  obtain ⟨e, he0, hrot, hs⟩ := c5_rotation_data k

  have hsInj : Function.Injective c5Second := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [c5Second]

  have eback (i : Fin 5) : e (back i) = back (e i) := by
    apply hsInj
    rw [← hs (back i), hsback i, hsback (e i)]

  let q : Fin 5 → Fin C.walk.length := fun i => p (e i)
  have qinj : Function.Injective q := by
    intro i j h
    exact e.injective (pinj h)
  have qmin (i : Fin 5) : q 0 ≤ q i := by
    change p (e 0) ≤ p (e i)
    rw [he0]
    exact hmin (e i)
  have q0lt (i : Fin 5) (hi : i ≠ 0) : q 0 < q i :=
    lt_of_le_of_ne (qmin i) (qinj.ne (Ne.symm hi))
  have hzq (i : Fin 5) : C.vertexAt (q i) = z (e i) :=
    hp (e i)

  have hPair' (i : Fin 5) :
      P (e i) = {z (e i), z (e (back i))} := by
    rw [hPair (e i), eback i]
  have hSet (i : Fin 5) :
      ({C.vertexAt (q i), C.vertexAt (q (back i))} : Set V) =
        P (e i) := by
    rw [hzq i, hzq (back i)]
    exact (hPair' i).symm

  have hAlt' (i j : Fin 5) (hij : i ≠ j) :
      (C.Alternates
          ({C.vertexAt (q i), C.vertexAt (q (back i))} : Set V)
          ({C.vertexAt (q j), C.vertexAt (q (back j))} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i) := by
    rw [hSet i, hSet j]
    change
      (C.Alternates ({x (e i), y (e i)} : Set V)
          ({x (e j), y (e j)} : Set V) ↔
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
        exact Or.inl ((hrot i).symm.trans (congrArg e h))
      · apply (hAlt (e i) (e j) hij').2
        exact Or.inr ((hrot j).symm.trans (congrArg e h))

  have A01 :
      C.Alternates {C.vertexAt (q 0), C.vertexAt (q 3)}
        {C.vertexAt (q 1), C.vertexAt (q 4)} := by
    simpa [back] using (hAlt' 0 1 (by decide)).2 (by decide)
  have A12 :
      C.Alternates {C.vertexAt (q 1), C.vertexAt (q 4)}
        {C.vertexAt (q 2), C.vertexAt (q 0)} := by
    simpa [back] using (hAlt' 1 2 (by decide)).2 (by decide)
  have A23 :
      C.Alternates {C.vertexAt (q 2), C.vertexAt (q 0)}
        {C.vertexAt (q 3), C.vertexAt (q 1)} := by
    simpa [back] using (hAlt' 2 3 (by decide)).2 (by decide)
  have A34 :
      C.Alternates {C.vertexAt (q 3), C.vertexAt (q 1)}
        {C.vertexAt (q 4), C.vertexAt (q 2)} := by
    simpa [back] using (hAlt' 3 4 (by decide)).2 (by decide)
  have A40 :
      C.Alternates {C.vertexAt (q 4), C.vertexAt (q 2)}
        {C.vertexAt (q 0), C.vertexAt (q 3)} := by
    simpa [back] using (hAlt' 4 0 (by decide)).2 (by decide)

  have q01 := q0lt 1 (by decide)
  have q02 := q0lt 2 (by decide)
  have q03 := q0lt 3 (by decide)
  have q04 := q0lt 4 (by decide)

  /- Alternation forces one of the two orientations of the pentagon. -/
  have horder :
      (q 0 < q 1 ∧ q 1 < q 2 ∧ q 2 < q 3 ∧ q 3 < q 4) ∨
      (q 0 < q 4 ∧ q 4 < q 3 ∧ q 3 < q 2 ∧ q 2 < q 1) := by
    by_cases h14 : q 1 < q 4
    · have c01 := (C.alternates_pairs_iff
        (q 0) (q 3) (q 1) (q 4) q03 h14).1 A01
      have o01 : q 0 < q 1 ∧ q 1 < q 3 ∧ q 3 < q 4 := by
        rcases c01 with h | h
        · exact h
        · omega

      have A12' := A12
      rw [Set.pair_comm (C.vertexAt (q 2)) (C.vertexAt (q 0))] at A12'
      have c12 := (C.alternates_pairs_iff
        (q 1) (q 4) (q 0) (q 2) h14 q02).1 A12'
      have o12 : q 0 < q 1 ∧ q 1 < q 2 ∧ q 2 < q 4 := by
        rcases c12 with h | h
        · omega
        · exact h

      have A23' := A23
      rw [Set.pair_comm (C.vertexAt (q 2)) (C.vertexAt (q 0)),
        Set.pair_comm (C.vertexAt (q 3)) (C.vertexAt (q 1))] at A23'
      have c23 := (C.alternates_pairs_iff
        (q 0) (q 2) (q 1) (q 3) q02 o01.2.1).1 A23'
      have o23 : q 0 < q 1 ∧ q 1 < q 2 ∧ q 2 < q 3 := by
        rcases c23 with h | h
        · exact h
        · omega
      exact Or.inl ⟨o23.1, o23.2.1, o23.2.2, o01.2.2⟩

    · have h41 : q 4 < q 1 := by
        have hne : q 4 ≠ q 1 := qinj.ne (by decide)
        exact lt_of_le_of_ne (le_of_not_gt h14) hne

      have A01' := A01
      rw [Set.pair_comm (C.vertexAt (q 1)) (C.vertexAt (q 4))] at A01'
      have c01 := (C.alternates_pairs_iff
        (q 0) (q 3) (q 4) (q 1) q03 h41).1 A01'
      have o01 : q 0 < q 4 ∧ q 4 < q 3 ∧ q 3 < q 1 := by
        rcases c01 with h | h
        · exact h
        · omega

      by_cases h42 : q 4 < q 2
      · have c40 := (C.alternates_pairs_iff
          (q 4) (q 2) (q 0) (q 3) h42 q03).1 A40
        have o40 : q 0 < q 4 ∧ q 4 < q 3 ∧ q 3 < q 2 := by
          rcases c40 with h | h
          · omega
          · exact h

        have c34 := (C.alternates_pairs_iff
          (q 3) (q 1) (q 4) (q 2) o01.2.2 h42).1 A34
        have o34 : q 4 < q 3 ∧ q 3 < q 2 ∧ q 2 < q 1 := by
          rcases c34 with h | h
          · omega
          · exact h
        exact Or.inr ⟨o40.1, o34.1, o34.2.1, o34.2.2⟩

      · have h24 : q 2 < q 4 := by
          have hne : q 2 ≠ q 4 := qinj.ne (by decide)
          exact lt_of_le_of_ne (le_of_not_gt h42) hne
        have A40' := A40
        rw [Set.pair_comm (C.vertexAt (q 4)) (C.vertexAt (q 2))] at A40'
        rcases (C.alternates_pairs_iff
          (q 2) (q 4) (q 0) (q 3) h24 q03).1 A40' with h | h <;>
          omega

  let B' : Fin 5 ↪ C.Bridge := e.trans B
  have hself (i : Fin 5) :
      C.vertexAt (q i) ∈ (B' i).attachments := by
    change C.vertexAt (p (e i)) ∈ (B (e i)).attachments
    rw [hp (e i)]
    exact hPsub (e i) (hzL (e i))

  have hback (i : Fin 5) :
      C.vertexAt (q (back i)) ∈ (B' i).attachments := by
    change C.vertexAt (p (e (back i))) ∈ (B (e i)).attachments
    rw [hp (e (back i)), eback i]
    exact hPsub (e i) (hzBack (e i))

  rcases horder with h | h
  · rcases h with ⟨h01, h12, h23, h34⟩
    let w : Fin 5 → Fin C.walk.length := ![q 0, q 1, q 2, q 3, q 4]
    have hw : StrictMono w := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      fin_cases i <;> assumption
    let f : Fin 5 ↪o Fin C.walk.length := OrderEmbedding.ofStrictMono w hw
    let d : Fin 5 ↪ Fin 5 := ⟨![2, 0, 3, 1, 4], by decide⟩
    apply C.hasTopologicalMinor_K5_of_five_bridges f (d.trans B')
    · exact ⟨by simpa [f, w, d, back, c5StepTwoEmbedding] using hback 2,
        by simpa [f, w, d, c5StepTwoEmbedding] using hself 2⟩
    · exact ⟨by simpa [f, w, d, c5StepTwoEmbedding] using hself 0,
        by simpa [f, w, d, back, c5StepTwoEmbedding] using hback 0⟩
    · exact ⟨by simpa [f, w, d, back, c5StepTwoEmbedding] using hback 3,
        by simpa [f, w, d, c5StepTwoEmbedding] using hself 3⟩
    · exact ⟨by simpa [f, w, d, c5StepTwoEmbedding] using hself 1,
        by simpa [f, w, d, back, c5StepTwoEmbedding] using hback 1⟩
    · exact ⟨by simpa [f, w, d, back, c5StepTwoEmbedding] using hback 4,
        by simpa [f, w, d, c5StepTwoEmbedding] using hself 4⟩

  · rcases h with ⟨h04, h43, h32, h21⟩
    let w : Fin 5 → Fin C.walk.length := ![q 0, q 4, q 3, q 2, q 1]
    have hw : StrictMono w := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      fin_cases i <;> assumption
    let f : Fin 5 ↪o Fin C.walk.length := OrderEmbedding.ofStrictMono w hw
    let d : Fin 5 ↪ Fin 5 := c5StepTwoEmbedding
    apply C.hasTopologicalMinor_K5_of_five_bridges f (d.trans B')
    · exact ⟨by simpa [f, w, d, c5StepTwoEmbedding] using hself 0,
        by simpa [f, w, d, back, c5StepTwoEmbedding] using hback 0⟩
    · exact ⟨by simpa [f, w, d, back, c5StepTwoEmbedding] using hback 2,
        by simpa [f, w, d, c5StepTwoEmbedding] using hself 2⟩
    · exact ⟨by simpa [f, w, d, c5StepTwoEmbedding] using hself 4,
        by simpa [f, w, d, back, c5StepTwoEmbedding] using hback 4⟩
    · exact ⟨by simpa [f, w, d, back, c5StepTwoEmbedding] using hback 1,
        by simpa [f, w, d, c5StepTwoEmbedding] using hself 1⟩
    · exact ⟨by simpa [f, w, d, c5StepTwoEmbedding] using hself 3,
        by simpa [f, w, d, back, c5StepTwoEmbedding] using hback 3⟩

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle

universe u

open _root_.SimpleGraph
open TopologicalMinor

variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-!
## Short odd conflict cycles

The five-cycle case splits according to the overlaps among its attachment pairs.
-/

/-- A simple odd conflict cycle has length `3`, `5`, or at least `7`. -/
theorem odd_conflict_cycle_length_cases
    (D : Cycle C.conflictGraph)
    (hodd : D.walk.length % 2 = 1) :
    D.walk.length = 3 ∨ D.walk.length = 5 ∨ 7 ≤ D.walk.length := by
  have h3 : 3 ≤ D.walk.length := D.isCycle.three_le_length
  omega

/-- Reindex a conflict cycle of length three by `Fin 3`. -/
noncomputable def conflictTriangleEmbedding
    (D : Cycle C.conflictGraph)
    (hlen : D.walk.length = 3) :
    Fin 3 ↪ C.Bridge := by
  let e : Fin 3 ↪ Fin D.walk.length :=
    { toFun := fun i =>
        ⟨i.val, by simp [hlen]⟩
      inj' := by
        intro i j h
        apply Fin.ext
        exact congrArg
          (fun z : Fin D.walk.length => z.val) h }
  exact e.trans D.vertexAt

/-- The reindexed vertices of a chordless length-three conflict cycle
conflict pairwise. -/
theorem conflictTriangleEmbedding_pairwise_conflicts
    (D : Cycle C.conflictGraph)
    (hD : D.walk.IsChordless)
    (hlen : D.walk.length = 3) :
    ∀ i j : Fin 3, i ≠ j →
      (C.conflictTriangleEmbedding D hlen i).Conflicts
        (C.conflictTriangleEmbedding D hlen j) := by
  classical
  let e : Fin 3 ↪ Fin D.walk.length :=
    { toFun := fun i =>
        ⟨i.val, by simp [hlen] ⟩
      inj' := by
        intro i j h
        apply Fin.ext
        exact congrArg
          (fun z : Fin D.walk.length => z.val) h }
  have hB :
      C.conflictTriangleEmbedding D hlen =
        e.trans D.vertexAt := rfl
  intro i j hij
  have hadj :
      C.conflictGraph.Adj
        (D.vertexAt (e i))
        (D.vertexAt (e j)) := by
    rw [D.adj_vertexAt_iff_of_isChordless hD]
    fin_cases i <;> fin_cases j <;>
      simp_all [e]
  have hconf :=
    ((C.conflictGraph_adj
      (D.vertexAt (e i))
      (D.vertexAt (e j))).mp hadj).2
  simpa [hB, e] using hconf

/-- Every chordless conflict cycle of length three already contains
a subdivision of `K₅` or `K₃,₃`. -/
theorem hasTopologicalMinor_K5_or_K33_of_chordless_conflict_C3
    (D : Cycle C.conflictGraph)
    (hD : D.walk.IsChordless)
    (hlen : D.walk.length = 3) :
    HasTopologicalMinor G K5 ∨ HasTopologicalMinor G K33 := by
  exact
    C.hasTopologicalMinor_K5_or_K33_of_conflict_triangle
      (C.conflictTriangleEmbedding D hlen)
      (C.conflictTriangleEmbedding_pairwise_conflicts D hD hlen)

/-- If all five selected endpoint pairs of an exact `C₅` family are
pairwise disjoint, then all ten selected endpoints are distinct. -/
@[deprecated_arg B _B (since := "2026-12-07")]
theorem exact_C5_endpoint_separation_of_pairwise_disjoint
    (_B : Fin 5 ↪ C.Bridge)
    (x y : Fin 5 → V)
    (hdisj : ∀ i j, i ≠ j →
      Disjoint
        ({x i, y i} : Set V)
        ({x j, y j} : Set V)) :
    ∀ i j, i ≠ j →
      x i ≠ x j ∧
      x i ≠ y j ∧
      y i ≠ x j ∧
      y i ≠ y j := by
  intro i j hij
  have hd :=
    Set.disjoint_left.mp (hdisj i j hij)
  constructor
  · intro h
    exact hd
      (show x i ∈ ({x i, y i} : Set V) by simp)
      (show x i ∈ ({x j, y j} : Set V) by simp [h])
  constructor
  · intro h
    exact hd
      (show x i ∈ ({x i, y i} : Set V) by simp)
      (show x i ∈ ({x j, y j} : Set V) by simp [h])
  constructor
  · intro h
    exact hd
      (show y i ∈ ({x i, y i} : Set V) by simp)
      (show y i ∈ ({x j, y j} : Set V) by simp [h])
  · intro h
    exact hd
      (show y i ∈ ({x i, y i} : Set V) by simp)
      (show y i ∈ ({x j, y j} : Set V) by simp [h])

/-- The zero-overlap normal form of an exact `C₅` endpoint family
contains a subdivision of `K₃,₃`. -/
theorem hasTopologicalMinor_K33_of_exact_C5_no_overlap
    (B : Fin 5 ↪ C.Bridge)
    (x y : Fin 5 → V)
    (hx : ∀ i, x i ∈ (B i).attachments)
    (hy : ∀ i, y i ∈ (B i).attachments)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates
          ({x i, y i} : Set V)
          ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i))
    (hdisj : ∀ i j, i ≠ j →
      Disjoint
        ({x i, y i} : Set V)
        ({x j, y j} : Set V)) :
    HasTopologicalMinor G K33 := by
  exact
    C.hasTopologicalMinor_K33_of_five_endpoint_C5
      B x y hx hy
      (C.five_endpoint_pair_ne_of_C5 x y hAlt)
      (C.exact_C5_endpoint_separation_of_pairwise_disjoint
        B x y hdisj)
      hAlt

/-- Transport exact `C₅` alternation through a cyclic relabelling. -/
@[deprecated_arg B _B (since := "2026-12-07")]
theorem exact_C5_alternation_reindex
    (_B : Fin 5 ↪ C.Bridge)
    (x y : Fin 5 → V)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates
          ({x i, y i} : Set V)
          ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i))
    (e : Fin 5 ↪ Fin 5)
    (he : ∀ i,
      e (finRotate 5 i) =
        finRotate 5 (e i)) :
    ∀ i j, i ≠ j →
      (C.Alternates
          ({x (e i), y (e i)} : Set V)
          ({x (e j), y (e j)} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i) := by
  intro i j hij
  have hij' : e i ≠ e j :=
    e.injective.ne hij
  rw [hAlt (e i) (e j) hij']
  constructor
  · intro h
    rcases h with h | h
    · left
      apply e.injective
      rw [he i]
      exact h
    · right
      apply e.injective
      rw [he j]
      exact h
  · intro h
    rcases h with h | h
    · left
      rw [← he i, h]
    · right
      rw [← he j, h]

/-- Transport endpoint membership through a relabelling of the five bridges. -/
lemma exact_C5_reindex_left_mem
    (B : Fin 5 ↪ C.Bridge)
    (x : Fin 5 → V)
    (hx : ∀ i, x i ∈ (B i).attachments)
    (e : Fin 5 ↪ Fin 5) :
    ∀ i, x (e i) ∈ ((e.trans B) i).attachments := by
  intro i
  exact hx (e i)

/-- Transport the second endpoint membership through a relabelling. -/
lemma exact_C5_reindex_right_mem
    (B : Fin 5 ↪ C.Bridge)
    (y : Fin 5 → V)
    (hy : ∀ i, y i ∈ (B i).attachments)
    (e : Fin 5 ↪ Fin 5) :
    ∀ i, y (e i) ∈ ((e.trans B) i).attachments := by
  intro i
  exact hy (e i)

/-- In the zero-overlap normal form produced after cyclic relabelling,
the relabelled endpoint family gives `K₃,₃`. -/
theorem hasTopologicalMinor_K33_of_reindexed_exact_C5_no_overlap
    (B : Fin 5 ↪ C.Bridge)
    (x y : Fin 5 → V)
    (hx : ∀ i, x i ∈ (B i).attachments)
    (hy : ∀ i, y i ∈ (B i).attachments)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates
          ({x i, y i} : Set V)
          ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i))
    (e : Fin 5 ↪ Fin 5)
    (he : ∀ i,
      e (finRotate 5 i) =
        finRotate 5 (e i))
    (hdisj : ∀ i j, i ≠ j →
      Disjoint
        ({x (e i), y (e i)} : Set V)
        ({x (e j), y (e j)} : Set V)) :
    HasTopologicalMinor G K33 := by
  exact
    C.hasTopologicalMinor_K33_of_exact_C5_no_overlap
      (e.trans B)
      (fun i => x (e i))
      (fun i => y (e i))
      (C.exact_C5_reindex_left_mem B x hx e)
      (C.exact_C5_reindex_right_mem B y hy e)
      (C.exact_C5_alternation_reindex B x y hAlt e he)
      hdisj

/-- A genuine overlap of two selected endpoint pairs has a common endpoint. -/
lemma exists_common_endpoint_of_not_disjoint_pair
    {a b c d : V}
    (h :
      ¬ Disjoint
        ({a, b} : Set V)
        ({c, d} : Set V)) :
    a = c ∨ a = d ∨ b = c ∨ b = d := by
  by_contra hn
  push Not at hn
  apply h
  apply Set.disjoint_left.mpr
  intro z hz₁ hz₂
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz₁ hz₂
  rcases hz₁ with rfl | rfl <;>
    rcases hz₂ with rfl | rfl <;>
    aesop

/-- A genuine overlap of two different exact `C₅` endpoint pairs consists
of exactly one common endpoint. -/
theorem exact_C5_single_overlap
    (x y : Fin 5 → V)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates
          ({x i, y i} : Set V)
          ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i))
    {i j : Fin 5}
    (hij : i ≠ j)
    (hov :
      ¬ Disjoint
        ({x i, y i} : Set V)
        ({x j, y j} : Set V)) :
    (x i = x j ∧ y i ≠ y j) ∨
    (x i = y j ∧ y i ≠ x j) ∨
    (y i = x j ∧ x i ≠ y j) ∨
    (y i = y j ∧ x i ≠ x j) := by
  rcases exists_common_endpoint_of_not_disjoint_pair hov with
      hxx | hxy | hyx | hyy
  · exact Or.inl
      ⟨hxx,
        C.second_endpoint_ne_of_common_first_C5
          x y hAlt hij hxx⟩
  · exact Or.inr
      (Or.inl
        ⟨hxy,
          C.second_endpoint_ne_of_crossed_common_C5
            x y hAlt hij hxy⟩)
  · have hyx' : x j = y i := hyx.symm
    have hne :
        y j ≠ x i :=
      C.second_endpoint_ne_of_crossed_common_C5
        x y hAlt hij.symm hyx'
    exact Or.inr
      (Or.inr
        (Or.inl ⟨hyx, hne.symm⟩))
  · have hne :
        x i ≠ x j := by
      intro hxx
      exact
        C.no_double_endpoint_overlap_of_C5
          x y hAlt hij
          (Or.inl ⟨hxx, hyy⟩)
    exact Or.inr
      (Or.inr
        (Or.inr ⟨hyy, hne⟩))

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle

universe u

open _root_.SimpleGraph
open TopologicalMinor

variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-!
## Canonical orientation of the single-overlap `C₅`

In the one-overlap normal form, pairs `0` and `2` are the unique
overlapping pair.  Their common endpoint can occur in four orientations.
We orient these two pairs so that the common endpoint is always the first
endpoint of both pairs.  The underlying two-element endpoint sets are
unchanged, so exact `C₅` alternation is preserved.
-/

/-- Swapping the two selected endpoints of any individual pair does not
change the corresponding two-element set. -/
lemma pair_set_swap (a b : V) :
    ({b, a} : Set V) = {a, b} := Set.pair_comm _ _

/-- If two exact-`C₅` pairs `0` and `2` overlap, their endpoints can be
oriented so that the shared endpoint is the first endpoint of both pairs.

The reoriented family has exactly the same endpoint set for every bridge,
and hence preserves all attachment and alternation information. -/
theorem exists_oriented_C5_overlap_02
    (B : Fin 5 ↪ C.Bridge)
    (x y : Fin 5 → V)
    (hx : ∀ i, x i ∈ (B i).attachments)
    (hy : ∀ i, y i ∈ (B i).attachments)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates
          ({x i, y i} : Set V)
          ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i))
    (hov02 :
      ¬ Disjoint
        ({x 0, y 0} : Set V)
        ({x 2, y 2} : Set V)) :
    ∃ x' y' : Fin 5 → V,
      (∀ i, ({x' i, y' i} : Set V) = {x i, y i}) ∧
      (∀ i, x' i ∈ (B i).attachments) ∧
      (∀ i, y' i ∈ (B i).attachments) ∧
      x' 0 = x' 2 ∧
      y' 0 ≠ y' 2 ∧
      (∀ i j, i ≠ j →
        (C.Alternates
            ({x' i, y' i} : Set V)
            ({x' j, y' j} : Set V) ↔
          finRotate 5 i = j ∨ finRotate 5 j = i)) := by
  classical
  rcases C.exact_C5_single_overlap x y hAlt
      (show (0 : Fin 5) ≠ 2 by decide) hov02 with
    hxx | hxy | hyx | hyy

  · /- `x 0 = x 2`: already in canonical orientation. -/
    refine ⟨x, y, ?_, hx, hy, hxx.1, hxx.2, hAlt⟩
    intro i
    rfl

  · /- `x 0 = y 2`: swap pair `2`. -/
    let x' : Fin 5 → V := ![x 0, x 1, y 2, x 3, x 4]
    let y' : Fin 5 → V := ![y 0, y 1, x 2, y 3, y 4]

    have hset : ∀ i, ({x' i, y' i} : Set V) = {x i, y i} := by
      intro i
      fin_cases i
      · rfl
      · rfl
      · exact Set.pair_comm _ _
      · rfl
      · rfl

    have hx' : ∀ i, x' i ∈ (B i).attachments := by
      intro i
      fin_cases i
      · exact hx 0
      · exact hx 1
      · exact hy 2
      · exact hx 3
      · exact hx 4

    have hy' : ∀ i, y' i ∈ (B i).attachments := by
      intro i
      fin_cases i
      · exact hy 0
      · exact hy 1
      · exact hx 2
      · exact hy 3
      · exact hy 4

    have hcommon : x' 0 = x' 2 := by
      simpa [x'] using hxy.1

    have hremain : y' 0 ≠ y' 2 := by
      simpa [y'] using hxy.2

    have hAlt' :
        ∀ i j, i ≠ j →
          (C.Alternates
              ({x' i, y' i} : Set V)
              ({x' j, y' j} : Set V) ↔
            finRotate 5 i = j ∨ finRotate 5 j = i) := by
      intro i j hij
      rw [hset i, hset j]
      exact hAlt i j hij

    exact ⟨x', y', hset, hx', hy', hcommon, hremain, hAlt'⟩

  · /- `y 0 = x 2`: swap pair `0`. -/
    let x' : Fin 5 → V := ![y 0, x 1, x 2, x 3, x 4]
    let y' : Fin 5 → V := ![x 0, y 1, y 2, y 3, y 4]

    have hset : ∀ i, ({x' i, y' i} : Set V) = {x i, y i} := by
      intro i
      fin_cases i
      · exact Set.pair_comm _ _
      · rfl
      · rfl
      · rfl
      · rfl

    have hx' : ∀ i, x' i ∈ (B i).attachments := by
      intro i
      fin_cases i
      · exact hy 0
      · exact hx 1
      · exact hx 2
      · exact hx 3
      · exact hx 4

    have hy' : ∀ i, y' i ∈ (B i).attachments := by
      intro i
      fin_cases i
      · exact hx 0
      · exact hy 1
      · exact hy 2
      · exact hy 3
      · exact hy 4

    have hcommon : x' 0 = x' 2 := by
      simpa [x'] using hyx.1

    have hremain : y' 0 ≠ y' 2 := by
      simpa [y'] using hyx.2

    have hAlt' :
        ∀ i j, i ≠ j →
          (C.Alternates
              ({x' i, y' i} : Set V)
              ({x' j, y' j} : Set V) ↔
            finRotate 5 i = j ∨ finRotate 5 j = i) := by
      intro i j hij
      rw [hset i, hset j]
      exact hAlt i j hij

    exact ⟨x', y', hset, hx', hy', hcommon, hremain, hAlt'⟩

  · /- `y 0 = y 2`: swap both pairs `0` and `2`. -/
    let x' : Fin 5 → V := ![y 0, x 1, y 2, x 3, x 4]
    let y' : Fin 5 → V := ![x 0, y 1, x 2, y 3, y 4]

    have hset : ∀ i, ({x' i, y' i} : Set V) = {x i, y i} := by
      intro i
      fin_cases i
      · exact Set.pair_comm _ _
      · rfl
      · exact Set.pair_comm _ _
      · rfl
      · rfl

    have hx' : ∀ i, x' i ∈ (B i).attachments := by
      intro i
      fin_cases i
      · exact hy 0
      · exact hx 1
      · exact hy 2
      · exact hx 3
      · exact hx 4

    have hy' : ∀ i, y' i ∈ (B i).attachments := by
      intro i
      fin_cases i
      · exact hx 0
      · exact hy 1
      · exact hx 2
      · exact hy 3
      · exact hy 4

    have hcommon : x' 0 = x' 2 := by
      simpa [x'] using hyy.1

    have hremain : y' 0 ≠ y' 2 := by
      simpa [y'] using hyy.2

    have hAlt' :
        ∀ i j, i ≠ j →
          (C.Alternates
              ({x' i, y' i} : Set V)
              ({x' j, y' j} : Set V) ↔
            finRotate 5 i = j ∨ finRotate 5 j = i) := by
      intro i j hij
      rw [hset i, hset j]
      exact hAlt i j hij

    exact ⟨x', y', hset, hx', hy', hcommon, hremain, hAlt'⟩

/-- In the canonical one-overlap pattern, every pair other than `0` and `2`
is disjoint.

The four hypotheses are precisely the four absent distance-two overlaps:
`1--3`, `2--4`, `3--0`, and `4--1`. Consecutive pairs are disjoint by
exact `C₅` alternation. -/
theorem exact_C5_disjoint_except_02
    (B : Fin 5 ↪ C.Bridge)
    (x y : Fin 5 → V)
    (hx : ∀ i, x i ∈ (B i).attachments)
    (hy : ∀ i, y i ∈ (B i).attachments)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates
          ({x i, y i} : Set V)
          ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i))
    (h13 :
      Disjoint
        ({x 1, y 1} : Set V)
        ({x 3, y 3} : Set V))
    (h24 :
      Disjoint
        ({x 2, y 2} : Set V)
        ({x 4, y 4} : Set V))
    (h30 :
      Disjoint
        ({x 3, y 3} : Set V)
        ({x 0, y 0} : Set V))
    (h41 :
      Disjoint
        ({x 4, y 4} : Set V)
        ({x 1, y 1} : Set V)) :
    ∀ i j : Fin 5, i ≠ j →
      ¬ ((i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0)) →
      Disjoint
        ({x i, y i} : Set V)
        ({x j, y j} : Set V) := by
  intro i j hij hnot02

  have hconsecutive :
      ∀ {i j : Fin 5},
        i ≠ j →
        (finRotate 5 i = j ∨ finRotate 5 j = i) →
        Disjoint
          ({x i, y i} : Set V)
          ({x j, y j} : Set V) := by
    intro i j hij hc
    exact
      C.consecutive_endpoint_pairs_disjoint_of_C5
        B x y hx hy hAlt i j hij hc

  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact hconsecutive (by decide) (by decide)
  · exact (hnot02 (Or.inl ⟨rfl, rfl⟩)).elim
  · exact h30.symm
  · exact hconsecutive (by decide) (by decide)

  · exact hconsecutive (by decide) (by decide)
  · exact (hij rfl).elim
  · exact hconsecutive (by decide) (by decide)
  · exact h13
  · exact h41.symm

  · exact (hnot02 (Or.inr ⟨rfl, rfl⟩)).elim
  · exact hconsecutive (by decide) (by decide)
  · exact (hij rfl).elim
  · exact hconsecutive (by decide) (by decide)
  · exact h24

  · exact h30
  · exact h13.symm
  · exact hconsecutive (by decide) (by decide)
  · exact (hij rfl).elim
  · exact hconsecutive (by decide) (by decide)

  · exact hconsecutive (by decide) (by decide)
  · exact h41
  · exact h24.symm
  · exact hconsecutive (by decide) (by decide)
  · exact (hij rfl).elim

/-- In the canonical one-overlap pattern, every endpoint outside the
`0--2` common point is distinct from every endpoint belonging to another
pair.

This is the key nine-vertex distinctness fact used by the next cyclic-order
extraction. -/
theorem exact_C5_endpoint_ne_except_02
    (B : Fin 5 ↪ C.Bridge)
    (x y : Fin 5 → V)
    (hx : ∀ i, x i ∈ (B i).attachments)
    (hy : ∀ i, y i ∈ (B i).attachments)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates
          ({x i, y i} : Set V)
          ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i))
    (h13 :
      Disjoint
        ({x 1, y 1} : Set V)
        ({x 3, y 3} : Set V))
    (h24 :
      Disjoint
        ({x 2, y 2} : Set V)
        ({x 4, y 4} : Set V))
    (h30 :
      Disjoint
        ({x 3, y 3} : Set V)
        ({x 0, y 0} : Set V))
    (h41 :
      Disjoint
        ({x 4, y 4} : Set V)
        ({x 1, y 1} : Set V)) :
    ∀ i j : Fin 5, i ≠ j →
      ¬ ((i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0)) →
      x i ≠ x j ∧
      x i ≠ y j ∧
      y i ≠ x j ∧
      y i ≠ y j := by
  intro i j hij hnot
  have hd :=
    C.exact_C5_disjoint_except_02
      B x y hx hy hAlt h13 h24 h30 h41
      i j hij hnot
  have hdl := Set.disjoint_left.mp hd
  constructor
  · intro h
    exact
      (hdl (a := x i)
        (show x i ∈ ({x i, y i} : Set V) by simp))
        (show x i ∈ ({x j, y j} : Set V) by simp [h])
  constructor
  · intro h
    exact
      (hdl (a := x i)
        (show x i ∈ ({x i, y i} : Set V) by simp))
        (show x i ∈ ({x j, y j} : Set V) by simp [h])
  constructor
  · intro h
    exact
      (hdl (a := y i)
        (show y i ∈ ({x i, y i} : Set V) by simp))
        (show y i ∈ ({x j, y j} : Set V) by simp [h])
  · intro h
    exact
      (hdl (a := y i)
        (show y i ∈ ({x i, y i} : Set V) by simp))
        (show y i ∈ ({x j, y j} : Set V) by simp [h])

/-- After orienting the unique `0--2` overlap, the nine vertices
consisting of the common endpoint and the eight remaining endpoints are
pairwise distinct. -/
theorem exact_C5_single_overlap_nine_vertices_distinct
    (B : Fin 5 ↪ C.Bridge)
    (x y : Fin 5 → V)
    (hx : ∀ i, x i ∈ (B i).attachments)
    (hy : ∀ i, y i ∈ (B i).attachments)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates
          ({x i, y i} : Set V)
          ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i))
    (h02 : x 0 = x 2)
    (h02rest : y 0 ≠ y 2)
    (h13 :
      Disjoint
        ({x 1, y 1} : Set V)
        ({x 3, y 3} : Set V))
    (h24 :
      Disjoint
        ({x 2, y 2} : Set V)
        ({x 4, y 4} : Set V))
    (h30 :
      Disjoint
        ({x 3, y 3} : Set V)
        ({x 0, y 0} : Set V))
    (h41 :
      Disjoint
        ({x 4, y 4} : Set V)
        ({x 1, y 1} : Set V)) :
    Function.Injective
      (![x 0, x 1, x 4, y 0, x 3, y 4, y 2, y 3, y 1] :
        Fin 9 → V) := by
  classical

  let P : Fin 5 → Finset V := fun i => {x i, y i}

  have hp : ∀ i, x i ≠ y i :=
    C.five_endpoint_pair_ne_of_C5 x y hAlt

  have hcardP (i : Fin 5) : (P i).card = 2 := by
    simp [P, hp i]

  /- Transfer disjointness from sets to finsets. -/
  have hd (i j : Fin 5)
      (hij : i ≠ j)
      (hnot :
        ¬ ((i = 0 ∧ j = 2) ∨
          (i = 2 ∧ j = 0))) :
      Disjoint (P i) (P j) := by
    simpa [P] using
      C.exact_C5_disjoint_except_02
        B x y hx hy hAlt h13 h24 h30 h41
        i j hij hnot

  /- The common point of pairs `0` and `2` leaves exactly three
  vertices in their union. -/
  have hx0y2 : x 0 ≠ y 2 := by
    intro h
    exact hp 2 (h02.symm.trans h)

  have hP02 :
      P 0 ∪ P 2 =
        ({x 0, y 0, y 2} : Finset V) := by
    ext z
    simp [P, h02, or_left_comm]

  have hcard02 : (P 0 ∪ P 2).card = 3 := by
    rw [hP02]
    simp [hp 0, hx0y2, h02rest]

  /- Add pair `1`. It is disjoint from both pairs `0` and `2`. -/
  let S1 : Finset V := (P 0 ∪ P 2) ∪ P 1

  have hd02_1 :
      Disjoint (P 0 ∪ P 2) (P 1) := Finset.disjoint_union_left.mpr
      ⟨hd 0 1 (by decide) (by decide),
       hd 2 1 (by decide) (by decide)⟩

  have hcardS1 : S1.card = 5 := by
    dsimp [S1]
    calc
      ((P 0 ∪ P 2) ∪ P 1).card =
          (P 0 ∪ P 2).card + (P 1).card := by
        simpa using
          Finset.card_disjUnion
            (P 0 ∪ P 2) (P 1) hd02_1
      _ = 5 := by
        rw [hcard02, hcardP 1]

  /- Add pair `3`. -/
  let S3 : Finset V := S1 ∪ P 3

  have hd02_3 :
      Disjoint (P 0 ∪ P 2) (P 3) := Finset.disjoint_union_left.mpr
      ⟨hd 0 3 (by decide) (by decide),
       hd 2 3 (by decide) (by decide)⟩

  have hdS1_3 :
      Disjoint S1 (P 3) := by
    dsimp [S1]
    exact Finset.disjoint_union_left.mpr
      ⟨hd02_3,
       hd 1 3 (by decide) (by decide)⟩

  have hcardS3 : S3.card = 7 := by
    dsimp [S3]
    calc
      (S1 ∪ P 3).card =
          S1.card + (P 3).card := by
        simpa using
          Finset.card_disjUnion S1 (P 3) hdS1_3
      _ = 7 := by
        rw [hcardS1, hcardP 3]

  /- Add pair `4`. -/
  let S4 : Finset V := S3 ∪ P 4

  have hd02_4 :
      Disjoint (P 0 ∪ P 2) (P 4) := Finset.disjoint_union_left.mpr
      ⟨hd 0 4 (by decide) (by decide),
       hd 2 4 (by decide) (by decide)⟩

  have hdS1_4 :
      Disjoint S1 (P 4) := by
    dsimp [S1]
    exact Finset.disjoint_union_left.mpr
      ⟨hd02_4,
       hd 1 4 (by decide) (by decide)⟩

  have hdS3_4 :
      Disjoint S3 (P 4) := by
    dsimp [S3]
    exact Finset.disjoint_union_left.mpr
      ⟨hdS1_4,
       hd 3 4 (by decide) (by decide)⟩

  have hcardS4 : S4.card = 9 := by
    dsimp [S4]
    calc
      (S3 ∪ P 4).card =
          S3.card + (P 4).card := by
        simpa using
          Finset.card_disjUnion S3 (P 4) hdS3_4
      _ = 9 := by
        rw [hcardS3, hcardP 4]

  /- Enumerate the nine vertices in the order required by the
  nine-point `C₅` obstruction. -/
  let a : Fin 9 → V :=
    ![x 0, x 1, x 4, y 0, x 3, y 4, y 2, y 3, y 1]

  have himem (i : Fin 9) {z : V} (h : a i = z) :
      z ∈ Finset.image a (Finset.univ : Finset (Fin 9)) :=
    Finset.mem_image.mpr
      ⟨i, Finset.mem_univ i, h⟩

  /- The image of the nine-point enumeration is exactly the
  nine-element union computed above. -/
  have himage :
      Finset.image a (Finset.univ : Finset (Fin 9)) = S4 := by
    ext z
    constructor

    · intro hz
      rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
      fin_cases i <;>
        simp [a, S4, S3, S1, P, h02]

    · intro hz
      change
        z ∈
          ((((P 0 ∪ P 2) ∪ P 1) ∪ P 3) ∪ P 4)
        at hz

      rcases Finset.mem_union.mp hz with hz | hz4

      · rcases Finset.mem_union.mp hz with hz | hz3

        · rcases Finset.mem_union.mp hz with hz | hz1

          · rcases Finset.mem_union.mp hz with hz0 | hz2

            · have hz0' :
                  z = x 0 ∨ z = y 0 := by
                simpa [P] using hz0
              rcases hz0' with rfl | rfl

              · exact
                  himem 0 (by simp [a])

              · exact
                  himem 3 (by simp [a])

            · have hz2' :
                  z = x 2 ∨ z = y 2 := by
                simpa [P] using hz2
              rcases hz2' with rfl | rfl

              · exact
                  himem 0 (by simpa [a] using h02)

              · exact
                  himem 6 (by simp [a])

          · have hz1' :
                z = x 1 ∨ z = y 1 := by
              simpa [P] using hz1
            rcases hz1' with rfl | rfl

            · exact
                himem 1 (by simp [a])

            · exact
                himem 8 (by simp [a])

        · have hz3' :
              z = x 3 ∨ z = y 3 := by
            simpa [P] using hz3
          rcases hz3' with rfl | rfl

          · exact
              himem 4 (by simp [a])

          · exact
              himem 7 (by simp [a])

      · have hz4' :
            z = x 4 ∨ z = y 4 := by
          simpa [P] using hz4
        rcases hz4' with rfl | rfl

        · exact
            himem 2 (by simp [a])

        · exact
            himem 5 (by simp [a])

  /- The image contains nine points, exactly the cardinality of `Fin 9`. -/
  have hcardImage :
      (Finset.image a
          (Finset.univ : Finset (Fin 9))).card =
        (Finset.univ : Finset (Fin 9)).card := by
    rw [himage, hcardS4]
    simp

  have hinj :
      Set.InjOn a
        (↑(Finset.univ : Finset (Fin 9)) : Set (Fin 9)) :=
    Finset.injOn_of_card_image_eq hcardImage

  intro i j hij
  exact
    hinj
      (Finset.mem_univ i)
      (Finset.mem_univ j)
      hij

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle

universe u
open _root_.SimpleGraph
open TopologicalMinor

variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- If pairs `0` and `2` share their left endpoint, and that endpoint is
leftmost among the five ordered pairs, exact `C₅` alternation forces one
of the two nine-point linear orders used by the single-overlap
`K₃,₃` constructions. -/
theorem five_pair_C5_order_of_shared_minimal
    (l r : Fin 5 → Fin C.walk.length)
    (hlr : ∀ i, l i < r i)
    (hshared : l 0 = l 2)
    (hmin : ∀ i, l 0 ≤ l i)
    (hsep : ∀ i j, i ≠ j →
      ¬ ((i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0)) →
      l i ≠ l j ∧ l i ≠ r j ∧
        r i ≠ l j ∧ r i ≠ r j)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates
          {C.vertexAt (l i), C.vertexAt (r i)}
          {C.vertexAt (l j), C.vertexAt (r j)} ↔
        finRotate 5 i = j ∨ finRotate 5 j = i)) :
    (l 0 < l 1 ∧ l 1 < l 4 ∧ l 4 < r 0 ∧
      r 0 < l 3 ∧ l 3 < r 4 ∧ r 4 < r 2 ∧
      r 2 < r 3 ∧ r 3 < r 1) ∨
    (l 0 < l 1 ∧ l 1 < l 3 ∧ l 3 < r 2 ∧
      r 2 < l 4 ∧ l 4 < r 3 ∧ r 3 < r 0 ∧
      r 0 < r 4 ∧ r 4 < r 1) := by
  classical

  have cross (i j : Fin 5) (hij : i ≠ j)
      (hc : finRotate 5 i = j ∨ finRotate 5 j = i) :
      (l i < l j ∧ l j < r i ∧ r i < r j) ∨
      (l j < l i ∧ l i < r j ∧ r j < r i) := by
    exact
      (C.alternates_pairs_iff
        (l i) (r i) (l j) (r j)
        (hlr i) (hlr j)).1
        ((hAlt i j hij).2 hc)

  have noncross (i j : Fin 5) (hij : i ≠ j)
      (hc : ¬ (finRotate 5 i = j ∨ finRotate 5 j = i)) :
      ¬ ((l i < l j ∧ l j < r i ∧ r i < r j) ∨
         (l j < l i ∧ l i < r j ∧ r j < r i)) := by
    intro h
    apply hc
    apply (hAlt i j hij).1
    exact
      (C.alternates_pairs_iff
        (l i) (r i) (l j) (r j)
        (hlr i) (hlr j)).2 h

  have c01 := cross 0 1 (by decide) (by decide)
  have c12 := cross 1 2 (by decide) (by decide)
  have c23 := cross 2 3 (by decide) (by decide)
  have c34 := cross 3 4 (by decide) (by decide)
  have c04 := cross 0 4 (by decide) (by decide)

  have nc03 := noncross 0 3 (by decide) (by decide)
  have nc13 := noncross 1 3 (by decide) (by decide)
  have nc14 := noncross 1 4 (by decide) (by decide)
  have nc24 := noncross 2 4 (by decide) (by decide)

  have hs03 := hsep 0 3 (by decide) (by decide)
  have hs13 := hsep 1 3 (by decide) (by decide)
  have hs14 := hsep 1 4 (by decide) (by decide)
  have hs24 := hsep 2 4 (by decide) (by decide)

  have c01' :
      l 0 < l 1 ∧ l 1 < r 0 ∧ r 0 < r 1 := by
    rcases c01 with h | h
    · exact h
    · have hm := hmin 1
      omega

  have c12' :
      l 2 < l 1 ∧ l 1 < r 2 ∧ r 2 < r 1 := by
    rcases c12 with h | h
    · have hm := hmin 1
      omega
    · exact h

  have c23' :
      l 2 < l 3 ∧ l 3 < r 2 ∧ r 2 < r 3 := by
    rcases c23 with h | h
    · exact h
    · have hm := hmin 3
      omega

  have c04' :
      l 0 < l 4 ∧ l 4 < r 0 ∧ r 0 < r 4 := by
    rcases c04 with h | h
    · exact h
    · have hm := hmin 4
      omega

  rcases c34 with c34 | c34

  · /- `l₃ < l₄ < r₃ < r₄`: this forces the reflected
     nine-point word. -/

    have hr2l4 : r 2 < l 4 := by
      by_contra h
      have hl4r2 : l 4 < r 2 := by
        have hne : r 2 ≠ l 4 := hs24.2.2.1
        omega
      exact nc24
        (Or.inl
          ⟨by omega, hl4r2, by omega⟩)

    have hr3r0 : r 3 < r 0 := by
      by_contra h
      have hr0r3 : r 0 < r 3 := by
        have hne : r 0 ≠ r 3 := hs03.2.2.2
        omega
      exact nc03
        (Or.inl
          ⟨by omega, by omega, hr0r3⟩)

    have hl1l3 : l 1 < l 3 := by
      by_contra h
      have hl3l1 : l 3 < l 1 := by
        have hne : l 1 ≠ l 3 := hs13.1
        omega
      exact nc13
        (Or.inr
          ⟨hl3l1, by omega, by omega⟩)

    have hr4r1 : r 4 < r 1 := by
      by_contra h
      have hr1r4 : r 1 < r 4 := by
        have hne : r 1 ≠ r 4 := hs14.2.2.2
        omega
      exact nc14
        (Or.inl
          ⟨by omega, by omega, hr1r4⟩)

    exact Or.inr
      ⟨c01'.1,
       hl1l3,
       c23'.2.1,
       hr2l4,
       c34.2.1,
       hr3r0,
       c04'.2.2,
       hr4r1⟩

  · /- `l₄ < l₃ < r₄ < r₃`: this forces the standard
     nine-point word. -/

    have hr0l3 : r 0 < l 3 := by
      by_contra h
      have hl3r0 : l 3 < r 0 := by
        have hne : r 0 ≠ l 3 := hs03.2.2.1
        omega
      exact nc03
        (Or.inl
          ⟨by omega, hl3r0, by omega⟩)

    have hr4r2 : r 4 < r 2 := by
      by_contra h
      have hr2r4 : r 2 < r 4 := by
        have hne : r 2 ≠ r 4 := hs24.2.2.2
        omega
      exact nc24
        (Or.inl
          ⟨by omega, by omega, hr2r4⟩)

    have hl1l4 : l 1 < l 4 := by
      by_contra h
      have hl4l1 : l 4 < l 1 := by
        have hne : l 1 ≠ l 4 := hs14.1
        omega
      exact nc14
        (Or.inr
          ⟨hl4l1, by omega, by omega⟩)

    have hr3r1 : r 3 < r 1 := by
      by_contra h
      have hr1r3 : r 1 < r 3 := by
        have hne : r 1 ≠ r 3 := hs13.2.2.2
        omega
      exact nc13
        (Or.inl
          ⟨by omega, by omega, hr1r3⟩)

    exact Or.inl
      ⟨c01'.1,
       hl1l4,
       c04'.2.1,
       hr0l3,
       c34.2.1,
       hr4r2,
       c23'.2.2,
       hr3r1⟩

/-- The shared-minimum single-overlap `C₅` configuration contains a
subdivision of `K₃,₃`.  The preceding order theorem reduces the geometry
to the two already constructed nine-point models. -/
theorem hasTopologicalMinor_K33_of_shared_minimal_C5
    (B : Fin 5 ↪ C.Bridge)
    (l r : Fin 5 → Fin C.walk.length)
    (hlr : ∀ i, l i < r i)
    (hshared : l 0 = l 2)
    (hmin : ∀ i, l 0 ≤ l i)
    (hsep : ∀ i j, i ≠ j →
      ¬ ((i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0)) →
      l i ≠ l j ∧ l i ≠ r j ∧
        r i ≠ l j ∧ r i ≠ r j)
    (hl : ∀ i, C.vertexAt (l i) ∈ (B i).attachments)
    (hr : ∀ i, C.vertexAt (r i) ∈ (B i).attachments)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates
          {C.vertexAt (l i), C.vertexAt (r i)}
          {C.vertexAt (l j), C.vertexAt (r j)} ↔
        finRotate 5 i = j ∨ finRotate 5 j = i)) :
    HasTopologicalMinor G K33 := by
  classical

  rcases
      C.five_pair_C5_order_of_shared_minimal
        l r hlr hshared hmin hsep hAlt with h | h

  · rcases h with
      ⟨h01, h14, h40, h03, h34, h42, h23, h31⟩

    let w : Fin 9 → Fin C.walk.length :=
      ![
        l 0,
        l 1,
        l 4,
        r 0,
        l 3,
        r 4,
        r 2,
        r 3,
        r 1
      ]

    have hw : StrictMono w := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      fin_cases i
      · exact h01
      · exact h14
      · exact h40
      · exact h03
      · exact h34
      · exact h42
      · exact h23
      · exact h31

    let f : Fin 9 ↪o Fin C.walk.length :=
      OrderEmbedding.ofStrictMono w hw

    apply
      C.hasTopologicalMinor_K33_of_nine_point_C5_overlap_02
        f B

    · exact
        ⟨by simpa [f, w] using hl 0,
         by simpa [f, w] using hr 0⟩

    · exact
        ⟨by simpa [f, w] using hl 1,
         by simpa [f, w] using hr 1⟩

    · exact
        ⟨by simpa [f, w] using hr 2,
         by simpa [f, w, hshared] using hl 2⟩

    · exact
        ⟨by simpa [f, w] using hl 3,
         by simpa [f, w] using hr 3⟩

    · exact
        ⟨by simpa [f, w] using hl 4,
         by simpa [f, w] using hr 4⟩

  · rcases h with
      ⟨h01, h13, h32, h24, h43, h30, h04, h41⟩

    let w : Fin 9 → Fin C.walk.length :=
      ![
        l 0,
        l 1,
        l 3,
        r 2,
        l 4,
        r 3,
        r 0,
        r 4,
        r 1
      ]

    have hw : StrictMono w := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      fin_cases i
      · exact h01
      · exact h13
      · exact h32
      · exact h24
      · exact h43
      · exact h30
      · exact h04
      · exact h41

    let f : Fin 9 ↪o Fin C.walk.length :=
      OrderEmbedding.ofStrictMono w hw

    apply
      C.hasTopologicalMinor_K33_of_alternate_nine_point_C5_overlap_02
        f B

    · exact
        ⟨by simpa [f, w] using hl 0,
         by simpa [f, w] using hr 0⟩

    · exact
        ⟨by simpa [f, w] using hl 1,
         by simpa [f, w] using hr 1⟩

    · exact
        ⟨by simpa [f, w] using hr 2,
         by simpa [f, w, hshared] using hl 2⟩

    · exact
        ⟨by simpa [f, w] using hl 3,
         by simpa [f, w] using hr 3⟩

    · exact
        ⟨by simpa [f, w] using hl 4,
         by simpa [f, w] using hr 4⟩

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle

universe u
open _root_.SimpleGraph
open TopologicalMinor

variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- If the common endpoint of pairs `0` and `2` is the first selected
cycle position, an exact single-overlap `C₅` family contains `K₃,₃`. -/
@[deprecated_arg h02rest _h02rest (since := "2026-12-07")]
theorem hasTopologicalMinor_K33_of_exact_C5_single_overlap_02_common_first
    (B : Fin 5 ↪ C.Bridge) (x y : Fin 5 → V)
    (hx : ∀ i, x i ∈ (B i).attachments)
    (hy : ∀ i, y i ∈ (B i).attachments)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates ({x i, y i} : Set V) ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i))
    (h02 : x 0 = x 2) (_h02rest : y 0 ≠ y 2)
    (h13 : Disjoint ({x 1, y 1} : Set V) ({x 3, y 3} : Set V))
    (h24 : Disjoint ({x 2, y 2} : Set V) ({x 4, y 4} : Set V))
    (h30 : Disjoint ({x 3, y 3} : Set V) ({x 0, y 0} : Set V))
    (h41 : Disjoint ({x 4, y 4} : Set V) ({x 1, y 1} : Set V))
    (u v : Fin 5 → Fin C.walk.length)
    (hu : ∀ i, C.vertexAt (u i) = x i)
    (hv : ∀ i, C.vertexAt (v i) = y i)
    (hfirst : ∀ i, u 0 ≤ u i ∧ u 0 ≤ v i) :
    HasTopologicalMinor G K33 := by
  classical

  have hpair := C.five_endpoint_pair_ne_of_C5 x y hAlt
  have huv_ne (i : Fin 5) : u i ≠ v i := by
    intro h
    exact hpair i ((hu i).symm.trans ((congrArg C.vertexAt h).trans (hv i)))

  have hu02 : u 0 = u 2 := by
    apply C.vertexAt.injective
    exact (hu 0).trans (h02.trans (hu 2).symm)

  have hu0v0 : u 0 < v 0 :=
    lt_of_le_of_ne (hfirst 0).2 (huv_ne 0)

  have hu2v2 : u 2 < v 2 := by
    have h : u 2 ≤ v 2 := by simpa [hu02] using (hfirst 2).2
    exact lt_of_le_of_ne h (huv_ne 2)

  let l : Fin 5 → Fin C.walk.length :=
    fun i => if u i < v i then u i else v i
  let r : Fin 5 → Fin C.walk.length :=
    fun i => if u i < v i then v i else u i

  have hlr (i : Fin 5) : l i < r i := by
    by_cases h : u i < v i
    · simp [l, r, h]
    · have h' : v i < u i := by
        have := huv_ne i
        omega
      simpa [l, r, h] using h'

  have hl (i : Fin 5) : C.vertexAt (l i) ∈ (B i).attachments := by
    by_cases h : u i < v i
    · simpa [l, h, hu i] using hx i
    · simpa [l, h, hv i] using hy i

  have hr (i : Fin 5) : C.vertexAt (r i) ∈ (B i).attachments := by
    by_cases h : u i < v i
    · simpa [r, h, hv i] using hy i
    · simpa [r, h, hu i] using hx i

  have hset (i : Fin 5) :
      ({C.vertexAt (l i), C.vertexAt (r i)} : Set V) =
        ({x i, y i} : Set V) := by
    by_cases h : u i < v i
    · simp [l, r, h, hu i, hv i]
    · ext z
      simp [l, r, h, hu i, hv i, or_comm]

  have hshared : l 0 = l 2 := by
    simpa [l, hu0v0, hu2v2] using hu02

  have hl0 : l 0 = u 0 := by
    simp [l, hu0v0]

  have hmin : ∀ i, l 0 ≤ l i := by
    intro i
    rw [hl0]
    by_cases h : u i < v i
    · simpa [l, h] using (hfirst i).1
    · simpa [l, h] using (hfirst i).2

  have hsepV :=
    C.exact_C5_endpoint_ne_except_02
      B x y hx hy hAlt h13 h24 h30 h41

  have pos_ne {p q : Fin C.walk.length} {a b : V}
      (hp : C.vertexAt p = a) (hq : C.vertexAt q = b)
      (hab : a ≠ b) : p ≠ q := by
    intro h
    apply hab
    exact hp.symm.trans ((congrArg C.vertexAt h).trans hq)

  have hsep :
      ∀ i j, i ≠ j →
        ¬ ((i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0)) →
        l i ≠ l j ∧ l i ≠ r j ∧ r i ≠ l j ∧ r i ≠ r j := by
    intro i j hij hnot
    obtain ⟨hxx, hxy, hyx, hyy⟩ := hsepV i j hij hnot
    have huu : u i ≠ u j := pos_ne (hu i) (hu j) hxx
    have huv : u i ≠ v j := pos_ne (hu i) (hv j) hxy
    have hvu : v i ≠ u j := pos_ne (hv i) (hu j) hyx
    have hvv : v i ≠ v j := pos_ne (hv i) (hv j) hyy
    by_cases hi : u i < v i <;> by_cases hj : u j < v j
    · simpa [l, r, hi, hj] using
        (show u i ≠ u j ∧ u i ≠ v j ∧ v i ≠ u j ∧ v i ≠ v j from
          ⟨huu, huv, hvu, hvv⟩)
    · simpa [l, r, hi, hj] using
        (show u i ≠ v j ∧ u i ≠ u j ∧ v i ≠ v j ∧ v i ≠ u j from
          ⟨huv, huu, hvv, hvu⟩)
    · simpa [l, r, hi, hj] using
        (show v i ≠ u j ∧ v i ≠ v j ∧ u i ≠ u j ∧ u i ≠ v j from
          ⟨hvu, hvv, huu, huv⟩)
    · simpa [l, r, hi, hj] using
        (show v i ≠ v j ∧ v i ≠ u j ∧ u i ≠ v j ∧ u i ≠ u j from
          ⟨hvv, hvu, huv, huu⟩)

  have hAlt' :
      ∀ i j, i ≠ j →
        (C.Alternates
            {C.vertexAt (l i), C.vertexAt (r i)}
            {C.vertexAt (l j), C.vertexAt (r j)} ↔
          finRotate 5 i = j ∨ finRotate 5 j = i) := by
    intro i j hij
    rw [hset i, hset j]
    exact hAlt i j hij

  exact C.hasTopologicalMinor_K33_of_shared_minimal_C5
    B l r hlr hshared hmin hsep hl hr hAlt'

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-!
## Cyclic gap arcs
The previous obstruction constructors use an order embedding and therefore
distinguish the gap crossing the linear cut. The following lemma removes
that distinction: every gap between consecutive marked vertices is represented
by a simple cycle path, using `forwardArc` except for the unique wrap gap.
-/

/-- The cyclic gap immediately following a marked point is represented by
a simple path whose internal vertices lie exactly in that open gap. -/
theorem exists_cyclicGapArc
    {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (f : Fin n ↪o Fin C.walk.length) (s : Fin n) :
    ∃ A : G.Walk (C.vertexAt (f s)) (C.vertexAt (f (finRotate n s))),
      A.IsPath ∧ ∀ {x : V}, x ∈ internalVertexSet A →
        ∃ k : Fin C.walk.length, C.Gap f s k ∧ C.vertexAt k = x := by
  classical
  have hn1 : 1 < n := by omega
  by_cases hs : s.val + 1 < n
  · let t : Fin n := ⟨s.val + 1, hs⟩
    have hnext : finRotate n s = t := by
      rw [finRotate_apply]
      apply Fin.ext
      simp [t, Fin.val_add, Nat.mod_eq_of_lt hn1, Nat.mod_eq_of_lt hs]
    have hst : s ≤ t := by
      change s.val ≤ s.val + 1
      omega
    rw [hnext]
    refine ⟨C.forwardArc (f s) (f t) (f.monotone hst),
      C.forwardArc_isPath (f s) (f t) (f.monotone hst), ?_⟩
    intro x hx
    obtain ⟨k, hsk, hkt, hk⟩ :=
      C.internal_forwardArc (f.monotone hst) hx
    exact ⟨k, by simpa [Gap, hs, t] using And.intro hsk hkt, hk⟩
  · have hlast : s.val + 1 = n := by
      have := s.isLt
      omega
    have hnext : finRotate n s = 0 := by
      rw [finRotate_apply]
      apply Fin.ext
      simp [Fin.val_add, Nat.mod_eq_of_lt hn1, hlast]
    have hspos : (0 : Fin n) < s := by
      change 0 < s.val
      have := s.isLt
      omega
    rw [hnext]
    refine ⟨C.wrapArc (f s) (f 0),
      C.wrapArc_isPath (f.strictMono hspos), ?_⟩
    intro x hx
    obtain ⟨k, hk, he⟩ := C.internal_wrapArc hx
    exact ⟨k, by simpa [Gap, hs] using hk, he⟩

/-!
## Cut-independent nine-point single-overlap obstruction
-/

/-- The standard cyclic nine-point word
`(0/2), 1, 4, 0, 3, 4, 2, 3, 1`
contains a subdivision of `K₃,₃`, independently of where the linear cut of
`C.walk` occurs. The parameter `k` is the rank of the common endpoint in
the increasing enumeration `f`.
-/
theorem hasTopologicalMinor_K33_of_cyclic_nine_point_C5_overlap_02
    (f : Fin 9 ↪o Fin C.walk.length) (k : Fin 9)
    (B : Fin 5 ↪ C.Bridge)
    (h03 : C.vertexAt (f (k + 0)) ∈ (B 0).attachments ∧
      C.vertexAt (f (k + 3)) ∈ (B 0).attachments)
    (h18 : C.vertexAt (f (k + 1)) ∈ (B 1).attachments ∧
      C.vertexAt (f (k + 8)) ∈ (B 1).attachments)
    (h60 : C.vertexAt (f (k + 6)) ∈ (B 2).attachments ∧
      C.vertexAt (f (k + 0)) ∈ (B 2).attachments)
    (h47 : C.vertexAt (f (k + 4)) ∈ (B 3).attachments ∧
      C.vertexAt (f (k + 7)) ∈ (B 3).attachments)
    (h25 : C.vertexAt (f (k + 2)) ∈ (B 4).attachments ∧
      C.vertexAt (f (k + 5)) ∈ (B 4).attachments) :
    HasTopologicalMinor G K33 := by
  classical

  let sh : Fin 9 ↪ Fin 9 :=
    { toFun := fun i => k + i
      inj' := by
        intro i j h
        exact add_left_cancel h }

  have hrot (i : Fin 9) :
      finRotate 9 (sh i) = sh (finRotate 9 i) := by
    change finRotate 9 (k + i) = k + finRotate 9 i
    simp only [finRotate_apply]
    exact add_assoc k i 1

  let a : Fin 9 ↪ V :=
    (sh.trans f.toEmbedding).trans C.vertexAt

  have ha (i : Fin 9) : a i ∈ C.vertices := C.vertexAt_mem (f (sh i))

  have hne (i j : Fin 9) (hij : i ≠ j) :
      a i ≠ a j := a.injective.ne hij

  have h03' :
      a 0 ∈ (B 0).attachments ∧ a 3 ∈ (B 0).attachments := by
    simpa [a, sh] using h03

  have h18' :
      a 1 ∈ (B 1).attachments ∧ a 8 ∈ (B 1).attachments := by
    simpa [a, sh] using h18

  have h60' :
      a 6 ∈ (B 2).attachments ∧ a 0 ∈ (B 2).attachments := by
    simpa [a, sh] using h60

  have h47' :
      a 4 ∈ (B 3).attachments ∧ a 7 ∈ (B 3).attachments := by
    simpa [a, sh] using h47

  have h25' :
      a 2 ∈ (B 4).attachments ∧ a 5 ∈ (B 4).attachments := by
    simpa [a, sh] using h25

  let P0 := (B 0).route h03'.1 h03'.2 (hne 0 3 (by decide))
  let P1 := (B 1).route h18'.1 h18'.2 (hne 1 8 (by decide))
  let P2 := (B 2).route h60'.1 h60'.2 (hne 6 0 (by decide))
  let P3 := (B 3).route h47'.1 h47'.2 (hne 4 7 (by decide))
  let P4 := (B 4).route h25'.1 h25'.2 (hne 2 5 (by decide))

  have harc (i : Fin 9) :
      ∃ A : G.Walk (a i) (a (finRotate 9 i)), A.IsPath ∧
        ∀ {x : V}, x ∈ internalVertexSet A →
          ∃ t : Fin C.walk.length,
            C.Gap f (sh i) t ∧ C.vertexAt t = x := by
    have h :=
      C.exists_cyclicGapArc (n := 9) (by decide) f (sh i)
    rw [hrot i] at h
    simpa [a] using h

  have h01 : finRotate 9 (0 : Fin 9) = 1 := by decide
  have h12 : finRotate 9 (1 : Fin 9) = 2 := by decide
  have h23 : finRotate 9 (2 : Fin 9) = 3 := by decide
  have h34 : finRotate 9 (3 : Fin 9) = 4 := by decide
  have h45 : finRotate 9 (4 : Fin 9) = 5 := by decide
  have h56 : finRotate 9 (5 : Fin 9) = 6 := by decide
  have h78 : finRotate 9 (7 : Fin 9) = 8 := by decide

  obtain ⟨A01, hA01, hA01loc⟩ :
      ∃ A : G.Walk (a 0) (a 1), A.IsPath ∧
        ∀ {x : V}, x ∈ internalVertexSet A →
          ∃ t, C.Gap f (sh 0) t ∧ C.vertexAt t = x := by
    simpa only [h01] using harc 0

  obtain ⟨A12, hA12, hA12loc⟩ :
      ∃ A : G.Walk (a 1) (a 2), A.IsPath ∧
        ∀ {x : V}, x ∈ internalVertexSet A →
          ∃ t, C.Gap f (sh 1) t ∧ C.vertexAt t = x := by
    simpa only [h12] using harc 1

  obtain ⟨A23, hA23, hA23loc⟩ :
      ∃ A : G.Walk (a 2) (a 3), A.IsPath ∧
        ∀ {x : V}, x ∈ internalVertexSet A →
          ∃ t, C.Gap f (sh 2) t ∧ C.vertexAt t = x := by
    simpa only [h23] using harc 2

  obtain ⟨A34, hA34, hA34loc⟩ :
      ∃ A : G.Walk (a 3) (a 4), A.IsPath ∧
        ∀ {x : V}, x ∈ internalVertexSet A →
          ∃ t, C.Gap f (sh 3) t ∧ C.vertexAt t = x := by
    simpa only [h34] using harc 3

  obtain ⟨A45, hA45, hA45loc⟩ :
      ∃ A : G.Walk (a 4) (a 5), A.IsPath ∧
        ∀ {x : V}, x ∈ internalVertexSet A →
          ∃ t, C.Gap f (sh 4) t ∧ C.vertexAt t = x := by
    simpa only [h45] using harc 4

  obtain ⟨A56, hA56, hA56loc⟩ :
      ∃ A : G.Walk (a 5) (a 6), A.IsPath ∧
        ∀ {x : V}, x ∈ internalVertexSet A →
          ∃ t, C.Gap f (sh 5) t ∧ C.vertexAt t = x := by
    simpa only [h56] using harc 5

  obtain ⟨A78, hA78, hA78loc⟩ :
      ∃ A : G.Walk (a 7) (a 8), A.IsPath ∧
        ∀ {x : V}, x ∈ internalVertexSet A →
          ∃ t, C.Gap f (sh 7) t ∧ C.vertexAt t = x := by
    simpa only [h78] using harc 7

  have hP2A56 {x : V}
      (hxP : x ∈ P2.walk.reverse.support)
      (hxA : x ∈ A56.reverse.support) :
      x = a 6 := by
    have hxP' : x ∈ P2.walk.support := by
      simpa only [Walk.support_reverse, List.mem_reverse] using hxP
    have hxA' : x ∈ A56.support := by
      simpa only [Walk.support_reverse, List.mem_reverse] using hxA
    have hxC : x ∈ C.vertices := by
      by_cases h5 : x = a 5
      · exact h5 ▸ ha 5
      by_cases h6 : x = a 6
      · exact h6 ▸ ha 6
      obtain ⟨t, _, ht⟩ :=
        hA56loc
          (show x ∈ internalVertexSet A56 from ⟨hxA', h5, h6⟩)
      exact ht ▸ C.vertexAt_mem t
    rcases (P2.on_cycle_iff_endpoint hxP').mp hxC with h6 | h0
    · exact h6
    · subst x
      have hi : a 0 ∈ internalVertexSet A56 := ⟨hxA', hne 0 5 (by decide), hne 0 6 (by decide)⟩
      obtain ⟨t, ht, he⟩ := hA56loc hi
      have htf : t = f (sh 0) := by
        apply C.vertexAt.injective
        simpa [a] using he
      exact
        (C.gap_avoids_marked f (sh 5) (sh 0) ht htf).elim

  let U := P2.walk.reverse.append A56.reverse

  have hU : U.IsPath := by
    apply P2.isPath.reverse.append_of_common_eq hA56.reverse
    intro x hxP hxA
    exact hP2A56 hxP hxA

  have hP1A78 {x : V}
      (hxP : x ∈ P1.walk.support)
      (hxA : x ∈ A78.reverse.support) :
      x = a 8 := by
    have hxA' : x ∈ A78.support := by
      simpa only [Walk.support_reverse, List.mem_reverse] using hxA
    have hxC : x ∈ C.vertices := by
      by_cases h7 : x = a 7
      · exact h7 ▸ ha 7
      by_cases h8 : x = a 8
      · exact h8 ▸ ha 8
      obtain ⟨t, _, ht⟩ :=
        hA78loc
          (show x ∈ internalVertexSet A78 from ⟨hxA', h7, h8⟩)
      exact ht ▸ C.vertexAt_mem t
    rcases (P1.on_cycle_iff_endpoint hxP).mp hxC with h1 | h8
    · subst x
      have hi : a 1 ∈ internalVertexSet A78 :=
        ⟨hxA', hne 1 7 (by decide), hne 1 8 (by decide)⟩
      obtain ⟨t, ht, he⟩ := hA78loc hi
      have htf : t = f (sh 1) := by
        apply C.vertexAt.injective
        simpa [a] using he
      exact
        (C.gap_avoids_marked f (sh 7) (sh 1) ht htf).elim
    · exact h8

  let V1 := P1.walk.append A78.reverse

  have hV1 : V1.IsPath := by
    apply P1.isPath.append_of_common_eq hA78.reverse
    intro x hxP hxA
    exact hP1A78 hxP hxA

  have h13B : B 1 ≠ B 3 :=
    fun h => (show (1 : Fin 5) ≠ 3 by decide) (B.injective h)

  have hP1P3 {x : V}
      (hx1 : x ∈ P1.walk.support)
      (hx3 : x ∈ P3.walk.support) :
      False := by
    by_cases hxC : x ∈ C.vertices
    · rcases (P1.on_cycle_iff_endpoint hx1).mp hxC with h1 | h8 <;>
        rcases (P3.on_cycle_iff_endpoint hx3).mp hxC with h4 | h7
      · exact hne 1 4 (by decide) (h1.symm.trans h4)
      · exact hne 1 7 (by decide) (h1.symm.trans h7)
      · exact hne 8 4 (by decide) (h8.symm.trans h4)
      · exact hne 8 7 (by decide) (h8.symm.trans h7)
    · have hx1I : x ∈ (B 1).interior :=
        P1.internal_mem x hx1
          (fun h => hxC (h.symm ▸ ha 1))
          (fun h => hxC (h.symm ▸ ha 8))
      have hx3I : x ∈ (B 3).interior :=
        P3.internal_mem x hx3
          (fun h => hxC (h.symm ▸ ha 4))
          (fun h => hxC (h.symm ▸ ha 7))
      exact
        Set.disjoint_left.mp
          (Bridge.interiors_disjoint h13B)
          hx1I hx3I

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
        by_cases h7 : x = a 7
        · exact h7 ▸ ha 7
        by_cases h8 : x = a 8
        · exact h8 ▸ ha 8
        obtain ⟨t, _, ht⟩ :=
          hA78loc
            (show x ∈ internalVertexSet A78 from ⟨hx78', h7, h8⟩)
        exact ht ▸ C.vertexAt_mem t
      rcases (P3.on_cycle_iff_endpoint hxP').mp hxC with h4 | h7
      · subst x
        have hi : a 4 ∈ internalVertexSet A78 :=
          ⟨hx78', hne 4 7 (by decide), hne 4 8 (by decide)⟩
        obtain ⟨t, ht, he⟩ := hA78loc hi
        have htf : t = f (sh 4) := by
          apply C.vertexAt.injective
          simpa [a] using he
        exact
          (C.gap_avoids_marked f (sh 7) (sh 4) ht htf).elim
      · exact h7

  let Vp := V1.append P3.walk.reverse

  have hV : Vp.IsPath := by
    apply hV1.append_of_common_eq P3.isPath.reverse
    intro x hxV hxP
    exact hV1P3 hxV hxP

  let g₀ : Fin 7 ↪ Fin 9 :=
    ⟨![0, 1, 2, 3, 4, 5, 7], by decide⟩
  let g : Fin 7 ↪ Fin 9 := g₀.trans sh
  let jn : Fin 3 ↪ Fin 9 := ⟨![6, 8, 7], by decide⟩

  let region (t : Fin 15) (x : V) : Prop :=
    if ht : t.val < 7 then
      ∃ s, C.Gap f (g ⟨t.val, ht⟩) s ∧ C.vertexAt s = x
    else if _ : t.val < 12 then
      x ∈ (B ⟨t.val - 7, by omega⟩).interior
    else
      x = a (jn ⟨t.val - 12, by
        have := t.isLt
        omega⟩)

  have gap_on_cycle
      {s : Fin 9} {x : V}
      (hx : ∃ t, C.Gap f s t ∧ C.vertexAt t = x) :
      x ∈ C.vertices := by
    obtain ⟨t, _, rfl⟩ := hx
    exact C.vertexAt_mem t

  have gap_avoids
      {s : Fin 9} {x : V}
      (hx : ∃ t, C.Gap f s t ∧ C.vertexAt t = x)
      (r : Fin 9) :
      x ≠ a r := by
    rintro rfl
    obtain ⟨t, ht, he⟩ := hx
    apply C.gap_avoids_marked f s (sh r) ht
    apply C.vertexAt.injective
    simpa [a] using he

  have hdisj
      {t u : Fin 15}
      (htu : t ≠ u)
      {x : V}
      (htx : region t x)
      (hux : region u x) :
      False := by
    by_cases ht7 : t.val < 7
    · have htxG :
          ∃ s, C.Gap f (g ⟨t.val, ht7⟩) s ∧ C.vertexAt s = x := by
        simpa [region, ht7] using htx
      by_cases hu7 : u.val < 7
      · have huxG :
            ∃ s, C.Gap f (g ⟨u.val, hu7⟩) s ∧ C.vertexAt s = x := by
          simpa [region, hu7] using hux
        obtain ⟨s, hs, hsx⟩ := htxG
        obtain ⟨r, hr, hrx⟩ := huxG
        have hsr : s = r :=
          C.vertexAt.injective (hsx.trans hrx.symm)
        subst r
        have hgu :
            g ⟨t.val, ht7⟩ ≠ g ⟨u.val, hu7⟩ := by
          intro h
          have hv : t.val = u.val := by
            simpa using congrArg Fin.val (g.injective h)
          exact htu (Fin.ext hv)
        exact C.gap_disjoint f hgu hs hr
      · by_cases hu12 : u.val < 12
        · have huxI :
              x ∈ (B ⟨u.val - 7, by omega⟩).interior := by
            simpa [region, hu7, hu12] using hux
          exact
            (B _).interior_not_on_cycle huxI
              (gap_on_cycle htxG)
        · have huxJ :
              x = a (jn ⟨u.val - 12, by
                have := u.isLt
                omega⟩) := by
            simpa [region, hu7, hu12] using hux
          exact (gap_avoids htxG _) huxJ
    · by_cases ht12 : t.val < 12
      · have htxI :
            x ∈ (B ⟨t.val - 7, by omega⟩).interior := by
          simpa [region, ht7, ht12] using htx
        by_cases hu7 : u.val < 7
        · have huxG :
              ∃ s, C.Gap f (g ⟨u.val, hu7⟩) s ∧ C.vertexAt s = x := by
            simpa [region, hu7] using hux
          exact
            (B _).interior_not_on_cycle htxI
              (gap_on_cycle huxG)
        · by_cases hu12 : u.val < 12
          · have huxI :
                x ∈ (B ⟨u.val - 7, by omega⟩).interior := by
              simpa [region, hu7, hu12] using hux
            have hB :=
              B.injective
                (Bridge.eq_of_common_interior htxI huxI)
            have hv := congrArg Fin.val hB
            apply htu
            apply Fin.ext
            change t.val = u.val
            change t.val - 7 = u.val - 7 at hv
            omega
          · have huxJ :
                x = a (jn ⟨u.val - 12, by
                  have := u.isLt
                  omega⟩) := by
              simpa [region, hu7, hu12] using hux
            exact
              (B _).interior_not_on_cycle htxI
                (huxJ ▸ ha _)
      · have htxJ :
            x = a (jn ⟨t.val - 12, by
              have := t.isLt
              omega⟩) := by
          simpa [region, ht7, ht12] using htx
        by_cases hu7 : u.val < 7
        · have huxG :
              ∃ s, C.Gap f (g ⟨u.val, hu7⟩) s ∧ C.vertexAt s = x := by
            simpa [region, hu7] using hux
          exact (gap_avoids huxG _) htxJ
        · by_cases hu12 : u.val < 12
          · have huxI :
                x ∈ (B ⟨u.val - 7, by omega⟩).interior := by
              simpa [region, hu7, hu12] using hux
            exact
              (B _).interior_not_on_cycle huxI
                (htxJ ▸ ha _)
          · have huxJ :
                x = a (jn ⟨u.val - 12, by
                  have := u.isLt
                  omega⟩) := by
              simpa [region, hu7, hu12] using hux
            have hj :
                (⟨t.val - 12, by
                  have := t.isLt
                  omega⟩ : Fin 3) =
                  ⟨u.val - 12, by
                    have := u.isLt
                    omega⟩ := by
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
    { toFun := Sum.elim ![0, 2, 4] ![1, 3, 5]
      inj' := by decide }

  let b : Fin 3 ⊕ Fin 3 ↪ V := ix.trans a

  have hix_lt_six (z : Fin 3 ⊕ Fin 3) :
      (ix z).val < 6 := by
    rcases z with z | z <;>
      fin_cases z <;> decide

  have hjn_ge_six (r : Fin 3) :
      6 ≤ (jn r).val := by
    fin_cases r <;> decide

  have hav
      (t : Fin 15)
      {x : V}
      (hx : region t x) :
      x ∉ Set.range b := by
    rintro ⟨z, hz⟩
    change a (ix z) = x at hz
    by_cases ht7 : t.val < 7
    · have hxG :
          ∃ s,
            C.Gap f (g ⟨t.val, ht7⟩) s ∧
            C.vertexAt s = x := by
        simpa [region, ht7] using hx
      obtain ⟨s, hs, he⟩ := hxG
      apply
        C.gap_avoids_marked
          f (g ⟨t.val, ht7⟩) (sh (ix z)) hs
      apply C.vertexAt.injective
      simpa [a] using he.trans hz.symm
    · by_cases ht12 : t.val < 12
      · have hxI :
            x ∈ (B ⟨t.val - 7, by omega⟩).interior := by
          simpa [region, ht7, ht12] using hx
        exact
          (B _).interior_not_on_cycle hxI
            (hz ▸ ha (ix z))
      · let r : Fin 3 :=
          ⟨t.val - 12, by
            have := t.isLt
            omega⟩
        have hxJ : x = a (jn r) := by
          simpa [region, ht7, ht12, r] using hx
        have heq : ix z = jn r := by
          apply a.injective
          exact hz.trans hxJ
        have hv := congrArg Fin.val heq
        have hlt := hix_lt_six z
        have hge := hjn_ge_six r
        omega

  have hA01R {x : V}
      (hx : x ∈ internalVertexSet A01) :
      region 0 x := by
    obtain ⟨s, hs, he⟩ := hA01loc hx
    refine ⟨s, ?_, he⟩
    simpa [region, g, g₀] using hs

  have hA12R {x : V}
      (hx : x ∈ internalVertexSet A12) :
      region 1 x := by
    obtain ⟨s, hs, he⟩ := hA12loc hx
    refine ⟨s, ?_, he⟩
    simpa [region, g, g₀] using hs

  have hA23R {x : V}
      (hx : x ∈ internalVertexSet A23) :
      region 2 x := by
    obtain ⟨s, hs, he⟩ := hA23loc hx
    refine ⟨s, ?_, he⟩
    simpa [region, g, g₀] using hs

  have hA34R {x : V}
      (hx : x ∈ internalVertexSet A34) :
      region 3 x := by
    obtain ⟨s, hs, he⟩ := hA34loc hx
    refine ⟨s, ?_, he⟩
    simpa [region, g, g₀] using hs

  have hA45R {x : V}
      (hx : x ∈ internalVertexSet A45) :
      region 4 x := by
    obtain ⟨s, hs, he⟩ := hA45loc hx
    refine ⟨s, ?_, he⟩
    simpa [region, g, g₀] using hs

  have hA56R {x : V}
      (hx : x ∈ internalVertexSet A56) :
      region 5 x := by
    obtain ⟨s, hs, he⟩ := hA56loc hx
    refine ⟨s, ?_, he⟩
    simpa [region, g, g₀] using hs

  have hA78R {x : V}
      (hx : x ∈ internalVertexSet A78) :
      region 6 x := by
    obtain ⟨s, hs, he⟩ := hA78loc hx
    refine ⟨s, ?_, he⟩
    simpa [region, g, g₀] using hs

  have hP0 {x : V}
      (hx : x ∈ internalVertexSet P0.walk) :
      region 7 x := by
    simpa [region] using
      P0.internal_mem x hx.1 hx.2.1 hx.2.2

  have hP1 {x : V}
      (hx : x ∈ internalVertexSet P1.walk) :
      region 8 x := by
    simpa [region] using
      P1.internal_mem x hx.1 hx.2.1 hx.2.2

  have hP2 {x : V}
      (hx : x ∈ internalVertexSet P2.walk) :
      region 9 x := by
    simpa [region] using
      P2.internal_mem x hx.1 hx.2.1 hx.2.2

  have hP3 {x : V}
      (hx : x ∈ internalVertexSet P3.walk) :
      region 10 x := by
    simpa [region] using
      P3.internal_mem x hx.1 hx.2.1 hx.2.2

  have hP4 {x : V}
      (hx : x ∈ internalVertexSet P4.walk) :
      region 11 x := by
    simpa [region] using
      P4.internal_mem x hx.1 hx.2.1 hx.2.2

  have hJ6 : region 12 (a 6) := by
    simp [region, jn]

  have hJ8 : region 13 (a 8) := by
    simp [region, jn]

  have hJ7 : region 14 (a 7) := by
    simp [region, jn]

  have hUloc {x : V}
      (hx : x ∈ internalVertexSet U) :
      ∃ t ∈ ({5, 9, 12} : Finset (Fin 15)),
        region t x := by
    change
      x ∈ internalVertexSet
        (P2.walk.reverse.append A56.reverse) at hx
    rcases (Walk.mem_support_append_iff _ _).mp hx.1 with
      hx2 | hx56
    · have hx2' : x ∈ P2.walk.support := by
        simpa only [Walk.support_reverse, List.mem_reverse] using hx2
      by_cases h6 : x = a 6
      · exact ⟨12, by simp, h6.symm ▸ hJ6⟩
      · have h0 : x ≠ a 0 := hx.2.1
        exact ⟨9, by simp, hP2 ⟨hx2', h6, h0⟩⟩
    · have hx56' : x ∈ A56.support := by
        simpa only [Walk.support_reverse, List.mem_reverse] using hx56
      by_cases h6 : x = a 6
      · exact ⟨12, by simp, h6.symm ▸ hJ6⟩
      · have h5 : x ≠ a 5 := hx.2.2
        exact ⟨5, by simp, hA56R ⟨hx56', h5, h6⟩⟩

  have hVloc {x : V}
      (hx : x ∈ internalVertexSet Vp) :
      ∃ t ∈ ({6, 8, 10, 13, 14} : Finset (Fin 15)),
        region t x := by
    change
      x ∈ internalVertexSet
        (V1.append P3.walk.reverse) at hx
    rcases (Walk.mem_support_append_iff _ _).mp hx.1 with
      hxV1 | hx3
    · rcases (Walk.mem_support_append_iff _ _).mp hxV1 with
        hx1 | hx78
      · by_cases h8 : x = a 8
        · exact ⟨13, by simp, h8.symm ▸ hJ8⟩
        · exact
            ⟨8, by simp,
              hP1 ⟨hx1, hx.2.1, h8⟩⟩
      · have hx78' : x ∈ A78.support := by
          simpa only [Walk.support_reverse, List.mem_reverse] using hx78
        by_cases h8 : x = a 8
        · exact ⟨13, by simp, h8.symm ▸ hJ8⟩
        by_cases h7 : x = a 7
        · exact ⟨14, by simp, h7.symm ▸ hJ7⟩
        exact
          ⟨6, by simp,
            hA78R ⟨hx78', h7, h8⟩⟩
    · have hx3' : x ∈ P3.walk.support := by
        simpa only [Walk.support_reverse, List.mem_reverse] using hx3
      by_cases h7 : x = a 7
      · exact ⟨14, by simp, h7.symm ▸ hJ7⟩
      · exact
          ⟨10, by simp,
            hP3 ⟨hx3', hx.2.2, h7⟩⟩

  let q :
      ∀ i j : Fin 3,
        G.Walk (b (.inl i)) (b (.inr j)) :=
    Fin.cases
      (Fin.cases
        A01
        (Fin.cases
          P0.walk
          (Fin.cases U (fun j => j.elim0))))
      (Fin.cases
        (Fin.cases
          A12.reverse
          (Fin.cases
            A23
            (Fin.cases P4.walk (fun j => j.elim0))))
        (Fin.cases
          (Fin.cases
            Vp.reverse
            (Fin.cases
              A34.reverse
              (Fin.cases A45 (fun j => j.elim0))))
          (fun i => i.elim0)))

  let labels : Fin 3 → Fin 3 → Finset (Fin 15) :=
    ![
      ![{0}, {7}, {5, 9, 12}],
      ![{1}, {2}, {11}],
      ![{6, 8, 10, 13, 14}, {3}, {4}]
    ]

  have hlabels :
      ∀ i j r s, (i, j) ≠ (r, s) →
        Disjoint (labels i j) (labels r s) := by
    decide

  have hq (i j : Fin 3) :
      (q i j).IsPath := by
    fin_cases i <;> fin_cases j
    · exact hA01
    · exact P0.isPath
    · exact hU
    · exact hA12.reverse
    · exact hA23
    · exact P4.isPath
    · exact hV.reverse
    · exact hA34.reverse
    · exact hA45

  have hloc
      (i j : Fin 3)
      {x : V}
      (hx : x ∈ internalVertexSet (q i j)) :
      ∃ t ∈ labels i j, region t x := by
    fin_cases i <;> fin_cases j
    · exact ⟨0, by simp [labels], hA01R hx⟩
    · exact ⟨7, by simp [labels], hP0 hx⟩
    · exact hUloc hx
    · change x ∈ internalVertexSet A12.reverse at hx
      rw [internalVertexSet_reverse] at hx
      exact ⟨1, by simp [labels], hA12R hx⟩
    · exact ⟨2, by simp [labels], hA23R hx⟩
    · exact ⟨11, by simp [labels], hP4 hx⟩
    · change x ∈ internalVertexSet Vp.reverse at hx
      rw [internalVertexSet_reverse] at hx
      exact hVloc hx
    · change x ∈ internalVertexSet A34.reverse at hx
      rw [internalVertexSet_reverse] at hx
      exact ⟨3, by simp [labels], hA34R hx⟩
    · exact ⟨4, by simp [labels], hA45R hx⟩

  have havoid
      (i j : Fin 3)
      {x : V}
      (hx : x ∈ internalVertexSet (q i j)) :
      x ∉ Set.range b := by
    obtain ⟨t, _, htx⟩ := hloc i j hx
    exact hav t htx

  have hd
      (i j r s : Fin 3)
      (hne' : (i, j) ≠ (r, s)) :
      Disjoint
        (internalVertexSet (q i j))
        (internalVertexSet (q r s)) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨t, ht, htx⟩ := hloc i j hx
    obtain ⟨u, hu, hux⟩ := hloc r s hy
    have htu : t ≠ u := by
      intro he
      subst u
      exact
        Finset.disjoint_left.mp
          (hlabels i j r s hne') ht hu
    exact hdisj htu htx hux

  exact
    ⟨Model.ofBipartitePaths
      b q hq
      (fun i j _ hx => havoid i j hx)
      hd⟩

/-- The reflected cyclic nine-point word is obtained by the same dihedral
relabeling as in the linear constructor. -/
theorem hasTopologicalMinor_K33_of_cyclic_alternate_nine_point_C5_overlap_02
    (f : Fin 9 ↪o Fin C.walk.length)
    (k : Fin 9)
    (B : Fin 5 ↪ C.Bridge)
    (h06 : C.vertexAt (f (k + 0)) ∈ (B 0).attachments ∧
      C.vertexAt (f (k + 6)) ∈ (B 0).attachments)
    (h18 : C.vertexAt (f (k + 1)) ∈ (B 1).attachments ∧
      C.vertexAt (f (k + 8)) ∈ (B 1).attachments)
    (h30 : C.vertexAt (f (k + 3)) ∈ (B 2).attachments ∧
      C.vertexAt (f (k + 0)) ∈ (B 2).attachments)
    (h25 : C.vertexAt (f (k + 2)) ∈ (B 3).attachments ∧
      C.vertexAt (f (k + 5)) ∈ (B 3).attachments)
    (h47 : C.vertexAt (f (k + 4)) ∈ (B 4).attachments ∧
      C.vertexAt (f (k + 7)) ∈ (B 4).attachments) :
    HasTopologicalMinor G K33 := by
  let e : Fin 5 ↪ Fin 5 := ⟨![2, 1, 0, 4, 3], by decide⟩
  apply
    C.hasTopologicalMinor_K33_of_cyclic_nine_point_C5_overlap_02
      f k (e.trans B)
  · exact
      ⟨by simpa [e] using h30.2,
       by simpa [e] using h30.1⟩
  · exact
      ⟨by simpa [e] using h18.1,
       by simpa [e] using h18.2⟩
  · exact
      ⟨by simpa [e] using h06.2,
       by simpa [e] using h06.1⟩
  · exact
      ⟨by simpa [e] using h47.1,
       by simpa [e] using h47.2⟩
  · exact
      ⟨by simpa [e] using h25.1,
       by simpa [e] using h25.2⟩

end GraphFormalization.CycleBridge.Cycle


/-! ## Single-overlap C₅ obstructions with arbitrary endpoint order -/

namespace GraphFormalization.CycleBridge.Cycle

/-- Interleaving of two unordered endpoint pairs in a linear order. -/
def endpointCross {α : Type*} [LinearOrder α] (a b c d : α) : Prop :=
  (min a b < min c d ∧ min c d < max a b ∧ max a b < max c d) ∨
  (min c d < min a b ∧ min a b < max c d ∧ max c d < max a b)

private instance {α : Type*} [LinearOrder α] (a b c d : α) :
    Decidable (endpointCross a b c d) :=
  inferInstanceAs (Decidable
    ((min a b < min c d ∧ min c d < max a b ∧ max a b < max c d) ∨
     (min c d < min a b ∧ min a b < max c d ∧ max c d < max a b)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Moving the cut by one rank preserves interleaving. -/
private theorem endpointCross_succ_nine :
    ∀ a b c d : Fin 9,
      endpointCross (a + 1) (b + 1) (c + 1) (d + 1) ↔ endpointCross a b c d := by
  decide +kernel

/-- Circular translation preserves interleaving. Only the one-step move is
checked by finite kernel computation; arbitrary shifts follow by induction. -/
private theorem endpointCross_add_nine :
    ∀ k a b c d : Fin 9,
      endpointCross (k + a) (k + b) (k + c) (k + d) ↔ endpointCross a b c d := by
  intro k
  induction k using Fin.induction with
  | zero => intro a b c d; simp
  | succ k hk =>
      intro a b c d
      have he (a : Fin 9) : k.succ + a = (k.castSucc + a) + 1 := by
        rw [← Fin.coeSucc_eq_succ, add_right_comm]
      simpa only [he] using
        (endpointCross_succ_nine (k.castSucc + a) (k.castSucc + b)
          (k.castSucc + c) (k.castSucc + d)).trans (hk a b c d)

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 0 in
/-- All single-overlap endpoint orders. Distinctness and crossing tests are
interleaved so that impossible partial orders are rejected immediately. -/
private theorem nine_endpoint_orders :
    ∀ a1 : Fin 9, (a1 ≠ 0) →
    ∀ a8 : Fin 9, (a8 ≠ 0 ∧ a8 ≠ a1) →
    ∀ a3 : Fin 9, (a3 ≠ 0 ∧ a3 ≠ a1 ∧ a3 ≠ a8) →
    endpointCross 0 a3 a1 a8 →
    ∀ a6 : Fin 9, (a6 ≠ 0 ∧ a6 ≠ a1 ∧ a6 ≠ a8 ∧ a6 ≠ a3) →
    endpointCross a1 a8 0 a6 →
    ∀ a4 : Fin 9, (a4 ≠ 0 ∧ a4 ≠ a1 ∧ a4 ≠ a8 ∧ a4 ≠ a3 ∧ a4 ≠ a6) →
    ∀ a7 : Fin 9, (a7 ≠ 0 ∧ a7 ≠ a1 ∧ a7 ≠ a8 ∧ a7 ≠ a3 ∧ a7 ≠ a6 ∧ a7 ≠ a4) →
    endpointCross 0 a6 a4 a7 →
    ¬ endpointCross 0 a3 a4 a7 →
    ¬ endpointCross a1 a8 a4 a7 →
    ∀ a2 : Fin 9, (a2 ≠ 0 ∧ a2 ≠ a1 ∧ a2 ≠ a8 ∧ a2 ≠ a3 ∧ a2 ≠ a6 ∧ a2 ≠ a4 ∧ a2 ≠ a7) →
    ∀ a5 : Fin 9, (a5 ≠ 0 ∧ a5 ≠ a1 ∧ a5 ≠ a8 ∧ a5 ≠ a3 ∧ a5 ≠ a6 ∧ a5 ≠ a4 ∧ a5 ≠ a7 ∧ a5 ≠ a2) →
    endpointCross a4 a7 a2 a5 →
    endpointCross 0 a3 a2 a5 →
    ¬ endpointCross a1 a8 a2 a5 →
    ¬ endpointCross 0 a6 a2 a5 →
    let r : Fin 9 → Fin 9 := ![0, a1, a2, a3, a4, a5, a6, a7, a8];
    r = ![0, 1, 2, 3, 4, 5, 6, 7, 8] ∨
    r = ![0, 1, 2, 3, 7, 5, 6, 4, 8] ∨
    r = ![0, 1, 4, 6, 2, 7, 3, 5, 8] ∨
    r = ![0, 1, 4, 6, 5, 7, 3, 2, 8] ∨
    r = ![0, 1, 5, 3, 4, 2, 6, 7, 8] ∨
    r = ![0, 1, 5, 3, 7, 2, 6, 4, 8] ∨
    r = ![0, 1, 7, 6, 2, 4, 3, 5, 8] ∨
    r = ![0, 1, 7, 6, 5, 4, 3, 2, 8] ∨
    r = ![0, 8, 2, 3, 4, 5, 6, 7, 1] ∨
    r = ![0, 8, 2, 3, 7, 5, 6, 4, 1] ∨
    r = ![0, 8, 4, 6, 2, 7, 3, 5, 1] ∨
    r = ![0, 8, 4, 6, 5, 7, 3, 2, 1] ∨
    r = ![0, 8, 5, 3, 4, 2, 6, 7, 1] ∨
    r = ![0, 8, 5, 3, 7, 2, 6, 4, 1] ∨
    r = ![0, 8, 7, 6, 2, 4, 3, 5, 1] ∨
    r = ![0, 8, 7, 6, 5, 4, 3, 2, 1] := by
  decide +kernel

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle

universe u
open _root_.SimpleGraph TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- Interleaving can be checked in the ranks of any increasing selection
of cycle vertices. The two pairs need not be individually oriented. -/
lemma alternates_orderEmbedding_iff_endpointCross {n : ℕ}
    (f : Fin n ↪o Fin C.walk.length) (a b c d : Fin n)
    (hab : a ≠ b) (hcd : c ≠ d) :
    C.Alternates {C.vertexAt (f a), C.vertexAt (f b)}
      {C.vertexAt (f c), C.vertexAt (f d)} ↔ endpointCross a b c d := by
  rcases lt_or_gt_of_ne hab with hab | hba <;>
    rcases lt_or_gt_of_ne hcd with hcd | hdc
  · simpa only [endpointCross, min_eq_left hab.le, max_eq_right hab.le,
      min_eq_left hcd.le, max_eq_right hcd.le, f.lt_iff_lt] using
      C.alternates_pairs_iff (f a) (f b) (f c) (f d)
        (f.strictMono hab) (f.strictMono hcd)
  · rw [Set.pair_comm (C.vertexAt (f c)) (C.vertexAt (f d))]
    simpa only [endpointCross, min_eq_left hab.le, max_eq_right hab.le,
      min_eq_right hdc.le, max_eq_left hdc.le, f.lt_iff_lt] using
      C.alternates_pairs_iff (f a) (f b) (f d) (f c)
        (f.strictMono hab) (f.strictMono hdc)
  · rw [Set.pair_comm (C.vertexAt (f a)) (C.vertexAt (f b))]
    simpa only [endpointCross, min_eq_right hba.le, max_eq_left hba.le,
      min_eq_left hcd.le, max_eq_right hcd.le, f.lt_iff_lt] using
      C.alternates_pairs_iff (f b) (f a) (f c) (f d)
        (f.strictMono hba) (f.strictMono hcd)
  · rw [Set.pair_comm (C.vertexAt (f a)) (C.vertexAt (f b)),
      Set.pair_comm (C.vertexAt (f c)) (C.vertexAt (f d))]
    simpa only [endpointCross, min_eq_right hba.le, max_eq_left hba.le,
      min_eq_right hdc.le, max_eq_left hdc.le, f.lt_iff_lt] using
      C.alternates_pairs_iff (f b) (f a) (f d) (f c)
        (f.strictMono hba) (f.strictMono hdc)

/-- An injective finite selection has an increasing enumeration and
injective ranks in that enumeration. -/
private lemma exists_ordered_ranks {n m : ℕ} (p : Fin n ↪ Fin m) :
    ∃ f : Fin n ↪o Fin m, ∃ r : Fin n → Fin n,
      Function.Injective r ∧ ∀ i, f (r i) = p i := by
  classical
  let s := Finset.univ.map p
  have hs : s.card = n := by simp [s]
  let f := s.orderEmbOfFin hs
  let r (i : Fin n) : Fin n :=
    (s.orderIsoOfFin hs).symm ⟨p i, by simp [s]⟩
  have hr (i : Fin n) : f (r i) = p i := congrArg Subtype.val ((s.orderIsoOfFin hs).apply_symm_apply _)
  refine ⟨f, r, ?_, hr⟩
  intro i j hij
  apply p.injective
  rw [← hr i, ← hr j, hij]

/-- A unique shared endpoint of pairs `0` and `2` gives `K₃,₃`, at any
position on the original cycle. Sorting and translating the nine actual
endpoints removes the former shared-minimum hypothesis. -/
theorem hasTopologicalMinor_K33_of_exact_C5_single_overlap_02
    (B : Fin 5 ↪ C.Bridge) (x y : Fin 5 → V)
    (hx : ∀ i, x i ∈ (B i).attachments)
    (hy : ∀ i, y i ∈ (B i).attachments)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates ({x i, y i} : Set V) ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i))
    (h02 : x 0 = x 2) (h02rest : y 0 ≠ y 2)
    (h13 : Disjoint ({x 1, y 1} : Set V) ({x 3, y 3} : Set V))
    (h24 : Disjoint ({x 2, y 2} : Set V) ({x 4, y 4} : Set V))
    (h30 : Disjoint ({x 3, y 3} : Set V) ({x 0, y 0} : Set V))
    (h41 : Disjoint ({x 4, y 4} : Set V) ({x 1, y 1} : Set V)) :
    HasTopologicalMinor G K33 := by
  classical
  let z : Fin 9 → V := ![x 0, x 1, x 4, y 0, x 3, y 4, y 2, y 3, y 1]
  have hz : Function.Injective z :=
    C.exact_C5_single_overlap_nine_vertices_distinct
      B x y hx hy hAlt h02 h02rest h13 h24 h30 h41
  have hzC (i : Fin 9) : z i ∈ C.vertices := by
    fin_cases i
    · exact (B 0).attachments_subset (hx 0)
    · exact (B 1).attachments_subset (hx 1)
    · exact (B 4).attachments_subset (hx 4)
    · exact (B 0).attachments_subset (hy 0)
    · exact (B 3).attachments_subset (hx 3)
    · exact (B 4).attachments_subset (hy 4)
    · exact (B 2).attachments_subset (hy 2)
    · exact (B 3).attachments_subset (hy 3)
    · exact (B 1).attachments_subset (hy 1)
  have hex (i : Fin 9) : ∃ t : Fin C.walk.length, C.vertexAt t = z i := by
    have hi := hzC i
    rw [← C.range_vertexAt] at hi
    exact hi
  choose p hp using hex
  have hp_inj : Function.Injective p := by
    intro i j hij
    apply hz
    rw [← hp i, ← hp j, hij]
  obtain ⟨f, r, hr_inj, hr⟩ := exists_ordered_ranks (⟨p, hp_inj⟩ : Fin 9 ↪ _)
  let k := r 0
  let t (i : Fin 9) := r i - k
  have ht0 : t 0 = 0 := sub_self _
  have ht : Function.Injective t := by
    intro i j hij
    apply hr_inj
    have h := congrArg (fun q : Fin 9 => q + k) hij
    simpa only [t, sub_add_cancel] using h
  have hkt (i : Fin 9) : k + t i = r i := by
    change k + (r i - k) = r i
    rw [add_comm, sub_add_cancel]
  have hpos (i : Fin 9) : C.vertexAt (f (k + t i)) = z i := by
    rw [hkt]
    exact (congrArg C.vertexAt (hr i)).trans (hp i)
  let L : Fin 5 → Fin 9 := ![0, 1, 0, 4, 2]
  let R : Fin 5 → Fin 9 := ![3, 8, 6, 7, 5]
  have hL (i : Fin 5) : z (L i) = x i := by
    fin_cases i <;> first | rfl | exact h02
  have hR (i : Fin 5) : z (R i) = y i := by fin_cases i <;> rfl
  have hLR : ∀ i, L i ≠ R i := by decide
  have hleft (i : Fin 5) : C.vertexAt (f (k + t (L i))) ∈ (B i).attachments := by
    rw [hpos, hL]
    exact hx i
  have hright (i : Fin 5) : C.vertexAt (f (k + t (R i))) ∈ (B i).attachments := by
    rw [hpos, hR]
    exact hy i
  have hcross (i j : Fin 5) (hij : i ≠ j) :
      endpointCross (t (L i)) (t (R i)) (t (L j)) (t (R j)) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i := by
    rw [← endpointCross_add_nine k]
    rw [← C.alternates_orderEmbedding_iff_endpointCross f]
    · simpa only [hpos, hL, hR] using hAlt i j hij
    · exact fun h => ht.ne (hLR i) (add_left_cancel h)
    · exact fun h => ht.ne (hLR j) (add_left_cancel h)
  have htu (i : Fin 9) (hi : i ≠ 0) : t i ≠ 0 := by
    rw [← ht0]
    exact ht.ne hi
  have hc01 := (hcross 0 1 (by decide)).2 (by decide)
  have hc12 := (hcross 1 2 (by decide)).2 (by decide)
  have hc23 := (hcross 2 3 (by decide)).2 (by decide)
  have hc34 := (hcross 3 4 (by decide)).2 (by decide)
  have hc04 := (hcross 0 4 (by decide)).2 (by decide)
  have hc03 : ¬ endpointCross (t (L 0)) (t (R 0))
      (t (L 3)) (t (R 3)) := by
    intro h
    exact (show ¬ (finRotate 5 0 = 3 ∨ finRotate 5 3 = 0) by decide)
      ((hcross 0 3 (by decide)).1 h)
  have hc13 : ¬ endpointCross (t (L 1)) (t (R 1))
      (t (L 3)) (t (R 3)) := by
    intro h
    exact (show ¬ (finRotate 5 1 = 3 ∨ finRotate 5 3 = 1) by decide)
      ((hcross 1 3 (by decide)).1 h)
  have hc14 : ¬ endpointCross (t (L 1)) (t (R 1))
      (t (L 4)) (t (R 4)) := by
    intro h
    exact (show ¬ (finRotate 5 1 = 4 ∨ finRotate 5 4 = 1) by decide)
      ((hcross 1 4 (by decide)).1 h)
  have hc24 : ¬ endpointCross (t (L 2)) (t (R 2))
      (t (L 4)) (t (R 4)) := by
    intro h
    exact (show ¬ (finRotate 5 2 = 4 ∨ finRotate 5 4 = 2) by decide)
      ((hcross 2 4 (by decide)).1 h)
  have hvec : (![0, t 1, t 2, t 3, t 4, t 5, t 6, t 7, t 8] : Fin 9 → Fin 9) = t := by
    funext i
    fin_cases i <;> simp [ht0]
  have horders := nine_endpoint_orders
    (t 1) (htu 1 (by decide))
    (t 8) (⟨htu 8 (by decide), ht.ne (show (8 : Fin 9) ≠ 1 by decide)⟩)
    (t 3) (⟨htu 3 (by decide), ht.ne (show (3 : Fin 9) ≠ 1 by decide),
      ht.ne (show (3 : Fin 9) ≠ 8 by decide)⟩)
    (by simpa [L, R, ht0] using hc01)
    (t 6) (⟨htu 6 (by decide), ht.ne (show (6 : Fin 9) ≠ 1 by decide),
      ht.ne (show (6 : Fin 9) ≠ 8 by decide), ht.ne (show (6 : Fin 9) ≠ 3 by decide)⟩)
    (by simpa [L, R, ht0] using hc12)
    (t 4) (⟨htu 4 (by decide), ht.ne (show (4 : Fin 9) ≠ 1 by decide),
      ht.ne (show (4 : Fin 9) ≠ 8 by decide), ht.ne (show (4 : Fin 9) ≠ 3 by decide),
      ht.ne (show (4 : Fin 9) ≠ 6 by decide)⟩)
    (t 7) (⟨htu 7 (by decide), ht.ne (show (7 : Fin 9) ≠ 1 by decide),
      ht.ne (show (7 : Fin 9) ≠ 8 by decide), ht.ne (show (7 : Fin 9) ≠ 3 by decide),
      ht.ne (show (7 : Fin 9) ≠ 6 by decide), ht.ne (show (7 : Fin 9) ≠ 4 by decide)⟩)
    (by simpa [L, R, ht0] using hc23)
    (by simpa [L, R, ht0] using hc03)
    (by simpa [L, R, ht0] using hc13)
    (t 2) (⟨htu 2 (by decide), ht.ne (show (2 : Fin 9) ≠ 1 by decide),
      ht.ne (show (2 : Fin 9) ≠ 8 by decide), ht.ne (show (2 : Fin 9) ≠ 3 by decide),
      ht.ne (show (2 : Fin 9) ≠ 6 by decide), ht.ne (show (2 : Fin 9) ≠ 4 by decide),
      ht.ne (show (2 : Fin 9) ≠ 7 by decide)⟩)
    (t 5) (⟨htu 5 (by decide), ht.ne (show (5 : Fin 9) ≠ 1 by decide),
      ht.ne (show (5 : Fin 9) ≠ 8 by decide), ht.ne (show (5 : Fin 9) ≠ 3 by decide),
      ht.ne (show (5 : Fin 9) ≠ 6 by decide), ht.ne (show (5 : Fin 9) ≠ 4 by decide),
      ht.ne (show (5 : Fin 9) ≠ 7 by decide), ht.ne (show (5 : Fin 9) ≠ 2 by decide)⟩)
    (by simpa [L, R, ht0] using hc34)
    (by simpa [L, R, ht0] using hc04)
    (by simpa [L, R, ht0] using hc14)
    (by simpa [L, R, ht0] using hc24)
  dsimp only at horders
  rw [hvec] at horders
  rcases horders with ho | ho | ho | ho | ho | ho | ho | ho | ho | ho | ho | ho | ho | ho | ho | ho
  · apply C.hasTopologicalMinor_K33_of_cyclic_nine_point_C5_overlap_02 f k B
    · exact ⟨by simpa [ho, L, R] using hleft 0,
        by simpa [ho, L, R] using hright 0⟩
    · exact ⟨by simpa [ho, L, R] using hleft 1,
        by simpa [ho, L, R] using hright 1⟩
    · exact ⟨by simpa [ho, L, R] using hright 2,
        by simpa [ho, L, R] using hleft 2⟩
    · exact ⟨by simpa [ho, L, R] using hleft 3,
        by simpa [ho, L, R] using hright 3⟩
    · exact ⟨by simpa [ho, L, R] using hleft 4,
        by simpa [ho, L, R] using hright 4⟩
  · apply C.hasTopologicalMinor_K33_of_cyclic_nine_point_C5_overlap_02 f k B
    · exact ⟨by simpa [ho, L, R] using hleft 0,
        by simpa [ho, L, R] using hright 0⟩
    · exact ⟨by simpa [ho, L, R] using hleft 1,
        by simpa [ho, L, R] using hright 1⟩
    · exact ⟨by simpa [ho, L, R] using hright 2,
        by simpa [ho, L, R] using hleft 2⟩
    · exact ⟨by simpa [ho, L, R] using hright 3,
        by simpa [ho, L, R] using hleft 3⟩
    · exact ⟨by simpa [ho, L, R] using hleft 4,
        by simpa [ho, L, R] using hright 4⟩
  · apply C.hasTopologicalMinor_K33_of_cyclic_alternate_nine_point_C5_overlap_02 f k B
    · exact ⟨by simpa [ho, L, R] using hleft 0,
        by simpa [ho, L, R] using hright 0⟩
    · exact ⟨by simpa [ho, L, R] using hleft 1,
        by simpa [ho, L, R] using hright 1⟩
    · exact ⟨by simpa [ho, L, R] using hright 2,
        by simpa [ho, L, R] using hleft 2⟩
    · exact ⟨by simpa [ho, L, R] using hleft 3,
        by simpa [ho, L, R] using hright 3⟩
    · exact ⟨by simpa [ho, L, R] using hleft 4,
        by simpa [ho, L, R] using hright 4⟩
  · apply C.hasTopologicalMinor_K33_of_cyclic_alternate_nine_point_C5_overlap_02 f k B
    · exact ⟨by simpa [ho, L, R] using hleft 0,
        by simpa [ho, L, R] using hright 0⟩
    · exact ⟨by simpa [ho, L, R] using hleft 1,
        by simpa [ho, L, R] using hright 1⟩
    · exact ⟨by simpa [ho, L, R] using hright 2,
        by simpa [ho, L, R] using hleft 2⟩
    · exact ⟨by simpa [ho, L, R] using hright 3,
        by simpa [ho, L, R] using hleft 3⟩
    · exact ⟨by simpa [ho, L, R] using hleft 4,
        by simpa [ho, L, R] using hright 4⟩
  · apply C.hasTopologicalMinor_K33_of_cyclic_nine_point_C5_overlap_02 f k B
    · exact ⟨by simpa [ho, L, R] using hleft 0,
        by simpa [ho, L, R] using hright 0⟩
    · exact ⟨by simpa [ho, L, R] using hleft 1,
        by simpa [ho, L, R] using hright 1⟩
    · exact ⟨by simpa [ho, L, R] using hright 2,
        by simpa [ho, L, R] using hleft 2⟩
    · exact ⟨by simpa [ho, L, R] using hleft 3,
        by simpa [ho, L, R] using hright 3⟩
    · exact ⟨by simpa [ho, L, R] using hright 4,
        by simpa [ho, L, R] using hleft 4⟩
  · apply C.hasTopologicalMinor_K33_of_cyclic_nine_point_C5_overlap_02 f k B
    · exact ⟨by simpa [ho, L, R] using hleft 0,
        by simpa [ho, L, R] using hright 0⟩
    · exact ⟨by simpa [ho, L, R] using hleft 1,
        by simpa [ho, L, R] using hright 1⟩
    · exact ⟨by simpa [ho, L, R] using hright 2,
        by simpa [ho, L, R] using hleft 2⟩
    · exact ⟨by simpa [ho, L, R] using hright 3,
        by simpa [ho, L, R] using hleft 3⟩
    · exact ⟨by simpa [ho, L, R] using hright 4,
        by simpa [ho, L, R] using hleft 4⟩
  · apply C.hasTopologicalMinor_K33_of_cyclic_alternate_nine_point_C5_overlap_02 f k B
    · exact ⟨by simpa [ho, L, R] using hleft 0,
        by simpa [ho, L, R] using hright 0⟩
    · exact ⟨by simpa [ho, L, R] using hleft 1,
        by simpa [ho, L, R] using hright 1⟩
    · exact ⟨by simpa [ho, L, R] using hright 2,
        by simpa [ho, L, R] using hleft 2⟩
    · exact ⟨by simpa [ho, L, R] using hleft 3,
        by simpa [ho, L, R] using hright 3⟩
    · exact ⟨by simpa [ho, L, R] using hright 4,
        by simpa [ho, L, R] using hleft 4⟩
  · apply C.hasTopologicalMinor_K33_of_cyclic_alternate_nine_point_C5_overlap_02 f k B
    · exact ⟨by simpa [ho, L, R] using hleft 0,
        by simpa [ho, L, R] using hright 0⟩
    · exact ⟨by simpa [ho, L, R] using hleft 1,
        by simpa [ho, L, R] using hright 1⟩
    · exact ⟨by simpa [ho, L, R] using hright 2,
        by simpa [ho, L, R] using hleft 2⟩
    · exact ⟨by simpa [ho, L, R] using hright 3,
        by simpa [ho, L, R] using hleft 3⟩
    · exact ⟨by simpa [ho, L, R] using hright 4,
        by simpa [ho, L, R] using hleft 4⟩
  · apply C.hasTopologicalMinor_K33_of_cyclic_nine_point_C5_overlap_02 f k B
    · exact ⟨by simpa [ho, L, R] using hleft 0,
        by simpa [ho, L, R] using hright 0⟩
    · exact ⟨by simpa [ho, L, R] using hright 1,
        by simpa [ho, L, R] using hleft 1⟩
    · exact ⟨by simpa [ho, L, R] using hright 2,
        by simpa [ho, L, R] using hleft 2⟩
    · exact ⟨by simpa [ho, L, R] using hleft 3,
        by simpa [ho, L, R] using hright 3⟩
    · exact ⟨by simpa [ho, L, R] using hleft 4,
        by simpa [ho, L, R] using hright 4⟩
  · apply C.hasTopologicalMinor_K33_of_cyclic_nine_point_C5_overlap_02 f k B
    · exact ⟨by simpa [ho, L, R] using hleft 0,
        by simpa [ho, L, R] using hright 0⟩
    · exact ⟨by simpa [ho, L, R] using hright 1,
        by simpa [ho, L, R] using hleft 1⟩
    · exact ⟨by simpa [ho, L, R] using hright 2,
        by simpa [ho, L, R] using hleft 2⟩
    · exact ⟨by simpa [ho, L, R] using hright 3,
        by simpa [ho, L, R] using hleft 3⟩
    · exact ⟨by simpa [ho, L, R] using hleft 4,
        by simpa [ho, L, R] using hright 4⟩
  · apply C.hasTopologicalMinor_K33_of_cyclic_alternate_nine_point_C5_overlap_02 f k B
    · exact ⟨by simpa [ho, L, R] using hleft 0,
        by simpa [ho, L, R] using hright 0⟩
    · exact ⟨by simpa [ho, L, R] using hright 1,
        by simpa [ho, L, R] using hleft 1⟩
    · exact ⟨by simpa [ho, L, R] using hright 2,
        by simpa [ho, L, R] using hleft 2⟩
    · exact ⟨by simpa [ho, L, R] using hleft 3,
        by simpa [ho, L, R] using hright 3⟩
    · exact ⟨by simpa [ho, L, R] using hleft 4,
        by simpa [ho, L, R] using hright 4⟩
  · apply C.hasTopologicalMinor_K33_of_cyclic_alternate_nine_point_C5_overlap_02 f k B
    · exact ⟨by simpa [ho, L, R] using hleft 0,
        by simpa [ho, L, R] using hright 0⟩
    · exact ⟨by simpa [ho, L, R] using hright 1,
        by simpa [ho, L, R] using hleft 1⟩
    · exact ⟨by simpa [ho, L, R] using hright 2,
        by simpa [ho, L, R] using hleft 2⟩
    · exact ⟨by simpa [ho, L, R] using hright 3,
        by simpa [ho, L, R] using hleft 3⟩
    · exact ⟨by simpa [ho, L, R] using hleft 4,
        by simpa [ho, L, R] using hright 4⟩
  · apply C.hasTopologicalMinor_K33_of_cyclic_nine_point_C5_overlap_02 f k B
    · exact ⟨by simpa [ho, L, R] using hleft 0,
        by simpa [ho, L, R] using hright 0⟩
    · exact ⟨by simpa [ho, L, R] using hright 1,
        by simpa [ho, L, R] using hleft 1⟩
    · exact ⟨by simpa [ho, L, R] using hright 2,
        by simpa [ho, L, R] using hleft 2⟩
    · exact ⟨by simpa [ho, L, R] using hleft 3,
        by simpa [ho, L, R] using hright 3⟩
    · exact ⟨by simpa [ho, L, R] using hright 4,
        by simpa [ho, L, R] using hleft 4⟩
  · apply C.hasTopologicalMinor_K33_of_cyclic_nine_point_C5_overlap_02 f k B
    · exact ⟨by simpa [ho, L, R] using hleft 0,
        by simpa [ho, L, R] using hright 0⟩
    · exact ⟨by simpa [ho, L, R] using hright 1,
        by simpa [ho, L, R] using hleft 1⟩
    · exact ⟨by simpa [ho, L, R] using hright 2,
        by simpa [ho, L, R] using hleft 2⟩
    · exact ⟨by simpa [ho, L, R] using hright 3,
        by simpa [ho, L, R] using hleft 3⟩
    · exact ⟨by simpa [ho, L, R] using hright 4,
        by simpa [ho, L, R] using hleft 4⟩
  · apply C.hasTopologicalMinor_K33_of_cyclic_alternate_nine_point_C5_overlap_02 f k B
    · exact ⟨by simpa [ho, L, R] using hleft 0,
        by simpa [ho, L, R] using hright 0⟩
    · exact ⟨by simpa [ho, L, R] using hright 1,
        by simpa [ho, L, R] using hleft 1⟩
    · exact ⟨by simpa [ho, L, R] using hright 2,
        by simpa [ho, L, R] using hleft 2⟩
    · exact ⟨by simpa [ho, L, R] using hleft 3,
        by simpa [ho, L, R] using hright 3⟩
    · exact ⟨by simpa [ho, L, R] using hright 4,
        by simpa [ho, L, R] using hleft 4⟩
  · apply C.hasTopologicalMinor_K33_of_cyclic_alternate_nine_point_C5_overlap_02 f k B
    · exact ⟨by simpa [ho, L, R] using hleft 0,
        by simpa [ho, L, R] using hright 0⟩
    · exact ⟨by simpa [ho, L, R] using hright 1,
        by simpa [ho, L, R] using hleft 1⟩
    · exact ⟨by simpa [ho, L, R] using hright 2,
        by simpa [ho, L, R] using hleft 2⟩
    · exact ⟨by simpa [ho, L, R] using hright 3,
        by simpa [ho, L, R] using hleft 3⟩
    · exact ⟨by simpa [ho, L, R] using hright 4,
        by simpa [ho, L, R] using hleft 4⟩

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle

universe u
open _root_.SimpleGraph TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- The single-overlap obstruction does not require any choice of orientation
for the five endpoint pairs. -/
theorem hasTopologicalMinor_K33_of_exact_C5_single_overlap_02_unoriented
    (B : Fin 5 ↪ C.Bridge) (x y : Fin 5 → V)
    (hx : ∀ i, x i ∈ (B i).attachments)
    (hy : ∀ i, y i ∈ (B i).attachments)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates ({x i, y i} : Set V) ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i))
    (h02 : ¬ Disjoint ({x 0, y 0} : Set V) ({x 2, y 2} : Set V))
    (h13 : Disjoint ({x 1, y 1} : Set V) ({x 3, y 3} : Set V))
    (h24 : Disjoint ({x 2, y 2} : Set V) ({x 4, y 4} : Set V))
    (h30 : Disjoint ({x 3, y 3} : Set V) ({x 0, y 0} : Set V))
    (h41 : Disjoint ({x 4, y 4} : Set V) ({x 1, y 1} : Set V)) :
    HasTopologicalMinor G K33 := by
  obtain ⟨x', y', hset, hx', hy', hcommon, hrest, hAlt'⟩ :=
    C.exists_oriented_C5_overlap_02 B x y hx hy hAlt h02
  apply C.hasTopologicalMinor_K33_of_exact_C5_single_overlap_02
    B x' y' hx' hy' hAlt' hcommon hrest
  · simpa only [hset] using h13
  · simpa only [hset] using h24
  · simpa only [hset] using h30
  · simpa only [hset] using h41

/-- If exactly one distance-two pair overlaps, its index and the position
of its shared endpoint are immaterial: the host contains `K₃,₃`.
Every unordered nonconsecutive pair of `C₅` is uniquely `{i, i + 2}`. -/
theorem hasTopologicalMinor_K33_of_exact_C5_unique_overlap
    (B : Fin 5 ↪ C.Bridge) (x y : Fin 5 → V)
    (hx : ∀ i, x i ∈ (B i).attachments)
    (hy : ∀ i, y i ∈ (B i).attachments)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates ({x i, y i} : Set V) ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i))
    (i : Fin 5)
    (hov : ¬ Disjoint ({x i, y i} : Set V) ({x (i + 2), y (i + 2)} : Set V))
    (hdisj : ∀ j : Fin 5, j ≠ i →
      Disjoint ({x j, y j} : Set V) ({x (j + 2), y (j + 2)} : Set V)) :
    HasTopologicalMinor G K33 := by
  let e : Fin 5 ↪ Fin 5 := ⟨fun j => i + j, fun _ _ h => add_left_cancel h⟩
  have he (j : Fin 5) : e (finRotate 5 j) = finRotate 5 (e j) := by
    simp only [e, Function.Embedding.coeFn_mk, finRotate_apply, add_assoc]
  have hAlt' := C.exact_C5_alternation_reindex B x y hAlt e he
  have hd (j : Fin 5) (hj : j ≠ 0) :
      Disjoint ({x (e j), y (e j)} : Set V)
        ({x (e (j + 2)), y (e (j + 2))} : Set V) := by
    have hji : e j ≠ i := by
      intro h
      apply hj
      exact add_left_cancel (show i + j = i + 0 by simpa [e] using h)
    simpa only [e, Function.Embedding.coeFn_mk, add_assoc] using hdisj (e j) hji
  apply C.hasTopologicalMinor_K33_of_exact_C5_single_overlap_02_unoriented
    (e.trans B) (fun j => x (e j)) (fun j => y (e j))
    (fun j => hx (e j)) (fun j => hy (e j)) hAlt'
  · simpa [e] using hov
  · exact hd 1 (by decide)
  · exact hd 2 (by decide)
  · exact hd 3 (by decide)
  · exact hd 4 (by decide)

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle

universe u

open _root_.SimpleGraph TopologicalMinor

variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- The cyclic word `(0/2), 1, 4, (0/3), 4, 2, 3, 1` gives a
subdivision of `K₃,₃`, independently of the cut in the cycle enumeration.

The branch vertices are indexed by `{0, 6, 2}` and `{5, 1, 3}`.
The two composite paths pass through the remaining marked vertices
`4` and `7`, respectively. -/
theorem hasTopologicalMinor_K33_of_cyclic_eight_point_C5_adjacent_overlaps
    (f : Fin 8 ↪o Fin C.walk.length) (k : Fin 8)
    (B : Fin 5 ↪ C.Bridge)
    (h03 : C.vertexAt (f (k + 0)) ∈ (B 0).attachments ∧
      C.vertexAt (f (k + 3)) ∈ (B 0).attachments)
    (h17 : C.vertexAt (f (k + 1)) ∈ (B 1).attachments ∧
      C.vertexAt (f (k + 7)) ∈ (B 1).attachments)
    (h50 : C.vertexAt (f (k + 5)) ∈ (B 2).attachments ∧
      C.vertexAt (f (k + 0)) ∈ (B 2).attachments)
    (h36 : C.vertexAt (f (k + 3)) ∈ (B 3).attachments ∧
      C.vertexAt (f (k + 6)) ∈ (B 3).attachments)
    (h24 : C.vertexAt (f (k + 2)) ∈ (B 4).attachments ∧
      C.vertexAt (f (k + 4)) ∈ (B 4).attachments) :
    HasTopologicalMinor G K33 := by
  classical
  let sh : Fin 8 ↪ Fin 8 :=
    ⟨fun i => k + i, fun _ _ h => add_left_cancel h⟩
  let a : Fin 8 ↪ V :=
    (sh.trans f.toEmbedding).trans C.vertexAt

  have ha (i : Fin 8) : a i ∈ C.vertices :=
    C.vertexAt_mem (f (sh i))
  have hne (i j : Fin 8) (hij : i ≠ j) : a i ≠ a j :=
    a.injective.ne hij
  have hrot (i : Fin 8) :
      finRotate 8 (sh i) = sh (finRotate 8 i) := by
    change finRotate 8 (k + i) = k + finRotate 8 i
    simp only [finRotate_apply, add_assoc]

  let P0 := (B 0).route h03.1 h03.2 (hne 0 3 (by decide))
  let P1 := (B 1).route h17.1 h17.2 (hne 1 7 (by decide))
  let P2 := (B 2).route h50.1 h50.2 (hne 5 0 (by decide))
  let P3 := (B 3).route h36.1 h36.2 (hne 3 6 (by decide))
  let P4 := (B 4).route h24.1 h24.2 (hne 2 4 (by decide))

  have gapC {s : Fin 8} {x : V}
      (hx : ∃ t, C.Gap f s t ∧ C.vertexAt t = x) :
      x ∈ C.vertices := by
    obtain ⟨t, _, rfl⟩ := hx
    exact C.vertexAt_mem t

  have gapN {s : Fin 8} {x : V}
      (hx : ∃ t, C.Gap f s t ∧ C.vertexAt t = x)
      (r : Fin 8) : x ≠ a r := by
    rintro rfl
    obtain ⟨t, ht, he⟩ := hx
    apply C.gap_avoids_marked f s (sh r) ht
    exact C.vertexAt.injective he

  have harc (i : Fin 8) :
      ∃ A : G.Walk (a i) (a (finRotate 8 i)), A.IsPath ∧
        ∀ {x : V}, x ∈ internalVertexSet A →
          ∃ t, C.Gap f (sh i) t ∧ C.vertexAt t = x := by
    have h := C.exists_cyclicGapArc (n := 8) (by decide) f (sh i)
    rw [hrot i] at h
    exact h

  obtain ⟨A01, hA01, hA01loc⟩ :
      ∃ A : G.Walk (a 0) (a 1), A.IsPath ∧
        ∀ {x : V}, x ∈ internalVertexSet A →
          ∃ t, C.Gap f (sh 0) t ∧ C.vertexAt t = x :=
    harc 0
  obtain ⟨A12, hA12, hA12loc⟩ :
      ∃ A : G.Walk (a 1) (a 2), A.IsPath ∧
        ∀ {x : V}, x ∈ internalVertexSet A →
          ∃ t, C.Gap f (sh 1) t ∧ C.vertexAt t = x :=
    harc 1
  obtain ⟨A23, hA23, hA23loc⟩ :
      ∃ A : G.Walk (a 2) (a 3), A.IsPath ∧
        ∀ {x : V}, x ∈ internalVertexSet A →
          ∃ t, C.Gap f (sh 2) t ∧ C.vertexAt t = x :=
    harc 2
  obtain ⟨A45, hA45, hA45loc⟩ :
      ∃ A : G.Walk (a 4) (a 5), A.IsPath ∧
        ∀ {x : V}, x ∈ internalVertexSet A →
          ∃ t, C.Gap f (sh 4) t ∧ C.vertexAt t = x :=
    harc 4
  obtain ⟨A56, hA56, hA56loc⟩ :
      ∃ A : G.Walk (a 5) (a 6), A.IsPath ∧
        ∀ {x : V}, x ∈ internalVertexSet A →
          ∃ t, C.Gap f (sh 5) t ∧ C.vertexAt t = x :=
    harc 5
  obtain ⟨A67, hA67, hA67loc⟩ :
      ∃ A : G.Walk (a 6) (a 7), A.IsPath ∧
        ∀ {x : V}, x ∈ internalVertexSet A →
          ∃ t, C.Gap f (sh 6) t ∧ C.vertexAt t = x :=
    harc 6

  -- Every selected arc lies on the cycle, including an arc across the cut.
  have arcC {i j : Fin 8} (A : G.Walk (a i) (a j))
      (hA : ∀ {x : V}, x ∈ internalVertexSet A →
        ∃ t, C.Gap f (sh i) t ∧ C.vertexAt t = x)
      {x : V} (hx : x ∈ A.support) : x ∈ C.vertices := by
    by_cases hi : x = a i
    · rw [hi]
      exact ha i
    by_cases hj : x = a j
    · rw [hj]
      exact ha j
    exact gapC (hA ⟨hx, hi, hj⟩)

  -- A marked vertex on a selected arc must be one of its endpoints.
  have arcN {i j : Fin 8} (A : G.Walk (a i) (a j))
      (hA : ∀ {x : V}, x ∈ internalVertexSet A →
        ∃ t, C.Gap f (sh i) t ∧ C.vertexAt t = x)
      {r : Fin 8} (hx : a r ∈ A.support) : r = i ∨ r = j := by
    by_cases hi : r = i
    · exact Or.inl hi
    by_cases hj : r = j
    · exact Or.inr hj
    have hxI : a r ∈ internalVertexSet A :=
      ⟨hx, hne r i hi, hne r j hj⟩
    exact (gapN (hA hxI) r rfl).elim

  -- The bridge route from 2 to 4 meets the arc from 4 to 5 only at 4.
  have hP4A45 {x : V}
      (hp : x ∈ P4.walk.support) (hc : x ∈ A45.support) :
      x = a 4 := by
    have hxC := arcC A45 hA45loc hc
    rcases (P4.on_cycle_iff_endpoint hp).mp hxC with h2 | h4
    · subst x
      have hm := arcN A45 hA45loc hc
      exact ((show ¬ ((2 : Fin 8) = 4 ∨ (2 : Fin 8) = 5) by decide) hm).elim
    · exact h4

  let U : G.Walk (a 2) (a 5) := P4.walk.append A45
  have hU : U.IsPath := by
    apply P4.isPath.append_of_common_eq hA45
    intro x hp hc
    exact hP4A45 hp hc

  -- The arc from 6 to 7 meets the reversed route from 7 to 1 only at 7.
  have hA67P1 {x : V}
      (hc : x ∈ A67.support) (hp : x ∈ P1.walk.reverse.support) :
      x = a 7 := by
    have hp' : x ∈ P1.walk.support := by
      simpa only [Walk.support_reverse, List.mem_reverse] using hp
    have hxC := arcC A67 hA67loc hc
    rcases (P1.on_cycle_iff_endpoint hp').mp hxC with h1 | h7
    · subst x
      have hm := arcN A67 hA67loc hc
      exact ((show ¬ ((1 : Fin 8) = 6 ∨ (1 : Fin 8) = 7) by decide) hm).elim
    · exact h7

  let W : G.Walk (a 6) (a 1) := A67.append P1.walk.reverse
  have hW : W.IsPath := by
    apply hA67.append_of_common_eq P1.isPath.reverse
    intro x hc hp
    exact hA67P1 hc hp

  -- The regions are six open cycle gaps, five bridge interiors,
  -- and the two marked vertices used to join composite paths.
  let g : Fin 6 ↪ Fin 8 := ⟨![0, 1, 2, 4, 5, 6], by decide⟩
  let jn : Fin 2 ↪ Fin 8 := ⟨![4, 7], by decide⟩
  let region : (Fin 6 ⊕ (Fin 5 ⊕ Fin 2)) → Set V
    | .inl i => {x | ∃ t, C.Gap f (sh (g i)) t ∧ C.vertexAt t = x}
    | .inr (.inl i) => (B i).interior
    | .inr (.inr i) => {a (jn i)}

  have hregion {s t : Fin 6 ⊕ (Fin 5 ⊕ Fin 2)} {x : V}
      (hs : x ∈ region s) (ht : x ∈ region t) : s = t := by
    rcases s with s | (s | s) <;> rcases t with t | (t | t)
    · obtain ⟨p, hp, hpx⟩ := hs
      obtain ⟨q, hq, hqx⟩ := ht
      have hpq : p = q := C.vertexAt.injective (hpx.trans hqx.symm)
      subst q
      have hst : sh (g s) = sh (g t) := by
        by_contra h
        exact C.gap_disjoint f h hp hq
      have hst' : s = t := g.injective (sh.injective hst)
      subst t
      rfl
    · exact ((B t).interior_not_on_cycle ht (gapC hs)).elim
    · have ht' : x = a (jn t) := ht
      exact (gapN hs (jn t) ht').elim
    · exact ((B s).interior_not_on_cycle hs (gapC ht)).elim
    · have hst : s = t :=
        B.injective (Bridge.eq_of_common_interior hs ht)
      subst t
      rfl
    · have ht' : x = a (jn t) := ht
      have hxC : x ∈ C.vertices := by
        rw [ht']
        exact ha (jn t)
      exact ((B s).interior_not_on_cycle hs hxC).elim
    · have hs' : x = a (jn s) := hs
      exact (gapN ht (jn s) hs').elim
    · have hs' : x = a (jn s) := hs
      have hxC : x ∈ C.vertices := by
        rw [hs']
        exact ha (jn s)
      exact ((B t).interior_not_on_cycle ht hxC).elim
    · have hs' : x = a (jn s) := hs
      have ht' : x = a (jn t) := ht
      have hst : s = t :=
        jn.injective (a.injective (hs'.symm.trans ht'))
      subst t
      rfl

  let ix : Fin 3 ⊕ Fin 3 ↪ Fin 8 :=
    { toFun := Sum.elim ![0, 6, 2] ![5, 1, 3]
      inj' := by decide }
  let b : Fin 3 ⊕ Fin 3 ↪ V := ix.trans a

  have hixjn (z : Fin 3 ⊕ Fin 3) (r : Fin 2) :
      ix z ≠ jn r := by
    rcases z with z | z <;> fin_cases z <;> fin_cases r <;> decide

  have hav (t : Fin 6 ⊕ (Fin 5 ⊕ Fin 2)) {x : V}
      (hx : x ∈ region t) : x ∉ Set.range b := by
    rintro ⟨z, hz⟩
    change a (ix z) = x at hz
    rcases t with t | (t | t)
    · exact (gapN hx (ix z)) hz.symm
    · apply (B t).interior_not_on_cycle hx
      rw [← hz]
      exact ha (ix z)
    · have hx' : x = a (jn t) := hx
      exact hixjn z t (a.injective (hz.trans hx'))

  have hG01 {x : V} (h : x ∈ internalVertexSet A01) :
      x ∈ region (.inl 0) := hA01loc h
  have hG12 {x : V} (h : x ∈ internalVertexSet A12) :
      x ∈ region (.inl 1) := hA12loc h
  have hG23 {x : V} (h : x ∈ internalVertexSet A23) :
      x ∈ region (.inl 2) := hA23loc h
  have hG45 {x : V} (h : x ∈ internalVertexSet A45) :
      x ∈ region (.inl 3) := hA45loc h
  have hG56 {x : V} (h : x ∈ internalVertexSet A56) :
      x ∈ region (.inl 4) := hA56loc h
  have hG67 {x : V} (h : x ∈ internalVertexSet A67) :
      x ∈ region (.inl 5) := hA67loc h

  have hP0 {x : V} (h : x ∈ internalVertexSet P0.walk) :
      x ∈ region (.inr (.inl 0)) :=
    P0.internal_mem x h.1 h.2.1 h.2.2
  have hP1 {x : V} (h : x ∈ internalVertexSet P1.walk) :
      x ∈ region (.inr (.inl 1)) :=
    P1.internal_mem x h.1 h.2.1 h.2.2
  have hP2 {x : V} (h : x ∈ internalVertexSet P2.walk) :
      x ∈ region (.inr (.inl 2)) :=
    P2.internal_mem x h.1 h.2.1 h.2.2
  have hP3 {x : V} (h : x ∈ internalVertexSet P3.walk) :
      x ∈ region (.inr (.inl 3)) :=
    P3.internal_mem x h.1 h.2.1 h.2.2
  have hP4 {x : V} (h : x ∈ internalVertexSet P4.walk) :
      x ∈ region (.inr (.inl 4)) :=
    P4.internal_mem x h.1 h.2.1 h.2.2

  have hJ4 : a 4 ∈ region (.inr (.inr 0)) := rfl
  have hJ7 : a 7 ∈ region (.inr (.inr 1)) := rfl

  -- The first composite path uses only its two component interiors
  -- and the joining vertex 4.
  have hUloc {x : V} (h : x ∈ internalVertexSet U) :
      ∃ t ∈ ({.inl 3, .inr (.inl 4), .inr (.inr 0)} :
        Finset (Fin 6 ⊕ (Fin 5 ⊕ Fin 2))), x ∈ region t := by
    change x ∈ internalVertexSet (P4.walk.append A45) at h
    rcases (Walk.mem_support_append_iff _ _).mp h.1 with hp | hc
    · by_cases h4 : x = a 4
      · exact ⟨.inr (.inr 0), by simp, h4.symm ▸ hJ4⟩
      · exact ⟨.inr (.inl 4), by simp, hP4 ⟨hp, h.2.1, h4⟩⟩
    · by_cases h4 : x = a 4
      · exact ⟨.inr (.inr 0), by simp, h4.symm ▸ hJ4⟩
      · exact ⟨.inl 3, by simp, hG45 ⟨hc, h4, h.2.2⟩⟩

  -- The second composite path similarly uses the joining vertex 7.
  have hWloc {x : V} (h : x ∈ internalVertexSet W) :
      ∃ t ∈ ({.inl 5, .inr (.inl 1), .inr (.inr 1)} :
        Finset (Fin 6 ⊕ (Fin 5 ⊕ Fin 2))), x ∈ region t := by
    change x ∈ internalVertexSet (A67.append P1.walk.reverse) at h
    rcases (Walk.mem_support_append_iff _ _).mp h.1 with hc | hp
    · by_cases h7 : x = a 7
      · exact ⟨.inr (.inr 1), by simp, h7.symm ▸ hJ7⟩
      · exact ⟨.inl 5, by simp, hG67 ⟨hc, h.2.1, h7⟩⟩
    · have hp' : x ∈ P1.walk.support := by
        have hpRev : x ∈ P1.walk.support.reverse :=
          (Walk.support_reverse P1.walk) ▸ hp
        exact List.mem_reverse.mp hpRev
      by_cases h7 : x = a 7
      · exact ⟨.inr (.inr 1), by simp, h7.symm ▸ hJ7⟩
      · exact ⟨.inr (.inl 1), by simp, hP1 ⟨hp', h.2.2, h7⟩⟩

  -- Rows start at 0, 6, 2; columns end at 5, 1, 3.
  let q : ∀ i j : Fin 3, G.Walk (b (.inl i)) (b (.inr j)) :=
    Fin.cases
      (Fin.cases P2.walk.reverse
        (Fin.cases A01 (Fin.cases P0.walk (fun j => j.elim0))))
      (Fin.cases
        (Fin.cases A56.reverse
          (Fin.cases W (Fin.cases P3.walk.reverse (fun j => j.elim0))))
        (Fin.cases
          (Fin.cases U
            (Fin.cases A12.reverse (Fin.cases A23 (fun j => j.elim0))))
          (fun i => i.elim0)))

  let labels : Fin 3 → Fin 3 → Finset (Fin 6 ⊕ (Fin 5 ⊕ Fin 2)) :=
    ![
      ![{.inr (.inl 2)}, {.inl 0}, {.inr (.inl 0)}],
      ![{.inl 4}, {.inl 5, .inr (.inl 1), .inr (.inr 1)},
        {.inr (.inl 3)}],
      ![{.inl 3, .inr (.inl 4), .inr (.inr 0)}, {.inl 1}, {.inl 2}]
    ]

  have hlabels : ∀ i j k l : Fin 3, (i, j) ≠ (k, l) →
      Disjoint (labels i j) (labels k l) := by
    decide

  have hq (i j : Fin 3) : (q i j).IsPath := by
    fin_cases i <;> fin_cases j
    · exact P2.isPath.reverse
    · exact hA01
    · exact P0.isPath
    · exact hA56.reverse
    · exact hW
    · exact P3.isPath.reverse
    · exact hU
    · exact hA12.reverse
    · exact hA23

  have hloc (i j : Fin 3) {x : V}
      (h : x ∈ internalVertexSet (q i j)) :
      ∃ t ∈ labels i j, x ∈ region t := by
    fin_cases i <;> fin_cases j
    · change x ∈ internalVertexSet P2.walk.reverse at h
      rw [internalVertexSet_reverse] at h
      exact ⟨.inr (.inl 2), by simp [labels], hP2 h⟩
    · exact ⟨.inl 0, by simp [labels], hG01 h⟩
    · exact ⟨.inr (.inl 0), by simp [labels], hP0 h⟩
    · change x ∈ internalVertexSet A56.reverse at h
      rw [internalVertexSet_reverse] at h
      exact ⟨.inl 4, by simp [labels], hG56 h⟩
    · exact hWloc h
    · change x ∈ internalVertexSet P3.walk.reverse at h
      rw [internalVertexSet_reverse] at h
      exact ⟨.inr (.inl 3), by simp [labels], hP3 h⟩
    · exact hUloc h
    · change x ∈ internalVertexSet A12.reverse at h
      rw [internalVertexSet_reverse] at h
      exact ⟨.inl 1, by simp [labels], hG12 h⟩
    · exact ⟨.inl 2, by simp [labels], hG23 h⟩

  have havoid (i j : Fin 3) {x : V}
      (h : x ∈ internalVertexSet (q i j)) :
      x ∉ Set.range b := by
    obtain ⟨t, _, ht⟩ := hloc i j h
    exact hav t ht

  have hd (i j k l : Fin 3) (hne' : (i, j) ≠ (k, l)) :
      Disjoint (internalVertexSet (q i j))
        (internalVertexSet (q k l)) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨t, ht, htx⟩ := hloc i j hx
    obtain ⟨u, hu, hux⟩ := hloc k l hy
    have htu : t ≠ u := by
      rintro rfl
      exact Finset.disjoint_left.mp (hlabels i j k l hne') ht hu
    exact htu (hregion htx hux)

  exact ⟨Model.ofBipartitePaths b q hq
    (fun i j _ h => havoid i j h) hd⟩

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle

universe u
open _root_.SimpleGraph TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- With the `02` overlap chosen as the first marked point, two
nonadjacent overlaps `02` and `13` have only the two expected
eight-point linear orders.

Unlike the previous finite-rank classifier, this proof uses only
the ordinary linear order on cycle positions. -/
theorem five_pair_C5_order_of_two_nonadjacent_overlaps
    (l r : Fin 5 → Fin C.walk.length)
    (hlr : ∀ i, l i < r i)
    (h02 : l 0 = l 2)
    (hmin : ∀ i, l 0 ≤ l i)
    (h13 :
      ¬ Disjoint
        ({C.vertexAt (l 1), C.vertexAt (r 1)} : Set V)
        ({C.vertexAt (l 3), C.vertexAt (r 3)} : Set V))
    (h03 :
      l 0 ≠ l 3 ∧ l 0 ≠ r 3 ∧
      r 0 ≠ l 3 ∧ r 0 ≠ r 3)
    (h24 :
      l 2 ≠ l 4 ∧ l 2 ≠ r 4 ∧
      r 2 ≠ l 4 ∧ r 2 ≠ r 4)
    (h14 :
      l 1 ≠ l 4 ∧ l 1 ≠ r 4 ∧
      r 1 ≠ l 4 ∧ r 1 ≠ r 4)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates
          {C.vertexAt (l i), C.vertexAt (r i)}
          {C.vertexAt (l j), C.vertexAt (r j)} ↔
        finRotate 5 i = j ∨ finRotate 5 j = i)) :
    (l 0 < l 1 ∧
      l 1 < l 4 ∧
      l 4 < r 0 ∧
      r 0 < l 3 ∧
      l 3 < r 4 ∧
      r 4 < r 2 ∧
      r 2 < r 3 ∧
      r 3 = r 1) ∨
    (l 0 < l 1 ∧
      l 1 = l 3 ∧
      l 3 < r 2 ∧
      r 2 < l 4 ∧
      l 4 < r 3 ∧
      r 3 < r 0 ∧
      r 0 < r 4 ∧
      r 4 < r 1) := by
  classical

  have cross (i j : Fin 5) (hij : i ≠ j)
      (hc : finRotate 5 i = j ∨ finRotate 5 j = i) :
      (l i < l j ∧ l j < r i ∧ r i < r j) ∨
      (l j < l i ∧ l i < r j ∧ r j < r i) :=
    (C.alternates_pairs_iff
      (l i) (r i) (l j) (r j) (hlr i) (hlr j)).1
      ((hAlt i j hij).2 hc)

  have noncross (i j : Fin 5) (hij : i ≠ j)
      (hc : ¬ (finRotate 5 i = j ∨ finRotate 5 j = i)) :
      ¬ ((l i < l j ∧ l j < r i ∧ r i < r j) ∨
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

  have nc03 := noncross 0 3 (by decide) (by decide)
  have nc14 := noncross 1 4 (by decide) (by decide)
  have nc24 := noncross 2 4 (by decide) (by decide)

  have c01' :
      l 0 < l 1 ∧ l 1 < r 0 ∧ r 0 < r 1 := by
    rcases c01 with h | h
    · exact h
    · have hm := hmin 1
      omega

  have c12' :
      l 2 < l 1 ∧ l 1 < r 2 ∧ r 2 < r 1 := by
    rcases c12 with h | h
    · have hm := hmin 1
      omega
    · exact h

  have c23' :
      l 2 < l 3 ∧ l 3 < r 2 ∧ r 2 < r 3 := by
    rcases c23 with h | h
    · exact h
    · have hm := hmin 3
      omega

  have c04' :
      l 0 < l 4 ∧ l 4 < r 0 ∧ r 0 < r 4 := by
    rcases c04 with h | h
    · exact h
    · have hm := hmin 4
      omega

  have h13eq :
      l 1 = l 3 ∨ l 1 = r 3 ∨
      r 1 = l 3 ∨ r 1 = r 3 := by
    rcases exists_common_endpoint_of_not_disjoint_pair h13 with
      h | h | h | h
    · exact Or.inl (C.vertexAt.injective h)
    · exact Or.inr (Or.inl (C.vertexAt.injective h))
    · exact Or.inr (Or.inr (Or.inl (C.vertexAt.injective h)))
    · exact Or.inr (Or.inr (Or.inr (C.vertexAt.injective h)))

  rcases c34 with c34 | c34

  · -- Reflected order; the `13` overlap is their common left endpoint.
    have hr2l4 : r 2 < l 4 := by
      by_contra h
      have hl4r2 : l 4 < r 2 := by
        have hn := h24.2.2.1
        omega
      exact nc24 (Or.inl ⟨by omega, hl4r2, by omega⟩)

    have hr3r0 : r 3 < r 0 := by
      by_contra h
      have hr0r3 : r 0 < r 3 := by
        have hn := h03.2.2.2
        omega
      exact nc03 (Or.inl ⟨by omega, by omega, hr0r3⟩)

    have hr4r1 : r 4 < r 1 := by
      by_contra h
      have hr1r4 : r 1 < r 4 := by
        have hn := h14.2.2.2
        omega
      exact nc14 (Or.inl ⟨by omega, by omega, hr1r4⟩)

    have hl13 : l 1 = l 3 := by
      rcases h13eq with h | h | h | h
      · exact h
      · omega
      · omega
      · omega

    exact Or.inr
      ⟨c01'.1, hl13, c23'.2.1, hr2l4,
       c34.2.1, hr3r0, c04'.2.2, hr4r1⟩

  · -- Standard order; the `13` overlap is their common right endpoint.
    have hr0l3 : r 0 < l 3 := by
      by_contra h
      have hl3r0 : l 3 < r 0 := by
        have hn := h03.2.2.1
        omega
      exact nc03 (Or.inl ⟨by omega, hl3r0, by omega⟩)

    have hr4r2 : r 4 < r 2 := by
      by_contra h
      have hr2r4 : r 2 < r 4 := by
        have hn := h24.2.2.2
        omega
      exact nc24 (Or.inl ⟨by omega, by omega, hr2r4⟩)

    have hl1l4 : l 1 < l 4 := by
      by_contra h
      have hl4l1 : l 4 < l 1 := by
        have hn := h14.1
        omega
      exact nc14 (Or.inr ⟨hl4l1, by omega, by omega⟩)

    have hr13 : r 3 = r 1 := by
      rcases h13eq with h | h | h | h
      · omega
      · omega
      · omega
      · exact h.symm

    exact Or.inl
      ⟨c01'.1, hl1l4, c04'.2.1, hr0l3,
       c34.2.1, hr4r2, c23'.2.2, hr13⟩

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle

universe u
open _root_.SimpleGraph TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- The cyclic nonadjacent two-overlap word
`(0/2),1,4,0,3,4,2,(3/1)` contains a subdivision of `K₃,₃`. -/
theorem hasTopologicalMinor_K33_of_cyclic_eight_point_C5_nonadjacent_overlaps
    (f : Fin 8 ↪o Fin C.walk.length) (k : Fin 8)
    (B : Fin 5 ↪ C.Bridge)
    (h03 : C.vertexAt (f (k + 0)) ∈ (B 0).attachments ∧
      C.vertexAt (f (k + 3)) ∈ (B 0).attachments)
    (h17 : C.vertexAt (f (k + 1)) ∈ (B 1).attachments ∧
      C.vertexAt (f (k + 7)) ∈ (B 1).attachments)
    (h60 : C.vertexAt (f (k + 6)) ∈ (B 2).attachments ∧
      C.vertexAt (f (k + 0)) ∈ (B 2).attachments)
    (h47 : C.vertexAt (f (k + 4)) ∈ (B 3).attachments ∧
      C.vertexAt (f (k + 7)) ∈ (B 3).attachments)
    (h25 : C.vertexAt (f (k + 2)) ∈ (B 4).attachments ∧
      C.vertexAt (f (k + 5)) ∈ (B 4).attachments) :
    HasTopologicalMinor G K33 := by
  classical

  let sh : Fin 8 ↪ Fin 8 :=
    ⟨fun i => k + i, fun _ _ h => add_left_cancel h⟩
  let a : Fin 8 ↪ V :=
    (sh.trans f.toEmbedding).trans C.vertexAt

  have ha (i : Fin 8) : a i ∈ C.vertices :=
    C.vertexAt_mem (f (sh i))
  have hne (i j : Fin 8) (h : i ≠ j) : a i ≠ a j :=
    a.injective.ne h
  have hrot (i : Fin 8) :
      finRotate 8 (sh i) = sh (finRotate 8 i) := by
    change finRotate 8 (k + i) = k + finRotate 8 i
    simp only [finRotate_apply, add_assoc]

  let P0 := (B 0).route h03.1 h03.2 (hne 0 3 (by decide))
  let Q1 := (B 1).route h17.2 h17.1 (hne 7 1 (by decide))
  let P2 := (B 2).route h60.1 h60.2 (hne 6 0 (by decide))
  let P3 := (B 3).route h47.1 h47.2 (hne 4 7 (by decide))
  let P4 := (B 4).route h25.1 h25.2 (hne 2 5 (by decide))

  have gapC {s : Fin 8} {x : V}
      (h : ∃ t, C.Gap f s t ∧ C.vertexAt t = x) :
      x ∈ C.vertices := by
    obtain ⟨t, _, rfl⟩ := h
    exact C.vertexAt_mem t

  have gapN {s : Fin 8} {x : V}
      (h : ∃ t, C.Gap f s t ∧ C.vertexAt t = x)
      (r : Fin 8) : x ≠ a r := by
    rintro rfl
    obtain ⟨t, ht, he⟩ := h
    exact C.gap_avoids_marked f s (sh r) ht
      (C.vertexAt.injective he)

  have harc (i : Fin 8) :
      ∃ A : G.Walk (a i) (a (finRotate 8 i)),
        A.IsPath ∧
        ∀ {x}, x ∈ internalVertexSet A →
          ∃ t, C.Gap f (sh i) t ∧ C.vertexAt t = x := by
    have h := C.exists_cyclicGapArc (n := 8) (by decide) f (sh i)
    rw [hrot i] at h
    exact h

  obtain ⟨A01, hA01, hA01l⟩ := harc 0
  obtain ⟨A12, hA12, hA12l⟩ := harc 1
  obtain ⟨A23, hA23, hA23l⟩ := harc 2
  obtain ⟨A34, hA34, hA34l⟩ := harc 3
  obtain ⟨A45, hA45, hA45l⟩ := harc 4
  obtain ⟨A56, hA56, hA56l⟩ := harc 5

  have revSupport {u v : V} (W : G.Walk u v) {x : V}
      (h : x ∈ W.reverse.support) : x ∈ W.support := by
    rw [Walk.support_reverse] at h
    exact List.mem_reverse.mp h

  have arcC {i j : Fin 8} (A : G.Walk (a i) (a j))
      (hA : ∀ {x}, x ∈ internalVertexSet A →
        ∃ t, C.Gap f (sh i) t ∧ C.vertexAt t = x)
      {x} (hx : x ∈ A.support) : x ∈ C.vertices := by
    by_cases hi : x = a i
    · simpa [hi] using ha i
    by_cases hj : x = a j
    · simpa [hj] using ha j
    exact gapC (hA ⟨hx, hi, hj⟩)

  have arcN {i j : Fin 8} (A : G.Walk (a i) (a j))
      (hA : ∀ {x}, x ∈ internalVertexSet A →
        ∃ t, C.Gap f (sh i) t ∧ C.vertexAt t = x)
      {r : Fin 8} (hx : a r ∈ A.support) :
      r = i ∨ r = j := by
    by_cases hi : r = i
    · exact Or.inl hi
    by_cases hj : r = j
    · exact Or.inr hj
    exact (gapN
      (hA ⟨hx, hne r i hi, hne r j hj⟩) r rfl).elim

  have hP2A56 {x : V}
      (hp : x ∈ P2.walk.reverse.support)
      (hc : x ∈ A56.reverse.support) :
      x = a 6 := by
    have hp' : x ∈ P2.walk.support := revSupport P2.walk hp
    have hc' : x ∈ A56.support := revSupport A56 hc
    rcases
        (P2.on_cycle_iff_endpoint hp').mp
          (arcC A56 hA56l hc') with h6 | h0
    · exact h6
    · subst x
      exact
        ((show ¬ ((0 : Fin 8) = 5 ∨ (0 : Fin 8) = 6) by decide)
          (arcN A56 hA56l hc')).elim

  let U := P2.walk.reverse.append A56.reverse
  have hU : U.IsPath := by
    apply P2.isPath.reverse.append_of_common_eq hA56.reverse
    exact fun x hp hc => hP2A56 hp hc

  have h31 : B 3 ≠ B 1 :=
    fun h => (show (3 : Fin 5) ≠ 1 by decide) (B.injective h)

  let W := P3.walk.append Q1.walk
  have hW : W.IsPath :=
    P3.append_isPath_of_common_endpoint Q1 h31
      (hne 4 1 (by decide))

  let g : Fin 6 ↪ Fin 8 := ⟨![0, 1, 2, 3, 4, 5], by decide⟩
  let jn : Fin 2 ↪ Fin 8 := ⟨![6, 7], by decide⟩

  let region : Fin 6 ⊕ (Fin 5 ⊕ Fin 2) → Set V
    | .inl i =>
        {x | ∃ t, C.Gap f (sh (g i)) t ∧ C.vertexAt t = x}
    | .inr (.inl i) => (B i).interior
    | .inr (.inr i) => {a (jn i)}

  have hregion {s t : Fin 6 ⊕ (Fin 5 ⊕ Fin 2)} {x : V}
      (hs : x ∈ region s) (ht : x ∈ region t) :
      s = t := by
    rcases s with s | (s | s) <;>
      rcases t with t | (t | t)
    · obtain ⟨p, hp, hpx⟩ := hs
      obtain ⟨q, hq, hqx⟩ := ht
      have hpq : p = q :=
        C.vertexAt.injective (hpx.trans hqx.symm)
      subst q
      have hst : sh (g s) = sh (g t) := by
        by_contra h
        exact C.gap_disjoint f h hp hq
      have : s = t := g.injective (sh.injective hst)
      subst t
      rfl
    · exact ((B t).interior_not_on_cycle ht (gapC hs)).elim
    · have ht' : x = a (jn t) := by simpa using ht
      exact ((gapN hs (jn t)) ht').elim
    · exact ((B s).interior_not_on_cycle hs (gapC ht)).elim
    · have hst : s = t :=
        B.injective (Bridge.eq_of_common_interior hs ht)
      subst t
      rfl
    · have ht' : x = a (jn t) := by simpa using ht
      have hxC : x ∈ C.vertices := by
        rw [ht']
        exact ha (jn t)
      exact ((B s).interior_not_on_cycle hs hxC).elim
    · have hs' : x = a (jn s) := by simpa using hs
      exact ((gapN ht (jn s)) hs').elim
    · have hs' : x = a (jn s) := by simpa using hs
      have hxC : x ∈ C.vertices := by
        rw [hs']
        exact ha (jn s)
      exact ((B t).interior_not_on_cycle ht hxC).elim
    · have hs' : x = a (jn s) := by simpa using hs
      have ht' : x = a (jn t) := by simpa using ht
      have : s = t :=
        jn.injective (a.injective (hs'.symm.trans ht'))
      subst t
      rfl

  let ix : Fin 3 ⊕ Fin 3 ↪ Fin 8 :=
    { toFun := Sum.elim ![2, 0, 4] ![1, 3, 5]
      inj' := by decide }
  let b : Fin 3 ⊕ Fin 3 ↪ V := ix.trans a

  have hixjn (z : Fin 3 ⊕ Fin 3) (r : Fin 2) :
      ix z ≠ jn r := by
    rcases z with z | z <;>
      fin_cases z <;> fin_cases r <;> decide

  have hav (t : Fin 6 ⊕ (Fin 5 ⊕ Fin 2)) {x}
      (hx : x ∈ region t) :
      x ∉ Set.range b := by
    rintro ⟨z, hz⟩
    change a (ix z) = x at hz
    rcases t with t | (t | t)
    · exact (gapN hx (ix z)) hz.symm
    · exact (B t).interior_not_on_cycle hx (hz ▸ ha (ix z))
    · have hx' : x = a (jn t) := by simpa using hx
      exact hixjn z t (a.injective (hz.trans hx'))

  have hG01 {x} (h : x ∈ internalVertexSet A01) :
      x ∈ region (.inl 0) := hA01l h
  have hG12 {x} (h : x ∈ internalVertexSet A12) :
      x ∈ region (.inl 1) := hA12l h
  have hG23 {x} (h : x ∈ internalVertexSet A23) :
      x ∈ region (.inl 2) := hA23l h
  have hG34 {x} (h : x ∈ internalVertexSet A34) :
      x ∈ region (.inl 3) := hA34l h
  have hG45 {x} (h : x ∈ internalVertexSet A45) :
      x ∈ region (.inl 4) := hA45l h
  have hG56 {x} (h : x ∈ internalVertexSet A56) :
      x ∈ region (.inl 5) := hA56l h

  have hP0 {x} (h : x ∈ internalVertexSet P0.walk) :
      x ∈ region (.inr (.inl 0)) :=
    P0.internal_mem x h.1 h.2.1 h.2.2
  have hQ1 {x} (h : x ∈ internalVertexSet Q1.walk) :
      x ∈ region (.inr (.inl 1)) :=
    Q1.internal_mem x h.1 h.2.1 h.2.2
  have hP2 {x} (h : x ∈ internalVertexSet P2.walk) :
      x ∈ region (.inr (.inl 2)) :=
    P2.internal_mem x h.1 h.2.1 h.2.2
  have hP3 {x} (h : x ∈ internalVertexSet P3.walk) :
      x ∈ region (.inr (.inl 3)) :=
    P3.internal_mem x h.1 h.2.1 h.2.2
  have hP4 {x} (h : x ∈ internalVertexSet P4.walk) :
      x ∈ region (.inr (.inl 4)) :=
    P4.internal_mem x h.1 h.2.1 h.2.2

  have hJ6 : a 6 ∈ region (.inr (.inr 0)) := rfl
  have hJ7 : a 7 ∈ region (.inr (.inr 1)) := rfl

  have hUloc {x} (h : x ∈ internalVertexSet U) :
      ∃ t ∈
        ({.inl 5, .inr (.inl 2), .inr (.inr 0)} :
          Finset (Fin 6 ⊕ (Fin 5 ⊕ Fin 2))),
        x ∈ region t := by
    change
      x ∈ internalVertexSet
        (P2.walk.reverse.append A56.reverse) at h
    rcases (Walk.mem_support_append_iff _ _).mp h.1 with hp | hc
    · have hp' : x ∈ P2.walk.support := revSupport P2.walk hp
      by_cases h6 : x = a 6
      · exact ⟨.inr (.inr 0), by simp, h6.symm ▸ hJ6⟩
      · exact
          ⟨.inr (.inl 2), by simp,
            hP2 ⟨hp', h6, h.2.1⟩⟩
    · have hc' : x ∈ A56.support := revSupport A56 hc
      by_cases h6 : x = a 6
      · exact ⟨.inr (.inr 0), by simp, h6.symm ▸ hJ6⟩
      · exact
          ⟨.inl 5, by simp,
            hG56 ⟨hc', h.2.2, h6⟩⟩

  have hWloc {x} (h : x ∈ internalVertexSet W) :
      ∃ t ∈
        ({.inr (.inl 1), .inr (.inl 3), .inr (.inr 1)} :
          Finset (Fin 6 ⊕ (Fin 5 ⊕ Fin 2))),
        x ∈ region t := by
    change
      x ∈ internalVertexSet
        (P3.walk.append Q1.walk) at h
    rcases (Walk.mem_support_append_iff _ _).mp h.1 with h3 | h1
    · by_cases h7 : x = a 7
      · exact ⟨.inr (.inr 1), by simp, h7.symm ▸ hJ7⟩
      · exact
          ⟨.inr (.inl 3), by simp,
            hP3 ⟨h3, h.2.1, h7⟩⟩
    · by_cases h7 : x = a 7
      · exact ⟨.inr (.inr 1), by simp, h7.symm ▸ hJ7⟩
      · exact
          ⟨.inr (.inl 1), by simp,
            hQ1 ⟨h1, h7, h.2.2⟩⟩

  let q : ∀ i j : Fin 3,
      G.Walk (b (.inl i)) (b (.inr j)) :=
    Fin.cases
      (Fin.cases A12.reverse
        (Fin.cases A23
          (Fin.cases P4.walk (fun j => j.elim0))))
      (Fin.cases
        (Fin.cases A01
          (Fin.cases P0.walk
            (Fin.cases U (fun j => j.elim0))))
        (Fin.cases
          (Fin.cases W
            (Fin.cases A34.reverse
              (Fin.cases A45 (fun j => j.elim0))))
          (fun i => i.elim0)))

  let labels :
      Fin 3 → Fin 3 →
        Finset (Fin 6 ⊕ (Fin 5 ⊕ Fin 2)) :=
    ![
      ![{.inl 1}, {.inl 2}, {.inr (.inl 4)}],
      ![{.inl 0}, {.inr (.inl 0)},
        {.inl 5, .inr (.inl 2), .inr (.inr 0)}],
      ![{.inr (.inl 1), .inr (.inl 3), .inr (.inr 1)},
        {.inl 3}, {.inl 4}]
    ]

  have hlabels :
      ∀ i j k l : Fin 3, (i, j) ≠ (k, l) →
        Disjoint (labels i j) (labels k l) := by
    decide

  have hq (i j : Fin 3) : (q i j).IsPath := by
    fin_cases i <;> fin_cases j
    · exact hA12.reverse
    · exact hA23
    · exact P4.isPath
    · exact hA01
    · exact P0.isPath
    · exact hU
    · exact hW
    · exact hA34.reverse
    · exact hA45

  have hloc (i j : Fin 3) {x}
      (h : x ∈ internalVertexSet (q i j)) :
      ∃ t ∈ labels i j, x ∈ region t := by
    fin_cases i <;> fin_cases j
    · change x ∈ internalVertexSet A12.reverse at h
      rw [internalVertexSet_reverse] at h
      exact ⟨.inl 1, by simp [labels], hG12 h⟩
    · exact ⟨.inl 2, by simp [labels], hG23 h⟩
    · exact ⟨.inr (.inl 4), by simp [labels], hP4 h⟩
    · exact ⟨.inl 0, by simp [labels], hG01 h⟩
    · exact ⟨.inr (.inl 0), by simp [labels], hP0 h⟩
    · exact hUloc h
    · exact hWloc h
    · change x ∈ internalVertexSet A34.reverse at h
      rw [internalVertexSet_reverse] at h
      exact ⟨.inl 3, by simp [labels], hG34 h⟩
    · exact ⟨.inl 4, by simp [labels], hG45 h⟩

  have havoid (i j : Fin 3) {x}
      (h : x ∈ internalVertexSet (q i j)) :
      x ∉ Set.range b := by
    obtain ⟨t, _, ht⟩ := hloc i j h
    exact hav t ht

  have hd (i j k l : Fin 3)
      (hne' : (i, j) ≠ (k, l)) :
      Disjoint
        (internalVertexSet (q i j))
        (internalVertexSet (q k l)) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨t, ht, htx⟩ := hloc i j hx
    obtain ⟨s, hs, hsx⟩ := hloc k l hy
    have hts : t ≠ s := by
      rintro rfl
      exact
        Finset.disjoint_left.mp
          (hlabels i j k l hne') ht hs
    exact hts (hregion htx hsx)

  exact
    ⟨Model.ofBipartitePaths b q hq
      (fun i j _ h => havoid i j h) hd⟩

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle

universe u

open _root_.SimpleGraph
open TopologicalMinor

variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-!
## Two overlaps in a five-cycle

Start at the common endpoint of pairs `0` and `2`. The second overlap joins either
pairs `0` and `3` or pairs `1` and `3`. Alternation and nonalternation give the
endpoint orders for the two eight-point K₃,₃ models.
-/

/-- With the `02` overlap chosen as the first marked point, an additional
overlap between pairs `0` and `3` has exactly two possible eight-point
linear orders.

The two alternatives are reflections of each other.  In the first one the
second overlap is `r 0 = l 3`; in the second it is `r 3 = r 0`.

This is the adjacent counterpart of
`five_pair_C5_order_of_two_nonadjacent_overlaps`. -/
theorem five_pair_C5_order_of_two_adjacent_overlaps
    (l r : Fin 5 → Fin C.walk.length)
    (hlr : ∀ i, l i < r i)
    (h02 : l 0 = l 2)
    (hmin : ∀ i, l 0 ≤ l i)
    (h03 :
      ¬ Disjoint
        ({C.vertexAt (l 0), C.vertexAt (r 0)} : Set V)
        ({C.vertexAt (l 3), C.vertexAt (r 3)} : Set V))
    (h13 :
      l 1 ≠ l 3 ∧ l 1 ≠ r 3 ∧
      r 1 ≠ l 3 ∧ r 1 ≠ r 3)
    (h24 :
      l 2 ≠ l 4 ∧ l 2 ≠ r 4 ∧
      r 2 ≠ l 4 ∧ r 2 ≠ r 4)
    (h14 :
      l 1 ≠ l 4 ∧ l 1 ≠ r 4 ∧
      r 1 ≠ l 4 ∧ r 1 ≠ r 4)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates
          {C.vertexAt (l i), C.vertexAt (r i)}
          {C.vertexAt (l j), C.vertexAt (r j)} ↔
        finRotate 5 i = j ∨ finRotate 5 j = i)) :
    (l 0 < l 1 ∧
      l 1 < l 4 ∧
      l 4 < r 0 ∧
      r 0 = l 3 ∧
      l 3 < r 4 ∧
      r 4 < r 2 ∧
      r 2 < r 3 ∧
      r 3 < r 1) ∨
    (l 0 < l 1 ∧
      l 1 < l 3 ∧
      l 3 < r 2 ∧
      r 2 < l 4 ∧
      l 4 < r 3 ∧
      r 3 = r 0 ∧
      r 0 < r 4 ∧
      r 4 < r 1) := by
  classical

  have cross (i j : Fin 5) (hij : i ≠ j)
      (hc : finRotate 5 i = j ∨ finRotate 5 j = i) :
      (l i < l j ∧ l j < r i ∧ r i < r j) ∨
      (l j < l i ∧ l i < r j ∧ r j < r i) :=
    (C.alternates_pairs_iff
      (l i) (r i) (l j) (r j)
      (hlr i) (hlr j)).1
      ((hAlt i j hij).2 hc)

  have noncross (i j : Fin 5) (hij : i ≠ j)
      (hc : ¬ (finRotate 5 i = j ∨ finRotate 5 j = i)) :
      ¬ ((l i < l j ∧ l j < r i ∧ r i < r j) ∨
         (l j < l i ∧ l i < r j ∧ r j < r i)) := by
    intro h
    exact hc
      ((hAlt i j hij).1
        ((C.alternates_pairs_iff
          (l i) (r i) (l j) (r j)
          (hlr i) (hlr j)).2 h))

  have c01 := cross 0 1 (by decide) (by decide)
  have c12 := cross 1 2 (by decide) (by decide)
  have c23 := cross 2 3 (by decide) (by decide)
  have c34 := cross 3 4 (by decide) (by decide)
  have c04 := cross 0 4 (by decide) (by decide)

  have nc13 := noncross 1 3 (by decide) (by decide)
  have nc14 := noncross 1 4 (by decide) (by decide)
  have nc24 := noncross 2 4 (by decide) (by decide)

  have c01' :
      l 0 < l 1 ∧ l 1 < r 0 ∧ r 0 < r 1 := by
    rcases c01 with h | h
    · exact h
    · have hm := hmin 1
      omega

  have c12' :
      l 2 < l 1 ∧ l 1 < r 2 ∧ r 2 < r 1 := by
    rcases c12 with h | h
    · have hm := hmin 1
      omega
    · exact h

  have c23' :
      l 2 < l 3 ∧ l 3 < r 2 ∧ r 2 < r 3 := by
    rcases c23 with h | h
    · exact h
    · have hm := hmin 3
      omega

  have c04' :
      l 0 < l 4 ∧ l 4 < r 0 ∧ r 0 < r 4 := by
    rcases c04 with h | h
    · exact h
    · have hm := hmin 4
      omega

  have h03eq :
      l 0 = l 3 ∨ l 0 = r 3 ∨
      r 0 = l 3 ∨ r 0 = r 3 := by
    rcases exists_common_endpoint_of_not_disjoint_pair h03 with
      h | h | h | h
    · exact Or.inl (C.vertexAt.injective h)
    · exact Or.inr (Or.inl (C.vertexAt.injective h))
    · exact Or.inr
        (Or.inr
          (Or.inl (C.vertexAt.injective h)))
    · exact Or.inr
        (Or.inr
          (Or.inr (C.vertexAt.injective h)))

  rcases c34 with c34 | c34

  · /-
    l₃ < l₄ < r₃ < r₄.

    Since pair 0 overlaps pair 3, the common point cannot be l₀:
    l₀ = l₂ lies strictly before l₃.  Nor can it be l₃ = r₀,
    because l₃ < l₄ < r₀ from pair 0--4.  Hence r₃ = r₀.
    -/

    have hr2l4 : r 2 < l 4 := by
      by_contra h
      have hl4r2 : l 4 < r 2 := by
        have hn := h24.2.2.1
        omega
      exact nc24
        (Or.inl
          ⟨by omega, hl4r2, by omega⟩)

    have hl1l3 : l 1 < l 3 := by
      by_contra h
      have hl3l1 : l 3 < l 1 := by
        have hn := h13.1
        omega
      exact nc13
        (Or.inr
          ⟨hl3l1, by omega, by omega⟩)

    have hr4r1 : r 4 < r 1 := by
      by_contra h
      have hr1r4 : r 1 < r 4 := by
        have hn := h14.2.2.2
        omega
      exact nc14
        (Or.inl
          ⟨by omega, by omega, hr1r4⟩)

    have hr30 : r 3 = r 0 := by
      rcases h03eq with h | h | h | h
      · omega
      · omega
      · omega
      · exact h.symm

    exact Or.inr
      ⟨c01'.1,
       hl1l3,
       c23'.2.1,
       hr2l4,
       c34.2.1,
       hr30,
       c04'.2.2,
       hr4r1⟩

  · /-
    l₄ < l₃ < r₄ < r₃.

    Here the only possible common endpoint of pairs 0 and 3 is
    r₀ = l₃.
    -/

    have hl1l4 : l 1 < l 4 := by
      by_contra h
      have hl4l1 : l 4 < l 1 := by
        have hn := h14.1
        omega
      exact nc14
        (Or.inr
          ⟨hl4l1, by omega, by omega⟩)

    have hr4r2 : r 4 < r 2 := by
      by_contra h
      have hr2r4 : r 2 < r 4 := by
        have hn := h24.2.2.2
        omega
      exact nc24
        (Or.inl
          ⟨by omega, by omega, hr2r4⟩)

    have hr3r1 : r 3 < r 1 := by
      by_contra h
      have hr1r3 : r 1 < r 3 := by
        have hn := h13.2.2.2
        omega
      exact nc13
        (Or.inl
          ⟨by omega, by omega, hr1r3⟩)

    have hr03 : r 0 = l 3 := by
      rcases h03eq with h | h | h | h
      · omega
      · omega
      · exact h
      · omega

    exact Or.inl
      ⟨c01'.1,
       hl1l4,
       c04'.2.1,
       hr03,
       c34.2.1,
       hr4r2,
       c23'.2.2,
       hr3r1⟩

/-- The shared-minimum adjacent two-overlap configuration contains a
subdivision of `K₃,₃`.

Both possible orders are reduced to the already constructed cyclic
eight-point model.  The reflected order uses the dihedral relabelling
`0 ↦ 0`, `1 ↦ 4`, `2 ↦ 3`, `3 ↦ 2`, `4 ↦ 1`, and starts the cyclic
word at position `5`. -/
theorem hasTopologicalMinor_K33_of_shared_minimal_C5_two_adjacent_overlaps
    (B : Fin 5 ↪ C.Bridge)
    (l r : Fin 5 → Fin C.walk.length)
    (hlr : ∀ i, l i < r i)
    (h02 : l 0 = l 2)
    (hmin : ∀ i, l 0 ≤ l i)
    (h03 :
      ¬ Disjoint
        ({C.vertexAt (l 0), C.vertexAt (r 0)} : Set V)
        ({C.vertexAt (l 3), C.vertexAt (r 3)} : Set V))
    (h13 :
      l 1 ≠ l 3 ∧ l 1 ≠ r 3 ∧
      r 1 ≠ l 3 ∧ r 1 ≠ r 3)
    (h24 :
      l 2 ≠ l 4 ∧ l 2 ≠ r 4 ∧
      r 2 ≠ l 4 ∧ r 2 ≠ r 4)
    (h14 :
      l 1 ≠ l 4 ∧ l 1 ≠ r 4 ∧
      r 1 ≠ l 4 ∧ r 1 ≠ r 4)
    (hl : ∀ i, C.vertexAt (l i) ∈ (B i).attachments)
    (hr : ∀ i, C.vertexAt (r i) ∈ (B i).attachments)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates
          {C.vertexAt (l i), C.vertexAt (r i)}
          {C.vertexAt (l j), C.vertexAt (r j)} ↔
        finRotate 5 i = j ∨ finRotate 5 j = i)) :
    HasTopologicalMinor G K33 := by
  classical

  rcases
      C.five_pair_C5_order_of_two_adjacent_overlaps
        l r hlr h02 hmin h03 h13 h24 h14 hAlt with
    h | h

  · /-
    Standard order:
      (0/2), 1, 4, (0/3), 4, 2, 3, 1.
    -/
    rcases h with
      ⟨h01, h14', h40, h03', h34,
       h42, h23, h31⟩

    have h04 : r 0 < r 4 := by
      rw [h03']
      exact h34

    let w : Fin 8 → Fin C.walk.length :=
      ![
        l 0,
        l 1,
        l 4,
        r 0,
        r 4,
        r 2,
        r 3,
        r 1
      ]

    have hw : StrictMono w := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      fin_cases i
      · exact h01
      · exact h14'
      · exact h40
      · exact h04
      · exact h42
      · exact h23
      · exact h31

    let f : Fin 8 ↪o Fin C.walk.length :=
      OrderEmbedding.ofStrictMono w hw

    have hB2left :
        C.vertexAt (l 0) ∈ (B 2).attachments := by
      rw [h02]
      exact hl 2

    have hB3left :
        C.vertexAt (r 0) ∈ (B 3).attachments := by
      rw [h03']
      exact hl 3

    apply
      C.hasTopologicalMinor_K33_of_cyclic_eight_point_C5_adjacent_overlaps
        f 0 B

    · exact
        ⟨by simpa [f, w] using hl 0,
         by simpa [f, w] using hr 0⟩

    · exact
        ⟨by simpa [f, w] using hl 1,
         by simpa [f, w] using hr 1⟩

    · exact
        ⟨by simpa [f, w] using hr 2,
         by simpa [f, w] using hB2left⟩

    · exact
        ⟨by simpa [f, w] using hB3left,
         by simpa [f, w] using hr 3⟩

    · exact
        ⟨by simpa [f, w] using hl 4,
         by simpa [f, w] using hr 4⟩

  · /-
    Reflected order:
      (0/2), 1, 3, 2, 4, (0/3), 4, 1.

    After the reflection
      e = [0,4,3,2,1]
    and the cyclic shift k = 5, this is exactly the standard
    eight-point word consumed by the existing constructor.
    -/
    rcases h with
      ⟨h01, h13', h32, h24',
       h43, h30, h04, h41⟩

    have h34 : r 3 < r 4 := by
      rw [h30]
      exact h04

    let w : Fin 8 → Fin C.walk.length :=
      ![
        l 0,
        l 1,
        l 3,
        r 2,
        l 4,
        r 3,
        r 4,
        r 1
      ]

    have hw : StrictMono w := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      fin_cases i
      · exact h01
      · exact h13'
      · exact h32
      · exact h24'
      · exact h43
      · exact h34
      · exact h41

    let f : Fin 8 ↪o Fin C.walk.length :=
      OrderEmbedding.ofStrictMono w hw

    let e : Fin 5 ↪ Fin 5 :=
      ⟨![0, 4, 3, 2, 1], by decide⟩

    have hB0r3 :
        C.vertexAt (r 3) ∈ (B 0).attachments := by
      rw [h30]
      exact hr 0

    have hB2l0 :
        C.vertexAt (l 0) ∈ (B 2).attachments := by
      rw [h02]
      exact hl 2

    apply
      C.hasTopologicalMinor_K33_of_cyclic_eight_point_C5_adjacent_overlaps
        f 5 (e.trans B)

    · exact
        ⟨by simpa [f, w, e] using hB0r3,
         by simpa [f, w, e] using hl 0⟩

    · exact
        ⟨by simpa [f, w, e] using hr 4,
         by simpa [f, w, e] using hl 4⟩

    · exact
        ⟨by simpa [f, w, e] using hl 3,
         by simpa [f, w, e] using hr 3⟩

    · exact
        ⟨by simpa [f, w, e] using hB2l0,
         by simpa [f, w, e] using hr 2⟩

    · exact
        ⟨by simpa [f, w, e] using hr 1,
         by simpa [f, w, e] using hl 1⟩

/-- The shared-minimum nonadjacent two-overlap configuration also reduces
directly to the cyclic eight-point `K₃,₃` model.

The first order is already the standard cyclic word.  The second order is
obtained from it by the reflection
`e = [3,2,1,0,4]` and the cyclic shift `k = 1`. -/
theorem hasTopologicalMinor_K33_of_shared_minimal_C5_two_nonadjacent_overlaps
    (B : Fin 5 ↪ C.Bridge)
    (l r : Fin 5 → Fin C.walk.length)
    (hlr : ∀ i, l i < r i)
    (h02 : l 0 = l 2)
    (hmin : ∀ i, l 0 ≤ l i)
    (h13 :
      ¬ Disjoint
        ({C.vertexAt (l 1), C.vertexAt (r 1)} : Set V)
        ({C.vertexAt (l 3), C.vertexAt (r 3)} : Set V))
    (h03 :
      l 0 ≠ l 3 ∧ l 0 ≠ r 3 ∧
      r 0 ≠ l 3 ∧ r 0 ≠ r 3)
    (h24 :
      l 2 ≠ l 4 ∧ l 2 ≠ r 4 ∧
      r 2 ≠ l 4 ∧ r 2 ≠ r 4)
    (h14 :
      l 1 ≠ l 4 ∧ l 1 ≠ r 4 ∧
      r 1 ≠ l 4 ∧ r 1 ≠ r 4)
    (hl : ∀ i, C.vertexAt (l i) ∈ (B i).attachments)
    (hr : ∀ i, C.vertexAt (r i) ∈ (B i).attachments)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates
          {C.vertexAt (l i), C.vertexAt (r i)}
          {C.vertexAt (l j), C.vertexAt (r j)} ↔
        finRotate 5 i = j ∨ finRotate 5 j = i)) :
    HasTopologicalMinor G K33 := by
  classical
  rcases
      C.five_pair_C5_order_of_two_nonadjacent_overlaps
        l r hlr h02 hmin h13 h03 h24 h14 hAlt with
    h | h
  · /-
    Standard order:
      (0/2), 1, 4, 0, 3, 4, 2, (3/1).
    -/
    rcases h with
      ⟨h01, h14', h40, h03',
       h34, h42, h23, h31⟩
    let w : Fin 8 → Fin C.walk.length :=
      ![
        l 0,
        l 1,
        l 4,
        r 0,
        l 3,
        r 4,
        r 2,
        r 3
      ]
    have hw : StrictMono w := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      fin_cases i
      · exact h01
      · exact h14'
      · exact h40
      · exact h03'
      · exact h34
      · exact h42
      · exact h23
    let f : Fin 8 ↪o Fin C.walk.length :=
      OrderEmbedding.ofStrictMono w hw
    have hB2l0 :
        C.vertexAt (l 0) ∈ (B 2).attachments := by
      rw [h02]
      exact hl 2
    have hB1r3 :
        C.vertexAt (r 3) ∈ (B 1).attachments := by
      rw [h31]
      exact hr 1
    apply
      C.hasTopologicalMinor_K33_of_cyclic_eight_point_C5_nonadjacent_overlaps
        f 0 B
    · exact
        ⟨by simpa [f, w] using hl 0,
         by simpa [f, w] using hr 0⟩
    · exact
        ⟨by simpa [f, w] using hl 1,
         by simpa [f, w] using hB1r3⟩
    · exact
        ⟨by simpa [f, w] using hr 2,
         by simpa [f, w] using hB2l0⟩
    · exact
        ⟨by simpa [f, w] using hl 3,
         by simpa [f, w] using hr 3⟩
    · exact
        ⟨by simpa [f, w] using hl 4,
         by simpa [f, w] using hr 4⟩
  · /-
    Reflected order:
      (0/2), (1/3), 2, 4, 3, 0, 4, 1.

    The dihedral relabelling
      e(i) = 3 - i
    is represented on `Fin 5` by `[3,2,1,0,4]`.
    With cyclic shift `k = 1`, the existing nonadjacent constructor
    applies verbatim.
    -/
    rcases h with
      ⟨h01, h13, h32, h24',
       h43, h30, h04, h41⟩
    have h12 : l 1 < r 2 := by
      rw [h13]
      exact h32
    let w : Fin 8 → Fin C.walk.length :=
      ![
        l 0,
        l 1,
        r 2,
        l 4,
        r 3,
        r 0,
        r 4,
        r 1
      ]
    have hw : StrictMono w := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      fin_cases i
      · exact h01
      · exact h12
      · exact h24'
      · exact h43
      · exact h30
      · exact h04
      · exact h41
    let f : Fin 8 ↪o Fin C.walk.length :=
      OrderEmbedding.ofStrictMono w hw
    let e : Fin 5 ↪ Fin 5 :=
      ⟨![3, 2, 1, 0, 4], by decide⟩
    have hB3l1 :
        C.vertexAt (l 1) ∈ (B 3).attachments := by
      rw [h13]
      exact hl 3
    have hB2l0 :
        C.vertexAt (l 0) ∈ (B 2).attachments := by
      rw [h02]
      exact hl 2
    apply
      C.hasTopologicalMinor_K33_of_cyclic_eight_point_C5_nonadjacent_overlaps
        f 1 (e.trans B)
    · exact
        ⟨by simpa [f, w, e] using hB3l1,
         by simpa [f, w, e] using hr 3⟩
    · exact
        ⟨by simpa [f, w, e] using hr 2,
         by simpa [f, w, e] using hB2l0⟩
    · exact
        ⟨by simpa [f, w, e] using hr 1,
         by simpa [f, w, e] using hl 1⟩
    · exact
        ⟨by simpa [f, w, e] using hr 0,
         by simpa [f, w, e] using hl 0⟩
    · exact
        ⟨by simpa [f, w, e] using hl 4,
         by simpa [f, w, e] using hr 4⟩

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- Normalize an exact `C₅` endpoint family once the common endpoint of
pairs `0` and `2` is the first selected cycle position. Besides the sorted
endpoint positions, this records the separation data used below. -/
private theorem exists_shared_minimal_C5_sorted_positions
    (B : Fin 5 ↪ C.Bridge) (x y : Fin 5 → V)
    (hx : ∀ i, x i ∈ (B i).attachments)
    (hy : ∀ i, y i ∈ (B i).attachments)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates ({x i, y i} : Set V) ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i))
    (h02 : x 0 = x 2)
    (u v : Fin 5 → Fin C.walk.length)
    (hu : ∀ i, C.vertexAt (u i) = x i)
    (hv : ∀ i, C.vertexAt (v i) = y i)
    (hfirst : ∀ i, u 0 ≤ u i ∧ u 0 ≤ v i) :
    ∃ l r : Fin 5 → Fin C.walk.length,
      (∀ i, l i < r i) ∧ l 0 = l 2 ∧
      (∀ i, l 0 ≤ l i) ∧
      (∀ i, ({C.vertexAt (l i), C.vertexAt (r i)} : Set V) = {x i, y i}) ∧
      (∀ i, C.vertexAt (l i) ∈ (B i).attachments) ∧
      (∀ i, C.vertexAt (r i) ∈ (B i).attachments) ∧
      ∀ i j, Disjoint ({x i, y i} : Set V) ({x j, y j} : Set V) →
        l i ≠ l j ∧ l i ≠ r j ∧ r i ≠ l j ∧ r i ≠ r j := by
  classical
  have hpair := C.five_endpoint_pair_ne_of_C5 x y hAlt
  have huv (i : Fin 5) : u i ≠ v i := by
    intro h
    exact hpair i ((hu i).symm.trans ((congrArg C.vertexAt h).trans (hv i)))
  have hu02 : u 0 = u 2 := by
    apply C.vertexAt.injective
    exact (hu 0).trans (h02.trans (hu 2).symm)
  have hu0v0 : u 0 < v 0 :=
    lt_of_le_of_ne (hfirst 0).2 (huv 0)
  have hu2v2 : u 2 < v 2 := by
    apply lt_of_le_of_ne
    · rw [← hu02]
      exact (hfirst 2).2
    · exact huv 2
  let l : Fin 5 → Fin C.walk.length :=
    fun i => if u i < v i then u i else v i
  let r : Fin 5 → Fin C.walk.length :=
    fun i => if u i < v i then v i else u i
  have hlr (i : Fin 5) : l i < r i := by
    by_cases h : u i < v i
    · simp [l, r, h]
    · have hle : v i ≤ u i := le_of_not_gt h
      have hne : v i ≠ u i := (huv i).symm
      simpa [l, r, h] using lt_of_le_of_ne hle hne
  have hset (i : Fin 5) :
      ({C.vertexAt (l i), C.vertexAt (r i)} : Set V) = {x i, y i} := by
    by_cases h : u i < v i
    · simp [l, r, h, hu i, hv i]
    · ext z
      simp [l, r, h, hu i, hv i, or_comm]
  have hl (i : Fin 5) : C.vertexAt (l i) ∈ (B i).attachments := by
    by_cases h : u i < v i
    · simpa [l, h, hu i] using hx i
    · simpa [l, h, hv i] using hy i
  have hr (i : Fin 5) : C.vertexAt (r i) ∈ (B i).attachments := by
    by_cases h : u i < v i
    · simpa [r, h, hv i] using hy i
    · simpa [r, h, hu i] using hx i
  have hshared : l 0 = l 2 := by
    simpa [l, hu0v0, hu2v2] using hu02
  have hl0 : l 0 = u 0 := by simp [l, hu0v0]
  have hmin (i : Fin 5) : l 0 ≤ l i := by
    rw [hl0]
    by_cases h : u i < v i
    · simpa [l, h] using (hfirst i).1
    · simpa [l, h] using (hfirst i).2
  have pos_ne {p q : Fin C.walk.length} {a b : V}
      (hp : C.vertexAt p = a) (hq : C.vertexAt q = b) (hab : a ≠ b) : p ≠ q := by
    intro h
    exact hab (hp.symm.trans ((congrArg C.vertexAt h).trans hq))
  have hsep (i j : Fin 5)
      (hd : Disjoint ({x i, y i} : Set V) ({x j, y j} : Set V)) :
      l i ≠ l j ∧ l i ≠ r j ∧ r i ≠ l j ∧ r i ≠ r j := by
    have H := Set.disjoint_left.mp hd
    have hxx : x i ≠ x j := by
      intro h
      exact H
        (show x i ∈ ({x i, y i} : Set V) by simp)
        (show x i ∈ ({x j, y j} : Set V) by simp [h])
    have hxy : x i ≠ y j := by
      intro h
      exact H
        (show x i ∈ ({x i, y i} : Set V) by simp)
        (show x i ∈ ({x j, y j} : Set V) by simp [h])
    have hyx : y i ≠ x j := by
      intro h
      exact H
        (show y i ∈ ({x i, y i} : Set V) by simp)
        (show y i ∈ ({x j, y j} : Set V) by simp [h])
    have hyy : y i ≠ y j := by
      intro h
      exact H
        (show y i ∈ ({x i, y i} : Set V) by simp)
        (show y i ∈ ({x j, y j} : Set V) by simp [h])
    have huu := pos_ne (hu i) (hu j) hxx
    have huv' := pos_ne (hu i) (hv j) hxy
    have hvu := pos_ne (hv i) (hu j) hyx
    have hvv := pos_ne (hv i) (hv j) hyy
    by_cases hi : u i < v i <;> by_cases hj : u j < v j
    · simpa [l, r, hi, hj] using
        (show u i ≠ u j ∧ u i ≠ v j ∧ v i ≠ u j ∧ v i ≠ v j from
          ⟨huu, huv', hvu, hvv⟩)
    · simpa [l, r, hi, hj] using
        (show u i ≠ v j ∧ u i ≠ u j ∧ v i ≠ v j ∧ v i ≠ u j from
          ⟨huv', huu, hvv, hvu⟩)
    · simpa [l, r, hi, hj] using
        (show v i ≠ u j ∧ v i ≠ v j ∧ u i ≠ u j ∧ u i ≠ v j from
          ⟨hvu, hvv, huu, huv'⟩)
    · simpa [l, r, hi, hj] using
        (show v i ≠ v j ∧ v i ≠ u j ∧ u i ≠ v j ∧ u i ≠ u j from
          ⟨hvv, hvu, huv', huu⟩)
  exact ⟨l, r, hlr, hshared, hmin, hset, hl, hr, hsep⟩

/-- Two adjacent distance-two overlaps, normalized so that the common
endpoint of pairs `0` and `2` is first, already give `K₃,₃`. -/
theorem hasTopologicalMinor_K33_of_exact_C5_two_adjacent_overlaps_common_first
    (B : Fin 5 ↪ C.Bridge) (x y : Fin 5 → V)
    (hx : ∀ i, x i ∈ (B i).attachments)
    (hy : ∀ i, y i ∈ (B i).attachments)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates ({x i, y i} : Set V) ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i))
    (h02 : x 0 = x 2)
    (h03 : ¬ Disjoint ({x 0, y 0} : Set V) ({x 3, y 3} : Set V))
    (h13 : Disjoint ({x 1, y 1} : Set V) ({x 3, y 3} : Set V))
    (h24 : Disjoint ({x 2, y 2} : Set V) ({x 4, y 4} : Set V))
    (h41 : Disjoint ({x 4, y 4} : Set V) ({x 1, y 1} : Set V))
    (u v : Fin 5 → Fin C.walk.length)
    (hu : ∀ i, C.vertexAt (u i) = x i)
    (hv : ∀ i, C.vertexAt (v i) = y i)
    (hfirst : ∀ i, u 0 ≤ u i ∧ u 0 ≤ v i) :
    HasTopologicalMinor G K33 := by
  obtain ⟨l, r, hlr, hs, hm, hset, hl, hr, hsep⟩ :=
    C.exists_shared_minimal_C5_sorted_positions B x y hx hy hAlt h02 u v hu hv hfirst
  have hov : ¬ Disjoint
      ({C.vertexAt (l 0), C.vertexAt (r 0)} : Set V)
      ({C.vertexAt (l 3), C.vertexAt (r 3)} : Set V) := by
    simpa only [hset 0, hset 3] using h03
  have hAlt' : ∀ i j, i ≠ j →
      (C.Alternates {C.vertexAt (l i), C.vertexAt (r i)}
          {C.vertexAt (l j), C.vertexAt (r j)} ↔
        finRotate 5 i = j ∨ finRotate 5 j = i) := by
    intro i j hij; rw [hset i, hset j]; exact hAlt i j hij
  exact C.hasTopologicalMinor_K33_of_shared_minimal_C5_two_adjacent_overlaps
    B l r hlr hs hm hov (hsep 1 3 h13) (hsep 2 4 h24)
      (hsep 1 4 h41.symm) hl hr hAlt'

/-- Two nonadjacent distance-two overlaps, with the `02` common endpoint
chosen first, also give `K₃,₃`. -/
theorem hasTopologicalMinor_K33_of_exact_C5_two_nonadjacent_overlaps_common_first
    (B : Fin 5 ↪ C.Bridge) (x y : Fin 5 → V)
    (hx : ∀ i, x i ∈ (B i).attachments)
    (hy : ∀ i, y i ∈ (B i).attachments)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates ({x i, y i} : Set V) ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i))
    (h02 : x 0 = x 2)
    (h13 : ¬ Disjoint ({x 1, y 1} : Set V) ({x 3, y 3} : Set V))
    (h30 : Disjoint ({x 3, y 3} : Set V) ({x 0, y 0} : Set V))
    (h24 : Disjoint ({x 2, y 2} : Set V) ({x 4, y 4} : Set V))
    (h41 : Disjoint ({x 4, y 4} : Set V) ({x 1, y 1} : Set V))
    (u v : Fin 5 → Fin C.walk.length)
    (hu : ∀ i, C.vertexAt (u i) = x i)
    (hv : ∀ i, C.vertexAt (v i) = y i)
    (hfirst : ∀ i, u 0 ≤ u i ∧ u 0 ≤ v i) :
    HasTopologicalMinor G K33 := by
  obtain ⟨l, r, hlr, hs, hm, hset, hl, hr, hsep⟩ :=
    C.exists_shared_minimal_C5_sorted_positions B x y hx hy hAlt h02 u v hu hv hfirst
  have hov : ¬ Disjoint
      ({C.vertexAt (l 1), C.vertexAt (r 1)} : Set V)
      ({C.vertexAt (l 3), C.vertexAt (r 3)} : Set V) := by
    simpa only [hset 1, hset 3] using h13
  have hAlt' : ∀ i j, i ≠ j →
      (C.Alternates {C.vertexAt (l i), C.vertexAt (r i)}
          {C.vertexAt (l j), C.vertexAt (r j)} ↔
        finRotate 5 i = j ∨ finRotate 5 j = i) := by
    intro i j hij; rw [hset i, hset j]; exact hAlt i j hij
  exact C.hasTopologicalMinor_K33_of_shared_minimal_C5_two_nonadjacent_overlaps
    B l r hlr hs hm hov (hsep 0 3 h30.symm) (hsep 2 4 h24)
      (hsep 1 4 h41.symm) hl hr hAlt'

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- Endpoint separation supplied by disjointness of two selected pairs. -/
private lemma four_endpoint_ne_of_pair_disjoint {a b c d : V}
    (h : Disjoint ({a, b} : Set V) ({c, d} : Set V)) :
    a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
  have H := Set.disjoint_left.mp h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e; exact H (show a ∈ ({a, b} : Set V) by simp)
      (show a ∈ ({c, d} : Set V) by simp [e])
  · intro e; exact H (show a ∈ ({a, b} : Set V) by simp)
      (show a ∈ ({c, d} : Set V) by simp [e])
  · intro e; exact H (show b ∈ ({a, b} : Set V) by simp)
      (show b ∈ ({c, d} : Set V) by simp [e])
  · intro e; exact H (show b ∈ ({a, b} : Set V) by simp)
      (show b ∈ ({c, d} : Set V) by simp [e])

/-- In the adjacent two-overlap pattern only `0--2` and `0--3` may meet. -/
theorem exact_C5_disjoint_except_02_03
    (B : Fin 5 ↪ C.Bridge) (x y : Fin 5 → V)
    (hx : ∀ i, x i ∈ (B i).attachments)
    (hy : ∀ i, y i ∈ (B i).attachments)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates ({x i, y i} : Set V) ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i))
    (h13 : Disjoint ({x 1, y 1} : Set V) ({x 3, y 3} : Set V))
    (h24 : Disjoint ({x 2, y 2} : Set V) ({x 4, y 4} : Set V))
    (h41 : Disjoint ({x 4, y 4} : Set V) ({x 1, y 1} : Set V)) :
    ∀ i j, i ≠ j →
      ¬ ((i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨
         (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0)) →
      Disjoint ({x i, y i} : Set V) ({x j, y j} : Set V) := by
  intro i j hij hnot
  have hc {i j : Fin 5} (hne : i ≠ j)
      (h : finRotate 5 i = j ∨ finRotate 5 j = i) :
      Disjoint ({x i, y i} : Set V) ({x j, y j} : Set V) :=
    C.consecutive_endpoint_pairs_disjoint_of_C5 B x y hx hy hAlt i j hne h
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact hc (by decide) (by decide)
  · exact (hnot (Or.inl ⟨rfl, rfl⟩)).elim
  · exact (hnot (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))).elim
  · exact hc (by decide) (by decide)
  · exact hc (by decide) (by decide)
  · exact (hij rfl).elim
  · exact hc (by decide) (by decide)
  · exact h13
  · exact h41.symm
  · exact (hnot (Or.inr (Or.inl ⟨rfl, rfl⟩))).elim
  · exact hc (by decide) (by decide)
  · exact (hij rfl).elim
  · exact hc (by decide) (by decide)
  · exact h24
  · exact (hnot (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))).elim
  · exact h13.symm
  · exact hc (by decide) (by decide)
  · exact (hij rfl).elim
  · exact hc (by decide) (by decide)
  · exact hc (by decide) (by decide)
  · exact h41
  · exact h24.symm
  · exact hc (by decide) (by decide)
  · exact (hij rfl).elim

/-- In the nonadjacent two-overlap pattern only `0--2` and `1--3` may meet. -/
theorem exact_C5_disjoint_except_02_13
    (B : Fin 5 ↪ C.Bridge) (x y : Fin 5 → V)
    (hx : ∀ i, x i ∈ (B i).attachments)
    (hy : ∀ i, y i ∈ (B i).attachments)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates ({x i, y i} : Set V) ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i))
    (h24 : Disjoint ({x 2, y 2} : Set V) ({x 4, y 4} : Set V))
    (h30 : Disjoint ({x 3, y 3} : Set V) ({x 0, y 0} : Set V))
    (h41 : Disjoint ({x 4, y 4} : Set V) ({x 1, y 1} : Set V)) :
    ∀ i j, i ≠ j →
      ¬ ((i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨
         (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1)) →
      Disjoint ({x i, y i} : Set V) ({x j, y j} : Set V) := by
  intro i j hij hnot
  have hc {i j : Fin 5} (hne : i ≠ j)
      (h : finRotate 5 i = j ∨ finRotate 5 j = i) :
      Disjoint ({x i, y i} : Set V) ({x j, y j} : Set V) :=
    C.consecutive_endpoint_pairs_disjoint_of_C5 B x y hx hy hAlt i j hne h
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact hc (by decide) (by decide)
  · exact (hnot (Or.inl ⟨rfl, rfl⟩)).elim
  · exact h30.symm
  · exact hc (by decide) (by decide)
  · exact hc (by decide) (by decide)
  · exact (hij rfl).elim
  · exact hc (by decide) (by decide)
  · exact (hnot (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))).elim
  · exact h41.symm
  · exact (hnot (Or.inr (Or.inl ⟨rfl, rfl⟩))).elim
  · exact hc (by decide) (by decide)
  · exact (hij rfl).elim
  · exact hc (by decide) (by decide)
  · exact h24
  · exact h30
  · exact (hnot (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))).elim
  · exact hc (by decide) (by decide)
  · exact (hij rfl).elim
  · exact hc (by decide) (by decide)
  · exact hc (by decide) (by decide)
  · exact h41
  · exact h24.symm
  · exact hc (by decide) (by decide)
  · exact (hij rfl).elim

/-- Endpoint separation outside the two adjacent overlap pairs. -/
theorem exact_C5_endpoint_ne_except_02_03
    (B : Fin 5 ↪ C.Bridge) (x y : Fin 5 → V)
    (hx : ∀ i, x i ∈ (B i).attachments)
    (hy : ∀ i, y i ∈ (B i).attachments)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates ({x i, y i} : Set V) ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i))
    (h13 : Disjoint ({x 1, y 1} : Set V) ({x 3, y 3} : Set V))
    (h24 : Disjoint ({x 2, y 2} : Set V) ({x 4, y 4} : Set V))
    (h41 : Disjoint ({x 4, y 4} : Set V) ({x 1, y 1} : Set V)) :
    ∀ i j, i ≠ j →
      ¬ ((i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨
         (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0)) →
      x i ≠ x j ∧ x i ≠ y j ∧ y i ≠ x j ∧ y i ≠ y j := by
  intro i j hij hnot
  exact four_endpoint_ne_of_pair_disjoint
    (C.exact_C5_disjoint_except_02_03 B x y hx hy hAlt h13 h24 h41 i j hij hnot)

/-- Endpoint separation outside the two nonadjacent overlap pairs. -/
theorem exact_C5_endpoint_ne_except_02_13
    (B : Fin 5 ↪ C.Bridge) (x y : Fin 5 → V)
    (hx : ∀ i, x i ∈ (B i).attachments)
    (hy : ∀ i, y i ∈ (B i).attachments)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates ({x i, y i} : Set V) ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i))
    (h24 : Disjoint ({x 2, y 2} : Set V) ({x 4, y 4} : Set V))
    (h30 : Disjoint ({x 3, y 3} : Set V) ({x 0, y 0} : Set V))
    (h41 : Disjoint ({x 4, y 4} : Set V) ({x 1, y 1} : Set V)) :
    ∀ i j, i ≠ j →
      ¬ ((i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨
         (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1)) →
      x i ≠ x j ∧ x i ≠ y j ∧ y i ≠ x j ∧ y i ≠ y j := by
  intro i j hij hnot
  exact four_endpoint_ne_of_pair_disjoint
    (C.exact_C5_disjoint_except_02_13 B x y hx hy hAlt h24 h30 h41 i j hij hnot)

/-- Orient the adjacent two-overlap pattern canonically:
`x 0 = x 2` and `y 0 = x 3`. -/
theorem exists_oriented_C5_adjacent_overlaps
    (B : Fin 5 ↪ C.Bridge) (x y : Fin 5 → V)
    (hx : ∀ i, x i ∈ (B i).attachments)
    (hy : ∀ i, y i ∈ (B i).attachments)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates ({x i, y i} : Set V) ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i))
    (hov02 : ¬ Disjoint ({x 0, y 0} : Set V) ({x 2, y 2} : Set V))
    (hov03 : ¬ Disjoint ({x 0, y 0} : Set V) ({x 3, y 3} : Set V)) :
    ∃ x' y' : Fin 5 → V,
      (∀ i, ({x' i, y' i} : Set V) = {x i, y i}) ∧
      (∀ i, x' i ∈ (B i).attachments) ∧
      (∀ i, y' i ∈ (B i).attachments) ∧
      x' 0 = x' 2 ∧ y' 0 = x' 3 ∧
      ∀ i j, i ≠ j →
        (C.Alternates ({x' i, y' i} : Set V) ({x' j, y' j} : Set V) ↔
          finRotate 5 i = j ∨ finRotate 5 j = i) := by
  classical
  obtain ⟨a, b, hset, ha, hb, h02, _, hAlt'⟩ :=
    C.exists_oriented_C5_overlap_02 B x y hx hy hAlt hov02
  have hov03' : ¬ Disjoint ({a 0, b 0} : Set V) ({a 3, b 3} : Set V) := by
    simpa only [hset 0, hset 3] using hov03
  have hd23 := C.consecutive_endpoint_pairs_disjoint_of_C5
    B a b ha hb hAlt' 2 3 (by decide) (by decide)
  rcases C.exact_C5_single_overlap a b hAlt' (show (0 : Fin 5) ≠ 3 by decide) hov03'
    with h | h | h | h
  · have he : a 2 = a 3 := h02.symm.trans h.1
    exfalso
    exact Set.disjoint_left.mp hd23
      (show a 2 ∈ ({a 2, b 2} : Set V) by simp)
      (show a 2 ∈ ({a 3, b 3} : Set V) by simp [he])
  · have he : a 2 = b 3 := h02.symm.trans h.1
    exfalso
    exact Set.disjoint_left.mp hd23
      (show a 2 ∈ ({a 2, b 2} : Set V) by simp)
      (show a 2 ∈ ({a 3, b 3} : Set V) by simp [he])
  · exact ⟨a, b, hset, ha, hb, h02, h.1, hAlt'⟩
  · let X : Fin 5 → V := fun i => if i = 3 then b i else a i
    let Y : Fin 5 → V := fun i => if i = 3 then a i else b i
    have hs (i : Fin 5) : ({X i, Y i} : Set V) = {x i, y i} := by
      by_cases hi : i = 3
      · subst i; simpa [X, Y, Set.pair_comm] using hset 3
      · simpa [X, Y, hi] using hset i
    have hX (i : Fin 5) : X i ∈ (B i).attachments := by
      by_cases hi : i = 3
      · subst i; simpa [X] using hb 3
      · simpa [X, hi] using ha i
    have hY (i : Fin 5) : Y i ∈ (B i).attachments := by
      by_cases hi : i = 3
      · subst i; simpa [Y] using ha 3
      · simpa [Y, hi] using hb i
    have hAltX : ∀ i j, i ≠ j →
        (C.Alternates ({X i, Y i} : Set V) ({X j, Y j} : Set V) ↔
          finRotate 5 i = j ∨ finRotate 5 j = i) := by
      intro i j hij; rw [hs i, hs j]; exact hAlt i j hij
    exact ⟨X, Y, hs, hX, hY, by simpa [X] using h02,
      by simpa [X, Y] using h.1, hAltX⟩

/-- Orient the nonadjacent two-overlap pattern canonically:
`x 0 = x 2` and `x 1 = x 3`. -/
theorem exists_oriented_C5_nonadjacent_overlaps
    (B : Fin 5 ↪ C.Bridge) (x y : Fin 5 → V)
    (hx : ∀ i, x i ∈ (B i).attachments)
    (hy : ∀ i, y i ∈ (B i).attachments)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates ({x i, y i} : Set V) ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i))
    (hov02 : ¬ Disjoint ({x 0, y 0} : Set V) ({x 2, y 2} : Set V))
    (hov13 : ¬ Disjoint ({x 1, y 1} : Set V) ({x 3, y 3} : Set V)) :
    ∃ x' y' : Fin 5 → V,
      (∀ i, ({x' i, y' i} : Set V) = {x i, y i}) ∧
      (∀ i, x' i ∈ (B i).attachments) ∧
      (∀ i, y' i ∈ (B i).attachments) ∧
      x' 0 = x' 2 ∧ x' 1 = x' 3 ∧
      ∀ i j, i ≠ j →
        (C.Alternates ({x' i, y' i} : Set V) ({x' j, y' j} : Set V) ↔
          finRotate 5 i = j ∨ finRotate 5 j = i) := by
  classical
  obtain ⟨a, b, hset, ha, hb, h02, _, hAlt'⟩ :=
    C.exists_oriented_C5_overlap_02 B x y hx hy hAlt hov02
  have hov13' : ¬ Disjoint ({a 1, b 1} : Set V) ({a 3, b 3} : Set V) := by
    simpa only [hset 1, hset 3] using hov13
  have finish (S : Finset (Fin 5)) (h0 : 0 ∉ S) (h2 : 2 ∉ S)
      (hc : (if (1 : Fin 5) ∈ S then b 1 else a 1) =
        (if (3 : Fin 5) ∈ S then b 3 else a 3)) :
      ∃ X Y : Fin 5 → V,
        (∀ i, ({X i, Y i} : Set V) = {x i, y i}) ∧
        (∀ i, X i ∈ (B i).attachments) ∧
        (∀ i, Y i ∈ (B i).attachments) ∧ X 0 = X 2 ∧ X 1 = X 3 ∧
        ∀ i j, i ≠ j →
          (C.Alternates ({X i, Y i} : Set V) ({X j, Y j} : Set V) ↔
            finRotate 5 i = j ∨ finRotate 5 j = i) := by
    let X : Fin 5 → V := fun i => if i ∈ S then b i else a i
    let Y : Fin 5 → V := fun i => if i ∈ S then a i else b i
    have hs (i : Fin 5) : ({X i, Y i} : Set V) = {x i, y i} := by
      by_cases hi : i ∈ S
      · simpa [X, Y, hi, Set.pair_comm] using hset i
      · simpa [X, Y, hi] using hset i
    have hX (i : Fin 5) : X i ∈ (B i).attachments := by
      by_cases hi : i ∈ S
      · simpa [X, hi] using hb i
      · simpa [X, hi] using ha i
    have hY (i : Fin 5) : Y i ∈ (B i).attachments := by
      by_cases hi : i ∈ S
      · simpa [Y, hi] using ha i
      · simpa [Y, hi] using hb i
    have hAltX : ∀ i j, i ≠ j →
        (C.Alternates ({X i, Y i} : Set V) ({X j, Y j} : Set V) ↔
          finRotate 5 i = j ∨ finRotate 5 j = i) := by
      intro i j hij; rw [hs i, hs j]; exact hAlt i j hij
    refine ⟨X, Y, hs, hX, hY, ?_, ?_, hAltX⟩
    · simpa [X, h0, h2] using h02
    · simpa [X] using hc
  rcases C.exact_C5_single_overlap a b hAlt'
      (show (1 : Fin 5) ≠ 3 by decide) hov13' with h | h | h | h
  · exact finish ∅ (by simp) (by simp) (by simpa using h.1)
  · exact finish {3} (by simp) (by simp) (by simpa using h.1)
  · exact finish {1} (by simp) (by simp) (by simpa using h.1)
  · exact finish {1, 3} (by simp) (by simp) (by simpa using h.1)

/-- The eight actual vertices in the canonical adjacent two-overlap
configuration are distinct. -/
theorem exact_C5_adjacent_overlap_eight_vertices_distinct
    (B : Fin 5 ↪ C.Bridge) (x y : Fin 5 → V)
    (hx : ∀ i, x i ∈ (B i).attachments)
    (hy : ∀ i, y i ∈ (B i).attachments)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates ({x i, y i} : Set V) ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i))
    (h02 : x 0 = x 2) (h03 : y 0 = x 3)
    (h13 : Disjoint ({x 1, y 1} : Set V) ({x 3, y 3} : Set V))
    (h24 : Disjoint ({x 2, y 2} : Set V) ({x 4, y 4} : Set V))
    (h41 : Disjoint ({x 4, y 4} : Set V) ({x 1, y 1} : Set V)) :
    Function.Injective
      (![x 0, y 0, x 1, y 1, y 2, y 3, x 4, y 4] : Fin 8 → V) := by
  classical
  have hp := C.five_endpoint_pair_ne_of_C5 x y hAlt
  have hp' (i : Fin 5) : y i ≠ x i := (hp i).symm
  have hn :=
    C.exact_C5_endpoint_ne_except_02_03 B x y hx hy hAlt h13 h24 h41
  obtain ⟨h01xx, h01xy, h01yx, h01yy⟩ :=
    hn 0 1 (by decide) (by decide)
  obtain ⟨h04xx, h04xy, h04yx, h04yy⟩ :=
    hn 0 4 (by decide) (by decide)
  obtain ⟨h12xx, h12xy, h12yx, h12yy⟩ :=
    hn 1 2 (by decide) (by decide)
  obtain ⟨h13xx, h13xy, h13yx, h13yy⟩ :=
    hn 1 3 (by decide) (by decide)
  obtain ⟨h14xx, h14xy, h14yx, h14yy⟩ :=
    hn 1 4 (by decide) (by decide)
  obtain ⟨h23xx, h23xy, h23yx, h23yy⟩ :=
    hn 2 3 (by decide) (by decide)
  obtain ⟨h24xx, h24xy, h24yx, h24yy⟩ :=
    hn 2 4 (by decide) (by decide)
  obtain ⟨h34xx, h34xy, h34yx, h34yy⟩ :=
    hn 3 4 (by decide) (by decide)

  have hx0y2 : x 0 ≠ y 2 := by
    intro h
    exact hp 2 (h02.symm.trans h)
  have hy0y2 : y 0 ≠ y 2 := by
    intro h
    exact h23yx (h.symm.trans h03)
  have hx0y3 : x 0 ≠ y 3 := by
    intro h
    exact
      (C.no_double_endpoint_overlap_of_C5 x y hAlt
        (show (0 : Fin 5) ≠ 3 by decide))
        (Or.inr ⟨h, h03⟩)
  have hy0y3 : y 0 ≠ y 3 := by
    intro h
    exact hp 3 (h03.symm.trans h)

  intro i j h
  fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> aesop

/-- The eight actual vertices in the canonical nonadjacent two-overlap
configuration are distinct. -/
theorem exact_C5_nonadjacent_overlap_eight_vertices_distinct
    (B : Fin 5 ↪ C.Bridge) (x y : Fin 5 → V)
    (hx : ∀ i, x i ∈ (B i).attachments)
    (hy : ∀ i, y i ∈ (B i).attachments)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates ({x i, y i} : Set V) ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i))
    (h02 : x 0 = x 2) (h13 : x 1 = x 3)
    (h24 : Disjoint ({x 2, y 2} : Set V) ({x 4, y 4} : Set V))
    (h30 : Disjoint ({x 3, y 3} : Set V) ({x 0, y 0} : Set V))
    (h41 : Disjoint ({x 4, y 4} : Set V) ({x 1, y 1} : Set V)) :
    Function.Injective
      (![x 0, x 1, y 0, y 1, y 2, y 3, x 4, y 4] : Fin 8 → V) := by
  classical
  have hp := C.five_endpoint_pair_ne_of_C5 x y hAlt
  have hp0 : x 0 ≠ y 0 := hp 0
  have hp1 : x 1 ≠ y 1 := hp 1
  have hp2 : x 2 ≠ y 2 := hp 2
  have hp3 : x 3 ≠ y 3 := hp 3
  have hp4 : x 4 ≠ y 4 := hp 4

  have hn :=
    C.exact_C5_endpoint_ne_except_02_13
      B x y hx hy hAlt h24 h30 h41
  obtain ⟨h01xx, h01xy, h01yx, h01yy⟩ :=
    hn 0 1 (by decide) (by decide)
  obtain ⟨h03xx, h03xy, h03yx, h03yy⟩ :=
    hn 0 3 (by decide) (by decide)
  obtain ⟨h04xx, h04xy, h04yx, h04yy⟩ :=
    hn 0 4 (by decide) (by decide)
  obtain ⟨h12xx, h12xy, h12yx, h12yy⟩ :=
    hn 1 2 (by decide) (by decide)
  obtain ⟨h14xx, h14xy, h14yx, h14yy⟩ :=
    hn 1 4 (by decide) (by decide)
  obtain ⟨h23xx, h23xy, h23yx, h23yy⟩ :=
    hn 2 3 (by decide) (by decide)
  obtain ⟨h24xx, h24xy, h24yx, h24yy⟩ :=
    hn 2 4 (by decide) (by decide)
  obtain ⟨h34xx, h34xy, h34yx, h34yy⟩ :=
    hn 3 4 (by decide) (by decide)

  have hx0y2 : x 0 ≠ y 2 := by
    intro h
    exact hp2 (h02.symm.trans h)

  have hy0y2 : y 0 ≠ y 2 := by
    intro h
    exact
      (C.no_double_endpoint_overlap_of_C5 x y hAlt
        (show (0 : Fin 5) ≠ 2 by decide))
        (Or.inl ⟨h02, h⟩)

  have hx1y3 : x 1 ≠ y 3 := by
    intro h
    exact hp3 (h13.symm.trans h)

  have hy1y3 : y 1 ≠ y 3 := by
    intro h
    exact
      (C.no_double_endpoint_overlap_of_C5 x y hAlt
        (show (1 : Fin 5) ≠ 3 by decide))
        (Or.inl ⟨h13, h⟩)

  clear hn hp hAlt hx hy h24 h30 h41 h02 h13
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- Sort a finite family of distinct cycle vertices and then translate the
ranks so that vertex `0` has cyclic rank `0`. -/
private lemma exists_cyclic_ordered_ranks {n : ℕ} [NeZero n]
    (z : Fin n → V) (hz : Function.Injective z)
    (hzC : ∀ i, z i ∈ C.vertices) :
    ∃ f : Fin n ↪o Fin C.walk.length, ∃ k : Fin n, ∃ t : Fin n → Fin n,
      Function.Injective t ∧ t 0 = 0 ∧
      ∀ i, C.vertexAt (f (k + t i)) = z i := by
  classical
  have hex (i : Fin n) : ∃ p : Fin C.walk.length, C.vertexAt p = z i := by
    have h := hzC i
    rw [← C.range_vertexAt] at h
    exact h
  choose p hp using hex
  have hp_inj : Function.Injective p := by
    intro i j h
    apply hz
    rw [← hp i, ← hp j, h]
  obtain ⟨f, r, hr, hfr⟩ :=
    exists_ordered_ranks (⟨p, hp_inj⟩ : Fin n ↪ Fin C.walk.length)
  let k : Fin n := r 0
  let t : Fin n → Fin n := fun i => r i - k
  have ht0 : t 0 = 0 := sub_self _
  have ht : Function.Injective t := by
    intro i j h
    apply hr
    have h' := congrArg (fun q : Fin n => q + k) h
    simpa only [t, sub_add_cancel] using h'
  refine ⟨f, k, t, ht, ht0, ?_⟩
  intro i
  have hkt : k + t i = r i := by
    change k + (r i - k) = r i
    rw [add_comm, sub_add_cancel]
  rw [hkt, hfr i]
  exact hp i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem endpointCross_succ_eight :
    ∀ a b c d : Fin 8,
      endpointCross (a + 1) (b + 1) (c + 1) (d + 1) ↔
        endpointCross a b c d := by
  decide +kernel

private theorem endpointCross_add_eight :
    ∀ k a b c d : Fin 8,
      endpointCross (k + a) (k + b) (k + c) (k + d) ↔
        endpointCross a b c d := by
  intro k
  induction k using Fin.induction with
  | zero => intro a b c d; simp
  | succ k hk =>
      intro a b c d
      have he (a : Fin 8) : k.succ + a = (k.castSucc + a) + 1 := by
        rw [← Fin.coeSucc_eq_succ, add_right_comm]
      simpa only [he] using
        (endpointCross_succ_eight (k.castSucc + a) (k.castSucc + b)
          (k.castSucc + c) (k.castSucc + d)).trans (hk a b c d)

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 0 in
/-- The cyclic order of the canonical adjacent two-overlap pattern. -/
private theorem eight_adjacent_endpoint_orders :
    ∀ a1 : Fin 8, a1 ≠ 0 →
    ∀ a2 : Fin 8, a2 ≠ 0 ∧ a2 ≠ a1 →
    ∀ a3 : Fin 8, a3 ≠ 0 ∧ a3 ≠ a1 ∧ a3 ≠ a2 →
    endpointCross 0 a1 a2 a3 →
    ∀ a4 : Fin 8, a4 ≠ 0 ∧ a4 ≠ a1 ∧ a4 ≠ a2 ∧ a4 ≠ a3 →
    endpointCross a2 a3 0 a4 →
    ∀ a5 : Fin 8,
      a5 ≠ 0 ∧ a5 ≠ a1 ∧ a5 ≠ a2 ∧ a5 ≠ a3 ∧ a5 ≠ a4 →
    endpointCross 0 a4 a1 a5 →
    ¬ endpointCross a2 a3 a1 a5 →
    ∀ a6 : Fin 8,
      a6 ≠ 0 ∧ a6 ≠ a1 ∧ a6 ≠ a2 ∧ a6 ≠ a3 ∧
        a6 ≠ a4 ∧ a6 ≠ a5 →
    ∀ a7 : Fin 8,
      a7 ≠ 0 ∧ a7 ≠ a1 ∧ a7 ≠ a2 ∧ a7 ≠ a3 ∧
        a7 ≠ a4 ∧ a7 ≠ a5 ∧ a7 ≠ a6 →
    endpointCross a1 a5 a6 a7 →
    endpointCross 0 a1 a6 a7 →
    ¬ endpointCross a2 a3 a6 a7 →
    ¬ endpointCross 0 a4 a6 a7 →
    (a1 = 3 ∧ a4 = 5 ∧ a5 = 6 ∧
      ((a2 = 1 ∧ a3 = 7) ∨ (a2 = 7 ∧ a3 = 1)) ∧
      ((a6 = 2 ∧ a7 = 4) ∨ (a6 = 4 ∧ a7 = 2))) ∨
    (a1 = 5 ∧ a4 = 3 ∧ a5 = 2 ∧
      ((a2 = 1 ∧ a3 = 7) ∨ (a2 = 7 ∧ a3 = 1)) ∧
      ((a6 = 4 ∧ a7 = 6) ∨ (a6 = 6 ∧ a7 = 4))) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 0 in
/-- The cyclic order of the canonical nonadjacent two-overlap pattern. -/
private theorem eight_nonadjacent_endpoint_orders :
    ∀ a1 : Fin 8, a1 ≠ 0 →
    ∀ a2 : Fin 8, a2 ≠ 0 ∧ a2 ≠ a1 →
    ∀ a3 : Fin 8, a3 ≠ 0 ∧ a3 ≠ a1 ∧ a3 ≠ a2 →
    endpointCross 0 a2 a1 a3 →
    ∀ a4 : Fin 8, a4 ≠ 0 ∧ a4 ≠ a1 ∧ a4 ≠ a2 ∧ a4 ≠ a3 →
    endpointCross a1 a3 0 a4 →
    ∀ a5 : Fin 8,
      a5 ≠ 0 ∧ a5 ≠ a1 ∧ a5 ≠ a2 ∧ a5 ≠ a3 ∧ a5 ≠ a4 →
    endpointCross 0 a4 a1 a5 →
    ¬ endpointCross 0 a2 a1 a5 →
    ∀ a6 : Fin 8,
      a6 ≠ 0 ∧ a6 ≠ a1 ∧ a6 ≠ a2 ∧ a6 ≠ a3 ∧
        a6 ≠ a4 ∧ a6 ≠ a5 →
    ∀ a7 : Fin 8,
      a7 ≠ 0 ∧ a7 ≠ a1 ∧ a7 ≠ a2 ∧ a7 ≠ a3 ∧
        a7 ≠ a4 ∧ a7 ≠ a5 ∧ a7 ≠ a6 →
    endpointCross a1 a5 a6 a7 →
    endpointCross 0 a2 a6 a7 →
    ¬ endpointCross a1 a3 a6 a7 →
    ¬ endpointCross 0 a4 a6 a7 →
    (a1 = 1 ∧ a2 = 5 ∧ a3 = 7 ∧ a4 = 2 ∧ a5 = 4 ∧
      ((a6 = 3 ∧ a7 = 6) ∨ (a6 = 6 ∧ a7 = 3))) ∨
    (a1 = 7 ∧ a2 = 3 ∧ a3 = 1 ∧ a4 = 6 ∧ a5 = 4 ∧
      ((a6 = 2 ∧ a7 = 5) ∨ (a6 = 5 ∧ a7 = 2))) := by
  decide +kernel

/-- The canonically oriented adjacent two-overlap exact `C₅` family
contains a subdivision of `K₃,₃`, independently of the linear cut. -/
theorem hasTopologicalMinor_K33_of_exact_C5_two_adjacent_overlaps_oriented
    (B : Fin 5 ↪ C.Bridge) (x y : Fin 5 → V)
    (hx : ∀ i, x i ∈ (B i).attachments)
    (hy : ∀ i, y i ∈ (B i).attachments)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates ({x i, y i} : Set V) ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i))
    (h02 : x 0 = x 2) (h03 : y 0 = x 3)
    (h13 : Disjoint ({x 1, y 1} : Set V) ({x 3, y 3} : Set V))
    (h24 : Disjoint ({x 2, y 2} : Set V) ({x 4, y 4} : Set V))
    (h41 : Disjoint ({x 4, y 4} : Set V) ({x 1, y 1} : Set V)) :
    HasTopologicalMinor G K33 := by
  classical
  let z : Fin 8 → V := ![x 0, y 0, x 1, y 1, y 2, y 3, x 4, y 4]
  have hz : Function.Injective z :=
    C.exact_C5_adjacent_overlap_eight_vertices_distinct
      B x y hx hy hAlt h02 h03 h13 h24 h41
  have hzC (i : Fin 8) : z i ∈ C.vertices := by
    fin_cases i
    · exact (B 0).attachments_subset (hx 0)
    · exact (B 0).attachments_subset (hy 0)
    · exact (B 1).attachments_subset (hx 1)
    · exact (B 1).attachments_subset (hy 1)
    · exact (B 2).attachments_subset (hy 2)
    · exact (B 3).attachments_subset (hy 3)
    · exact (B 4).attachments_subset (hx 4)
    · exact (B 4).attachments_subset (hy 4)
  obtain ⟨f, k, t, ht, ht0, hpos⟩ :=
    C.exists_cyclic_ordered_ranks z hz hzC
  let L : Fin 5 → Fin 8 := ![0, 2, 0, 1, 6]
  let R : Fin 5 → Fin 8 := ![1, 3, 4, 5, 7]
  have hL (i : Fin 5) : z (L i) = x i := by
    fin_cases i <;> first | rfl | exact h02 | exact h03
  have hR (i : Fin 5) : z (R i) = y i := by fin_cases i <;> rfl
  have hLR : ∀ i, L i ≠ R i := by decide
  have hleft (i : Fin 5) :
      C.vertexAt (f (k + t (L i))) ∈ (B i).attachments := by
    rw [hpos, hL]; exact hx i
  have hright (i : Fin 5) :
      C.vertexAt (f (k + t (R i))) ∈ (B i).attachments := by
    rw [hpos, hR]; exact hy i
  have hcross (i j : Fin 5) (hij : i ≠ j) :
      endpointCross (t (L i)) (t (R i)) (t (L j)) (t (R j)) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i := by
    rw [← endpointCross_add_eight k]
    rw [← C.alternates_orderEmbedding_iff_endpointCross f]
    · simpa only [hpos, hL, hR] using hAlt i j hij
    · exact fun h => ht.ne (hLR i) (add_left_cancel h)
    · exact fun h => ht.ne (hLR j) (add_left_cancel h)
  have htu (i : Fin 8) (hi : i ≠ 0) : t i ≠ 0 := by
    rw [← ht0]; exact ht.ne hi
  have hc01 := (hcross 0 1 (by decide)).2 (by decide)
  have hc12 := (hcross 1 2 (by decide)).2 (by decide)
  have hc23 := (hcross 2 3 (by decide)).2 (by decide)
  have hc34 := (hcross 3 4 (by decide)).2 (by decide)
  have hc04 := (hcross 0 4 (by decide)).2 (by decide)
  have hn13 : ¬ endpointCross (t (L 1)) (t (R 1)) (t (L 3)) (t (R 3)) := by
    intro h
    exact (show ¬(finRotate 5 1 = 3 ∨ finRotate 5 3 = 1) by decide)
      ((hcross 1 3 (by decide)).1 h)
  have hn14 : ¬ endpointCross (t (L 1)) (t (R 1)) (t (L 4)) (t (R 4)) := by
    intro h
    exact (show ¬(finRotate 5 1 = 4 ∨ finRotate 5 4 = 1) by decide)
      ((hcross 1 4 (by decide)).1 h)
  have hn24 : ¬ endpointCross (t (L 2)) (t (R 2)) (t (L 4)) (t (R 4)) := by
    intro h
    exact (show ¬(finRotate 5 2 = 4 ∨ finRotate 5 4 = 2) by decide)
      ((hcross 2 4 (by decide)).1 h)
  have ho := eight_adjacent_endpoint_orders
    (t 1) (htu 1 (by decide))
    (t 2) ⟨htu 2 (by decide), ht.ne (by decide)⟩
    (t 3) ⟨htu 3 (by decide), ht.ne (by decide), ht.ne (by decide)⟩
    (by simpa [L, R, ht0] using hc01)
    (t 4) ⟨htu 4 (by decide), ht.ne (by decide), ht.ne (by decide), ht.ne (by decide)⟩
    (by simpa [L, R, ht0] using hc12)
    (t 5) ⟨htu 5 (by decide), ht.ne (by decide), ht.ne (by decide),
      ht.ne (by decide), ht.ne (by decide)⟩
    (by simpa [L, R, ht0] using hc23)
    (by simpa [L, R, ht0] using hn13)
    (t 6) ⟨htu 6 (by decide), ht.ne (by decide), ht.ne (by decide),
      ht.ne (by decide), ht.ne (by decide), ht.ne (by decide)⟩
    (t 7) ⟨htu 7 (by decide), ht.ne (by decide), ht.ne (by decide),
      ht.ne (by decide), ht.ne (by decide), ht.ne (by decide), ht.ne (by decide)⟩
    (by simpa [L, R, ht0] using hc34)
    (by simpa [L, R, ht0] using hc04)
    (by simpa [L, R, ht0] using hn14)
    (by simpa [L, R, ht0] using hn24)
  rcases ho with ⟨ha1, ha4, ha5, h23, h67⟩ |
    ⟨ha1, ha4, ha5, h23, h67⟩
  · apply C.hasTopologicalMinor_K33_of_cyclic_eight_point_C5_adjacent_overlaps f k B
    · exact ⟨by simpa [L, ht0] using hleft 0,
        by simpa [R, ha1] using hright 0⟩
    · rcases h23 with h | h
      · exact ⟨by simpa [L, h.1] using hleft 1,
          by simpa [R, h.2] using hright 1⟩
      · exact ⟨by simpa [R, h.2] using hright 1,
          by simpa [L, h.1] using hleft 1⟩
    · exact ⟨by simpa [R, ha4] using hright 2,
        by simpa [L, ht0] using hleft 2⟩
    · exact ⟨by simpa [L, ha1] using hleft 3,
        by simpa [R, ha5] using hright 3⟩
    · rcases h67 with h | h
      · exact ⟨by simpa [L, h.1] using hleft 4,
          by simpa [R, h.2] using hright 4⟩
      · exact ⟨by simpa [R, h.2] using hright 4,
          by simpa [L, h.1] using hleft 4⟩
  · let e : Fin 5 ↪ Fin 5 := c5ReverseEmbedding
    apply C.hasTopologicalMinor_K33_of_cyclic_eight_point_C5_adjacent_overlaps
      f (k + 5) (e.trans B)
    · exact ⟨by simpa [R, ha1, add_assoc, e, c5ReverseEmbedding] using hright 0,
        by simpa [L, ht0, add_assoc, e, c5ReverseEmbedding] using hleft 0⟩
    · rcases h67 with h | h
      · exact ⟨by simpa [R, h.2, add_assoc, e, c5ReverseEmbedding] using hright 4,
          by simpa [L, h.1, add_assoc, e, c5ReverseEmbedding] using hleft 4⟩
      · exact ⟨by simpa [L, h.1, add_assoc, e, c5ReverseEmbedding] using hleft 4,
          by simpa [R, h.2, add_assoc, e, c5ReverseEmbedding] using hright 4⟩
    · exact ⟨by simpa [R, ha5, add_assoc, e, c5ReverseEmbedding] using hright 3,
        by simpa [L, ha1, add_assoc, e, c5ReverseEmbedding] using hleft 3⟩
    · exact ⟨by simpa [L, ht0, add_assoc, e, c5ReverseEmbedding] using hleft 2,
        by simpa [R, ha4, add_assoc, e, c5ReverseEmbedding] using hright 2⟩
    · rcases h23 with h | h
      · exact ⟨by simpa [R, h.2, add_assoc, e, c5ReverseEmbedding] using hright 1,
          by simpa [L, h.1, add_assoc, e, c5ReverseEmbedding] using hleft 1⟩
      · exact ⟨by simpa [L, h.1, add_assoc, e, c5ReverseEmbedding] using hleft 1,
          by simpa [R, h.2, add_assoc, e, c5ReverseEmbedding] using hright 1⟩

/-- The adjacent two-overlap exact `C₅` configuration gives `K₃,₃`
without any endpoint-orientation or cut assumption. -/
theorem hasTopologicalMinor_K33_of_exact_C5_two_adjacent_overlaps
    (B : Fin 5 ↪ C.Bridge) (x y : Fin 5 → V)
    (hx : ∀ i, x i ∈ (B i).attachments) (hy : ∀ i, y i ∈ (B i).attachments)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates ({x i, y i} : Set V) ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i))
    (h02 : ¬ Disjoint ({x 0, y 0} : Set V) ({x 2, y 2} : Set V))
    (h03 : ¬ Disjoint ({x 0, y 0} : Set V) ({x 3, y 3} : Set V))
    (h13 : Disjoint ({x 1, y 1} : Set V) ({x 3, y 3} : Set V))
    (h24 : Disjoint ({x 2, y 2} : Set V) ({x 4, y 4} : Set V))
    (h41 : Disjoint ({x 4, y 4} : Set V) ({x 1, y 1} : Set V)) :
    HasTopologicalMinor G K33 := by
  obtain ⟨a, b, hs, ha, hb, ha02, ha03, hAlt'⟩ :=
    C.exists_oriented_C5_adjacent_overlaps B x y hx hy hAlt h02 h03
  exact C.hasTopologicalMinor_K33_of_exact_C5_two_adjacent_overlaps_oriented
    B a b ha hb hAlt' ha02 ha03
    (by simpa only [hs 1, hs 3] using h13)
    (by simpa only [hs 2, hs 4] using h24)
    (by simpa only [hs 4, hs 1] using h41)

/-- The canonically oriented nonadjacent two-overlap exact `C₅` family
contains `K₃,₃`, independently of the linear cut. -/
theorem hasTopologicalMinor_K33_of_exact_C5_two_nonadjacent_overlaps_oriented
    (B : Fin 5 ↪ C.Bridge) (x y : Fin 5 → V)
    (hx : ∀ i, x i ∈ (B i).attachments)
    (hy : ∀ i, y i ∈ (B i).attachments)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates ({x i, y i} : Set V) ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i))
    (h02 : x 0 = x 2) (h13 : x 1 = x 3)
    (h24 : Disjoint ({x 2, y 2} : Set V) ({x 4, y 4} : Set V))
    (h30 : Disjoint ({x 3, y 3} : Set V) ({x 0, y 0} : Set V))
    (h41 : Disjoint ({x 4, y 4} : Set V) ({x 1, y 1} : Set V)) :
    HasTopologicalMinor G K33 := by
  classical
  let z : Fin 8 → V := ![x 0, x 1, y 0, y 1, y 2, y 3, x 4, y 4]
  have hz : Function.Injective z :=
    C.exact_C5_nonadjacent_overlap_eight_vertices_distinct
      B x y hx hy hAlt h02 h13 h24 h30 h41
  have hzC (i : Fin 8) : z i ∈ C.vertices := by
    fin_cases i
    · exact (B 0).attachments_subset (hx 0)
    · exact (B 1).attachments_subset (hx 1)
    · exact (B 0).attachments_subset (hy 0)
    · exact (B 1).attachments_subset (hy 1)
    · exact (B 2).attachments_subset (hy 2)
    · exact (B 3).attachments_subset (hy 3)
    · exact (B 4).attachments_subset (hx 4)
    · exact (B 4).attachments_subset (hy 4)
  obtain ⟨f, k, t, ht, ht0, hpos⟩ :=
    C.exists_cyclic_ordered_ranks z hz hzC
  let L : Fin 5 → Fin 8 := ![0, 1, 0, 1, 6]
  let R : Fin 5 → Fin 8 := ![2, 3, 4, 5, 7]
  have hL (i : Fin 5) : z (L i) = x i := by
    fin_cases i <;> first | rfl | exact h02 | exact h13
  have hR (i : Fin 5) : z (R i) = y i := by fin_cases i <;> rfl
  have hLR : ∀ i, L i ≠ R i := by decide
  have hleft (i : Fin 5) :
      C.vertexAt (f (k + t (L i))) ∈ (B i).attachments := by
    rw [hpos, hL]; exact hx i
  have hright (i : Fin 5) :
      C.vertexAt (f (k + t (R i))) ∈ (B i).attachments := by
    rw [hpos, hR]; exact hy i
  have hcross (i j : Fin 5) (hij : i ≠ j) :
      endpointCross (t (L i)) (t (R i)) (t (L j)) (t (R j)) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i := by
    rw [← endpointCross_add_eight k]
    rw [← C.alternates_orderEmbedding_iff_endpointCross f]
    · simpa only [hpos, hL, hR] using hAlt i j hij
    · exact fun h => ht.ne (hLR i) (add_left_cancel h)
    · exact fun h => ht.ne (hLR j) (add_left_cancel h)
  have htu (i : Fin 8) (hi : i ≠ 0) : t i ≠ 0 := by
    rw [← ht0]; exact ht.ne hi
  have hc01 := (hcross 0 1 (by decide)).2 (by decide)
  have hc12 := (hcross 1 2 (by decide)).2 (by decide)
  have hc23 := (hcross 2 3 (by decide)).2 (by decide)
  have hc34 := (hcross 3 4 (by decide)).2 (by decide)
  have hc04 := (hcross 0 4 (by decide)).2 (by decide)
  have hn03 : ¬ endpointCross (t (L 0)) (t (R 0)) (t (L 3)) (t (R 3)) := by
    intro h
    exact (show ¬(finRotate 5 0 = 3 ∨ finRotate 5 3 = 0) by decide)
      ((hcross 0 3 (by decide)).1 h)
  have hn14 : ¬ endpointCross (t (L 1)) (t (R 1)) (t (L 4)) (t (R 4)) := by
    intro h
    exact (show ¬(finRotate 5 1 = 4 ∨ finRotate 5 4 = 1) by decide)
      ((hcross 1 4 (by decide)).1 h)
  have hn24 : ¬ endpointCross (t (L 2)) (t (R 2)) (t (L 4)) (t (R 4)) := by
    intro h
    exact (show ¬(finRotate 5 2 = 4 ∨ finRotate 5 4 = 2) by decide)
      ((hcross 2 4 (by decide)).1 h)
  have ho := eight_nonadjacent_endpoint_orders
    (t 1) (htu 1 (by decide))
    (t 2) ⟨htu 2 (by decide), ht.ne (by decide)⟩
    (t 3) ⟨htu 3 (by decide), ht.ne (by decide), ht.ne (by decide)⟩
    (by simpa [L, R, ht0] using hc01)
    (t 4) ⟨htu 4 (by decide), ht.ne (by decide), ht.ne (by decide), ht.ne (by decide)⟩
    (by simpa [L, R, ht0] using hc12)
    (t 5) ⟨htu 5 (by decide), ht.ne (by decide), ht.ne (by decide),
      ht.ne (by decide), ht.ne (by decide)⟩
    (by simpa [L, R, ht0] using hc23)
    (by simpa [L, R, ht0] using hn03)
    (t 6) ⟨htu 6 (by decide), ht.ne (by decide), ht.ne (by decide),
      ht.ne (by decide), ht.ne (by decide), ht.ne (by decide)⟩
    (t 7) ⟨htu 7 (by decide), ht.ne (by decide), ht.ne (by decide),
      ht.ne (by decide), ht.ne (by decide), ht.ne (by decide), ht.ne (by decide)⟩
    (by simpa [L, R, ht0] using hc34)
    (by simpa [L, R, ht0] using hc04)
    (by simpa [L, R, ht0] using hn14)
    (by simpa [L, R, ht0] using hn24)
  rcases ho with ⟨ha1, ha2, ha3, ha4, ha5, h67⟩ |
    ⟨ha1, ha2, ha3, ha4, ha5, h67⟩
  · let e : Fin 5 ↪ Fin 5 := c5ReverseFromThreeEmbedding
    apply C.hasTopologicalMinor_K33_of_cyclic_eight_point_C5_nonadjacent_overlaps
      f (k + 1) (e.trans B)
    · exact ⟨by simpa [L, ha1, add_assoc, e, c5ReverseFromThreeEmbedding] using hleft 3,
        by simpa [R, ha5, add_assoc, e, c5ReverseFromThreeEmbedding] using hright 3⟩
    · exact ⟨by simpa [R, ha4, add_assoc, e, c5ReverseFromThreeEmbedding] using hright 2,
        by simpa [L, ht0, add_assoc, e, c5ReverseFromThreeEmbedding] using hleft 2⟩
    · exact ⟨by simpa [R, ha3, add_assoc, e, c5ReverseFromThreeEmbedding] using hright 1,
        by simpa [L, ha1, add_assoc, e, c5ReverseFromThreeEmbedding] using hleft 1⟩
    · exact ⟨by simpa [R, ha2, add_assoc, e, c5ReverseFromThreeEmbedding] using hright 0,
        by simpa [L, ht0, add_assoc, e, c5ReverseFromThreeEmbedding] using hleft 0⟩
    · rcases h67 with h | h
      · exact ⟨by simpa [L, h.1, add_assoc, e, c5ReverseFromThreeEmbedding] using hleft 4,
          by simpa [R, h.2, add_assoc, e, c5ReverseFromThreeEmbedding] using hright 4⟩
      · exact ⟨by simpa [R, h.2, add_assoc, e, c5ReverseFromThreeEmbedding] using hright 4,
          by simpa [L, h.1, add_assoc, e, c5ReverseFromThreeEmbedding] using hleft 4⟩
  · apply C.hasTopologicalMinor_K33_of_cyclic_eight_point_C5_nonadjacent_overlaps f k B
    · exact ⟨by simpa [L, ht0] using hleft 0,
        by simpa [R, ha2] using hright 0⟩
    · exact ⟨by simpa [R, ha3] using hright 1,
        by simpa [L, ha1] using hleft 1⟩
    · exact ⟨by simpa [R, ha4] using hright 2,
        by simpa [L, ht0] using hleft 2⟩
    · exact ⟨by simpa [R, ha5] using hright 3,
        by simpa [L, ha1] using hleft 3⟩
    · rcases h67 with h | h
      · exact ⟨by simpa [L, h.1] using hleft 4,
          by simpa [R, h.2] using hright 4⟩
      · exact ⟨by simpa [R, h.2] using hright 4,
          by simpa [L, h.1] using hleft 4⟩

/-- The nonadjacent two-overlap exact `C₅` configuration gives `K₃,₃`
without any endpoint-orientation or cut assumption. -/
theorem hasTopologicalMinor_K33_of_exact_C5_two_nonadjacent_overlaps
    (B : Fin 5 ↪ C.Bridge) (x y : Fin 5 → V)
    (hx : ∀ i, x i ∈ (B i).attachments) (hy : ∀ i, y i ∈ (B i).attachments)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates ({x i, y i} : Set V) ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i))
    (h02 : ¬ Disjoint ({x 0, y 0} : Set V) ({x 2, y 2} : Set V))
    (h13 : ¬ Disjoint ({x 1, y 1} : Set V) ({x 3, y 3} : Set V))
    (h24 : Disjoint ({x 2, y 2} : Set V) ({x 4, y 4} : Set V))
    (h30 : Disjoint ({x 3, y 3} : Set V) ({x 0, y 0} : Set V))
    (h41 : Disjoint ({x 4, y 4} : Set V) ({x 1, y 1} : Set V)) :
    HasTopologicalMinor G K33 := by
  obtain ⟨a, b, hs, ha, hb, ha02, ha13, hAlt'⟩ :=
    C.exists_oriented_C5_nonadjacent_overlaps B x y hx hy hAlt h02 h13
  exact C.hasTopologicalMinor_K33_of_exact_C5_two_nonadjacent_overlaps_oriented
    B a b ha hb hAlt' ha02 ha13
    (by simpa only [hs 2, hs 4] using h24)
    (by simpa only [hs 3, hs 0] using h30)
    (by simpa only [hs 4, hs 1] using h41)

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- In the consecutive three-overlap pattern only `02`, `03`, and `13`
may meet. -/
theorem exact_C5_disjoint_except_02_03_13
    (B : Fin 5 ↪ C.Bridge) (x y : Fin 5 → V)
    (hx : ∀ i, x i ∈ (B i).attachments)
    (hy : ∀ i, y i ∈ (B i).attachments)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates ({x i, y i} : Set V) ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i))
    (h24 : Disjoint ({x 2, y 2} : Set V) ({x 4, y 4} : Set V))
    (h41 : Disjoint ({x 4, y 4} : Set V) ({x 1, y 1} : Set V)) :
    ∀ i j, i ≠ j →
      ¬ ((i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨
         (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨
         (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1)) →
      Disjoint ({x i, y i} : Set V) ({x j, y j} : Set V) := by
  intro i j hij hnot
  have hc {i j : Fin 5} (hne : i ≠ j)
      (h : finRotate 5 i = j ∨ finRotate 5 j = i) :
      Disjoint ({x i, y i} : Set V) ({x j, y j} : Set V) :=
    C.consecutive_endpoint_pairs_disjoint_of_C5 B x y hx hy hAlt i j hne h
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact hc (by decide) (by decide)
  · exact (hnot (Or.inl ⟨rfl, rfl⟩)).elim
  · exact (hnot (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))).elim
  · exact hc (by decide) (by decide)
  · exact hc (by decide) (by decide)
  · exact (hij rfl).elim
  · exact hc (by decide) (by decide)
  · exact (hnot (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl ⟨rfl, rfl⟩)))))).elim
  · exact h41.symm
  · exact (hnot (Or.inr (Or.inl ⟨rfl, rfl⟩))).elim
  · exact hc (by decide) (by decide)
  · exact (hij rfl).elim
  · exact hc (by decide) (by decide)
  · exact h24
  · exact (hnot (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))).elim
  · exact (hnot (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr ⟨rfl, rfl⟩)))))).elim
  · exact hc (by decide) (by decide)
  · exact (hij rfl).elim
  · exact hc (by decide) (by decide)
  · exact hc (by decide) (by decide)
  · exact h41
  · exact h24.symm
  · exact hc (by decide) (by decide)
  · exact (hij rfl).elim

/-- In the split three-overlap pattern only `02`, `03`, and `14` may meet. -/
theorem exact_C5_disjoint_except_02_03_14
    (B : Fin 5 ↪ C.Bridge) (x y : Fin 5 → V)
    (hx : ∀ i, x i ∈ (B i).attachments)
    (hy : ∀ i, y i ∈ (B i).attachments)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates ({x i, y i} : Set V) ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i))
    (h13 : Disjoint ({x 1, y 1} : Set V) ({x 3, y 3} : Set V))
    (h24 : Disjoint ({x 2, y 2} : Set V) ({x 4, y 4} : Set V)) :
    ∀ i j, i ≠ j →
      ¬ ((i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨
         (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨
         (i = 1 ∧ j = 4) ∨ (i = 4 ∧ j = 1)) →
      Disjoint ({x i, y i} : Set V) ({x j, y j} : Set V) := by
  intro i j hij hnot
  have hc {i j : Fin 5} (hne : i ≠ j)
      (h : finRotate 5 i = j ∨ finRotate 5 j = i) :
      Disjoint ({x i, y i} : Set V) ({x j, y j} : Set V) :=
    C.consecutive_endpoint_pairs_disjoint_of_C5 B x y hx hy hAlt i j hne h
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact hc (by decide) (by decide)
  · exact (hnot (Or.inl ⟨rfl, rfl⟩)).elim
  · exact (hnot (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))).elim
  · exact hc (by decide) (by decide)
  · exact hc (by decide) (by decide)
  · exact (hij rfl).elim
  · exact hc (by decide) (by decide)
  · exact h13
  · exact (hnot (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl ⟨rfl, rfl⟩)))))).elim
  · exact (hnot (Or.inr (Or.inl ⟨rfl, rfl⟩))).elim
  · exact hc (by decide) (by decide)
  · exact (hij rfl).elim
  · exact hc (by decide) (by decide)
  · exact h24
  · exact (hnot (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))).elim
  · exact h13.symm
  · exact hc (by decide) (by decide)
  · exact (hij rfl).elim
  · exact hc (by decide) (by decide)
  · exact hc (by decide) (by decide)
  · exact (hnot (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr ⟨rfl, rfl⟩)))))).elim
  · exact h24.symm
  · exact hc (by decide) (by decide)
  · exact (hij rfl).elim

/-- Endpoint separation outside the three consecutive overlap pairs. -/
theorem exact_C5_endpoint_ne_except_02_03_13
    (B : Fin 5 ↪ C.Bridge) (x y : Fin 5 → V)
    (hx : ∀ i, x i ∈ (B i).attachments)
    (hy : ∀ i, y i ∈ (B i).attachments)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates ({x i, y i} : Set V) ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i))
    (h24 : Disjoint ({x 2, y 2} : Set V) ({x 4, y 4} : Set V))
    (h41 : Disjoint ({x 4, y 4} : Set V) ({x 1, y 1} : Set V)) :
    ∀ i j, i ≠ j →
      ¬ ((i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨
         (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨
         (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1)) →
      x i ≠ x j ∧ x i ≠ y j ∧ y i ≠ x j ∧ y i ≠ y j := by
  intro i j hij hnot
  exact four_endpoint_ne_of_pair_disjoint
    (C.exact_C5_disjoint_except_02_03_13
      B x y hx hy hAlt h24 h41 i j hij hnot)

/-- Endpoint separation outside the three split overlap pairs. -/
theorem exact_C5_endpoint_ne_except_02_03_14
    (B : Fin 5 ↪ C.Bridge) (x y : Fin 5 → V)
    (hx : ∀ i, x i ∈ (B i).attachments)
    (hy : ∀ i, y i ∈ (B i).attachments)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates ({x i, y i} : Set V) ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i))
    (h13 : Disjoint ({x 1, y 1} : Set V) ({x 3, y 3} : Set V))
    (h24 : Disjoint ({x 2, y 2} : Set V) ({x 4, y 4} : Set V)) :
    ∀ i j, i ≠ j →
      ¬ ((i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨
         (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨
         (i = 1 ∧ j = 4) ∨ (i = 4 ∧ j = 1)) →
      x i ≠ x j ∧ x i ≠ y j ∧ y i ≠ x j ∧ y i ≠ y j := by
  intro i j hij hnot
  exact four_endpoint_ne_of_pair_disjoint
    (C.exact_C5_disjoint_except_02_03_14
      B x y hx hy hAlt h13 h24 i j hij hnot)

/-- Canonically orient the consecutive three-overlap pattern
`02`, `03`, `13` as
`x₀ = x₂`, `y₀ = x₃`, `y₁ = y₃`. -/
theorem exists_oriented_C5_three_consecutive_overlaps
    (B : Fin 5 ↪ C.Bridge) (x y : Fin 5 → V)
    (hx : ∀ i, x i ∈ (B i).attachments)
    (hy : ∀ i, y i ∈ (B i).attachments)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates ({x i, y i} : Set V) ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i))
    (hov02 : ¬ Disjoint ({x 0, y 0} : Set V) ({x 2, y 2} : Set V))
    (hov30 : ¬ Disjoint ({x 3, y 3} : Set V) ({x 0, y 0} : Set V))
    (hov13 : ¬ Disjoint ({x 1, y 1} : Set V) ({x 3, y 3} : Set V)) :
    ∃ X Y : Fin 5 → V,
      (∀ i, ({X i, Y i} : Set V) = {x i, y i}) ∧
      (∀ i, X i ∈ (B i).attachments) ∧
      (∀ i, Y i ∈ (B i).attachments) ∧
      X 0 = X 2 ∧ Y 0 = X 3 ∧ Y 1 = Y 3 ∧
      ∀ i j, i ≠ j →
        (C.Alternates ({X i, Y i} : Set V) ({X j, Y j} : Set V) ↔
          finRotate 5 i = j ∨ finRotate 5 j = i) := by
  classical
  have hov03 : ¬ Disjoint ({x 0, y 0} : Set V) ({x 3, y 3} : Set V) :=
    fun h => hov30 h.symm
  obtain ⟨a, b, hs, ha, hb, h02, h03, hAlt'⟩ :=
    C.exists_oriented_C5_adjacent_overlaps
      B x y hx hy hAlt hov02 hov03
  have hov13' :
      ¬ Disjoint ({a 1, b 1} : Set V) ({a 3, b 3} : Set V) := by
    simpa only [hs 1, hs 3] using hov13
  have hd01 :=
    C.consecutive_endpoint_pairs_disjoint_of_C5
      B a b ha hb hAlt' 0 1 (by decide) (by decide)
  have common3_ne_pair1
      (h : a 1 = a 3 ∨ b 1 = a 3) : False := by
    have H := Set.disjoint_left.mp hd01
    rcases h with h | h
    · have e : a 1 = b 0 := h.trans h03.symm
      exact H
        (show a 1 ∈ ({a 0, b 0} : Set V) by simp [e])
        (show a 1 ∈ ({a 1, b 1} : Set V) by simp)
    · have e : b 1 = b 0 := h.trans h03.symm
      exact H
        (show b 1 ∈ ({a 0, b 0} : Set V) by simp [e])
        (show b 1 ∈ ({a 1, b 1} : Set V) by simp)
  rcases C.exact_C5_single_overlap a b hAlt'
      (show (1 : Fin 5) ≠ 3 by decide) hov13' with h | h | h | h
  · exact (common3_ne_pair1 (Or.inl h.1)).elim
  · let X : Fin 5 → V := fun i => if i = 1 then b i else a i
    let Y : Fin 5 → V := fun i => if i = 1 then a i else b i
    have hs' (i : Fin 5) : ({X i, Y i} : Set V) = {x i, y i} := by
      by_cases hi : i = 1
      · subst i; simpa [X, Y, Set.pair_comm] using hs 1
      · simpa [X, Y, hi] using hs i
    have hX (i : Fin 5) : X i ∈ (B i).attachments := by
      by_cases hi : i = 1
      · subst i; simpa [X] using hb 1
      · simpa [X, hi] using ha i
    have hY (i : Fin 5) : Y i ∈ (B i).attachments := by
      by_cases hi : i = 1
      · subst i; simpa [Y] using ha 1
      · simpa [Y, hi] using hb i
    have hAltX : ∀ i j, i ≠ j →
        (C.Alternates ({X i, Y i} : Set V) ({X j, Y j} : Set V) ↔
          finRotate 5 i = j ∨ finRotate 5 j = i) := by
      intro i j hij
      rw [hs' i, hs' j]
      exact hAlt i j hij
    refine ⟨X, Y, hs', hX, hY, ?_, ?_, ?_, hAltX⟩
    · simpa [X] using h02
    · simpa [X, Y] using h03
    · simpa [X, Y] using h.1
  · exact (common3_ne_pair1 (Or.inr h.1)).elim
  · exact ⟨a, b, hs, ha, hb, h02, h03, h.1, hAlt'⟩

/-- Canonically orient the split three-overlap pattern
`02`, `03`, `14` as
`x₀ = x₂`, `y₀ = x₃`, `x₁ = x₄`. -/
theorem exists_oriented_C5_split_three_overlaps
    (B : Fin 5 ↪ C.Bridge) (x y : Fin 5 → V)
    (hx : ∀ i, x i ∈ (B i).attachments)
    (hy : ∀ i, y i ∈ (B i).attachments)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates ({x i, y i} : Set V) ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i))
    (hov02 : ¬ Disjoint ({x 0, y 0} : Set V) ({x 2, y 2} : Set V))
    (hov30 : ¬ Disjoint ({x 3, y 3} : Set V) ({x 0, y 0} : Set V))
    (hov41 : ¬ Disjoint ({x 4, y 4} : Set V) ({x 1, y 1} : Set V)) :
    ∃ X Y : Fin 5 → V,
      (∀ i, ({X i, Y i} : Set V) = {x i, y i}) ∧
      (∀ i, X i ∈ (B i).attachments) ∧
      (∀ i, Y i ∈ (B i).attachments) ∧
      X 0 = X 2 ∧ Y 0 = X 3 ∧ X 1 = X 4 ∧
      ∀ i j, i ≠ j →
        (C.Alternates ({X i, Y i} : Set V) ({X j, Y j} : Set V) ↔
          finRotate 5 i = j ∨ finRotate 5 j = i) := by
  classical
  have hov03 : ¬ Disjoint ({x 0, y 0} : Set V) ({x 3, y 3} : Set V) :=
    fun h => hov30 h.symm
  obtain ⟨a, b, hs, ha, hb, h02, h03, hAlt'⟩ :=
    C.exists_oriented_C5_adjacent_overlaps
      B x y hx hy hAlt hov02 hov03
  have hov14 :
      ¬ Disjoint ({a 1, b 1} : Set V) ({a 4, b 4} : Set V) := by
    intro h
    exact hov41 (by simpa only [hs 4, hs 1] using h.symm)
  have finish (S : Finset (Fin 5))
      (h0 : 0 ∉ S) (h2 : 2 ∉ S) (h3 : 3 ∉ S)
      (hc : (if (1 : Fin 5) ∈ S then b 1 else a 1) =
        (if (4 : Fin 5) ∈ S then b 4 else a 4)) :
      ∃ X Y : Fin 5 → V,
        (∀ i, ({X i, Y i} : Set V) = {x i, y i}) ∧
        (∀ i, X i ∈ (B i).attachments) ∧
        (∀ i, Y i ∈ (B i).attachments) ∧
        X 0 = X 2 ∧ Y 0 = X 3 ∧ X 1 = X 4 ∧
        ∀ i j, i ≠ j →
          (C.Alternates ({X i, Y i} : Set V) ({X j, Y j} : Set V) ↔
            finRotate 5 i = j ∨ finRotate 5 j = i) := by
    let X : Fin 5 → V := fun i => if i ∈ S then b i else a i
    let Y : Fin 5 → V := fun i => if i ∈ S then a i else b i
    have hs' (i : Fin 5) : ({X i, Y i} : Set V) = {x i, y i} := by
      by_cases hi : i ∈ S
      · simpa [X, Y, hi, Set.pair_comm] using hs i
      · simpa [X, Y, hi] using hs i
    have hX (i : Fin 5) : X i ∈ (B i).attachments := by
      by_cases hi : i ∈ S
      · simpa [X, hi] using hb i
      · simpa [X, hi] using ha i
    have hY (i : Fin 5) : Y i ∈ (B i).attachments := by
      by_cases hi : i ∈ S
      · simpa [Y, hi] using ha i
      · simpa [Y, hi] using hb i
    have hAltX : ∀ i j, i ≠ j →
        (C.Alternates ({X i, Y i} : Set V) ({X j, Y j} : Set V) ↔
          finRotate 5 i = j ∨ finRotate 5 j = i) := by
      intro i j hij
      rw [hs' i, hs' j]
      exact hAlt i j hij
    refine ⟨X, Y, hs', hX, hY, ?_, ?_, ?_, hAltX⟩
    · simpa [X, h0, h2] using h02
    · simpa [X, Y, h0, h3] using h03
    · simpa [X] using hc
  rcases C.exact_C5_single_overlap a b hAlt'
      (show (1 : Fin 5) ≠ 4 by decide) hov14 with h | h | h | h
  · exact finish ∅ (by simp) (by simp) (by simp) (by simpa using h.1)
  · exact finish {4} (by simp) (by simp) (by simp) (by simpa using h.1)
  · exact finish {1} (by simp) (by simp) (by simp) (by simpa using h.1)
  · exact finish {1, 4} (by simp) (by simp) (by simp) (by simpa using h.1)

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- Sort an injective finite family of cycle vertices and translate its
ranks so that the first selected vertex has cyclic rank zero. -/
private theorem exists_cyclic_ranks_of_cycle_vertices {n : ℕ} [NeZero n]
    (z : Fin n → V) (hz : Function.Injective z)
    (hzC : ∀ i, z i ∈ C.vertices) :
    ∃ f : Fin n ↪o Fin C.walk.length, ∃ k : Fin n, ∃ t : Fin n → Fin n,
      Function.Injective t ∧ t 0 = 0 ∧
      ∀ i, C.vertexAt (f (k + t i)) = z i := by
  classical
  have hex (i : Fin n) :
      ∃ p : Fin C.walk.length, C.vertexAt p = z i := by
    have h := hzC i
    rw [← C.range_vertexAt] at h
    exact h
  choose p hp using hex
  have hp_inj : Function.Injective p := by
    intro i j h
    apply hz
    rw [← hp i, ← hp j, h]
  obtain ⟨f, r, hr, hfr⟩ :=
    exists_ordered_ranks (⟨p, hp_inj⟩ : Fin n ↪ Fin C.walk.length)
  let k : Fin n := r 0
  let t : Fin n → Fin n := fun i => r i - k
  have ht0 : t 0 = 0 := sub_self _
  have ht : Function.Injective t := by
    intro i j h
    apply hr
    have h' := congrArg (fun q : Fin n => q + k) h
    simpa only [t, sub_add_cancel] using h'
  have hkt (i : Fin n) : k + t i = r i := by
    change k + (r i - k) = r i
    rw [add_comm, sub_add_cancel]
  refine ⟨f, k, t, ht, ht0, ?_⟩
  intro i
  rw [hkt, hfr i]
  exact hp i

/-- The canonical consecutive three-overlap family has exactly seven
selected cycle vertices. -/
@[deprecated_arg h13 _h13 (since := "2026-12-07")]
theorem exact_C5_three_consecutive_overlap_seven_vertices_distinct
    (B : Fin 5 ↪ C.Bridge) (x y : Fin 5 → V)
    (hx : ∀ i, x i ∈ (B i).attachments)
    (hy : ∀ i, y i ∈ (B i).attachments)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates ({x i, y i} : Set V) ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i))
    (h02 : x 0 = x 2) (h03 : y 0 = x 3) (_h13 : y 1 = y 3)
    (h24 : Disjoint ({x 2, y 2} : Set V) ({x 4, y 4} : Set V))
    (h41 : Disjoint ({x 4, y 4} : Set V) ({x 1, y 1} : Set V)) :
    Function.Injective
      (![x 0, x 1, x 4, y 0, y 4, y 2, y 1] : Fin 7 → V) := by
  classical
  have hp := C.five_endpoint_pair_ne_of_C5 x y hAlt
  have hn :=
    C.exact_C5_endpoint_ne_except_02_03_13
      B x y hx hy hAlt h24 h41

  obtain ⟨h01xx, h01xy, h01yx, h01yy⟩ :=
    hn 0 1 (by decide) (by decide)
  obtain ⟨h04xx, h04xy, h04yx, h04yy⟩ :=
    hn 0 4 (by decide) (by decide)
  obtain ⟨h12xx, h12xy, h12yx, h12yy⟩ :=
    hn 1 2 (by decide) (by decide)
  obtain ⟨h14xx, h14xy, h14yx, h14yy⟩ :=
    hn 1 4 (by decide) (by decide)
  obtain ⟨h23xx, h23xy, h23yx, h23yy⟩ :=
    hn 2 3 (by decide) (by decide)
  obtain ⟨h24xx, h24xy, h24yx, h24yy⟩ :=
    hn 2 4 (by decide) (by decide)
  obtain ⟨h34xx, h34xy, h34yx, h34yy⟩ :=
    hn 3 4 (by decide) (by decide)

  have h03v : x 0 ≠ y 0 := hp 0
  have h16v : x 1 ≠ y 1 := hp 1
  have h24v : x 4 ≠ y 4 := hp 4

  have h05v : x 0 ≠ y 2 := by
    intro h
    exact hp 2 (h02.symm.trans h)

  have h35v : y 0 ≠ y 2 := by
    intro h
    exact
      (C.no_double_endpoint_overlap_of_C5 x y hAlt
        (show (0 : Fin 5) ≠ 2 by decide))
        (Or.inl ⟨h02, h⟩)

  have h03y : x 0 ≠ y 3 := by
    intro h
    exact
      (C.no_double_endpoint_overlap_of_C5 x y hAlt
        (show (0 : Fin 5) ≠ 3 by decide))
        (Or.inr ⟨h, h03⟩)

  have hy03 : y 0 ≠ y 3 := by
    intro h
    exact hp 3 (h03.symm.trans h)

  have h01 : x 0 ≠ x 1 := h01xx
  have h02' : x 0 ≠ x 4 := h04xx
  have h04 : x 0 ≠ y 4 := h04xy
  have h06 : x 0 ≠ y 1 := h01xy
  have h12 : x 1 ≠ x 4 := h14xx
  have h13' : x 1 ≠ y 0 := h01yx.symm
  have h14 : x 1 ≠ y 4 := h14xy
  have h15 : x 1 ≠ y 2 := h12xy
  have h23 : x 4 ≠ y 0 := h04yx.symm
  have h25 : x 4 ≠ y 2 := h24yx.symm
  have h26 : x 4 ≠ y 1 := h14yx.symm
  have h34 : y 0 ≠ y 4 := h04yy
  have h36 : y 0 ≠ y 1 := h01yy
  have h45 : y 4 ≠ y 2 := h24yy.symm
  have h46 : y 4 ≠ y 1 := h14yy.symm
  have h56 : y 2 ≠ y 1 := h12yy.symm

  intro i j h
  fin_cases i <;> fin_cases j <;> simp at h ⊢
  all_goals
    first
    | exact (h01 h).elim
    | exact (h01 h.symm).elim
    | exact (h02' h).elim
    | exact (h02' h.symm).elim
    | exact (h03v h).elim
    | exact (h03v h.symm).elim
    | exact (h04 h).elim
    | exact (h04 h.symm).elim
    | exact (h05v h).elim
    | exact (h05v h.symm).elim
    | exact (h06 h).elim
    | exact (h06 h.symm).elim
    | exact (h12 h).elim
    | exact (h12 h.symm).elim
    | exact (h13' h).elim
    | exact (h13' h.symm).elim
    | exact (h14 h).elim
    | exact (h14 h.symm).elim
    | exact (h15 h).elim
    | exact (h15 h.symm).elim
    | exact (h16v h).elim
    | exact (h16v h.symm).elim
    | exact (h23 h).elim
    | exact (h23 h.symm).elim
    | exact (h24v h).elim
    | exact (h24v h.symm).elim
    | exact (h25 h).elim
    | exact (h25 h.symm).elim
    | exact (h26 h).elim
    | exact (h26 h.symm).elim
    | exact (h34 h).elim
    | exact (h34 h.symm).elim
    | exact (h35v h).elim
    | exact (h35v h.symm).elim
    | exact (h36 h).elim
    | exact (h36 h.symm).elim
    | exact (h45 h).elim
    | exact (h45 h.symm).elim
    | exact (h46 h).elim
    | exact (h46 h.symm).elim
    | exact (h56 h).elim
    | exact (h56 h.symm).elim

/-- The canonical split three-overlap family also has exactly seven
selected cycle vertices. -/
theorem exact_C5_split_three_overlap_seven_vertices_distinct
    (B : Fin 5 ↪ C.Bridge) (x y : Fin 5 → V)
    (hx : ∀ i, x i ∈ (B i).attachments)
    (hy : ∀ i, y i ∈ (B i).attachments)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates ({x i, y i} : Set V) ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i))
    (h02 : x 0 = x 2) (h03 : y 0 = x 3) (h14 : x 1 = x 4)
    (h13 : Disjoint ({x 1, y 1} : Set V) ({x 3, y 3} : Set V))
    (h24 : Disjoint ({x 2, y 2} : Set V) ({x 4, y 4} : Set V)) :
    Function.Injective
      (![x 0, x 1, y 0, y 4, y 2, y 3, y 1] : Fin 7 → V) := by
  classical
  have hp := C.five_endpoint_pair_ne_of_C5 x y hAlt
  have hn :=
    C.exact_C5_endpoint_ne_except_02_03_14
      B x y hx hy hAlt h13 h24

  obtain ⟨h01xx, h01xy, h01yx, h01yy⟩ :=
    hn 0 1 (by decide) (by decide)
  obtain ⟨h04xx, h04xy, h04yx, h04yy⟩ :=
    hn 0 4 (by decide) (by decide)
  obtain ⟨h12xx, h12xy, h12yx, h12yy⟩ :=
    hn 1 2 (by decide) (by decide)
  obtain ⟨h13xx, h13xy, h13yx, h13yy⟩ :=
    hn 1 3 (by decide) (by decide)
  obtain ⟨h23xx, h23xy, h23yx, h23yy⟩ :=
    hn 2 3 (by decide) (by decide)
  obtain ⟨h24xx, h24xy, h24yx, h24yy⟩ :=
    hn 2 4 (by decide) (by decide)
  obtain ⟨h34xx, h34xy, h34yx, h34yy⟩ :=
    hn 3 4 (by decide) (by decide)

  have h02v : x 0 ≠ y 0 := hp 0
  have h16v : x 1 ≠ y 1 := hp 1

  have hx0y2 : x 0 ≠ y 2 := by
    intro h
    exact hp 2 (h02.symm.trans h)

  have hy0y2 : y 0 ≠ y 2 := by
    intro h
    exact
      (C.no_double_endpoint_overlap_of_C5 x y hAlt
        (show (0 : Fin 5) ≠ 2 by decide))
        (Or.inl ⟨h02, h⟩)

  have hx0y3 : x 0 ≠ y 3 := by
    intro h
    exact
      (C.no_double_endpoint_overlap_of_C5 x y hAlt
        (show (0 : Fin 5) ≠ 3 by decide))
        (Or.inr ⟨h, h03⟩)

  have hy0y3 : y 0 ≠ y 3 := by
    intro h
    exact hp 3 (h03.symm.trans h)

  have hx1y4 : x 1 ≠ y 4 := by
    intro h
    exact hp 4 (h14.symm.trans h)

  have hy1y4 : y 1 ≠ y 4 := by
    intro h
    exact
      (C.no_double_endpoint_overlap_of_C5 x y hAlt
        (show (1 : Fin 5) ≠ 4 by decide))
        (Or.inl ⟨h14, h⟩)

  have h01 : x 0 ≠ x 1 := h01xx
  have h03' : x 0 ≠ y 4 := h04xy
  have h06 : x 0 ≠ y 1 := h01xy
  have h12 : x 1 ≠ y 0 := h01yx.symm
  have h14' : x 1 ≠ y 2 := h12xy
  have h15 : x 1 ≠ y 3 := h13xy
  have h23 : y 0 ≠ y 4 := h04yy
  have h26 : y 0 ≠ y 1 := h01yy
  have h34 : y 4 ≠ y 2 := h24yy.symm
  have h35 : y 4 ≠ y 3 := h34yy.symm
  have h45 : y 2 ≠ y 3 := h23yy
  have h46 : y 2 ≠ y 1 := h12yy.symm
  have h56 : y 3 ≠ y 1 := h13yy.symm

  intro i j h
  fin_cases i <;> fin_cases j <;> simp at h ⊢
  all_goals
    first
    | exact (h01 h).elim
    | exact (h01 h.symm).elim
    | exact (h02v h).elim
    | exact (h02v h.symm).elim
    | exact (h03' h).elim
    | exact (h03' h.symm).elim
    | exact (hx0y2 h).elim
    | exact (hx0y2 h.symm).elim
    | exact (hx0y3 h).elim
    | exact (hx0y3 h.symm).elim
    | exact (h06 h).elim
    | exact (h06 h.symm).elim
    | exact (h12 h).elim
    | exact (h12 h.symm).elim
    | exact (hx1y4 h).elim
    | exact (hx1y4 h.symm).elim
    | exact (h14' h).elim
    | exact (h14' h.symm).elim
    | exact (h15 h).elim
    | exact (h15 h.symm).elim
    | exact (h16v h).elim
    | exact (h16v h.symm).elim
    | exact (h23 h).elim
    | exact (h23 h.symm).elim
    | exact (hy0y2 h).elim
    | exact (hy0y2 h.symm).elim
    | exact (hy0y3 h).elim
    | exact (hy0y3 h.symm).elim
    | exact (h26 h).elim
    | exact (h26 h.symm).elim
    | exact (h34 h).elim
    | exact (h34 h.symm).elim
    | exact (h35 h).elim
    | exact (h35 h.symm).elim
    | exact (hy1y4 h).elim
    | exact (hy1y4 h.symm).elim
    | exact (h45 h).elim
    | exact (h45 h.symm).elim
    | exact (h46 h).elim
    | exact (h46 h.symm).elim
    | exact (h56 h).elim
    | exact (h56 h.symm).elim

/-- Cyclic ranks of the seven vertices in the consecutive three-overlap
configuration. -/
theorem exists_cyclic_ranks_C5_three_consecutive_overlaps
    (B : Fin 5 ↪ C.Bridge) (x y : Fin 5 → V)
    (hx : ∀ i, x i ∈ (B i).attachments)
    (hy : ∀ i, y i ∈ (B i).attachments)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates ({x i, y i} : Set V) ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i))
    (h02 : x 0 = x 2) (h03 : y 0 = x 3) (h13 : y 1 = y 3)
    (h24 : Disjoint ({x 2, y 2} : Set V) ({x 4, y 4} : Set V))
    (h41 : Disjoint ({x 4, y 4} : Set V) ({x 1, y 1} : Set V)) :
    ∃ f : Fin 7 ↪o Fin C.walk.length, ∃ k : Fin 7, ∃ t : Fin 7 → Fin 7,
      Function.Injective t ∧ t 0 = 0 ∧
      ∀ i,
        C.vertexAt (f (k + t i)) =
          (![x 0, x 1, x 4, y 0, y 4, y 2, y 1] : Fin 7 → V) i := by
  classical
  let z : Fin 7 → V := ![x 0, x 1, x 4, y 0, y 4, y 2, y 1]
  have hz : Function.Injective z :=
    C.exact_C5_three_consecutive_overlap_seven_vertices_distinct
      B x y hx hy hAlt h02 h03 h13 h24 h41
  have hzC (i : Fin 7) : z i ∈ C.vertices := by
    fin_cases i
    · exact (B 0).attachments_subset (hx 0)
    · exact (B 1).attachments_subset (hx 1)
    · exact (B 4).attachments_subset (hx 4)
    · exact (B 0).attachments_subset (hy 0)
    · exact (B 4).attachments_subset (hy 4)
    · exact (B 2).attachments_subset (hy 2)
    · exact (B 1).attachments_subset (hy 1)
  simpa only [z] using C.exists_cyclic_ranks_of_cycle_vertices z hz hzC

/-- Cyclic ranks of the seven vertices in the split three-overlap
configuration. -/
theorem exists_cyclic_ranks_C5_split_three_overlaps
    (B : Fin 5 ↪ C.Bridge) (x y : Fin 5 → V)
    (hx : ∀ i, x i ∈ (B i).attachments)
    (hy : ∀ i, y i ∈ (B i).attachments)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates ({x i, y i} : Set V) ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i))
    (h02 : x 0 = x 2) (h03 : y 0 = x 3) (h14 : x 1 = x 4)
    (h13 : Disjoint ({x 1, y 1} : Set V) ({x 3, y 3} : Set V))
    (h24 : Disjoint ({x 2, y 2} : Set V) ({x 4, y 4} : Set V)) :
    ∃ f : Fin 7 ↪o Fin C.walk.length, ∃ k : Fin 7, ∃ t : Fin 7 → Fin 7,
      Function.Injective t ∧ t 0 = 0 ∧
      ∀ i,
        C.vertexAt (f (k + t i)) =
          (![x 0, x 1, y 0, y 4, y 2, y 3, y 1] : Fin 7 → V) i := by
  classical
  let z : Fin 7 → V := ![x 0, x 1, y 0, y 4, y 2, y 3, y 1]
  have hz : Function.Injective z :=
    C.exact_C5_split_three_overlap_seven_vertices_distinct
      B x y hx hy hAlt h02 h03 h14 h13 h24
  have hzC (i : Fin 7) : z i ∈ C.vertices := by
    fin_cases i
    · exact (B 0).attachments_subset (hx 0)
    · exact (B 1).attachments_subset (hx 1)
    · exact (B 0).attachments_subset (hy 0)
    · exact (B 4).attachments_subset (hy 4)
    · exact (B 2).attachments_subset (hy 2)
    · exact (B 3).attachments_subset (hy 3)
    · exact (B 1).attachments_subset (hy 1)
  simpa only [z] using C.exists_cyclic_ranks_of_cycle_vertices z hz hzC

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- The cyclic seven-point word
`(0/2),1,4,(0/3),4,2,(3/1)` contains a subdivision of `K₃,₃`,
independently of the linear cut of `C.walk`. -/
theorem hasTopologicalMinor_K33_of_cyclic_seven_point_C5_three_consecutive_overlaps
    (f : Fin 7 ↪o Fin C.walk.length) (k : Fin 7) (B : Fin 5 ↪ C.Bridge)
    (h03 : C.vertexAt (f (k + 0)) ∈ (B 0).attachments ∧
      C.vertexAt (f (k + 3)) ∈ (B 0).attachments)
    (h16 : C.vertexAt (f (k + 1)) ∈ (B 1).attachments ∧
      C.vertexAt (f (k + 6)) ∈ (B 1).attachments)
    (h50 : C.vertexAt (f (k + 5)) ∈ (B 2).attachments ∧
      C.vertexAt (f (k + 0)) ∈ (B 2).attachments)
    (h36 : C.vertexAt (f (k + 3)) ∈ (B 3).attachments ∧
      C.vertexAt (f (k + 6)) ∈ (B 3).attachments)
    (h24 : C.vertexAt (f (k + 2)) ∈ (B 4).attachments ∧
      C.vertexAt (f (k + 4)) ∈ (B 4).attachments) :
    HasTopologicalMinor G K33 := by
  classical
  let sh : Fin 7 ↪ Fin 7 := ⟨fun i => k + i, fun _ _ h => add_left_cancel h⟩
  let a : Fin 7 ↪ V := (sh.trans f.toEmbedding).trans C.vertexAt
  have ha (i : Fin 7) : a i ∈ C.vertices := C.vertexAt_mem (f (sh i))
  have hne (i j : Fin 7) (hij : i ≠ j) : a i ≠ a j := a.injective.ne hij
  have hrot (i : Fin 7) : finRotate 7 (sh i) = sh (finRotate 7 i) := by
    change finRotate 7 (k + i) = k + finRotate 7 i
    simp only [finRotate_apply, add_assoc]

  let P0 := (B 0).route h03.1 h03.2 (hne 0 3 (by decide))
  let P1 := (B 1).route h16.1 h16.2 (hne 1 6 (by decide))
  let P2 := (B 2).route h50.1 h50.2 (hne 5 0 (by decide))
  let P3 := (B 3).route h36.1 h36.2 (hne 3 6 (by decide))
  let P4 := (B 4).route h24.1 h24.2 (hne 2 4 (by decide))

  have gapC {s : Fin 7} {x : V}
      (h : ∃ t, C.Gap f s t ∧ C.vertexAt t = x) : x ∈ C.vertices := by
    obtain ⟨t, _, rfl⟩ := h
    exact C.vertexAt_mem t
  have gapN {s : Fin 7} {x : V}
      (h : ∃ t, C.Gap f s t ∧ C.vertexAt t = x) (r : Fin 7) : x ≠ a r := by
    rintro rfl
    obtain ⟨t, ht, he⟩ := h
    apply C.gap_avoids_marked f s (sh r) ht
    exact C.vertexAt.injective he

  have harc (i : Fin 7) :
      ∃ A : G.Walk (a i) (a (finRotate 7 i)), A.IsPath ∧
        ∀ {x : V}, x ∈ internalVertexSet A →
          ∃ t, C.Gap f (sh i) t ∧ C.vertexAt t = x := by
    have h := C.exists_cyclicGapArc (n := 7) (by decide) f (sh i)
    rw [hrot i] at h
    exact h

  obtain ⟨A01, hA01, hA01loc⟩ :
      ∃ A : G.Walk (a 0) (a 1), A.IsPath ∧
        ∀ {x : V}, x ∈ internalVertexSet A →
          ∃ t, C.Gap f (sh 0) t ∧ C.vertexAt t = x := harc 0
  obtain ⟨A12, hA12, hA12loc⟩ :
      ∃ A : G.Walk (a 1) (a 2), A.IsPath ∧
        ∀ {x : V}, x ∈ internalVertexSet A →
          ∃ t, C.Gap f (sh 1) t ∧ C.vertexAt t = x := harc 1
  obtain ⟨A23, hA23, hA23loc⟩ :
      ∃ A : G.Walk (a 2) (a 3), A.IsPath ∧
        ∀ {x : V}, x ∈ internalVertexSet A →
          ∃ t, C.Gap f (sh 2) t ∧ C.vertexAt t = x := harc 2
  obtain ⟨A45, hA45, hA45loc⟩ :
      ∃ A : G.Walk (a 4) (a 5), A.IsPath ∧
        ∀ {x : V}, x ∈ internalVertexSet A →
          ∃ t, C.Gap f (sh 4) t ∧ C.vertexAt t = x := harc 4
  obtain ⟨A56, hA56, hA56loc⟩ :
      ∃ A : G.Walk (a 5) (a 6), A.IsPath ∧
        ∀ {x : V}, x ∈ internalVertexSet A →
          ∃ t, C.Gap f (sh 5) t ∧ C.vertexAt t = x := harc 5

  have arcC {i j : Fin 7} (A : G.Walk (a i) (a j))
      (hA : ∀ {x : V}, x ∈ internalVertexSet A →
        ∃ t, C.Gap f (sh i) t ∧ C.vertexAt t = x)
      {x : V} (hx : x ∈ A.support) : x ∈ C.vertices := by
    by_cases hi : x = a i
    · rw [hi]; exact ha i
    by_cases hj : x = a j
    · rw [hj]; exact ha j
    exact gapC (hA ⟨hx, hi, hj⟩)

  have arcN {i j : Fin 7} (A : G.Walk (a i) (a j))
      (hA : ∀ {x : V}, x ∈ internalVertexSet A →
        ∃ t, C.Gap f (sh i) t ∧ C.vertexAt t = x)
      {r : Fin 7} (hx : a r ∈ A.support) : r = i ∨ r = j := by
    by_cases hi : r = i
    · exact Or.inl hi
    by_cases hj : r = j
    · exact Or.inr hj
    exact (gapN (hA ⟨hx, hne r i hi, hne r j hj⟩) r rfl).elim

  have hP4A45 {x : V} (hp : x ∈ P4.walk.support)
      (hc : x ∈ A45.support) : x = a 4 := by
    have hxC := arcC A45 hA45loc hc
    rcases (P4.on_cycle_iff_endpoint hp).mp hxC with h2 | h4
    · subst x
      have hm := arcN A45 hA45loc hc
      exact ((show ¬((2 : Fin 7) = 4 ∨ (2 : Fin 7) = 5) by decide) hm).elim
    · exact h4

  let U : G.Walk (a 2) (a 5) := P4.walk.append A45
  have hU : U.IsPath := by
    apply P4.isPath.append_of_common_eq hA45
    intro x hp hc
    exact hP4A45 hp hc

  let g : Fin 5 ↪ Fin 7 := ⟨![0, 1, 2, 4, 5], by decide⟩
  let region (t : Fin 11) (x : V) : Prop :=
    if ht : t.val < 5 then
      ∃ q, C.Gap f (sh (g ⟨t.val, ht⟩)) q ∧ C.vertexAt q = x
    else if _ : t.val < 10 then
      x ∈ (B ⟨t.val - 5, by omega⟩).interior
    else x = a 4

  have hdisj {t u : Fin 11} (htu : t ≠ u) {x : V}
      (ht : region t x) (hu : region u x) : False := by
    by_cases ht5 : t.val < 5
    · have htG : ∃ q, C.Gap f (sh (g ⟨t.val, ht5⟩)) q ∧
          C.vertexAt q = x := by simpa [region, ht5] using ht
      by_cases hu5 : u.val < 5
      · have huG : ∃ q, C.Gap f (sh (g ⟨u.val, hu5⟩)) q ∧
            C.vertexAt q = x := by simpa [region, hu5] using hu
        obtain ⟨q, hq, hqx⟩ := htG
        obtain ⟨r, hr, hrx⟩ := huG
        have hqr : q = r := C.vertexAt.injective (hqx.trans hrx.symm)
        subst r
        have hgu : sh (g ⟨t.val, ht5⟩) ≠ sh (g ⟨u.val, hu5⟩) := by
          intro h
          have e : (⟨t.val, ht5⟩ : Fin 5) = ⟨u.val, hu5⟩ :=
            g.injective (sh.injective h)
          exact htu (Fin.ext (by simpa using congrArg Fin.val e))
        exact C.gap_disjoint f hgu hq hr
      · by_cases hu10 : u.val < 10
        · have huI : x ∈ (B ⟨u.val - 5, by omega⟩).interior := by
            simpa [region, hu5, hu10] using hu
          exact (B _).interior_not_on_cycle huI (gapC htG)
        · have huJ : x = a 4 := by simpa [region, hu5, hu10] using hu
          exact (gapN htG 4) huJ
    · by_cases ht10 : t.val < 10
      · have htI : x ∈ (B ⟨t.val - 5, by omega⟩).interior := by
          simpa [region, ht5, ht10] using ht
        by_cases hu5 : u.val < 5
        · have huG : ∃ q, C.Gap f (sh (g ⟨u.val, hu5⟩)) q ∧
              C.vertexAt q = x := by simpa [region, hu5] using hu
          exact (B _).interior_not_on_cycle htI (gapC huG)
        · by_cases hu10 : u.val < 10
          · have huI : x ∈ (B ⟨u.val - 5, by omega⟩).interior := by
              simpa [region, hu5, hu10] using hu
            have hB := B.injective (Bridge.eq_of_common_interior htI huI)
            have hv := congrArg Fin.val hB
            have hsub : t.val - 5 = u.val - 5 := by
              simpa using hv
            exact htu
              (fin_eq_of_sub_val_eq (by omega) (by omega) hsub)
          · have huJ : x = a 4 := by simpa [region, hu5, hu10] using hu
            exact (B _).interior_not_on_cycle htI (huJ ▸ ha 4)
      · have htJ : x = a 4 := by simpa [region, ht5, ht10] using ht
        by_cases hu5 : u.val < 5
        · have huG : ∃ q, C.Gap f (sh (g ⟨u.val, hu5⟩)) q ∧
              C.vertexAt q = x := by simpa [region, hu5] using hu
          exact (gapN huG 4) htJ
        · by_cases hu10 : u.val < 10
          · have huI : x ∈ (B ⟨u.val - 5, by omega⟩).interior := by
              simpa [region, hu5, hu10] using hu
            exact (B _).interior_not_on_cycle huI (htJ ▸ ha 4)
          · apply htu
            apply Fin.ext
            have htt := t.isLt
            have huu := u.isLt
            omega

  let ix : Fin 3 ⊕ Fin 3 ↪ Fin 7 :=
    { toFun := Sum.elim ![0, 2, 6] ![1, 3, 5], inj' := by decide }
  let b : Fin 3 ⊕ Fin 3 ↪ V := ix.trans a

  have hix4 (z : Fin 3 ⊕ Fin 3) : ix z ≠ 4 := by
    rcases z with z | z <;> fin_cases z <;> decide

  have hav (t : Fin 11) {x : V} (h : region t x) :
      x ∉ Set.range b := by
    rintro ⟨z, hz⟩
    change a (ix z) = x at hz
    by_cases ht5 : t.val < 5
    · have hG : ∃ q, C.Gap f (sh (g ⟨t.val, ht5⟩)) q ∧
          C.vertexAt q = x := by simpa [region, ht5] using h
      exact (gapN hG (ix z)) hz.symm
    · by_cases ht10 : t.val < 10
      · have hI : x ∈ (B ⟨t.val - 5, by omega⟩).interior := by
          simpa [region, ht5, ht10] using h
        exact (B _).interior_not_on_cycle hI (hz ▸ ha _)
      · have hJ : x = a 4 := by simpa [region, ht5, ht10] using h
        exact hix4 z (a.injective (hz.trans hJ))

  have hA01' {x : V} (h : x ∈ internalVertexSet A01) : region 0 x := by
    simpa [region, g] using hA01loc h
  have hA12' {x : V} (h : x ∈ internalVertexSet A12) : region 1 x := by
    simpa [region, g] using hA12loc h
  have hA23' {x : V} (h : x ∈ internalVertexSet A23) : region 2 x := by
    simpa [region, g] using hA23loc h
  have hA45' {x : V} (h : x ∈ internalVertexSet A45) : region 3 x := by
    simpa [region, g] using hA45loc h
  have hA56' {x : V} (h : x ∈ internalVertexSet A56) : region 4 x := by
    simpa [region, g] using hA56loc h

  have hP0 {x : V} (h : x ∈ internalVertexSet P0.walk) : region 5 x := by
    simpa [region] using P0.internal_mem x h.1 h.2.1 h.2.2
  have hP1 {x : V} (h : x ∈ internalVertexSet P1.walk) : region 6 x := by
    simpa [region] using P1.internal_mem x h.1 h.2.1 h.2.2
  have hP2 {x : V} (h : x ∈ internalVertexSet P2.walk) : region 7 x := by
    simpa [region] using P2.internal_mem x h.1 h.2.1 h.2.2
  have hP3 {x : V} (h : x ∈ internalVertexSet P3.walk) : region 8 x := by
    simpa [region] using P3.internal_mem x h.1 h.2.1 h.2.2
  have hP4 {x : V} (h : x ∈ internalVertexSet P4.walk) : region 9 x := by
    simpa [region] using P4.internal_mem x h.1 h.2.1 h.2.2
  have hJ4 : region 10 (a 4) := by simp [region]

  have hUloc {x : V} (h : x ∈ internalVertexSet U) :
      ∃ t ∈ ({3, 9, 10} : Finset (Fin 11)), region t x := by
    change x ∈ internalVertexSet (P4.walk.append A45) at h
    rcases (Walk.mem_support_append_iff _ _).mp h.1 with hp | hc
    · by_cases h4 : x = a 4
      · exact ⟨10, by simp, h4.symm ▸ hJ4⟩
      · exact ⟨9, by simp, hP4 ⟨hp, h.2.1, h4⟩⟩
    · by_cases h4 : x = a 4
      · exact ⟨10, by simp, h4.symm ▸ hJ4⟩
      · exact ⟨3, by simp, hA45' ⟨hc, h4, h.2.2⟩⟩

  let q : ∀ i j : Fin 3, G.Walk (b (.inl i)) (b (.inr j)) :=
    Fin.cases
      (Fin.cases A01
        (Fin.cases P0.walk (Fin.cases P2.walk.reverse (fun j => j.elim0))))
      (Fin.cases
        (Fin.cases A12.reverse
          (Fin.cases A23 (Fin.cases U (fun j => j.elim0))))
        (Fin.cases
          (Fin.cases P1.walk.reverse
            (Fin.cases P3.walk.reverse
              (Fin.cases A56.reverse (fun j => j.elim0))))
          (fun i => i.elim0)))

  let labels : Fin 3 → Fin 3 → Finset (Fin 11) :=
    ![
      ![{0}, {5}, {7}],
      ![{1}, {2}, {3, 9, 10}],
      ![{6}, {8}, {4}]
    ]

  have hlabels : ∀ i j r s, (i, j) ≠ (r, s) →
      Disjoint (labels i j) (labels r s) := by decide

  have hq (i j : Fin 3) : (q i j).IsPath := by
    fin_cases i <;> fin_cases j
    · exact hA01
    · exact P0.isPath
    · exact P2.isPath.reverse
    · exact hA12.reverse
    · exact hA23
    · exact hU
    · exact P1.isPath.reverse
    · exact P3.isPath.reverse
    · exact hA56.reverse

  have hloc (i j : Fin 3) {x : V}
      (h : x ∈ internalVertexSet (q i j)) :
      ∃ t ∈ labels i j, region t x := by
    fin_cases i <;> fin_cases j
    · exact ⟨0, by simp [labels], hA01' h⟩
    · exact ⟨5, by simp [labels], hP0 h⟩
    · change x ∈ internalVertexSet P2.walk.reverse at h
      rw [internalVertexSet_reverse] at h
      exact ⟨7, by simp [labels], hP2 h⟩
    · change x ∈ internalVertexSet A12.reverse at h
      rw [internalVertexSet_reverse] at h
      exact ⟨1, by simp [labels], hA12' h⟩
    · exact ⟨2, by simp [labels], hA23' h⟩
    · exact hUloc h
    · change x ∈ internalVertexSet P1.walk.reverse at h
      rw [internalVertexSet_reverse] at h
      exact ⟨6, by simp [labels], hP1 h⟩
    · change x ∈ internalVertexSet P3.walk.reverse at h
      rw [internalVertexSet_reverse] at h
      exact ⟨8, by simp [labels], hP3 h⟩
    · change x ∈ internalVertexSet A56.reverse at h
      rw [internalVertexSet_reverse] at h
      exact ⟨4, by simp [labels], hA56' h⟩

  have havoid (i j : Fin 3) {x : V}
      (h : x ∈ internalVertexSet (q i j)) : x ∉ Set.range b := by
    obtain ⟨t, _, ht⟩ := hloc i j h
    exact hav t ht

  have hd (i j r s : Fin 3) (hne' : (i, j) ≠ (r, s)) :
      Disjoint (internalVertexSet (q i j))
        (internalVertexSet (q r s)) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨t, ht, htx⟩ := hloc i j hx
    obtain ⟨u, hu, hux⟩ := hloc r s hy
    have htu : t ≠ u := by
      rintro rfl
      exact Finset.disjoint_left.mp (hlabels i j r s hne') ht hu
    exact hdisj htu htx hux

  exact ⟨Model.ofBipartitePaths b q hq
    (fun i j _ h => havoid i j h) hd⟩

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem endpointCross_succ_seven :
    ∀ a b c d : Fin 7,
      endpointCross (a + 1) (b + 1) (c + 1) (d + 1) ↔ endpointCross a b c d := by
  decide +kernel

private theorem endpointCross_add_seven :
    ∀ k a b c d : Fin 7,
      endpointCross (k + a) (k + b) (k + c) (k + d) ↔ endpointCross a b c d := by
  intro k
  induction k using Fin.induction with
  | zero => intro a b c d; simp
  | succ k hk =>
      intro a b c d
      have he (a : Fin 7) : k.succ + a = (k.castSucc + a) + 1 := by
        rw [← Fin.coeSucc_eq_succ, add_right_comm]
      simpa only [he] using
        (endpointCross_succ_seven (k.castSucc + a) (k.castSucc + b)
          (k.castSucc + c) (k.castSucc + d)).trans (hk a b c d)

/-- Six positive strictly increasing elements of `Fin 7` exhaust `1,...,6`. -/
private lemma fin7_six_chain_eq
    (a b c d e f : Fin 7) (ha : 0 < a)
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) (hef : e < f) :
    a = 1 ∧ b = 2 ∧ c = 3 ∧ d = 4 ∧ e = 5 ∧ f = 6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- The canonical consecutive-three-overlap ranks have only the standard
cyclic word and its reflection; the two occurrences of bridge `4` may swap. -/
private theorem seven_three_consecutive_rank_orders
    (t : Fin 7 → Fin 7) (ht : Function.Injective t) (ht0 : t 0 = 0)
    (hc01 : endpointCross (t 0) (t 3) (t 1) (t 6))
    (hc12 : endpointCross (t 1) (t 6) (t 0) (t 5))
    (hc23 : endpointCross (t 0) (t 5) (t 3) (t 6))
    (hc34 : endpointCross (t 3) (t 6) (t 2) (t 4))
    (hc04 : endpointCross (t 2) (t 4) (t 0) (t 3))
    (hn14 : ¬ endpointCross (t 1) (t 6) (t 2) (t 4))
    (hn24 : ¬ endpointCross (t 0) (t 5) (t 2) (t 4)) :
    (t 1 = 1 ∧ t 3 = 3 ∧ t 5 = 5 ∧ t 6 = 6 ∧
      ((t 2 = 2 ∧ t 4 = 4) ∨ (t 2 = 4 ∧ t 4 = 2))) ∨
    (t 6 = 1 ∧ t 5 = 2 ∧ t 3 = 4 ∧ t 1 = 6 ∧
      ((t 2 = 3 ∧ t 4 = 5) ∨ (t 2 = 5 ∧ t 4 = 3))) := by
  have hpos (i : Fin 7) (hi : i ≠ 0) : (0 : Fin 7) < t i := by
    have h := ht.ne hi
    rw [ht0] at h
    omega
  have hp1 := hpos 1 (by decide)
  have hp2 := hpos 2 (by decide)
  have hp3 := hpos 3 (by decide)
  have hp4 := hpos 4 (by decide)
  have hp5 := hpos 5 (by decide)
  have hp6 := hpos 6 (by decide)

  rw [ht0] at hc01 hc12 hc23 hc04 hn24
  by_cases h16 : t 1 < t 6

  · have h136 : t 1 < t 3 ∧ t 3 < t 6 := by
      have h := hc01
      rw [endpointCross,
        min_eq_left (show (0 : Fin 7) ≤ t 3 by omega),
        max_eq_right (show (0 : Fin 7) ≤ t 3 by omega),
        min_eq_left h16.le, max_eq_right h16.le] at h
      rcases h with h | h <;> omega

    have h156 : t 1 < t 5 ∧ t 5 < t 6 := by
      have h := hc12
      rw [endpointCross, min_eq_left h16.le, max_eq_right h16.le,
        min_eq_left (show (0 : Fin 7) ≤ t 5 by omega),
        max_eq_right (show (0 : Fin 7) ≤ t 5 by omega)] at h
      rcases h with h | h <;> omega

    have h35 : t 3 < t 5 := by
      have h := hc23
      rw [endpointCross,
        min_eq_left (show (0 : Fin 7) ≤ t 5 by omega),
        max_eq_right (show (0 : Fin 7) ≤ t 5 by omega),
        min_eq_left h136.2.le, max_eq_right h136.2.le] at h
      rcases h with h | h <;> omega

    by_cases h24 : t 2 < t 4

    · have h234 : t 2 < t 3 ∧ t 3 < t 4 := by
        have h := hc04
        rw [endpointCross, min_eq_left h24.le, max_eq_right h24.le,
          min_eq_left (show (0 : Fin 7) ≤ t 3 by omega),
          max_eq_right (show (0 : Fin 7) ≤ t 3 by omega)] at h
        rcases h with h | h <;> omega

      have h46 : t 4 < t 6 := by
        have h := hc34
        rw [endpointCross, min_eq_left h136.2.le, max_eq_right h136.2.le,
          min_eq_left h24.le, max_eq_right h24.le] at h
        rcases h with h | h <;> omega

      have h45 : t 4 < t 5 := by
        by_contra h
        have h54 : t 5 < t 4 := by
          have hn := ht.ne (show (5 : Fin 7) ≠ 4 by decide)
          omega
        apply hn24
        rw [endpointCross,
          min_eq_left (show (0 : Fin 7) ≤ t 5 by omega),
          max_eq_right (show (0 : Fin 7) ≤ t 5 by omega),
          min_eq_left h24.le, max_eq_right h24.le]
        exact Or.inl ⟨by omega, by omega, h54⟩

      have h12 : t 1 < t 2 := by
        by_contra h
        have h21 : t 2 < t 1 := by
          have hn := ht.ne (show (2 : Fin 7) ≠ 1 by decide)
          omega
        apply hn14
        rw [endpointCross, min_eq_left h16.le, max_eq_right h16.le,
          min_eq_left h24.le, max_eq_right h24.le]
        exact Or.inr ⟨h21, by omega, h46⟩

      obtain ⟨e1, e2, e3, e4, e5, e6⟩ :=
        fin7_six_chain_eq (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
          hp1 h12 h234.1 h234.2 h45 h156.2
      exact Or.inl ⟨e1, e3, e5, e6, Or.inl ⟨e2, e4⟩⟩

    · have h42 : t 4 < t 2 := by
        have hn := ht.ne (show (4 : Fin 7) ≠ 2 by decide)
        omega

      have h432 : t 4 < t 3 ∧ t 3 < t 2 := by
        have h := hc04
        rw [endpointCross, min_eq_right h42.le, max_eq_left h42.le,
          min_eq_left (show (0 : Fin 7) ≤ t 3 by omega),
          max_eq_right (show (0 : Fin 7) ≤ t 3 by omega)] at h
        rcases h with h | h <;> omega

      have h26 : t 2 < t 6 := by
        have h := hc34
        rw [endpointCross, min_eq_left h136.2.le, max_eq_right h136.2.le,
          min_eq_right h42.le, max_eq_left h42.le] at h
        rcases h with h | h <;> omega

      have h25 : t 2 < t 5 := by
        by_contra h
        have h52 : t 5 < t 2 := by
          have hn := ht.ne (show (5 : Fin 7) ≠ 2 by decide)
          omega
        apply hn24
        rw [endpointCross,
          min_eq_left (show (0 : Fin 7) ≤ t 5 by omega),
          max_eq_right (show (0 : Fin 7) ≤ t 5 by omega),
          min_eq_right h42.le, max_eq_left h42.le]
        exact Or.inl ⟨by omega, by omega, h52⟩

      have h14 : t 1 < t 4 := by
        by_contra h
        have h41 : t 4 < t 1 := by
          have hn := ht.ne (show (4 : Fin 7) ≠ 1 by decide)
          omega
        apply hn14
        rw [endpointCross, min_eq_left h16.le, max_eq_right h16.le,
          min_eq_right h42.le, max_eq_left h42.le]
        exact Or.inr ⟨h41, by omega, h26⟩

      obtain ⟨e1, e4, e3, e2, e5, e6⟩ :=
        fin7_six_chain_eq (t 1) (t 4) (t 3) (t 2) (t 5) (t 6)
          hp1 h14 h432.1 h432.2 h25 h156.2
      exact Or.inl ⟨e1, e3, e5, e6, Or.inr ⟨e2, e4⟩⟩

  · have h61 : t 6 < t 1 := by
      have hn := ht.ne (show (6 : Fin 7) ≠ 1 by decide)
      omega

    have h631 : t 6 < t 3 ∧ t 3 < t 1 := by
      have h := hc01
      rw [endpointCross,
        min_eq_left (show (0 : Fin 7) ≤ t 3 by omega),
        max_eq_right (show (0 : Fin 7) ≤ t 3 by omega),
        min_eq_right h61.le, max_eq_left h61.le] at h
      rcases h with h | h <;> omega

    have h651 : t 6 < t 5 ∧ t 5 < t 1 := by
      have h := hc12
      rw [endpointCross, min_eq_right h61.le, max_eq_left h61.le,
        min_eq_left (show (0 : Fin 7) ≤ t 5 by omega),
        max_eq_right (show (0 : Fin 7) ≤ t 5 by omega)] at h
      rcases h with h | h <;> omega

    have h53 : t 5 < t 3 := by
      have h := hc23
      rw [endpointCross,
        min_eq_left (show (0 : Fin 7) ≤ t 5 by omega),
        max_eq_right (show (0 : Fin 7) ≤ t 5 by omega),
        min_eq_right h631.1.le, max_eq_left h631.1.le] at h
      rcases h with h | h <;> omega

    by_cases h24 : t 2 < t 4

    · have h234 : t 2 < t 3 ∧ t 3 < t 4 := by
        have h := hc04
        rw [endpointCross, min_eq_left h24.le, max_eq_right h24.le,
          min_eq_left (show (0 : Fin 7) ≤ t 3 by omega),
          max_eq_right (show (0 : Fin 7) ≤ t 3 by omega)] at h
        rcases h with h | h <;> omega

      have h62 : t 6 < t 2 := by
        have h := hc34
        rw [endpointCross, min_eq_right h631.1.le, max_eq_left h631.1.le,
          min_eq_left h24.le, max_eq_right h24.le] at h
        rcases h with h | h <;> omega

      have h52 : t 5 < t 2 := by
        by_contra h
        have h25 : t 2 < t 5 := by
          have hn := ht.ne (show (2 : Fin 7) ≠ 5 by decide)
          omega
        apply hn24
        rw [endpointCross,
          min_eq_left (show (0 : Fin 7) ≤ t 5 by omega),
          max_eq_right (show (0 : Fin 7) ≤ t 5 by omega),
          min_eq_left h24.le, max_eq_right h24.le]
        exact Or.inl ⟨by omega, h25, by omega⟩

      have h41 : t 4 < t 1 := by
        by_contra h
        have h14 : t 1 < t 4 := by
          have hn := ht.ne (show (1 : Fin 7) ≠ 4 by decide)
          omega
        apply hn14
        rw [endpointCross, min_eq_right h61.le, max_eq_left h61.le,
          min_eq_left h24.le, max_eq_right h24.le]
        exact Or.inl ⟨h62, by omega, h14⟩

      obtain ⟨e6, e5, e2, e3, e4, e1⟩ :=
        fin7_six_chain_eq (t 6) (t 5) (t 2) (t 3) (t 4) (t 1)
          hp6 h651.1 h52 h234.1 h234.2 h41
      exact Or.inr ⟨e6, e5, e3, e1, Or.inl ⟨e2, e4⟩⟩

    · have h42 : t 4 < t 2 := by
        have hn := ht.ne (show (4 : Fin 7) ≠ 2 by decide)
        omega

      have h432 : t 4 < t 3 ∧ t 3 < t 2 := by
        have h := hc04
        rw [endpointCross, min_eq_right h42.le, max_eq_left h42.le,
          min_eq_left (show (0 : Fin 7) ≤ t 3 by omega),
          max_eq_right (show (0 : Fin 7) ≤ t 3 by omega)] at h
        rcases h with h | h <;> omega

      have h64 : t 6 < t 4 := by
        have h := hc34
        rw [endpointCross, min_eq_right h631.1.le, max_eq_left h631.1.le,
          min_eq_right h42.le, max_eq_left h42.le] at h
        rcases h with h | h <;> omega

      have h54 : t 5 < t 4 := by
        by_contra h
        have h45 : t 4 < t 5 := by
          have hn := ht.ne (show (4 : Fin 7) ≠ 5 by decide)
          omega
        apply hn24
        rw [endpointCross,
          min_eq_left (show (0 : Fin 7) ≤ t 5 by omega),
          max_eq_right (show (0 : Fin 7) ≤ t 5 by omega),
          min_eq_right h42.le, max_eq_left h42.le]
        exact Or.inl ⟨by omega, h45, by omega⟩

      have h21 : t 2 < t 1 := by
        by_contra h
        have h12 : t 1 < t 2 := by
          have hn := ht.ne (show (1 : Fin 7) ≠ 2 by decide)
          omega
        apply hn14
        rw [endpointCross, min_eq_right h61.le, max_eq_left h61.le,
          min_eq_right h42.le, max_eq_left h42.le]
        exact Or.inl ⟨h64, by omega, h12⟩

      obtain ⟨e6, e5, e4, e3, e2, e1⟩ :=
        fin7_six_chain_eq (t 6) (t 5) (t 4) (t 3) (t 2) (t 1)
          hp6 h651.1 h54 h432.1 h432.2 h21
      exact Or.inr ⟨e6, e5, e3, e1, Or.inr ⟨e2, e4⟩⟩

/-- Canonically oriented consecutive three-overlap exact `C₅` families
contain a subdivision of `K₃,₃`. -/
theorem hasTopologicalMinor_K33_of_exact_C5_three_consecutive_overlaps_oriented
    (B : Fin 5 ↪ C.Bridge) (x y : Fin 5 → V)
    (hx : ∀ i, x i ∈ (B i).attachments) (hy : ∀ i, y i ∈ (B i).attachments)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates ({x i, y i} : Set V) ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i))
    (h02 : x 0 = x 2) (h03 : y 0 = x 3) (h13 : y 1 = y 3)
    (h24 : Disjoint ({x 2, y 2} : Set V) ({x 4, y 4} : Set V))
    (h41 : Disjoint ({x 4, y 4} : Set V) ({x 1, y 1} : Set V)) :
    HasTopologicalMinor G K33 := by
  classical
  obtain ⟨f, k, t, ht, ht0, hpos⟩ :=
    C.exists_cyclic_ranks_C5_three_consecutive_overlaps
      B x y hx hy hAlt h02 h03 h13 h24 h41
  let L : Fin 5 → Fin 7 := ![0, 1, 0, 3, 2]
  let R : Fin 5 → Fin 7 := ![3, 6, 5, 6, 4]
  have hL (i : Fin 5) :
      (![x 0, x 1, x 4, y 0, y 4, y 2, y 1] : Fin 7 → V) (L i) = x i := by
    fin_cases i <;> first | rfl | exact h02 | exact h03
  have hR (i : Fin 5) :
      (![x 0, x 1, x 4, y 0, y 4, y 2, y 1] : Fin 7 → V) (R i) = y i := by
    fin_cases i <;> first | rfl | exact h13
  have hLR : ∀ i, L i ≠ R i := by decide
  have hl (i : Fin 5) : C.vertexAt (f (k + t (L i))) ∈ (B i).attachments := by
    rw [hpos, hL]; exact hx i
  have hr (i : Fin 5) : C.vertexAt (f (k + t (R i))) ∈ (B i).attachments := by
    rw [hpos, hR]; exact hy i
  have hcross (i j : Fin 5) (hij : i ≠ j) :
      endpointCross (t (L i)) (t (R i)) (t (L j)) (t (R j)) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i := by
    rw [← endpointCross_add_seven k, ← C.alternates_orderEmbedding_iff_endpointCross f]
    · simpa only [hpos, hL, hR] using hAlt i j hij
    · exact fun h => ht.ne (hLR i) (add_left_cancel h)
    · exact fun h => ht.ne (hLR j) (add_left_cancel h)

  have hc01 := (hcross 0 1 (by decide)).2 (by decide)
  have hc12 := (hcross 1 2 (by decide)).2 (by decide)
  have hc23 := (hcross 2 3 (by decide)).2 (by decide)
  have hc34 := (hcross 3 4 (by decide)).2 (by decide)
  have hc04 := (hcross 0 4 (by decide)).2 (by decide)
  have hn14 : ¬ endpointCross (t (L 1)) (t (R 1)) (t (L 4)) (t (R 4)) := by
    intro h
    exact (show ¬(finRotate 5 1 = 4 ∨ finRotate 5 4 = 1) by decide)
      ((hcross 1 4 (by decide)).1 h)
  have hn24 : ¬ endpointCross (t (L 2)) (t (R 2)) (t (L 4)) (t (R 4)) := by
    intro h
    exact (show ¬(finRotate 5 2 = 4 ∨ finRotate 5 4 = 2) by decide)
      ((hcross 2 4 (by decide)).1 h)

  have ho := seven_three_consecutive_rank_orders t ht ht0
    (by simpa [L, R] using hc01) (by simpa [L, R] using hc12)
    (by simpa [L, R] using hc23) (by simpa [L, R] using hc34)
    (by simpa only [L, R, endpointCross, or_comm] using hc04) (by simpa [L, R] using hn14)
    (by simpa [L, R] using hn24)
  rcases ho with ⟨h1, h3, h5, h6, h24r⟩ | ⟨h6, h5, h3, h1, h24r⟩
  · apply C.hasTopologicalMinor_K33_of_cyclic_seven_point_C5_three_consecutive_overlaps f k B
    · exact ⟨by simpa [L, ht0] using hl 0, by simpa [R, h3] using hr 0⟩
    · exact ⟨by simpa [L, h1] using hl 1, by simpa [R, h6] using hr 1⟩
    · exact ⟨by simpa [R, h5] using hr 2, by simpa [L, ht0] using hl 2⟩
    · exact ⟨by simpa [L, h3] using hl 3, by simpa [R, h6] using hr 3⟩
    · rcases h24r with h | h
      · exact ⟨by simpa [L, h.1] using hl 4, by simpa [R, h.2] using hr 4⟩
      · exact ⟨by simpa [R, h.2] using hr 4, by simpa [L, h.1] using hl 4⟩
  · let e : Fin 5 ↪ Fin 5 := c5ReverseFromThreeEmbedding
    apply C.hasTopologicalMinor_K33_of_cyclic_seven_point_C5_three_consecutive_overlaps
      f (k + 1) (e.trans B)
    · exact ⟨by simpa [e, R, h6, add_assoc, c5ReverseFromThreeEmbedding] using hr 3,
        by simpa [e, L, h3, add_assoc, c5ReverseFromThreeEmbedding] using hl 3⟩
    · exact ⟨by simpa [e, R, h5, add_assoc, c5ReverseFromThreeEmbedding] using hr 2,
        by simpa [e, L, ht0, add_assoc, c5ReverseFromThreeEmbedding] using hl 2⟩
    · exact ⟨by simpa [e, L, h1, add_assoc, c5ReverseFromThreeEmbedding] using hl 1,
        by simpa [e, R, h6, add_assoc, c5ReverseFromThreeEmbedding] using hr 1⟩
    · exact ⟨by simpa [e, R, h3, add_assoc, c5ReverseFromThreeEmbedding] using hr 0,
        by simpa [e, L, ht0, add_assoc, c5ReverseFromThreeEmbedding] using hl 0⟩
    · rcases h24r with h | h
      · exact ⟨by simpa [e, L, h.1, add_assoc, c5ReverseFromThreeEmbedding] using hl 4,
          by simpa [e, R, h.2, add_assoc, c5ReverseFromThreeEmbedding] using hr 4⟩
      · exact ⟨by simpa [e, R, h.2, add_assoc, c5ReverseFromThreeEmbedding] using hr 4,
          by simpa [e, L, h.1, add_assoc, c5ReverseFromThreeEmbedding] using hl 4⟩

/-- The consecutive three-overlap exact `C₅` configuration gives `K₃,₃`
without endpoint-orientation or cut assumptions. -/
theorem hasTopologicalMinor_K33_of_exact_C5_three_consecutive_overlaps
    (B : Fin 5 ↪ C.Bridge) (x y : Fin 5 → V)
    (hx : ∀ i, x i ∈ (B i).attachments) (hy : ∀ i, y i ∈ (B i).attachments)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates ({x i, y i} : Set V) ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i))
    (h02 : ¬ Disjoint ({x 0, y 0} : Set V) ({x 2, y 2} : Set V))
    (h30 : ¬ Disjoint ({x 3, y 3} : Set V) ({x 0, y 0} : Set V))
    (h13 : ¬ Disjoint ({x 1, y 1} : Set V) ({x 3, y 3} : Set V))
    (h24 : Disjoint ({x 2, y 2} : Set V) ({x 4, y 4} : Set V))
    (h41 : Disjoint ({x 4, y 4} : Set V) ({x 1, y 1} : Set V)) :
    HasTopologicalMinor G K33 := by
  obtain ⟨a, b, hs, ha, hb, h02', h03', h13', hAlt'⟩ :=
    C.exists_oriented_C5_three_consecutive_overlaps B x y hx hy hAlt h02 h30 h13
  exact C.hasTopologicalMinor_K33_of_exact_C5_three_consecutive_overlaps_oriented
    B a b ha hb hAlt' h02' h03' h13'
    (by simpa only [hs 2, hs 4] using h24)
    (by simpa only [hs 4, hs 1] using h41)

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- The cyclic split three-overlap word
`(0/2),(1/4),(0/3),4,2,3,1` gives a subdivision of `K₃,₃`,
independently of the linear cut of `C.walk`. -/
theorem hasTopologicalMinor_K33_of_cyclic_seven_point_C5_split_three_overlaps
    (f : Fin 7 ↪o Fin C.walk.length) (k : Fin 7) (B : Fin 5 ↪ C.Bridge)
    (h02 : C.vertexAt (f (k + 0)) ∈ (B 0).attachments ∧
      C.vertexAt (f (k + 2)) ∈ (B 0).attachments)
    (h16 : C.vertexAt (f (k + 1)) ∈ (B 1).attachments ∧
      C.vertexAt (f (k + 6)) ∈ (B 1).attachments)
    (h40 : C.vertexAt (f (k + 4)) ∈ (B 2).attachments ∧
      C.vertexAt (f (k + 0)) ∈ (B 2).attachments)
    (h25 : C.vertexAt (f (k + 2)) ∈ (B 3).attachments ∧
      C.vertexAt (f (k + 5)) ∈ (B 3).attachments)
    (h13 : C.vertexAt (f (k + 1)) ∈ (B 4).attachments ∧
      C.vertexAt (f (k + 3)) ∈ (B 4).attachments) :
    HasTopologicalMinor G K33 := by
  classical
  let sh : Fin 7 ↪ Fin 7 := ⟨fun i => k + i, fun _ _ h => add_left_cancel h⟩
  let a : Fin 7 ↪ V := (sh.trans f.toEmbedding).trans C.vertexAt
  have ha (i : Fin 7) : a i ∈ C.vertices := C.vertexAt_mem (f (sh i))
  have hne (i j : Fin 7) (h : i ≠ j) : a i ≠ a j := a.injective.ne h
  have hrot (i : Fin 7) : finRotate 7 (sh i) = sh (finRotate 7 i) := by
    change finRotate 7 (k + i) = k + finRotate 7 i
    simp only [finRotate_apply, add_assoc]

  let P0 := (B 0).route h02.1 h02.2 (hne 0 2 (by decide))
  let P1 := (B 1).route h16.1 h16.2 (hne 1 6 (by decide))
  let P2 := (B 2).route h40.1 h40.2 (hne 4 0 (by decide))
  let P3 := (B 3).route h25.1 h25.2 (hne 2 5 (by decide))
  let P4 := (B 4).route h13.1 h13.2 (hne 1 3 (by decide))

  have gapC {s : Fin 7} {x : V}
      (h : ∃ q, C.Gap f s q ∧ C.vertexAt q = x) : x ∈ C.vertices := by
    obtain ⟨q, _, rfl⟩ := h
    exact C.vertexAt_mem q
  have gapN {s : Fin 7} {x : V}
      (h : ∃ q, C.Gap f s q ∧ C.vertexAt q = x) (r : Fin 7) : x ≠ a r := by
    rintro rfl
    obtain ⟨q, hq, he⟩ := h
    apply C.gap_avoids_marked f s (sh r) hq
    exact C.vertexAt.injective he

  have harc (i : Fin 7) :
      ∃ A : G.Walk (a i) (a (finRotate 7 i)), A.IsPath ∧
        ∀ {x}, x ∈ internalVertexSet A →
          ∃ q, C.Gap f (sh i) q ∧ C.vertexAt q = x := by
    have h := C.exists_cyclicGapArc (n := 7) (by decide) f (sh i)
    rw [hrot i] at h
    exact h

  obtain ⟨A01, hA01, hA01loc⟩ :
      ∃ A : G.Walk (a 0) (a 1), A.IsPath ∧
        ∀ {x}, x ∈ internalVertexSet A →
          ∃ q, C.Gap f (sh 0) q ∧ C.vertexAt q = x := harc 0
  obtain ⟨A23, hA23, hA23loc⟩ :
      ∃ A : G.Walk (a 2) (a 3), A.IsPath ∧
        ∀ {x}, x ∈ internalVertexSet A →
          ∃ q, C.Gap f (sh 2) q ∧ C.vertexAt q = x := harc 2
  obtain ⟨A34, hA34, hA34loc⟩ :
      ∃ A : G.Walk (a 3) (a 4), A.IsPath ∧
        ∀ {x}, x ∈ internalVertexSet A →
          ∃ q, C.Gap f (sh 3) q ∧ C.vertexAt q = x := harc 3
  obtain ⟨A45, hA45, hA45loc⟩ :
      ∃ A : G.Walk (a 4) (a 5), A.IsPath ∧
        ∀ {x}, x ∈ internalVertexSet A →
          ∃ q, C.Gap f (sh 4) q ∧ C.vertexAt q = x := harc 4
  obtain ⟨A56, hA56, hA56loc⟩ :
      ∃ A : G.Walk (a 5) (a 6), A.IsPath ∧
        ∀ {x}, x ∈ internalVertexSet A →
          ∃ q, C.Gap f (sh 5) q ∧ C.vertexAt q = x := harc 5

  have arcC {i j : Fin 7} (A : G.Walk (a i) (a j))
      (hA : ∀ {x}, x ∈ internalVertexSet A →
        ∃ q, C.Gap f (sh i) q ∧ C.vertexAt q = x)
      {x} (hx : x ∈ A.support) : x ∈ C.vertices := by
    by_cases hi : x = a i
    · rw [hi]; exact ha i
    by_cases hj : x = a j
    · rw [hj]; exact ha j
    exact gapC (hA ⟨hx, hi, hj⟩)

  have arcN {i j : Fin 7} (A : G.Walk (a i) (a j))
      (hA : ∀ {x}, x ∈ internalVertexSet A →
        ∃ q, C.Gap f (sh i) q ∧ C.vertexAt q = x)
      {r} (hx : a r ∈ A.support) : r = i ∨ r = j := by
    by_cases hi : r = i
    · exact Or.inl hi
    by_cases hj : r = j
    · exact Or.inr hj
    exact (gapN (hA ⟨hx, hne r i hi, hne r j hj⟩) r rfl).elim

  have hA56P1 {x : V} (hc : x ∈ A56.support)
      (hp : x ∈ P1.walk.reverse.support) : x = a 6 := by
    have hp' : x ∈ P1.walk.support := by
      simpa only [Walk.support_reverse, List.mem_reverse] using hp
    have hxC := arcC A56 hA56loc hc
    rcases (P1.on_cycle_iff_endpoint hp').mp hxC with h1 | h6
    · subst x
      have hm := arcN A56 hA56loc hc
      exact ((show ¬((1 : Fin 7) = 5 ∨ (1 : Fin 7) = 6) by decide) hm).elim
    · exact h6

  let W : G.Walk (a 5) (a 1) := A56.append P1.walk.reverse
  have hW : W.IsPath := by
    apply hA56.append_of_common_eq P1.isPath.reverse
    intro x hc hp
    exact hA56P1 hc hp

  let g : Fin 5 ↪ Fin 7 := ⟨![0, 2, 3, 4, 5], by decide⟩
  let region (t : Fin 11) (x : V) : Prop :=
    if ht : t.val < 5 then
      ∃ q, C.Gap f (sh (g ⟨t.val, ht⟩)) q ∧ C.vertexAt q = x
    else if _ : t.val < 10 then x ∈ (B ⟨t.val - 5, by omega⟩).interior
    else x = a 6

  have hdisj {t u : Fin 11} (htu : t ≠ u) {x}
      (ht : region t x) (hu : region u x) : False := by
    by_cases ht5 : t.val < 5
    · have htG : ∃ q, C.Gap f (sh (g ⟨t.val, ht5⟩)) q ∧ C.vertexAt q = x := by
        simpa [region, ht5] using ht
      by_cases hu5 : u.val < 5
      · have huG : ∃ q, C.Gap f (sh (g ⟨u.val, hu5⟩)) q ∧ C.vertexAt q = x := by
          simpa [region, hu5] using hu
        obtain ⟨q, hq, hqx⟩ := htG
        obtain ⟨r, hr, hrx⟩ := huG
        have hqr : q = r := C.vertexAt.injective (hqx.trans hrx.symm)
        subst r
        have hgu : sh (g ⟨t.val, ht5⟩) ≠ sh (g ⟨u.val, hu5⟩) := by
          intro h
          have e : (⟨t.val, ht5⟩ : Fin 5) = ⟨u.val, hu5⟩ :=
            g.injective (sh.injective h)
          exact htu (Fin.ext (by simpa using congrArg Fin.val e))
        exact C.gap_disjoint f hgu hq hr
      · by_cases hu10 : u.val < 10
        · have huI : x ∈ (B ⟨u.val - 5, by omega⟩).interior := by
            simpa [region, hu5, hu10] using hu
          exact (B _).interior_not_on_cycle huI (gapC htG)
        · have huJ : x = a 6 := by simpa [region, hu5, hu10] using hu
          exact (gapN htG 6) huJ
    · by_cases ht10 : t.val < 10
      · have htI : x ∈ (B ⟨t.val - 5, by omega⟩).interior := by
          simpa [region, ht5, ht10] using ht
        by_cases hu5 : u.val < 5
        · have huG : ∃ q, C.Gap f (sh (g ⟨u.val, hu5⟩)) q ∧ C.vertexAt q = x := by
            simpa [region, hu5] using hu
          exact (B _).interior_not_on_cycle htI (gapC huG)
        · by_cases hu10 : u.val < 10
          · have huI : x ∈ (B ⟨u.val - 5, by omega⟩).interior := by
              simpa [region, hu5, hu10] using hu
            have hB := B.injective (Bridge.eq_of_common_interior htI huI)
            have hv := congrArg Fin.val hB
            have hsub : t.val - 5 = u.val - 5 := by
              simpa using hv
            exact htu
              (fin_eq_of_sub_val_eq (by omega) (by omega) hsub)
          · have huJ : x = a 6 := by simpa [region, hu5, hu10] using hu
            exact (B _).interior_not_on_cycle htI (huJ ▸ ha 6)
      · have htJ : x = a 6 := by simpa [region, ht5, ht10] using ht
        by_cases hu5 : u.val < 5
        · have huG : ∃ q, C.Gap f (sh (g ⟨u.val, hu5⟩)) q ∧ C.vertexAt q = x := by
            simpa [region, hu5] using hu
          exact (gapN huG 6) htJ
        · by_cases hu10 : u.val < 10
          · have huI : x ∈ (B ⟨u.val - 5, by omega⟩).interior := by
              simpa [region, hu5, hu10] using hu
            exact (B _).interior_not_on_cycle huI (htJ ▸ ha 6)
          · apply htu
            apply Fin.ext
            have htt := t.isLt
            have huu := u.isLt
            omega

  let ix : Fin 3 ⊕ Fin 3 ↪ Fin 7 :=
    { toFun := Sum.elim ![0, 3, 5] ![1, 2, 4], inj' := by decide }
  let b : Fin 3 ⊕ Fin 3 ↪ V := ix.trans a
  have hix6 (z : Fin 3 ⊕ Fin 3) : ix z ≠ 6 := by
    rcases z with z | z <;> fin_cases z <;> decide

  have hav (t : Fin 11) {x} (h : region t x) : x ∉ Set.range b := by
    rintro ⟨z, hz⟩
    change a (ix z) = x at hz
    by_cases ht5 : t.val < 5
    · have hG : ∃ q, C.Gap f (sh (g ⟨t.val, ht5⟩)) q ∧ C.vertexAt q = x := by
        simpa [region, ht5] using h
      exact (gapN hG (ix z)) hz.symm
    · by_cases ht10 : t.val < 10
      · have hI : x ∈ (B ⟨t.val - 5, by omega⟩).interior := by
          simpa [region, ht5, ht10] using h
        exact (B _).interior_not_on_cycle hI (hz ▸ ha _)
      · have hJ : x = a 6 := by simpa [region, ht5, ht10] using h
        exact hix6 z (a.injective (hz.trans hJ))

  have hA01' {x} (h : x ∈ internalVertexSet A01) : region 0 x := by
    simpa [region, g] using hA01loc h
  have hA23' {x} (h : x ∈ internalVertexSet A23) : region 1 x := by
    simpa [region, g] using hA23loc h
  have hA34' {x} (h : x ∈ internalVertexSet A34) : region 2 x := by
    simpa [region, g] using hA34loc h
  have hA45' {x} (h : x ∈ internalVertexSet A45) : region 3 x := by
    simpa [region, g] using hA45loc h
  have hA56' {x} (h : x ∈ internalVertexSet A56) : region 4 x := by
    simpa [region, g] using hA56loc h
  have hP0 {x} (h : x ∈ internalVertexSet P0.walk) : region 5 x := by
    simpa [region] using P0.internal_mem x h.1 h.2.1 h.2.2
  have hP1 {x} (h : x ∈ internalVertexSet P1.walk) : region 6 x := by
    simpa [region] using P1.internal_mem x h.1 h.2.1 h.2.2
  have hP2 {x} (h : x ∈ internalVertexSet P2.walk) : region 7 x := by
    simpa [region] using P2.internal_mem x h.1 h.2.1 h.2.2
  have hP3 {x} (h : x ∈ internalVertexSet P3.walk) : region 8 x := by
    simpa [region] using P3.internal_mem x h.1 h.2.1 h.2.2
  have hP4 {x} (h : x ∈ internalVertexSet P4.walk) : region 9 x := by
    simpa [region] using P4.internal_mem x h.1 h.2.1 h.2.2
  have hJ6 : region 10 (a 6) := by simp [region]

  have hWloc {x} (h : x ∈ internalVertexSet W) :
    ∃ t ∈ ({4, 6, 10} : Finset (Fin 11)), region t x := by
    change x ∈ internalVertexSet (A56.append P1.walk.reverse) at h
    rcases (Walk.mem_support_append_iff _ _).mp h.1 with hc | hp
    · by_cases h6 : x = a 6
      · exact ⟨10, by simp, h6.symm ▸ hJ6⟩
      · exact ⟨4, by simp, hA56' ⟨hc, h.2.1, h6⟩⟩
    · by_cases h6 : x = a 6
      · exact ⟨10, by simp, h6.symm ▸ hJ6⟩
      · have hpI : x ∈ internalVertexSet P1.walk := by
          have hpI' : x ∈ internalVertexSet P1.walk.reverse :=
            ⟨hp, h6, h.2.2⟩
          rwa [internalVertexSet_reverse] at hpI'
        exact ⟨6, by simp, hP1 hpI⟩

  let q : ∀ i j : Fin 3, G.Walk (b (.inl i)) (b (.inr j)) :=
    Fin.cases
      (Fin.cases A01
        (Fin.cases P0.walk (Fin.cases P2.walk.reverse (fun j => j.elim0))))
      (Fin.cases
        (Fin.cases P4.walk.reverse
          (Fin.cases A23.reverse (Fin.cases A34 (fun j => j.elim0))))
        (Fin.cases
          (Fin.cases W
            (Fin.cases P3.walk.reverse
              (Fin.cases A45.reverse (fun j => j.elim0))))
          (fun i => i.elim0)))

  let labels : Fin 3 → Fin 3 → Finset (Fin 11) :=
    ![![{0}, {5}, {7}], ![{9}, {1}, {2}], ![{4, 6, 10}, {8}, {3}]]
  have hlabels : ∀ i j r s, (i, j) ≠ (r, s) →
      Disjoint (labels i j) (labels r s) := by decide

  have hq (i j : Fin 3) : (q i j).IsPath := by
    fin_cases i <;> fin_cases j
    · exact hA01
    · exact P0.isPath
    · exact P2.isPath.reverse
    · exact P4.isPath.reverse
    · exact hA23.reverse
    · exact hA34
    · exact hW
    · exact P3.isPath.reverse
    · exact hA45.reverse

  have hloc (i j : Fin 3) {x} (h : x ∈ internalVertexSet (q i j)) :
      ∃ t ∈ labels i j, region t x := by
    fin_cases i <;> fin_cases j
    · exact ⟨0, by simp [labels], hA01' h⟩
    · exact ⟨5, by simp [labels], hP0 h⟩
    · change x ∈ internalVertexSet P2.walk.reverse at h
      rw [internalVertexSet_reverse] at h
      exact ⟨7, by simp [labels], hP2 h⟩
    · change x ∈ internalVertexSet P4.walk.reverse at h
      rw [internalVertexSet_reverse] at h
      exact ⟨9, by simp [labels], hP4 h⟩
    · change x ∈ internalVertexSet A23.reverse at h
      rw [internalVertexSet_reverse] at h
      exact ⟨1, by simp [labels], hA23' h⟩
    · exact ⟨2, by simp [labels], hA34' h⟩
    · exact hWloc h
    · change x ∈ internalVertexSet P3.walk.reverse at h
      rw [internalVertexSet_reverse] at h
      exact ⟨8, by simp [labels], hP3 h⟩
    · change x ∈ internalVertexSet A45.reverse at h
      rw [internalVertexSet_reverse] at h
      exact ⟨3, by simp [labels], hA45' h⟩

  have havoid (i j : Fin 3) {x}
      (h : x ∈ internalVertexSet (q i j)) : x ∉ Set.range b := by
    obtain ⟨t, _, ht⟩ := hloc i j h
    exact hav t ht

  have hd (i j r s : Fin 3) (hne' : (i, j) ≠ (r, s)) :
      Disjoint (internalVertexSet (q i j)) (internalVertexSet (q r s)) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨t, ht, htx⟩ := hloc i j hx
    obtain ⟨u, hu, hux⟩ := hloc r s hy
    have htu : t ≠ u := by
      rintro rfl
      exact Finset.disjoint_left.mp (hlabels i j r s hne') ht hu
    exact hdisj htu htx hux

  exact ⟨Model.ofBipartitePaths b q hq
    (fun i j _ h => havoid i j h) hd⟩

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 0 in
/-- The split three-overlap endpoint pattern has only the standard cyclic
order and its reflection. -/
private theorem seven_split_endpoint_orders :
    ∀ a1 : Fin 7, a1 ≠ 0 →
    ∀ a2 : Fin 7, a2 ≠ 0 ∧ a2 ≠ a1 →
    ∀ a6 : Fin 7, a6 ≠ 0 ∧ a6 ≠ a1 ∧ a6 ≠ a2 →
    endpointCross 0 a2 a1 a6 →
    ∀ a4 : Fin 7, a4 ≠ 0 ∧ a4 ≠ a1 ∧ a4 ≠ a2 ∧ a4 ≠ a6 →
    endpointCross a1 a6 0 a4 →
    ∀ a5 : Fin 7,
      a5 ≠ 0 ∧ a5 ≠ a1 ∧ a5 ≠ a2 ∧ a5 ≠ a6 ∧ a5 ≠ a4 →
    endpointCross 0 a4 a2 a5 →
    ∀ a3 : Fin 7,
      a3 ≠ 0 ∧ a3 ≠ a1 ∧ a3 ≠ a2 ∧ a3 ≠ a6 ∧
        a3 ≠ a4 ∧ a3 ≠ a5 →
    endpointCross a2 a5 a1 a3 →
    endpointCross 0 a2 a1 a3 →
    ¬ endpointCross a1 a6 a2 a5 →
    ¬ endpointCross 0 a4 a1 a3 →
    (a1 = 1 ∧ a2 = 2 ∧ a3 = 3 ∧ a4 = 4 ∧ a5 = 5 ∧ a6 = 6) ∨
    (a1 = 6 ∧ a2 = 5 ∧ a3 = 4 ∧ a4 = 3 ∧ a5 = 2 ∧ a6 = 1) := by
  decide +kernel

/-- The canonically oriented split three-overlap exact `C₅` family
contains a subdivision of `K₃,₃`, independently of the linear cut. -/
theorem hasTopologicalMinor_K33_of_exact_C5_split_three_overlaps_oriented
    (B : Fin 5 ↪ C.Bridge) (x y : Fin 5 → V)
    (hx : ∀ i, x i ∈ (B i).attachments)
    (hy : ∀ i, y i ∈ (B i).attachments)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates ({x i, y i} : Set V) ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i))
    (h02 : x 0 = x 2) (h03 : y 0 = x 3) (h14 : x 1 = x 4)
    (h13 : Disjoint ({x 1, y 1} : Set V) ({x 3, y 3} : Set V))
    (h24 : Disjoint ({x 2, y 2} : Set V) ({x 4, y 4} : Set V)) :
    HasTopologicalMinor G K33 := by
  classical
  obtain ⟨f, k, t, ht, ht0, hpos⟩ :=
    C.exists_cyclic_ranks_C5_split_three_overlaps
      B x y hx hy hAlt h02 h03 h14 h13 h24
  let L : Fin 5 → Fin 7 := ![0, 1, 0, 2, 1]
  let R : Fin 5 → Fin 7 := ![2, 6, 4, 5, 3]
  have hL (i : Fin 5) :
      (![x 0, x 1, y 0, y 4, y 2, y 3, y 1] : Fin 7 → V) (L i) = x i := by
    fin_cases i <;> first | rfl | exact h02 | exact h03 | exact h14
  have hR (i : Fin 5) :
      (![x 0, x 1, y 0, y 4, y 2, y 3, y 1] : Fin 7 → V) (R i) = y i := by
    fin_cases i <;> rfl
  have hLR : ∀ i, L i ≠ R i := by decide
  have hl (i : Fin 5) :
      C.vertexAt (f (k + t (L i))) ∈ (B i).attachments := by
    rw [hpos, hL]; exact hx i
  have hr (i : Fin 5) :
      C.vertexAt (f (k + t (R i))) ∈ (B i).attachments := by
    rw [hpos, hR]; exact hy i

  have hcross (i j : Fin 5) (hij : i ≠ j) :
      endpointCross (t (L i)) (t (R i)) (t (L j)) (t (R j)) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i := by
    rw [← endpointCross_add_seven k,
      ← C.alternates_orderEmbedding_iff_endpointCross f]
    · simpa only [hpos, hL, hR] using hAlt i j hij
    · exact fun h => ht.ne (hLR i) (add_left_cancel h)
    · exact fun h => ht.ne (hLR j) (add_left_cancel h)

  have htu (i : Fin 7) (hi : i ≠ 0) : t i ≠ 0 := by
    rw [← ht0]
    exact ht.ne hi
  have hc01 := (hcross 0 1 (by decide)).2 (by decide)
  have hc12 := (hcross 1 2 (by decide)).2 (by decide)
  have hc23 := (hcross 2 3 (by decide)).2 (by decide)
  have hc34 := (hcross 3 4 (by decide)).2 (by decide)
  have hc04 := (hcross 0 4 (by decide)).2 (by decide)
  have hn13 : ¬ endpointCross (t (L 1)) (t (R 1))
      (t (L 3)) (t (R 3)) := by
    intro h
    exact (show ¬(finRotate 5 1 = 3 ∨ finRotate 5 3 = 1) by decide)
      ((hcross 1 3 (by decide)).1 h)
  have hn24 : ¬ endpointCross (t (L 2)) (t (R 2))
      (t (L 4)) (t (R 4)) := by
    intro h
    exact (show ¬(finRotate 5 2 = 4 ∨ finRotate 5 4 = 2) by decide)
      ((hcross 2 4 (by decide)).1 h)

  have ho := seven_split_endpoint_orders
    (t 1) (htu 1 (by decide))
    (t 2) ⟨htu 2 (by decide), ht.ne (by decide)⟩
    (t 6) ⟨htu 6 (by decide), ht.ne (by decide), ht.ne (by decide)⟩
    (by simpa [L, R, ht0] using hc01)
    (t 4) ⟨htu 4 (by decide), ht.ne (by decide),
      ht.ne (by decide), ht.ne (by decide)⟩
    (by simpa [L, R, ht0] using hc12)
    (t 5) ⟨htu 5 (by decide), ht.ne (by decide), ht.ne (by decide),
      ht.ne (by decide), ht.ne (by decide)⟩
    (by simpa [L, R, ht0] using hc23)
    (t 3) ⟨htu 3 (by decide), ht.ne (by decide), ht.ne (by decide),
      ht.ne (by decide), ht.ne (by decide), ht.ne (by decide)⟩
    (by simpa [L, R] using hc34)
    (by simpa [L, R, ht0] using hc04)
    (by simpa [L, R] using hn13)
    (by simpa [L, R, ht0] using hn24)

  rcases ho with ⟨h1, h2, h3, h4, h5, h6⟩ |
    ⟨h1, h2, h3, h4, h5, h6⟩
  · apply C.hasTopologicalMinor_K33_of_cyclic_seven_point_C5_split_three_overlaps
      f k B
    · exact ⟨by simpa [L, ht0] using hl 0,
        by simpa [R, h2] using hr 0⟩
    · exact ⟨by simpa [L, h1] using hl 1,
        by simpa [R, h6] using hr 1⟩
    · exact ⟨by simpa [R, h4] using hr 2,
        by simpa [L, ht0] using hl 2⟩
    · exact ⟨by simpa [L, h2] using hl 3,
        by simpa [R, h5] using hr 3⟩
    · exact ⟨by simpa [L, h1] using hl 4,
        by simpa [R, h3] using hr 4⟩
  · let e : Fin 5 ↪ Fin 5 := c5ReverseEmbedding
    apply C.hasTopologicalMinor_K33_of_cyclic_seven_point_C5_split_three_overlaps
      f (k + 5) (e.trans B)
    · exact ⟨by simpa [e, R, h2, add_assoc, c5ReverseEmbedding] using hr 0,
        by simpa [e, L, ht0, add_assoc, c5ReverseEmbedding] using hl 0⟩
    · exact ⟨by simpa [e, L, h1, add_assoc, c5ReverseEmbedding] using hl 4,
        by simpa [e, R, h3, add_assoc, c5ReverseEmbedding] using hr 4⟩
    · exact ⟨by simpa [e, R, h5, add_assoc, c5ReverseEmbedding] using hr 3,
        by simpa [e, L, h2, add_assoc, c5ReverseEmbedding] using hl 3⟩
    · exact ⟨by simpa [e, L, ht0, add_assoc, c5ReverseEmbedding] using hl 2,
        by simpa [e, R, h4, add_assoc, c5ReverseEmbedding] using hr 2⟩
    · exact ⟨by simpa [e, L, h1, add_assoc, c5ReverseEmbedding] using hl 1,
        by simpa [e, R, h6, add_assoc, c5ReverseEmbedding] using hr 1⟩

/-- The split three-overlap exact `C₅` configuration gives `K₃,₃`
without endpoint-orientation or cut assumptions. -/
theorem hasTopologicalMinor_K33_of_exact_C5_split_three_overlaps
    (B : Fin 5 ↪ C.Bridge) (x y : Fin 5 → V)
    (hx : ∀ i, x i ∈ (B i).attachments)
    (hy : ∀ i, y i ∈ (B i).attachments)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates ({x i, y i} : Set V) ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i))
    (h02 : ¬ Disjoint ({x 0, y 0} : Set V) ({x 2, y 2} : Set V))
    (h30 : ¬ Disjoint ({x 3, y 3} : Set V) ({x 0, y 0} : Set V))
    (h41 : ¬ Disjoint ({x 4, y 4} : Set V) ({x 1, y 1} : Set V))
    (h13 : Disjoint ({x 1, y 1} : Set V) ({x 3, y 3} : Set V))
    (h24 : Disjoint ({x 2, y 2} : Set V) ({x 4, y 4} : Set V)) :
    HasTopologicalMinor G K33 := by
  obtain ⟨a, b, hs, ha, hb, h02', h03', h14', hAlt'⟩ :=
    C.exists_oriented_C5_split_three_overlaps B x y hx hy hAlt h02 h30 h41
  exact C.hasTopologicalMinor_K33_of_exact_C5_split_three_overlaps_oriented
    B a b ha hb hAlt' h02' h03' h14'
    (by simpa only [hs 1, hs 3] using h13)
    (by simpa only [hs 2, hs 4] using h24)

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- Orient the four-overlap pattern `02,03,13,14` as
`x₀=x₂`, `y₀=x₃`, `x₁=x₄`, `y₁=y₃`. -/
theorem exists_oriented_C5_four_overlaps
    (B : Fin 5 ↪ C.Bridge) (x y : Fin 5 → V)
    (hx : ∀ i, x i ∈ (B i).attachments) (hy : ∀ i, y i ∈ (B i).attachments)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates ({x i, y i} : Set V) ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i))
    (hov02 : ¬ Disjoint ({x 0, y 0} : Set V) ({x 2, y 2} : Set V))
    (hov30 : ¬ Disjoint ({x 3, y 3} : Set V) ({x 0, y 0} : Set V))
    (hov41 : ¬ Disjoint ({x 4, y 4} : Set V) ({x 1, y 1} : Set V))
    (hov13 : ¬ Disjoint ({x 1, y 1} : Set V) ({x 3, y 3} : Set V)) :
    ∃ X Y : Fin 5 → V,
      (∀ i, ({X i, Y i} : Set V) = {x i, y i}) ∧
      (∀ i, X i ∈ (B i).attachments) ∧ (∀ i, Y i ∈ (B i).attachments) ∧
      X 0 = X 2 ∧ Y 0 = X 3 ∧ X 1 = X 4 ∧ Y 1 = Y 3 ∧
      ∀ i j, i ≠ j →
        (C.Alternates ({X i, Y i} : Set V) ({X j, Y j} : Set V) ↔
          finRotate 5 i = j ∨ finRotate 5 j = i) := by
  classical
  obtain ⟨X, Y, hs, hX, hY, h02, h03, h14, hAlt'⟩ :=
    C.exists_oriented_C5_split_three_overlaps
      B x y hx hy hAlt hov02 hov30 hov41
  have hov13' : ¬ Disjoint ({X 1, Y 1} : Set V) ({X 3, Y 3} : Set V) := by
    simpa only [hs 1, hs 3] using hov13
  have H01 := Set.disjoint_left.mp
    (C.consecutive_endpoint_pairs_disjoint_of_C5
      B X Y hX hY hAlt' 0 1 (by decide) (by decide))
  have H34 := Set.disjoint_left.mp
    (C.consecutive_endpoint_pairs_disjoint_of_C5
      B X Y hX hY hAlt' 3 4 (by decide) (by decide))
  rcases C.exact_C5_single_overlap X Y hAlt'
      (show (1 : Fin 5) ≠ 3 by decide) hov13' with h | h | h | h
  · have e : X 1 = Y 0 := h.1.trans h03.symm
    exact (H01
      (show X 1 ∈ ({X 0, Y 0} : Set V) by simp [e])
      (show X 1 ∈ ({X 1, Y 1} : Set V) by simp)).elim
  · have e : Y 3 = X 4 := h.1.symm.trans h14
    exact (H34
      (show Y 3 ∈ ({X 3, Y 3} : Set V) by simp)
      (show Y 3 ∈ ({X 4, Y 4} : Set V) by simp [e])).elim
  · have e : Y 1 = Y 0 := h.1.trans h03.symm
    exact (H01
      (show Y 1 ∈ ({X 0, Y 0} : Set V) by simp [e])
      (show Y 1 ∈ ({X 1, Y 1} : Set V) by simp)).elim
  · exact ⟨X, Y, hs, hX, hY, h02, h03, h14, h.1, hAlt'⟩

/-- The canonical four-overlap family has exactly six selected cycle vertices. -/
@[deprecated_arg h13 _h13 (since := "2026-12-07")]
theorem exact_C5_four_overlap_six_vertices_distinct
    (B : Fin 5 ↪ C.Bridge) (x y : Fin 5 → V)
    (hx : ∀ i, x i ∈ (B i).attachments) (hy : ∀ i, y i ∈ (B i).attachments)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates ({x i, y i} : Set V) ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i))
    (h02 : x 0 = x 2) (h03 : y 0 = x 3)
    (h14 : x 1 = x 4) (_h13 : y 1 = y 3)
    (h24 : Disjoint ({x 2, y 2} : Set V) ({x 4, y 4} : Set V)) :
    Function.Injective (![x 0, x 1, y 0, y 4, y 2, y 1] : Fin 6 → V) := by
  classical
  have hp := C.five_endpoint_pair_ne_of_C5 x y hAlt
  have sep (i j : Fin 5) (hij : i ≠ j)
      (hc : finRotate 5 i = j ∨ finRotate 5 j = i) :=
    four_endpoint_ne_of_pair_disjoint
      (C.consecutive_endpoint_pairs_disjoint_of_C5
        B x y hx hy hAlt i j hij hc)
  obtain ⟨h01xx, h01xy, h01yx, h01yy⟩ := sep 0 1 (by decide) (by decide)
  obtain ⟨h04xx, h04xy, h04yx, h04yy⟩ := sep 0 4 (by decide) (by decide)
  obtain ⟨_, h12xy, _, h12yy⟩ := sep 1 2 (by decide) (by decide)
  obtain ⟨_, _, h23yx, _⟩ := sep 2 3 (by decide) (by decide)
  obtain ⟨_, _, _, h24yy⟩ := four_endpoint_ne_of_pair_disjoint h24

  have h02v : x 0 ≠ y 0 := hp 0
  have h04v : x 0 ≠ y 2 := by
    intro h; exact hp 2 (h02.symm.trans h)
  have h13v : x 1 ≠ y 4 := by
    intro h; exact hp 4 (h14.symm.trans h)
  have h15v : x 1 ≠ y 1 := hp 1
  have h24v : y 0 ≠ y 2 := by
    intro h; exact h23yx (h.symm.trans h03)
  have h35v : y 4 ≠ y 1 := by
    intro h
    exact (C.no_double_endpoint_overlap_of_C5 x y hAlt
      (show (1 : Fin 5) ≠ 4 by decide)) (Or.inl ⟨h14, h.symm⟩)

  have h01 : x 0 ≠ x 1 := h01xx
  have h03 : x 0 ≠ y 4 := h04xy
  have h05 : x 0 ≠ y 1 := h01xy
  have h12 : x 1 ≠ y 0 := h01yx.symm
  have h14' : x 1 ≠ y 2 := h12xy
  have h23 : y 0 ≠ y 4 := h04yy
  have h25 : y 0 ≠ y 1 := h01yy
  have h34 : y 4 ≠ y 2 := h24yy.symm
  have h45 : y 2 ≠ y 1 := h12yy.symm

  intro i j h
  fin_cases i <;> fin_cases j <;> simp at h ⊢
  all_goals first
    | exact (h01 h).elim | exact (h01 h.symm).elim
    | exact (h02v h).elim | exact (h02v h.symm).elim
    | exact (h03 h).elim | exact (h03 h.symm).elim
    | exact (h04v h).elim | exact (h04v h.symm).elim
    | exact (h05 h).elim | exact (h05 h.symm).elim
    | exact (h12 h).elim | exact (h12 h.symm).elim
    | exact (h13v h).elim | exact (h13v h.symm).elim
    | exact (h14' h).elim | exact (h14' h.symm).elim
    | exact (h15v h).elim | exact (h15v h.symm).elim
    | exact (h23 h).elim | exact (h23 h.symm).elim
    | exact (h24v h).elim | exact (h24v h.symm).elim
    | exact (h25 h).elim | exact (h25 h.symm).elim
    | exact (h34 h).elim | exact (h34 h.symm).elim
    | exact (h35v h).elim | exact (h35v h.symm).elim
    | exact (h45 h).elim | exact (h45 h.symm).elim

/-- Cyclic ranks of the six vertices in the canonical four-overlap family. -/
theorem exists_cyclic_ranks_C5_four_overlaps
    (B : Fin 5 ↪ C.Bridge) (x y : Fin 5 → V)
    (hx : ∀ i, x i ∈ (B i).attachments) (hy : ∀ i, y i ∈ (B i).attachments)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates ({x i, y i} : Set V) ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i))
    (h02 : x 0 = x 2) (h03 : y 0 = x 3)
    (h14 : x 1 = x 4) (h13 : y 1 = y 3)
    (h24 : Disjoint ({x 2, y 2} : Set V) ({x 4, y 4} : Set V)) :
    ∃ f : Fin 6 ↪o Fin C.walk.length, ∃ k : Fin 6, ∃ t : Fin 6 → Fin 6,
      Function.Injective t ∧ t 0 = 0 ∧
      ∀ i, C.vertexAt (f (k + t i)) =
        (![x 0, x 1, y 0, y 4, y 2, y 1] : Fin 6 → V) i := by
  classical
  let z : Fin 6 → V := ![x 0, x 1, y 0, y 4, y 2, y 1]
  have hz : Function.Injective z :=
    C.exact_C5_four_overlap_six_vertices_distinct
      B x y hx hy hAlt h02 h03 h14 h13 h24
  have hzC (i : Fin 6) : z i ∈ C.vertices := by
    fin_cases i
    · exact (B 0).attachments_subset (hx 0)
    · exact (B 1).attachments_subset (hx 1)
    · exact (B 0).attachments_subset (hy 0)
    · exact (B 4).attachments_subset (hy 4)
    · exact (B 2).attachments_subset (hy 2)
    · exact (B 1).attachments_subset (hy 1)
  simpa only [z] using C.exists_cyclic_ranks_of_cycle_vertices z hz hzC

/-- The cyclic six-point four-overlap word
`(0/2),(1/4),(0/3),4,2,(3/1)` gives `K₃,₃` independently of the cut. -/
theorem hasTopologicalMinor_K33_of_cyclic_six_point_C5_four_overlaps
    (f : Fin 6 ↪o Fin C.walk.length) (k : Fin 6) (B : Fin 5 ↪ C.Bridge)
    (h02 : C.vertexAt (f (k + 0)) ∈ (B 0).attachments ∧
      C.vertexAt (f (k + 2)) ∈ (B 0).attachments)
    (h15 : C.vertexAt (f (k + 1)) ∈ (B 1).attachments ∧
      C.vertexAt (f (k + 5)) ∈ (B 1).attachments)
    (h40 : C.vertexAt (f (k + 4)) ∈ (B 2).attachments ∧
      C.vertexAt (f (k + 0)) ∈ (B 2).attachments)
    (h25 : C.vertexAt (f (k + 2)) ∈ (B 3).attachments ∧
      C.vertexAt (f (k + 5)) ∈ (B 3).attachments)
    (h13 : C.vertexAt (f (k + 1)) ∈ (B 4).attachments ∧
      C.vertexAt (f (k + 3)) ∈ (B 4).attachments) :
    HasTopologicalMinor G K33 := by
  classical
  let sh : Fin 6 ↪ Fin 6 := ⟨fun i => k + i, fun _ _ h => add_left_cancel h⟩
  let a : Fin 6 ↪ V := (sh.trans f.toEmbedding).trans C.vertexAt
  have ha (i : Fin 6) : a i ∈ C.vertices := C.vertexAt_mem (f (sh i))
  have hne (i j : Fin 6) (h : i ≠ j) : a i ≠ a j := a.injective.ne h
  have hrot (i : Fin 6) : finRotate 6 (sh i) = sh (finRotate 6 i) := by
    change finRotate 6 (k + i) = k + finRotate 6 i
    simp only [finRotate_apply, add_assoc]

  let P0 := (B 0).route h02.1 h02.2 (hne 0 2 (by decide))
  let P1 := (B 1).route h15.1 h15.2 (hne 1 5 (by decide))
  let P2 := (B 2).route h40.1 h40.2 (hne 4 0 (by decide))
  let P3 := (B 3).route h25.1 h25.2 (hne 2 5 (by decide))
  let P4 := (B 4).route h13.1 h13.2 (hne 1 3 (by decide))

  have gapC {s : Fin 6} {x : V}
      (h : ∃ q, C.Gap f s q ∧ C.vertexAt q = x) : x ∈ C.vertices := by
    obtain ⟨q, _, rfl⟩ := h; exact C.vertexAt_mem q
  have gapN {s : Fin 6} {x : V}
      (h : ∃ q, C.Gap f s q ∧ C.vertexAt q = x) (r : Fin 6) : x ≠ a r := by
    rintro rfl
    obtain ⟨q, hq, he⟩ := h
    apply C.gap_avoids_marked f s (sh r) hq
    exact C.vertexAt.injective he
  have harc (i : Fin 6) :
      ∃ A : G.Walk (a i) (a (finRotate 6 i)), A.IsPath ∧
        ∀ {x}, x ∈ internalVertexSet A →
          ∃ q, C.Gap f (sh i) q ∧ C.vertexAt q = x := by
    have h := C.exists_cyclicGapArc (n := 6) (by decide) f (sh i)
    rw [hrot i] at h
    exact h

  obtain ⟨A01, hA01, hA01l⟩ :
      ∃ A : G.Walk (a 0) (a 1), A.IsPath ∧
        ∀ {x}, x ∈ internalVertexSet A →
          ∃ q, C.Gap f (sh 0) q ∧ C.vertexAt q = x := harc 0
  obtain ⟨A23, hA23, hA23l⟩ :
      ∃ A : G.Walk (a 2) (a 3), A.IsPath ∧
        ∀ {x}, x ∈ internalVertexSet A →
          ∃ q, C.Gap f (sh 2) q ∧ C.vertexAt q = x := harc 2
  obtain ⟨A34, hA34, hA34l⟩ :
      ∃ A : G.Walk (a 3) (a 4), A.IsPath ∧
        ∀ {x}, x ∈ internalVertexSet A →
          ∃ q, C.Gap f (sh 3) q ∧ C.vertexAt q = x := harc 3
  obtain ⟨A45, hA45, hA45l⟩ :
      ∃ A : G.Walk (a 4) (a 5), A.IsPath ∧
        ∀ {x}, x ∈ internalVertexSet A →
          ∃ q, C.Gap f (sh 4) q ∧ C.vertexAt q = x := harc 4

  let g : Fin 4 ↪ Fin 6 := ⟨![0, 2, 3, 4], by decide⟩
  let region (t : Fin 9) (x : V) : Prop :=
    if ht : t.val < 4 then
      ∃ q, C.Gap f (sh (g ⟨t.val, ht⟩)) q ∧ C.vertexAt q = x
    else x ∈ (B ⟨t.val - 4, by omega⟩).interior

  have hdisj {t u : Fin 9} (htu : t ≠ u) {x}
      (ht : region t x) (hu : region u x) : False := by
    by_cases ht4 : t.val < 4
    · have htG : ∃ q, C.Gap f (sh (g ⟨t.val, ht4⟩)) q ∧
          C.vertexAt q = x := by simpa [region, ht4] using ht
      by_cases hu4 : u.val < 4
      · have huG : ∃ q, C.Gap f (sh (g ⟨u.val, hu4⟩)) q ∧
            C.vertexAt q = x := by simpa [region, hu4] using hu
        obtain ⟨q, hq, hqx⟩ := htG
        obtain ⟨r, hr, hrx⟩ := huG
        have e : q = r := C.vertexAt.injective (hqx.trans hrx.symm)
        subst r
        have hgu : sh (g ⟨t.val, ht4⟩) ≠ sh (g ⟨u.val, hu4⟩) := by
          intro h
          have e : (⟨t.val, ht4⟩ : Fin 4) = ⟨u.val, hu4⟩ :=
            g.injective (sh.injective h)
          exact htu (Fin.ext (by simpa using congrArg Fin.val e))
        exact C.gap_disjoint f hgu hq hr
      · have huI : x ∈ (B ⟨u.val - 4, by omega⟩).interior := by
          simpa [region, hu4] using hu
        exact (B _).interior_not_on_cycle huI (gapC htG)
    · have htI : x ∈ (B ⟨t.val - 4, by omega⟩).interior := by
        simpa [region, ht4] using ht
      by_cases hu4 : u.val < 4
      · have huG : ∃ q, C.Gap f (sh (g ⟨u.val, hu4⟩)) q ∧
            C.vertexAt q = x := by simpa [region, hu4] using hu
        exact (B _).interior_not_on_cycle htI (gapC huG)
      · have huI : x ∈ (B ⟨u.val - 4, by omega⟩).interior := by
          simpa [region, hu4] using hu
        have hB := B.injective (Bridge.eq_of_common_interior htI huI)
        have hv := congrArg Fin.val hB
        have hsub : t.val - 4 = u.val - 4 := by
          simpa using hv
        exact htu
          (fin_eq_of_sub_val_eq (by omega) (by omega) hsub)

  let ix : Fin 3 ⊕ Fin 3 ↪ Fin 6 :=
    { toFun := Sum.elim ![0, 3, 5] ![1, 2, 4], inj' := by decide }
  let b : Fin 3 ⊕ Fin 3 ↪ V := ix.trans a
  have hav (t : Fin 9) {x} (h : region t x) : x ∉ Set.range b := by
    rintro ⟨z, hz⟩
    change a (ix z) = x at hz
    by_cases ht4 : t.val < 4
    · have hG : ∃ q, C.Gap f (sh (g ⟨t.val, ht4⟩)) q ∧
          C.vertexAt q = x := by simpa [region, ht4] using h
      exact (gapN hG (ix z)) hz.symm
    · have hI : x ∈ (B ⟨t.val - 4, by omega⟩).interior := by
        simpa [region, ht4] using h
      exact (B _).interior_not_on_cycle hI (hz ▸ ha _)

  have hA01' {x} (h : x ∈ internalVertexSet A01) : region 0 x := by
    simpa [region, g] using hA01l h
  have hA23' {x} (h : x ∈ internalVertexSet A23) : region 1 x := by
    simpa [region, g] using hA23l h
  have hA34' {x} (h : x ∈ internalVertexSet A34) : region 2 x := by
    simpa [region, g] using hA34l h
  have hA45' {x} (h : x ∈ internalVertexSet A45) : region 3 x := by
    simpa [region, g] using hA45l h
  have hP0 {x} (h : x ∈ internalVertexSet P0.walk) : region 4 x := by
    simpa [region] using P0.internal_mem x h.1 h.2.1 h.2.2
  have hP1 {x} (h : x ∈ internalVertexSet P1.walk) : region 5 x := by
    simpa [region] using P1.internal_mem x h.1 h.2.1 h.2.2
  have hP2 {x} (h : x ∈ internalVertexSet P2.walk) : region 6 x := by
    simpa [region] using P2.internal_mem x h.1 h.2.1 h.2.2
  have hP3 {x} (h : x ∈ internalVertexSet P3.walk) : region 7 x := by
    simpa [region] using P3.internal_mem x h.1 h.2.1 h.2.2
  have hP4 {x} (h : x ∈ internalVertexSet P4.walk) : region 8 x := by
    simpa [region] using P4.internal_mem x h.1 h.2.1 h.2.2

  let q : ∀ i j : Fin 3, G.Walk (b (.inl i)) (b (.inr j)) :=
    Fin.cases
      (Fin.cases A01
        (Fin.cases P0.walk (Fin.cases P2.walk.reverse (fun j => j.elim0))))
      (Fin.cases
        (Fin.cases P4.walk.reverse
          (Fin.cases A23.reverse (Fin.cases A34 (fun j => j.elim0))))
        (Fin.cases
          (Fin.cases P1.walk.reverse
            (Fin.cases P3.walk.reverse
              (Fin.cases A45.reverse (fun j => j.elim0))))
          (fun i => i.elim0)))

  let label : Fin 3 → Fin 3 → Fin 9 :=
    ![![0, 4, 6], ![8, 1, 2], ![5, 7, 3]]
  have hlabel : ∀ i j r s, (i, j) ≠ (r, s) →
      label i j ≠ label r s := by decide
  have hq (i j : Fin 3) : (q i j).IsPath := by
    fin_cases i <;> fin_cases j
    · exact hA01
    · exact P0.isPath
    · exact P2.isPath.reverse
    · exact P4.isPath.reverse
    · exact hA23.reverse
    · exact hA34
    · exact P1.isPath.reverse
    · exact P3.isPath.reverse
    · exact hA45.reverse

  have hloc (i j : Fin 3) {x}
      (h : x ∈ internalVertexSet (q i j)) : region (label i j) x := by
    fin_cases i <;> fin_cases j
    · exact hA01' h
    · exact hP0 h
    · change x ∈ internalVertexSet P2.walk.reverse at h
      rw [internalVertexSet_reverse] at h
      exact hP2 h
    · change x ∈ internalVertexSet P4.walk.reverse at h
      rw [internalVertexSet_reverse] at h
      exact hP4 h
    · change x ∈ internalVertexSet A23.reverse at h
      rw [internalVertexSet_reverse] at h
      exact hA23' h
    · exact hA34' h
    · change x ∈ internalVertexSet P1.walk.reverse at h
      rw [internalVertexSet_reverse] at h
      exact hP1 h
    · change x ∈ internalVertexSet P3.walk.reverse at h
      rw [internalVertexSet_reverse] at h
      exact hP3 h
    · change x ∈ internalVertexSet A45.reverse at h
      rw [internalVertexSet_reverse] at h
      exact hA45' h

  have havoid (i j : Fin 3) {x}
      (h : x ∈ internalVertexSet (q i j)) : x ∉ Set.range b :=
    hav _ (hloc i j h)
  have hd (i j r s : Fin 3) (h : (i, j) ≠ (r, s)) :
      Disjoint (internalVertexSet (q i j))
        (internalVertexSet (q r s)) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hdisj (hlabel i j r s h) (hloc i j hx) (hloc r s hy)

  exact ⟨Model.ofBipartitePaths b q hq
    (fun i j _ h => havoid i j h) hd⟩

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- Three opposite bridge routes on six cyclic vertices give `K₃,₃`,
independently of the linear cut. -/
theorem hasTopologicalMinor_K33_of_cyclic_three_alternating_routes
    (f : Fin 6 ↪o Fin C.walk.length) (k : Fin 6) (B : Fin 3 ↪ C.Bridge)
    (h0 : C.vertexAt (f (k + 0)) ∈ (B 0).attachments)
    (h3 : C.vertexAt (f (k + 3)) ∈ (B 0).attachments)
    (h2 : C.vertexAt (f (k + 2)) ∈ (B 1).attachments)
    (h5 : C.vertexAt (f (k + 5)) ∈ (B 1).attachments)
    (h4 : C.vertexAt (f (k + 4)) ∈ (B 2).attachments)
    (h1 : C.vertexAt (f (k + 1)) ∈ (B 2).attachments) :
    HasTopologicalMinor G K33 := by
  classical
  let sh : Fin 6 ↪ Fin 6 := ⟨fun i => k + i, fun _ _ h => add_left_cancel h⟩
  let a : Fin 6 ↪ V := (sh.trans f.toEmbedding).trans C.vertexAt
  have ha (i : Fin 6) : a i ∈ C.vertices := C.vertexAt_mem _
  have hne (i j : Fin 6) (h : i ≠ j) : a i ≠ a j := a.injective.ne h
  have hrot (i : Fin 6) : finRotate 6 (sh i) = sh (finRotate 6 i) := by
    change finRotate 6 (k + i) = k + finRotate 6 i
    simp only [finRotate_apply, add_assoc]

  let P := (B 0).route h0 h3 (hne 0 3 (by decide))
  let Q := (B 1).route h2 h5 (hne 2 5 (by decide))
  let R := (B 2).route h4 h1 (hne 4 1 (by decide))
  have gapC {s : Fin 6} {x : V}
      (h : ∃ q, C.Gap f s q ∧ C.vertexAt q = x) : x ∈ C.vertices := by
    obtain ⟨q, _, rfl⟩ := h
    exact C.vertexAt_mem q
  have gapN {s : Fin 6} {x : V}
      (h : ∃ q, C.Gap f s q ∧ C.vertexAt q = x) (r : Fin 6) : x ≠ a r := by
    rintro rfl
    obtain ⟨q, hq, he⟩ := h
    apply C.gap_avoids_marked f s (sh r) hq
    exact C.vertexAt.injective he
  have harc (i : Fin 6) :
      ∃ A : G.Walk (a i) (a (finRotate 6 i)), A.IsPath ∧
        ∀ {x}, x ∈ internalVertexSet A →
          ∃ q, C.Gap f (sh i) q ∧ C.vertexAt q = x := by
    have h := C.exists_cyclicGapArc (n := 6) (by decide) f (sh i)
    rw [hrot i] at h
    exact h

  obtain ⟨A01, hA01, hA01l⟩ := harc 0
  obtain ⟨A12, hA12, hA12l⟩ := harc 1
  obtain ⟨A23, hA23, hA23l⟩ := harc 2
  obtain ⟨A34, hA34, hA34l⟩ := harc 3
  obtain ⟨A45, hA45, hA45l⟩ := harc 4
  obtain ⟨A50, hA50, hA50l⟩ := harc 5

  let region : Fin 6 ⊕ Fin 3 → Set V
    | .inl i => {x | ∃ q, C.Gap f (sh i) q ∧ C.vertexAt q = x}
    | .inr i => (B i).interior
  have hreg {r s : Fin 6 ⊕ Fin 3} (hrs : r ≠ s) {x}
      (hr : x ∈ region r) (hs : x ∈ region s) : False := by
    rcases r with i | i <;> rcases s with j | j
    · change (∃ q, C.Gap f (sh i) q ∧ C.vertexAt q = x) at hr
      change (∃ q, C.Gap f (sh j) q ∧ C.vertexAt q = x) at hs
      obtain ⟨p, hp, hpx⟩ := hr
      obtain ⟨q, hq, hqx⟩ := hs
      have e : p = q := C.vertexAt.injective (hpx.trans hqx.symm)
      subst q
      apply C.gap_disjoint f _ hp hq
      intro h
      exact hrs (congrArg Sum.inl (sh.injective h))
    · change x ∈ (B j).interior at hs
      exact (B j).interior_not_on_cycle hs (gapC hr)
    · change x ∈ (B i).interior at hr
      exact (B i).interior_not_on_cycle hr (gapC hs)
    · change x ∈ (B i).interior at hr
      change x ∈ (B j).interior at hs
      exact Set.disjoint_left.mp (Bridge.interiors_disjoint
        (fun h => hrs (congrArg Sum.inr (B.injective h)))) hr hs

  let ix : Fin 3 ⊕ Fin 3 ↪ Fin 6 :=
    { toFun := Sum.elim ![0, 2, 4] ![1, 3, 5], inj' := by decide }
  let b : Fin 3 ⊕ Fin 3 ↪ V := ix.trans a
  have hav (r : Fin 6 ⊕ Fin 3) {x} (h : x ∈ region r) :
      x ∉ Set.range b := by
    rintro ⟨z, hz⟩
    change a (ix z) = x at hz
    rcases r with i | i
    · exact (gapN h (ix z)) hz.symm
    · exact (B i).interior_not_on_cycle h (hz ▸ ha _)

  have hP {x} (h : x ∈ internalVertexSet P.walk) : x ∈ region (.inr 0) :=
    P.internal_mem x h.1 h.2.1 h.2.2
  have hQ {x} (h : x ∈ internalVertexSet Q.walk) : x ∈ region (.inr 1) :=
    Q.internal_mem x h.1 h.2.1 h.2.2
  have hR {x} (h : x ∈ internalVertexSet R.walk) : x ∈ region (.inr 2) :=
    R.internal_mem x h.1 h.2.1 h.2.2
  have hA01' {x} (h : x ∈ internalVertexSet A01) : x ∈ region (.inl 0) := hA01l h
  have hA12' {x} (h : x ∈ internalVertexSet A12) : x ∈ region (.inl 1) := hA12l h
  have hA23' {x} (h : x ∈ internalVertexSet A23) : x ∈ region (.inl 2) := hA23l h
  have hA34' {x} (h : x ∈ internalVertexSet A34) : x ∈ region (.inl 3) := hA34l h
  have hA45' {x} (h : x ∈ internalVertexSet A45) : x ∈ region (.inl 4) := hA45l h
  have hA50' {x} (h : x ∈ internalVertexSet A50) : x ∈ region (.inl 5) := hA50l h

  let q : ∀ i j : Fin 3, G.Walk (b (.inl i)) (b (.inr j)) :=
    Fin.cases
      (Fin.cases A01 (Fin.cases P.walk (Fin.cases A50.reverse (fun j => j.elim0))))
      (Fin.cases
        (Fin.cases A12.reverse (Fin.cases A23 (Fin.cases Q.walk (fun j => j.elim0))))
        (Fin.cases
          (Fin.cases R.walk
            (Fin.cases A34.reverse (Fin.cases A45 (fun j => j.elim0))))
          (fun i => i.elim0)))
  let label : Fin 3 → Fin 3 → Fin 6 ⊕ Fin 3 :=
    ![![.inl 0, .inr 0, .inl 5],
      ![.inl 1, .inl 2, .inr 1],
      ![.inr 2, .inl 3, .inl 4]]
  have hlabel : ∀ i j r s, (i, j) ≠ (r, s) → label i j ≠ label r s := by decide
  have hq (i j : Fin 3) : (q i j).IsPath := by
    fin_cases i <;> fin_cases j
    · exact hA01
    · exact P.isPath
    · exact hA50.reverse
    · exact hA12.reverse
    · exact hA23
    · exact Q.isPath
    · exact R.isPath
    · exact hA34.reverse
    · exact hA45
  have hloc (i j : Fin 3) {x} (h : x ∈ internalVertexSet (q i j)) :
      x ∈ region (label i j) := by
    fin_cases i <;> fin_cases j
    · exact hA01' h
    · exact hP h
    · change x ∈ internalVertexSet A50.reverse at h
      rw [internalVertexSet_reverse] at h
      exact hA50' h
    · change x ∈ internalVertexSet A12.reverse at h
      rw [internalVertexSet_reverse] at h
      exact hA12' h
    · exact hA23' h
    · exact hQ h
    · exact hR h
    · change x ∈ internalVertexSet A34.reverse at h
      rw [internalVertexSet_reverse] at h
      exact hA34' h
    · exact hA45' h
  have hd (i j r s : Fin 3) (h : (i, j) ≠ (r, s)) :
      Disjoint (internalVertexSet (q i j)) (internalVertexSet (q r s)) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hreg (hlabel i j r s h) (hloc i j hx) (hloc r s hy)
  exact ⟨Model.ofBipartitePaths b q hq
    (fun i j _ h => hav _ (hloc i j h)) hd⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem endpointCross_succ_six :
    ∀ a b c d : Fin 6,
      endpointCross (a + 1) (b + 1) (c + 1) (d + 1) ↔ endpointCross a b c d := by
  decide +kernel

private theorem endpointCross_add_six :
    ∀ k a b c d : Fin 6,
      endpointCross (k + a) (k + b) (k + c) (k + d) ↔ endpointCross a b c d := by
  intro k
  induction k using Fin.induction with
  | zero => intro a b c d; simp
  | succ k hk =>
      intro a b c d
      have he (a : Fin 6) : k.succ + a = (k.castSucc + a) + 1 := by
        rw [← Fin.coeSucc_eq_succ, add_right_comm]
      simpa only [he] using
        (endpointCross_succ_six (k.castSucc + a) (k.castSucc + b)
          (k.castSucc + c) (k.castSucc + d)).trans (hk a b c d)

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 0 in
/-- The six ranks of the four-overlap pattern have four possible cyclic orders. -/
private theorem six_four_overlap_endpoint_orders :
    ∀ a1 : Fin 6, a1 ≠ 0 →
    ∀ a2 : Fin 6, a2 ≠ 0 ∧ a2 ≠ a1 →
    ∀ a5 : Fin 6, a5 ≠ 0 ∧ a5 ≠ a1 ∧ a5 ≠ a2 →
    endpointCross 0 a2 a1 a5 →
    ∀ a4 : Fin 6, a4 ≠ 0 ∧ a4 ≠ a1 ∧ a4 ≠ a2 ∧ a4 ≠ a5 →
    endpointCross a1 a5 0 a4 →
    ∀ a3 : Fin 6,
      a3 ≠ 0 ∧ a3 ≠ a1 ∧ a3 ≠ a2 ∧ a3 ≠ a5 ∧ a3 ≠ a4 →
    endpointCross 0 a4 a2 a5 →
    endpointCross a2 a5 a1 a3 →
    endpointCross 0 a2 a1 a3 →
    (a1 = 1 ∧ a2 = 2 ∧ a3 = 3 ∧ a4 = 4 ∧ a5 = 5) ∨
    (a1 = 1 ∧ a2 = 2 ∧ a3 = 4 ∧ a4 = 3 ∧ a5 = 5) ∨
    (a1 = 5 ∧ a2 = 4 ∧ a3 = 2 ∧ a4 = 3 ∧ a5 = 1) ∨
    (a1 = 5 ∧ a2 = 4 ∧ a3 = 3 ∧ a4 = 2 ∧ a5 = 1) := by
  decide +kernel

/-- The oriented four-overlap exact `C₅` family contains `K₃,₃`. -/
theorem hasTopologicalMinor_K33_of_exact_C5_four_overlaps_oriented
    (B : Fin 5 ↪ C.Bridge) (x y : Fin 5 → V)
    (hx : ∀ i, x i ∈ (B i).attachments) (hy : ∀ i, y i ∈ (B i).attachments)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates ({x i, y i} : Set V) ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i))
    (h02 : x 0 = x 2) (h03 : y 0 = x 3)
    (h14 : x 1 = x 4) (h13 : y 1 = y 3)
    (h24 : Disjoint ({x 2, y 2} : Set V) ({x 4, y 4} : Set V)) :
    HasTopologicalMinor G K33 := by
  classical
  obtain ⟨f, k, t, ht, ht0, hpos⟩ :=
    C.exists_cyclic_ranks_C5_four_overlaps
      B x y hx hy hAlt h02 h03 h14 h13 h24
  let L : Fin 5 → Fin 6 := ![0, 1, 0, 2, 1]
  let R : Fin 5 → Fin 6 := ![2, 5, 4, 5, 3]
  have hL (i : Fin 5) :
      (![x 0, x 1, y 0, y 4, y 2, y 1] : Fin 6 → V) (L i) = x i := by
    fin_cases i <;> first | rfl | exact h02 | exact h03 | exact h14
  have hR (i : Fin 5) :
      (![x 0, x 1, y 0, y 4, y 2, y 1] : Fin 6 → V) (R i) = y i := by
    fin_cases i <;> first | rfl | exact h13
  have hLR : ∀ i, L i ≠ R i := by decide
  have hl (i : Fin 5) :
      C.vertexAt (f (k + t (L i))) ∈ (B i).attachments := by
    rw [hpos, hL]; exact hx i
  have hr (i : Fin 5) :
      C.vertexAt (f (k + t (R i))) ∈ (B i).attachments := by
    rw [hpos, hR]; exact hy i
  have hcross (i j : Fin 5) (hij : i ≠ j) :
      endpointCross (t (L i)) (t (R i)) (t (L j)) (t (R j)) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i := by
    rw [← endpointCross_add_six k,
      ← C.alternates_orderEmbedding_iff_endpointCross f]
    · simpa only [hpos, hL, hR] using hAlt i j hij
    · exact fun h => ht.ne (hLR i) (add_left_cancel h)
    · exact fun h => ht.ne (hLR j) (add_left_cancel h)

  have htu (i : Fin 6) (hi : i ≠ 0) : t i ≠ 0 := by
    rw [← ht0]
    exact ht.ne hi
  have hc01 := (hcross 0 1 (by decide)).2 (by decide)
  have hc12 := (hcross 1 2 (by decide)).2 (by decide)
  have hc23 := (hcross 2 3 (by decide)).2 (by decide)
  have hc34 := (hcross 3 4 (by decide)).2 (by decide)
  have hc04 := (hcross 0 4 (by decide)).2 (by decide)

  have ho := six_four_overlap_endpoint_orders
    (t 1) (htu 1 (by decide))
    (t 2) ⟨htu 2 (by decide), ht.ne (by decide)⟩
    (t 5) ⟨htu 5 (by decide), ht.ne (by decide), ht.ne (by decide)⟩
    (by simpa [L, R, ht0] using hc01)
    (t 4) ⟨htu 4 (by decide), ht.ne (by decide),
      ht.ne (by decide), ht.ne (by decide)⟩
    (by simpa [L, R, ht0] using hc12)
    (t 3) ⟨htu 3 (by decide), ht.ne (by decide), ht.ne (by decide),
      ht.ne (by decide), ht.ne (by decide)⟩
    (by simpa [L, R, ht0] using hc23)
    (by simpa [L, R] using hc34)
    (by simpa [L, R, ht0] using hc04)

  rcases ho with ⟨h1, h2, h3, h4, h5⟩ |
    ⟨h1, h2, h3, h4, h5⟩ |
    ⟨h1, h2, h3, h4, h5⟩ |
    ⟨h1, h2, h3, h4, h5⟩
  · apply C.hasTopologicalMinor_K33_of_cyclic_six_point_C5_four_overlaps f k B
    · exact ⟨by simpa [L, ht0] using hl 0, by simpa [R, h2] using hr 0⟩
    · exact ⟨by simpa [L, h1] using hl 1, by simpa [R, h5] using hr 1⟩
    · exact ⟨by simpa [R, h4] using hr 2, by simpa [L, ht0] using hl 2⟩
    · exact ⟨by simpa [L, h2] using hl 3, by simpa [R, h5] using hr 3⟩
    · exact ⟨by simpa [L, h1] using hl 4, by simpa [R, h3] using hr 4⟩
  · let e : Fin 3 ↪ Fin 5 := ⟨![2, 3, 4], by decide⟩
    apply C.hasTopologicalMinor_K33_of_cyclic_three_alternating_routes f k (e.trans B)
    · simpa [e, L, ht0] using hl 2
    · simpa [e, R, h4] using hr 2
    · simpa [e, L, h2] using hl 3
    · simpa [e, R, h5] using hr 3
    · simpa [e, R, h3] using hr 4
    · simpa [e, L, h1] using hl 4
  · let e : Fin 3 ↪ Fin 5 := ⟨![2, 4, 3], by decide⟩
    apply C.hasTopologicalMinor_K33_of_cyclic_three_alternating_routes f k (e.trans B)
    · simpa [e, L, ht0] using hl 2
    · simpa [e, R, h4] using hr 2
    · simpa [e, R, h3] using hr 4
    · simpa [e, L, h1] using hl 4
    · simpa [e, L, h2] using hl 3
    · simpa [e, R, h5] using hr 3
  · let e : Fin 5 ↪ Fin 5 := ⟨![1, 0, 4, 3, 2], by decide⟩
    apply C.hasTopologicalMinor_K33_of_cyclic_six_point_C5_four_overlaps
      f (k + 5) (e.trans B)
    · exact ⟨by simpa [e, L, h1, add_assoc] using hl 1,
        by simpa [e, R, h5, add_assoc] using hr 1⟩
    · exact ⟨by simpa [e, L, ht0, add_assoc] using hl 0,
        by simpa [e, R, h2, add_assoc] using hr 0⟩
    · exact ⟨by simpa [e, R, h3, add_assoc] using hr 4,
        by simpa [e, L, h1, add_assoc] using hl 4⟩
    · exact ⟨by simpa [e, R, h5, add_assoc] using hr 3,
        by simpa [e, L, h2, add_assoc] using hl 3⟩
    · exact ⟨by simpa [e, L, ht0, add_assoc] using hl 2,
        by simpa [e, R, h4, add_assoc] using hr 2⟩

/-- The four-overlap exact `C₅` configuration gives `K₃,₃`. -/
theorem hasTopologicalMinor_K33_of_exact_C5_four_overlaps
    (B : Fin 5 ↪ C.Bridge) (x y : Fin 5 → V)
    (hx : ∀ i, x i ∈ (B i).attachments) (hy : ∀ i, y i ∈ (B i).attachments)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates ({x i, y i} : Set V) ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i))
    (hov02 : ¬ Disjoint ({x 0, y 0} : Set V) ({x 2, y 2} : Set V))
    (hov13 : ¬ Disjoint ({x 1, y 1} : Set V) ({x 3, y 3} : Set V))
    (h24 : Disjoint ({x 2, y 2} : Set V) ({x 4, y 4} : Set V))
    (hov30 : ¬ Disjoint ({x 3, y 3} : Set V) ({x 0, y 0} : Set V))
    (hov41 : ¬ Disjoint ({x 4, y 4} : Set V) ({x 1, y 1} : Set V)) :
    HasTopologicalMinor G K33 := by
  obtain ⟨a, b, hs, ha, hb, h02, h03, h14, h13, hAlt'⟩ :=
    C.exists_oriented_C5_four_overlaps
      B x y hx hy hAlt hov02 hov30 hov41 hov13
  exact C.hasTopologicalMinor_K33_of_exact_C5_four_overlaps_oriented
    B a b ha hb hAlt' h02 h03 h14 h13
    (by simpa only [hs 2, hs 4] using h24)

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- Every exact `C₅` endpoint family contains `K₅` or `K₃,₃`. -/
theorem hasTopologicalMinor_K5_or_K33_of_exact_C5
    (B : Fin 5 ↪ C.Bridge) (x y : Fin 5 → V)
    (hx : ∀ i, x i ∈ (B i).attachments)
    (hy : ∀ i, y i ∈ (B i).attachments)
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates ({x i, y i} : Set V) ({x j, y j} : Set V) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i)) :
    HasTopologicalMinor G K5 ∨ HasTopologicalMinor G K33 := by
  classical
  obtain ⟨e, heR, heS, honly, hpat⟩ :=
    C.five_endpoint_C5_overlap_rotation_normal_form B x y hx hy hAlt

  let B' : Fin 5 ↪ C.Bridge := e.trans B
  let X : Fin 5 → V := fun i => x (e i)
  let Y : Fin 5 → V := fun i => y (e i)
  let O : Fin 5 → Prop := fun i =>
    ¬ Disjoint ({X i, Y i} : Set V)
      ({X (c5Second i), Y (c5Second i)} : Set V)

  have hX : ∀ i, X i ∈ (B' i).attachments :=
    C.exact_C5_reindex_left_mem B x hx e
  have hY : ∀ i, Y i ∈ (B' i).attachments :=
    C.exact_C5_reindex_right_mem B y hy e
  have hAlt' := C.exact_C5_alternation_reindex B x y hAlt e heR

  have hp :
      (¬ O 0 ∧ ¬ O 1 ∧ ¬ O 2 ∧ ¬ O 3 ∧ ¬ O 4) ∨
      ( O 0 ∧ ¬ O 1 ∧ ¬ O 2 ∧ ¬ O 3 ∧ ¬ O 4) ∨
      ( O 0 ∧ ¬ O 1 ∧ ¬ O 2 ∧  O 3 ∧ ¬ O 4) ∨
      ( O 0 ∧  O 1 ∧ ¬ O 2 ∧ ¬ O 3 ∧ ¬ O 4) ∨
      ( O 0 ∧  O 1 ∧ ¬ O 2 ∧  O 3 ∧ ¬ O 4) ∨
      ( O 0 ∧ ¬ O 1 ∧ ¬ O 2 ∧  O 3 ∧  O 4) ∨
      ( O 0 ∧  O 1 ∧ ¬ O 2 ∧  O 3 ∧  O 4) ∨
      ( O 0 ∧  O 1 ∧  O 2 ∧  O 3 ∧  O 4) := by
    simpa only [O, X, Y] using hpat

  have hs0 : c5Second (0 : Fin 5) = 2 := by decide
  have hs1 : c5Second (1 : Fin 5) = 3 := by decide
  have hs2 : c5Second (2 : Fin 5) = 4 := by decide
  have hs3 : c5Second (3 : Fin 5) = 0 := by decide
  have hs4 : c5Second (4 : Fin 5) = 1 := by decide
  have o02 : O 0 ↔ ¬ Disjoint ({X 0,Y 0}:Set V) ({X 2,Y 2}:Set V) := by simp [O]
  have o13 : O 1 ↔ ¬ Disjoint ({X 1,Y 1}:Set V) ({X 3,Y 3}:Set V) := by simp [O]
  have o24 : O 2 ↔ ¬ Disjoint ({X 2,Y 2}:Set V) ({X 4,Y 4}:Set V) := by simp [O]
  have o30 : O 3 ↔ ¬ Disjoint ({X 3,Y 3}:Set V) ({X 0,Y 0}:Set V) := by simp [O]
  have o41 : O 4 ↔ ¬ Disjoint ({X 4,Y 4}:Set V) ({X 1,Y 1}:Set V) := by simp [O]

  have d02 (h : ¬ O 0) :
      Disjoint ({X 0, Y 0} : Set V) ({X 2, Y 2} : Set V) := by
    by_contra hn; exact h (o02.2 hn)
  have d13 (h : ¬ O 1) :
      Disjoint ({X 1, Y 1} : Set V) ({X 3, Y 3} : Set V) := by
    by_contra hn; exact h (o13.2 hn)
  have d24 (h : ¬ O 2) :
      Disjoint ({X 2, Y 2} : Set V) ({X 4, Y 4} : Set V) := by
    by_contra hn; exact h (o24.2 hn)
  have d30 (h : ¬ O 3) :
      Disjoint ({X 3, Y 3} : Set V) ({X 0, Y 0} : Set V) := by
    by_contra hn; exact h (o30.2 hn)
  have d41 (h : ¬ O 4) :
      Disjoint ({X 4, Y 4} : Set V) ({X 1, Y 1} : Set V) := by
    by_contra hn; exact h (o41.2 hn)

  have ov03 (h : O 3) :
      ¬ Disjoint ({X 0, Y 0} : Set V) ({X 3, Y 3} : Set V) := by
    intro hd
    exact o30.mp h hd.symm

  rcases hp with h0 | h1 | h2a | h2n | h3c | h3s | h4 | h5

  · right
    apply C.hasTopologicalMinor_K33_of_exact_C5_no_overlap B' X Y hX hY hAlt'
    have hno : ∀ i : Fin 5, ¬ O i := by
      intro i
      fin_cases i
      · exact h0.1
      · exact h0.2.1
      · exact h0.2.2.1
      · exact h0.2.2.2.1
      · exact h0.2.2.2.2
    intro i j hij
    by_contra hn
    have hn' :
        ¬ Disjoint ({x (e i), y (e i)} : Set V)
          ({x (e j), y (e j)} : Set V) := by
      simpa only [X, Y] using hn
    rcases honly i j hij hn' with hs | hs
    · apply hno i
      change ¬ Disjoint ({X i, Y i} : Set V)
        ({X (c5Second i), Y (c5Second i)} : Set V)
      simpa only [hs] using hn
    · apply hno j
      change ¬ Disjoint ({X j, Y j} : Set V)
        ({X (c5Second j), Y (c5Second j)} : Set V)
      have hsym :
          ¬ Disjoint ({X j, Y j} : Set V) ({X i, Y i} : Set V) :=
        fun hd => hn hd.symm
      simpa only [hs] using hsym

  · right
    apply C.hasTopologicalMinor_K33_of_exact_C5_unique_overlap
      B' X Y hX hY hAlt' 0
    · exact o02.mp h1.1
    · intro j hj
      fin_cases j
      · exact (hj rfl).elim
      · exact d13 h1.2.1
      · exact d24 h1.2.2.1
      · exact d30 h1.2.2.2.1
      · exact d41 h1.2.2.2.2

  · right
    exact C.hasTopologicalMinor_K33_of_exact_C5_two_adjacent_overlaps
      B' X Y hX hY hAlt'
      (o02.mp h2a.1)
      (ov03 h2a.2.2.2.1)
      (d13 h2a.2.1)
      (d24 h2a.2.2.1)
      (d41 h2a.2.2.2.2)

  · right
    exact C.hasTopologicalMinor_K33_of_exact_C5_two_nonadjacent_overlaps
      B' X Y hX hY hAlt'
      (o02.mp h2n.1)
      (o13.mp h2n.2.1)
      (d24 h2n.2.2.1)
      (d30 h2n.2.2.2.1)
      (d41 h2n.2.2.2.2)

  · right
    exact C.hasTopologicalMinor_K33_of_exact_C5_three_consecutive_overlaps
      B' X Y hX hY hAlt'
      (o02.mp h3c.1)
      (o30.mp h3c.2.2.2.1)
      (o13.mp h3c.2.1)
      (d24 h3c.2.2.1)
      (d41 h3c.2.2.2.2)

  · right
    exact C.hasTopologicalMinor_K33_of_exact_C5_split_three_overlaps
      B' X Y hX hY hAlt'
      (o02.mp h3s.1)
      (o30.mp h3s.2.2.2.1)
      (o41.mp h3s.2.2.2.2)
      (d13 h3s.2.1)
      (d24 h3s.2.2.1)

  · right
    exact C.hasTopologicalMinor_K33_of_exact_C5_four_overlaps
      B' X Y hX hY hAlt'
      (o02.mp h4.1)
      (o13.mp h4.2.1)
      (d24 h4.2.2.1)
      (o30.mp h4.2.2.2.1)
      (o41.mp h4.2.2.2.2)

  · left
    apply C.hasTopologicalMinor_K5_of_exact_C5_all_overlaps B' X Y hX hY hAlt'
    intro i
    fin_cases i
    · exact o02.mp h5.1
    · exact o13.mp h5.2.1
    · exact o24.mp h5.2.2.1
    · exact o30.mp h5.2.2.2.1
    · exact o41.mp h5.2.2.2.2

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- Interleaving of two unordered pairs of actual cycle positions is exactly
`endpointCross`. -/
lemma alternates_vertexAt_iff_endpointCross
    (a b c d : Fin C.walk.length) (hab : a ≠ b) (hcd : c ≠ d) :
    C.Alternates ({C.vertexAt a, C.vertexAt b} : Set V)
      ({C.vertexAt c, C.vertexAt d} : Set V) ↔
      endpointCross a b c d := by
  rcases lt_or_gt_of_ne hab with hab | hba <;>
    rcases lt_or_gt_of_ne hcd with hcd | hdc
  · simpa only [endpointCross, min_eq_left hab.le, max_eq_right hab.le,
      min_eq_left hcd.le, max_eq_right hcd.le] using
      C.alternates_pairs_iff a b c d hab hcd
  · rw [Set.pair_comm (C.vertexAt c) (C.vertexAt d)]
    simpa only [endpointCross, min_eq_left hab.le, max_eq_right hab.le,
      min_eq_right hdc.le, max_eq_left hdc.le] using
      C.alternates_pairs_iff a b d c hab hdc
  · rw [Set.pair_comm (C.vertexAt a) (C.vertexAt b)]
    simpa only [endpointCross, min_eq_right hba.le, max_eq_left hba.le,
      min_eq_left hcd.le, max_eq_right hcd.le] using
      C.alternates_pairs_iff b a c d hba hcd
  · rw [Set.pair_comm (C.vertexAt a) (C.vertexAt b),
      Set.pair_comm (C.vertexAt c) (C.vertexAt d)]
    simpa only [endpointCross, min_eq_right hba.le, max_eq_left hba.le,
      min_eq_right hdc.le, max_eq_left hdc.le] using
      C.alternates_pairs_iff b a d c hba hdc

/-- A long chordless conflict cycle yields actual bridge routes whose selected
endpoints either form a completely separated chord diagram, or already contain
a nonconsecutive endpoint overlap.

In the separated branch, `u i,v i` are the unique cycle positions of the
selected endpoints and their interleaving graph is exactly the original
conflict cycle. -/
theorem exists_separated_positions_or_nonconsecutive_overlap
    (D : Cycle C.conflictGraph) (hD : D.walk.IsChordless)
    (hlen : 7 ≤ D.walk.length) :
    ∃ x y : Fin D.walk.length → V,
      ∃ routes : ∀ i, (D.vertexAt i).Route (x i) (y i),
        (∀ i j, i ≠ j →
          (C.Alternates ({x i, y i} : Set V) ({x j, y j} : Set V) ↔
            finRotate D.walk.length i = j ∨
              finRotate D.walk.length j = i)) ∧
        (∀ i j, i ≠ j →
          Disjoint (internalVertexSet (routes i).walk)
            (internalVertexSet (routes j).walk)) ∧
        ((∃ u v : Fin D.walk.length → Fin C.walk.length,
            (∀ i, C.vertexAt (u i) = x i) ∧
            (∀ i, C.vertexAt (v i) = y i) ∧
            (∀ i, u i ≠ v i) ∧
            (∀ i j, i ≠ j →
              u i ≠ u j ∧ u i ≠ v j ∧
                v i ≠ u j ∧ v i ≠ v j) ∧
            ∀ i j, i ≠ j →
              (endpointCross (u i) (v i) (u j) (v j) ↔
                finRotate D.walk.length i = j ∨
                  finRotate D.walk.length j = i)) ∨
          ∃ i j : Fin D.walk.length,
            i ≠ j ∧
            finRotate D.walk.length i ≠ j ∧
            finRotate D.walk.length j ≠ i ∧
            ¬ Disjoint ({x i, y i} : Set V)
              ({x j, y j} : Set V)) := by
  classical
  obtain ⟨x, y, routes, hAlt, hInt⟩ :=
    C.exists_routes_of_isChordless_conflict_cycle D hD (by omega)

  have hxC (i : Fin D.walk.length) : x i ∈ C.vertices :=
    (D.vertexAt i).attachments_subset (routes i).left_attachment
  have hyC (i : Fin D.walk.length) : y i ∈ C.vertices :=
    (D.vertexAt i).attachments_subset (routes i).right_attachment
  have hxy (i : Fin D.walk.length) : x i ≠ y i :=
    (routes i).endpoints_ne

  refine ⟨x, y, routes, hAlt, hInt, ?_⟩

  by_cases hsep : ∀ i j, i ≠ j →
      Disjoint ({x i, y i} : Set V) ({x j, y j} : Set V)

  · left
    have hu0 (i : Fin D.walk.length) :
        ∃ p : Fin C.walk.length, C.vertexAt p = x i := by
      have h := hxC i
      rw [← C.range_vertexAt] at h
      exact h
    have hv0 (i : Fin D.walk.length) :
        ∃ p : Fin C.walk.length, C.vertexAt p = y i := by
      have h := hyC i
      rw [← C.range_vertexAt] at h
      exact h
    choose u hu using hu0
    choose v hv using hv0

    have huv (i : Fin D.walk.length) : u i ≠ v i := by
      intro h
      apply hxy i
      exact (hu i).symm.trans ((congrArg C.vertexAt h).trans (hv i))

    have hdistinct (i j : Fin D.walk.length) (hij : i ≠ j) :
        u i ≠ u j ∧ u i ≠ v j ∧ v i ≠ u j ∧ v i ≠ v j := by
      have H := Set.disjoint_left.mp (hsep i j hij)
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro h
        have e : x i = x j :=
          (hu i).symm.trans ((congrArg C.vertexAt h).trans (hu j))
        exact H (a := x i) (by simp) (by simp [e])
      · intro h
        have e : x i = y j :=
          (hu i).symm.trans ((congrArg C.vertexAt h).trans (hv j))
        exact H (a := x i) (by simp) (by simp [e])
      · intro h
        have e : y i = x j :=
          (hv i).symm.trans ((congrArg C.vertexAt h).trans (hu j))
        exact H (a := y i) (by simp) (by simp [e])
      · intro h
        have e : y i = y j :=
          (hv i).symm.trans ((congrArg C.vertexAt h).trans (hv j))
        exact H (a := y i) (by simp) (by simp [e])

    have hcross (i j : Fin D.walk.length) (hij : i ≠ j) :
        endpointCross (u i) (v i) (u j) (v j) ↔
          finRotate D.walk.length i = j ∨
            finRotate D.walk.length j = i := by
      have hc :=
        C.alternates_vertexAt_iff_endpointCross
          (u i) (v i) (u j) (v j) (huv i) (huv j)
      constructor
      · intro h
        have ha := hc.mpr h
        have ha' :
            C.Alternates ({x i, y i} : Set V)
              ({x j, y j} : Set V) := by
          simpa only [hu i, hv i, hu j, hv j] using ha
        exact (hAlt i j hij).mp ha'
      · intro h
        apply hc.mp
        have ha := (hAlt i j hij).mpr h
        simpa only [hu i, hv i, hu j, hv j] using ha

    exact ⟨u, v, hu, hv, huv, hdistinct, hcross⟩

  · right
    push Not at hsep
    obtain ⟨i, j, hij, hov⟩ := hsep
    have hn : finRotate D.walk.length i ≠ j ∧
        finRotate D.walk.length j ≠ i := by
      constructor
      · intro h
        apply hov
        exact C.disjoint_of_alternates_pairs_on_cycle
          (hxC i) (hyC i) (hxC j) (hyC j)
          ((hAlt i j hij).mpr (Or.inl h))
      · intro h
        apply hov
        exact C.disjoint_of_alternates_pairs_on_cycle
          (hxC i) (hyC i) (hxC j) (hyC j)
          ((hAlt i j hij).mpr (Or.inr h))
    exact ⟨i, j, hij, hn.1, hn.2, hov⟩

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- Sort all endpoints of pairwise disjoint endpoint pairs simultaneously. -/
private theorem exists_ordered_ranks_of_disjoint_pairs
    {n : ℕ} (hn : 0 < n)
    (u v : Fin n → Fin C.walk.length)
    (huv : ∀ i, u i ≠ v i)
    (hsep : ∀ i j, i ≠ j →
      u i ≠ u j ∧ u i ≠ v j ∧ v i ≠ u j ∧ v i ≠ v j) :
    ∃ f : Fin (n + n) ↪o Fin C.walk.length,
      ∃ ru rv : Fin n → Fin (n + n),
        Function.Injective ru ∧ Function.Injective rv ∧
        (∀ i j, ru i ≠ rv j) ∧
        (∀ i, f (ru i) = u i) ∧
        ∀ i, f (rv i) = v i := by
  classical
  have hu : Function.Injective u := by
    intro i j h
    by_contra hij
    exact (hsep i j hij).1 h
  have hv : Function.Injective v := by
    intro i j h
    by_contra hij
    exact (hsep i j hij).2.2.2 h
  have huv' (i j : Fin n) : u i ≠ v j := by
    by_cases h : i = j
    · subst j
      exact huv i
    · exact (hsep i j h).2.1
  have hvu' (i j : Fin n) : v i ≠ u j := by
    by_cases h : i = j
    · subst j
      exact (huv i).symm
    · exact (hsep i j h).2.2.1

  let L : Fin n → Fin (n + n) :=
    fun i => ⟨i.val, by omega⟩
  let R : Fin n → Fin (n + n) :=
    fun i => ⟨n + i.val, by omega⟩
  let p : Fin (n + n) → Fin C.walk.length := fun a =>
    if h : a.val < n then u ⟨a.val, h⟩
    else v ⟨a.val - n, by omega⟩

  have hp : Function.Injective p := by
    intro a b h
    by_cases ha : a.val < n
    · by_cases hb : b.val < n
      · have e : u ⟨a.val, ha⟩ = u ⟨b.val, hb⟩ := by
          simpa only [p, dif_pos ha, dif_pos hb] using h
        apply Fin.ext
        exact congrArg (fun z : Fin n => z.val) (hu e)
      · have e : u ⟨a.val, ha⟩ =
            v ⟨b.val - n, by omega⟩ := by
          simpa only [p, dif_pos ha, dif_neg hb] using h
        exact (huv' _ _ e).elim
    · by_cases hb : b.val < n
      · have e : v ⟨a.val - n, by omega⟩ =
            u ⟨b.val, hb⟩ := by
          simpa only [p, dif_neg ha, dif_pos hb] using h
        exact (hvu' _ _ e).elim
      · have e : v ⟨a.val - n, by omega⟩ =
            v ⟨b.val - n, by omega⟩ := by
          simpa only [p, dif_neg ha, dif_neg hb] using h
        have e' :=
          congrArg (fun z : Fin n => z.val) (hv e)
        apply Fin.ext
        dsimp at e'
        omega

  have hpL (i : Fin n) : p (L i) = u i := by
    simp [p, L]
  have hpR (i : Fin n) : p (R i) = v i := by
    simp [p, R]

  let pe : Fin (n + n) ↪ Fin C.walk.length := ⟨p, hp⟩
  obtain ⟨f, r, hr, hfr⟩ := exists_ordered_ranks pe

  let ru : Fin n → Fin (n + n) := fun i => r (L i)
  let rv : Fin n → Fin (n + n) := fun i => r (R i)

  have hL : Function.Injective L := by
    intro i j h
    apply Fin.ext
    have h' :=
      congrArg (fun z : Fin (n + n) => z.val) h
    simpa [L] using h'

  have hR : Function.Injective R := by
    intro i j h
    apply Fin.ext
    have h' :=
      congrArg (fun z : Fin (n + n) => z.val) h
    dsimp [R] at h'
    omega

  refine ⟨f, ru, rv,
    fun _ _ h => hL (hr h),
    fun _ _ h => hR (hr h), ?_, ?_, ?_⟩
  · intro i j h
    have h' :=
      congrArg (fun z : Fin (n + n) => z.val) (hr h)
    dsimp [ru, rv, L, R] at h'
    omega
  · intro i
    calc
      f (ru i) = pe (L i) := by
        simpa only [ru] using hfr (L i)
      _ = u i := hpL i
  · intro i
    calc
      f (rv i) = pe (R i) := by
        simpa only [rv] using hfr (R i)
      _ = v i := hpR i

/-- A long chordless conflict cycle either has a nonconsecutive selected
endpoint overlap, or admits one increasing enumeration of all `2n` endpoints.
In the latter representation its chord-intersection graph is exactly `Cₙ`. -/
theorem exists_ordered_chord_diagram_or_nonconsecutive_overlap
    (D : Cycle C.conflictGraph) (hD : D.walk.IsChordless)
    (hlen : 7 ≤ D.walk.length) :
    ∃ x y : Fin D.walk.length → V,
      ∃ routes : ∀ i, (D.vertexAt i).Route (x i) (y i),
        (∀ i j, i ≠ j →
          (C.Alternates ({x i, y i} : Set V) ({x j, y j} : Set V) ↔
            finRotate D.walk.length i = j ∨
              finRotate D.walk.length j = i)) ∧
        (∀ i j, i ≠ j →
          Disjoint (internalVertexSet (routes i).walk)
            (internalVertexSet (routes j).walk)) ∧
        ((∃ f : Fin (D.walk.length + D.walk.length) ↪o Fin C.walk.length,
            ∃ ru rv : Fin D.walk.length →
                Fin (D.walk.length + D.walk.length),
              Function.Injective ru ∧ Function.Injective rv ∧
              (∀ i j, ru i ≠ rv j) ∧
              (∀ i, C.vertexAt (f (ru i)) = x i) ∧
              (∀ i, C.vertexAt (f (rv i)) = y i) ∧
              ∀ i j, i ≠ j →
                (endpointCross (ru i) (rv i) (ru j) (rv j) ↔
                  finRotate D.walk.length i = j ∨
                    finRotate D.walk.length j = i)) ∨
          ∃ i j : Fin D.walk.length,
            i ≠ j ∧
            finRotate D.walk.length i ≠ j ∧
            finRotate D.walk.length j ≠ i ∧
            ¬ Disjoint ({x i, y i} : Set V)
              ({x j, y j} : Set V)) := by
  classical
  obtain ⟨x, y, routes, hAlt, hInt, hsep | hov⟩ :=
    C.exists_separated_positions_or_nonconsecutive_overlap D hD hlen

  · refine ⟨x, y, routes, hAlt, hInt, Or.inl ?_⟩
    obtain ⟨u, v, hu, hv, huv, hdist, _⟩ := hsep
    obtain ⟨f, ru, rv, hru, hrv, hruv, hfu, hfv⟩ :=
      C.exists_ordered_ranks_of_disjoint_pairs
        (by omega) u v huv hdist

    have hxu (i : Fin D.walk.length) :
        C.vertexAt (f (ru i)) = x i := by
      rw [hfu i]
      exact hu i

    have hyv (i : Fin D.walk.length) :
        C.vertexAt (f (rv i)) = y i := by
      rw [hfv i]
      exact hv i

    refine ⟨f, ru, rv, hru, hrv, hruv, hxu, hyv, ?_⟩
    intro i j hij

    have hc :=
      C.alternates_orderEmbedding_iff_endpointCross
        f (ru i) (rv i) (ru j) (rv j)
        (hruv i i) (hruv j j)

    constructor
    · intro h
      have ha := hc.mpr h
      have ha' :
          C.Alternates ({x i, y i} : Set V)
            ({x j, y j} : Set V) := by
        simpa only [hxu i, hyv i, hxu j, hyv j] using ha
      exact (hAlt i j hij).mp ha'

    · intro h
      apply hc.mp
      have ha := (hAlt i j hij).mpr h
      simpa only [hxu i, hyv i, hxu j, hyv j] using ha

  · exact ⟨x, y, routes, hAlt, hInt, Or.inr hov⟩

end GraphFormalization.CycleBridge.Cycle

end
