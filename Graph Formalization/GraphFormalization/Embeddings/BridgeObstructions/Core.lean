import GraphFormalization.Embeddings.BridgeObstructions.OrderedChordReduction

section

set_option maxHeartbeats 200000000

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-!
# Chord configurations with shared endpoints

## Normalizing an overlap of nonconsecutive endpoints
-/

/-- A vertex adjacent in `Cₙ` to both neighbours of `i` must be `i`. -/
private lemma finRotate_eq_of_adjacent_to_both_neighbours
    {n : ℕ} [NeZero n] (hn : 7 ≤ n) {i j : Fin n}
    (hs : finRotate n j = finRotate n i ∨
      finRotate n (finRotate n i) = j)
    (hp : finRotate n j = (finRotate n).symm i ∨
      finRotate n ((finRotate n).symm i) = j) :
    j = i := by
  rcases hs with hs | hs
  · exact (finRotate n).injective hs
  rcases hp with hp | hp
  · have hjp : j =
        (finRotate n).symm ((finRotate n).symm i) := by
      apply (finRotate n).injective
      calc
        finRotate n j = (finRotate n).symm i := hp
        _ = finRotate n
            ((finRotate n).symm ((finRotate n).symm i)) := by
              symm
              exact (finRotate n).apply_symm_apply
                ((finRotate n).symm i)
    exact (finRotate_second_successor_ne_second_predecessor
      hn i (hs.trans hjp)).elim
  · exact hp.symm.trans ((finRotate n).apply_symm_apply i)

/-- Nonconsecutive pairs in an exact `Cₙ`, `n ≥ 7`, cannot have the
same two-element endpoint set. -/
private lemma nonconsecutive_endpoint_pair_sets_ne
    {n : ℕ} [NeZero n] (hn : 7 ≤ n)
    (x y : Fin n → V)
    (hAlt : ∀ a b, a ≠ b →
      (C.Alternates ({x a, y a} : Set V) ({x b, y b} : Set V) ↔
        finRotate n a = b ∨ finRotate n b = a))
    {i j : Fin n} (hij : i ≠ j)
    (his : finRotate n i ≠ j)
    (hjs : finRotate n j ≠ i) :
    ({x i, y i} : Set V) ≠ ({x j, y j} : Set V) := by
  intro hset
  let s := finRotate n i
  let p := (finRotate n).symm i
  obtain ⟨hsi, hpi, _⟩ :=
    finRotate_two_neighbours (by omega : 4 ≤ n) i
  have hsj : s ≠ j := by simpa [s] using his
  have hpj : p ≠ j := by
    intro h
    apply hjs
    rw [← h]
    exact (finRotate n).apply_symm_apply i
  have hsAlt :
      C.Alternates ({x i, y i} : Set V) ({x s, y s} : Set V) :=
    (hAlt i s hsi.symm).2 (Or.inl rfl)
  rw [hset] at hsAlt
  have hsAdj :
      finRotate n j = s ∨ finRotate n s = j :=
    (hAlt j s hsj.symm).1 hsAlt
  have hpAlt :
      C.Alternates ({x i, y i} : Set V) ({x p, y p} : Set V) :=
    (hAlt i p hpi.symm).2
      (Or.inr (by simp [p]))
  rw [hset] at hpAlt
  have hpAdj :
      finRotate n j = p ∨ finRotate n p = j :=
    (hAlt j p hpj.symm).1 hpAlt
  have hji := finRotate_eq_of_adjacent_to_both_neighbours
    hn (i := i) (j := j)
    (by simpa [s] using hsAdj)
    (by simpa [p] using hpAdj)
  exact hij hji.symm

/-- A nonconsecutive overlap in an exact long cycle has exactly one common
endpoint after orienting the two pairs. -/
private lemma exists_common_endpoint_normal_form_of_long_overlap
    {n : ℕ} [NeZero n] (hn : 7 ≤ n)
    (x y : Fin n → V) (hne : ∀ k, x k ≠ y k)
    (hAlt : ∀ a b, a ≠ b →
      (C.Alternates ({x a, y a} : Set V) ({x b, y b} : Set V) ↔
        finRotate n a = b ∨ finRotate n b = a))
    {i j : Fin n} (hij : i ≠ j)
    (his : finRotate n i ≠ j)
    (hjs : finRotate n j ≠ i)
    (hov : ¬ Disjoint ({x i, y i} : Set V) ({x j, y j} : Set V)) :
    ∃ z a b : V,
      ({x i, y i} : Set V) = {z, a} ∧
      ({x j, y j} : Set V) = {z, b} ∧
      z ≠ a ∧ z ≠ b ∧ a ≠ b := by
  have hsetne := nonconsecutive_endpoint_pair_sets_ne
    C hn x y hAlt hij his hjs
  rcases exists_common_endpoint_of_not_disjoint_pair hov with
      hxx | hxy | hyx | hyy
  · refine ⟨x i, y i, y j, rfl, ?_, hne i, ?_, ?_⟩
    · simp only [hxx]
    · intro h
      exact hne j (hxx.symm.trans h)
    · intro h
      apply hsetne
      simp only [hxx, h]
  · refine ⟨x i, y i, x j, rfl, ?_, hne i, ?_, ?_⟩
    · calc
        ({x j, y j} : Set V) = {y j, x j} := Set.pair_comm _ _
        _ = {x i, x j} := by rw [hxy]
    · intro h
      exact hne j (h.symm.trans hxy)
    · intro h
      apply hsetne
      calc
        ({x i, y i} : Set V) = {y j, x j} := by rw [hxy, h]
        _ = {x j, y j} := Set.pair_comm _ _
  · refine ⟨y i, x i, y j, Set.pair_comm _ _, ?_,
      (hne i).symm, ?_, ?_⟩
    · simp only [hyx]
    · intro h
      exact hne j (hyx.symm.trans h)
    · intro h
      apply hsetne
      calc
        ({x i, y i} : Set V) = {y j, x j} := by rw [h, hyx]
        _ = {x j, y j} := Set.pair_comm _ _
  · refine ⟨y i, x i, x j, Set.pair_comm _ _, ?_,
      (hne i).symm, ?_, ?_⟩
    · calc
        ({x j, y j} : Set V) = {y j, x j} := Set.pair_comm _ _
        _ = {y i, x j} := by rw [hyy]
    · intro h
      exact hne j (h.symm.trans hyy)
    · intro h
      apply hsetne
      simp only [h, hyy]

/-- The normalized overlap vertices are actual attachments of the two
nonconsecutive bridges. -/
private theorem exists_attachment_normal_form_of_long_overlap
    {n : ℕ} [NeZero n] (hn : 7 ≤ n)
    (B : Fin n ↪ C.Bridge)
    (x y : Fin n → V)
    (routes : ∀ k, (B k).Route (x k) (y k))
    (hAlt : ∀ a b, a ≠ b →
      (C.Alternates ({x a, y a} : Set V) ({x b, y b} : Set V) ↔
        finRotate n a = b ∨ finRotate n b = a))
    {i j : Fin n} (hij : i ≠ j)
    (his : finRotate n i ≠ j)
    (hjs : finRotate n j ≠ i)
    (hov : ¬ Disjoint ({x i, y i} : Set V) ({x j, y j} : Set V)) :
    ∃ z a b : V,
      z ∈ (B i).attachments ∧ z ∈ (B j).attachments ∧
      a ∈ (B i).attachments ∧ b ∈ (B j).attachments ∧
      z ≠ a ∧ z ≠ b ∧ a ≠ b ∧
      ({x i, y i} : Set V) = {z, a} ∧
      ({x j, y j} : Set V) = {z, b} := by
  obtain ⟨z, a, b, hi, hj, hza, hzb, hab⟩ :=
    exists_common_endpoint_normal_form_of_long_overlap C hn x y
      (fun k => (routes k).endpoints_ne) hAlt hij his hjs hov
  have memi {w : V} (hw : w ∈ ({x i, y i} : Set V)) :
      w ∈ (B i).attachments := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl
    · exact (routes i).left_attachment
    · exact (routes i).right_attachment
  have memj {w : V} (hw : w ∈ ({x j, y j} : Set V)) :
      w ∈ (B j).attachments := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl
    · exact (routes j).left_attachment
    · exact (routes j).right_attachment
  refine ⟨z, a, b, memi ?_, memj ?_, memi ?_, memj ?_,
    hza, hzb, hab, hi, hj⟩
  · rw [hi]; simp
  · rw [hj]; simp
  · rw [hi]; simp
  · rw [hj]; simp

end GraphFormalization.CycleBridge.Cycle


namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- A nonconsecutive overlap yields a simple path through its shared cycle
vertex. Its interior is disjoint from every third selected bridge route. -/
theorem exists_clean_spliced_path_of_long_overlap
    {n : ℕ} [NeZero n] (hn : 7 ≤ n)
    (B : Fin n ↪ C.Bridge) (x y : Fin n → V)
    (routes : ∀ k, (B k).Route (x k) (y k))
    (hAlt : ∀ a b, a ≠ b →
      (C.Alternates ({x a, y a} : Set V) ({x b, y b} : Set V) ↔
        finRotate n a = b ∨ finRotate n b = a))
    {i j : Fin n} (hij : i ≠ j)
    (his : finRotate n i ≠ j) (hjs : finRotate n j ≠ i)
    (hov : ¬ Disjoint ({x i, y i} : Set V) ({x j, y j} : Set V)) :
    ∃ z a b : V, ∃ p : G.Walk a b,
      z ∈ (B i).attachments ∧ z ∈ (B j).attachments ∧
      a ∈ (B i).attachments ∧ b ∈ (B j).attachments ∧
      z ≠ a ∧ z ≠ b ∧ a ≠ b ∧ p.IsPath ∧
      z ∈ internalVertexSet p ∧
      (∀ w, w ∈ internalVertexSet p → w ∈ C.vertices → w = z) ∧
      (∀ k, k ≠ i → k ≠ j →
        Disjoint (internalVertexSet p) (internalVertexSet (routes k).walk)) := by
  classical
  obtain ⟨z, a, b, hzi, hzj, ha, hb, hza, hzb, hab, _, _⟩ :=
    C.exists_attachment_normal_form_of_long_overlap hn B x y routes hAlt hij his hjs hov
  let P := (B i).route ha hzi hza.symm
  let Q := (B j).route hzj hb hzb
  let p : G.Walk a b := P.walk.append Q.walk
  have hBij : B i ≠ B j := fun h => hij (B.injective h)
  have hp : p.IsPath := P.append_isPath_of_common_endpoint Q hBij hab
  have hz : z ∈ internalVertexSet p :=
    ⟨(Walk.mem_support_append_iff P.walk Q.walk).2 (Or.inl P.walk.end_mem_support),
      hza, hzb⟩
  refine ⟨z, a, b, p, hzi, hzj, ha, hb, hza, hzb, hab, hp, hz, ?_, ?_⟩
  · intro w hw hwC
    exact P.internal_cycle_eq_common Q hw hwC
  · intro k hki hkj
    apply Set.disjoint_left.mpr
    intro w hw hwk
    have hBi : B i ≠ B k := fun h => hki (B.injective h.symm)
    have hBj : B j ≠ B k := fun h => hkj (B.injective h.symm)
    rcases (Walk.mem_support_append_iff P.walk Q.walk).mp hw.1 with hP | hQ
    · rcases (P.common_vertex_is_endpoint (routes k) hBi hP hwk.1).2 with h | h
      · exact hwk.2.1 h
      · exact hwk.2.2 h
    · rcases (Q.common_vertex_is_endpoint (routes k) hBj hQ hwk.1).2 with h | h
      · exact hwk.2.1 h
      · exact hwk.2.2 h

/-- An overlapped endpoint is absent from every route crossing either of
the two overlapping endpoint pairs. -/
theorem long_overlap_common_vertex_avoids_crossing_route
    {n : ℕ} [NeZero n] (hn : 7 ≤ n)
    (B : Fin n ↪ C.Bridge) (x y : Fin n → V)
    (routes : ∀ k, (B k).Route (x k) (y k))
    (hAlt : ∀ a b, a ≠ b →
      (C.Alternates ({x a, y a} : Set V) ({x b, y b} : Set V) ↔
        finRotate n a = b ∨ finRotate n b = a))
    {i j : Fin n} (hij : i ≠ j)
    (his : finRotate n i ≠ j) (hjs : finRotate n j ≠ i)
    (hov : ¬ Disjoint ({x i, y i} : Set V) ({x j, y j} : Set V)) :
    ∃ z : V, z ∈ (B i).attachments ∧ z ∈ (B j).attachments ∧
      ∀ k, k ≠ i → k ≠ j →
        (finRotate n i = k ∨ finRotate n k = i ∨
          finRotate n j = k ∨ finRotate n k = j) →
        z ∉ (routes k).walk.support := by
  classical
  obtain ⟨z, a, b, hzi, hzj, _, _, _, _, _, hi, hj⟩ :=
    C.exists_attachment_normal_form_of_long_overlap hn B x y routes hAlt hij his hjs hov
  refine ⟨z, hzi, hzj, ?_⟩
  intro k hki hkj hadj hzk
  have hzC : z ∈ C.vertices := (B i).attachments_subset hzi
  have hzPairI : z ∈ ({x i, y i} : Set V) := by rw [hi]; simp
  have hzPairJ : z ∈ ({x j, y j} : Set V) := by rw [hj]; simp
  have hc (t : Fin n) : x t ∈ C.vertices ∧ y t ∈ C.vertices :=
    ⟨(B t).attachments_subset (routes t).left_attachment,
      (B t).attachments_subset (routes t).right_attachment⟩
  have hzPairK : z ∈ ({x k, y k} : Set V) := by
    rcases ((routes k).on_cycle_iff_endpoint hzk).mp hzC with h | h
    · rw [h]; simp
    · rw [h]; simp
  rcases hadj with h | h | h | h
  · exact Set.disjoint_left.mp
      (C.disjoint_of_alternates_pairs_on_cycle (hc i).1 (hc i).2 (hc k).1 (hc k).2
        ((hAlt i k hki.symm).2 (Or.inl h))) hzPairI hzPairK
  · exact Set.disjoint_left.mp
      (C.disjoint_of_alternates_pairs_on_cycle (hc i).1 (hc i).2 (hc k).1 (hc k).2
        ((hAlt i k hki.symm).2 (Or.inr h))) hzPairI hzPairK
  · exact Set.disjoint_left.mp
      (C.disjoint_of_alternates_pairs_on_cycle (hc j).1 (hc j).2 (hc k).1 (hc k).2
        ((hAlt j k hkj.symm).2 (Or.inl h))) hzPairJ hzPairK
  · exact Set.disjoint_left.mp
      (C.disjoint_of_alternates_pairs_on_cycle (hc j).1 (hc j).2 (hc k).1 (hc k).2
        ((hAlt j k hkj.symm).2 (Or.inr h))) hzPairJ hzPairK
end GraphFormalization.CycleBridge.Cycle


namespace GraphFormalization.CycleBridge.Cycle.Bridge.Route
universe u
open _root_.SimpleGraph TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} {C : Cycle G}
variable {B D E : C.Bridge} {a z b c d : V}

/-- A third bridge route can meet the interior of a splice only
at its junction, which must be an endpoint of the third route. -/
theorem internal_append_meets_third_only_at_junction
    (P : B.Route a z) (Q : D.Route z b) (R : E.Route c d)
    (hBE : B ≠ E) (hDE : D ≠ E) {w : V}
    (hw : w ∈ internalVertexSet (P.walk.append Q.walk))
    (hR : w ∈ R.walk.support) :
    w = z ∧ (w = c ∨ w = d) := by
  rcases (Walk.mem_support_append_iff P.walk Q.walk).mp hw.1 with hP | hQ
  · obtain ⟨h, hr⟩ := P.common_vertex_is_endpoint R hBE hP hR
    rcases h with h | h
    · exact (hw.2.1 h).elim
    · exact ⟨h, hr⟩
  · obtain ⟨h, hr⟩ := Q.common_vertex_is_endpoint R hDE hQ hR
    rcases h with h | h
    · exact ⟨h, hr⟩
    · exact (hw.2.2 h).elim
end GraphFormalization.CycleBridge.Cycle.Bridge.Route

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- Localize every intersection of a spliced overlap with other
bridge routes. Routes crossing either original pair avoid the
entire interior of the splice. -/
theorem exists_long_overlap_splice_with_crossing_separation
    {n : ℕ} [NeZero n] (hn : 7 ≤ n)
    (B : Fin n ↪ C.Bridge) (x y : Fin n → V)
    (routes : ∀ k, (B k).Route (x k) (y k))
    (hAlt : ∀ a b, a ≠ b →
      (C.Alternates ({x a, y a} : Set V) ({x b, y b} : Set V) ↔
        finRotate n a = b ∨ finRotate n b = a))
    {i j : Fin n} (hij : i ≠ j)
    (his : finRotate n i ≠ j) (hjs : finRotate n j ≠ i)
    (hov : ¬ Disjoint ({x i, y i} : Set V) ({x j, y j} : Set V)) :
    ∃ z a b : V, ∃ p : G.Walk a b,
      ({x i, y i} : Set V) = {z, a} ∧
      ({x j, y j} : Set V) = {z, b} ∧
      p.IsPath ∧ z ∈ internalVertexSet p ∧
      (∀ w, w ∈ internalVertexSet p → w ∈ C.vertices → w = z) ∧
      (∀ k, k ≠ i → k ≠ j → ∀ w,
        w ∈ internalVertexSet p →
        w ∈ (routes k).walk.support →
        w = z ∧ (w = x k ∨ w = y k)) ∧
      (∀ k, k ≠ i → k ≠ j →
        (finRotate n i = k ∨ finRotate n k = i ∨
          finRotate n j = k ∨ finRotate n k = j) →
        Disjoint (internalVertexSet p)
          {w : V | w ∈ (routes k).walk.support}) := by
  classical
  obtain ⟨z, a, b, hzi, hzj, ha, hb, hza, hzb, hab, hi, hj⟩ :=
    C.exists_attachment_normal_form_of_long_overlap
      hn B x y routes hAlt hij his hjs hov
  let P := (B i).route ha hzi hza.symm
  let Q := (B j).route hzj hb hzb
  let p : G.Walk a b := P.walk.append Q.walk
  have hBij : B i ≠ B j := fun h => hij (B.injective h)
  have hp : p.IsPath :=
    P.append_isPath_of_common_endpoint Q hBij hab
  have hz : z ∈ internalVertexSet p :=
    ⟨(Walk.mem_support_append_iff P.walk Q.walk).2
      (Or.inl P.walk.end_mem_support), hza, hzb⟩
  have hlocal (k : Fin n) (hki : k ≠ i) (hkj : k ≠ j)
      {w : V} (hw : w ∈ internalVertexSet p)
      (hwk : w ∈ (routes k).walk.support) :
      w = z ∧ (w = x k ∨ w = y k) := by
    have hBi : B i ≠ B k :=
      fun h => hki (B.injective h.symm)
    have hBj : B j ≠ B k :=
      fun h => hkj (B.injective h.symm)
    exact P.internal_append_meets_third_only_at_junction
      Q (routes k) hBi hBj hw hwk
  have hc (t : Fin n) :
      x t ∈ C.vertices ∧ y t ∈ C.vertices :=
    ⟨(B t).attachments_subset (routes t).left_attachment,
      (B t).attachments_subset (routes t).right_attachment⟩
  have hziPair : z ∈ ({x i, y i} : Set V) := by
    rw [hi]
    simp
  have hzjPair : z ∈ ({x j, y j} : Set V) := by
    rw [hj]
    simp
  refine ⟨z, a, b, p, hi, hj, hp, hz, ?_, ?_, ?_⟩
  · intro w hw hwC
    exact P.internal_cycle_eq_common Q hw hwC
  · intro k hki hkj w hw hwk
    exact hlocal k hki hkj hw hwk
  · intro k hki hkj hadj
    apply Set.disjoint_left.mpr
    intro w hw hwk
    obtain ⟨hwz, hwEnd⟩ := hlocal k hki hkj hw hwk
    subst w
    have hzK : z ∈ ({x k, y k} : Set V) := by
      rcases hwEnd with h | h
      · rw [h]; simp
      · rw [h]; simp
    have hcross :
        C.Alternates ({x i, y i} : Set V) ({x k, y k} : Set V) ∨
        C.Alternates ({x j, y j} : Set V) ({x k, y k} : Set V) := by
      rcases hadj with h | h | h | h
      · exact Or.inl ((hAlt i k hki.symm).2 (Or.inl h))
      · exact Or.inl ((hAlt i k hki.symm).2 (Or.inr h))
      · exact Or.inr ((hAlt j k hkj.symm).2 (Or.inl h))
      · exact Or.inr ((hAlt j k hkj.symm).2 (Or.inr h))
    rcases hcross with h | h
    · have hd := C.disjoint_of_alternates_pairs_on_cycle
        (hc i).1 (hc i).2 (hc k).1 (hc k).2 h
      exact Set.disjoint_left.mp hd hziPair hzK
    · have hd := C.disjoint_of_alternates_pairs_on_cycle
        (hc j).1 (hc j).2 (hc k).1 (hc k).2 h
      exact Set.disjoint_left.mp hd hzjPair hzK
end GraphFormalization.CycleBridge.Cycle


namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- The overlap splice has precisely three cycle vertices. Its full
support meets a neighbour of either original bridge only at the
opposite terminal. A common neighbour avoids the splice entirely. -/
theorem exists_long_overlap_splice_full_separation
    {n : ℕ} [NeZero n] (hn : 7 ≤ n)
    (B : Fin n ↪ C.Bridge) (x y : Fin n → V)
    (routes : ∀ k, (B k).Route (x k) (y k))
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates ({x i, y i} : Set V) ({x j, y j} : Set V) ↔
        finRotate n i = j ∨ finRotate n j = i))
    {i j : Fin n} (hij : i ≠ j)
    (his : finRotate n i ≠ j)
    (hjs : finRotate n j ≠ i)
    (hov : ¬ Disjoint ({x i, y i} : Set V) ({x j, y j} : Set V)) :
    ∃ z a b : V, ∃ p : G.Walk a b,
      ({x i, y i} : Set V) = {z, a} ∧
      ({x j, y j} : Set V) = {z, b} ∧
      a ≠ b ∧ p.IsPath ∧ z ∈ internalVertexSet p ∧
      (∀ w, w ∈ p.support →
        (w ∈ C.vertices ↔ w = a ∨ w = z ∨ w = b)) ∧
      (∀ k, k ≠ i → k ≠ j →
        (finRotate n i = k ∨ finRotate n k = i) →
        ∀ w, w ∈ p.support →
          w ∈ (routes k).walk.support → w = b) ∧
      (∀ k, k ≠ i → k ≠ j →
        (finRotate n j = k ∨ finRotate n k = j) →
        ∀ w, w ∈ p.support →
          w ∈ (routes k).walk.support → w = a) ∧
      (∀ k, k ≠ i → k ≠ j →
        (finRotate n i = k ∨ finRotate n k = i) →
        (finRotate n j = k ∨ finRotate n k = j) →
        Disjoint {w : V | w ∈ p.support}
          {w : V | w ∈ (routes k).walk.support}) := by
  classical
  obtain ⟨z, a, b, p, hi, hj, hp, hz, hcycle, _, hsep⟩ :=
    C.exists_long_overlap_splice_with_crossing_separation
      hn B x y routes hAlt hij his hjs hov
  have hab : a ≠ b := by
    intro h
    apply C.nonconsecutive_endpoint_pair_sets_ne
      hn x y hAlt hij his hjs
    calc
      ({x i, y i} : Set V) = {z, a} := hi
      _ = {z, b} := by rw [h]
      _ = ({x j, y j} : Set V) := hj.symm
  have hc (t : Fin n) :
      x t ∈ C.vertices ∧ y t ∈ C.vertices :=
    ⟨(B t).attachments_subset (routes t).left_attachment,
      (B t).attachments_subset (routes t).right_attachment⟩
  have hpair {t : Fin n} {w : V}
      (hw : w ∈ ({x t, y t} : Set V)) :
      w ∈ C.vertices := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl
    · exact (hc t).1
    · exact (hc t).2
  have havoid {t k : Fin n} (htk : t ≠ k)
      (hadj : finRotate n t = k ∨ finRotate n k = t)
      {w : V} (hwt : w ∈ ({x t, y t} : Set V))
      (hwk : w ∈ (routes k).walk.support) : False := by
    have hwC : w ∈ C.vertices := hpair hwt
    have hwK : w ∈ ({x k, y k} : Set V) := by
      rcases ((routes k).on_cycle_iff_endpoint hwk).mp hwC with h | h
      · rw [h]; simp
      · rw [h]; simp
    have hd := C.disjoint_of_alternates_pairs_on_cycle
      (hc t).1 (hc t).2 (hc k).1 (hc k).2
      ((hAlt t k htk).2 hadj)
    exact Set.disjoint_left.mp hd hwt hwK
  have hEnds (k : Fin n) (hki : k ≠ i) (hkj : k ≠ j)
      (hadj : finRotate n i = k ∨ finRotate n k = i ∨
        finRotate n j = k ∨ finRotate n k = j)
      {w : V} (hw : w ∈ p.support)
      (hwk : w ∈ (routes k).walk.support) :
      w = a ∨ w = b := by
    by_cases hwa : w = a
    · exact Or.inl hwa
    by_cases hwb : w = b
    · exact Or.inr hwb
    have hint : w ∈ internalVertexSet p := ⟨hw, hwa, hwb⟩
    exact (Set.disjoint_left.mp (hsep k hki hkj hadj) hint hwk).elim
  have hmeetI (k : Fin n) (hki : k ≠ i) (hkj : k ≠ j)
      (hadj : finRotate n i = k ∨ finRotate n k = i)
      {w : V} (hw : w ∈ p.support)
      (hwk : w ∈ (routes k).walk.support) : w = b := by
    have hadj' : finRotate n i = k ∨ finRotate n k = i ∨
        finRotate n j = k ∨ finRotate n k = j := by
      rcases hadj with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    rcases hEnds k hki hkj hadj' hw hwk with h | h
    · subst w
      have haPair : a ∈ ({x i, y i} : Set V) := by rw [hi]; simp
      exact (havoid hki.symm hadj haPair hwk).elim
    · exact h
  have hmeetJ (k : Fin n) (hki : k ≠ i) (hkj : k ≠ j)
      (hadj : finRotate n j = k ∨ finRotate n k = j)
      {w : V} (hw : w ∈ p.support)
      (hwk : w ∈ (routes k).walk.support) : w = a := by
    have hadj' : finRotate n i = k ∨ finRotate n k = i ∨
        finRotate n j = k ∨ finRotate n k = j :=
      Or.inr (Or.inr hadj)
    rcases hEnds k hki hkj hadj' hw hwk with h | h
    · exact h
    · subst w
      have hbPair : b ∈ ({x j, y j} : Set V) := by rw [hj]; simp
      exact (havoid hkj.symm hadj hbPair hwk).elim
  have hcycleExact (w : V) (hw : w ∈ p.support) :
      w ∈ C.vertices ↔ w = a ∨ w = z ∨ w = b := by
    constructor
    · intro hwC
      by_cases hwa : w = a
      · exact Or.inl hwa
      by_cases hwb : w = b
      · exact Or.inr (Or.inr hwb)
      have hint : w ∈ internalVertexSet p := ⟨hw, hwa, hwb⟩
      exact Or.inr (Or.inl (hcycle w hint hwC))
    · rintro (rfl | rfl | rfl)
      · apply hpair (t := i)
        rw [hi]; simp
      · apply hpair (t := i)
        rw [hi]; simp
      · apply hpair (t := j)
        rw [hj]; simp
  refine ⟨z, a, b, p, hi, hj, hab, hp, hz,
    hcycleExact, ?_, ?_, ?_⟩
  · intro k hki hkj hadj w hw hwk
    exact hmeetI k hki hkj hadj hw hwk
  · intro k hki hkj hadj w hw hwk
    exact hmeetJ k hki hkj hadj hw hwk
  · intro k hki hkj hadjI hadjJ
    apply Set.disjoint_left.mpr
    intro w hw hwk
    have hwB := hmeetI k hki hkj hadjI hw hwk
    have hwA := hmeetJ k hki hkj hadjJ hw hwk
    exact hab (hwA.symm.trans hwB)
end GraphFormalization.CycleBridge.Cycle


namespace SimpleGraph.Walk
universe u
variable {V : Type u} {G : SimpleGraph V} {a b : V}

/-- The initial vertex of a simple path does not occur in its support tail. -/
private lemma IsPath.start_not_mem_tail_routing {p : G.Walk a b}
    (hp : p.IsPath) : a ∉ p.support.tail := by
  have h := hp.support_nodup
  cases p with
  | nil => simp
  | cons _ _ => exact (List.nodup_cons.mp h).1

/-- Two simple paths meeting only at their endpoints form a cycle,
provided their union has at least three edges. -/
theorem IsPath.isCycle_append_of_endpoint_intersection
    (p : G.Walk a b) (q : G.Walk b a)
    (hp : p.IsPath) (hq : q.IsPath)
    (hmeet : ∀ w, w ∈ p.support → w ∈ q.support → w = a ∨ w = b)
    (hlen : 1 < p.length ∨ 1 < q.length) :
    (p.append q).IsCycle := by
  have hp0 : 0 < p.length := by
    cases p with
    | nil =>
      cases q with
      | nil => simp at hlen
      | cons h r =>
        exact ((List.nodup_cons.mp hq.support_nodup).1
          r.end_mem_support).elim
    | cons h r => simp
  have hq0 : 0 < q.length := by
    cases q with
    | nil =>
      cases p with
      | nil => simp at hlen
      | cons h r =>
        exact ((List.nodup_cons.mp hp.support_nodup).1
          r.end_mem_support).elim
    | cons h r => simp

  have ht : (p.append q).tail.IsPath := by
    cases p with
    | nil => simp at hp0
    | cons h r =>
      obtain ⟨hr, hnot⟩ := (Walk.cons_isPath_iff h r).mp hp
      have hrq : (r.append q).IsPath := by
        apply hr.append_of_common_eq hq
        intro w hwr hwq
        rcases hmeet w (List.mem_cons_of_mem _ hwr) hwq with he | he
        · exact (hnot (he ▸ hwr)).elim
        · exact he
      simp only [Walk.cons_append, Walk.tail_cons]
      exact (Walk.isPath_copy _ _ _).mpr hrq
  have hthree : 3 ≤ (p.append q).length := by
    rw [Walk.length_append]
    omega
  exact (Walk.isCycle_iff_isPath_tail_and_le_length).2 ⟨ht, hthree⟩
end SimpleGraph.Walk

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- Three distinct cycle vertices admit a simple arc from b to a
that avoids the third vertex z. -/
theorem exists_cycle_arc_avoiding_third
    (a z b : V) (ha : a ∈ C.vertices)
    (hz : z ∈ C.vertices) (hb : b ∈ C.vertices)
    (haz : a ≠ z) (hzb : z ≠ b) (hab : a ≠ b) :
    ∃ q : G.Walk b a, q.IsPath ∧
      (∀ w, w ∈ q.support → w ∈ C.vertices) ∧
      z ∉ q.support := by
  classical
  have haR : a ∈ Set.range C.vertexAt := by rw [C.range_vertexAt]; exact ha
  have hzR : z ∈ Set.range C.vertexAt := by rw [C.range_vertexAt]; exact hz
  have hbR : b ∈ Set.range C.vertexAt := by rw [C.range_vertexAt]; exact hb
  obtain ⟨ia, rfl⟩ := haR
  obtain ⟨iz, rfl⟩ := hzR
  obtain ⟨ib, rfl⟩ := hbR
  have haiz : ia ≠ iz := fun h => haz (congrArg C.vertexAt h)
  have hzib : iz ≠ ib := fun h => hzb (congrArg C.vertexAt h)
  have haib : ia ≠ ib := fun h => hab (congrArg C.vertexAt h)
  by_cases hiaib : ia < ib
  · by_cases hmid : ia < iz ∧ iz < ib
    · refine ⟨C.wrapArc ib ia, C.wrapArc_isPath hiaib, ?_, ?_⟩
      · intro w hw
        obtain ⟨k, _, hk⟩ := C.mem_wrapArc_support hw
        exact hk ▸ C.vertexAt_mem k
      · intro hw
        obtain ⟨k, hk, he⟩ := C.mem_wrapArc_support hw
        have hki : k = iz := C.vertexAt.injective he
        rcases hk with hk | hk <;> omega
    · refine ⟨(C.forwardArc ia ib hiaib.le).reverse,
        (C.forwardArc_isPath ia ib hiaib.le).reverse, ?_, ?_⟩
      · intro w hw
        have hw' : w ∈ (C.forwardArc ia ib hiaib.le).support := by
          simpa only [Walk.support_reverse, List.mem_reverse] using hw
        obtain ⟨k, _, _, hk⟩ := C.mem_forwardArc_support hiaib.le hw'
        exact hk ▸ C.vertexAt_mem k
      · intro hw
        have hw' : C.vertexAt iz ∈ (C.forwardArc ia ib hiaib.le).support := by
          simpa only [Walk.support_reverse, List.mem_reverse] using hw
        obtain ⟨k, h1, h2, he⟩ := C.mem_forwardArc_support hiaib.le hw'
        have hki : k = iz := C.vertexAt.injective he
        apply hmid
        constructor <;> omega
  · have hibia : ib < ia := by omega
    by_cases hmid : ib < iz ∧ iz < ia
    · refine ⟨(C.wrapArc ia ib).reverse,
        (C.wrapArc_isPath hibia).reverse, ?_, ?_⟩
      · intro w hw
        have hw' : w ∈ (C.wrapArc ia ib).support := by
          simpa only [Walk.support_reverse, List.mem_reverse] using hw
        obtain ⟨k, _, hk⟩ := C.mem_wrapArc_support hw'
        exact hk ▸ C.vertexAt_mem k
      · intro hw
        have hw' : C.vertexAt iz ∈ (C.wrapArc ia ib).support := by
          simpa only [Walk.support_reverse, List.mem_reverse] using hw
        obtain ⟨k, hk, he⟩ := C.mem_wrapArc_support hw'
        have hki : k = iz := C.vertexAt.injective he
        rcases hk with hk | hk <;> omega
    · refine ⟨C.forwardArc ib ia hibia.le,
        C.forwardArc_isPath ib ia hibia.le, ?_, ?_⟩
      · intro w hw
        obtain ⟨k, _, _, hk⟩ := C.mem_forwardArc_support hibia.le hw
        exact hk ▸ C.vertexAt_mem k
      · intro hw
        obtain ⟨k, h1, h2, he⟩ := C.mem_forwardArc_support hibia.le hw
        have hki : k = iz := C.vertexAt.injective he
        apply hmid
        constructor <;> omega
end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle.Bridge.Route
universe u
open _root_.SimpleGraph TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} {C : Cycle G}
variable {B D : C.Bridge} {a z b : V}

/-- Close two distinct bridge routes sharing z with a cycle arc avoiding z.
The resulting closed walk is a genuine simple cycle. -/
theorem isCycle_append_cycle_arc_of_common_endpoint
    (P : B.Route a z) (Q : D.Route z b)
    (hBD : B ≠ D) (hab : a ≠ b)
    (q : G.Walk b a) (hq : q.IsPath)
    (hqC : ∀ w, w ∈ q.support → w ∈ C.vertices)
    (hzq : z ∉ q.support) :
    ((P.walk.append Q.walk).append q).IsCycle := by
  have hp : (P.walk.append Q.walk).IsPath :=
    P.append_isPath_of_common_endpoint Q hBD hab
  have hPpos : 0 < P.walk.length := by
    simpa only [Walk.not_nil_iff_lt_length] using
      (Walk.not_nil_of_ne P.endpoints_ne)
  have hQpos : 0 < Q.walk.length := by
    simpa only [Walk.not_nil_iff_lt_length] using
      (Walk.not_nil_of_ne Q.endpoints_ne)
  have hlen : 1 < (P.walk.append Q.walk).length := by
    simp only [Walk.length_append]
    omega
  apply Walk.IsPath.isCycle_append_of_endpoint_intersection
    (P.walk.append Q.walk) q hp hq
  · intro w hw hwq
    have hwC := hqC w hwq
    rcases (P.mem_cycle_append_iff Q hw).mp hwC with h | h | h
    · exact Or.inl h
    · exact (hzq (h ▸ hwq)).elim
    · exact Or.inr h
  · exact Or.inl hlen
end GraphFormalization.CycleBridge.Cycle.Bridge.Route

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- A nonconsecutive overlap in a long conflict cycle produces an actual
simple cycle consisting of two bridge routes and an original-cycle arc.
The common attachment belongs to the internal vertices of the splice
but is absent from the chosen closing arc. -/
theorem exists_rerouted_cycle_of_long_overlap
    {n : ℕ} [NeZero n] (hn : 7 ≤ n)
    (B : Fin n ↪ C.Bridge) (x y : Fin n → V)
    (routes : ∀ k, (B k).Route (x k) (y k))
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates ({x i, y i} : Set V) ({x j, y j} : Set V) ↔
        finRotate n i = j ∨ finRotate n j = i))
    {i j : Fin n} (hij : i ≠ j)
    (his : finRotate n i ≠ j) (hjs : finRotate n j ≠ i)
    (hov : ¬ Disjoint ({x i, y i} : Set V) ({x j, y j} : Set V)) :
    ∃ z a b : V, ∃ p : G.Walk a b, ∃ q : G.Walk b a,
      ({x i, y i} : Set V) = {z, a} ∧
      ({x j, y j} : Set V) = {z, b} ∧
      p.IsPath ∧ q.IsPath ∧
      (p.append q).IsCycle ∧
      z ∈ internalVertexSet p ∧ z ∉ q.support ∧
      (∀ w, w ∈ q.support → w ∈ C.vertices) ∧
      (∀ w, w ∈ p.support →
        (w ∈ C.vertices ↔ w = a ∨ w = z ∨ w = b)) := by
  classical
  obtain ⟨z, a, b, hzi, hzj, ha, hb, hza, hzb, hab, hi, hj⟩ :=
    C.exists_attachment_normal_form_of_long_overlap
      hn B x y routes hAlt hij his hjs hov
  have hBD : B i ≠ B j := fun h => hij (B.injective h)
  let P := (B i).route ha hzi hza.symm
  let Q := (B j).route hzj hb hzb
  have haC : a ∈ C.vertices := (B i).attachments_subset ha
  have hzC : z ∈ C.vertices := (B i).attachments_subset hzi
  have hbC : b ∈ C.vertices := (B j).attachments_subset hb
  obtain ⟨q, hq, hqC, hzq⟩ :=
    C.exists_cycle_arc_avoiding_third a z b haC hzC hbC hza.symm hzb hab
  have hp : (P.walk.append Q.walk).IsPath :=
    P.append_isPath_of_common_endpoint Q hBD hab
  have hcyc : ((P.walk.append Q.walk).append q).IsCycle :=
    P.isCycle_append_cycle_arc_of_common_endpoint Q hBD hab q hq hqC hzq
  have hzInt : z ∈ internalVertexSet (P.walk.append Q.walk) :=
    ⟨(Walk.mem_support_append_iff P.walk Q.walk).2
      (Or.inl P.walk.end_mem_support), hza, hzb⟩
  refine ⟨z, a, b, P.walk.append Q.walk, q,
    hi, hj, hp, hq, hcyc, hzInt, hzq, hqC, ?_⟩
  intro w hw
  exact P.mem_cycle_append_iff Q hw
end GraphFormalization.CycleBridge.Cycle

namespace SimpleGraph.Walk
universe u
open GraphFormalization.TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} {a b z : V}

/-- An internal vertex forces a walk to have at least two edges. -/
theorem one_lt_length_of_internalVertexSet {p : G.Walk a b}
    (hz : z ∈ internalVertexSet p) : 1 < p.length := by
  obtain ⟨m, hm, hle⟩ := mem_support_iff_exists_getVert.mp hz.1
  have hm0 : m ≠ 0 := by
    intro h
    apply hz.2.1
    simpa only [h, getVert_zero] using hm.symm
  have hmEnd : m ≠ p.length := by
    intro h
    apply hz.2.2
    simpa only [h, getVert_length] using hm.symm
  omega
end SimpleGraph.Walk

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- Reroute a long overlap while controlling its intersection with the
old cycle and every neighbouring bridge route. -/
theorem exists_rerouted_cycle_with_bridge_contact_control
    {n : ℕ} [NeZero n] (hn : 7 ≤ n)
    (B : Fin n ↪ C.Bridge) (x y : Fin n → V)
    (routes : ∀ k, (B k).Route (x k) (y k))
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates ({x i, y i} : Set V) ({x j, y j} : Set V) ↔
        finRotate n i = j ∨ finRotate n j = i))
    {i j : Fin n} (hij : i ≠ j)
    (his : finRotate n i ≠ j) (hjs : finRotate n j ≠ i)
    (hov : ¬ Disjoint ({x i, y i} : Set V) ({x j, y j} : Set V)) :
    ∃ z a b : V, ∃ p : G.Walk a b, ∃ q : G.Walk b a,
      ({x i, y i} : Set V) = {z, a} ∧
      ({x j, y j} : Set V) = {z, b} ∧
      p.IsPath ∧ q.IsPath ∧ (p.append q).IsCycle ∧
      z ∈ internalVertexSet p ∧ z ∉ q.support ∧
      (∀ w, w ∈ q.support → w ∈ C.vertices) ∧
      (∀ w, w ∈ p.support →
        (w ∈ q.support ↔ w = a ∨ w = b)) ∧
      (∀ w, w ∈ (p.append q).support →
        (w ∈ C.vertices ↔ w ∈ q.support ∨ w = z)) ∧
      (∀ k, k ≠ i → k ≠ j →
        (finRotate n i = k ∨ finRotate n k = i ∨
          finRotate n j = k ∨ finRotate n k = j) →
        ∀ w, w ∈ (p.append q).support →
          w ∈ (routes k).walk.support → w ∈ q.support) ∧
      (∀ k, k ≠ i → k ≠ j →
        (finRotate n i = k ∨ finRotate n k = i) →
        (finRotate n j = k ∨ finRotate n k = j) →
        Disjoint {w : V | w ∈ p.support}
          {w : V | w ∈ (routes k).walk.support}) := by
  classical
  obtain ⟨z, a, b, p, hi, hj, hab, hp, hz, hPC, hmeetI, hmeetJ, hdis⟩ :=
    C.exists_long_overlap_splice_full_separation
      hn B x y routes hAlt hij his hjs hov
  have haC : a ∈ C.vertices :=
    (hPC a p.start_mem_support).2 (Or.inl rfl)
  have hzC : z ∈ C.vertices :=
    (hPC z hz.1).2 (Or.inr (Or.inl rfl))
  have hbC : b ∈ C.vertices :=
    (hPC b p.end_mem_support).2 (Or.inr (Or.inr rfl))
  obtain ⟨q, hq, hqC, hzq⟩ :=
    C.exists_cycle_arc_avoiding_third
      a z b haC hzC hbC hz.2.1.symm hz.2.2 hab
  have hmeet (w : V) (hwp : w ∈ p.support)
      (hwq : w ∈ q.support) : w = a ∨ w = b := by
    rcases (hPC w hwp).1 (hqC w hwq) with h | h | h
    · exact Or.inl h
    · exact (hzq (h ▸ hwq)).elim
    · exact Or.inr h
  have hlen : 1 < p.length :=
    Walk.one_lt_length_of_internalVertexSet hz
  have hcyc : (p.append q).IsCycle :=
    Walk.IsPath.isCycle_append_of_endpoint_intersection
      p q hp hq hmeet (Or.inl hlen)
  refine ⟨z, a, b, p, q, hi, hj, hp, hq, hcyc, hz, hzq, hqC, ?_, ?_, ?_, hdis⟩
  · intro w hwp
    constructor
    · exact hmeet w hwp
    · rintro (rfl | rfl)
      · exact q.end_mem_support
      · exact q.start_mem_support
  · intro w hw
    constructor
    · intro hwC
      rcases (Walk.mem_support_append_iff p q).mp hw with hwp | hwq
      · rcases (hPC w hwp).1 hwC with h | h | h
        · exact Or.inl (h ▸ q.end_mem_support)
        · exact Or.inr h
        · exact Or.inl (h ▸ q.start_mem_support)
      · exact Or.inl hwq
    · rintro (hwq | rfl)
      · exact hqC w hwq
      · exact hzC
  · intro k hki hkj hadj w hw hwk
    rcases (Walk.mem_support_append_iff p q).mp hw with hwp | hwq
    · have hEnd : w = a ∨ w = b := by
        rcases hadj with h | h | h | h
        · exact Or.inr (hmeetI k hki hkj (Or.inl h) w hwp hwk)
        · exact Or.inr (hmeetI k hki hkj (Or.inr h) w hwp hwk)
        · exact Or.inl (hmeetJ k hki hkj (Or.inl h) w hwp hwk)
        · exact Or.inl (hmeetJ k hki hkj (Or.inr h) w hwp hwk)
      rcases hEnd with rfl | rfl
      · exact q.end_mem_support
      · exact q.start_mem_support
    · exact hwq
end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle.Bridge.Route
universe u
open _root_.SimpleGraph TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} {C : Cycle G}
variable {E : C.Bridge} {a b c d : V}

/-- A route disjoint from the inserted splice meets the rerouted
cycle precisely at its endpoints lying on the retained arc. -/
theorem mem_rerouted_cycle_iff_of_disjoint_splice
    (R : E.Route c d) (p : G.Walk a b) (q : G.Walk b a)
    (hqC : ∀ w, w ∈ q.support → w ∈ C.vertices)
    (hdis : Disjoint {w : V | w ∈ p.support}
      {w : V | w ∈ R.walk.support})
    {w : V} (hw : w ∈ R.walk.support) :
    w ∈ (p.append q).support ↔
      w ∈ q.support ∧ (w = c ∨ w = d) := by
  constructor
  · intro h
    rcases (Walk.mem_support_append_iff p q).mp h with hp | hq
    · exact (Set.disjoint_left.mp hdis hp hw).elim
    · exact ⟨hq, (R.on_cycle_iff_endpoint hw).mp (hqC w hq)⟩
  · rintro ⟨hq, _⟩
    exact (Walk.mem_support_append_iff p q).2 (Or.inr hq)

/-- The interior of a surviving route avoids the rerouted cycle. -/
theorem internal_disjoint_rerouted_cycle
    (R : E.Route c d) (p : G.Walk a b) (q : G.Walk b a)
    (hqC : ∀ w, w ∈ q.support → w ∈ C.vertices)
    (hdis : Disjoint {w : V | w ∈ p.support}
      {w : V | w ∈ R.walk.support}) :
    Disjoint (internalVertexSet R.walk)
      {w : V | w ∈ (p.append q).support} := by
  apply Set.disjoint_left.mpr
  intro w hw hcyc
  obtain ⟨_, h⟩ :=
    (R.mem_rerouted_cycle_iff_of_disjoint_splice p q hqC hdis hw.1).mp hcyc
  rcases h with h | h
  · exact hw.2.1 h
  · exact hw.2.2 h
end GraphFormalization.CycleBridge.Cycle.Bridge.Route

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- In a long overlap, every common neighbouring bridge survives
the rerouting without introducing an internal intersection. -/
theorem exists_long_overlap_rerouting_with_surviving_common_neighbours
    {n : ℕ} [NeZero n] (hn : 7 ≤ n)
    (B : Fin n ↪ C.Bridge) (x y : Fin n → V)
    (routes : ∀ k, (B k).Route (x k) (y k))
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates ({x i, y i} : Set V) ({x j, y j} : Set V) ↔
        finRotate n i = j ∨ finRotate n j = i))
    {i j : Fin n} (hij : i ≠ j)
    (his : finRotate n i ≠ j) (hjs : finRotate n j ≠ i)
    (hov : ¬ Disjoint ({x i, y i} : Set V) ({x j, y j} : Set V)) :
    ∃ z a b : V, ∃ p : G.Walk a b, ∃ q : G.Walk b a,
      ({x i, y i} : Set V) = {z, a} ∧
      ({x j, y j} : Set V) = {z, b} ∧
      (p.append q).IsCycle ∧
      z ∈ internalVertexSet p ∧ z ∉ q.support ∧
      (∀ w, w ∈ q.support → w ∈ C.vertices) ∧
      (∀ k, k ≠ i → k ≠ j →
        (finRotate n i = k ∨ finRotate n k = i) →
        (finRotate n j = k ∨ finRotate n k = j) →
        ∀ w, w ∈ (routes k).walk.support →
          (w ∈ (p.append q).support ↔
            w ∈ q.support ∧ (w = x k ∨ w = y k))) ∧
      (∀ k, k ≠ i → k ≠ j →
        (finRotate n i = k ∨ finRotate n k = i) →
        (finRotate n j = k ∨ finRotate n k = j) →
        Disjoint (internalVertexSet (routes k).walk)
          {w : V | w ∈ (p.append q).support}) := by
  classical
  obtain ⟨z, a, b, p, q, hi, hj, _, _, hcyc, hz, hzq,
    hqC, _, _, _, hdis⟩ :=
    C.exists_rerouted_cycle_with_bridge_contact_control
      hn B x y routes hAlt hij his hjs hov
  refine ⟨z, a, b, p, q, hi, hj, hcyc, hz, hzq, hqC, ?_, ?_⟩
  · intro k hki hkj hadjI hadjJ w hw
    exact (routes k).mem_rerouted_cycle_iff_of_disjoint_splice
      p q hqC (hdis k hki hkj hadjI hadjJ) hw
  · intro k hki hkj hadjI hadjJ
    exact (routes k).internal_disjoint_rerouted_cycle
      p q hqC (hdis k hki hkj hadjI hadjJ)

/-- All chordless odd conflict cycles are resolved except the long
nonconsecutive-overlap case. -/
theorem hasTopologicalMinor_or_long_overlap_of_chordless_odd_conflict_cycle
    (D : Cycle C.conflictGraph)
    (hD : D.walk.IsChordless)
    (hodd : D.walk.length % 2 = 1) :
    HasTopologicalMinor G K5 ∨ HasTopologicalMinor G K33 ∨
      ∃ x y : Fin D.walk.length → V,
        ∃ routes : ∀ i, (D.vertexAt i).Route (x i) (y i),
          (∀ i j, i ≠ j →
            (C.Alternates ({x i, y i} : Set V)
              ({x j, y j} : Set V) ↔
                finRotate D.walk.length i = j ∨
                finRotate D.walk.length j = i)) ∧
          (∀ i j, i ≠ j →
            Disjoint (internalVertexSet (routes i).walk)
              (internalVertexSet (routes j).walk)) ∧
          ∃ i j : Fin D.walk.length,
            i ≠ j ∧
            finRotate D.walk.length i ≠ j ∧
            finRotate D.walk.length j ≠ i ∧
            ¬ Disjoint ({x i, y i} : Set V)
              ({x j, y j} : Set V) := by
  rcases C.odd_conflict_cycle_length_cases D hodd with h3 | h5 | hlong
  · rcases C.hasTopologicalMinor_K5_or_K33_of_chordless_conflict_C3
      D hD h3 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rcases C.hasTopologicalMinor_K5_or_K33_of_chordless_conflict_C5
      D hD h5 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rcases C.hasTopologicalMinor_K33_or_nonconsecutive_overlap_of_long_cycle
      D hD hodd hlong with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
end GraphFormalization.CycleBridge.Cycle


namespace GraphFormalization.CycleBridge.Cycle.Bridge.Route
universe u
open _root_.SimpleGraph TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} {C : Cycle G}
variable {E : C.Bridge} {a b c d : V}

/-- Localized contacts with the inserted path imply that the entire
interior of a third bridge route avoids the rerouted cycle. -/
theorem internal_disjoint_of_localized_splice
    (R : E.Route c d) (p : G.Walk a b) (q : G.Walk b a)
    (ha : a ∈ C.vertices) (hb : b ∈ C.vertices)
    (hq : ∀ w, w ∈ q.support → w ∈ C.vertices)
    (hloc : ∀ w, w ∈ internalVertexSet p →
      w ∈ R.walk.support → w ∈ C.vertices) :
    Disjoint (internalVertexSet R.walk)
      {w : V | w ∈ (p.append q).support} := by
  apply Set.disjoint_left.mpr
  intro w hw hcyc
  have hno : w ∉ C.vertices := by
    intro hc
    rcases (R.on_cycle_iff_endpoint hw.1).mp hc with h | h
    · exact hw.2.1 h
    · exact hw.2.2 h
  rcases (Walk.mem_support_append_iff p q).mp hcyc with hp | hq'
  · have hwa : w ≠ a := fun h => hno (h ▸ ha)
    have hwb : w ≠ b := fun h => hno (h ▸ hb)
    exact hno (hloc w ⟨hp, hwa, hwb⟩ hw.1)
  · exact hno (hq w hq')
end GraphFormalization.CycleBridge.Cycle.Bridge.Route

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- Every third selected bridge route survives the rerouting with
its interior disjoint from the new cycle. Its cycle contacts are
exactly its endpoints on the retained arc or at the common vertex. -/
theorem exists_long_overlap_rerouting_all_routes_clean
    {n : ℕ} [NeZero n] (hn : 7 ≤ n)
    (B : Fin n ↪ C.Bridge) (x y : Fin n → V)
    (routes : ∀ k, (B k).Route (x k) (y k))
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates ({x i, y i} : Set V)
        ({x j, y j} : Set V) ↔
          finRotate n i = j ∨ finRotate n j = i))
    {i j : Fin n} (hij : i ≠ j)
    (his : finRotate n i ≠ j) (hjs : finRotate n j ≠ i)
    (hov : ¬ Disjoint ({x i, y i} : Set V)
      ({x j, y j} : Set V)) :
    ∃ z a b : V, ∃ p : G.Walk a b, ∃ q : G.Walk b a,
      ({x i, y i} : Set V) = {z, a} ∧
      ({x j, y j} : Set V) = {z, b} ∧
      p.IsPath ∧ q.IsPath ∧ (p.append q).IsCycle ∧
      z ∈ internalVertexSet p ∧ z ∉ q.support ∧
      (∀ w, w ∈ q.support → w ∈ C.vertices) ∧
      (∀ k, k ≠ i → k ≠ j →
        Disjoint (internalVertexSet (routes k).walk)
          {w : V | w ∈ (p.append q).support}) ∧
      (∀ k, k ≠ i → k ≠ j → ∀ w,
        w ∈ (routes k).walk.support →
        (w ∈ (p.append q).support ↔
          (w ∈ q.support ∨ w = z) ∧
            (w = x k ∨ w = y k))) := by
  classical
  obtain ⟨z, a, b, p, hi, hj, hp, hz, hcycle, hlocal, _⟩ :=
    C.exists_long_overlap_splice_with_crossing_separation
      hn B x y routes hAlt hij his hjs hov
  have hc (k : Fin n) :
      x k ∈ C.vertices ∧ y k ∈ C.vertices :=
    ⟨(B k).attachments_subset (routes k).left_attachment,
      (B k).attachments_subset (routes k).right_attachment⟩
  have hpair (k : Fin n) {w : V}
      (hw : w ∈ ({x k, y k} : Set V)) : w ∈ C.vertices := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl
    · exact (hc k).1
    · exact (hc k).2
  have haC : a ∈ C.vertices := hpair i (by rw [hi]; simp)
  have hzC : z ∈ C.vertices := hpair i (by rw [hi]; simp)
  have hbC : b ∈ C.vertices := hpair j (by rw [hj]; simp)
  have hab : a ≠ b := by
    intro h
    apply C.nonconsecutive_endpoint_pair_sets_ne
      hn x y hAlt hij his hjs
    calc
      ({x i, y i} : Set V) = {z, a} := hi
      _ = {z, b} := by rw [h]
      _ = ({x j, y j} : Set V) := hj.symm
  obtain ⟨q, hq, hqC, hzq⟩ :=
    C.exists_cycle_arc_avoiding_third
      a z b haC hzC hbC hz.2.1.symm hz.2.2 hab
  have hmeet (w : V) (hwp : w ∈ p.support)
      (hwq : w ∈ q.support) : w = a ∨ w = b := by
    by_cases hwa : w = a
    · exact Or.inl hwa
    by_cases hwb : w = b
    · exact Or.inr hwb
    have hwz := hcycle w ⟨hwp, hwa, hwb⟩ (hqC w hwq)
    exact (hzq (hwz ▸ hwq)).elim
  have hcyc : (p.append q).IsCycle :=
    Walk.IsPath.isCycle_append_of_endpoint_intersection
      p q hp hq hmeet
      (Or.inl (Walk.one_lt_length_of_internalVertexSet hz))
  have hall (k : Fin n) (hki : k ≠ i) (hkj : k ≠ j) :
      Disjoint (internalVertexSet (routes k).walk)
        {w : V | w ∈ (p.append q).support} := by
    apply (routes k).internal_disjoint_of_localized_splice
      p q haC hbC hqC
    intro w hwp hwk
    have h := (hlocal k hki hkj w hwp hwk).1
    exact h.symm ▸ hzC
  refine ⟨z, a, b, p, q, hi, hj, hp, hq, hcyc,
    hz, hzq, hqC, hall, ?_⟩
  intro k hki hkj w hwk
  constructor
  · intro hwcyc
    have hwC : w ∈ C.vertices := by
      by_contra hnC
      have hnx : w ≠ x k := fun h => hnC (h ▸ (hc k).1)
      have hny : w ≠ y k := fun h => hnC (h ▸ (hc k).2)
      exact Set.disjoint_left.mp (hall k hki hkj)
        ⟨hwk, hnx, hny⟩ hwcyc
    have hloc : w ∈ q.support ∨ w = z := by
      rcases (Walk.mem_support_append_iff p q).mp hwcyc with hwp | hwq
      · by_cases hwa : w = a
        · exact Or.inl (hwa ▸ q.end_mem_support)
        by_cases hwb : w = b
        · exact Or.inl (hwb ▸ q.start_mem_support)
        exact Or.inr (hcycle w ⟨hwp, hwa, hwb⟩ hwC)
      · exact Or.inl hwq
    exact ⟨hloc, ((routes k).on_cycle_iff_endpoint hwk).mp hwC⟩
  · rintro ⟨hqz, _⟩
    rcases hqz with hwq | hwz
    · exact (Walk.mem_support_append_iff p q).2 (Or.inr hwq)
    · exact (Walk.mem_support_append_iff p q).2
        (Or.inl (hwz.symm ▸ hz.1))
end GraphFormalization.CycleBridge.Cycle


namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)


/-- Encode every selected route by two positions on the original cycle.
Different routes may share endpoints, but their unordered endpoint pairs
are distinct and all crossing relations are preserved. -/
theorem exists_indexed_endpoint_kernel_of_long_cycle
    {n : ℕ} [NeZero n] (hn : 7 ≤ n)
    (B : Fin n ↪ C.Bridge) (x y : Fin n → V)
    (routes : ∀ k, (B k).Route (x k) (y k))
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates ({x i, y i} : Set V)
        ({x j, y j} : Set V) ↔
          finRotate n i = j ∨ finRotate n j = i)) :
    ∃ u v : Fin n → Fin C.walk.length,
      (∀ k, C.vertexAt (u k) = x k ∧ C.vertexAt (v k) = y k) ∧
      (∀ k, u k ≠ v k) ∧
      (∀ i j, i ≠ j →
        ({u i, v i} : Set (Fin C.walk.length)) ≠ {u j, v j}) ∧
      (∀ i j, i ≠ j →
        (endpointCross (u i) (v i) (u j) (v j) ↔
          finRotate n i = j ∨ finRotate n j = i)) := by
  classical
  have hxC (k : Fin n) : x k ∈ C.vertices :=
    (B k).attachments_subset (routes k).left_attachment
  have hyC (k : Fin n) : y k ∈ C.vertices :=
    (B k).attachments_subset (routes k).right_attachment
  have hX (k : Fin n) :
      ∃ t : Fin C.walk.length, C.vertexAt t = x k := by
    have h := hxC k
    rw [← C.range_vertexAt] at h
    exact h
  have hY (k : Fin n) :
      ∃ t : Fin C.walk.length, C.vertexAt t = y k := by
    have h := hyC k
    rw [← C.range_vertexAt] at h
    exact h
  choose u hu using hX
  choose v hv using hY
  have huv (k : Fin n) : u k ≠ v k := by
    intro h
    exact (routes k).endpoints_ne
      ((hu k).symm.trans ((congrArg C.vertexAt h).trans (hv k)))
  have hpair (i j : Fin n) (hij : i ≠ j) :
      ({x i, y i} : Set V) ≠ {x j, y j} := by
    by_cases hadj : finRotate n i = j ∨ finRotate n j = i
    · intro hset
      have hd := C.disjoint_of_alternates_pairs_on_cycle
        (hxC i) (hyC i) (hxC j) (hyC j)
        ((hAlt i j hij).2 hadj)
      have hj : x i ∈ ({x j, y j} : Set V) := by
        rw [← hset]
        simp
      exact Set.disjoint_left.mp hd (by simp) hj
    · exact C.nonconsecutive_endpoint_pair_sets_ne
        hn x y hAlt hij
        (fun h => hadj (Or.inl h))
        (fun h => hadj (Or.inr h))
  have hdistinct (i j : Fin n) (hij : i ≠ j) :
      ({u i, v i} : Set (Fin C.walk.length)) ≠
        {u j, v j} := by
    intro hset
    have hImage := congrArg
      (fun S : Set (Fin C.walk.length) => C.vertexAt '' S) hset
    apply hpair i j hij
    simpa only [Set.image_pair, hu i, hv i, hu j, hv j] using hImage
  have hcross (i j : Fin n) (hij : i ≠ j) :
      endpointCross (u i) (v i) (u j) (v j) ↔
        finRotate n i = j ∨ finRotate n j = i := by
    have hAlt' :
        C.Alternates
          ({C.vertexAt (u i), C.vertexAt (v i)} : Set V)
          ({C.vertexAt (u j), C.vertexAt (v j)} : Set V) ↔
          finRotate n i = j ∨ finRotate n j = i := by
      simpa only [hu i, hv i, hu j, hv j] using hAlt i j hij
    exact (C.alternates_vertexAt_iff_endpointCross
      (u i) (v i) (u j) (v j)
      (huv i) (huv j)).symm.trans hAlt'
  exact ⟨u, v, (fun k => ⟨hu k, hv k⟩),
    huv, hdistinct, hcross⟩



/-- The overlap of nonconsecutive selected bridges becomes an exact
equality of endpoint indices in the finite chord representation. -/
@[deprecated_arg hij _hij (since := "2026-12-07"),
  deprecated_arg his _his (since := "2026-12-07"),
  deprecated_arg hjs _hjs (since := "2026-12-07")]
theorem exists_indexed_nonconsecutive_overlap_kernel
    {n : ℕ} [NeZero n] (hn : 7 ≤ n)
    (B : Fin n ↪ C.Bridge) (x y : Fin n → V)
    (routes : ∀ k, (B k).Route (x k) (y k))
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates ({x i, y i} : Set V)
        ({x j, y j} : Set V) ↔
          finRotate n i = j ∨ finRotate n j = i))
    {i j : Fin n} (_hij : i ≠ j)
    (_his : finRotate n i ≠ j) (_hjs : finRotate n j ≠ i)
    (hov : ¬ Disjoint ({x i, y i} : Set V)
      ({x j, y j} : Set V)) :
    ∃ u v : Fin n → Fin C.walk.length,
      (∀ k, C.vertexAt (u k) = x k ∧ C.vertexAt (v k) = y k) ∧
      (∀ k, u k ≠ v k) ∧
      (∀ k l, k ≠ l →
        ({u k, v k} : Set (Fin C.walk.length)) ≠ {u l, v l}) ∧
      (∀ k l, k ≠ l →
        (endpointCross (u k) (v k) (u l) (v l) ↔
          finRotate n k = l ∨ finRotate n l = k)) ∧
      (u i = u j ∨ u i = v j ∨
        v i = u j ∨ v i = v j) := by
  classical
  obtain ⟨u, v, hpos, hne, hpair, hcross⟩ :=
    C.exists_indexed_endpoint_kernel_of_long_cycle
      hn B x y routes hAlt
  have hxu (k : Fin n) := (hpos k).1
  have hyv (k : Fin n) := (hpos k).2
  have hover :
      u i = u j ∨ u i = v j ∨ v i = u j ∨ v i = v j := by
    rcases exists_common_endpoint_of_not_disjoint_pair hov with
      h | h | h | h
    · exact Or.inl
        (C.vertexAt.injective
          ((hxu i).trans (h.trans (hxu j).symm)))
    · exact Or.inr (Or.inl
        (C.vertexAt.injective
          ((hxu i).trans (h.trans (hyv j).symm))))
    · exact Or.inr (Or.inr (Or.inl
        (C.vertexAt.injective
          ((hyv i).trans (h.trans (hxu j).symm)))))
    · exact Or.inr (Or.inr (Or.inr
        (C.vertexAt.injective
          ((hyv i).trans (h.trans (hyv j).symm)))))
  exact ⟨u, v, hpos, hne, hpair, hcross, hover⟩
end GraphFormalization.CycleBridge.Cycle


namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- Compress a long chord diagram with coincident endpoints to its
distinct endpoint positions. The number of ranks is at most 2n,
every rank is used, and the exact crossing graph is preserved. -/
theorem exists_compressed_endpoint_kernel_of_long_cycle
    {n : ℕ} [NeZero n] (hn : 7 ≤ n)
    (B : Fin n ↪ C.Bridge) (x y : Fin n → V)
    (routes : ∀ k, (B k).Route (x k) (y k))
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates ({x i, y i} : Set V)
        ({x j, y j} : Set V) ↔
          finRotate n i = j ∨ finRotate n j = i)) :
    ∃ m : ℕ, ∃ f : Fin m ↪o Fin C.walk.length,
      ∃ ru rv : Fin n → Fin m,
        m ≤ n + n ∧
        (∀ k, C.vertexAt (f (ru k)) = x k ∧
          C.vertexAt (f (rv k)) = y k) ∧
        (∀ k, ru k ≠ rv k) ∧
        (∀ t : Fin m, ∃ k : Fin n, t = ru k ∨ t = rv k) ∧
        (∀ i j, i ≠ j →
          ({ru i, rv i} : Set (Fin m)) ≠ {ru j, rv j}) ∧
        (∀ i j, i ≠ j →
          (endpointCross (ru i) (rv i) (ru j) (rv j) ↔
            finRotate n i = j ∨ finRotate n j = i)) := by
  classical
  obtain ⟨u, v, hpos, huv, hpair, _⟩ :=
    C.exists_indexed_endpoint_kernel_of_long_cycle
      hn B x y routes hAlt
  let s : Finset (Fin C.walk.length) :=
    Finset.univ.image u ∪ Finset.univ.image v
  let m := s.card
  let f : Fin m ↪o Fin C.walk.length := s.orderEmbOfFin rfl
  let ru : Fin n → Fin m := fun k =>
    (s.orderIsoOfFin rfl).symm ⟨u k, by simp [s]⟩
  let rv : Fin n → Fin m := fun k =>
    (s.orderIsoOfFin rfl).symm ⟨v k, by simp [s]⟩
  have hfu (k : Fin n) : f (ru k) = u k := congrArg Subtype.val
      ((s.orderIsoOfFin rfl).apply_symm_apply
        ⟨u k, by simp [s]⟩)
  have hfv (k : Fin n) : f (rv k) = v k := congrArg Subtype.val
      ((s.orderIsoOfFin rfl).apply_symm_apply
        ⟨v k, by simp [s]⟩)
  have hbound : m ≤ n + n := by
    calc
      m = (Finset.univ.image u ∪ Finset.univ.image v).card := rfl
      _ ≤ (Finset.univ.image u).card +
          (Finset.univ.image v).card :=
        Finset.card_union_le _ _
      _ ≤ n + n := by
        have hu :
            (Finset.univ.image u).card ≤
              (Finset.univ : Finset (Fin n)).card :=
          Finset.card_image_le
        have hv :
            (Finset.univ.image v).card ≤
              (Finset.univ : Finset (Fin n)).card :=
          Finset.card_image_le
        simpa using Nat.add_le_add hu hv
  have hfx (k : Fin n) :
      C.vertexAt (f (ru k)) = x k :=
    (congrArg C.vertexAt (hfu k)).trans (hpos k).1
  have hfy (k : Fin n) :
      C.vertexAt (f (rv k)) = y k :=
    (congrArg C.vertexAt (hfv k)).trans (hpos k).2
  have hne (k : Fin n) : ru k ≠ rv k := by
    intro h
    apply huv k
    calc
      u k = f (ru k) := (hfu k).symm
      _ = f (rv k) := congrArg f h
      _ = v k := hfv k
  have hcover (t : Fin m) :
      ∃ k : Fin n, t = ru k ∨ t = rv k := by
    have ht : f t ∈ s := s.orderEmbOfFin_mem rfl t
    rcases Finset.mem_union.mp ht with ht | ht
    · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp ht
      refine ⟨k, Or.inl ?_⟩
      apply f.injective
      exact hk.symm.trans (hfu k).symm
    · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp ht
      refine ⟨k, Or.inr ?_⟩
      apply f.injective
      exact hk.symm.trans (hfv k).symm
  have hdistinct (i j : Fin n) (hij : i ≠ j) :
      ({ru i, rv i} : Set (Fin m)) ≠ {ru j, rv j} := by
    intro h
    apply hpair i j hij
    have he := congrArg
      (fun T : Set (Fin m) => f '' T) h
    simpa only [Set.image_pair, hfu i, hfv i, hfu j, hfv j] using he
  have hcross (i j : Fin n) (hij : i ≠ j) :
      endpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i := by
    calc
      endpointCross (ru i) (rv i) (ru j) (rv j) ↔
          C.Alternates
            {C.vertexAt (f (ru i)), C.vertexAt (f (rv i))}
            {C.vertexAt (f (ru j)), C.vertexAt (f (rv j))} :=
        (C.alternates_orderEmbedding_iff_endpointCross
          f (ru i) (rv i) (ru j) (rv j) (hne i) (hne j)).symm
      _ ↔ finRotate n i = j ∨ finRotate n j = i := by
        simpa only [hfx i, hfy i, hfx j, hfy j] using
          (hAlt i j hij)
  exact ⟨m, f, ru, rv, hbound,
    (fun k => ⟨hfx k, hfy k⟩), hne, hcover, hdistinct, hcross⟩

/-- Compress the nonconsecutive-overlap branch while preserving the
exact shared-endpoint equality in the reduced finite ranking. -/
@[deprecated_arg hij _hij (since := "2026-12-07"),
  deprecated_arg his _his (since := "2026-12-07"),
  deprecated_arg hjs _hjs (since := "2026-12-07")]
theorem exists_compressed_nonconsecutive_overlap_kernel
    {n : ℕ} [NeZero n] (hn : 7 ≤ n)
    (B : Fin n ↪ C.Bridge) (x y : Fin n → V)
    (routes : ∀ k, (B k).Route (x k) (y k))
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates ({x i, y i} : Set V)
        ({x j, y j} : Set V) ↔
          finRotate n i = j ∨ finRotate n j = i))
    {i j : Fin n} (_hij : i ≠ j)
    (_his : finRotate n i ≠ j)
    (_hjs : finRotate n j ≠ i)
    (hov : ¬ Disjoint ({x i, y i} : Set V)
      ({x j, y j} : Set V)) :
    ∃ m : ℕ, ∃ f : Fin m ↪o Fin C.walk.length,
      ∃ ru rv : Fin n → Fin m,
        m ≤ n + n ∧
        (∀ k, C.vertexAt (f (ru k)) = x k ∧
          C.vertexAt (f (rv k)) = y k) ∧
        (∀ k, ru k ≠ rv k) ∧
        (∀ t : Fin m, ∃ k : Fin n, t = ru k ∨ t = rv k) ∧
        (∀ k l, k ≠ l →
          ({ru k, rv k} : Set (Fin m)) ≠ {ru l, rv l}) ∧
        (∀ k l, k ≠ l →
          (endpointCross (ru k) (rv k) (ru l) (rv l) ↔
            finRotate n k = l ∨ finRotate n l = k)) ∧
        (ru i = ru j ∨ ru i = rv j ∨
          rv i = ru j ∨ rv i = rv j) := by
  classical
  obtain ⟨m, f, ru, rv, hm, hpos, hne, hcover, hpair, hcross⟩ :=
    C.exists_compressed_endpoint_kernel_of_long_cycle
      hn B x y routes hAlt
  have hfx (k : Fin n) := (hpos k).1
  have hfy (k : Fin n) := (hpos k).2
  have heq {a b : Fin m}
      (h : C.vertexAt (f a) = C.vertexAt (f b)) : a = b :=
    f.injective (C.vertexAt.injective h)
  have hover :
      ru i = ru j ∨ ru i = rv j ∨
        rv i = ru j ∨ rv i = rv j := by
    rcases exists_common_endpoint_of_not_disjoint_pair hov with
      h | h | h | h
    · exact Or.inl (heq ((hfx i).trans (h.trans (hfx j).symm)))
    · exact Or.inr (Or.inl
        (heq ((hfx i).trans (h.trans (hfy j).symm))))
    · exact Or.inr (Or.inr (Or.inl
        (heq ((hfy i).trans (h.trans (hfx j).symm)))))
    · exact Or.inr (Or.inr (Or.inr
        (heq ((hfy i).trans (h.trans (hfy j).symm)))))
  exact ⟨m, f, ru, rv, hm, hpos, hne,
    hcover, hpair, hcross, hover⟩
end GraphFormalization.CycleBridge.Cycle


namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- A cycle with n chords on m distinct cyclic vertices.
Different chords may share vertices, but never their interiors. -/
private def overlapChordGraph {n m : ℕ} [NeZero m]
    (ru rv : Fin n → Fin m) : SimpleGraph (Fin m) where
  Adj a b := a ≠ b ∧
    (finRotate m a = b ∨ finRotate m b = a ∨
      ∃ i : Fin n, (a = ru i ∧ b = rv i) ∨
        (a = rv i ∧ b = ru i))
  symm := by
    intro a b h
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with h | h | ⟨i, h | h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨i, Or.inr ⟨h.2, h.1⟩⟩)
    · exact Or.inr (Or.inr ⟨i, Or.inl ⟨h.2, h.1⟩⟩)
  loopless := ⟨by intro a h; exact h.1 rfl⟩

private theorem overlapChordGraph_boundary_adj
    {n m : ℕ} [NeZero m] (hm : 2 ≤ m)
    (ru rv : Fin n → Fin m) (a : Fin m) :
    (overlapChordGraph ru rv).Adj a (finRotate m a) :=
      ⟨(finRotate_ne_self_of_two_le hm a).symm, Or.inl rfl⟩

protected theorem overlapChordGraph_chord_adj
    {n m : ℕ} [NeZero m] (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i) (i : Fin n) :
    (overlapChordGraph ru rv).Adj (ru i) (rv i) :=
  ⟨hne i, Or.inr (Or.inr ⟨i, Or.inl ⟨rfl, rfl⟩⟩)⟩

/-- Two routes in distinct bridges intersect exactly at their common
recorded endpoints, even when endpoints of different routes coincide. -/
theorem route_support_intersection_iff_ranked_common
    {n m : ℕ} (B : Fin n ↪ C.Bridge)
    (x y : Fin n → V)
    (routes : ∀ k, (B k).Route (x k) (y k))
    (f : Fin m ↪o Fin C.walk.length)
    (ru rv : Fin n → Fin m)
    (hpos : ∀ k, C.vertexAt (f (ru k)) = x k ∧
      C.vertexAt (f (rv k)) = y k)
    {i j : Fin n} (hij : i ≠ j) (w : V) :
    (w ∈ (routes i).walk.support ∧
      w ∈ (routes j).walk.support) ↔
      ∃ t : Fin m, w = C.vertexAt (f t) ∧
        (t = ru i ∨ t = rv i) ∧
        (t = ru j ∨ t = rv j) := by
  classical
  have hinj : Function.Injective
      (fun t : Fin m => C.vertexAt (f t)) := by
    intro a b h
    exact f.injective (C.vertexAt.injective h)
  have hencode (k : Fin n) (hk : w = x k ∨ w = y k) :
      ∃ t : Fin m, w = C.vertexAt (f t) ∧
        (t = ru k ∨ t = rv k) := by
    rcases hk with h | h
    · exact ⟨ru k, h.trans (hpos k).1.symm, Or.inl rfl⟩
    · exact ⟨rv k, h.trans (hpos k).2.symm, Or.inr rfl⟩
  have hmem (k : Fin n) (t : Fin m)
      (ht : t = ru k ∨ t = rv k) :
      C.vertexAt (f t) ∈ (routes k).walk.support := by
    rcases ht with h | h
    · rw [h, (hpos k).1]
      exact (routes k).walk.start_mem_support
    · rw [h, (hpos k).2]
      exact (routes k).walk.end_mem_support
  constructor
  · rintro ⟨hwi, hwj⟩
    obtain ⟨hi, hj⟩ :=
      (routes i).common_vertex_is_endpoint
        (routes j) (B.injective.ne hij) hwi hwj
    obtain ⟨ti, hti, hti'⟩ := hencode i hi
    obtain ⟨tj, htj, htj'⟩ := hencode j hj
    have he : ti = tj :=
      hinj (hti.symm.trans htj)
    refine ⟨ti, hti, hti', ?_⟩
    rcases htj' with h | h
    · exact Or.inl (he.trans h)
    · exact Or.inr (he.trans h)
  · rintro ⟨t, rfl, hti, htj⟩
    exact ⟨hmem i t hti, hmem j t htj⟩

/-- The finite chord endpoint pairs share a rank if and only if the
corresponding actual bridge routes share a vertex. -/
theorem routes_meet_iff_compressed_endpoints_overlap
    {n m : ℕ} (B : Fin n ↪ C.Bridge)
    (x y : Fin n → V)
    (routes : ∀ k, (B k).Route (x k) (y k))
    (f : Fin m ↪o Fin C.walk.length)
    (ru rv : Fin n → Fin m)
    (hpos : ∀ k, C.vertexAt (f (ru k)) = x k ∧
      C.vertexAt (f (rv k)) = y k)
    {i j : Fin n} (hij : i ≠ j) :
    (∃ w, w ∈ (routes i).walk.support ∧
      w ∈ (routes j).walk.support) ↔
      ru i = ru j ∨ ru i = rv j ∨
        rv i = ru j ∨ rv i = rv j := by
  have hmeet (w : V) :=
    C.route_support_intersection_iff_ranked_common
      B x y routes f ru rv hpos hij w
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨t, _, hi, hj⟩ := (hmeet w).mp hw
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · exact Or.inl (hi.symm.trans hj)
    · exact Or.inr (Or.inl (hi.symm.trans hj))
    · exact Or.inr (Or.inr (Or.inl (hi.symm.trans hj)))
    · exact Or.inr (Or.inr (Or.inr (hi.symm.trans hj)))
  · intro h
    rcases h with h | h | h | h
    · refine ⟨C.vertexAt (f (ru i)), (hmeet _).mpr ?_⟩
      exact ⟨ru i, rfl, Or.inl rfl, Or.inl h⟩
    · refine ⟨C.vertexAt (f (ru i)), (hmeet _).mpr ?_⟩
      exact ⟨ru i, rfl, Or.inl rfl, Or.inr h⟩
    · refine ⟨C.vertexAt (f (rv i)), (hmeet _).mpr ?_⟩
      exact ⟨rv i, rfl, Or.inr rfl, Or.inl h⟩
    · refine ⟨C.vertexAt (f (rv i)), (hmeet _).mpr ?_⟩
      exact ⟨rv i, rfl, Or.inr rfl, Or.inr h⟩

/-- Every long exact conflict cycle admits a compressed finite chord
system whose vertex incidences agree exactly with actual route contacts. -/
theorem exists_compressed_kernel_with_exact_route_contacts
    {n : ℕ} [NeZero n] (hn : 7 ≤ n)
    (B : Fin n ↪ C.Bridge) (x y : Fin n → V)
    (routes : ∀ k, (B k).Route (x k) (y k))
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates ({x i, y i} : Set V)
        ({x j, y j} : Set V) ↔
          finRotate n i = j ∨ finRotate n j = i)) :
    ∃ m : ℕ, ∃ f : Fin m ↪o Fin C.walk.length,
      ∃ ru rv : Fin n → Fin m,
        m ≤ n + n ∧
        (∀ k, C.vertexAt (f (ru k)) = x k ∧
          C.vertexAt (f (rv k)) = y k) ∧
        (∀ k, ru k ≠ rv k) ∧
        (∀ t : Fin m, ∃ k, t = ru k ∨ t = rv k) ∧
        (∀ i j, i ≠ j →
          ({ru i, rv i} : Set (Fin m)) ≠ {ru j, rv j}) ∧
        (∀ i j, i ≠ j →
          (endpointCross (ru i) (rv i) (ru j) (rv j) ↔
            finRotate n i = j ∨ finRotate n j = i)) ∧
        (∀ i j, i ≠ j →
          ((∃ w, w ∈ (routes i).walk.support ∧
            w ∈ (routes j).walk.support) ↔
              (ru i = ru j ∨ ru i = rv j ∨
                rv i = ru j ∨ rv i = rv j))) := by
  classical
  obtain ⟨m, f, ru, rv, hm, hpos, hne, hcover, hpair, hcross⟩ :=
    C.exists_compressed_endpoint_kernel_of_long_cycle
      hn B x y routes hAlt
  refine ⟨m, f, ru, rv, hm, hpos, hne, hcover,
    hpair, hcross, ?_⟩
  intro i j hij
  exact C.routes_meet_iff_compressed_endpoints_overlap
    B x y routes f ru rv hpos hij
end GraphFormalization.CycleBridge.Cycle


namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- The region occupied by the interior of a boundary arc or a chord. -/
private def overlapChordRegion {n m : ℕ} [NeZero m]
    (f : Fin m ↪o Fin C.walk.length) (B : Fin n ↪ C.Bridge) :
    Fin m ⊕ Fin n → Set V
  | .inl i => {z | ∃ t, C.Gap f i t ∧ C.vertexAt t = z}
  | .inr i => (B i).interior

private def overlapChordKindEdge {n m : ℕ} [NeZero m]
    (ru rv : Fin n → Fin m) : Fin m ⊕ Fin n → Sym2 (Fin m)
  | .inl i => s(i, finRotate m i)
  | .inr i => s(ru i, rv i)

private structure OverlapChordRealization
    {n m : ℕ} [NeZero m]
    (f : Fin m ↪o Fin C.walk.length) (B : Fin n ↪ C.Bridge)
    (ru rv : Fin n → Fin m)
    (k : OrderedChordEdgeKey (overlapChordGraph ru rv)) where
  kind : Fin m ⊕ Fin n
  walk : G.Walk (C.vertexAt (f k.1.1)) (C.vertexAt (f k.1.2))
  isPath : walk.IsPath
  internal : ∀ {z}, z ∈ internalVertexSet walk →
    z ∈ C.overlapChordRegion f B kind
  edge_eq : s(k.1.1, k.1.2) =
    overlapChordKindEdge ru rv kind


/-- Realize each undirected edge by a cycle arc or a selected bridge route. -/
private theorem exists_overlapChordRealization
    {n m : ℕ} [NeZero m] (hm : 2 ≤ m)
    (B : Fin n ↪ C.Bridge) (x y : Fin n → V)
    (routes : ∀ i, (B i).Route (x i) (y i))
    (f : Fin m ↪o Fin C.walk.length)
    (ru rv : Fin n → Fin m)
    (hpos : ∀ i, C.vertexAt (f (ru i)) = x i ∧
      C.vertexAt (f (rv i)) = y i)
    (k : OrderedChordEdgeKey (overlapChordGraph ru rv)) :
    Nonempty (C.OverlapChordRealization f B ru rv k) := by
  classical
  let a := k.1.1
  let b := k.1.2
  have hab := k.2.2
  change a ≠ b ∧ (finRotate m a = b ∨
    finRotate m b = a ∨
    ∃ i, (a = ru i ∧ b = rv i) ∨
      (a = rv i ∧ b = ru i)) at hab
  rcases hab.2 with h | h | ⟨i, h | h⟩
  · have hgap := C.exists_cyclicGapArc hm f a
    rw [h] at hgap
    obtain ⟨p, hp, hi⟩ := hgap
    exact ⟨{
      kind := .inl a
      walk := p
      isPath := hp
      internal := by
        intro z hz
        exact hi hz
      edge_eq := by
        simp [overlapChordKindEdge, a, b, h]
    }⟩
  · have hgap := C.exists_cyclicGapArc hm f b
    rw [h] at hgap
    obtain ⟨p, hp, hi⟩ := hgap
    exact ⟨{
      kind := .inl b
      walk := p.reverse
      isPath := hp.reverse
      internal := by
        intro z hz
        rw [internalVertexSet_reverse] at hz
        exact hi hz
      edge_eq := by
        simp [overlapChordKindEdge, a, b, h, Sym2.eq_swap]
    }⟩
  · have ha : C.vertexAt (f a) = x i := by
      simpa [a, h.1] using (hpos i).1
    have hb : C.vertexAt (f b) = y i := by
      simpa [b, h.2] using (hpos i).2
    let p : G.Walk (C.vertexAt (f a)) (C.vertexAt (f b)) :=
      (routes i).walk.copy ha.symm hb.symm
    have hp : p.IsPath :=
      (Walk.isPath_copy (routes i).walk _ _).mpr (routes i).isPath
    have hs : p.support = (routes i).walk.support :=
      Walk.support_copy (routes i).walk ha.symm hb.symm
    exact ⟨{
      kind := .inr i
      walk := p
      isPath := hp
      internal := by
        intro z hz
        change z ∈ (B i).interior
        have hzS : z ∈ (routes i).walk.support := by
          rw [← hs]
          exact hz.1
        apply (routes i).internal_mem z hzS
        · intro hzx
          exact hz.2.1 (hzx.trans ha.symm)
        · intro hzy
          exact hz.2.2 (hzy.trans hb.symm)
      edge_eq := by
        simp [overlapChordKindEdge, a, b, h.1, h.2]
    }⟩
  · have ha : C.vertexAt (f a) = y i := by
      simpa [a, h.1] using (hpos i).2
    have hb : C.vertexAt (f b) = x i := by
      simpa [b, h.2] using (hpos i).1
    let p₀ : G.Walk (C.vertexAt (f b)) (C.vertexAt (f a)) :=
      (routes i).walk.copy hb.symm ha.symm
    have hp₀ : p₀.IsPath :=
      (Walk.isPath_copy (routes i).walk _ _).mpr (routes i).isPath
    have hs : p₀.support = (routes i).walk.support :=
      Walk.support_copy (routes i).walk hb.symm ha.symm
    exact ⟨{
      kind := .inr i
      walk := p₀.reverse
      isPath := hp₀.reverse
      internal := by
        intro z hz
        change z ∈ (B i).interior
        change z ∈ internalVertexSet p₀.reverse at hz
        rw [internalVertexSet_reverse] at hz
        have hzS : z ∈ (routes i).walk.support := by
          rw [← hs]
          exact hz.1
        apply (routes i).internal_mem z hzS
        · intro hzx
          exact hz.2.1 (hzx.trans hb.symm)
        · intro hzy
          exact hz.2.2 (hzy.trans ha.symm)
      edge_eq := by
        simp [overlapChordKindEdge, a, b, h.1, h.2, Sym2.eq_swap]
    }⟩



/-- The compressed cycle-and-chord graph occurs as a topological minor
even when distinct chords share attachment vertices. -/
private theorem overlapChordGraph_topologicalMinor
    {n m : ℕ} [NeZero m] (hm : 2 ≤ m)
    (B : Fin n ↪ C.Bridge) (x y : Fin n → V)
    (routes : ∀ i, (B i).Route (x i) (y i))
    (f : Fin m ↪o Fin C.walk.length)
    (ru rv : Fin n → Fin m)
    (hpos : ∀ i, C.vertexAt (f (ru i)) = x i ∧
      C.vertexAt (f (rv i)) = y i) :
    HasTopologicalMinor G (overlapChordGraph ru rv) := by
  classical
  let H := overlapChordGraph ru rv
  let R (k : OrderedChordEdgeKey H) :
      C.OverlapChordRealization f B ru rv k :=
    Classical.choice (C.exists_overlapChordRealization
      hm B x y routes f ru rv hpos k)
  let K (d : H.Dart) : Fin m ⊕ Fin n :=
    (R (orderedChordDartKey d)).kind
  let P (d : H.Dart) :
      G.Walk (C.vertexAt (f d.fst)) (C.vertexAt (f d.snd)) := by
    by_cases h : d.fst < d.snd
    · exact (R ⟨(d.fst, d.snd), ⟨h, d.adj⟩⟩).walk
    · have hg : d.snd < d.fst :=
        lt_of_le_of_ne (le_of_not_gt h) d.fst_ne_snd.symm
      exact (R ⟨(d.snd, d.fst), ⟨hg, d.adj.symm⟩⟩).walk.reverse
  have hPpos (d : H.Dart) (h : d.fst < d.snd) :
      P d = (R ⟨(d.fst, d.snd), ⟨h, d.adj⟩⟩).walk := by
    unfold P
    split
    · rfl
    · rename_i hn
      exact (hn h).elim
  have hPneg (d : H.Dart) (h : ¬ d.fst < d.snd) :
      P d = (R ⟨(d.snd, d.fst),
        ⟨lt_of_le_of_ne (le_of_not_gt h) d.fst_ne_snd.symm,
          d.adj.symm⟩⟩).walk.reverse := by
    unfold P
    split
    · rename_i hp
      exact (h hp).elim
    · rfl

  have hKpos (d : H.Dart) (h : d.fst < d.snd) :
      K d = (R ⟨(d.fst, d.snd), ⟨h, d.adj⟩⟩).kind := by
    change (R (orderedChordDartKey d)).kind = _
    have hk : orderedChordDartKey d =
        (⟨(d.fst, d.snd), ⟨h, d.adj⟩⟩ : OrderedChordEdgeKey H) := by
      apply Subtype.ext
      simp [orderedChordDartKey, h]
    exact congrArg (fun k : OrderedChordEdgeKey H => (R k).kind) hk
  have hKneg (d : H.Dart) (h : ¬ d.fst < d.snd) :
      K d = (R ⟨(d.snd, d.fst),
        ⟨lt_of_le_of_ne (le_of_not_gt h) d.fst_ne_snd.symm,
          d.adj.symm⟩⟩).kind := by
    change (R (orderedChordDartKey d)).kind = _
    have hk : orderedChordDartKey d =
        (⟨(d.snd, d.fst),
          ⟨lt_of_le_of_ne (le_of_not_gt h) d.fst_ne_snd.symm,
            d.adj.symm⟩⟩ : OrderedChordEdgeKey H) := by
      apply Subtype.ext
      simp [orderedChordDartKey, h]
    exact congrArg (fun k : OrderedChordEdgeKey H => (R k).kind) hk

  have hpath (d : H.Dart) : (P d).IsPath := by
    by_cases h : d.fst < d.snd
    · rw [hPpos d h]
      exact (R ⟨(d.fst, d.snd), ⟨h, d.adj⟩⟩).isPath
    · rw [hPneg d h]
      exact (R ⟨(d.snd, d.fst),
        ⟨lt_of_le_of_ne (le_of_not_gt h) d.fst_ne_snd.symm,
          d.adj.symm⟩⟩).isPath.reverse
  have hreverse (d : H.Dart) :
      P d.symm = (P d).reverse := by
    by_cases h : d.fst < d.snd
    · have hs : ¬ d.symm.fst < d.symm.snd :=
        not_lt_of_ge h.le
      rw [hPneg d.symm hs, hPpos d h]
      rfl
    · have hg : d.snd < d.fst :=
        lt_of_le_of_ne (le_of_not_gt h) d.fst_ne_snd.symm
      have hs : d.symm.fst < d.symm.snd := hg
      rw [hPpos d.symm hs, hPneg d h]
      exact (Walk.reverse_reverse _).symm
  have hregion (d : H.Dart) {z : V}
      (hz : z ∈ internalVertexSet (P d)) :
      z ∈ C.overlapChordRegion f B (K d) := by
    by_cases h : d.fst < d.snd
    · let k : OrderedChordEdgeKey H :=
        ⟨(d.fst, d.snd), ⟨h, d.adj⟩⟩
      have hzR : z ∈ internalVertexSet (R k).walk := by
        rw [hPpos d h] at hz
        exact hz
      rw [hKpos d h]
      exact (R k).internal hzR
    · have hg : d.snd < d.fst :=
        lt_of_le_of_ne (le_of_not_gt h) d.fst_ne_snd.symm
      let k : OrderedChordEdgeKey H :=
        ⟨(d.snd, d.fst), ⟨hg, d.adj.symm⟩⟩
      have hzR : z ∈ internalVertexSet (R k).walk := by
        rw [hPneg d h] at hz
        rw [internalVertexSet_reverse] at hz
        exact hz
      rw [hKneg d h]
      exact (R k).internal hzR
  have hedge (d : H.Dart) :
      d.edge = overlapChordKindEdge ru rv (K d) := by
    calc
      d.edge =
          s((orderedChordDartKey d).1.1,
            (orderedChordDartKey d).1.2) :=
        (orderedChordDartKey_edge d).symm
      _ = overlapChordKindEdge ru rv (K d) :=
        (R (orderedChordDartKey d)).edge_eq
  have hbranch (d : H.Dart) {z : V}
      (hz : z ∈ internalVertexSet (P d)) :
      z ∉ Set.range (f.toEmbedding.trans C.vertexAt) := by
    have hr := hregion d hz
    rintro ⟨j, hj⟩
    cases hk : K d with
    | inl s =>
      rw [hk] at hr
      change ∃ t : Fin C.walk.length,
        C.Gap f s t ∧ C.vertexAt t = z at hr
      obtain ⟨t, ht, htz⟩ := hr
      apply C.gap_avoids_marked f s j ht
      apply C.vertexAt.injective
      exact htz.trans hj.symm
    | inr i =>
      rw [hk] at hr
      change z ∈ (B i).interior at hr
      apply (B i).interior_not_on_cycle hr
      rw [← hj]
      exact C.vertexAt_mem (f j)
  have hdisj (d e : H.Dart) (hde : d.edge ≠ e.edge) :
      Disjoint (internalVertexSet (P d))
        (internalVertexSet (P e)) := by
    apply Set.disjoint_left.mpr
    intro z hzd hze
    have hd := hregion d hzd
    have he := hregion e hze
    have hne : K d ≠ K e := by
      intro hk
      apply hde
      calc
        d.edge = overlapChordKindEdge ru rv (K d) := hedge d
        _ = overlapChordKindEdge ru rv (K e) :=
          congrArg (overlapChordKindEdge ru rv) hk
        _ = e.edge := (hedge e).symm
    cases hkd : K d with
    | inl s =>
      rw [hkd] at hd
      change ∃ q : Fin C.walk.length,
        C.Gap f s q ∧ C.vertexAt q = z at hd
      cases hke : K e with
      | inl t =>
        rw [hke] at he
        change ∃ q : Fin C.walk.length,
          C.Gap f t q ∧ C.vertexAt q = z at he
        have hst : s ≠ t := by
          intro h
          subst t
          exact hne (hkd.trans hke.symm)
        obtain ⟨q, hq, hqz⟩ := hd
        obtain ⟨r, hr, hrz⟩ := he
        have hqr : q = r :=
          C.vertexAt.injective (hqz.trans hrz.symm)
        subst r
        exact C.gap_disjoint f hst hq hr
      | inr j =>
        rw [hke] at he
        change z ∈ (B j).interior at he
        obtain ⟨q, _, hqz⟩ := hd
        exact (B j).interior_not_on_cycle he
          (hqz ▸ C.vertexAt_mem q)
    | inr i =>
      rw [hkd] at hd
      change z ∈ (B i).interior at hd
      cases hke : K e with
      | inl t =>
        rw [hke] at he
        change ∃ q : Fin C.walk.length,
          C.Gap f t q ∧ C.vertexAt q = z at he
        obtain ⟨q, _, hqz⟩ := he
        exact (B i).interior_not_on_cycle hd
          (hqz ▸ C.vertexAt_mem q)
      | inr j =>
        rw [hke] at he
        change z ∈ (B j).interior at he
        have hij : i ≠ j := by
          intro h
          subst j
          exact hne (hkd.trans hke.symm)
        exact Set.disjoint_left.mp
          (Bridge.interiors_disjoint
            (fun h => hij (B.injective h))) hd he
  exact ⟨{
    branch := f.toEmbedding.trans C.vertexAt
    path := P
    path_isPath := hpath
    path_reverse := hreverse
    branch_avoids_internal := by
      intro d z hz
      exact hbranch d hz
    internally_disjoint := by
      intro d e hde
      exact hdisj d e hde
  }⟩




/-- A long conflict cycle yields a bounded finite chord graph realized
as a topological minor of the original host graph. -/
theorem exists_compressed_overlapChordGraph_topologicalMinor
    {n : ℕ} [NeZero n] (hn : 7 ≤ n)
    (B : Fin n ↪ C.Bridge) (x y : Fin n → V)
    (routes : ∀ k, (B k).Route (x k) (y k))
    (hAlt : ∀ i j, i ≠ j →
      (C.Alternates ({x i, y i} : Set V)
        ({x j, y j} : Set V) ↔
          finRotate n i = j ∨ finRotate n j = i)) :
    ∃ m : ℕ, ∃ hm0 : NeZero m,
      letI : NeZero m := hm0
      ∃ f : Fin m ↪o Fin C.walk.length,
        ∃ ru rv : Fin n → Fin m,
          2 ≤ m ∧ m ≤ n + n ∧
          (∀ k, C.vertexAt (f (ru k)) = x k ∧
            C.vertexAt (f (rv k)) = y k) ∧
          (∀ k, ru k ≠ rv k) ∧
          (∀ t : Fin m, ∃ k : Fin n,
            t = ru k ∨ t = rv k) ∧
          (∀ i j, i ≠ j →
            (endpointCross (ru i) (rv i) (ru j) (rv j) ↔
              finRotate n i = j ∨ finRotate n j = i)) ∧
          HasTopologicalMinor G (overlapChordGraph ru rv) := by
  classical
  obtain ⟨m, f, ru, rv, hm, hpos, hne, hcover, _, hcross⟩ :=
    C.exists_compressed_endpoint_kernel_of_long_cycle
      hn B x y routes hAlt
  have hm2 : 2 ≤ m := by
    by_contra h
    have hle : m ≤ 1 := by omega
    apply hne (0 : Fin n)
    apply Fin.ext
    have ha := (ru (0 : Fin n)).isLt
    have hb := (rv (0 : Fin n)).isLt
    omega
  letI : NeZero m := ⟨by omega⟩
  exact ⟨m, inferInstance, f, ru, rv, hm2, hm,
    hpos, hne, hcover, hcross,
    C.overlapChordGraph_topologicalMinor
      hm2 B x y routes f ru rv hpos⟩


end GraphFormalization.CycleBridge.Cycle


namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- A finite chord obstruction suffices to handle every chordless odd conflict cycle. -/
theorem odd_chordless_conflict_cycle_obstruction_of_finite
    (finite_obstruction :
      ∀ (n m : ℕ) [NeZero n] [NeZero m],
        7 ≤ n → n % 2 = 1 → 2 ≤ m →
        (ru rv : Fin n → Fin m) →
        (∀ i, ru i ≠ rv i) →
        (∀ t : Fin m, ∃ k : Fin n, t = ru k ∨ t = rv k) →
        (∀ i j, i ≠ j →
          (endpointCross (ru i) (rv i) (ru j) (rv j) ↔
            finRotate n i = j ∨ finRotate n j = i)) →
        (HasTopologicalMinor (overlapChordGraph ru rv) K5 ∨
          HasTopologicalMinor (overlapChordGraph ru rv) K33))
    (D : Cycle C.conflictGraph)
    (hD : D.walk.IsChordless)
    (hodd : D.walk.length % 2 = 1) :
    HasTopologicalMinor G K5 ∨ HasTopologicalMinor G K33 := by
  classical
  rcases C.odd_conflict_cycle_length_cases D hodd with h3 | h5 | hlong
  · exact C.hasTopologicalMinor_K5_or_K33_of_chordless_conflict_C3 D hD h3
  · exact C.hasTopologicalMinor_K5_or_K33_of_chordless_conflict_C5 D hD h5
  · letI : NeZero D.walk.length := ⟨by omega⟩
    obtain ⟨x, y, routes, hAlt, _⟩ :=
      C.exists_routes_of_isChordless_conflict_cycle D hD (by omega)
    obtain ⟨m, hm0, f, ru, rv, hm2, _, _, hne, hcover, hcross, hGH⟩ :=
      C.exists_compressed_overlapChordGraph_topologicalMinor
        hlong D.vertexAt x y routes hAlt
    letI : NeZero m := hm0
    rcases finite_obstruction D.walk.length m
      hlong hodd hm2 ru rv hne hcover hcross with hHK | hHK
    · exact Or.inl (hGH.trans hHK)
    · exact Or.inr (hGH.trans hHK)
end GraphFormalization.CycleBridge.Cycle


namespace GraphFormalization.CycleBridge.Cycle
open _root_.SimpleGraph TopologicalMinor

/-- A compressed odd chord system with pairwise distinct endpoints
contains a subdivision of K33. -/
private theorem overlapChordGraph_K33_of_separated
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (hodd : n % 2 = 1)
    (ru rv : Fin n → Fin m)
    (hcover : ∀ t : Fin m, ∃ i : Fin n,
      t = ru i ∨ t = rv i)
    (hru : Function.Injective ru)
    (hrv : Function.Injective rv)
    (hruv : ∀ i j, ru i ≠ rv j)
    (hcross : ∀ i j, i ≠ j →
      (endpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i)) :
    HasTopologicalMinor (overlapChordGraph ru rv) K33 := by
  classical
  have hinj : Function.Injective (Sum.elim ru rv) := by
    rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (hru h)
    · exact (hruv i j h).elim
    · exact (hruv j i h.symm).elim
    · exact congrArg Sum.inr (hrv h)
  have hsurj : Function.Surjective (Sum.elim ru rv) := by
    intro t
    obtain ⟨i, hi | hi⟩ := hcover t
    · exact ⟨Sum.inl i, hi.symm⟩
    · exact ⟨Sum.inr i, hi.symm⟩
  have hm : n + n = m := by
    let e : (Fin n ⊕ Fin n) ≃ Fin m :=
      Equiv.ofBijective (Sum.elim ru rv) ⟨hinj, hsurj⟩
    simpa using (Fintype.card_congr e)
  subst m
  have hgraph : overlapChordGraph ru rv =
      orderedChordGraph ru rv := by
    apply SimpleGraph.ext
    funext a b
    rfl
  rw [hgraph]
  exact hasTopologicalMinor_K33_of_odd_orderedChordGraph
    (by omega) hodd ru rv hru hrv hruv hcross

end GraphFormalization.CycleBridge.Cycle


namespace GraphFormalization.CycleBridge.Cycle
open _root_.SimpleGraph TopologicalMinor

/-- Two strictly crossing endpoint pairs have disjoint endpoint sets. -/
protected lemma endpointCross_disjoint_pairs
    {m : ℕ} {a b c d : Fin m}
    (h : endpointCross a b c d) :
    Disjoint ({a, b} : Set (Fin m)) ({c, d} : Set (Fin m)) := by
  have hne : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
    unfold endpointCross at h
    rcases le_total a b with hab | hba
    · rcases le_total c d with hcd | hdc
      · rw [min_eq_left hab, max_eq_right hab,
          min_eq_left hcd, max_eq_right hcd] at h
        rcases h with h | h <;> omega
      · rw [min_eq_left hab, max_eq_right hab,
          min_eq_right hdc, max_eq_left hdc] at h
        rcases h with h | h <;> omega
    · rcases le_total c d with hcd | hdc
      · rw [min_eq_right hba, max_eq_left hba,
          min_eq_left hcd, max_eq_right hcd] at h
        rcases h with h | h <;> omega
      · rw [min_eq_right hba, max_eq_left hba,
          min_eq_right hdc, max_eq_left hdc] at h
        rcases h with h | h <;> omega
  apply Set.disjoint_left.mpr
  intro z hz hz'
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz hz'
  rcases hz with ha | hb
  · rcases hz' with hc | hd
    · exact hne.1 (ha.symm.trans hc)
    · exact hne.2.1 (ha.symm.trans hd)
  · rcases hz' with hc | hd
    · exact hne.2.2.1 (hb.symm.trans hc)
    · exact hne.2.2.2 (hb.symm.trans hd)


end GraphFormalization.CycleBridge.Cycle


namespace GraphFormalization.CycleBridge.Cycle
open _root_.SimpleGraph TopologicalMinor

/-- Construct a K3,3 subdivision from seven direct edges
and two internally disjoint detours. -/
private theorem K33_of_two_disjoint_detours
    {W : Type*} {H : SimpleGraph W}
    (a0 a3 a4 b1 b2 b5 : W)
    (hinj : Function.Injective
      (Sum.elim (![a0, a3, a4] : Fin 3 → W)
        (![b1, b2, b5] : Fin 3 → W)))
    (h01 : H.Adj a0 b1) (h02 : H.Adj a0 b2)
    (h31 : H.Adj a3 b1) (h32 : H.Adj a3 b2)
    (h35 : H.Adj a3 b5) (h42 : H.Adj a4 b2)
    (h45 : H.Adj a4 b5)
    (p : H.Walk a0 b5) (q : H.Walk a4 b1)
    (hp : p.IsPath) (hq : q.IsPath)
    (hpavoid : ∀ z ∈ internalVertexSet p,
      z ∉ Set.range
        (Sum.elim (![a0, a3, a4] : Fin 3 → W)
          (![b1, b2, b5] : Fin 3 → W)))
    (hqavoid : ∀ z ∈ internalVertexSet q,
      z ∉ Set.range
        (Sum.elim (![a0, a3, a4] : Fin 3 → W)
          (![b1, b2, b5] : Fin 3 → W)))
    (hdisj : Disjoint (internalVertexSet p) (internalVertexSet q)) :
    HasTopologicalMinor H K33 := by
  classical
  let b : Fin 3 ⊕ Fin 3 ↪ W :=
    { toFun := Sum.elim ![a0, a3, a4] ![b1, b2, b5]
      inj' := hinj }
  let A01 := h01.toWalk
  let A02 := h02.toWalk
  let A31 := h31.toWalk
  let A32 := h32.toWalk
  let A35 := h35.toWalk
  let A42 := h42.toWalk
  let A45 := h45.toWalk

  let paths : ∀ i j : Fin 3,
      H.Walk (b (.inl i)) (b (.inr j)) :=
    Fin.cases
      (Fin.cases A01
        (Fin.cases A02 (Fin.cases p (fun j => j.elim0))))
      (Fin.cases
        (Fin.cases A31
          (Fin.cases A32 (Fin.cases A35 (fun j => j.elim0))))
        (Fin.cases
          (Fin.cases q
            (Fin.cases A42 (Fin.cases A45 (fun j => j.elim0))))
          (fun i => i.elim0)))

  have hpaths (i j : Fin 3) : (paths i j).IsPath := by
    fin_cases i <;> fin_cases j
    · exact Walk.IsPath.of_adj h01
    · exact Walk.IsPath.of_adj h02
    · exact hp
    · exact Walk.IsPath.of_adj h31
    · exact Walk.IsPath.of_adj h32
    · exact Walk.IsPath.of_adj h35
    · exact hq
    · exact Walk.IsPath.of_adj h42
    · exact Walk.IsPath.of_adj h45

  have hloc (i j : Fin 3) {z : W}
      (hz : z ∈ internalVertexSet (paths i j)) :
      (i = 0 ∧ j = 2 ∧ z ∈ internalVertexSet p) ∨
        (i = 2 ∧ j = 0 ∧ z ∈ internalVertexSet q) := by
    fin_cases i <;> fin_cases j
    · change z ∈ internalVertexSet A01 at hz
      simp [A01] at hz
    · change z ∈ internalVertexSet A02 at hz
      simp [A02] at hz
    · change z ∈ internalVertexSet p at hz
      exact Or.inl ⟨rfl, rfl, hz⟩
    · change z ∈ internalVertexSet A31 at hz
      simp [A31] at hz
    · change z ∈ internalVertexSet A32 at hz
      simp [A32] at hz
    · change z ∈ internalVertexSet A35 at hz
      simp [A35] at hz
    · change z ∈ internalVertexSet q at hz
      exact Or.inr ⟨rfl, rfl, hz⟩
    · change z ∈ internalVertexSet A42 at hz
      simp [A42] at hz
    · change z ∈ internalVertexSet A45 at hz
      simp [A45] at hz

  have havoid (i j : Fin 3) {z : W}
      (hz : z ∈ internalVertexSet (paths i j)) :
      z ∉ Set.range b := by
    rcases hloc i j hz with ⟨_, _, h⟩ | ⟨_, _, h⟩
    · exact hpavoid z h
    · exact hqavoid z h

  have hd (i j k l : Fin 3) (hne : (i, j) ≠ (k, l)) :
      Disjoint (internalVertexSet (paths i j))
        (internalVertexSet (paths k l)) := by
    apply Set.disjoint_left.mpr
    intro z hz hz'
    rcases hloc i j hz with
      ⟨hi, hj, hpz⟩ | ⟨hi, hj, hqz⟩
    · rcases hloc k l hz' with
        ⟨hk, hl, hpz'⟩ | ⟨hk, hl, hqz'⟩
      · exact hne (by simp [hi, hj, hk, hl])
      · exact Set.disjoint_left.mp hdisj hpz hqz'
    · rcases hloc k l hz' with
        ⟨hk, hl, hpz'⟩ | ⟨hk, hl, hqz'⟩
      · exact Set.disjoint_left.mp hdisj.symm hqz hpz'
      · exact hne (by simp [hi, hj, hk, hl])

  exact ⟨Model.ofBipartitePaths b paths hpaths
    (fun i j _ hz => havoid i j hz) hd⟩

end GraphFormalization.CycleBridge.Cycle


namespace GraphFormalization.CycleBridge.Cycle
open _root_.SimpleGraph TopologicalMinor

/-- Different chords of an exact long chord cycle have
different unordered endpoint pairs. -/
protected theorem long_overlap_distinct_endpoint_pairs
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n)
    (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (endpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    {i j : Fin n} (hij : i ≠ j) :
    ({ru i, rv i} : Set (Fin m)) ≠
      ({ru j, rv j} : Set (Fin m)) := by
  classical
  intro hset

  by_cases his : finRotate n i = j
  · have hc :=
      (hcross i j hij).2 (Or.inl his)
    have hd := Cycle.endpointCross_disjoint_pairs hc
    have hi :
        ru i ∈ ({ru i, rv i} : Set (Fin m)) := by
      simp
    have hj :
        ru i ∈ ({ru j, rv j} : Set (Fin m)) := by
      rw [← hset]
      simp
    exact Set.disjoint_left.mp hd hi hj

  by_cases hjs : finRotate n j = i
  · have hc :=
      (hcross i j hij).2 (Or.inr hjs)
    have hd := Cycle.endpointCross_disjoint_pairs hc
    have hi :
        ru i ∈ ({ru i, rv i} : Set (Fin m)) := by
      simp
    have hj :
        ru i ∈ ({ru j, rv j} : Set (Fin m)) := by
      rw [← hset]
      simp
    exact Set.disjoint_left.mp hd hi hj

  have hruj :
      ru j = ru i ∨ ru j = rv i := by
    have ht :
        ru j ∈ ({ru i, rv i} : Set (Fin m)) := by
      rw [hset]
      simp
    simpa only [Set.mem_insert_iff,
      Set.mem_singleton_iff] using ht

  have hrvj :
      rv j = ru i ∨ rv j = rv i := by
    have ht :
        rv j ∈ ({ru i, rv i} : Set (Fin m)) := by
      rw [hset]
      simp
    simpa only [Set.mem_insert_iff,
      Set.mem_singleton_iff] using ht

  have hrep :
      (ru i = ru j ∧ rv i = rv j) ∨
      (ru i = rv j ∧ rv i = ru j) := by
    rcases hruj with hu | hu
    · rcases hrvj with hv | hv
      · exact (hne j (hu.trans hv.symm)).elim
      · exact Or.inl ⟨hu.symm, hv.symm⟩
    · rcases hrvj with hv | hv
      · exact Or.inr ⟨hv.symm, hu.symm⟩
      · exact (hne j (hu.trans hv.symm)).elim

  have htransfer (k : Fin n) :
      endpointCross (ru i) (rv i) (ru k) (rv k) ↔
        endpointCross (ru j) (rv j) (ru k) (rv k) := by
    rcases hrep with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rw [hu, hv]
    · rw [hu, hv]
      exact endpointCross_swap_left
        (rv j) (ru j) (ru k) (rv k)

  let s := finRotate n i
  let p := (finRotate n).symm i

  obtain ⟨hsi, hpi, _⟩ :=
    finRotate_two_neighbours (by omega : 4 ≤ n) i

  have hsj : s ≠ j := by
    simpa [s] using his

  have hpj : p ≠ j := by
    intro h
    apply hjs
    rw [← h]
    exact (finRotate n).apply_symm_apply i

  have hsCross :
      endpointCross (ru i) (rv i) (ru s) (rv s) :=
    (hcross i s hsi.symm).2 (Or.inl rfl)

  have hsAdj :
      finRotate n j = s ∨ finRotate n s = j :=
    (hcross j s hsj.symm).1
      ((htransfer s).mp hsCross)

  have hpCross :
      endpointCross (ru i) (rv i) (ru p) (rv p) :=
    (hcross i p hpi.symm).2
      (Or.inr (by
        simp [p]))

  have hpAdj :
      finRotate n j = p ∨ finRotate n p = j :=
    (hcross j p hpj.symm).1
      ((htransfer p).mp hpCross)

  have hji : j = i :=
    finRotate_eq_of_adjacent_to_both_neighbours
      hn
      (by simpa [s] using hsAdj)
      (by simpa [p] using hpAdj)

  exact hij hji.symm

/-- All chords incident with the same boundary vertex
are pairwise nonconsecutive in the conflict cycle. -/
private theorem long_overlap_shared_rank_independent
    {n m : ℕ} [NeZero n] [NeZero m]
    (ru rv : Fin n → Fin m)
    (hcross : ∀ i j, i ≠ j →
      (endpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    (t : Fin m) {i j : Fin n}
    (hij : i ≠ j)
    (hi : t = ru i ∨ t = rv i)
    (hj : t = ru j ∨ t = rv j) :
    finRotate n i ≠ j ∧ finRotate n j ≠ i := by
  have hmemi :
      t ∈ ({ru i, rv i} : Set (Fin m)) := by
    rcases hi with h | h
    · rw [h]
      simp
    · rw [h]
      simp

  have hmemj :
      t ∈ ({ru j, rv j} : Set (Fin m)) := by
    rcases hj with h | h
    · rw [h]
      simp
    · rw [h]
      simp

  have hnotcross :
      ¬ endpointCross
        (ru i) (rv i) (ru j) (rv j) := by
    intro hc
    exact Set.disjoint_left.mp
      (Cycle.endpointCross_disjoint_pairs hc)
      hmemi hmemj

  constructor
  · intro h
    exact hnotcross
      ((hcross i j hij).2 (Or.inl h))
  · intro h
    exact hnotcross
      ((hcross i j hij).2 (Or.inr h))

end GraphFormalization.CycleBridge.Cycle


/-!
Extracting a topological K3,3 from a
K3,3 branch-set minor.
-/

namespace GraphFormalization.TopologicalMinor

open _root_.SimpleGraph

universe u

/-- Three simple arms inside one vertex set.
The terminals are allowed to coincide. -/
structure ThreeArmFan {W : Type u} (H : SimpleGraph W)
    (S : Set W) (a : Fin 3 → W) where
  center : W
  center_mem : center ∈ S
  arm : ∀ i, H.Walk center (a i)
  arm_isPath : ∀ i, (arm i).IsPath
  arm_subset : ∀ i, ∀ x ∈ (arm i).support, x ∈ S
  common_eq_center : ∀ i j, i ≠ j →
    ∀ x ∈ (arm i).support,
      x ∈ (arm j).support → x = center


/-- Two connecting paths give a three-terminal fan.
The terminals need not be distinct. -/
theorem ThreeArmFan.of_two_paths
    {W : Type u} {H : SimpleGraph W} {S : Set W}
    {a b c : W}
    (p : H.Walk a b) (q : H.Walk c b)
    (hp : p.IsPath) (hq : q.IsPath)
    (hpS : ∀ x ∈ p.support, x ∈ S)
    (hqS : ∀ x ∈ q.support, x ∈ S) :
    Nonempty (ThreeArmFan H S (![a, b, c] : Fin 3 → W)) := by
  classical
  obtain ⟨z, hz, t, u, hqtu, hfirst⟩ :=
    q.exists_first_intersection
      {x | x ∈ p.support} p.end_mem_support
  obtain ⟨r, s, hrs⟩ :=
    (Walk.mem_support_iff_exists_append).mp hz
  have hps : (r.append s).IsPath := hrs ▸ hp
  have hqt : (t.append u).IsPath := hqtu ▸ hq
  have hr : r.IsPath := hps.of_append_left
  have hs : s.IsPath := hps.of_append_right
  have ht : t.IsPath := hqt.of_append_left
  have hrP : r.support ⊆ p.support := by
    rw [hrs]
    exact Walk.support_subset_support_append_left _ _
  have hsP : s.support ⊆ p.support := by
    rw [hrs]
    exact Walk.support_subset_support_append_right _ _
  have htQ : t.support ⊆ q.support := by
    rw [hqtu]
    exact Walk.support_subset_support_append_left _ _
  have hrS : ∀ x ∈ r.support, x ∈ S :=
    fun x hx => hpS x (hrP hx)
  have hsS : ∀ x ∈ s.support, x ∈ S :=
    fun x hx => hpS x (hsP hx)
  have htS : ∀ x ∈ t.support, x ∈ S :=
    fun x hx => hqS x (htQ hx)
  have hrsmeet : ∀ x ∈ r.support, x ∈ s.support → x = z := by
    intro x hx hy
    by_contra hn
    exact hps.ne_of_mem_support_of_append hn hx hy rfl
  have hrtmeet : ∀ x ∈ r.support, x ∈ t.support → x = z :=
    fun x hx hy => hfirst x hy (hrP hx)
  have hstmeet : ∀ x ∈ s.support, x ∈ t.support → x = z :=
    fun x hx hy => hfirst x hy (hsP hx)
  have reverse_mem {v w : W} (P : H.Walk v w) {x : W}
      (hx : x ∈ P.reverse.support) : x ∈ P.support := by
    simpa only [Walk.support_reverse, List.mem_reverse] using hx
  refine ⟨{
    center := z
    center_mem := hpS z hz
    arm := Fin.cases r.reverse
      (Fin.cases s (Fin.cases t.reverse (fun i => i.elim0)))
    arm_isPath := ?_
    arm_subset := ?_
    common_eq_center := ?_
  }⟩
  · intro i
    fin_cases i
    · exact hr.reverse
    · exact hs
    · exact ht.reverse
  · intro i x hx
    fin_cases i
    · change x ∈ r.reverse.support at hx
      exact hrS x (reverse_mem r hx)
    · change x ∈ s.support at hx
      exact hsS x hx
    · change x ∈ t.reverse.support at hx
      exact htS x (reverse_mem t hx)
  · intro i j hij x hx hy
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · change x ∈ r.reverse.support at hx
      change x ∈ s.support at hy
      exact hrsmeet x (reverse_mem r hx) hy
    · change x ∈ r.reverse.support at hx
      change x ∈ t.reverse.support at hy
      exact hrtmeet x (reverse_mem r hx) (reverse_mem t hy)
    · change x ∈ s.support at hx
      change x ∈ r.reverse.support at hy
      exact hrsmeet x (reverse_mem r hy) hx
    · exact (hij rfl).elim
    · change x ∈ s.support at hx
      change x ∈ t.reverse.support at hy
      exact hstmeet x hx (reverse_mem t hy)
    · change x ∈ t.reverse.support at hx
      change x ∈ r.reverse.support at hy
      exact hrtmeet x (reverse_mem r hy) (reverse_mem t hx)
    · change x ∈ t.reverse.support at hx
      change x ∈ s.support at hy
      exact hstmeet x hy (reverse_mem t hx)
    · exact (hij rfl).elim


/-- Every walk-connected set admits a fan to three
arbitrary terminals contained in that set. -/
theorem ThreeArmFan.of_walk_connected
    {W : Type u} {H : SimpleGraph W} (S : Set W)
    (hconn : ∀ ⦃x y : W⦄, x ∈ S → y ∈ S →
      ∃ p : H.Walk x y, p.IsPath ∧
        ∀ z ∈ p.support, z ∈ S)
    (a : Fin 3 → W) (ha : ∀ i, a i ∈ S) :
    Nonempty (ThreeArmFan H S a) := by
  obtain ⟨p, hp, hpS⟩ :=
    hconn (ha 0) (ha 1)
  obtain ⟨q, hq, hqS⟩ :=
    hconn (ha 2) (ha 1)

  have heq :
      (![a 0, a 1, a 2] : Fin 3 → W) = a := by
    funext i
    fin_cases i <;> rfl

  rw [← heq]
  exact ThreeArmFan.of_two_paths p q hp hq hpS hqS

end GraphFormalization.TopologicalMinor


namespace GraphFormalization.TopologicalMinor

open _root_.SimpleGraph

universe u

/-- A K3,3 minor represented by six disjoint connected
vertex sets and nine cross edges. -/
structure K33BranchMinor {W : Type u}
    (H : SimpleGraph W) where
  bag : Fin 3 ⊕ Fin 3 → Set W

  disjoint : ∀ s t, s ≠ t →
    Disjoint (bag s) (bag t)

  connected : ∀ s, ∀ ⦃x y⦄,
    x ∈ bag s → y ∈ bag s →
      ∃ p : H.Walk x y, p.IsPath ∧
        ∀ z ∈ p.support, z ∈ bag s

  leftEnd : Fin 3 → Fin 3 → W
  rightEnd : Fin 3 → Fin 3 → W

  left_mem : ∀ i j,
    leftEnd i j ∈ bag (.inl i)

  right_mem : ∀ i j,
    rightEnd i j ∈ bag (.inr j)

  cross_adj : ∀ i j,
    H.Adj (leftEnd i j) (rightEnd i j)

namespace K33BranchMinor

variable {W : Type u} {H : SimpleGraph W}

/-- Construct a fan inside each left branch set. -/
noncomputable def leftFan
    (M : K33BranchMinor H) (i : Fin 3) :
    ThreeArmFan H
      (M.bag (.inl i)) (M.leftEnd i) :=
  Classical.choice
    (ThreeArmFan.of_walk_connected
      (M.bag (.inl i))
      (M.connected (.inl i))
      (M.leftEnd i)
      (M.left_mem i))

/-- Construct a fan inside each right branch set. -/
noncomputable def rightFan
    (M : K33BranchMinor H) (j : Fin 3) :
    ThreeArmFan H
      (M.bag (.inr j))
      (fun i => M.rightEnd i j) :=
  Classical.choice
    (ThreeArmFan.of_walk_connected
      (M.bag (.inr j))
      (M.connected (.inr j))
      (fun i => M.rightEnd i j)
      (fun i => M.right_mem i j))

noncomputable def branchFun
    (M : K33BranchMinor H) :
    Fin 3 ⊕ Fin 3 → W :=
  Sum.elim
    (fun i => (M.leftFan i).center)
    (fun j => (M.rightFan j).center)

private theorem branchFun_mem
    (M : K33BranchMinor H)
    (s : Fin 3 ⊕ Fin 3) :
    M.branchFun s ∈ M.bag s := by
  cases s with
  | inl i => exact (M.leftFan i).center_mem
  | inr j => exact (M.rightFan j).center_mem

/-- Centers of distinct branch sets are distinct. -/
theorem branchFun_injective
    (M : K33BranchMinor H) :
    Function.Injective M.branchFun := by
  intro s t he
  by_contra hne
  have hs := M.branchFun_mem s
  have ht := M.branchFun_mem t
  exact Set.disjoint_left.mp
    (M.disjoint s t hne) hs (he.symm ▸ ht)

noncomputable def branch
    (M : K33BranchMinor H) :
    Fin 3 ⊕ Fin 3 ↪ W :=
  ⟨M.branchFun, M.branchFun_injective⟩

/-- Join two local fan arms through the selected cross edge. -/
noncomputable def route
    (M : K33BranchMinor H) (i j : Fin 3) :
    H.Walk (M.branch (.inl i))
      (M.branch (.inr j)) :=
  ((M.leftFan i).arm j).append
    ((M.cross_adj i j).toWalk.append
      ((M.rightFan j).arm i).reverse)

private theorem left_right_disjoint
    (M : K33BranchMinor H) (i j : Fin 3) :
    Disjoint
      (M.bag (.inl i)) (M.bag (.inr j)) :=
  M.disjoint _ _ (by simp)

/-- The route joining any pair of branch sets is simple. -/
theorem route_isPath
    (M : K33BranchMinor H) (i j : Fin 3) :
    (M.route i j).IsPath := by
  classical

  let L := (M.leftFan i).arm j
  let R := (M.rightFan j).arm i
  let E := (M.cross_adj i j).toWalk

  have hLR := M.left_right_disjoint i j

  have hLE : (L.append E).IsPath := by
    apply ((M.leftFan i).arm_isPath j).append_of_common_eq
      (Walk.IsPath.of_adj (M.cross_adj i j))
    intro x hx hy

    have he :
        x = M.leftEnd i j ∨
          x = M.rightEnd i j := by
      simpa [E, SimpleGraph.Adj.toWalk] using hy

    rcases he with he | he
    · exact he
    · have hl :=
        (M.leftFan i).arm_subset j x hx
      have hr : x ∈ M.bag (.inr j) :=
        he.symm ▸ M.right_mem i j
      exact (Set.disjoint_left.mp hLR hl hr).elim

  have hfinal :
      ((L.append E).append R.reverse).IsPath := by
    apply hLE.append_of_common_eq
      ((M.rightFan j).arm_isPath i).reverse

    intro x hx hy

    have hyR : x ∈ M.bag (.inr j) :=
      (M.rightFan j).arm_subset i x
        (by simpa only [Walk.support_reverse,
          List.mem_reverse] using hy)

    rcases (Walk.mem_support_append_iff L E).mp hx with
        hL | hE
    · exact
        (Set.disjoint_left.mp hLR
          ((M.leftFan i).arm_subset j x hL)
          hyR).elim
    · have he :
          x = M.leftEnd i j ∨
            x = M.rightEnd i j := by
        simpa [E, SimpleGraph.Adj.toWalk] using hE

      rcases he with he | he
      · have hL' : x ∈ M.bag (.inl i) :=
          he.symm ▸ M.left_mem i j
        exact
          (Set.disjoint_left.mp hLR hL' hyR).elim
      · exact he

  simpa only [route, Walk.append_assoc] using hfinal

private theorem route_support_bags
    (M : K33BranchMinor H) (i j : Fin 3)
    {x : W} (hx : x ∈ (M.route i j).support) :
    x ∈ M.bag (.inl i) ∨
      x ∈ M.bag (.inr j) := by

  let L := (M.leftFan i).arm j
  let R := (M.rightFan j).arm i
  let E := (M.cross_adj i j).toWalk

  change x ∈
    (L.append (E.append R.reverse)).support at hx

  rcases
      (Walk.mem_support_append_iff
        L (E.append R.reverse)).mp hx with
    hL | hER
  · exact Or.inl
      ((M.leftFan i).arm_subset j x hL)
  · rcases
        (Walk.mem_support_append_iff
          E R.reverse).mp hER with
      hE | hR
    · have he :
          x = M.leftEnd i j ∨
            x = M.rightEnd i j := by
        simpa [E, SimpleGraph.Adj.toWalk] using hE
      rcases he with he | he
      · exact Or.inl
          (he.symm ▸ M.left_mem i j)
      · exact Or.inr
          (he.symm ▸ M.right_mem i j)
    · exact Or.inr
        ((M.rightFan j).arm_subset i x
          (by simpa only [Walk.support_reverse,
            List.mem_reverse] using hR))

private theorem route_left_arm
    (M : K33BranchMinor H) (i j : Fin 3)
    {x : W}
    (hx : x ∈ (M.route i j).support)
    (hbag : x ∈ M.bag (.inl i)) :
    x ∈ ((M.leftFan i).arm j).support := by

  let L := (M.leftFan i).arm j
  let R := (M.rightFan j).arm i
  let E := (M.cross_adj i j).toWalk

  change x ∈
    (L.append (E.append R.reverse)).support at hx

  rcases
      (Walk.mem_support_append_iff
        L (E.append R.reverse)).mp hx with
    hL | hER
  · exact hL
  · rcases
        (Walk.mem_support_append_iff
          E R.reverse).mp hER with
      hE | hR
    · have he :
          x = M.leftEnd i j ∨
            x = M.rightEnd i j := by
        simpa [E, SimpleGraph.Adj.toWalk] using hE
      rcases he with he | he
      · exact he.symm ▸ L.end_mem_support
      · exact
          (Set.disjoint_left.mp
            (M.left_right_disjoint i j)
            hbag
            (he.symm ▸ M.right_mem i j)).elim
    · have hr :=
        (M.rightFan j).arm_subset i x
          (by simpa only [Walk.support_reverse,
            List.mem_reverse] using hR)
      exact
        (Set.disjoint_left.mp
          (M.left_right_disjoint i j)
          hbag hr).elim

private theorem route_right_arm
    (M : K33BranchMinor H) (i j : Fin 3)
    {x : W}
    (hx : x ∈ (M.route i j).support)
    (hbag : x ∈ M.bag (.inr j)) :
    x ∈ ((M.rightFan j).arm i).support := by

  let L := (M.leftFan i).arm j
  let R := (M.rightFan j).arm i
  let E := (M.cross_adj i j).toWalk

  change x ∈
    (L.append (E.append R.reverse)).support at hx

  rcases
      (Walk.mem_support_append_iff
        L (E.append R.reverse)).mp hx with
    hL | hER
  · exact
      (Set.disjoint_left.mp
        (M.left_right_disjoint i j)
        ((M.leftFan i).arm_subset j x hL)
        hbag).elim

  · rcases
        (Walk.mem_support_append_iff
          E R.reverse).mp hER with
      hE | hR
    · have he :
          x = M.leftEnd i j ∨
            x = M.rightEnd i j := by
        simpa [E, SimpleGraph.Adj.toWalk] using hE

      rcases he with he | he
      · exact
          (Set.disjoint_left.mp
            (M.left_right_disjoint i j)
            (he.symm ▸ M.left_mem i j)
            hbag).elim
      · exact he.symm ▸ R.end_mem_support

    · simpa only [Walk.support_reverse,
        List.mem_reverse] using hR

/-- A K3,3 branch-set minor yields a K3,3 subdivision. -/
theorem toTopologicalMinor
    (M : K33BranchMinor H) :
    HasTopologicalMinor H K33 := by
  classical

  let b := M.branch
  let p := M.route

  have hp : ∀ i j, (p i j).IsPath :=
    M.route_isPath

  have hav (i j : Fin 3) (x : W)
      (hx : x ∈ internalVertexSet (p i j)) :
      x ∉ Set.range b := by

    rintro ⟨s, h⟩

    have hcent : b s ∈ M.bag s :=
      M.branchFun_mem s

    have hsup :=
      M.route_support_bags i j hx.1

    rcases hsup with hl | hr
    · by_cases he : s = Sum.inl i
      · subst s
        exact hx.2.1 h.symm
      · exact
          Set.disjoint_left.mp
            (M.disjoint _ _ he)
            hcent (h.symm ▸ hl)

    · by_cases he : s = Sum.inr j
      · subst s
        exact hx.2.2 h.symm
      · exact
          Set.disjoint_left.mp
            (M.disjoint _ _ he)
            hcent (h.symm ▸ hr)

  have hdisj
      (i j k l : Fin 3)
      (hne : (i, j) ≠ (k, l)) :
      Disjoint
        (internalVertexSet (p i j))
        (internalVertexSet (p k l)) := by

    apply Set.disjoint_left.mpr
    intro x hx hy

    rcases M.route_support_bags i j hx.1 with
        hi | hj <;>
      rcases M.route_support_bags k l hy.1 with
        hk | hl

    · by_cases hik : i = k
      · subst k
        have hjl : j ≠ l := by
          intro he
          exact hne (by simp [he])

        have he :=
          (M.leftFan i).common_eq_center
            j l hjl x
            (M.route_left_arm i j hx.1 hi)
            (M.route_left_arm i l hy.1 hk)
        exact hx.2.1 he

      · exact
          Set.disjoint_left.mp
            (M.disjoint (.inl i) (.inl k)
              (by
                intro he
                exact hik (Sum.inl.inj he)))
            hi hk

    · exact
        Set.disjoint_left.mp
          (M.disjoint (.inl i) (.inr l)
            (by simp))
          hi hl

    · exact
        Set.disjoint_left.mp
          (M.disjoint (.inr j) (.inl k)
            (by simp))
          hj hk

    · by_cases hjl : j = l
      · subst l
        have hik : i ≠ k := by
          intro he
          exact hne (by simp [he])

        have he :=
          (M.rightFan j).common_eq_center
            i k hik x
            (M.route_right_arm i j hx.1 hj)
            (M.route_right_arm k j hy.1 hl)
        exact hx.2.2 he

      · exact
          Set.disjoint_left.mp
            (M.disjoint (.inr j) (.inr l)
              (by
                intro he
                exact hjl (Sum.inr.inj he)))
            hj hl

  exact ⟨Model.ofBipartitePaths b p hp hav hdisj⟩

end K33BranchMinor

end GraphFormalization.TopologicalMinor


namespace GraphFormalization.TopologicalMinor
open _root_.SimpleGraph

/-- The square of the cyclic graph on Fin n. -/
def cycleSquareGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ (a.val+1=b.val ∨ a.val+2=b.val ∨
    b.val+1=a.val ∨ b.val+2=a.val ∨
    a.val+n=b.val+1 ∨ a.val+n=b.val+2 ∨
    b.val+n=a.val+1 ∨ b.val+n=a.val+2)
  symm := by
    intro a b h
    exact ⟨h.1.symm, by tauto⟩
  loopless := ⟨by intro a h; exact h.1 rfl⟩


/-- A walk using consecutive steps of size two. -/
private theorem cycleSquare_stepWalk (n a k : ℕ) (hk : a+2*k<n) :
    ∃ w : (cycleSquareGraph n).Walk ⟨a, by omega⟩ ⟨a+2*k,hk⟩,
      ∀ z ∈ w.support, a ≤ z.val ∧ z.val ≤ a+2*k ∧ z.val%2=a%2 := by
  induction k with
  | zero =>
    refine ⟨.nil, ?_⟩
    intro z hz
    have he : z = (⟨a, by omega⟩ : Fin n) := by simpa using hz
    subst z
    dsimp
    omega
  | succ k ih =>
    have hprev : a+2*k<n := by omega
    obtain ⟨w, hw⟩ := ih hprev
    let v : Fin n := ⟨a+2*k,hprev⟩
    let t : Fin n := ⟨a+2*(k+1),hk⟩
    have hvt : (cycleSquareGraph n).Adj v t := by
      change v ≠ t ∧ _
      refine ⟨?_, Or.inr (Or.inl ?_)⟩
      · intro he
        have hv := congrArg Fin.val he
        dsimp [v,t] at hv
        omega
      · dsimp [v,t]
        omega
    refine ⟨w.append hvt.toWalk, ?_⟩
    intro z hz
    rcases (Walk.mem_support_append_iff _ _).mp hz with hz | hz
    · obtain ⟨ha,hb,hpar⟩ := hw z hz
      exact ⟨ha, by omega, hpar⟩
    · have he : z=v ∨ z=t := by
        simpa [SimpleGraph.Adj.toWalk] using hz
      rcases he with rfl | rfl <;> dsimp [v,t] <;> omega


/-- Same-parity vertices are joined inside their arithmetic interval. -/
private theorem cycleSquare_parityPath (n : ℕ) (x y : Fin n)
    (hxy : x.val≤y.val) (hpar : x.val%2=y.val%2) :
    ∃ p : (cycleSquareGraph n).Walk x y, p.IsPath ∧
      ∀ z ∈ p.support, x.val≤z.val ∧ z.val≤y.val ∧
        z.val%2=x.val%2 := by
  rcases x with ⟨a,ha⟩
  rcases y with ⟨b,hb⟩
  dsimp at hxy hpar
  obtain ⟨k,hk⟩ : ∃ k : ℕ, a+2*k=b := by
    refine ⟨(b-a)/2, ?_⟩
    omega
  subst b
  obtain ⟨w,hw⟩ := cycleSquare_stepWalk n a k hb
  refine ⟨w.toPath.val,w.toPath.property,?_⟩
  intro z hz
  exact hw z (Walk.support_toPath_subset w hz)


/-- Root paths imply path connectivity inside a vertex set. -/
private theorem connected_of_root {W : Type*} {H : SimpleGraph W}
    (S : Set W) (root : W)
    (hreach : ∀ x ∈ S, ∃ w : H.Walk root x,
      ∀ z ∈ w.support, z ∈ S) :
    ∀ ⦃x y⦄, x ∈ S → y ∈ S →
      ∃ p : H.Walk x y, p.IsPath ∧
        ∀ z ∈ p.support, z ∈ S := by
  classical
  intro x y hx hy
  obtain ⟨p, hp⟩ := hreach x hx
  obtain ⟨q, hq⟩ := hreach y hy
  let w := p.reverse.append q
  refine ⟨w.toPath.val, w.toPath.property, ?_⟩
  intro z hz
  have hz' := Walk.support_toPath_subset w hz
  rcases (Walk.mem_support_append_iff p.reverse q).mp hz' with h | h
  · exact hp z (by
      simpa only [Walk.support_reverse, List.mem_reverse] using h)
  · exact hq z h


/-- Six branch sets of an odd cycle square. -/
private def cycleSquareBag (n : ℕ) : Fin 3 ⊕ Fin 3 → Set (Fin n) :=
  Sum.elim
    (![{x | x.val=0 ∨ (7≤x.val ∧ x.val%2=1)},
       {x | x.val=3},
       {x | 4≤x.val ∧ x.val%2=0}] : Fin 3 → Set (Fin n))
    (![{x | x.val=1}, {x | x.val=2},
       {x | x.val=5}] : Fin 3 → Set (Fin n))

private theorem cycleSquareBag_disjoint (n : ℕ) :
    ∀ s t, s ≠ t →
      Disjoint (cycleSquareBag n s) (cycleSquareBag n t) := by
  intro s t hst
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases s with i | i <;> rcases t with j | j <;>
    fin_cases i <;> fin_cases j <;>
    simp [cycleSquareBag] at hx hy <;>
    first | omega | exact (hst rfl)

private def cycleSquareRoot (n : ℕ) (hn : 7≤n) :
    Fin 3 ⊕ Fin 3 → Fin n :=
  Sum.elim
    (![⟨0,by omega⟩,⟨3,by omega⟩,
       ⟨4,by omega⟩] : Fin 3 → Fin n)
    (![⟨1,by omega⟩,⟨2,by omega⟩,
       ⟨5,by omega⟩] : Fin 3 → Fin n)

private theorem cycleSquare_root_self (n : ℕ) (hn : 7≤n)
    (s : Fin 3 ⊕ Fin 3) (x : Fin n)
    (he : cycleSquareRoot n hn s=x)
    (hx : x ∈ cycleSquareBag n s) :
    ∃ w : (cycleSquareGraph n).Walk
      (cycleSquareRoot n hn s) x,
      ∀ z ∈ w.support, z ∈ cycleSquareBag n s := by
  subst x
  refine ⟨.nil,?_⟩
  intro z hz
  have he : z=cycleSquareRoot n hn s := by simpa using hz
  exact he.symm ▸ hx

/-- Every branch-set vertex can be reached from its root internally. -/
private theorem cycleSquare_root_reach (n : ℕ) (hn : 7≤n)
    (hodd : n%2=1) (s : Fin 3 ⊕ Fin 3) (x : Fin n)
    (hx : x ∈ cycleSquareBag n s) :
    ∃ w : (cycleSquareGraph n).Walk
      (cycleSquareRoot n hn s) x,
      ∀ z ∈ w.support, z ∈ cycleSquareBag n s := by
  rcases s with i | j
  · fin_cases i
    · have hx' : x.val=0 ∨ (7≤x.val ∧ x.val%2=1) := by
        simpa [cycleSquareBag] using hx
      rcases hx' with hzero | ⟨hseven,hpar⟩
      · exact cycleSquare_root_self n hn (.inl 0) x
          (Fin.ext (by simpa [cycleSquareRoot] using hzero.symm)) hx
      · have hle : x.val≤n-2 := by omega
        let last : Fin n := ⟨n-2,by omega⟩
        obtain ⟨p,_,hp⟩ := cycleSquare_parityPath n x last hle
          (by dsimp [last]; omega)
        have hedge : (cycleSquareGraph n).Adj
            (cycleSquareRoot n hn (.inl 0)) last := by
          change _ ≠ _ ∧ _
          refine ⟨?_,
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))⟩
          · intro h
            have hv := congrArg Fin.val h
            dsimp [cycleSquareRoot,last] at hv
            omega
          · dsimp [cycleSquareRoot,last]
            omega
        refine ⟨hedge.toWalk.append p.reverse,?_⟩
        intro z hz
        rcases (Walk.mem_support_append_iff _ _).mp hz with hz | hz
        · have he :
              z=cycleSquareRoot n hn (.inl 0) ∨ z=last := by
            simpa [SimpleGraph.Adj.toWalk] using hz
          rcases he with rfl | rfl
          · simp [cycleSquareBag,cycleSquareRoot]
          · simp [cycleSquareBag,last]
            omega
        · have hz' := hp z (by
            simpa only [Walk.support_reverse,List.mem_reverse] using hz)
          simp [cycleSquareBag]
          omega
    · have hv : x.val=3 := by simpa [cycleSquareBag] using hx
      have he : cycleSquareRoot n hn (.inl 1)=x :=
        Fin.ext (by simpa [cycleSquareRoot] using hv.symm)
      exact cycleSquare_root_self n hn (.inl 1) x he hx
    · have hx' : 4≤x.val ∧ x.val%2=0 := by
        simpa [cycleSquareBag] using hx
      obtain ⟨p,_,hp⟩ := cycleSquare_parityPath n
        (cycleSquareRoot n hn (.inl 2)) x
        (by dsimp [cycleSquareRoot]; omega)
        (by dsimp [cycleSquareRoot]; omega)
      refine ⟨p,?_⟩
      intro z hz
      have hz' := hp z hz
      simp [cycleSquareBag]
      dsimp [cycleSquareRoot] at hz'
      omega
  · fin_cases j
    · have hv : x.val=1 := by simpa [cycleSquareBag] using hx
      have he : cycleSquareRoot n hn (.inr 0)=x :=
        Fin.ext (by simpa [cycleSquareRoot] using hv.symm)
      exact cycleSquare_root_self n hn (.inr 0) x he hx
    · have hv : x.val=2 := by simpa [cycleSquareBag] using hx
      have he : cycleSquareRoot n hn (.inr 1)=x :=
        Fin.ext (by simpa [cycleSquareRoot] using hv.symm)
      exact cycleSquare_root_self n hn (.inr 1) x he hx
    · have hv : x.val=5 := by simpa [cycleSquareBag] using hx
      have he : cycleSquareRoot n hn (.inr 2)=x :=
        Fin.ext (by simpa [cycleSquareRoot] using hv.symm)
      exact cycleSquare_root_self n hn (.inr 2) x he hx

private def cycleSquareLeftEnd (n : ℕ) (hn : 7≤n) :
    Fin 3 → Fin 3 → Fin n :=
  ![![⟨0,by omega⟩,⟨0,by omega⟩,
       ⟨if n=7 then 0 else 7,
         by split_ifs <;> omega⟩],
    ![⟨3,by omega⟩,⟨3,by omega⟩,⟨3,by omega⟩],
    ![⟨n-1,by omega⟩,⟨4,by omega⟩,⟨4,by omega⟩]]

private def cycleSquareRightEnd (n : ℕ) (hn : 7≤n)
    (_ : Fin 3) : Fin 3 → Fin n :=
  ![⟨1,by omega⟩,⟨2,by omega⟩,⟨5,by omega⟩]


/-- A K3,3 branch-set minor exists in every odd cycle square of order ≥ 7. -/
private noncomputable def cycleSquare_K33_branchMinor (n : ℕ)
    (hn : 7 ≤ n) (hodd : n % 2 = 1) :
    K33BranchMinor (cycleSquareGraph n) := by
  refine {
    bag := cycleSquareBag n
    disjoint := cycleSquareBag_disjoint n
    connected := ?_
    leftEnd := cycleSquareLeftEnd n hn
    rightEnd := cycleSquareRightEnd n hn
    left_mem := ?_
    right_mem := ?_
    cross_adj := ?_ }
  · intro s x y hx hy
    exact connected_of_root (cycleSquareBag n s)
      (cycleSquareRoot n hn s)
      (cycleSquare_root_reach n hn hodd s) hx hy
  · intro i j
    by_cases h7 : n = 7 <;>
      fin_cases i <;> fin_cases j <;>
      simp [cycleSquareLeftEnd, cycleSquareBag, h7]
    omega
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [cycleSquareRightEnd, cycleSquareBag]
  · intro i j
    by_cases h7 : n = 7 <;>
      fin_cases i <;> fin_cases j
    all_goals
      change _ ≠ _ ∧ _
      constructor
      · intro h
        have hv := congrArg Fin.val h
        simp [cycleSquareLeftEnd, cycleSquareRightEnd, h7] at hv
        all_goals omega
      · simp [cycleSquareLeftEnd, cycleSquareRightEnd, h7] <;> omega


/-- Every odd cycle square of length at least seven
contains a topological K3,3 minor. -/
theorem cycleSquareGraph_hasTopologicalMinor_K33
    (n : ℕ) (hn : 7≤n) (hodd : n%2=1) :
    HasTopologicalMinor (cycleSquareGraph n) K33 :=
  (cycleSquare_K33_branchMinor n hn hodd).toTopologicalMinor

end GraphFormalization.TopologicalMinor


/-! Lifting K3,3 branch-set minors through connected vertex fibers. -/
namespace GraphFormalization.TopologicalMinor
open _root_.SimpleGraph
universe u v

/-- Lift a walk through connected fibers, preserving its vertex range. -/
private theorem walk_through_fibers
    {X : Type u} {Y : Type v} {G : SimpleGraph X} {H : SimpleGraph Y}
    (F : X → Set Y)
    (hconn : ∀ i ⦃x y⦄, x ∈ F i → y ∈ F i →
      ∃ p : H.Walk x y, ∀ z ∈ p.support, z ∈ F i)
    (hedge : ∀ {i j}, G.Adj i j →
      ∃ x ∈ F i, ∃ y ∈ F j, H.Adj x y)
    {a b : X} (p : G.Walk a b) :
    ∀ (x : Y), x ∈ F a → ∀ (y : Y), y ∈ F b →
      ∃ q : H.Walk x y, ∀ z ∈ q.support,
        ∃ i ∈ p.support, z ∈ F i := by
  induction p with
  | nil =>
    intro x hx y hy
    obtain ⟨q, hq⟩ := hconn _ hx hy
    exact ⟨q, fun z hz => ⟨_, by simp, hq z hz⟩⟩
  | @cons a b c hab p ih =>
    intro x hx y hy
    obtain ⟨s, hs, t, ht, hst⟩ := hedge hab
    obtain ⟨r, hr⟩ := hconn a hx hs
    obtain ⟨q, hq⟩ := ih t ht y hy
    refine ⟨r.append (hst.toWalk.append q), ?_⟩
    intro z hz
    rcases (Walk.mem_support_append_iff r (hst.toWalk.append q)).mp hz with hz | hz
    · exact ⟨a, by simp, hr z hz⟩
    · rcases (Walk.mem_support_append_iff hst.toWalk q).mp hz with hz | hz
      · have he : z = s ∨ z = t := by
          simpa [SimpleGraph.Adj.toWalk] using hz
        rcases he with rfl | rfl
        · exact ⟨a, by simp, hs⟩
        · exact ⟨b, List.mem_cons_of_mem _ p.start_mem_support, ht⟩
      · obtain ⟨i, hi, hzi⟩ := hq z hz
        exact ⟨i, List.mem_cons_of_mem _ hi, hzi⟩

namespace K33BranchMinor

/-- Lift a K3,3 minor through pairwise disjoint connected fibers. -/
noncomputable def liftConnectedFibers
    {X : Type u} {Y : Type v} {G : SimpleGraph X} {H : SimpleGraph Y}
    (M : K33BranchMinor G) (F : X → Set Y)
    (hdisj : ∀ i j, i ≠ j → Disjoint (F i) (F j))
    (hconn : ∀ i ⦃x y⦄, x ∈ F i → y ∈ F i →
      ∃ p : H.Walk x y, ∀ z ∈ p.support, z ∈ F i)
    (hedge : ∀ {i j}, G.Adj i j →
      ∃ x ∈ F i, ∃ y ∈ F j, H.Adj x y) :
    K33BranchMinor H := by
  classical
  let B (s : Fin 3 ⊕ Fin 3) : Set Y :=
    {z | ∃ i ∈ M.bag s, z ∈ F i}
  let hex (i j : Fin 3) : ∃ e : Y × Y,
      e.1 ∈ F (M.leftEnd i j) ∧
      e.2 ∈ F (M.rightEnd i j) ∧ H.Adj e.1 e.2 := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hedge (M.cross_adj i j)
    exact ⟨(x, y), hx, hy, hxy⟩
  let e (i j : Fin 3) := Classical.choose (hex i j)
  have he (i j : Fin 3) :
      (e i j).1 ∈ F (M.leftEnd i j) ∧
      (e i j).2 ∈ F (M.rightEnd i j) ∧
      H.Adj (e i j).1 (e i j).2 :=
    Classical.choose_spec (hex i j)
  refine {
    bag := B
    disjoint := ?_
    connected := ?_
    leftEnd := fun i j => (e i j).1
    rightEnd := fun i j => (e i j).2
    left_mem := ?_
    right_mem := ?_
    cross_adj := ?_ }
  · intro s t hst
    apply Set.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨a, ha, hza⟩ := hz
    obtain ⟨b, hb, hzb⟩ := hz'
    by_cases hab : a = b
    · subst b
      exact Set.disjoint_left.mp (M.disjoint s t hst) ha hb
    · exact Set.disjoint_left.mp (hdisj a b hab) hza hzb
  · intro s x y hx hy
    obtain ⟨a, ha, hxa⟩ := hx
    obtain ⟨b, hb, hyb⟩ := hy
    obtain ⟨p, _, hp⟩ := M.connected s ha hb
    obtain ⟨q, hq⟩ := walk_through_fibers F hconn hedge p x hxa y hyb
    refine ⟨q.toPath.val, q.toPath.property, ?_⟩
    intro z hz
    obtain ⟨i, hi, hzi⟩ := hq z (Walk.support_toPath_subset q hz)
    exact ⟨i, hp i hi, hzi⟩
  · intro i j
    exact ⟨M.leftEnd i j, M.left_mem i j, (he i j).1⟩
  · intro i j
    exact ⟨M.rightEnd i j, M.right_mem i j, (he i j).2.1⟩
  · intro i j
    exact (he i j).2.2

/-- Connected-fiber transfer preserves a topological K3,3. -/
theorem hasTopologicalMinor_of_connected_fibers
    {X : Type u} {Y : Type v} {G : SimpleGraph X} {H : SimpleGraph Y}
    (M : K33BranchMinor G) (F : X → Set Y)
    (hdisj : ∀ i j, i ≠ j → Disjoint (F i) (F j))
    (hconn : ∀ i ⦃x y⦄, x ∈ F i → y ∈ F i →
      ∃ p : H.Walk x y, ∀ z ∈ p.support, z ∈ F i)
    (hedge : ∀ {i j}, G.Adj i j →
      ∃ x ∈ F i, ∃ y ∈ F j, H.Adj x y) :
    HasTopologicalMinor H K33 :=
  (M.liftConnectedFibers F hdisj hconn hedge).toTopologicalMinor

end K33BranchMinor
end GraphFormalization.TopologicalMinor

namespace GraphFormalization.TopologicalMinor
open _root_.SimpleGraph

/-- Replace every vertex by two connected ports. -/
def orderedPortExpansion (n : ℕ) : SimpleGraph (Fin n × Bool) where
  Adj a b := a ≠ b ∧ (a.1 = b.1 ∨
    ((cycleSquareGraph n).Adj a.1 b.1 ∧
      ((a.1 < b.1 ∧ a.2 = false ∧ b.2 = true) ∨
       (b.1 < a.1 ∧ a.2 = true ∧ b.2 = false))))
  symm := by
    intro a b h
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with h | ⟨hg, hs⟩
    · exact Or.inl h.symm
    · refine Or.inr ⟨hg.symm, ?_⟩
      rcases hs with ⟨hab, ha, hb⟩ | ⟨hba, ha, hb⟩
      · exact Or.inr ⟨hab, hb, ha⟩
      · exact Or.inl ⟨hba, hb, ha⟩
  loopless := ⟨by intro a h; exact h.1 rfl⟩

/-- An odd cycle square remains topologically nonplanar
after replacing every vertex by a two-port edge. -/
theorem orderedPortExpansion_hasTopologicalMinor_K33
    (n : ℕ) (hn : 7 ≤ n) (hodd : n % 2 = 1) :
    HasTopologicalMinor (orderedPortExpansion n) K33 := by
  classical
  let F : Fin n → Set (Fin n × Bool) := fun i => {z | z.1 = i}
  have hd : ∀ i j, i ≠ j → Disjoint (F i) (F j) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro z hi hj
    exact hij (hi.symm.trans hj)
  have hc : ∀ i ⦃x y⦄, x ∈ F i → y ∈ F i →
      ∃ p : (orderedPortExpansion n).Walk x y,
        ∀ z ∈ p.support, z ∈ F i := by
    intro i x y hx hy
    by_cases h : x = y
    · subst y
      refine ⟨.nil, ?_⟩
      intro z hz
      have he : z = x := by simpa using hz
      exact he.symm ▸ hx
    · have hxy : (orderedPortExpansion n).Adj x y :=
        ⟨h, Or.inl (hx.trans hy.symm)⟩
      refine ⟨hxy.toWalk, ?_⟩
      intro z hz
      have he : z = x ∨ z = y := by
        simpa [SimpleGraph.Adj.toWalk] using hz
      rcases he with rfl | rfl
      · exact hx
      · exact hy
  have he : ∀ {i j}, (cycleSquareGraph n).Adj i j →
      ∃ x ∈ F i, ∃ y ∈ F j,
        (orderedPortExpansion n).Adj x y := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | heq | hgt
    · refine ⟨(i, false), rfl, (j, true), rfl, ?_⟩
      exact ⟨by simp, Or.inr ⟨hij, Or.inl ⟨hlt, rfl, rfl⟩⟩⟩
    · exact (hij.ne heq).elim
    · refine ⟨(i, true), rfl, (j, false), rfl, ?_⟩
      exact ⟨by simp, Or.inr ⟨hij, Or.inr ⟨hgt, rfl, rfl⟩⟩⟩
  exact ((cycleSquare_K33_branchMinor n hn hodd).liftConnectedFibers
    F hd hc he).toTopologicalMinor

end GraphFormalization.TopologicalMinor

namespace GraphFormalization.TopologicalMinor

/-- A reusable branch-set model for an odd cycle square. -/
noncomputable def cycleSquareGraph_branchMinor_K33
    (n : ℕ) (hn : 7 ≤ n) (hodd : n % 2 = 1) :
    K33BranchMinor (cycleSquareGraph n) :=
  cycleSquare_K33_branchMinor n hn hodd

end GraphFormalization.TopologicalMinor

namespace GraphFormalization.CycleBridge.Cycle
open _root_.SimpleGraph GraphFormalization.TopologicalMinor

/-- A connected-fiber criterion for compressed chord graphs. -/
theorem overlapChordGraph_K33_of_square_fibers
    {n m : ℕ} [NeZero m] (hn : 7 ≤ n) (hodd : n % 2 = 1)
    (ru rv : Fin n → Fin m) (F : Fin n → Set (Fin m))
    (hdisj : ∀ i j, i ≠ j → Disjoint (F i) (F j))
    (hconn : ∀ i ⦃x y⦄, x ∈ F i → y ∈ F i →
      ∃ p : (overlapChordGraph ru rv).Walk x y,
        ∀ z ∈ p.support, z ∈ F i)
    (hedge : ∀ {i j}, (cycleSquareGraph n).Adj i j →
      ∃ x ∈ F i, ∃ y ∈ F j,
        (overlapChordGraph ru rv).Adj x y) :
    HasTopologicalMinor (overlapChordGraph ru rv) K33 :=
  ((cycleSquareGraph_branchMinor_K33 n hn hodd).liftConnectedFibers
    F hdisj hconn hedge).toTopologicalMinor

end GraphFormalization.CycleBridge.Cycle


/-! A controlled reduction for odd bridge-conflict cycles. -/
namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph GraphFormalization.TopologicalMinor
variable {V : Type u} {G : SimpleGraph V}

/-- After rerouting the cycle, the other routes retain disjoint interiors and meet
the new cycle only at their original endpoints. -/
def HasCleanOddConflictRerouting (C : Cycle G) : Prop :=
  ∃ (D : Cycle C.conflictGraph)
    (x y : Fin D.walk.length → V)
    (routes : ∀ k, (D.vertexAt k).Route (x k) (y k))
    (i j : Fin D.walk.length) (C' : Cycle G) (z : V),
    7 ≤ D.walk.length ∧ D.walk.length % 2 = 1 ∧
    D.walk.IsChordless ∧ i ≠ j ∧
    ¬ Disjoint ({x i, y i} : Set V) ({x j, y j} : Set V) ∧
    ¬ C.Alternates ({x i, y i} : Set V) ({x j, y j} : Set V) ∧
    z ∈ C.vertices ∧ z ∈ C'.vertices ∧
    (∀ k l, k ≠ l → Disjoint
      (internalVertexSet (routes k).walk)
      (internalVertexSet (routes l).walk)) ∧
    (∀ k, k ≠ i → k ≠ j →
      Disjoint (internalVertexSet (routes k).walk) C'.vertices) ∧
    (∀ k, k ≠ i → k ≠ j → ∀ w,
      w ∈ (routes k).walk.support → w ∈ C'.vertices →
      w = x k ∨ w = y k)

/-- Every chordless odd conflict cycle produces a Kuratowski subdivision
or a rerouting with controlled contacts with every surviving route. -/
theorem kuratowski_or_clean_rerouting_of_chordless_odd
    (C : Cycle G) (D : Cycle C.conflictGraph)
    (hD : D.walk.IsChordless) (hodd : D.walk.length % 2 = 1) :
    HasTopologicalMinor G K5 ∨ HasTopologicalMinor G K33 ∨
      HasCleanOddConflictRerouting C := by
  classical
  rcases C.odd_conflict_cycle_length_cases D hodd with h3 | h5 | hlong
  · rcases C.hasTopologicalMinor_K5_or_K33_of_chordless_conflict_C3 D hD h3 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rcases C.hasTopologicalMinor_K5_or_K33_of_chordless_conflict_C5 D hD h5 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · letI : NeZero D.walk.length := ⟨by omega⟩
    rcases C.hasTopologicalMinor_or_long_overlap_of_chordless_odd_conflict_cycle
      D hD hodd with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · obtain ⟨x, y, routes, hAlt, hInt, i, j, hij, his, hjs, hov⟩ := h
      obtain ⟨z, a, b, p, q, hi, _, _, _, hcyc, hz, _, _, hall, hcontact⟩ :=
        C.exists_long_overlap_rerouting_all_routes_clean
          hlong D.vertexAt x y routes hAlt hij his hjs hov
      let C' : Cycle G := ⟨a, p.append q, hcyc⟩
      have hnoalt : ¬ C.Alternates
          ({x i, y i} : Set V) ({x j, y j} : Set V) := by
        intro h
        rcases (hAlt i j hij).mp h with h | h
        · exact his h
        · exact hjs h
      have hzC : z ∈ C.vertices := by
        have hpair : z ∈ ({x i, y i} : Set V) := by rw [hi]; simp
        have he : z = x i ∨ z = y i := by simpa using hpair
        rcases he with h | h
        · exact h.symm ▸ (D.vertexAt i).attachments_subset (routes i).left_attachment
        · exact h.symm ▸ (D.vertexAt i).attachments_subset (routes i).right_attachment
      refine Or.inr (Or.inr ⟨D, x, y, routes, i, j, C', z,
        hlong, hodd, hD, hij, hov, hnoalt, hzC, ?_, hInt, ?_, ?_⟩)
      · exact (Walk.mem_support_append_iff p q).2 (Or.inl hz.1)
      · intro k hki hkj
        exact hall k hki hkj
      · intro k hki hkj w hw hwC
        exact ((hcontact k hki hkj w hw).mp hwC).2

/-- A cycle admits a two-side assignment, contains a forbidden subdivision,
or admits the controlled long odd-cycle rerouting described above. -/
theorem sideAssignment_or_kuratowski_or_clean_rerouting
    (C : Cycle G) :
    Nonempty C.SideAssignment ∨ HasTopologicalMinor G K5 ∨
      HasTopologicalMinor G K33 ∨ HasCleanOddConflictRerouting C := by
  rcases C.sideAssignment_or_odd_chordless_conflict_cycle with h | ⟨B, p, hp, hc, ho⟩
  · exact Or.inl h
  · let D : Cycle C.conflictGraph := ⟨B, p, hp⟩
    rcases C.kuratowski_or_clean_rerouting_of_chordless_odd D hc ho with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

/-- If forbidden subdivisions and a two-side assignment are all absent,
a controlled rerouting exists in the original host graph. -/
theorem clean_rerouting_of_no_sideAssignment_no_kuratowski
    (C : Cycle G) (hs : ¬ Nonempty C.SideAssignment)
    (h5 : ¬ HasTopologicalMinor G K5)
    (h33 : ¬ HasTopologicalMinor G K33) :
    HasCleanOddConflictRerouting C := by
  rcases C.sideAssignment_or_kuratowski_or_clean_rerouting with h | h | h | h
  · exact (hs h).elim
  · exact (h5 h).elim
  · exact (h33 h).elim
  · exact h

/-- A certified long odd conflict already prevents a bridge side assignment. -/
theorem HasCleanOddConflictRerouting.no_sideAssignment
    {C : Cycle G} (h : HasCleanOddConflictRerouting C) :
    ¬ Nonempty C.SideAssignment := by
  rintro ⟨s⟩
  obtain ⟨D, _, _, _, _, _, _, _, _, hodd, _⟩ := h
  have he := s.closedWalk_even D.walk
  omega

/-- Under the exclusion of Kuratowski subdivisions, failure of a side
assignment is equivalent to the existence of a controlled rerouting. -/
theorem no_sideAssignment_iff_clean_rerouting_of_no_kuratowski
    (C : Cycle G) (h5 : ¬ HasTopologicalMinor G K5)
    (h33 : ¬ HasTopologicalMinor G K33) :
    (¬ Nonempty C.SideAssignment) ↔ HasCleanOddConflictRerouting C := by
  constructor
  · intro hs
    exact C.clean_rerouting_of_no_sideAssignment_no_kuratowski hs h5 h33
  · exact HasCleanOddConflictRerouting.no_sideAssignment
end GraphFormalization.CycleBridge.Cycle


/-! Clean routes and surviving contacts after cycle rerouting. -/
namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph GraphFormalization.TopologicalMinor
variable {V : Type u} {G : SimpleGraph V}

/-- A simple connecting path whose only cycle vertices are its endpoints. -/
structure CycleAvoidingPath (C : Cycle G) (a b : V) where
  walk : G.Walk a b
  isPath : walk.IsPath
  endpoints_ne : a ≠ b
  left_mem : a ∈ C.vertices
  right_mem : b ∈ C.vertices
  internal_disjoint : Disjoint (internalVertexSet walk) C.vertices

namespace CycleAvoidingPath

/-- A clean path meets the cycle precisely at its two endpoints. -/
theorem mem_cycle_iff_endpoint
    {C : Cycle G} {a b w : V} (P : CycleAvoidingPath C a b)
    (hw : w ∈ P.walk.support) :
    w ∈ C.vertices ↔ w = a ∨ w = b := by
  constructor
  · intro hc
    by_cases ha : w = a
    · exact Or.inl ha
    by_cases hb : w = b
    · exact Or.inr hb
    exact (Set.disjoint_left.mp P.internal_disjoint
      ⟨hw, ha, hb⟩ hc).elim
  · rintro (rfl | rfl)
    · exact P.left_mem
    · exact P.right_mem

/-- An old bridge route becomes a clean path for a new cycle whenever
both endpoints survive and its interior avoids the new cycle. -/
theorem of_route {C C' : Cycle G} {B : C.Bridge} {a b : V}
    (R : B.Route a b)
    (ha : a ∈ C'.vertices) (hb : b ∈ C'.vertices)
    (hd : Disjoint (internalVertexSet R.walk) C'.vertices) :
    Nonempty (CycleAvoidingPath C' a b) := ⟨{
    walk := R.walk
    isPath := R.isPath
    endpoints_ne := R.endpoints_ne
    left_mem := ha
    right_mem := hb
    internal_disjoint := hd
  }⟩

end CycleAvoidingPath

/-- After controlled rerouting, surviving paths have exact cycle contacts,
avoid both cycles internally, and either retain both endpoints or lose one.
Common contacts of two surviving paths are precisely their common endpoints. -/
theorem HasCleanOddConflictRerouting.surviving_path_structure
    {C : Cycle G} (h : HasCleanOddConflictRerouting C) :
    ∃ (D : Cycle C.conflictGraph)
      (x y : Fin D.walk.length → V)
      (routes : ∀ k, (D.vertexAt k).Route (x k) (y k))
      (i j : Fin D.walk.length) (C' : Cycle G),
      (∀ k, k ≠ i → k ≠ j →
        Disjoint (internalVertexSet (routes k).walk)
          (C.vertices ∪ C'.vertices)) ∧
      (∀ k, k ≠ i → k ≠ j → ∀ w,
        w ∈ (routes k).walk.support →
        (w ∈ C'.vertices ↔
          (w = x k ∧ x k ∈ C'.vertices) ∨
          (w = y k ∧ y k ∈ C'.vertices))) ∧
      (∀ k, k ≠ i → k ≠ j →
        Nonempty (CycleAvoidingPath C' (x k) (y k)) ∨
          x k ∉ C'.vertices ∨ y k ∉ C'.vertices) ∧
      (∀ k l, k ≠ i → k ≠ j → l ≠ i → l ≠ j →
        ∀ w, w ∈ C'.vertices →
          (w ∈ (routes k).walk.support ∧
            w ∈ (routes l).walk.support ↔
            (w = x k ∨ w = y k) ∧
            (w = x l ∨ w = y l))) := by
  rcases h with ⟨D, x, y, routes, i, j, C', z,
    hn, hodd, hch, hij, hov, hnoalt, hzC, hzC',
    hInt, havoid, hcontact⟩
  refine ⟨D, x, y, routes, i, j, C', ?_, ?_, ?_, ?_⟩
  · intro k hki hkj
    apply Set.disjoint_left.mpr
    intro w hw hc
    rcases hc with hc | hc
    · exact (routes k).internal_not_on_cycle
        hw.1 hw.2.1 hw.2.2 hc
    · exact Set.disjoint_left.mp (havoid k hki hkj) hw hc
  · intro k hki hkj w hw
    constructor
    · intro hc
      rcases hcontact k hki hkj w hw hc with he | he
      · exact Or.inl ⟨he, he.symm ▸ hc⟩
      · exact Or.inr ⟨he, he.symm ▸ hc⟩
    · rintro (⟨rfl, hc⟩ | ⟨rfl, hc⟩)
      · exact hc
      · exact hc
  · intro k hki hkj
    by_cases hx : x k ∈ C'.vertices
    · by_cases hy : y k ∈ C'.vertices
      · exact Or.inl (CycleAvoidingPath.of_route
          (routes k) hx hy (havoid k hki hkj))
      · exact Or.inr (Or.inr hy)
    · exact Or.inr (Or.inl hx)
  · intro k l hki hkj hli hlj w hw
    constructor
    · rintro ⟨hk, hl⟩
      exact ⟨hcontact k hki hkj w hk hw,
        hcontact l hli hlj w hl hw⟩
    · rintro ⟨hk, hl⟩
      constructor
      · rcases hk with rfl | rfl
        · exact (routes k).walk.start_mem_support
        · exact (routes k).walk.end_mem_support
      · rcases hl with rfl | rfl
        · exact (routes l).walk.start_mem_support
        · exact (routes l).walk.end_mem_support

/-- Without forbidden subdivisions, a failed side assignment produces
a rerouted family in which every surviving path is clean or loses an endpoint. -/
theorem surviving_path_structure_of_no_kuratowski
    (C : Cycle G) (hs : ¬ Nonempty C.SideAssignment)
    (h5 : ¬ HasTopologicalMinor G K5)
    (h33 : ¬ HasTopologicalMinor G K33) :
    ∃ (D : Cycle C.conflictGraph)
      (x y : Fin D.walk.length → V)
      (_routes : ∀ k, (D.vertexAt k).Route (x k) (y k))
      (i j : Fin D.walk.length) (C' : Cycle G),
      ∀ k, k ≠ i → k ≠ j →
        Nonempty (CycleAvoidingPath C' (x k) (y k)) ∨
          x k ∉ C'.vertices ∨ y k ∉ C'.vertices := by
  obtain ⟨D, x, y, routes, i, j, C', _, _, hc, _⟩ :=
    (C.clean_rerouting_of_no_sideAssignment_no_kuratowski
      hs h5 h33).surviving_path_structure
  exact ⟨D, x, y, routes, i, j, C', hc⟩

end GraphFormalization.CycleBridge.Cycle


/-! Recovering bridge routes after rerouting a cycle. -/
namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph GraphFormalization.TopologicalMinor
variable {V : Type u} {G : SimpleGraph V}

namespace CycleAvoidingPath

/-- All internal vertices of a clean path belong to the same bridge interior. -/
theorem internal_vertices_same_bridge
    {C : Cycle G} {a b x y : V}
    (P : CycleAvoidingPath C a b)
    (hx : x ∈ internalVertexSet P.walk)
    (hy : y ∈ internalVertexSet P.walk)
    (B : C.Bridge) (hxB : x ∈ B.interior) :
    y ∈ B.interior := by
  obtain ⟨q, _, hq⟩ := P.isPath.exists_path_in_internal hx hy
  have havoid : ∀ z ∈ q.support, z ∉ B.attachments := by
    intro z hz hza
    exact Set.disjoint_left.mp P.internal_disjoint
      (hq z hz) (B.attachments_subset hza)
  exact B.walk_stays_in_interior q hxB havoid y q.end_mem_support

/-- A clean path with an internal vertex joins two attachments
of one bridge of the cycle. -/
theorem exists_bridge_route_of_internal
    {C : Cycle G} {a b x : V}
    (P : CycleAvoidingPath C a b)
    (hx : x ∈ internalVertexSet P.walk) :
    ∃ B : C.Bridge, Nonempty (B.Route a b) := by
  classical
  have hxC : x ∉ C.vertices := fun hc =>
    Set.disjoint_left.mp P.internal_disjoint hx hc
  let c := C.outsideGraph.connectedComponentMk ⟨x, hxC⟩
  let B : C.Bridge := .inr c
  have hxB : x ∈ B.interior := ⟨⟨x, hxC⟩,
      ConnectedComponent.connectedComponentMk_mem, rfl⟩
  obtain ⟨p, q, hsplit⟩ :=
    (Walk.mem_support_iff_exists_append).mp hx.1
  have hpq : (p.append q).IsPath := hsplit ▸ P.isPath
  have hpSub : ∀ z ∈ p.support, z ∈ P.walk.support := by
    intro z hz
    rw [hsplit]
    exact Walk.support_subset_support_append_left p q hz
  have hqSub : ∀ z ∈ q.support, z ∈ P.walk.support := by
    intro z hz
    rw [hsplit]
    exact Walk.support_subset_support_append_right p q hz
  have hbNotP : b ∉ p.support := by
    intro hz
    exact hpq.ne_of_mem_support_of_append
      hx.2.2.symm hz q.end_mem_support rfl
  have haNotQ : a ∉ q.support := by
    intro hz
    exact hpq.ne_of_mem_support_of_append
      hx.2.1.symm p.start_mem_support hz rfl
  have haB : a ∈ B.attachments := by
    obtain ⟨z, hz, hza⟩ :=
      B.walk_meets_attachment p.reverse hxB P.left_mem
    have hzP : z ∈ p.support := by
      simpa only [Walk.support_reverse, List.mem_reverse] using hz
    have hzC : z ∈ C.vertices := B.attachments_subset hza
    rcases (P.mem_cycle_iff_endpoint (hpSub z hzP)).mp hzC with he | he
    · exact he ▸ hza
    · exact (hbNotP (he ▸ hzP)).elim
  have hbB : b ∈ B.attachments := by
    obtain ⟨z, hz, hza⟩ :=
      B.walk_meets_attachment q hxB P.right_mem
    have hzC : z ∈ C.vertices := B.attachments_subset hza
    rcases (P.mem_cycle_iff_endpoint (hqSub z hz)).mp hzC with he | he
    · exact (haNotQ (he ▸ hz)).elim
    · exact he ▸ hza
  exact ⟨B, B.exists_route haB hbB P.endpoints_ne⟩

/-- A clean path either belongs to a bridge up to replacement
by a bridge route, or is a single edge of the cycle. -/
theorem exists_bridge_route_or_cycle_edge
    {C : Cycle G} {a b : V}
    (P : CycleAvoidingPath C a b) :
    (∃ B : C.Bridge, Nonempty (B.Route a b)) ∨
      s(a, b) ∈ C.edges := by
  classical
  by_cases hInt : ∃ x, x ∈ internalVertexSet P.walk
  · obtain ⟨x, hx⟩ := hInt
    exact Or.inl (P.exists_bridge_route_of_internal hx)
  · rcases P with ⟨p, hp, hne, ha, hb, hd⟩
    cases p with
    | nil =>
      exact (hne rfl).elim
    | @cons a c b hac q =>
      cases q with
      | nil =>
        by_cases hc : s(a, b) ∈ C.edges
        · exact Or.inr hc
        · let e : C.Chord := ⟨s(a, b), by
            refine ⟨hac, hc, ?_⟩
            intro z hz
            rcases Sym2.mem_iff.mp hz with he | he
            · exact he ▸ ha
            · exact he ▸ hb⟩
          let B : C.Bridge := .inl e
          have haB : a ∈ B.attachments := by
            change a ∈ s(a, b)
            exact Sym2.mem_mk_left a b
          have hbB : b ∈ B.attachments := by
            change b ∈ s(a, b)
            exact Sym2.mem_mk_right a b
          exact Or.inl ⟨B, B.exists_route haB hbB hne⟩
      | @cons c d b hcd r =>
        have hq : (Walk.cons hcd r).IsPath :=
          ((Walk.cons_isPath_iff hac _).mp hp).1
        have hcb : c ≠ b := by
          intro he
          subst c
          exact ((Walk.cons_isPath_iff hcd r).mp hq).2
            r.end_mem_support
        have hcI :
            c ∈ internalVertexSet
              (Walk.cons hac (Walk.cons hcd r)) := by
          refine ⟨?_, hac.ne.symm, hcb⟩
          exact List.mem_cons_of_mem _
            (Walk.cons hcd r).start_mem_support
        exact (hInt ⟨c, hcI⟩).elim

end CycleAvoidingPath

/-- Every surviving path whose endpoints remain on the new cycle
either yields a genuine new bridge route or is a cycle edge. -/
theorem HasCleanOddConflictRerouting.surviving_bridges_or_cycle_edges
    {C : Cycle G} (h : HasCleanOddConflictRerouting C) :
    ∃ (D : Cycle C.conflictGraph)
      (x y : Fin D.walk.length → V)
      (_routes : ∀ k, (D.vertexAt k).Route (x k) (y k))
      (i j : Fin D.walk.length) (C' : Cycle G),
      ∀ k, k ≠ i → k ≠ j →
        x k ∈ C'.vertices → y k ∈ C'.vertices →
        (∃ B : C'.Bridge, Nonempty (B.Route (x k) (y k))) ∨
          s(x k, y k) ∈ C'.edges := by
  rcases h with ⟨D, x, y, routes, i, j, C', z,
    hn, hodd, hch, hij, hov, hnoalt, hzC, hzC',
    hInt, havoid, hcontact⟩
  refine ⟨D, x, y, routes, i, j, C', ?_⟩
  intro k hki hkj hx hy
  obtain ⟨P⟩ := CycleAvoidingPath.of_route
    (routes k) hx hy (havoid k hki hkj)
  exact P.exists_bridge_route_or_cycle_edge

/-- In the absence of forbidden subdivisions, the failed side assignment
produces genuine new bridge routes or surviving cycle edges. -/
theorem surviving_bridges_or_cycle_edges_of_no_kuratowski
    (C : Cycle G) (hs : ¬ Nonempty C.SideAssignment)
    (h5 : ¬ HasTopologicalMinor G K5)
    (h33 : ¬ HasTopologicalMinor G K33) :
    ∃ (D : Cycle C.conflictGraph)
      (x y : Fin D.walk.length → V)
      (_routes : ∀ k, (D.vertexAt k).Route (x k) (y k))
      (i j : Fin D.walk.length) (C' : Cycle G),
      ∀ k, k ≠ i → k ≠ j →
        x k ∈ C'.vertices → y k ∈ C'.vertices →
        (∃ B : C'.Bridge, Nonempty (B.Route (x k) (y k))) ∨
          s(x k, y k) ∈ C'.edges :=
  (C.clean_rerouting_of_no_sideAssignment_no_kuratowski
    hs h5 h33).surviving_bridges_or_cycle_edges

end GraphFormalization.CycleBridge.Cycle


/-! Bridge merging under cycle rerouting. -/
namespace GraphFormalization.CycleBridge.Cycle.Bridge
universe u
open _root_.SimpleGraph
variable {V : Type u} {G : SimpleGraph V} {C : Cycle G}

/-- Two bridge interiors are connected outside the cycle exactly when
they belong to the same bridge. -/
theorem eq_iff_off_cycle_walk (B D : C.Bridge)
    {x y : V} (hx : x ∈ B.interior) (hy : y ∈ D.interior) :
    B = D ↔ ∃ p : G.Walk x y,
      ∀ z ∈ p.support, z ∉ C.vertices := by
  constructor
  · rintro rfl
    obtain ⟨p, hp⟩ := B.exists_interior_walk hx hy
    exact ⟨p, fun z hz => B.interior_not_on_cycle (hp z hz)⟩
  · rintro ⟨p, hp⟩
    have havoid : ∀ z ∈ p.support, z ∉ B.attachments := by
      intro z hz hza
      exact hp z hz (B.attachments_subset hza)
    exact eq_of_common_interior
      (B.walk_stays_in_interior p hx havoid y p.end_mem_support) hy

/-- A walk joining the interiors of different bridges must meet the
original cycle. -/
theorem exists_old_cycle_contact_of_distinct
    (B D : C.Bridge) (hBD : B ≠ D)
    {x y : V} (hx : x ∈ B.interior) (hy : y ∈ D.interior)
    (p : G.Walk x y) :
    ∃ z ∈ p.support, z ∈ C.vertices := by
  classical
  by_contra h
  have havoid : ∀ z ∈ p.support, z ∉ C.vertices := by
    intro z hz hc
    exact h ⟨z, hz, hc⟩
  exact hBD ((B.eq_iff_off_cycle_walk D hx hy).mpr ⟨p, havoid⟩)

/-- If two distinct old bridges merge into one new bridge, a connecting
path in the new bridge passes through a deleted old-cycle vertex. -/
theorem exists_deleted_old_cycle_vertex_of_merge
    {C C' : Cycle G} (B D : C.Bridge) (E : C'.Bridge)
    {x y : V} (hBD : B ≠ D)
    (hxB : x ∈ B.interior) (hyD : y ∈ D.interior)
    (hxE : x ∈ E.interior) (hyE : y ∈ E.interior) :
    ∃ p : G.Walk x y,
      (∀ w ∈ p.support, w ∈ E.interior) ∧
      ∃ z ∈ p.support, z ∈ C.vertices ∧ z ∉ C'.vertices := by
  obtain ⟨p, hp⟩ := E.exists_interior_walk hxE hyE
  obtain ⟨z, hz, hzC⟩ :=
    B.exists_old_cycle_contact_of_distinct D hBD hxB hyD p
  exact ⟨p, hp, z, hz, hzC,
    E.interior_not_on_cycle (hp z hz)⟩

end GraphFormalization.CycleBridge.Cycle.Bridge

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph GraphFormalization.TopologicalMinor
variable {V : Type u} {G : SimpleGraph V}

/-- All internal vertices of a simple path avoiding a cycle belong to
a unique bridge, even if neither endpoint remains on the cycle. -/
theorem exists_unique_bridge_for_path_interior
    (C : Cycle G) {a b : V} {p : G.Walk a b}
    (hp : p.IsPath)
    (havoid : Disjoint (internalVertexSet p) C.vertices)
    (hex : ∃ x, x ∈ internalVertexSet p) :
    ∃! B : C.Bridge,
      ∀ x ∈ internalVertexSet p, x ∈ B.interior := by
  classical
  obtain ⟨x, hx⟩ := hex
  have hxC : x ∉ C.vertices := fun hc =>
    Set.disjoint_left.mp havoid hx hc
  let c := C.outsideGraph.connectedComponentMk ⟨x, hxC⟩
  let B : C.Bridge := .inr c
  have hxB : x ∈ B.interior :=
    ⟨⟨x, hxC⟩, ConnectedComponent.connectedComponentMk_mem, rfl⟩
  refine ⟨B, ?_, ?_⟩
  · intro y hy
    obtain ⟨q, _, hq⟩ := hp.exists_path_in_internal hx hy
    have hqavoid : ∀ z ∈ q.support, z ∉ B.attachments := by
      intro z hz hza
      exact Set.disjoint_left.mp havoid
        (hq z hz) (B.attachments_subset hza)
    exact B.walk_stays_in_interior q hxB hqavoid
      y q.end_mem_support
  · intro D hD
    exact Bridge.eq_of_common_interior (hD x hx) hxB

/-- Every surviving route with a nonempty interior belongs internally
to a unique bridge of the new cycle, regardless of endpoint loss. -/
theorem HasCleanOddConflictRerouting.surviving_internal_bridge_unique
    {C : Cycle G} (h : HasCleanOddConflictRerouting C) :
    ∃ (D : Cycle C.conflictGraph)
      (x y : Fin D.walk.length → V)
      (routes : ∀ k, (D.vertexAt k).Route (x k) (y k))
      (i j : Fin D.walk.length) (C' : Cycle G),
      ∀ k, k ≠ i → k ≠ j →
        (∃ w, w ∈ internalVertexSet (routes k).walk) →
        ∃! E : C'.Bridge,
          ∀ w ∈ internalVertexSet (routes k).walk,
            w ∈ E.interior := by
  rcases h with ⟨D, x, y, routes, i, j, C', z,
    hn, hodd, hch, hij, hov, hnoalt, hzC, hzC',
    hInt, havoid, hcontact⟩
  refine ⟨D, x, y, routes, i, j, C', ?_⟩
  intro k hki hkj hex
  exact C'.exists_unique_bridge_for_path_interior
    (routes k).isPath (havoid k hki hkj) hex

/-- If two different surviving old bridges acquire internal vertices
in the same new bridge, the new bridge contains a path passing through
a vertex deleted from the old cycle. -/
theorem HasCleanOddConflictRerouting.merged_survivors_meet_deleted_cycle
    {C : Cycle G} (h : HasCleanOddConflictRerouting C) :
    ∃ (D : Cycle C.conflictGraph)
      (x y : Fin D.walk.length → V)
      (routes : ∀ k, (D.vertexAt k).Route (x k) (y k))
      (i j : Fin D.walk.length) (C' : Cycle G),
      ∀ k l, k ≠ l → k ≠ i → k ≠ j →
        l ≠ i → l ≠ j →
        ∀ (E : C'.Bridge) (u v : V),
          u ∈ internalVertexSet (routes k).walk →
          v ∈ internalVertexSet (routes l).walk →
          u ∈ E.interior → v ∈ E.interior →
          ∃ p : G.Walk u v,
            (∀ w ∈ p.support, w ∈ E.interior) ∧
            ∃ z ∈ p.support,
              z ∈ C.vertices ∧ z ∉ C'.vertices := by
  rcases h with ⟨D, x, y, routes, i, j, C', z,
    hn, hodd, hch, hij, hov, hnoalt, hzC, hzC',
    hInt, havoid, hcontact⟩
  refine ⟨D, x, y, routes, i, j, C', ?_⟩
  intro k l hkl hki hkj hli hlj E u v hu hv huE hvE
  have hBD : D.vertexAt k ≠ D.vertexAt l :=
    fun he => hkl (D.vertexAt.injective he)
  have huB : u ∈ (D.vertexAt k).interior :=
    (routes k).internal_mem u hu.1 hu.2.1 hu.2.2
  have hvD : v ∈ (D.vertexAt l).interior :=
    (routes l).internal_mem v hv.1 hv.2.1 hv.2.2
  exact Bridge.exists_deleted_old_cycle_vertex_of_merge
    (D.vertexAt k) (D.vertexAt l) E
    hBD huB hvD huE hvE

end GraphFormalization.CycleBridge.Cycle


/-! Deleted attachments and connecting paths under bridge merging. -/
namespace GraphFormalization.CycleBridge.Cycle.Bridge
universe u
open _root_.SimpleGraph
variable {V : Type u} {G : SimpleGraph V}

/-- When two old bridges merge, each old bridge has an attachment
inside the interior of the new bridge. -/
theorem merged_bridges_have_deleted_attachments
    {C C' : Cycle G} (B D : C.Bridge) (E : C'.Bridge)
    {x y : V} (hBD : B ≠ D)
    (hxB : x ∈ B.interior) (hyD : y ∈ D.interior)
    (hxE : x ∈ E.interior) (hyE : y ∈ E.interior) :
    ∃ a b : V, a ∈ B.attachments ∧ b ∈ D.attachments ∧
      a ∈ E.interior ∧ b ∈ E.interior := by
  obtain ⟨p, hp⟩ := E.exists_interior_walk hxE hyE
  obtain ⟨z, hz, hzC⟩ :=
    B.exists_old_cycle_contact_of_distinct D hBD hxB hyD p
  obtain ⟨r, s, hrs⟩ :=
    (Walk.mem_support_iff_exists_append).mp hz
  have hrE : ∀ w ∈ r.support, w ∈ E.interior := by
    intro w hw
    apply hp
    rw [hrs]
    exact (Walk.mem_support_append_iff r s).2 (Or.inl hw)
  have hsE : ∀ w ∈ s.support, w ∈ E.interior := by
    intro w hw
    apply hp
    rw [hrs]
    exact (Walk.mem_support_append_iff r s).2 (Or.inr hw)
  obtain ⟨a, haR, haB⟩ := B.walk_meets_attachment r hxB hzC
  obtain ⟨b, hbS, hbD⟩ :=
    D.walk_meets_attachment s.reverse hyD hzC
  have hbS' : b ∈ s.support := by
    simpa only [Walk.support_reverse, List.mem_reverse] using hbS
  exact ⟨a, b, haB, hbD, hrE a haR, hsE b hbS'⟩

/-- Two merged bridges either share a deleted attachment, or their
deleted attachments are joined by a simple path inside the new bridge. -/
theorem merged_bridges_have_deleted_connector
    {C C' : Cycle G} (B D : C.Bridge) (E : C'.Bridge)
    {x y : V} (hBD : B ≠ D)
    (hxB : x ∈ B.interior) (hyD : y ∈ D.interior)
    (hxE : x ∈ E.interior) (hyE : y ∈ E.interior) :
    ∃ a ∈ B.attachments, ∃ b ∈ D.attachments,
      a ∉ C'.vertices ∧ b ∉ C'.vertices ∧
      (a = b ∨ ∃ p : G.Walk a b,
        p.IsPath ∧ ∀ w ∈ p.support, w ∈ E.interior) := by
  classical
  obtain ⟨a, b, haB, hbD, haE, hbE⟩ :=
    merged_bridges_have_deleted_attachments
      B D E hBD hxB hyD hxE hyE
  refine ⟨a, haB, b, hbD,
    E.interior_not_on_cycle haE,
    E.interior_not_on_cycle hbE, ?_⟩
  by_cases hab : a = b
  · exact Or.inl hab
  · obtain ⟨p, hp⟩ := E.exists_interior_walk haE hbE
    refine Or.inr ⟨p.toPath.val, p.toPath.property, ?_⟩
    intro w hw
    exact hp w (Walk.support_toPath_subset p hw)

/-- A bridge whose every attachment survives on the new cycle
cannot merge with a different old bridge. -/
theorem distinct_new_bridges_of_retained_attachments
    {C C' : Cycle G} (B D : C.Bridge)
    (E F : C'.Bridge) {x y : V}
    (hBD : B ≠ D)
    (hkeep : B.attachments ⊆ C'.vertices)
    (hxB : x ∈ B.interior) (hyD : y ∈ D.interior)
    (hxE : x ∈ E.interior) (hyF : y ∈ F.interior) :
    E ≠ F := by
  intro hEF
  subst F
  obtain ⟨a, haB, b, hbD, haNot, hbNot, _⟩ :=
    merged_bridges_have_deleted_connector
      B D E hBD hxB hyD hxE hyF
  exact haNot (hkeep haB)

end GraphFormalization.CycleBridge.Cycle.Bridge

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph GraphFormalization.TopologicalMinor
variable {V : Type u} {G : SimpleGraph V}

/-- Merged surviving routes expose deleted old attachments, either
coincident or connected inside one new bridge. -/
theorem HasCleanOddConflictRerouting.survivor_merge_connector
    {C : Cycle G} (h : HasCleanOddConflictRerouting C) :
    ∃ (D : Cycle C.conflictGraph)
      (x y : Fin D.walk.length → V)
      (routes : ∀ k, (D.vertexAt k).Route (x k) (y k))
      (i j : Fin D.walk.length) (C' : Cycle G),
      ∀ k l, k ≠ l → k ≠ i → k ≠ j →
        l ≠ i → l ≠ j →
        ∀ (E : C'.Bridge) (u v : V),
          u ∈ internalVertexSet (routes k).walk →
          v ∈ internalVertexSet (routes l).walk →
          u ∈ E.interior → v ∈ E.interior →
          ∃ a ∈ (D.vertexAt k).attachments,
            ∃ b ∈ (D.vertexAt l).attachments,
              a ∉ C'.vertices ∧ b ∉ C'.vertices ∧
              (a = b ∨ ∃ p : G.Walk a b,
                p.IsPath ∧
                ∀ w ∈ p.support, w ∈ E.interior) := by
  rcases h with ⟨D, x, y, routes, i, j, C', z,
    hn, hodd, hch, hij, hov, hnoalt, hzC, hzC',
    hInt, havoid, hcontact⟩
  refine ⟨D, x, y, routes, i, j, C', ?_⟩
  intro k l hkl hki hkj hli hlj E u v hu hv huE hvE
  have hBD : D.vertexAt k ≠ D.vertexAt l :=
    fun he => hkl (D.vertexAt.injective he)
  have huB : u ∈ (D.vertexAt k).interior :=
    (routes k).internal_mem u hu.1 hu.2.1 hu.2.2
  have hvD : v ∈ (D.vertexAt l).interior :=
    (routes l).internal_mem v hv.1 hv.2.1 hv.2.2
  exact Bridge.merged_bridges_have_deleted_connector
    (D.vertexAt k) (D.vertexAt l) E
    hBD huB hvD huE hvE

end GraphFormalization.CycleBridge.Cycle


/-! First-contact paths for merged bridges. -/
namespace GraphFormalization.CycleBridge.Cycle.Bridge
universe u
open _root_.SimpleGraph
variable {V : Type u} {G : SimpleGraph V}

/-- Starting inside an old bridge, the first contact with the old
cycle is an attachment of that bridge. The initial segment stays
inside the new bridge and has no earlier old-cycle contact. -/
theorem exists_first_attachment_inside_new_bridge
    {C C' : Cycle G} (B : C.Bridge) (E : C'.Bridge)
    {x y : V} (hx : x ∈ B.interior) (hy : y ∈ C.vertices)
    (p : G.Walk x y) (hp : p.IsPath)
    (hE : ∀ w ∈ p.support, w ∈ E.interior) :
    ∃ a ∈ B.attachments, ∃ r : G.Walk x a,
      r.IsPath ∧
      (∀ w ∈ r.support, w ∈ E.interior) ∧
      (∀ w ∈ r.support, w ∈ C.vertices → w = a) ∧
      (∀ w ∈ r.support, w ∈ p.support) := by
  classical
  obtain ⟨a, haC, r, t, hpt, hfirst⟩ :=
    p.exists_first_intersection C.vertices hy
  obtain ⟨b, hbR, hbB⟩ :=
    B.walk_meets_attachment r hx haC
  have hba : b = a :=
    hfirst b hbR (B.attachments_subset hbB)
  have haB : a ∈ B.attachments := by
    simpa only [hba] using hbB
  have hrPath : r.IsPath := (hpt ▸ hp).of_append_left
  refine ⟨a, haB, r, hrPath, ?_, hfirst, ?_⟩
  · intro w hw
    apply hE
    rw [hpt]
    exact (Walk.mem_support_append_iff r t).2 (Or.inl hw)
  · intro w hw
    rw [hpt]
    exact (Walk.mem_support_append_iff r t).2 (Or.inl hw)

/-- If two distinct old bridges merge inside a new bridge, one can
extract two simple first-contact paths. Any common vertex of the
two paths is necessarily their common old attachment. -/
theorem merged_bridges_have_clean_first_contact_legs
    {C C' : Cycle G} (B D : C.Bridge) (E : C'.Bridge)
    {x y : V} (hBD : B ≠ D)
    (hxB : x ∈ B.interior) (hyD : y ∈ D.interior)
    (hxE : x ∈ E.interior) (hyE : y ∈ E.interior) :
    ∃ a ∈ B.attachments, ∃ b ∈ D.attachments,
      a ∉ C'.vertices ∧ b ∉ C'.vertices ∧
      ∃ ra : G.Walk x a, ∃ rb : G.Walk y b,
        ra.IsPath ∧ rb.IsPath ∧
        (∀ w ∈ ra.support, w ∈ E.interior) ∧
        (∀ w ∈ rb.support, w ∈ E.interior) ∧
        (∀ w ∈ ra.support, w ∈ C.vertices → w = a) ∧
        (∀ w ∈ rb.support, w ∈ C.vertices → w = b) ∧
        (∀ w, w ∈ ra.support → w ∈ rb.support →
          w = a ∧ w = b) := by
  classical
  obtain ⟨p₀, hp₀⟩ := E.exists_interior_walk hxE hyE
  let p : G.Walk x y := p₀.toPath.val
  have hpPath : p.IsPath := p₀.toPath.property
  have hpE : ∀ w ∈ p.support, w ∈ E.interior := by
    intro w hw
    exact hp₀ w (Walk.support_toPath_subset p₀ hw)
  obtain ⟨z, hzP, hzC⟩ :=
    B.exists_old_cycle_contact_of_distinct D hBD hxB hyD p
  obtain ⟨r, s, hrs⟩ :=
    (Walk.mem_support_iff_exists_append).mp hzP
  have hrsPath : (r.append s).IsPath := hrs ▸ hpPath
  have hrPath : r.IsPath := hrsPath.of_append_left
  have hsPath : s.reverse.IsPath :=
    hrsPath.of_append_right.reverse
  have hrE : ∀ w ∈ r.support, w ∈ E.interior := by
    intro w hw
    apply hpE
    rw [hrs]
    exact (Walk.mem_support_append_iff r s).2 (Or.inl hw)
  have hsE : ∀ w ∈ s.support, w ∈ E.interior := by
    intro w hw
    apply hpE
    rw [hrs]
    exact (Walk.mem_support_append_iff r s).2 (Or.inr hw)
  have hsRevE :
      ∀ w ∈ s.reverse.support, w ∈ E.interior := by
    intro w hw
    apply hsE
    simpa only [Walk.support_reverse, List.mem_reverse] using hw
  obtain ⟨a, haB, ra, hraPath, hraE, hraFirst, hraSub⟩ :=
    B.exists_first_attachment_inside_new_bridge
      E hxB hzC r hrPath hrE
  obtain ⟨b, hbD, rb, hrbPath, hrbE, hrbFirst, hrbSub⟩ :=
    D.exists_first_attachment_inside_new_bridge
      E hyD hzC s.reverse hsPath hsRevE
  refine ⟨a, haB, b, hbD,
    E.interior_not_on_cycle (hraE a ra.end_mem_support),
    E.interior_not_on_cycle (hrbE b rb.end_mem_support),
    ra, rb, hraPath, hrbPath, hraE, hrbE,
    hraFirst, hrbFirst, ?_⟩
  intro w hwRa hwRb
  have hwR : w ∈ r.support := hraSub w hwRa
  have hwS : w ∈ s.support := by
    have h := hrbSub w hwRb
    simpa only [Walk.support_reverse, List.mem_reverse] using h
  have hwz : w = z := by
    by_contra hne
    exact hrsPath.ne_of_mem_support_of_append
      hne hwR hwS rfl
  have hwC : w ∈ C.vertices := by
    rw [hwz]
    exact hzC
  exact ⟨hraFirst w hwRa hwC, hrbFirst w hwRb hwC⟩

/-- If the old bridges have disjoint attachment sets, their two
first-contact paths are completely vertex-disjoint. -/
theorem merged_bridges_have_disjoint_first_contact_legs
    {C C' : Cycle G} (B D : C.Bridge) (E : C'.Bridge)
    {x y : V} (hBD : B ≠ D)
    (hdisj : Disjoint B.attachments D.attachments)
    (hxB : x ∈ B.interior) (hyD : y ∈ D.interior)
    (hxE : x ∈ E.interior) (hyE : y ∈ E.interior) :
    ∃ a ∈ B.attachments, ∃ b ∈ D.attachments,
      a ≠ b ∧ a ∉ C'.vertices ∧ b ∉ C'.vertices ∧
      ∃ ra : G.Walk x a, ∃ rb : G.Walk y b,
        ra.IsPath ∧ rb.IsPath ∧
        (∀ w ∈ ra.support, w ∈ E.interior) ∧
        (∀ w ∈ rb.support, w ∈ E.interior) ∧
        Disjoint {w : V | w ∈ ra.support}
          {w : V | w ∈ rb.support} := by
  obtain ⟨a, haB, b, hbD, haNot, hbNot,
    ra, rb, hraPath, hrbPath, hraE, hrbE, _, _, hmeet⟩ :=
    merged_bridges_have_clean_first_contact_legs
      B D E hBD hxB hyD hxE hyE
  have hab : a ≠ b := by
    intro h
    exact Set.disjoint_left.mp hdisj haB (h.symm ▸ hbD)
  refine ⟨a, haB, b, hbD, hab, haNot, hbNot,
    ra, rb, hraPath, hrbPath, hraE, hrbE, ?_⟩
  apply Set.disjoint_left.mpr
  intro w hwRa hwRb
  obtain ⟨hwa, hwb⟩ := hmeet w hwRa hwRb
  exact hab (hwa.symm.trans hwb)

end GraphFormalization.CycleBridge.Cycle.Bridge


/-! First-contact legs inside their original bridges. -/
namespace GraphFormalization.CycleBridge.Cycle.Bridge
universe u
open _root_.SimpleGraph
variable {V : Type u} {G : SimpleGraph V}

/-- Before its first contact with the cycle, a simple path starting
inside a bridge remains in that bridge's interior. -/
theorem first_contact_leg_stays_in_old_bridge
    {C : Cycle G} (B : C.Bridge) {x a : V}
    (hx : x ∈ B.interior) (r : G.Walk x a)
    (hr : r.IsPath)
    (hfirst : ∀ w ∈ r.support, w ∈ C.vertices → w = a) :
    ∀ w ∈ r.support, w ≠ a → w ∈ B.interior := by
  intro w hw hwa
  obtain ⟨p, q, hpq⟩ :=
    (Walk.mem_support_iff_exists_append).mp hw
  have hpqPath : (p.append q).IsPath := hpq ▸ hr
  have haNotP : a ∉ p.support := by
    intro haP
    exact hpqPath.ne_of_mem_support_of_append
      hwa.symm haP q.end_mem_support rfl
  have hpAvoid : ∀ z ∈ p.support, z ∉ B.attachments := by
    intro z hz hzB
    have hzR : z ∈ r.support := by
      rw [hpq]
      exact (Walk.mem_support_append_iff p q).2 (Or.inl hz)
    have hza : z = a :=
      hfirst z hzR (B.attachments_subset hzB)
    exact haNotP (hza ▸ hz)
  exact B.walk_stays_in_interior
    p hx hpAvoid w p.end_mem_support

/-- First-contact legs obtained from two merged old bridges remain
in their respective old interiors until their terminal attachments.
They also stay inside the new bridge and have disjoint edge sets. -/
theorem merged_bridges_have_separated_old_legs
    {C C' : Cycle G} (B D : C.Bridge) (E : C'.Bridge)
    {x y : V} (hBD : B ≠ D)
    (hxB : x ∈ B.interior) (hyD : y ∈ D.interior)
    (hxE : x ∈ E.interior) (hyE : y ∈ E.interior) :
    ∃ a ∈ B.attachments, ∃ b ∈ D.attachments,
      a ∉ C'.vertices ∧ b ∉ C'.vertices ∧
      ∃ ra : G.Walk x a, ∃ rb : G.Walk y b,
        ra.IsPath ∧ rb.IsPath ∧
        (∀ w ∈ ra.support, w ≠ a → w ∈ B.interior) ∧
        (∀ w ∈ rb.support, w ≠ b → w ∈ D.interior) ∧
        (∀ w ∈ ra.support, w ∈ E.interior) ∧
        (∀ w ∈ rb.support, w ∈ E.interior) ∧
        Disjoint
          {e : Sym2 V | e ∈ ra.edges}
          {e : Sym2 V | e ∈ rb.edges} := by
  classical
  obtain ⟨a, haB, b, hbD, haNot, hbNot,
    ra, rb, hraPath, hrbPath, hraE, hrbE,
    hraFirst, hrbFirst, hmeet⟩ :=
      merged_bridges_have_clean_first_contact_legs
        B D E hBD hxB hyD hxE hyE
  have hraOld :
      ∀ w ∈ ra.support, w ≠ a → w ∈ B.interior :=
    B.first_contact_leg_stays_in_old_bridge
      hxB ra hraPath hraFirst
  have hrbOld :
      ∀ w ∈ rb.support, w ≠ b → w ∈ D.interior :=
    D.first_contact_leg_stays_in_old_bridge
      hyD rb hrbPath hrbFirst
  refine ⟨a, haB, b, hbD, haNot, hbNot,
    ra, rb, hraPath, hrbPath,
    hraOld, hrbOld, hraE, hrbE, ?_⟩
  apply Set.disjoint_left.mpr
  intro e heRa heRb
  induction e using Sym2.inductionOn with
  | hf u v =>
    have hu := hmeet u
      (ra.fst_mem_support_of_mem_edges heRa)
      (rb.fst_mem_support_of_mem_edges heRb)
    have hv := hmeet v
      (ra.snd_mem_support_of_mem_edges heRa)
      (rb.snd_mem_support_of_mem_edges heRb)
    exact (ra.adj_of_mem_edges heRa).ne
      (hu.1.trans hv.1.symm)

end GraphFormalization.CycleBridge.Cycle.Bridge

/-! ## From a finite chord obstruction to a bridge-conflict alternative -/
namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph GraphFormalization.TopologicalMinor
variable {V : Type u} {G : SimpleGraph V}

/-- The general finite odd-chord obstruction implies the
bridge-side-assignment alternative needed for Kuratowski's theorem. -/
theorem sideAssignment_or_kuratowski_of_finite_obstruction
    (C : Cycle G)
    (hfinite :
      ∀ (n m : ℕ) [NeZero n] [NeZero m],
        7 ≤ n → n % 2 = 1 → 2 ≤ m →
        (ru rv : Fin n → Fin m) →
        (∀ i, ru i ≠ rv i) →
        (∀ t : Fin m, ∃ k : Fin n,
          t = ru k ∨ t = rv k) →
        (∀ i j, i ≠ j →
          (endpointCross (ru i) (rv i) (ru j) (rv j) ↔
            finRotate n i = j ∨ finRotate n j = i)) →
        (HasTopologicalMinor (overlapChordGraph ru rv) K5 ∨
         HasTopologicalMinor (overlapChordGraph ru rv) K33)) :
    Nonempty C.SideAssignment ∨
      HasTopologicalMinor G K5 ∨
      HasTopologicalMinor G K33 := by
  rcases C.sideAssignment_or_odd_chordless_conflict_cycle with
    h | ⟨B, p, hp, hc, ho⟩
  · exact Or.inl h
  · let D : Cycle C.conflictGraph := ⟨B, p, hp⟩
    rcases C.odd_chordless_conflict_cycle_obstruction_of_finite
      hfinite D hc ho with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

end GraphFormalization.CycleBridge.Cycle


/-! ## Finite chord models for Kuratowski obstructions -/
namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph GraphFormalization.TopologicalMinor
variable {V : Type u} {G : SimpleGraph V}

/-- The finite cyclic graph with selected chords, including shared endpoints. -/
def finiteOverlapChordGraph {n m : ℕ} [NeZero m]
    (ru rv : Fin n → Fin m) : SimpleGraph (Fin m) :=
  overlapChordGraph ru rv

/-- Strict interleaving of two unordered endpoint pairs. -/
def finiteEndpointCross {α : Type*} [LinearOrder α]
    (a b c d : α) : Prop := endpointCross a b c d


/-- A long odd chord configuration gives a K₃,₃ subdivision or an overlap of
nonconsecutive chord pairs. -/
theorem finiteOddChord_K33_or_nonconsecutive_overlap
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (hodd : n % 2 = 1)
    (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcover : ∀ t : Fin m, ∃ i : Fin n, t = ru i ∨ t = rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i)) :
    HasTopologicalMinor (finiteOverlapChordGraph ru rv) K33 ∨
      ∃ i j : Fin n, i ≠ j ∧
        finRotate n i ≠ j ∧ finRotate n j ≠ i ∧
        (ru i = ru j ∨ ru i = rv j ∨
          rv i = ru j ∨ rv i = rv j) := by
  classical
  have hcross' : ∀ i j, i ≠ j →
      (endpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i) := by
    intro i j hij
    exact hcross i j hij
  by_cases hsep : ∀ i j : Fin n, i ≠ j →
      Disjoint ({ru i, rv i} : Set (Fin m))
        ({ru j, rv j} : Set (Fin m))
  · have hru : Function.Injective ru := by
      intro i j he
      by_contra hij
      have hi : ru i ∈ ({ru i, rv i} : Set (Fin m)) := by
        simp
      have hj : ru i ∈ ({ru j, rv j} : Set (Fin m)) := by
        simp [he]
      exact (Set.disjoint_left.mp (hsep i j hij) hi hj).elim

    have hrv : Function.Injective rv := by
      intro i j he
      by_contra hij
      have hi : rv i ∈ ({ru i, rv i} : Set (Fin m)) := by
        simp
      have hj : rv i ∈ ({ru j, rv j} : Set (Fin m)) := by
        simp [he]
      exact (Set.disjoint_left.mp (hsep i j hij) hi hj).elim

    have hruv : ∀ i j, ru i ≠ rv j := by
      intro i j he
      by_cases hij : i = j
      · subst j
        exact hne i he
      · have hi : ru i ∈ ({ru i, rv i} : Set (Fin m)) := by
          simp
        have hj : ru i ∈ ({ru j, rv j} : Set (Fin m)) := by
          simp [he]
        exact (Set.disjoint_left.mp (hsep i j hij) hi hj).elim

    exact Or.inl (overlapChordGraph_K33_of_separated
      hn hodd ru rv hcover hru hrv hruv hcross')

  · push Not at hsep
    obtain ⟨i, j, hij, hov⟩ := hsep
    have his : finRotate n i ≠ j := by
      intro he
      exact hov (Cycle.endpointCross_disjoint_pairs
        ((hcross' i j hij).2 (Or.inl he)))
    have hjs : finRotate n j ≠ i := by
      intro he
      exact hov (Cycle.endpointCross_disjoint_pairs
        ((hcross' i j hij).2 (Or.inr he)))
    exact Or.inr ⟨i, j, hij, his, hjs,
      exists_common_endpoint_of_not_disjoint_pair hov⟩


/-- With K3,3 excluded, every long odd chord diagram must have a
nonconsecutive endpoint identification. -/
theorem finiteOddChord_nonconsecutive_overlap_of_no_K33
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (hodd : n % 2 = 1)
    (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcover : ∀ t : Fin m, ∃ i : Fin n, t = ru i ∨ t = rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    (h33 : ¬ HasTopologicalMinor (finiteOverlapChordGraph ru rv) K33) :
    ∃ i j : Fin n, i ≠ j ∧
      finRotate n i ≠ j ∧ finRotate n j ≠ i ∧
      (ru i = ru j ∨ ru i = rv j ∨
        rv i = ru j ∨ rv i = rv j) := (finiteOddChord_K33_or_nonconsecutive_overlap
    hn hodd ru rv hne hcover hcross).resolve_left h33

/-- It suffices to prove the finite obstruction only for diagrams with
nonconsecutive shared endpoints; the separated case is already closed. -/
theorem sideAssignment_or_kuratowski_of_shared_overlap
    (C : Cycle G)
    (hshared :
      ∀ (n m : ℕ) [NeZero n] [NeZero m],
        7 ≤ n → n % 2 = 1 → 2 ≤ m →
        (ru rv : Fin n → Fin m) →
        (∀ i, ru i ≠ rv i) →
        (∀ t : Fin m, ∃ i : Fin n, t = ru i ∨ t = rv i) →
        (∀ i j, i ≠ j →
          (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
            finRotate n i = j ∨ finRotate n j = i)) →
        (∃ i j : Fin n, i ≠ j ∧
          finRotate n i ≠ j ∧ finRotate n j ≠ i ∧
          (ru i = ru j ∨ ru i = rv j ∨
            rv i = ru j ∨ rv i = rv j)) →
        (HasTopologicalMinor (finiteOverlapChordGraph ru rv) K5 ∨
         HasTopologicalMinor (finiteOverlapChordGraph ru rv) K33)) :
    Nonempty C.SideAssignment ∨
      HasTopologicalMinor G K5 ∨ HasTopologicalMinor G K33 := by
  apply C.sideAssignment_or_kuratowski_of_finite_obstruction
  intro n m hn0 hm0 hn hodd hm ru rv hne hcover hcross
  have hcross' : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i) := by
    intro i j hij
    exact hcross i j hij
  rcases finiteOddChord_K33_or_nonconsecutive_overlap
      hn hodd ru rv hne hcover hcross' with hk | hov
  · exact Or.inr hk
  · exact hshared n m hn hodd hm ru rv hne hcover hcross' hov

end GraphFormalization.CycleBridge.Cycle


/-! Normalizing shared endpoints in long odd chord configurations. -/
namespace GraphFormalization.CycleBridge.Cycle

open _root_.SimpleGraph GraphFormalization.TopologicalMinor

/-- Two distinct chords sharing an endpoint have a three-vertex
normal form with exactly one common endpoint. -/
theorem finiteOddChord_shared_endpoint_normal_form
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n)
    (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    {i j : Fin n} (hij : i ≠ j)
    (hov : ru i = ru j ∨ ru i = rv j ∨
      rv i = ru j ∨ rv i = rv j) :
    ∃ z a b : Fin m,
      ({ru i, rv i} : Set (Fin m)) = {z, a} ∧
      ({ru j, rv j} : Set (Fin m)) = {z, b} ∧
      z ≠ a ∧ z ≠ b ∧ a ≠ b := by
  classical
  have hcross' : ∀ k l, k ≠ l →
      (endpointCross (ru k) (rv k) (ru l) (rv l) ↔
        finRotate n k = l ∨ finRotate n l = k) := by
    intro k l hkl
    exact hcross k l hkl
  have hdistinct :
      ({ru i, rv i} : Set (Fin m)) ≠
        ({ru j, rv j} : Set (Fin m)) :=
    Cycle.long_overlap_distinct_endpoint_pairs
      hn ru rv hne hcross' hij
  rcases hov with hxx | hxy | hyx | hyy
  · refine ⟨ru i, rv i, rv j, rfl, ?_, hne i, ?_, ?_⟩
    · simp only [hxx]
    · intro h
      exact hne j (hxx.symm.trans h)
    · intro h
      apply hdistinct
      simp only [hxx, h]
  · refine ⟨ru i, rv i, ru j, rfl, ?_, hne i, ?_, ?_⟩
    · calc
        ({ru j, rv j} : Set (Fin m)) = {rv j, ru j} :=
          Set.pair_comm _ _
        _ = {ru i, ru j} := by rw [hxy]
    · intro h
      exact hne j (h.symm.trans hxy)
    · intro h
      apply hdistinct
      calc
        ({ru i, rv i} : Set (Fin m)) = {rv j, ru j} := by
          rw [hxy, h]
        _ = {ru j, rv j} := Set.pair_comm _ _
  · refine ⟨rv i, ru i, rv j, Set.pair_comm _ _, ?_,
      (hne i).symm, ?_, ?_⟩
    · simp only [hyx]
    · intro h
      exact hne j (hyx.symm.trans h)
    · intro h
      apply hdistinct
      calc
        ({ru i, rv i} : Set (Fin m)) = {rv j, ru j} := by
          rw [h, hyx]
        _ = {ru j, rv j} := Set.pair_comm _ _
  · refine ⟨rv i, ru i, ru j, Set.pair_comm _ _, ?_,
      (hne i).symm, ?_, ?_⟩
    · calc
        ({ru j, rv j} : Set (Fin m)) = {rv j, ru j} :=
          Set.pair_comm _ _
        _ = {rv i, ru j} := by rw [hyy]
    · intro h
      exact hne j (h.symm.trans hyy)
    · intro h
      apply hdistinct
      simp only [h, hyy]

/-- A chord crossing a given chord cannot contain either
endpoint of the given chord. -/
theorem finiteOddChord_shared_point_avoids_adjacent
    {n m : ℕ} [NeZero n] [NeZero m]
    (ru rv : Fin n → Fin m)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    (i k : Fin n) (hik : i ≠ k)
    (hadj : finRotate n i = k ∨ finRotate n k = i)
    (z : Fin m)
    (hz : z ∈ ({ru i, rv i} : Set (Fin m))) :
    z ≠ ru k ∧ z ≠ rv k := by
  have hc : endpointCross
      (ru i) (rv i) (ru k) (rv k) :=
    (hcross i k hik).2 hadj
  have hd :
      Disjoint ({ru i, rv i} : Set (Fin m))
        ({ru k, rv k} : Set (Fin m)) :=
    Cycle.endpointCross_disjoint_pairs hc
  have hzNot :
      z ∉ ({ru k, rv k} : Set (Fin m)) :=
    Set.disjoint_left.mp hd hz
  constructor
  · intro h
    apply hzNot
    rw [h]
    simp
  · intro h
    apply hzNot
    rw [h]
    simp

/-- The separated case yields K3,3. Otherwise there are two
nonconsecutive chords meeting in exactly one vertex, and this
vertex is avoided by every chord adjacent to either one in
the odd conflict cycle. -/
theorem finiteOddChord_K33_or_normalized_overlap
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (hodd : n % 2 = 1)
    (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcover : ∀ t : Fin m,
      ∃ i : Fin n, t = ru i ∨ t = rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i)) :
    HasTopologicalMinor (finiteOverlapChordGraph ru rv) K33 ∨
      ∃ i j : Fin n,
        i ≠ j ∧
        finRotate n i ≠ j ∧
        finRotate n j ≠ i ∧
        ∃ z a b : Fin m,
          ({ru i, rv i} : Set (Fin m)) = {z, a} ∧
          ({ru j, rv j} : Set (Fin m)) = {z, b} ∧
          z ≠ a ∧ z ≠ b ∧ a ≠ b ∧
          (∀ k : Fin n,
            k ≠ i →
            (finRotate n i = k ∨ finRotate n k = i) →
            z ≠ ru k ∧ z ≠ rv k) ∧
          (∀ k : Fin n,
            k ≠ j →
            (finRotate n j = k ∨ finRotate n k = j) →
            z ≠ ru k ∧ z ≠ rv k) := by
  classical
  rcases finiteOddChord_K33_or_nonconsecutive_overlap
      hn hodd ru rv hne hcover hcross with
    hK33 | ⟨i, j, hij, his, hjs, hov⟩
  · exact Or.inl hK33
  · obtain ⟨z, a, b, hi, hj, hza, hzb, hab⟩ :=
      finiteOddChord_shared_endpoint_normal_form
        hn ru rv hne hcross hij hov
    have hzi :
        z ∈ ({ru i, rv i} : Set (Fin m)) := by
      rw [hi]
      simp
    have hzj :
        z ∈ ({ru j, rv j} : Set (Fin m)) := by
      rw [hj]
      simp
    refine Or.inr ⟨i, j, hij, his, hjs,
      z, a, b, hi, hj, hza, hzb, hab, ?_, ?_⟩
    · intro k hki hadj
      exact finiteOddChord_shared_point_avoids_adjacent
        ru rv hcross i k hki.symm hadj z hzi
    · intro k hkj hadj
      exact finiteOddChord_shared_point_avoids_adjacent
        ru rv hcross j k hkj.symm hadj z hzj

end GraphFormalization.CycleBridge.Cycle


/-! Local sectors and chord paths in compressed odd chord systems. -/
namespace GraphFormalization.CycleBridge.Cycle

open _root_.SimpleGraph GraphFormalization.TopologicalMinor

/-- The endpoints of the second chord lie on opposite sides
of the open interval determined by the first chord. -/
def finiteChordStraddles {m : ℕ}
    (a b c d : Fin m) : Prop :=
  ((min a b < c ∧ c < max a b) ∧
    (d < min a b ∨ max a b < d)) ∨
  ((min a b < d ∧ d < max a b) ∧
    (c < min a b ∨ max a b < c))

/-- Strict interleaving is equivalent to the interval
straddling condition. -/
theorem finiteEndpointCross_iff_straddles
    {m : ℕ} (a b c d : Fin m) :
    finiteEndpointCross a b c d ↔
      finiteChordStraddles a b c d := by
  change endpointCross a b c d ↔ _
  unfold endpointCross finiteChordStraddles
  rcases le_total a b with hab | hba
  · rcases le_total c d with hcd | hdc
    · simp only [min_eq_left hab, max_eq_right hab,
        min_eq_left hcd, max_eq_right hcd]
      omega
    · simp only [min_eq_left hab, max_eq_right hab,
        min_eq_right hdc, max_eq_left hdc]
      omega
  · rcases le_total c d with hcd | hdc
    · simp only [min_eq_right hba, max_eq_left hba,
        min_eq_left hcd, max_eq_right hcd]
      omega
    · simp only [min_eq_right hba, max_eq_left hba,
        min_eq_right hdc, max_eq_left hdc]
      omega

/-- The successor chord straddles the interval between the
two endpoints of the current chord. -/
theorem finiteOddChord_successor_straddles
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n)
    (ru rv : Fin n → Fin m)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i)
        (ru j) (rv j) ↔
          finRotate n i = j ∨ finRotate n j = i))
    (i : Fin n) :
    finiteChordStraddles (ru i) (rv i)
      (ru (finRotate n i)) (rv (finRotate n i)) := by
  have hik : i ≠ finRotate n i :=
    (finRotate_ne_self_of_two_le
      (by omega : 2 ≤ n) i).symm
  apply (finiteEndpointCross_iff_straddles _ _ _ _).mp
  exact (hcross i (finRotate n i) hik).2 (Or.inl rfl)

/-- An unordered selected chord gives an actual graph edge,
regardless of the stored orientation of its endpoints. -/
theorem finiteOverlapChordGraph_adj_of_endpoint_pair
    {n m : ℕ} [NeZero m]
    (ru rv : Fin n → Fin m) (i : Fin n)
    {z a : Fin m} (hza : z ≠ a)
    (hpair : ({ru i, rv i} : Set (Fin m)) = {z, a}) :
    (finiteOverlapChordGraph ru rv).Adj z a := by
  classical
  have hz : z = ru i ∨ z = rv i := by
    have hz' : z ∈ ({ru i, rv i} : Set (Fin m)) := by
      rw [hpair]
      simp
    simpa only [Set.mem_insert_iff,
      Set.mem_singleton_iff] using hz'
  have ha : a = ru i ∨ a = rv i := by
    have ha' : a ∈ ({ru i, rv i} : Set (Fin m)) := by
      rw [hpair]
      simp
    simpa only [Set.mem_insert_iff,
      Set.mem_singleton_iff] using ha'
  change z ≠ a ∧
    (finRotate m z = a ∨ finRotate m a = z ∨
      ∃ k : Fin n,
        (z = ru k ∧ a = rv k) ∨
        (z = rv k ∧ a = ru k))
  refine ⟨hza, Or.inr (Or.inr ?_)⟩
  rcases hz with hz | hz <;> rcases ha with ha | ha
  · exact (hza (hz.trans ha.symm)).elim
  · exact ⟨i, Or.inl ⟨hz, ha⟩⟩
  · exact ⟨i, Or.inr ⟨hz, ha⟩⟩
  · exact (hza (hz.trans ha.symm)).elim

/-- Two old chords with one shared endpoint form a two-edge
simple path in the compressed graph. Every neighbouring chord
of the first chord can meet this path only at its second
terminal, and symmetrically for the other chord. -/
theorem finiteOddChord_shared_wedge_with_control
    {n m : ℕ} [NeZero n] [NeZero m]
    (ru rv : Fin n → Fin m)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i)
        (ru j) (rv j) ↔
          finRotate n i = j ∨ finRotate n j = i))
    {i j : Fin n} {z a b : Fin m}
    (hi : ({ru i, rv i} : Set (Fin m)) = {z, a})
    (hj : ({ru j, rv j} : Set (Fin m)) = {z, b})
    (hza : z ≠ a) (hzb : z ≠ b) (hab : a ≠ b) :
    ∃ p : (finiteOverlapChordGraph ru rv).Walk a b,
      p.IsPath ∧ p.length = 2 ∧
      (∀ w, w ∈ p.support ↔
        w = a ∨ w = z ∨ w = b) ∧
      (∀ k : Fin n, i ≠ k →
        (finRotate n i = k ∨ finRotate n k = i) →
        ∀ w, w ∈ p.support →
          w ∈ ({ru k, rv k} : Set (Fin m)) → w = b) ∧
      (∀ k : Fin n, j ≠ k →
        (finRotate n j = k ∨ finRotate n k = j) →
        ∀ w, w ∈ p.support →
          w ∈ ({ru k, rv k} : Set (Fin m)) → w = a) := by
  classical
  let H := finiteOverlapChordGraph ru rv
  have haz : H.Adj a z :=
    (finiteOverlapChordGraph_adj_of_endpoint_pair
      ru rv i hza hi).symm
  have hzb' : H.Adj z b :=
    finiteOverlapChordGraph_adj_of_endpoint_pair
      ru rv j hzb hj
  let p : H.Walk a b := .cons haz hzb'.toWalk
  have hp : p.IsPath := by
    apply (Walk.cons_isPath_iff haz _).2
    constructor
    · exact Walk.IsPath.of_adj hzb'
    · simp [SimpleGraph.Adj.toWalk, hza.symm, hab]
  have hs :
      ∀ w : Fin m, w ∈ p.support ↔
        w = a ∨ w = z ∨ w = b := by
    intro w
    simp [p, SimpleGraph.Adj.toWalk]
  refine ⟨p, hp, rfl, hs, ?_, ?_⟩
  · intro k hik hadj w hwP hwK
    have hc : endpointCross
        (ru i) (rv i) (ru k) (rv k) :=
      (hcross i k hik).2 hadj
    have hd :
        Disjoint ({z, a} : Set (Fin m))
          ({ru k, rv k} : Set (Fin m)) := by
      rw [← hi]
      exact Cycle.endpointCross_disjoint_pairs hc
    rcases (hs w).mp hwP with h | h | h
    · subst w
      have hm : a ∈ ({z, a} : Set (Fin m)) := by
        simp
      exact (Set.disjoint_left.mp hd hm hwK).elim
    · subst w
      have hm : z ∈ ({z, a} : Set (Fin m)) := by
        simp
      exact (Set.disjoint_left.mp hd hm hwK).elim
    · exact h
  · intro k hjk hadj w hwP hwK
    have hc : endpointCross
        (ru j) (rv j) (ru k) (rv k) :=
      (hcross j k hjk).2 hadj
    have hd :
        Disjoint ({z, b} : Set (Fin m))
          ({ru k, rv k} : Set (Fin m)) := by
      rw [← hj]
      exact Cycle.endpointCross_disjoint_pairs hc
    rcases (hs w).mp hwP with h | h | h
    · exact h
    · subst w
      have hm : z ∈ ({z, b} : Set (Fin m)) := by
        simp
      exact (Set.disjoint_left.mp hd hm hwK).elim
    · subst w
      have hm : b ∈ ({z, b} : Set (Fin m)) := by
        simp
      exact (Set.disjoint_left.mp hd hm hwK).elim

end GraphFormalization.CycleBridge.Cycle


/-! Reduction of a failed side assignment to a finite odd-chord
configuration without Kuratowski subdivisions. -/
namespace GraphFormalization.CycleBridge.Cycle

universe u
open _root_.SimpleGraph GraphFormalization.TopologicalMinor

variable {V : Type u} {G : SimpleGraph V}

/-- If a cycle has no side assignment and the host graph contains
neither Kuratowski subdivision, a finite odd-chord configuration
with a normalized nonconsecutive endpoint overlap exists.
The finite graph also contains neither forbidden subdivision. -/
theorem normalized_finite_counterexample_of_no_kuratowski
    (C : Cycle G)
    (hs : ¬ Nonempty C.SideAssignment)
    (h5 : ¬ HasTopologicalMinor G K5)
    (h33 : ¬ HasTopologicalMinor G K33) :
    ∃ (n m : ℕ),
      ∃ (hn0 : NeZero n) (hm0 : NeZero m),
        letI : NeZero n := hn0
        letI : NeZero m := hm0
        ∃ ru rv : Fin n → Fin m,
          7 ≤ n ∧ n % 2 = 1 ∧
          2 ≤ m ∧ m ≤ n + n ∧
          (∀ i, ru i ≠ rv i) ∧
          (∀ t : Fin m, ∃ k : Fin n,
            t = ru k ∨ t = rv k) ∧
          (∀ i j, i ≠ j →
            (finiteEndpointCross
              (ru i) (rv i) (ru j) (rv j) ↔
                finRotate n i = j ∨ finRotate n j = i)) ∧
          HasTopologicalMinor G
            (finiteOverlapChordGraph ru rv) ∧
          ¬ HasTopologicalMinor
            (finiteOverlapChordGraph ru rv) K5 ∧
          ¬ HasTopologicalMinor
            (finiteOverlapChordGraph ru rv) K33 ∧
          ∃ i j : Fin n,
            i ≠ j ∧
            finRotate n i ≠ j ∧
            finRotate n j ≠ i ∧
            ∃ z a b : Fin m,
              ({ru i, rv i} : Set (Fin m)) = {z, a} ∧
              ({ru j, rv j} : Set (Fin m)) = {z, b} ∧
              z ≠ a ∧ z ≠ b ∧ a ≠ b := by
  classical
  rcases C.sideAssignment_or_odd_chordless_conflict_cycle with
    hside | ⟨B, p, hp, hchord, hodd⟩
  · exact (hs hside).elim

  let D : Cycle C.conflictGraph := ⟨B, p, hp⟩

  rcases C.odd_conflict_cycle_length_cases D hodd with
    h3 | h5len | hlong

  · rcases C.hasTopologicalMinor_K5_or_K33_of_chordless_conflict_C3
        D hchord h3 with hk | hk
    · exact (h5 hk).elim
    · exact (h33 hk).elim

  · rcases C.hasTopologicalMinor_K5_or_K33_of_chordless_conflict_C5
        D hchord h5len with hk | hk
    · exact (h5 hk).elim
    · exact (h33 hk).elim

  · letI : NeZero D.walk.length := ⟨by omega⟩

    obtain ⟨x, y, routes, hAlt, _⟩ :=
      C.exists_routes_of_isChordless_conflict_cycle
        D hchord (by omega)

    obtain ⟨m, hm0, f, ru, rv, hm2, hbound,
      hpositions, hne, hcover, hcross, hGH⟩ :=
      C.exists_compressed_overlapChordGraph_topologicalMinor
        hlong D.vertexAt x y routes hAlt

    letI : NeZero m := hm0

    have hcross' : ∀ i j, i ≠ j →
        (finiteEndpointCross
          (ru i) (rv i) (ru j) (rv j) ↔
            finRotate D.walk.length i = j ∨
            finRotate D.walk.length j = i) := by
      intro i j hij
      exact hcross i j hij

    have hGH' :
        HasTopologicalMinor G
          (finiteOverlapChordGraph ru rv) := hGH

    have hNoK5 :
        ¬ HasTopologicalMinor
          (finiteOverlapChordGraph ru rv) K5 := by
      intro hk
      exact h5 (hGH'.trans hk)

    have hNoK33 :
        ¬ HasTopologicalMinor
          (finiteOverlapChordGraph ru rv) K33 := by
      intro hk
      exact h33 (hGH'.trans hk)

    rcases finiteOddChord_K33_or_normalized_overlap
        hlong hodd ru rv hne hcover hcross' with
      hk | ⟨i, j, hij, his, hjs,
        z, a, b, hi, hj, hza, hzb, hab, _, _⟩

    · exact (hNoK33 hk).elim

    · exact ⟨D.walk.length, m, inferInstance, hm0,
        ru, rv, hlong, hodd, hm2, hbound,
        hne, hcover, hcross', hGH',
        hNoK5, hNoK33,
        i, j, hij, his, hjs,
        z, a, b, hi, hj, hza, hzb, hab⟩

end GraphFormalization.CycleBridge.Cycle


/-! Selected chords are distinct from boundary edges. -/
namespace GraphFormalization.CycleBridge.Cycle

open _root_.SimpleGraph GraphFormalization.TopologicalMinor


/-- Two strictly crossing chords cannot use a boundary edge
as either of their endpoint pairs. -/
private theorem finiteEndpointCross_not_boundary
    {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    (a b c d : Fin m)
    (hc : finiteEndpointCross a b c d) :
    finRotate m a ≠ b ∧ finRotate m b ≠ a := by
  classical
  have hs : finiteChordStraddles a b c d :=
    (finiteEndpointCross_iff_straddles a b c d).mp hc
  have hbetween :
      (min a b).val + 1 < (max a b).val := by
    rcases hs with ⟨⟨h1, h2⟩, _⟩ |
      ⟨⟨h1, h2⟩, _⟩ <;> omega
  have hout :
      0 < (min a b).val ∨
        (max a b).val + 1 < m := by
    rcases hs with ⟨_, hd⟩ | ⟨_, hc⟩
    · rcases hd with hd | hd
      · left
        omega
      · right
        have hdm := d.isLt
        omega
    · rcases hc with hc | hc
      · left
        omega
      · right
        have hcm := c.isLt
        omega
  have hval (x : Fin m) :
      (finRotate m x).val = (x.val + 1) % m := by
    rw [finRotate_apply, Fin.val_add, Fin.val_one',
      Nat.mod_eq_of_lt (show 1 < m by omega)]
  have hrot (x y : Fin m)
      (he : finRotate m x = y) :
      x.val + 1 = y.val ∨
        (x.val + 1 = m ∧ y.val = 0) := by
    have hv : (x.val + 1) % m = y.val :=
      (hval x).symm.trans (congrArg Fin.val he)
    by_cases hx : x.val + 1 < m
    · rw [Nat.mod_eq_of_lt hx] at hv
      exact Or.inl hv
    · have heqm : x.val + 1 = m := by
        have := x.isLt
        omega
      right
      refine ⟨heqm, ?_⟩
      simpa [heqm] using hv.symm
  have hNoSucc (x y : Fin m)
      (hgap : x.val + 1 < y.val)
      (hout' : 0 < x.val ∨ y.val + 1 < m) :
      finRotate m x ≠ y ∧ finRotate m y ≠ x := by
    constructor
    · intro he
      rcases hrot x y he with h | ⟨h, hz⟩ <;> omega
    · intro he
      rcases hrot y x he with h | ⟨h, hz⟩ <;> omega
  rcases le_total a b with hab | hba
  · apply hNoSucc a b
    · simpa only [min_eq_left hab, max_eq_right hab]
        using hbetween
    · simpa only [min_eq_left hab, max_eq_right hab]
        using hout
  · have h := hNoSucc b a
        (by
          simpa only [min_eq_right hba, max_eq_left hba]
            using hbetween)
        (by
          simpa only [min_eq_right hba, max_eq_left hba]
            using hout)
    exact ⟨h.2, h.1⟩


/-- Every selected chord in a long odd conflict configuration
is distinct from every boundary edge of the cyclic graph. -/
theorem finiteOddChord_no_boundary_edges
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (hm : 2 ≤ m)
    (ru rv : Fin n → Fin m)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross
        (ru i) (rv i) (ru j) (rv j) ↔
          finRotate n i = j ∨ finRotate n j = i)) :
    ∀ i : Fin n,
      finRotate m (ru i) ≠ rv i ∧
      finRotate m (rv i) ≠ ru i := by
  intro i

  have hij : i ≠ finRotate n i :=
    (finRotate_ne_self_of_two_le
      (by omega : 2 ≤ n) i).symm

  have hc :
      finiteEndpointCross
        (ru i) (rv i)
        (ru (finRotate n i))
        (rv (finRotate n i)) :=
    (hcross i (finRotate n i) hij).2 (Or.inl rfl)

  exact finiteEndpointCross_not_boundary
    hm
    (ru i) (rv i)
    (ru (finRotate n i))
    (rv (finRotate n i))
    hc

end GraphFormalization.CycleBridge.Cycle

/-! Lexicographically minimal finite odd-chord counterexamples. -/
namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph GraphFormalization.TopologicalMinor
variable {V : Type u} {G : SimpleGraph V}

/-- A finite odd-chord configuration without forbidden subdivisions. -/
def FiniteOddChordBad (n m : ℕ) : Prop :=
  ∃ (hn0 : NeZero n) (hm0 : NeZero m),
    letI : NeZero n := hn0
    letI : NeZero m := hm0
    ∃ ru rv : Fin n → Fin m,
      7 ≤ n ∧ n % 2 = 1 ∧ 2 ≤ m ∧ m ≤ n + n ∧
      (∀ i, ru i ≠ rv i) ∧
      (∀ t : Fin m, ∃ i : Fin n, t = ru i ∨ t = rv i) ∧
      (∀ i j, i ≠ j →
        (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
          finRotate n i = j ∨ finRotate n j = i)) ∧
      ¬ HasTopologicalMinor (finiteOverlapChordGraph ru rv) K5 ∧
      ¬ HasTopologicalMinor (finiteOverlapChordGraph ru rv) K33

/-- A failed side assignment yields a lexicographically minimal
finite counterexample under the exclusion of both subdivisions. -/
theorem exists_minimal_finite_odd_chord_counterexample
    (C : Cycle G) (hs : ¬ Nonempty C.SideAssignment)
    (h5 : ¬ HasTopologicalMinor G K5)
    (h33 : ¬ HasTopologicalMinor G K33) :
    ∃ n m : ℕ, FiniteOddChordBad n m ∧
      ∀ k l : ℕ, (k < n ∨ (k = n ∧ l < m)) →
        ¬ FiniteOddChordBad k l := by
  classical
  obtain ⟨n, m, hn0, hm0, ru, rv, hn, hodd, hm, hbound,
    hne, hcover, hcross, hGH, hNo5, hNo33, _⟩ :=
    C.normalized_finite_counterexample_of_no_kuratowski hs h5 h33
  have hbad : FiniteOddChordBad n m :=
    ⟨hn0, hm0, ru, rv, hn, hodd, hm, hbound,
      hne, hcover, hcross, hNo5, hNo33⟩
  let P : ℕ → Prop := fun k => ∃ l, FiniteOddChordBad k l
  have hexN : ∃ k, P k := ⟨n, m, hbad⟩
  let nmin := Nat.find hexN
  have hnmin : P nmin := Nat.find_spec hexN
  let Q : ℕ → Prop := fun l => FiniteOddChordBad nmin l
  have hexM : ∃ l, Q l := hnmin
  let mmin := Nat.find hexM
  have hmmin : FiniteOddChordBad nmin mmin := Nat.find_spec hexM
  refine ⟨nmin, mmin, hmmin, ?_⟩
  intro k l hlt hbad'
  rcases hlt with hk | ⟨hkn, hl⟩
  · have hle : nmin ≤ k := Nat.find_min' hexN ⟨l, hbad'⟩
    omega
  · subst k
    have hle : mmin ≤ l := Nat.find_min' hexM hbad'
    omega

end GraphFormalization.CycleBridge.Cycle


namespace GraphFormalization.CycleBridge.Cycle
open _root_.SimpleGraph GraphFormalization.TopologicalMinor

/-- A finite odd-chord counterexample has strictly fewer
boundary vertices than chord endpoints. -/
theorem FiniteOddChordBad.strict_boundary_card
    {n m : ℕ} (hbad : FiniteOddChordBad n m) :
    m < n + n := by
  classical
  obtain ⟨hn0, hm0, ru, rv, hn, hodd, hm, hbound,
    hne, hcover, hcross, hNo5, hNo33⟩ := hbad
  letI : NeZero n := hn0
  letI : NeZero m := hm0
  obtain ⟨i, j, hij, _, _, hov⟩ :=
    finiteOddChord_nonconsecutive_overlap_of_no_K33
      hn hodd ru rv hne hcover hcross hNo33
  let f : Fin n ⊕ Fin n → Fin m := Sum.elim ru rv
  have hf : Function.Surjective f := by
    intro t
    obtain ⟨k, hk | hk⟩ := hcover t
    · exact ⟨Sum.inl k, hk.symm⟩
    · exact ⟨Sum.inr k, hk.symm⟩
  have hnotinj : ¬ Function.Injective f := by
    intro hinj
    rcases hov with h | h | h | h
    · exact hij (Sum.inl.inj (hinj h))
    · have he : (Sum.inl i : Fin n ⊕ Fin n) =
          Sum.inr j := hinj h
      cases he
    · have he : (Sum.inr i : Fin n ⊕ Fin n) =
          Sum.inl j := hinj h
      cases he
    · exact hij (Sum.inr.inj (hinj h))
  let g : Fin m → Fin n ⊕ Fin n := Function.surjInv hf
  have hg : Function.Injective g :=
    Function.injective_surjInv hf
  have hgs : ¬ Function.Surjective g := by
    intro hsur
    apply hnotinj
    intro x y hxy
    obtain ⟨a, rfl⟩ := hsur x
    obtain ⟨b, rfl⟩ := hsur y
    apply congrArg g
    calc
      a = f (g a) := (Function.surjInv_eq hf a).symm
      _ = f (g b) := hxy
      _ = b := Function.surjInv_eq hf b
  have hcard :=
    Fintype.card_lt_of_injective_not_surjective g hg hgs
  simpa [Fintype.card_sum] using hcard

end GraphFormalization.CycleBridge.Cycle


/-! Sector localization for crossing chords with a shared endpoint. -/
namespace GraphFormalization.CycleBridge.Cycle

/-- If z < a < b, a chord crossing {z,a} but not {z,b}
has one endpoint in (z,a) and the other in (a,b]. -/
private theorem finiteEndpointCross_left_sector
    {m : ℕ} (z a b c d : Fin m)
    (hza : z < a) (hab : a < b)
    (hc : finiteEndpointCross z a c d)
    (hnc : ¬ finiteEndpointCross z b c d) :
    (z < c ∧ c < a ∧ a < d ∧ d ≤ b) ∨
    (z < d ∧ d < a ∧ a < c ∧ c ≤ b) := by
  have hzb : z < b := lt_trans hza hab
  have hs : finiteChordStraddles z a c d :=
    (finiteEndpointCross_iff_straddles z a c d).mp hc
  have hnot : ¬ finiteChordStraddles z b c d := by
    intro h
    exact hnc ((finiteEndpointCross_iff_straddles z b c d).2 h)
  unfold finiteChordStraddles at hs hnot
  rw [min_eq_left (le_of_lt hza),
    max_eq_right (le_of_lt hza)] at hs
  rw [min_eq_left (le_of_lt hzb),
    max_eq_right (le_of_lt hzb)] at hnot
  rcases hs with ⟨⟨hzc, hca⟩, hd⟩ |
    ⟨⟨hzd, hda⟩, hc'⟩
  · rcases hd with hdz | had
    · exfalso
      apply hnot
      exact Or.inl ⟨⟨by omega, by omega⟩,
        Or.inl (by omega)⟩
    · have hdb : d ≤ b := by
        by_contra h
        apply hnot
        exact Or.inl ⟨⟨by omega, by omega⟩,
          Or.inr (by omega)⟩
      exact Or.inl ⟨hzc, hca, had, hdb⟩
  · rcases hc' with hcz | hac
    · exfalso
      apply hnot
      exact Or.inr ⟨⟨by omega, by omega⟩,
        Or.inl (by omega)⟩
    · have hcb : c ≤ b := by
        by_contra h
        apply hnot
        exact Or.inr ⟨⟨by omega, by omega⟩,
          Or.inr (by omega)⟩
      exact Or.inr ⟨hzd, hda, hac, hcb⟩

end GraphFormalization.CycleBridge.Cycle


/-! Locating an exclusive neighbour of two overlapping chords. -/
namespace GraphFormalization.CycleBridge.Cycle

/-- Two nonconsecutive chords sharing z admit an exclusive
neighbour of the first chord. In the order z < a < b,
its endpoints lie in the two prescribed sectors. -/
theorem finiteOddChord_shared_overlap_forces_left_sector
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n)
    (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i)
        (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    {i j : Fin n} (hij : i ≠ j)
    (his : finRotate n i ≠ j)
    (hjs : finRotate n j ≠ i)
    {z a b : Fin m}
    (hi : ({ru i, rv i} : Set (Fin m)) = {z, a})
    (hj : ({ru j, rv j} : Set (Fin m)) = {z, b})
    (hza : z < a) (hab : a < b) :
    ∃ k : Fin n,
      (finRotate n i = k ∨ finRotate n k = i) ∧
      finRotate n j ≠ k ∧ finRotate n k ≠ j ∧
      ((z < ru k ∧ ru k < a ∧ a < rv k ∧ rv k ≤ b) ∨
       (z < rv k ∧ rv k < a ∧ a < ru k ∧ ru k ≤ b)) := by
  classical
  have hcanon (t : Fin n) (u v c d : Fin m)
      (ht : ({ru t, rv t} : Set (Fin m)) = {u, v}) :
      finiteEndpointCross (ru t) (rv t) c d ↔
        finiteEndpointCross u v c d := by
    have hu : ru t = u ∨ ru t = v := by
      have h : ru t ∈ ({u, v} : Set (Fin m)) := by
        rw [← ht]
        simp
      simpa only [Set.mem_insert_iff,
        Set.mem_singleton_iff] using h
    have hv : rv t = u ∨ rv t = v := by
      have h : rv t ∈ ({u, v} : Set (Fin m)) := by
        rw [← ht]
        simp
      simpa only [Set.mem_insert_iff,
        Set.mem_singleton_iff] using h
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · exact (hne t (hu.trans hv.symm)).elim
    · rw [hu, hv]
    · rw [hu, hv]
      change endpointCross v u c d ↔ endpointCross u v c d
      exact (endpointCross_swap_left u v c d).symm
    · exact (hne t (hu.trans hv.symm)).elim
  let s := finRotate n i
  let p := (finRotate n).symm i
  obtain ⟨hsi, hpi, _⟩ :=
    finRotate_two_neighbours (by omega : 4 ≤ n) i
  have hpstep : finRotate n p = i :=
    (finRotate n).apply_symm_apply i
  have hsj : s ≠ j := by
    intro h
    exact his (by simpa [s] using h)
  have hpj : p ≠ j := by
    intro h
    apply hjs
    rw [← h]
    exact hpstep
  have hex :
      ∃ k : Fin n, i ≠ k ∧ j ≠ k ∧
        (finRotate n i = k ∨ finRotate n k = i) ∧
        ¬ (finRotate n j = k ∨ finRotate n k = j) := by
    by_cases hs :
        finRotate n j = s ∨ finRotate n s = j
    · refine ⟨p, hpi.symm, hpj.symm, Or.inr hpstep, ?_⟩
      intro hp'
      have he : j = i :=
        finRotate_eq_of_adjacent_to_both_neighbours
          hn hs hp'
      exact hij he.symm
    · exact ⟨s, hsi.symm, hsj.symm, Or.inl rfl, hs⟩
  obtain ⟨k, hik, hjk, hadj, hnotadj⟩ := hex
  have hc :
      finiteEndpointCross (ru i) (rv i) (ru k) (rv k) :=
    (hcross i k hik).2 hadj
  have hnc :
      ¬ finiteEndpointCross (ru j) (rv j) (ru k) (rv k) := by
    intro hc'
    exact hnotadj ((hcross j k hjk).1 hc')
  have hcz :
      finiteEndpointCross z a (ru k) (rv k) :=
    (hcanon i z a (ru k) (rv k) hi).1 hc
  have hncz :
      ¬ finiteEndpointCross z b (ru k) (rv k) := by
    intro h
    exact hnc ((hcanon j z b (ru k) (rv k) hj).2 h)
  obtain hsector :=
    finiteEndpointCross_left_sector
      z a b (ru k) (rv k) hza hab hcz hncz
  exact ⟨k, hadj,
    (fun h => hnotadj (Or.inl h)),
    (fun h => hnotadj (Or.inr h)),
    hsector⟩

end GraphFormalization.CycleBridge.Cycle


/-! Exact interaction of exclusive neighbours in a shared-endpoint configuration. -/
namespace GraphFormalization.CycleBridge.Cycle

/-- In the indicated sectors, the two chords cross
exactly when the second middle endpoint precedes the first. -/
private theorem finiteEndpointCross_middle_iff
    {m : ℕ} (z c a d b u v : Fin m)
    (hl : z < c ∧ c < a ∧ a < d ∧ d ≤ b)
    (hr : a ≤ u ∧ u < b ∧ (v < z ∨ b < v)) :
    finiteEndpointCross c d u v ↔ u < d := by
  rcases hl with ⟨hzc, hca, had, hdb⟩
  rcases hr with ⟨hau, hub, hv⟩
  change endpointCross c d u v ↔ u < d
  unfold endpointCross
  have hcd : c ≤ d := by omega
  rw [min_eq_left hcd, max_eq_right hcd]
  rcases hv with hv | hv
  · have hvu : v ≤ u := by omega
    rw [min_eq_right hvu, max_eq_left hvu]
    omega
  · have huv : u ≤ v := by omega
    rw [min_eq_left huv, max_eq_right huv]
    omega

/-- The only possible common endpoint of the two
exclusive-neighbour chords is their middle endpoint. -/
private theorem finiteEndpointCross_middle_disjoint_iff
    {m : ℕ} (z c a d b u v : Fin m)
    (hl : z < c ∧ c < a ∧ a < d ∧ d ≤ b)
    (hr : a ≤ u ∧ u < b ∧ (v < z ∨ b < v)) :
    Disjoint ({c, d} : Set (Fin m)) {u, v} ↔ d ≠ u := by
  rcases hl with ⟨hzc, hca, had, hdb⟩
  rcases hr with ⟨hau, hub, hv⟩
  have hcu : c ≠ u := by omega
  have hcv : c ≠ v := by rcases hv with h | h <;> omega
  have hdv : d ≠ v := by rcases hv with h | h <;> omega
  constructor
  · intro hdis hdu
    apply Set.disjoint_left.mp hdis
      (show d ∈ ({c, d} : Set (Fin m)) by simp)
    simp [hdu]
  · intro hdu
    apply Set.disjoint_left.mpr
    intro w hw1 hw2
    simp only [Set.mem_insert_iff,
      Set.mem_singleton_iff] at hw1 hw2
    rcases hw1 with hc | hd
    · rcases hw2 with hu | hv
      · exact hcu (hc.symm.trans hu)
      · exact hcv (hc.symm.trans hv)
    · rcases hw2 with hu | hv
      · exact hdu (hd.symm.trans hu)
      · exact hdv (hd.symm.trans hv)

/-- For two selected chords in complementary sectors,
cyclic adjacency is equivalent to the order of their
middle endpoints, independently of endpoint orientation. -/
theorem finiteOddChord_exclusive_neighbours_order_iff
    {n m : ℕ} [NeZero n]
    (ru rv : Fin n → Fin m)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i)
        (ru j) (rv j) ↔
          finRotate n i = j ∨ finRotate n j = i))
    {k l : Fin n} (hkl : k ≠ l)
    (z c a d b u v : Fin m)
    (hleft : z < c ∧ c < a ∧ a < d ∧ d ≤ b)
    (hright : a ≤ u ∧ u < b ∧ (v < z ∨ b < v))
    (hk : (ru k = c ∧ rv k = d) ∨
          (ru k = d ∧ rv k = c))
    (hl : (ru l = u ∧ rv l = v) ∨
          (ru l = v ∧ rv l = u)) :
    (finRotate n k = l ∨ finRotate n l = k) ↔ u < d := by
  have horder : endpointCross c d u v ↔ u < d :=
    finiteEndpointCross_middle_iff
      z c a d b u v hleft hright
  have hrel :
      (finRotate n k = l ∨ finRotate n l = k) ↔
        endpointCross (ru k) (rv k) (ru l) (rv l) :=
    (hcross k l hkl).symm
  rcases hk with ⟨hk1, hk2⟩ | ⟨hk1, hk2⟩
  · rcases hl with ⟨hl1, hl2⟩ | ⟨hl1, hl2⟩
    · rw [hk1, hk2, hl1, hl2] at hrel
      exact hrel.trans horder
    · rw [hk1, hk2, hl1, hl2] at hrel
      exact hrel.trans
        ((endpointCross_swap_right c d u v).symm.trans horder)
  · rcases hl with ⟨hl1, hl2⟩ | ⟨hl1, hl2⟩
    · rw [hk1, hk2, hl1, hl2] at hrel
      exact hrel.trans
        ((endpointCross_swap_left c d u v).symm.trans horder)
    · rw [hk1, hk2, hl1, hl2] at hrel
      exact hrel.trans
        ((endpointCross_swap_left c d v u).symm.trans
          ((endpointCross_swap_right c d u v).symm.trans horder))

end GraphFormalization.CycleBridge.Cycle


/-! Four-chord normal form for a shared-endpoint obstruction. -/
namespace GraphFormalization.CycleBridge.Cycle

/-- A chord crossing {z,b} but not {z,a}, with z < a < b,
has one endpoint in [a,b) and the other outside [z,b]. -/
private theorem finiteEndpointCross_right_sector
    {m : ℕ} (z a b c d : Fin m)
    (hza : z < a) (hab : a < b)
    (hc : finiteEndpointCross z b c d)
    (hnc : ¬ finiteEndpointCross z a c d) :
    (a ≤ c ∧ c < b ∧ (d < z ∨ b < d)) ∨
    (a ≤ d ∧ d < b ∧ (c < z ∨ b < c)) := by
  have hzb : z < b := lt_trans hza hab
  have hs : finiteChordStraddles z b c d :=
    (finiteEndpointCross_iff_straddles z b c d).mp hc
  have hnot : ¬ finiteChordStraddles z a c d := by
    intro h
    exact hnc ((finiteEndpointCross_iff_straddles z a c d).2 h)
  unfold finiteChordStraddles at hs hnot
  rw [min_eq_left (le_of_lt hzb),
    max_eq_right (le_of_lt hzb)] at hs
  rw [min_eq_left (le_of_lt hza),
    max_eq_right (le_of_lt hza)] at hnot
  rcases hs with ⟨⟨hzc, hcb⟩, hd⟩ |
    ⟨⟨hzd, hdb⟩, hc'⟩
  · have hac : a ≤ c := by
      by_contra h
      apply hnot
      refine Or.inl ⟨⟨hzc, by omega⟩, ?_⟩
      rcases hd with hd | hd
      · exact Or.inl hd
      · exact Or.inr (by omega)
    exact Or.inl ⟨hac, hcb, hd⟩
  · have had : a ≤ d := by
      by_contra h
      apply hnot
      refine Or.inr ⟨⟨hzd, by omega⟩, ?_⟩
      rcases hc' with hc' | hc'
      · exact Or.inl hc'
      · exact Or.inr (by omega)
    exact Or.inr ⟨had, hdb, hc'⟩

/-- Two nonconsecutive overlapping chords determine exclusive
neighbours on both sides. Their crossing and endpoint-intersection
relations are completely determined by their middle endpoints. -/
theorem finiteOddChord_shared_overlap_four_chord_normal_form
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n)
    (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i)
        (ru j) (rv j) ↔
          finRotate n i = j ∨ finRotate n j = i))
    {i j : Fin n} (hij : i ≠ j)
    (his : finRotate n i ≠ j)
    (hjs : finRotate n j ≠ i)
    {z a b : Fin m}
    (hi : ({ru i, rv i} : Set (Fin m)) = {z, a})
    (hj : ({ru j, rv j} : Set (Fin m)) = {z, b})
    (hza : z < a) (hab : a < b) :
    ∃ (k l : Fin n) (c d u v : Fin m),
      k ≠ l ∧
      (finRotate n i = k ∨ finRotate n k = i) ∧
      finRotate n j ≠ k ∧ finRotate n k ≠ j ∧
      (finRotate n j = l ∨ finRotate n l = j) ∧
      finRotate n i ≠ l ∧ finRotate n l ≠ i ∧
      ((ru k = c ∧ rv k = d) ∨
       (ru k = d ∧ rv k = c)) ∧
      ((ru l = u ∧ rv l = v) ∨
       (ru l = v ∧ rv l = u)) ∧
      (z < c ∧ c < a ∧ a < d ∧ d ≤ b) ∧
      (a ≤ u ∧ u < b ∧ (v < z ∨ b < v)) ∧
      ((finRotate n k = l ∨ finRotate n l = k) ↔ u < d) ∧
      (Disjoint ({ru k, rv k} : Set (Fin m))
        {ru l, rv l} ↔ d ≠ u) := by
  classical
  obtain ⟨k, hadjK, hjK, hKj, hsectorK⟩ :=
    finiteOddChord_shared_overlap_forces_left_sector
      hn ru rv hne hcross hij his hjs hi hj hza hab
  have hcanon (t : Fin n) (x y c d : Fin m)
      (ht : ({ru t, rv t} : Set (Fin m)) = {x, y}) :
      finiteEndpointCross (ru t) (rv t) c d ↔
        finiteEndpointCross x y c d := by
    have hx : ru t = x ∨ ru t = y := by
      have h : ru t ∈ ({x, y} : Set (Fin m)) := by
        rw [← ht]
        simp
      simpa only [Set.mem_insert_iff,
        Set.mem_singleton_iff] using h
    have hy : rv t = x ∨ rv t = y := by
      have h : rv t ∈ ({x, y} : Set (Fin m)) := by
        rw [← ht]
        simp
      simpa only [Set.mem_insert_iff,
        Set.mem_singleton_iff] using h
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact (hne t (hx.trans hy.symm)).elim
    · rw [hx, hy]
    · rw [hx, hy]
      change endpointCross y x c d ↔ endpointCross x y c d
      exact (endpointCross_swap_left x y c d).symm
    · exact (hne t (hx.trans hy.symm)).elim
  let s := finRotate n j
  let p := (finRotate n).symm j
  obtain ⟨hjs0, hjp, _⟩ :=
    finRotate_two_neighbours (by omega : 4 ≤ n) j
  have hpstep : finRotate n p = j :=
    (finRotate n).apply_symm_apply j
  have hsi : s ≠ i := by
    intro h
    exact hjs (by simpa [s] using h)
  have hpi : p ≠ i := by
    intro h
    apply his
    rw [← h]
    exact hpstep
  have hex :
      ∃ l : Fin n, j ≠ l ∧ i ≠ l ∧
        (finRotate n j = l ∨ finRotate n l = j) ∧
        ¬ (finRotate n i = l ∨ finRotate n l = i) := by
    by_cases hs :
        finRotate n i = s ∨ finRotate n s = i
    · refine ⟨p, hjp.symm, hpi.symm, Or.inr hpstep, ?_⟩
      intro hp'
      have he : i = j :=
        finRotate_eq_of_adjacent_to_both_neighbours hn hs hp'
      exact hij he
    · exact ⟨s, hjs0.symm, hsi.symm, Or.inl rfl, hs⟩
  obtain ⟨l, hjl, hil, hadjL, hnotadjL⟩ := hex
  have hcrossL :
      finiteEndpointCross (ru j) (rv j) (ru l) (rv l) :=
    (hcross j l hjl).2 hadjL
  have hnCrossL :
      ¬ finiteEndpointCross (ru i) (rv i) (ru l) (rv l) := by
    intro h
    exact hnotadjL ((hcross i l hil).1 h)
  have hcrossZB :
      finiteEndpointCross z b (ru l) (rv l) :=
    (hcanon j z b (ru l) (rv l) hj).1 hcrossL
  have hnCrossZA :
      ¬ finiteEndpointCross z a (ru l) (rv l) := by
    intro h
    exact hnCrossL
      ((hcanon i z a (ru l) (rv l) hi).2 h)
  have hsectorL :=
    finiteEndpointCross_right_sector
      z a b (ru l) (rv l) hza hab hcrossZB hnCrossZA
  have hkl : k ≠ l := by
    intro he
    subst l
    rcases hadjL with h | h
    · exact hjK h
    · exact hKj h
  obtain ⟨c, d, hkOrient, hleft⟩ :
      ∃ c d : Fin m,
        ((ru k = c ∧ rv k = d) ∨
         (ru k = d ∧ rv k = c)) ∧
        (z < c ∧ c < a ∧ a < d ∧ d ≤ b) := by
    rcases hsectorK with h | h
    · exact ⟨ru k, rv k, Or.inl ⟨rfl, rfl⟩, h⟩
    · exact ⟨rv k, ru k, Or.inr ⟨rfl, rfl⟩, h⟩
  obtain ⟨u, v, hlOrient, hright⟩ :
      ∃ u v : Fin m,
        ((ru l = u ∧ rv l = v) ∨
         (ru l = v ∧ rv l = u)) ∧
        (a ≤ u ∧ u < b ∧ (v < z ∨ b < v)) := by
    rcases hsectorL with h | h
    · exact ⟨ru l, rv l, Or.inl ⟨rfl, rfl⟩, h⟩
    · exact ⟨rv l, ru l, Or.inr ⟨rfl, rfl⟩, h⟩
  have horder :
      (finRotate n k = l ∨ finRotate n l = k) ↔ u < d :=
    finiteOddChord_exclusive_neighbours_order_iff
      ru rv hcross hkl z c a d b u v
      hleft hright hkOrient hlOrient
  have hsetK :
      ({ru k, rv k} : Set (Fin m)) = {c, d} := by
    rcases hkOrient with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]
      exact Set.pair_comm d c
  have hsetL :
      ({ru l, rv l} : Set (Fin m)) = {u, v} := by
    rcases hlOrient with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]
      exact Set.pair_comm v u
  have hdisjoint :
      Disjoint ({ru k, rv k} : Set (Fin m))
        {ru l, rv l} ↔ d ≠ u := by
    rw [hsetK, hsetL]
    exact finiteEndpointCross_middle_disjoint_iff
      z c a d b u v hleft hright
  exact ⟨k, l, c, d, u, v,
    hkl, hadjK, hjK, hKj, hadjL,
    (fun h => hnotadjL (Or.inl h)),
    (fun h => hnotadjL (Or.inr h)),
    hkOrient, hlOrient, hleft, hright,
    horder, hdisjoint⟩

end GraphFormalization.CycleBridge.Cycle


/-! Kuratowski obstruction for the canonical odd two-step chord family. -/
namespace GraphFormalization.CycleBridge.Cycle
open _root_.SimpleGraph GraphFormalization.TopologicalMinor

/-- The chord from position i to position i + 2 modulo n. -/
private def twoStepChord (n : ℕ) (hn : 7 ≤ n)
    (i : Fin n) : Fin n :=
  ⟨(i.val + 2) % n, Nat.mod_lt _ (by omega)⟩


/-- Every edge of the cycle square is an edge of the
cycle equipped with all two-step chords. -/
private theorem cycleSquareGraph_adj_twoStep
    (n : ℕ) [NeZero n] (hn : 7 ≤ n)
    {a b : Fin n}
    (hab : (cycleSquareGraph n).Adj a b) :
    (finiteOverlapChordGraph
      (fun i : Fin n => i)
      (twoStepChord n hn)).Adj a b := by
  classical
  have hval (x : Fin n) :
      (finRotate n x).val = (x.val + 1) % n := by
    rw [finRotate_apply, Fin.val_add, Fin.val_one',
      Nat.mod_eq_of_lt (show 1 < n by omega)]
  have hfirst (x y : Fin n)
      (h : x.val + 1 = y.val ∨
        y.val + n = x.val + 1) :
      finRotate n x = y := by
    apply Fin.ext
    rw [hval]
    rcases h with h | h
    · rw [Nat.mod_eq_of_lt
        (by have := y.isLt; omega)]
      exact h
    · have he : x.val + 1 = n + y.val := by omega
      rw [he, Nat.add_mod]
      simp [Nat.mod_eq_of_lt y.isLt]
  have hsecond (x y : Fin n)
      (h : x.val + 2 = y.val ∨
        y.val + n = x.val + 2) :
      twoStepChord n hn x = y := by
    apply Fin.ext
    change (x.val + 2) % n = y.val
    rcases h with h | h
    · rw [Nat.mod_eq_of_lt
        (by have := y.isLt; omega)]
      exact h
    · have he : x.val + 2 = n + y.val := by omega
      rw [he, Nat.add_mod]
      simp [Nat.mod_eq_of_lt y.isLt]
  change a ≠ b ∧
    (a.val + 1 = b.val ∨
     a.val + 2 = b.val ∨
     b.val + 1 = a.val ∨
     b.val + 2 = a.val ∨
     a.val + n = b.val + 1 ∨
     a.val + n = b.val + 2 ∨
     b.val + n = a.val + 1 ∨
     b.val + n = a.val + 2) at hab
  change a ≠ b ∧
    (finRotate n a = b ∨
     finRotate n b = a ∨
     ∃ i : Fin n,
       (a = i ∧ b = twoStepChord n hn i) ∨
       (a = twoStepChord n hn i ∧ b = i))
  refine ⟨hab.1, ?_⟩
  rcases hab.2 with h | h | h | h | h | h | h | h
  · exact Or.inl (hfirst a b (Or.inl h))
  · exact Or.inr (Or.inr
      ⟨a, Or.inl ⟨rfl,
        (hsecond a b (Or.inl h)).symm⟩⟩)
  · exact Or.inr (Or.inl
      (hfirst b a (Or.inl h)))
  · exact Or.inr (Or.inr
      ⟨b, Or.inr ⟨
        (hsecond b a (Or.inl h)).symm, rfl⟩⟩)
  · exact Or.inr (Or.inl
      (hfirst b a (Or.inr h)))
  · exact Or.inr (Or.inr
      ⟨b, Or.inr ⟨
        (hsecond b a (Or.inr h)).symm, rfl⟩⟩)
  · exact Or.inl (hfirst a b (Or.inr h))
  · exact Or.inr (Or.inr
      ⟨a, Or.inl ⟨rfl,
        (hsecond a b (Or.inr h)).symm⟩⟩)

/-- The identity map embeds the cycle square into
the graph containing every two-step chord. -/
private def cycleSquareTwoStepHom
    (n : ℕ) [NeZero n] (hn : 7 ≤ n) :
    (cycleSquareGraph n) →g
      (finiteOverlapChordGraph
        (fun i : Fin n => i)
        (twoStepChord n hn)) :=
  ⟨id, by
    intro a b hab
    exact cycleSquareGraph_adj_twoStep n hn hab⟩

/-- Every odd cycle with all two-step chords contains
a topological subdivision of K3,3. -/
theorem finiteOddChord_twoStep_hasTopologicalMinor_K33
    (n : ℕ) [NeZero n]
    (hn : 7 ≤ n) (hodd : n % 2 = 1) :
    HasTopologicalMinor
      (finiteOverlapChordGraph
        (fun i : Fin n => i)
        (twoStepChord n hn)) K33 := by
  exact
    (cycleSquareGraph_hasTopologicalMinor_K33
      n hn hodd).map
      (cycleSquareTwoStepHom n hn)
      (by
        intro a b h
        exact h)

end GraphFormalization.CycleBridge.Cycle



/-! Missing two-step chords in K3,3-free odd boundary graphs. -/
namespace GraphFormalization.CycleBridge.Cycle

open _root_.SimpleGraph GraphFormalization.TopologicalMinor

/-- A K3,3-free chord graph on an odd cyclic boundary of
length at least seven must omit some two-step chord. -/
theorem finiteOddChord_missing_twoStep_of_no_K33
    {n m : ℕ} [NeZero m]
    (hm : 7 ≤ m) (hodd : m % 2 = 1)
    (ru rv : Fin n → Fin m)
    (hNo33 :
      ¬ HasTopologicalMinor
        (finiteOverlapChordGraph ru rv) K33) :
    ∃ i : Fin m, ∀ j : Fin n,
      ({ru j, rv j} : Set (Fin m)) ≠
        ({i, twoStepChord m hm i} : Set (Fin m)) := by
  classical
  by_contra hmiss
  push Not at hmiss
  let H :=
    finiteOverlapChordGraph
      (fun i : Fin m => i) (twoStepChord m hm)
  have hsub :
      ∀ {a b : Fin m}, H.Adj a b →
        (finiteOverlapChordGraph ru rv).Adj a b := by
    intro a b hab
    change a ≠ b ∧
      (finRotate m a = b ∨
       finRotate m b = a ∨
       ∃ i : Fin m,
         (a = i ∧ b = twoStepChord m hm i) ∨
         (a = twoStepChord m hm i ∧ b = i)) at hab
    obtain ⟨hne, hadj⟩ := hab
    rcases hadj with h | h | ⟨i, h⟩
    · exact ⟨hne, Or.inl h⟩
    · exact ⟨hne, Or.inr (Or.inl h)⟩
    · obtain ⟨j, hj⟩ := hmiss i
      rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · subst a
        subst b
        exact finiteOverlapChordGraph_adj_of_endpoint_pair
          ru rv j hne hj
      · subst a
        subst b
        exact
          (finiteOverlapChordGraph_adj_of_endpoint_pair
            ru rv j hne.symm hj).symm
  let f : H →g (finiteOverlapChordGraph ru rv) :=
    ⟨id, by
      intro a b hab
      exact hsub hab⟩
  have hf : Function.Injective f := by
    intro a b h
    exact h
  have hK33 :
      HasTopologicalMinor
        (finiteOverlapChordGraph ru rv) K33 :=
    (finiteOddChord_twoStep_hasTopologicalMinor_K33
      m hm hodd).map f hf
  exact hNo33 hK33

end GraphFormalization.CycleBridge.Cycle


/-! Order-independent exclusive neighbours in a long odd chord cycle. -/
namespace GraphFormalization.CycleBridge.Cycle

/-- Two nonconsecutive chords have distinct exclusive neighbours
on both sides, independently of their endpoint ordering. -/
theorem finiteOddChord_exclusive_neighbours_any_order
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n)
    (ru rv : Fin n → Fin m)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i)
        (ru j) (rv j) ↔
          finRotate n i = j ∨ finRotate n j = i))
    {i j : Fin n} (hij : i ≠ j)
    (his : finRotate n i ≠ j)
    (hjs : finRotate n j ≠ i) :
    ∃ k l : Fin n,
      i ≠ k ∧ j ≠ k ∧
      j ≠ l ∧ i ≠ l ∧ k ≠ l ∧
      (finRotate n i = k ∨ finRotate n k = i) ∧
      (finRotate n j = l ∨ finRotate n l = j) ∧
      ¬ (finRotate n j = k ∨ finRotate n k = j) ∧
      ¬ (finRotate n i = l ∨ finRotate n l = i) ∧
      finiteEndpointCross
        (ru i) (rv i) (ru k) (rv k) ∧
      finiteEndpointCross
        (ru j) (rv j) (ru l) (rv l) ∧
      ¬ finiteEndpointCross
        (ru j) (rv j) (ru k) (rv k) ∧
      ¬ finiteEndpointCross
        (ru i) (rv i) (ru l) (rv l) := by
  classical
  have choose (a b : Fin n)
      (hab : a ≠ b)
      (has : finRotate n a ≠ b)
      (hbs : finRotate n b ≠ a) :
      ∃ t : Fin n,
        a ≠ t ∧ b ≠ t ∧
        (finRotate n a = t ∨ finRotate n t = a) ∧
        ¬ (finRotate n b = t ∨ finRotate n t = b) := by
    let s := finRotate n a
    let p := (finRotate n).symm a
    obtain ⟨hsa, hpa, _⟩ :=
      finRotate_two_neighbours (by omega : 4 ≤ n) a
    have hpstep : finRotate n p = a :=
      (finRotate n).apply_symm_apply a
    have hsb : s ≠ b := by
      intro h
      exact has (by simpa [s] using h)
    have hpb : p ≠ b := by
      intro h
      apply hbs
      rw [← h]
      exact hpstep
    by_cases hs :
        finRotate n b = s ∨ finRotate n s = b
    · refine ⟨p, hpa.symm, hpb.symm,
        Or.inr hpstep, ?_⟩
      intro hp
      have he : b = a :=
        finRotate_eq_of_adjacent_to_both_neighbours
          hn hs hp
      exact hab he.symm
    · exact ⟨s, hsa.symm, hsb.symm,
        Or.inl rfl, hs⟩
  obtain ⟨k, hik, hjk, hadjK, hnotK⟩ :=
    choose i j hij his hjs
  obtain ⟨l, hjl, hil, hadjL, hnotL⟩ :=
    choose j i hij.symm hjs his
  have hkl : k ≠ l := by
    intro h
    subst l
    exact hnotK hadjL
  have hIK :
      finiteEndpointCross
        (ru i) (rv i) (ru k) (rv k) :=
    (hcross i k hik).2 hadjK
  have hJL :
      finiteEndpointCross
        (ru j) (rv j) (ru l) (rv l) :=
    (hcross j l hjl).2 hadjL
  have hJK :
      ¬ finiteEndpointCross
        (ru j) (rv j) (ru k) (rv k) := by
    intro h
    exact hnotK ((hcross j k hjk).1 h)
  have hIL :
      ¬ finiteEndpointCross
        (ru i) (rv i) (ru l) (rv l) := by
    intro h
    exact hnotL ((hcross i l hil).1 h)
  exact ⟨k, l, hik, hjk, hjl, hil, hkl,
    hadjK, hadjL, hnotK, hnotL,
    hIK, hJL, hJK, hIL⟩

end GraphFormalization.CycleBridge.Cycle


/-! Actual four-neighbour configuration at a shared chord endpoint. -/

namespace GraphFormalization.CycleBridge.Cycle

open _root_.SimpleGraph GraphFormalization.TopologicalMinor

/-- Two successive crossing chords force four strictly ordered
boundary vertices. -/
theorem finiteOddChord_boundary_card_ge_four
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n)
    (ru rv : Fin n → Fin m)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i)) :
    4 ≤ m := by
  let i : Fin n := 0
  have his : i ≠ finRotate n i :=
    (finRotate_ne_self_of_two_le
      (by omega : 2 ≤ n) i).symm
  have hc := (hcross i (finRotate n i) his).2 (Or.inl rfl)
  change
    (min (ru i) (rv i) < min (ru (finRotate n i)) (rv (finRotate n i)) ∧
      min (ru (finRotate n i)) (rv (finRotate n i)) < max (ru i) (rv i) ∧
      max (ru i) (rv i) < max (ru (finRotate n i)) (rv (finRotate n i))) ∨
    (min (ru (finRotate n i)) (rv (finRotate n i)) < min (ru i) (rv i) ∧
      min (ru i) (rv i) < max (ru (finRotate n i)) (rv (finRotate n i)) ∧
      max (ru (finRotate n i)) (rv (finRotate n i)) < max (ru i) (rv i)) at hc
  rcases hc with hc | hc
  · have hb := (max (ru (finRotate n i)) (rv (finRotate n i))).isLt
    omega
  · have hb := (max (ru i) (rv i)).isLt
    omega

/-- A shared endpoint of two nonidentical chords is incident with four
pairwise distinct edges: the two chords and the two boundary edges. -/
theorem finiteOddChord_shared_center_four_neighbours
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n)
    (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    (i j : Fin n) (z a b : Fin m)
    (hi : ({ru i, rv i} : Set (Fin m)) = {z, a})
    (hj : ({ru j, rv j} : Set (Fin m)) = {z, b})
    (hza : z ≠ a) (hzb : z ≠ b) (hab : a ≠ b) :
    ∃ f : Fin 4 ↪ Fin m,
      ∀ t : Fin 4, (finiteOverlapChordGraph ru rv).Adj z (f t) := by
  classical
  have hm : 4 ≤ m :=
    finiteOddChord_boundary_card_ge_four hn ru rv hcross
  let H := finiteOverlapChordGraph ru rv
  have hboundary :=
    finiteOddChord_no_boundary_edges hn (by omega : 2 ≤ m)
      ru rv hcross
  have hnotboundary (k : Fin n) (x y : Fin m)
      (hxy : ({ru k, rv k} : Set (Fin m)) = {x, y}) :
      finRotate m x ≠ y ∧ finRotate m y ≠ x := by
    have hx : ru k = x ∨ ru k = y := by
      have ht : ru k ∈ ({x, y} : Set (Fin m)) := by
        rw [← hxy]
        simp
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using ht
    have hy : rv k = x ∨ rv k = y := by
      have ht : rv k ∈ ({x, y} : Set (Fin m)) := by
        rw [← hxy]
        simp
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using ht
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact (hne k (hx.trans hy.symm)).elim
    · simpa only [hx, hy] using hboundary k
    · simpa only [hx, hy] using
        (And.intro (hboundary k).2 (hboundary k).1)
    · exact (hne k (hx.trans hy.symm)).elim
  have hia := hnotboundary i z a hi
  have hjb := hnotboundary j z b hj
  let s : Fin m := finRotate m z
  let p : Fin m := (finRotate m).symm z
  have hsp0 := finRotate_two_neighbours hm z
  have has : a ≠ s := hia.1.symm
  have hbs : b ≠ s := hjb.1.symm
  have hap : a ≠ p := by
    intro h
    have hz : finRotate m a = z := by
      calc
        finRotate m a = finRotate m p := congrArg (finRotate m) h
        _ = z := (finRotate m).apply_symm_apply z
    exact hia.2 hz
  have hbp : b ≠ p := by
    intro h
    have hz : finRotate m b = z := by
      calc
        finRotate m b = finRotate m p := congrArg (finRotate m) h
        _ = z := (finRotate m).apply_symm_apply z
    exact hjb.2 hz
  have hsp : s ≠ p := hsp0.2.2
  have ha : H.Adj z a :=
    finiteOverlapChordGraph_adj_of_endpoint_pair ru rv i hza hi
  have hb : H.Adj z b :=
    finiteOverlapChordGraph_adj_of_endpoint_pair ru rv j hzb hj
  have hs : H.Adj z s := by
    change z ≠ s ∧
      (finRotate m z = s ∨ finRotate m s = z ∨
        ∃ k : Fin n,
          (z = ru k ∧ s = rv k) ∨ (z = rv k ∧ s = ru k))
    exact ⟨hsp0.1.symm, Or.inl rfl⟩
  have hp : H.Adj z p := by
    have hprev : finRotate m p = z := (finRotate m).apply_symm_apply z
    change z ≠ p ∧
      (finRotate m z = p ∨ finRotate m p = z ∨
        ∃ k : Fin n,
          (z = ru k ∧ p = rv k) ∨
          (z = rv k ∧ p = ru k))
    exact ⟨hsp0.2.1.symm, Or.inr (Or.inl hprev)⟩

  let f : Fin 4 → Fin m := ![a, b, s, p]
  have hf : Function.Injective f := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;>
      simp_all [f]
  refine ⟨⟨f, hf⟩, ?_⟩
  intro t
  fin_cases t
  · simpa [f] using ha
  · simpa [f] using hb
  · simpa [f] using hs
  · simpa [f] using hp


/-- A shared chord endpoint has four different neighbours,
none equal to the centre, so the boundary has at least five vertices. -/
theorem finiteOddChord_shared_boundary_card_ge_five
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n)
    (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    (i j : Fin n) (z a b : Fin m)
    (hi : ({ru i, rv i} : Set (Fin m)) = {z, a})
    (hj : ({ru j, rv j} : Set (Fin m)) = {z, b})
    (hza : z ≠ a) (hzb : z ≠ b) (hab : a ≠ b) :
    5 ≤ m := by
  obtain ⟨f, hf⟩ :=
    finiteOddChord_shared_center_four_neighbours
      hn ru rv hne hcross i j z a b hi hj hza hzb hab
  have hnot : ¬ Function.Surjective f := by
    intro hsurj
    obtain ⟨t, ht⟩ := hsurj z
    have hne' : z ≠ f t := (hf t).ne
    exact hne' ht.symm
  have hcard :=
    Fintype.card_lt_of_injective_not_surjective
      f f.injective hnot
  have hlt : 4 < m := by
    simpa only [Fintype.card_fin] using hcard
  omega


end GraphFormalization.CycleBridge.Cycle

end
