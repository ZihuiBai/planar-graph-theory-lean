import GraphFormalization.Embeddings.BridgeObstructions.CycleBridges

/-!
# Triangles in the bridge conflict graph

Three pairwise conflicting bridges yield a subdivision of `K₅` or `K₃,₃`.
The proof treats nonalternating conflicts first, then classifies the possible
overlaps among three pairs of alternating attachments.
-/

section

set_option maxHeartbeats 200000000

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- A route between the interiors of complementary cycle arcs gives a
three-arm fan. Split one arc at the first route endpoint and join the
other endpoint to the third terminal inside the other arc. -/
private theorem exists_fan_across_arcs (a : Fin 3 ↪ V) {B : C.Bridge}
    (p : G.Walk (a 0) (a 1)) (q : G.Walk (a 1) (a 0))
    (hp : p.IsPath) (hq : q.IsPath)
    (hpC : ∀ z ∈ p.support, z ∈ C.vertices)
    (hqC : ∀ z ∈ q.support, z ∈ C.vertices)
    (hmeet : ∀ z ∈ p.support, z ∈ q.support → z = a 0 ∨ z = a 1)
    {x y : V} (hx : x ∈ internalVertexSet p)
    (hy : y ∈ internalVertexSet q) (ha2 : a 2 ∈ internalVertexSet q)
    (R : B.Route x y) :
    x ∉ Set.range a ∧ ∃ r : ∀ i, G.Walk x (a i),
      (∀ i, (r i).IsPath) ∧
      (∀ i z, z ∈ (r i).support → z ∈ C.vertices ∨ z ∈ B.interior) ∧
      ∀ i j, i ≠ j → ∀ z ∈ (r i).support, z ∈ (r j).support → z = x := by
  classical
  have disj {z : V} (hzp : z ∈ p.support) (hzq : z ∈ internalVertexSet q) : False :=
    (hmeet z hzp hzq.1).elim hzq.2.2 hzq.2.1
  have hxA : x ∉ Set.range a := by
    rintro ⟨i, hi⟩
    fin_cases i
    · exact hx.2.1 hi.symm
    · exact hx.2.2 hi.symm
    · exact disj hx.1 (hi ▸ ha2)
  obtain ⟨t, ht, htq⟩ := hq.exists_path_in_internal hy ha2
  have hRt : (R.walk.append t).IsPath := by
    apply R.isPath.append_of_common_eq ht
    intro z hzR hzt
    rcases (R.on_cycle_iff_endpoint hzR).mp (hqC z (htq z hzt).1) with h | h
    · exact (disj (h.symm ▸ hx.1) (htq z hzt)).elim
    · exact h
  let p0 := p.takeUntil x hx.1
  let p1 := p.dropUntil x hx.1
  have hsplit : p0.append p1 = p := p.take_spec hx.1
  have hsplitPath : (p0.append p1).IsPath := hsplit.symm ▸ hp
  have hp0 : p0.support ⊆ p.support := by
    intro z hz
    rw [← hsplit]
    exact (Walk.mem_support_append_iff p0 p1).2 (Or.inl hz)

  have hp1 : p1.support ⊆ p.support := by
    intro z hz
    rw [← hsplit]
    exact (Walk.mem_support_append_iff p0 p1).2 (Or.inr hz)
  have h01 {z : V} (h0 : z ∈ p0.support) (h1 : z ∈ p1.support) : z = x := by
    by_contra hne
    exact hsplitPath.ne_of_mem_support_of_append hne h0 h1 rfl
  have hpt {z : V} (hzp : z ∈ p.support)
      (hzt : z ∈ (R.walk.append t).support) : z = x := by
    rcases (Walk.mem_support_append_iff _ _).mp hzt with hzR | hzt
    · rcases (R.on_cycle_iff_endpoint hzR).mp (hpC z hzp) with he | he
      · exact he
      · exact (disj hzp (he.symm ▸ hy)).elim
    · exact (disj hzp (htq z hzt)).elim
  let r : ∀ i : Fin 3, G.Walk x (a i) :=
    Fin.cases p0.reverse (Fin.cases p1 (Fin.cases (R.walk.append t) (fun i => i.elim0)))
  have hr0 {z : V} (hz : z ∈ (r 0).support) : z ∈ p0.support := by
    change z ∈ p0.reverse.support at hz
    simpa only [Walk.support_reverse, List.mem_reverse] using hz
  refine ⟨hxA, r, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact (hp.takeUntil hx.1).reverse
    · exact hp.dropUntil hx.1
    · exact hRt
  · intro i z hz
    fin_cases i
    · apply Or.inl
      exact hpC z (hp0 (hr0 hz))
    · exact Or.inl (hpC z (hp1 hz))
    · rcases (Walk.mem_support_append_iff _ _).mp hz with hzR | hzt
      · by_cases hzx : z = x
        · exact Or.inl (hzx.symm ▸ hpC x hx.1)
        by_cases hzy : z = y
        · exact Or.inl (hzy.symm ▸ hqC y hy.1)
        exact Or.inr (R.internal_mem z hzR hzx hzy)
      · exact Or.inl (hqC z (htq z hzt).1)
  · intro i j hij z hi hj
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact h01 (hr0 hi) hj
    · exact hpt (hp0 (hr0 hi)) hj
    · exact h01 (hr0 hj) hi
    · exact (hij rfl).elim
    · exact hpt (hp1 hi) hj
    · exact hpt (hp0 (hr0 hj)) hi
    · exact hpt (hp1 hj) hi
    · exact (hij rfl).elim

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- Two bridge tripods and a third fan whose vertices avoid the interiors
of those bridges give the nine paths of a subdivision of `K₃,₃`. -/
private theorem hasTopologicalMinor_K33_of_two_tripods_and_fan
    (B : Fin 3 ↪ C.Bridge) (a : Fin 3 ↪ V)
    (ha : ∀ i : Fin 2, ∀ j, a j ∈ (B i.castSucc).attachments)
    {x : V} (hxC : x ∈ C.vertices) (hxA : x ∉ Set.range a)
    (r : ∀ j, G.Walk x (a j)) (hr : ∀ j, (r j).IsPath)
    (hrC : ∀ j z, z ∈ (r j).support → z ∈ C.vertices ∨ z ∈ (B 2).interior)
    (hrmeet : ∀ i j, i ≠ j → ∀ z ∈ (r i).support, z ∈ (r j).support → z = x) :
    HasTopologicalMinor G K33 := by
  classical
  let T (i : Fin 2) : (B i.castSucc).Tripod a :=
    Classical.choice ((B i.castSucc).exists_tripod a (ha i))
  have haC (j : Fin 3) : a j ∈ C.vertices := (B 0).attachments_subset (ha 0 j)
  have hout (i : Fin 2) (j : Fin 3) {z : V} (hz : z ∈ (r j).support) :
      z ∉ (B i.castSucc).interior := by
    intro hzi
    rcases hrC j z hz with hC | hB
    · exact (B i.castSucc).interior_not_on_cycle hzi hC
    · exact Set.disjoint_left.mp (Bridge.interiors_disjoint
        (B.injective.ne (ne_of_lt i.castSucc_lt_last))) hzi hB
  let c : Fin 3 → V := Fin.cases (T 0).center (Fin.cases (T 1).center (fun _ => x))
  have hc0 : (T 0).center ≠ (T 1).center := by
    intro h
    have he := B.injective (Bridge.eq_of_common_interior (T 0).center_mem
      (h.symm ▸ (T 1).center_mem))
    exact (by decide : (0 : Fin 3) ≠ 1) he
  have hcx (i : Fin 2) : (T i).center ≠ x :=
    fun he => (T i).center_not_on_cycle (he.symm ▸ hxC)
  have hc : Function.Injective c := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hc0 h).elim
    · exact (hcx 0 h).elim
    · exact (hc0 h.symm).elim
    · rfl
    · exact (hcx 1 h).elim
    · exact (hcx 0 h.symm).elim
    · exact (hcx 1 h.symm).elim
    · rfl
  have hcA (i j : Fin 3) : c i ≠ a j := by
    fin_cases i
    · intro he
      change (T 0).center = a j at he
      exact (T 0).center_not_on_cycle (he.symm ▸ haC j)
    · intro he
      change (T 1).center = a j at he
      exact (T 1).center_not_on_cycle (he.symm ▸ haC j)
    · exact fun he => hxA ⟨j, he.symm⟩
  let b : Fin 3 ⊕ Fin 3 ↪ V :=
    { toFun := Sum.elim c a
      inj' := by
        rintro (i | i) (j | j) h
        · exact congrArg Sum.inl (hc h)
        · exact (hcA i j h).elim
        · exact (hcA j i h.symm).elim
        · exact congrArg Sum.inr (a.injective h) }
  let p : ∀ i j : Fin 3, G.Walk (b (.inl i)) (b (.inr j)) :=
    Fin.cases (T 0).arm (Fin.cases (T 1).arm (Fin.cases r (fun i => i.elim0)))
  have hTa (i : Fin 2) (j : Fin 3) {z : V}
      (hz : z ∈ internalVertexSet ((T i).arm j)) : z ∉ Set.range b := by
    have hzi := (T i).support_mem j z hz.1 hz.2.2
    rintro ⟨k | k, hk⟩
    · have ht (l : Fin 2) (he : (T l).center = z) : False := by
        by_cases hil : i = l
        · subst l
          exact hz.2.1 he.symm
        · exact Set.disjoint_left.mp (Bridge.interiors_disjoint
            (B.injective.ne (fun hh => hil (Fin.castSucc_inj.mp hh))))
            hzi (he ▸ (T l).center_mem)
      fin_cases k
      · exact ht 0 hk
      · exact ht 1 hk
      · exact (B i.castSucc).interior_not_on_cycle hzi (hk ▸ hxC)
    · exact (B i.castSucc).interior_not_on_cycle hzi (hk ▸ haC k)
  have hra (j : Fin 3) {z : V} (hz : z ∈ internalVertexSet (r j)) :
      z ∉ Set.range b := by
    rintro ⟨k | k, hk⟩
    · fin_cases k
      · exact hout 0 j hz.1 (hk ▸ (T 0).center_mem)
      · exact hout 1 j hz.1 (hk ▸ (T 1).center_mem)
      · exact hz.2.1 hk.symm
    · by_cases hjk : j = k
      · subst k
        exact hz.2.2 hk.symm
      · exact hz.2.1 (hrmeet j k hjk z hz.1 (hk ▸ (r k).end_mem_support))
  have hTT (i k : Fin 2) (j l : Fin 3) (hne : (i, j) ≠ (k, l)) :
      Disjoint (internalVertexSet ((T i).arm j)) (internalVertexSet ((T k).arm l)) := by
    apply Set.disjoint_left.mpr
    intro z hz ht
    by_cases hik : i = k
    · subst k
      exact hz.2.1 ((T i).common_eq_center j l
        (fun he => hne (by rw [he])) z hz.1 ht.1)
    · exact Set.disjoint_left.mp (Bridge.interiors_disjoint
        (B.injective.ne (fun he => hik (Fin.castSucc_inj.mp he))))
        ((T i).support_mem j z hz.1 hz.2.2)
        ((T k).support_mem l z ht.1 ht.2.2)
  have hTr (i : Fin 2) (j l : Fin 3) :
      Disjoint (internalVertexSet ((T i).arm j)) (internalVertexSet (r l)) :=
        Set.disjoint_left.mpr (fun z hz ht =>
      hout i l ht.1 ((T i).support_mem j z hz.1 hz.2.2))
  refine ⟨Model.ofBipartitePaths b p ?_ ?_ ?_⟩
  · intro i j
    fin_cases i
    · exact (T 0).arm_isPath j
    · exact (T 1).arm_isPath j
    · exact hr j
  · intro i j z hz
    fin_cases i
    · exact hTa 0 j hz
    · exact hTa 1 j hz
    · exact hra j hz
  · intro i j k l hne
    fin_cases i <;> fin_cases k
    · exact hTT 0 0 j l (fun he => hne (congrArg (fun t : Fin 2 × Fin 3 =>
        (t.1.castSucc, t.2)) he))
    · exact hTT 0 1 j l (by intro he; exact (by decide : (0 : Fin 2) ≠ 1) (Prod.mk.inj he).1)
    · exact hTr 0 j l
    · exact (hTT 0 1 l j (by intro he; exact (by decide : (0 : Fin 2) ≠ 1) (Prod.mk.inj he).1)).symm
    · exact hTT 1 1 j l (fun he => hne (congrArg (fun t : Fin 2 × Fin 3 =>
        (t.1.castSucc, t.2)) he))
    · exact hTr 1 j l
    · exact (hTr 0 l j).symm
    · exact (hTr 1 l j).symm
    · exact Set.disjoint_left.mpr (fun z hz ht => hz.2.1
        (hrmeet j l (fun he => hne (by rw [he])) z hz.1 ht.1))

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

lemma vertexAt_mem_forwardArc {i j k : Fin C.walk.length}
    (hij : i ≤ j) (hik : i ≤ k) (hkj : k ≤ j) :
    C.vertexAt k ∈ (C.forwardArc i j hij).support := by
  have hs : (C.forwardArc i j hij).support = ((C.walk.take j).drop i).support :=
    Walk.support_copy ((C.walk.take j).drop i)
      (by rw [Walk.take_getVert, Nat.min_eq_right hij]; rfl) rfl
  rw [hs]
  apply (Walk.mem_support_iff_exists_getVert (p := (C.walk.take j).drop i)).mpr
  refine ⟨k.val - i.val, ?_, ?_⟩
  · simp only [Walk.drop_getVert, Walk.take_getVert]
    rw [Nat.add_sub_of_le hik, Nat.min_eq_right hkj]
    rfl
  · simp only [Walk.drop_length, Walk.take_length]
    rw [Nat.min_eq_left j.isLt.le]
    exact Nat.sub_le_sub_right hkj _

lemma vertexAt_mem_wrapArc {i j k : Fin C.walk.length}
    (hk : i ≤ k ∨ k ≤ j) : C.vertexAt k ∈ (C.wrapArc i j).support := by
  change C.vertexAt k ∈ ((C.walk.drop i).append (C.walk.take j)).support
  apply (Walk.mem_support_append_iff (C.walk.drop i) (C.walk.take j)).mpr
  rcases hk with hik | hkj
  · left
    apply Walk.mem_support_iff_exists_getVert.mpr
    refine ⟨k.val - i.val, ?_, ?_⟩
    · rw [Walk.drop_getVert, Nat.add_sub_of_le hik]
      rfl
    · rw [Walk.drop_length]
      exact Nat.sub_le_sub_right k.isLt.le _
  · right
    apply Walk.mem_support_iff_exists_getVert.mpr
    refine ⟨k.val, ?_, ?_⟩
    · rw [Walk.take_getVert, Nat.min_eq_right hkj]
      rfl
    · rw [Walk.take_length, Nat.min_eq_left j.isLt.le]
      exact hkj

lemma vertexAt_mem_internal_forwardArc {i j k : Fin C.walk.length}
    (hij : i ≤ j) (hik : i < k) (hkj : k < j) :
    C.vertexAt k ∈ internalVertexSet (C.forwardArc i j hij) :=
  ⟨C.vertexAt_mem_forwardArc hij hik.le hkj.le,
    C.vertexAt.injective.ne hik.ne', C.vertexAt.injective.ne hkj.ne⟩

lemma vertexAt_mem_internal_wrapArc {i j k : Fin C.walk.length}
    (hji : j < i) (hk : i < k ∨ k < j) :
    C.vertexAt k ∈ internalVertexSet (C.wrapArc i j) := by
  refine ⟨C.vertexAt_mem_wrapArc (hk.imp le_of_lt le_of_lt), ?_, ?_⟩
  · apply C.vertexAt.injective.ne
    rcases hk with hk | hk <;> omega
  · apply C.vertexAt.injective.ne
    rcases hk with hk | hk <;> omega

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- A pair alternating with three marked points crosses one of the three
open gaps: one endpoint is inside that gap and the other is strictly
inside its complementary arc. Endpoints may coincide with the third mark. -/
private lemma gap_crossing_of_alternates_triple
    (f : Fin 3 ↪o Fin C.walk.length) {u v : Fin C.walk.length} (huv : u < v)
    (h : C.Alternates (Set.range (f.toEmbedding.trans C.vertexAt))
      {C.vertexAt u, C.vertexAt v}) :
    (f 0 < u ∧ u < f 1 ∧ (v < f 0 ∨ f 1 < v)) ∨
    (f 1 < u ∧ u < f 2 ∧ (v < f 1 ∨ f 2 < v)) ∨
    ((u < f 0 ∨ f 2 < u) ∧ f 0 < v ∧ v < f 2) ∨
    (f 0 < v ∧ v < f 1 ∧ (u < f 0 ∨ f 1 < u)) ∨
    (f 1 < v ∧ v < f 2 ∧ (u < f 1 ∨ f 2 < u)) ∨
    ((v < f 0 ∨ f 2 < v) ∧ f 0 < u ∧ u < f 2) := by
  obtain ⟨x, y, ⟨i, hi⟩, ⟨j, hj⟩, hux, hxv, hy⟩ :=
    (C.alternates_pair_iff u v huv).mp h
  have hxi : f i = x := C.vertexAt.injective hi
  have hyj : f j = y := C.vertexAt.injective hj
  subst x
  subst y
  have h01 := f.strictMono (show (0 : Fin 3) < 1 by decide)
  have h12 := f.strictMono (show (1 : Fin 3) < 2 by decide)
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
    rcases hy with hy | hy <;> omega

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- If two bridges share three cycle vertices and a third bridge alternates
with those three vertices, the cycle and the three bridges contain an
actual subdivision of `K₃,₃`. -/
theorem hasTopologicalMinor_K33_of_two_bridges_alternating_third
    (f : Fin 3 ↪o Fin C.walk.length) (B : Fin 3 ↪ C.Bridge)
    (ha : ∀ i : Fin 2, ∀ j, C.vertexAt (f j) ∈ (B i.castSucc).attachments)
    (hAlt : C.Alternates (Set.range (f.toEmbedding.trans C.vertexAt))
      (B 2).attachments) : HasTopologicalMinor G K33 := by
  classical
  let a := f.toEmbedding.trans C.vertexAt
  have hpC (i j : Fin C.walk.length) (hij : i ≤ j) :
      ∀ z ∈ (C.forwardArc i j hij).support, z ∈ C.vertices := by
    intro z hz
    obtain ⟨k, _, _, hk⟩ := C.mem_forwardArc_support hij hz
    exact hk ▸ C.vertexAt_mem k
  have hqC (i j : Fin C.walk.length) :
      ∀ z ∈ (C.wrapArc i j).support, z ∈ C.vertices := by
    intro z hz
    obtain ⟨k, _, hk⟩ := C.mem_wrapArc_support hz
    exact hk ▸ C.vertexAt_mem k
  have hmeet (i j : Fin C.walk.length) (hij : i ≤ j) :
      ∀ z ∈ (C.forwardArc i j hij).support, z ∈ (C.wrapArc j i).support →
        z = C.vertexAt i ∨ z = C.vertexAt j := by
    intro z hz hq
    obtain ⟨k, hik, hkj, hk⟩ := C.mem_forwardArc_support hij hz
    obtain ⟨l, hl, he⟩ := C.mem_wrapArc_support hq
    have hkl := C.vertexAt.injective (hk.trans he.symm)
    subst l
    have hki : k = i ∨ k = j := by rcases hl with hl | hl <;> omega
    rcases hki with rfl | rfl
    · exact Or.inl hk.symm
    · exact Or.inr hk.symm
  have finish (e : Equiv.Perm (Fin 3))
      (p : G.Walk (a (e 0)) (a (e 1))) (q : G.Walk (a (e 1)) (a (e 0)))
      (hp : p.IsPath) (hq : q.IsPath)
      (hpC : ∀ z ∈ p.support, z ∈ C.vertices)
      (hqC : ∀ z ∈ q.support, z ∈ C.vertices)
      (hm : ∀ z ∈ p.support, z ∈ q.support → z = a (e 0) ∨ z = a (e 1))
      {u v : Fin C.walk.length} (R : (B 2).Route (C.vertexAt u) (C.vertexAt v))
      (hu : C.vertexAt u ∈ internalVertexSet p)
      (hv : C.vertexAt v ∈ internalVertexSet q)
      (h2 : a (e 2) ∈ internalVertexSet q) : HasTopologicalMinor G K33 := by
    let a' := e.toEmbedding.trans a
    obtain ⟨hroot, r, hr, hrC, hrmeet⟩ :=
      C.exists_fan_across_arcs a' p q hp hq hpC hqC hm hu hv h2 R
    exact C.hasTopologicalMinor_K33_of_two_tripods_and_fan B a'
      (fun i j => ha i (e j)) (C.vertexAt_mem u) hroot r hr hrC hrmeet
  have forward (e : Equiv.Perm (Fin 3)) (he : f (e 0) < f (e 1))
      (he2 : f (e 1) < f (e 2) ∨ f (e 2) < f (e 0))
      {u v : Fin C.walk.length} (R : (B 2).Route (C.vertexAt u) (C.vertexAt v))
      (hu : f (e 0) < u ∧ u < f (e 1))
      (hv : f (e 1) < v ∨ v < f (e 0)) : HasTopologicalMinor G K33 :=
        finish e (C.forwardArc _ _ he.le) (C.wrapArc _ _)
      (C.forwardArc_isPath _ _ he.le) (C.wrapArc_isPath he)
      (hpC _ _ he.le) (hqC _ _) (hmeet _ _ he.le) R
      (C.vertexAt_mem_internal_forwardArc he.le hu.1 hu.2)
      (C.vertexAt_mem_internal_wrapArc he hv)
      (C.vertexAt_mem_internal_wrapArc he he2)
  have wrap (e : Equiv.Perm (Fin 3)) (he : f (e 1) < f (e 0))
      (he2 : f (e 1) < f (e 2) ∧ f (e 2) < f (e 0))
      {u v : Fin C.walk.length} (R : (B 2).Route (C.vertexAt u) (C.vertexAt v))
      (hu : f (e 0) < u ∨ u < f (e 1))
      (hv : f (e 1) < v ∧ v < f (e 0)) : HasTopologicalMinor G K33 :=
        finish e (C.wrapArc _ _) (C.forwardArc _ _ he.le)
      (C.wrapArc_isPath he) (C.forwardArc_isPath _ _ he.le)
      (hqC _ _) (hpC _ _ he.le)
      (fun z hz hq => (hmeet _ _ he.le z hq hz).symm) R
      (C.vertexAt_mem_internal_wrapArc he hu)
      (C.vertexAt_mem_internal_forwardArc he.le hv.1 hv.2)
      (C.vertexAt_mem_internal_forwardArc he.le he2.1 he2.2)
  obtain ⟨u, v, huv, huB, hvB, hpairs⟩ := C.exists_pair_subset_alternates hAlt
  let R := (B 2).route huB hvB (C.vertexAt.injective.ne huv.ne)
  let S := (B 2).route hvB huB (C.vertexAt.injective.ne huv.ne')
  have h01 := f.strictMono (show (0 : Fin 3) < 1 by decide)
  have h12 := f.strictMono (show (1 : Fin 3) < 2 by decide)
  have h02 := lt_trans h01 h12
  rcases C.gap_crossing_of_alternates_triple f huv hpairs with
    ⟨hu0, hu1, hv⟩ | ⟨hu1, hu2, hv⟩ | ⟨hu, hv0, hv2⟩ |
    ⟨hv0, hv1, hu⟩ | ⟨hv1, hv2, hu⟩ | ⟨hv, hu0, hu2⟩
  · exact forward 1 h01 (Or.inl h12) R ⟨hu0, hu1⟩ hv.symm
  · exact forward (finRotate 3) h12 (Or.inr h01) R ⟨hu1, hu2⟩ hv.symm
  · exact wrap (finRotate 3 ^ 2) h02 ⟨h01, h12⟩ R hu.symm ⟨hv0, hv2⟩
  · exact forward 1 h01 (Or.inl h12) S ⟨hv0, hv1⟩ hu.symm
  · exact forward (finRotate 3) h12 (Or.inr h01) S ⟨hv1, hv2⟩ hu.symm
  · exact wrap (finRotate 3 ^ 2) h02 ⟨h01, h12⟩ S hv.symm ⟨hu0, hu2⟩

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

private lemma order_three_vertices {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∈ C.vertices) (hb : b ∈ C.vertices) (hc : c ∈ C.vertices) :
    ∃ f : Fin 3 ↪o Fin C.walk.length,
      Set.range (f.toEmbedding.trans C.vertexAt) = {a, b, c} := by
  classical
  obtain ⟨i, rfl⟩ := C.range_vertexAt.symm ▸ ha
  obtain ⟨j, rfl⟩ := C.range_vertexAt.symm ▸ hb
  obtain ⟨k, rfl⟩ := C.range_vertexAt.symm ▸ hc
  have hij : i ≠ j := fun he => hab (congrArg C.vertexAt he)
  have hik : i ≠ k := fun he => hac (congrArg C.vertexAt he)
  have hjk : j ≠ k := fun he => hbc (congrArg C.vertexAt he)
  let s : Finset (Fin C.walk.length) := {i, j, k}
  have hs : s.card = 3 := by
    simp [s, hij, hik, hjk]
  refine ⟨s.orderEmbOfFin hs, ?_⟩
  change Set.range (C.vertexAt ∘ s.orderEmbOfFin hs) = _
  rw [Set.range_comp, Finset.range_orderEmbOfFin]
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    simp only [s, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> simp
  · intro hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact ⟨i, by simp [s], rfl⟩
    · exact ⟨j, by simp [s], rfl⟩
    · exact ⟨k, by simp [s], rfl⟩

/-- A nonalternating conflict forces two bridges to have the same three
attachments. A third bridge conflicting with either one then supplies
the third tripod, directly or by a route across complementary cycle arcs. -/
theorem hasTopologicalMinor_K33_of_non_alternating_conflicts
    (B : Fin 3 ↪ C.Bridge) (h01 : (B 0).Conflicts (B 1))
    (h02 : (B 0).Conflicts (B 2))
    (hnot : ¬ C.Alternates (B 0).attachments (B 1).attachments) :
    HasTopologicalMinor G K33 := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, hA, hB⟩ :=
    C.eq_triple_of_threeCommon_not_alternates (B 0).attachments_subset
      (B 1).attachments_subset (h01.resolve_left hnot) hnot
  have hAB : (B 0).attachments = (B 1).attachments := hA.trans hB.symm
  rcases h02 with hAlt | hCommon
  · have haC : a ∈ C.vertices := (B 0).attachments_subset (hA.symm ▸ (by simp))
    have hbC : b ∈ C.vertices := (B 0).attachments_subset (hA.symm ▸ (by simp))
    have hcC : c ∈ C.vertices := (B 0).attachments_subset (hA.symm ▸ (by simp))
    obtain ⟨f, hf⟩ := C.order_three_vertices hab hac hbc haC hbC hcC
    have hfA : Set.range (f.toEmbedding.trans C.vertexAt) = (B 0).attachments :=
      hf.trans hA.symm
    apply C.hasTopologicalMinor_K33_of_two_bridges_alternating_third f B
    · intro i j
      have hj : C.vertexAt (f j) ∈ (B 0).attachments := hfA ▸ Set.mem_range_self j
      fin_cases i
      · exact hj
      · exact hAB ▸ hj
    · exact hfA.symm ▸ hAlt
  · obtain ⟨d, e, g, hde, hdg, heg, hd, he, hg⟩ := hCommon
    obtain ⟨f, hf⟩ := C.order_three_vertices hde hdg heg
      ((B 0).attachments_subset hd.1) ((B 0).attachments_subset he.1)
      ((B 0).attachments_subset hg.1)
    have hm (j : Fin 3) :
        C.vertexAt (f j) ∈ (B 0).attachments ∩ (B 2).attachments := by
      have hj : C.vertexAt (f j) ∈ ({d, e, g} : Set V) := hf ▸ Set.mem_range_self j
      rcases hj with hj | hj | hj
      · exact hj.symm ▸ hd
      · exact hj.symm ▸ he
      · exact (Set.mem_singleton_iff.mp hj).symm ▸ hg
    apply C.hasTopologicalMinor_K33_of_three_bridges B (f.toEmbedding.trans C.vertexAt)
    intro i j
    fin_cases i
    · exact (hm j).1
    · exact hAB ▸ (hm j).1
    · exact (hm j).2

/-- Every conflict triangle having at least one nonalternating edge gives
a subdivision of `K₃,₃`, regardless of the ordering of its three bridges. -/
theorem hasTopologicalMinor_K33_of_conflict_triangle_not_all_alternates
    (B : Fin 3 ↪ C.Bridge)
    (hconf : ∀ i j, i ≠ j → (B i).Conflicts (B j))
    (hnot : ¬ ∀ i j, i ≠ j → C.Alternates (B i).attachments (B j).attachments) :
    HasTopologicalMinor G K33 := by
  classical
  have hperm : ∀ i j : Fin 3, i ≠ j →
      ∃ e : Equiv.Perm (Fin 3), e 0 = i ∧ e 1 = j := by decide
  push Not at hnot
  obtain ⟨i, j, hij, hnot⟩ := hnot
  obtain ⟨e, he0, he1⟩ := hperm i j hij
  apply C.hasTopologicalMinor_K33_of_non_alternating_conflicts (e.toEmbedding.trans B)
  · exact hconf (e 0) (e 1) (e.injective.ne (by decide))
  · exact hconf (e 0) (e 2) (e.injective.ne (by decide))
  · simpa only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply, he0, he1] using hnot

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- Two ordered pairs alternate exactly when their endpoints interleave. -/
lemma alternates_pairs_iff (i j k l : Fin C.walk.length) (hij : i < j) (hkl : k < l) :
    C.Alternates {C.vertexAt i, C.vertexAt j} {C.vertexAt k, C.vertexAt l} ↔
      (i < k ∧ k < j ∧ j < l) ∨ (k < i ∧ i < l ∧ l < j) := by
  rw [C.alternates_pair_iff k l hkl]
  constructor
  · rintro ⟨x, y, hx, hy, hkx, hxl, hyout⟩
    have hx' : x = i ∨ x = j := by simpa using hx
    have hy' : y = i ∨ y = j := by simpa using hy
    rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;>
      rcases hyout with hyout | hyout <;> omega
  · rintro (⟨hik, hkj, hjl⟩ | ⟨hki, hil, hlj⟩)
    · exact ⟨j, i, by simp, by simp, hkj, hjl, Or.inl hik⟩
    · exact ⟨i, j, by simp, by simp, hki, hil, Or.inr hlj⟩

/-- A pair participating in an alternation has distinct endpoints. -/
lemma left_ne_of_alternates_pair {x y : V} {A : Set V}
    (h : C.Alternates {x, y} A) : x ≠ y := by
  rintro rfl
  obtain ⟨i, j, k, l, hij, hjk, hkl, h | h⟩ := h
  · have hi : C.vertexAt i = x := by simpa using h.1
    have hk : C.vertexAt k = x := by simpa using h.2.2.1
    exact (lt_trans hij hjk).ne (C.vertexAt.injective (hi.trans hk.symm))
  · have hj : C.vertexAt j = x := by simpa using h.2.1
    have hl : C.vertexAt l = x := by simpa using h.2.2.2
    exact (lt_trans hjk hkl).ne (C.vertexAt.injective (hj.trans hl.symm))

/-- Three ordered endpoint pairs that alternate pairwise have cyclic order
`x₀ x₁ x₂ y₀ y₁ y₂` after reindexing. Hence their bridge routes and the
cycle arcs give a subdivision of `K₃,₃`. -/
theorem hasTopologicalMinor_K33_of_ordered_alternating_pairs
    (B : Fin 3 ↪ C.Bridge) (x y : Fin 3 → Fin C.walk.length)
    (hxy : ∀ i, x i < y i)
    (hx : ∀ i, C.vertexAt (x i) ∈ (B i).attachments)
    (hy : ∀ i, C.vertexAt (y i) ∈ (B i).attachments)
    (hAlt : ∀ i j, i ≠ j →
      C.Alternates {C.vertexAt (x i), C.vertexAt (y i)}
        {C.vertexAt (x j), C.vertexAt (y j)}) : HasTopologicalMinor G K33 := by
  classical
  have cross (i j : Fin 3) (hij : i ≠ j) :=
    (C.alternates_pairs_iff (x i) (y i) (x j) (y j) (hxy i) (hxy j)).mp (hAlt i j hij)
  have finish (e : Fin 3 ↪ Fin 3) (h01 : x (e 0) < x (e 1))
      (h12 : x (e 1) < x (e 2)) : HasTopologicalMinor G K33 := by
    have h02 := lt_trans h01 h12
    have hcross01 := cross (e 0) (e 1) (e.injective.ne (by decide))
    have hcross02 := cross (e 0) (e 2) (e.injective.ne (by decide))
    have hcross12 := cross (e 1) (e 2) (e.injective.ne (by decide))
    have h20 : x (e 2) < y (e 0) := by rcases hcross02 with h | h <;> omega
    have hy01 : y (e 0) < y (e 1) := by rcases hcross01 with h | h <;> omega
    have hy12 : y (e 1) < y (e 2) := by rcases hcross12 with h | h <;> omega
    let w : Fin 6 → Fin C.walk.length :=
      ![x (e 0), x (e 1), x (e 2), y (e 0), y (e 1), y (e 2)]
    have hw : StrictMono w := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      fin_cases i
      · exact h01
      · exact h12
      · exact h20
      · exact hy01
      · exact hy12
    let f : Fin 6 ↪o Fin C.walk.length := OrderEmbedding.ofStrictMono w hw
    let e' : Fin 3 ↪ Fin 3 := ⟨![0, 2, 1], by decide⟩
    exact C.hasTopologicalMinor_K33_of_three_alternating_routes f
      (e'.trans (e.trans B)) (hx (e 0)) (hy (e 0))
      (hx (e 2)) (hy (e 2)) (hy (e 1)) (hx (e 1))
  have h01 := cross 0 1 (by decide)
  have h02 := cross 0 2 (by decide)
  have h12 := cross 1 2 (by decide)
  have horder :
      (x 0 < x 1 ∧ x 1 < x 2) ∨ (x 0 < x 2 ∧ x 2 < x 1) ∨
      (x 1 < x 0 ∧ x 0 < x 2) ∨ (x 1 < x 2 ∧ x 2 < x 0) ∨
      (x 2 < x 0 ∧ x 0 < x 1) ∨ (x 2 < x 1 ∧ x 1 < x 0) := by
    rcases h01 with h01 | h01 <;> rcases h02 with h02 | h02 <;>
      rcases h12 with h12 | h12 <;> omega
  rcases horder with h | h | h | h | h | h
  · exact finish ⟨![0, 1, 2], by decide⟩ h.1 h.2
  · exact finish ⟨![0, 2, 1], by decide⟩ h.1 h.2
  · exact finish ⟨![1, 0, 2], by decide⟩ h.1 h.2
  · exact finish ⟨![1, 2, 0], by decide⟩ h.1 h.2
  · exact finish ⟨![2, 0, 1], by decide⟩ h.1 h.2
  · exact finish ⟨![2, 1, 0], by decide⟩ h.1 h.2

/-- Pairwise alternation of three bridge endpoint pairs gives a `K₃,₃`
subdivision without assumptions about their initial orientation or order. -/
theorem hasTopologicalMinor_K33_of_pairwise_alternating_pairs
    (B : Fin 3 ↪ C.Bridge) (x y : Fin 3 → V)
    (hx : ∀ i, x i ∈ (B i).attachments) (hy : ∀ i, y i ∈ (B i).attachments)
    (hAlt : ∀ i j, i ≠ j → C.Alternates {x i, y i} {x j, y j}) :
    HasTopologicalMinor G K33 := by
  classical
  have hu : ∀ i, ∃ u : Fin C.walk.length, C.vertexAt u = x i := by
    intro i
    change x i ∈ Set.range C.vertexAt
    rw [C.range_vertexAt]
    exact (B i).attachments_subset (hx i)
  have hv : ∀ i, ∃ v : Fin C.walk.length, C.vertexAt v = y i := by
    intro i
    change y i ∈ Set.range C.vertexAt
    rw [C.range_vertexAt]
    exact (B i).attachments_subset (hy i)
  choose u hu using hu
  choose v hv using hv
  have hne (i : Fin 3) : u i ≠ v i := by
    have hj : i ≠ finRotate 3 i := by fin_cases i <;> decide
    have hxy := C.left_ne_of_alternates_pair (hAlt i (finRotate 3 i) hj)
    exact fun he => hxy ((hu i).symm.trans ((congrArg C.vertexAt he).trans (hv i)))
  let l (i : Fin 3) := min (u i) (v i)
  let r (i : Fin 3) := max (u i) (v i)
  have hlr (i : Fin 3) : l i < r i := by
    rcases lt_or_gt_of_ne (hne i) with h | h
    · simpa only [l, r, min_eq_left h.le, max_eq_right h.le] using h
    · simpa only [l, r, min_eq_right h.le, max_eq_left h.le] using h
  have hp (i : Fin 3) : ({C.vertexAt (l i), C.vertexAt (r i)} : Set V) = {x i, y i} := by
    rcases le_total (u i) (v i) with h | h
    · simp only [l, r, min_eq_left h, max_eq_right h, hu, hv]
    · simp only [l, r, min_eq_right h, max_eq_left h, hu, hv, Set.pair_comm]
  have hsub (i : Fin 3) : ({C.vertexAt (l i), C.vertexAt (r i)} : Set V) ⊆ (B i).attachments := by
    rw [hp]
    intro z hz
    rcases hz with rfl | hz
    · exact hx i
    · exact (Set.mem_singleton_iff.mp hz).symm ▸ hy i
  apply C.hasTopologicalMinor_K33_of_ordered_alternating_pairs B l r hlr
    (fun i => hsub i (by simp)) (fun i => hsub i (by simp))
  intro i j hij
  rw [hp, hp]
  exact hAlt i j hij

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- If a set meets both parts of each of two partitions, some pair of its
points is separated by both partitions simultaneously. -/
private lemma exists_pair_separated_by_two_predicates {α : Type*} {S : Set α}
    {P Q : α → Prop}
    (hP : ∃ a ∈ S, ∃ b ∈ S, P a ∧ ¬ P b)
    (hQ : ∃ c ∈ S, ∃ d ∈ S, Q c ∧ ¬ Q d) :
    ∃ a ∈ S, ∃ b ∈ S, P a ∧ ¬ P b ∧
      ((Q a ∧ ¬ Q b) ∨ (Q b ∧ ¬ Q a)) := by
  classical
  obtain ⟨a, ha, b, hb, hPa, hPb⟩ := hP
  obtain ⟨c, hc, d, hd, hQc, hQd⟩ := hQ
  by_cases hQa : Q a
  · by_cases hQb : Q b
    · by_cases hPd : P d
      · exact ⟨d, hd, b, hb, hPd, hPb, Or.inr ⟨hQb, hQd⟩⟩
      · exact ⟨a, ha, d, hd, hPa, hPd, Or.inl ⟨hQa, hQd⟩⟩
    · exact ⟨a, ha, b, hb, hPa, hPb, Or.inl ⟨hQa, hQb⟩⟩
  · by_cases hQb : Q b
    · exact ⟨a, ha, b, hb, hPa, hPb, Or.inr ⟨hQb, hQa⟩⟩
    · by_cases hPc : P c
      · exact ⟨c, hc, b, hb, hPc, hPb, Or.inl ⟨hQc, hQb⟩⟩
      · exact ⟨a, ha, c, hc, hPa, hPc, Or.inr ⟨hQc, hQa⟩⟩

/-- When a set avoids both neighboring sets, it can be reduced to two
points while retaining both alternating relations, even when its two
neighbors themselves alternate. -/
theorem exists_pair_alternating_both_of_disjoint {A L R : Set V}
    (hAL : C.Alternates A L) (hAR : C.Alternates A R)
    (hdL : Disjoint A L) (hdR : Disjoint A R) :
    ∃ x y : V, x ∈ A ∧ y ∈ A ∧ x ≠ y ∧
      C.Alternates {x, y} L ∧ C.Alternates {x, y} R := by
  classical
  obtain ⟨i, j, hij, hiL, hjL, hL⟩ := C.exists_pair_subset_alternates hAL
  obtain ⟨k, l, hkl, hkR, hlR, hR⟩ := C.exists_pair_subset_alternates hAR
  obtain ⟨u, v, huA, hvA, hiu, huj, hvout⟩ := (C.alternates_pair_iff i j hij).mp hL
  obtain ⟨w, z, hwA, hzA, hkw, hwl, hzout⟩ := (C.alternates_pair_iff k l hkl).mp hR
  have hP : ∃ a ∈ {t | C.vertexAt t ∈ A}, ∃ b ∈ {t | C.vertexAt t ∈ A},
      (i < a ∧ a < j) ∧ ¬ (i < b ∧ b < j) := ⟨u, huA, v, hvA, ⟨hiu, huj⟩, by rcases hvout with h | h <;> omega⟩
  have hQ : ∃ a ∈ {t | C.vertexAt t ∈ A}, ∃ b ∈ {t | C.vertexAt t ∈ A},
      (k < a ∧ a < l) ∧ ¬ (k < b ∧ b < l) := ⟨w, hwA, z, hzA, ⟨hkw, hwl⟩, by rcases hzout with h | h <;> omega⟩
  obtain ⟨a, ha, b, hb, hPa, hPb, hQ⟩ := exists_pair_separated_by_two_predicates hP hQ
  have houtL {t : Fin C.walk.length} (ht : C.vertexAt t ∈ A)
      (hnot : ¬ (i < t ∧ t < j)) : t < i ∨ j < t := by
    have hti : t ≠ i := fun he => Set.disjoint_left.mp hdL ht (he.symm ▸ hiL)
    have htj : t ≠ j := fun he => Set.disjoint_left.mp hdL ht (he.symm ▸ hjL)
    omega
  have houtR {t : Fin C.walk.length} (ht : C.vertexAt t ∈ A)
      (hnot : ¬ (k < t ∧ t < l)) : t < k ∨ l < t := by
    have htk : t ≠ k := fun he => Set.disjoint_left.mp hdR ht (he.symm ▸ hkR)
    have htl : t ≠ l := fun he => Set.disjoint_left.mp hdR ht (he.symm ▸ hlR)
    omega
  have hab : C.vertexAt a ≠ C.vertexAt b := by
    intro he
    exact hPb (C.vertexAt.injective he ▸ hPa)
  have hpairL : ({C.vertexAt i, C.vertexAt j} : Set V) ⊆ L := by
    intro t ht
    rcases ht with rfl | ht
    · exact hiL
    · exact (Set.mem_singleton_iff.mp ht).symm ▸ hjL
  have hpairR : ({C.vertexAt k, C.vertexAt l} : Set V) ⊆ R := by
    intro t ht
    rcases ht with rfl | ht
    · exact hkR
    · exact (Set.mem_singleton_iff.mp ht).symm ▸ hlR
  refine ⟨C.vertexAt a, C.vertexAt b, ha, hb, hab, ?_, ?_⟩
  · apply C.alternates_mono Set.Subset.rfl hpairL
    exact (C.alternates_pair_iff i j hij).mpr
      ⟨a, b, by simp, by simp, hPa.1, hPa.2, houtL hb hPb⟩
  · apply C.alternates_mono Set.Subset.rfl hpairR
    apply (C.alternates_pair_iff k l hkl).mpr
    rcases hQ with ⟨hQa, hQb⟩ | ⟨hQb, hQa⟩
    · exact ⟨a, b, by simp, by simp, hQa.1, hQa.2, houtR hb hQb⟩
    · exact ⟨b, a, by simp, by simp, hQb.1, hQb.2, houtR ha hQa⟩

/-- Three disjoint sets that alternate pairwise admit simultaneous
two-point choices preserving all three alternating relations. -/
theorem exists_pairs_of_pairwise_disjoint_alternates (A : Fin 3 → Set V)
    (hd : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hAlt : ∀ i j, i ≠ j → C.Alternates (A i) (A j)) :
    ∃ x y : Fin 3 → V, (∀ i, x i ∈ A i ∧ y i ∈ A i) ∧
      ∀ i j, i ≠ j → C.Alternates {x i, y i} {x j, y j} := by
  classical
  obtain ⟨x0, y0, hx0, hy0, _, h01, h02⟩ := C.exists_pair_alternating_both_of_disjoint
    (hAlt 0 1 (by decide)) (hAlt 0 2 (by decide))
    (hd 0 1 (by decide)) (hd 0 2 (by decide))
  have hP0 : ({x0, y0} : Set V) ⊆ A 0 := Set.pair_subset hx0 hy0
  obtain ⟨x1, y1, hx1, hy1, _, h10, h12⟩ := C.exists_pair_alternating_both_of_disjoint
    (C.alternates_symm h01) (hAlt 1 2 (by decide))
    ((hd 1 0 (by decide)).mono_right hP0) (hd 1 2 (by decide))
  have hP1 : ({x1, y1} : Set V) ⊆ A 1 := Set.pair_subset hx1 hy1
  obtain ⟨x2, y2, hx2, hy2, _, h20, h21⟩ := C.exists_pair_alternating_both_of_disjoint
    (C.alternates_symm h02) (C.alternates_symm h12)
    ((hd 2 0 (by decide)).mono_right hP0) ((hd 2 1 (by decide)).mono_right hP1)
  refine ⟨![x0, x1, x2], ![y0, y1, y2], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨hx0, hy0⟩
    · exact ⟨hx1, hy1⟩
    · exact ⟨hx2, hy2⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact C.alternates_symm h10
    · exact C.alternates_symm h20
    · exact h10
    · exact (hij rfl).elim
    · exact C.alternates_symm h21
    · exact h20
    · exact h21
    · exact (hij rfl).elim

/-- A conflict triangle with pairwise disjoint attachment sets contains
a subdivision of `K₃,₃`; both endpoint selection and routing are proved. -/
theorem hasTopologicalMinor_K33_of_disjoint_alternating_attachments
    (B : Fin 3 ↪ C.Bridge)
    (hd : ∀ i j, i ≠ j → Disjoint (B i).attachments (B j).attachments)
    (hAlt : ∀ i j, i ≠ j → C.Alternates (B i).attachments (B j).attachments) :
    HasTopologicalMinor G K33 := by
  obtain ⟨x, y, hxy, hAlt⟩ :=
    C.exists_pairs_of_pairwise_disjoint_alternates (fun i => (B i).attachments) hd hAlt
  exact C.hasTopologicalMinor_K33_of_pairwise_alternating_pairs B x y
    (fun i => (hxy i).1) (fun i => (hxy i).2) hAlt

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- A tripod attached at positions 0, 2, 4, crossed by routes 0--3 and
1--4 in two other bridges, gives a subdivision of `K₃,₃`. This includes
shared attachments, for which simultaneous alternating pair selection
can fail. -/
theorem hasTopologicalMinor_K33_of_tripod_and_two_crossing_routes
    (f : Fin 5 ↪o Fin C.walk.length) (B : Fin 3 ↪ C.Bridge)
    (hT : ∀ j : Fin 3, C.vertexAt (f (![0, 2, 4] j)) ∈ (B 0).attachments)
    (h03 : C.vertexAt (f 0) ∈ (B 1).attachments ∧ C.vertexAt (f 3) ∈ (B 1).attachments)
    (h14 : C.vertexAt (f 1) ∈ (B 2).attachments ∧ C.vertexAt (f 4) ∈ (B 2).attachments) :
    HasTopologicalMinor G K33 := by
  classical
  let a : Fin 5 ↪ V := f.toEmbedding.trans C.vertexAt
  have ha (i : Fin 5) : a i ∈ C.vertices := C.vertexAt_mem (f i)
  have hne (i j : Fin 5) (h : i ≠ j) : a i ≠ a j := a.injective.ne h
  let L : Fin 2 ↪ Fin 5 := ⟨![1, 3], by decide⟩
  let R : Fin 3 ↪ Fin 5 := ⟨![0, 2, 4], by decide⟩
  obtain ⟨T⟩ := (B 0).exists_tripod (R.trans a) hT
  let P := (B 1).route h03.1 h03.2 (hne 0 3 (by decide))
  let Q := (B 2).route h14.1 h14.2 (hne 1 4 (by decide))
  let A01 := C.forwardArc (f 0) (f 1) (f.monotone (by decide))
  let A12 := C.forwardArc (f 1) (f 2) (f.monotone (by decide))
  let A23 := C.forwardArc (f 2) (f 3) (f.monotone (by decide))
  let A34 := C.forwardArc (f 3) (f 4) (f.monotone (by decide))
  let region (t : Fin 6) (x : V) : Prop :=
    if ht : t.val < 4 then ∃ k, C.Gap f ⟨t.val, by omega⟩ k ∧ C.vertexAt k = x
    else x ∈ (B ⟨t.val - 4 + 1, by have := t.isLt; omega⟩).interior
  have hav (t : Fin 6) {x : V} (hx : region t x) : x ∉ Set.range a := by
    rintro ⟨j, he⟩
    dsimp only [region] at hx
    split_ifs at hx with ht
    · obtain ⟨k, hk, hke⟩ := hx
      exact C.gap_avoids_marked f _ j hk (C.vertexAt.injective (hke.trans he.symm))
    · exact (B _).interior_not_on_cycle hx (he ▸ C.vertexAt_mem (f j))
  have hdisj {t u : Fin 6} (hne : t ≠ u) {x : V}
      (htx : region t x) (hux : region u x) : False := by
    dsimp only [region] at htx hux
    by_cases ht : t.val < 4 <;> by_cases hu : u.val < 4
    · simp [ht] at htx
      simp [hu] at hux
      obtain ⟨k, hk, hke⟩ := htx
      obtain ⟨l, hl, hle⟩ := hux
      have he : k = l := C.vertexAt.injective (hke.trans hle.symm)
      subst l
      exact C.gap_disjoint f
        (fun h =>
          hne (Fin.ext (congrArg (Fin.val : Fin 5 → ℕ) h)))
        hk hl

    · simp [ht] at htx
      simp [hu] at hux
      obtain ⟨k, _, hk⟩ := htx
      exact (B _).interior_not_on_cycle hux
        (hk ▸ C.vertexAt_mem k)

    · simp [ht] at htx
      simp [hu] at hux
      obtain ⟨k, _, hk⟩ := hux
      exact (B _).interior_not_on_cycle htx
        (hk ▸ C.vertexAt_mem k)

    · simp [ht] at htx
      simp [hu] at hux
      have hB :=
        B.injective (Bridge.eq_of_common_interior htx hux)
      have hv := congrArg Fin.val hB
      have he : t = u := by
        apply Fin.ext
        change t.val - 4 + 1 = u.val - 4 + 1 at hv
        omega
      exact hne he
  have hout (t : Fin 6) {x : V} (hx : region t x) : x ∉ (B 0).interior := by
    intro h0x
    dsimp only [region] at hx
    split_ifs at hx with ht
    · obtain ⟨k, _, hk⟩ := hx
      exact (B 0).interior_not_on_cycle h0x (hk ▸ C.vertexAt_mem k)
    · have he := congrArg Fin.val (B.injective (Bridge.eq_of_common_interior hx h0x))
      change t.val - 4 + 1 = 0 at he
      omega

  let q : ∀ i : Fin 2, ∀ j : Fin 3, G.Walk (a (L i)) (a (R j)) :=
    Fin.cases
      (Fin.cases A01.reverse (Fin.cases A12 (Fin.cases Q.walk (fun j => j.elim0))))
      (Fin.cases
        (Fin.cases P.walk.reverse (Fin.cases A23.reverse (Fin.cases A34 (fun j => j.elim0))))
        (fun i => i.elim0))
  let label : Fin 2 → Fin 3 → Fin 6 := ![![0, 1, 5], ![4, 2, 3]]
  have hlabel : ∀ i j k l, (i, j) ≠ (k, l) → label i j ≠ label k l := by decide
  have hq (i : Fin 2) (j : Fin 3) : (q i j).IsPath := by
    fin_cases i <;> fin_cases j
    · exact (C.forwardArc_isPath (f 0) (f 1) (f.monotone (by decide))).reverse
    · exact C.forwardArc_isPath (f 1) (f 2) (f.monotone (by decide))
    · exact Q.isPath
    · exact P.isPath.reverse
    · exact (C.forwardArc_isPath (f 2) (f 3) (f.monotone (by decide))).reverse
    · exact C.forwardArc_isPath (f 3) (f 4) (f.monotone (by decide))
  have hloc (i : Fin 2) (j : Fin 3) {x : V}
      (hx : x ∈ internalVertexSet (q i j)) : region (label i j) x := by
    fin_cases i <;> fin_cases j
    · change x ∈ internalVertexSet A01.reverse at hx
      rw [internalVertexSet_reverse] at hx
      obtain ⟨k, hik, hkj, hk⟩ := C.internal_forwardArc _ hx
      exact ⟨k, ⟨hik, hkj⟩, hk⟩
    · change x ∈ internalVertexSet A12 at hx
      obtain ⟨k, hik, hkj, hk⟩ := C.internal_forwardArc _ hx
      exact ⟨k, ⟨hik, hkj⟩, hk⟩
    · exact Q.internal_mem x hx.1 hx.2.1 hx.2.2
    · change x ∈ internalVertexSet P.walk.reverse at hx
      rw [internalVertexSet_reverse] at hx
      exact P.internal_mem x hx.1 hx.2.1 hx.2.2
    · change x ∈ internalVertexSet A23.reverse at hx
      rw [internalVertexSet_reverse] at hx
      obtain ⟨k, hik, hkj, hk⟩ := C.internal_forwardArc _ hx
      exact ⟨k, ⟨hik, hkj⟩, hk⟩
    · change x ∈ internalVertexSet A34 at hx
      obtain ⟨k, hik, hkj, hk⟩ := C.internal_forwardArc _ hx
      exact ⟨k, ⟨hik, hkj⟩, hk⟩
  have hcenter (i : Fin 5) : T.center ≠ a i :=
    fun he => T.center_not_on_cycle (he.symm ▸ ha i)
  let b : Fin 3 ⊕ Fin 3 ↪ V :=
    { toFun := Sum.elim (Fin.cases T.center (Fin.cases (a 1) (fun _ => a 3))) (fun j => a (R j))
      inj' := by
        rintro (i | i) (j | j) h <;> fin_cases i <;> fin_cases j <;>
          first | rfl | exact (hcenter _ h).elim | exact (hcenter _ h.symm).elim |
            exact (hne _ _ (by decide) h).elim }
  let p : ∀ i j : Fin 3, G.Walk (b (.inl i)) (b (.inr j)) :=
    Fin.cases T.arm (Fin.cases (q 0) (Fin.cases (q 1) (fun i => i.elim0)))
  have hTa (j : Fin 3) {x : V} (hx : x ∈ internalVertexSet (T.arm j)) :
      x ∉ Set.range b := by
    have hxI := T.mem_interior_of_mem_internalVertexSet_arm j hx
    rintro ⟨k | k, hk⟩
    · fin_cases k
      · exact hx.2.1 hk.symm
      · exact (B 0).interior_not_on_cycle hxI (hk ▸ ha 1)
      · exact (B 0).interior_not_on_cycle hxI (hk ▸ ha 3)
    · exact (B 0).interior_not_on_cycle hxI (hk ▸ ha (R k))
  have hqa (i : Fin 2) (j : Fin 3) {x : V} (hx : x ∈ internalVertexSet (q i j)) :
      x ∉ Set.range b := by
    have hl := hloc i j hx
    rintro ⟨k | k, hk⟩
    · fin_cases k
      · exact hout _ hl (hk ▸ T.center_mem)
      · exact hav _ hl ⟨1, hk⟩
      · exact hav _ hl ⟨3, hk⟩
    · exact hav _ hl ⟨R k, hk⟩
  have hTq (j : Fin 3) (i : Fin 2) (l : Fin 3) :
      Disjoint (internalVertexSet (T.arm j)) (internalVertexSet (q i l)) :=
        Set.disjoint_left.mpr (fun x hx hy =>
      hout _ (hloc i l hy) (T.mem_interior_of_mem_internalVertexSet_arm j hx))
  have hqq (i k : Fin 2) (j l : Fin 3) (hne : (i, j) ≠ (k, l)) :
      Disjoint (internalVertexSet (q i j)) (internalVertexSet (q k l)) :=
    Set.disjoint_left.mpr (fun _ hx hy =>
      hdisj (hlabel i j k l hne) (hloc i j hx) (hloc k l hy))
  refine ⟨Model.ofBipartitePaths b p ?_ ?_ ?_⟩
  · intro i j
    fin_cases i
    · exact T.arm_isPath j
    · exact hq 0 j
    · exact hq 1 j
  · intro i j x hx
    fin_cases i
    · exact hTa j hx
    · exact hqa 0 j hx
    · exact hqa 1 j hx
  · intro i j k l hne
    fin_cases i <;> fin_cases k
    · exact Set.disjoint_left.mpr (fun x hx hy => hx.2.1
        (T.common_eq_center j l (fun he => hne (by rw [he])) x hx.1 hy.1))
    · exact hTq j 0 l
    · exact hTq j 1 l
    · exact (hTq l 0 j).symm
    · exact hqq 0 0 j l (fun he => hne (congrArg
        (fun t : Fin 2 × Fin 3 => (t.1.succ, t.2)) he))
    · exact hqq 0 1 j l (by intro he; exact (by decide : (0 : Fin 2) ≠ 1) (Prod.mk.inj he).1)
    · exact (hTq l 1 j).symm
    · exact hqq 1 0 j l (by intro he; exact (by decide : (1 : Fin 2) ≠ 0) (Prod.mk.inj he).1)
    · exact hqq 1 1 j l (fun he => hne (congrArg
        (fun t : Fin 2 × Fin 3 => (t.1.succ, t.2)) he))

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- If the attachments shared by one bridge with the other two bridges
alternate around the carrier cycle, the four witnessing vertices all belong
to the first bridge while opposite pairs belong to the other two. The existing
four-attachment construction therefore gives a `K₅` or `K₃,₃` subdivision. -/
theorem hasTopologicalMinor_of_alternating_attachment_intersections
    (B : Fin 3 ↪ C.Bridge)
    (hCross : C.Alternates
      ((B 0).attachments ∩ (B 1).attachments)
      ((B 0).attachments ∩ (B 2).attachments)) :
    HasTopologicalMinor G K5 ∨ HasTopologicalMinor G K33 := by
  classical
  obtain ⟨i, j, k, l, hij, hjk, hkl, hCross | hCross⟩ := hCross
  · let w : Fin 4 → Fin C.walk.length := ![i, j, k, l]
    have hw : StrictMono w := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro t
      fin_cases t
      · exact hij
      · exact hjk
      · exact hkl
    let f : Fin 4 ↪o Fin C.walk.length := OrderEmbedding.ofStrictMono w hw
    apply C.hasTopologicalMinor_of_four_attachments f B
    · intro t
      fin_cases t
      · simpa [f, w] using hCross.1.1
      · simpa [f, w] using hCross.2.1.1
      · simpa [f, w] using hCross.2.2.1.1
      · simpa [f, w] using hCross.2.2.2.1
    · constructor
      · simpa [f, w] using hCross.1.2
      · simpa [f, w] using hCross.2.2.1.2
    · constructor
      · simpa [f, w] using hCross.2.1.2
      · simpa [f, w] using hCross.2.2.2.2
  · let w : Fin 4 → Fin C.walk.length := ![i, j, k, l]
    have hw : StrictMono w := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro t
      fin_cases t
      · exact hij
      · exact hjk
      · exact hkl
    let f : Fin 4 ↪o Fin C.walk.length := OrderEmbedding.ofStrictMono w hw
    let e : Fin 3 ↪ Fin 3 := ⟨![0, 2, 1], by decide⟩
    apply C.hasTopologicalMinor_of_four_attachments f (e.trans B)
    · intro t
      fin_cases t
      · simpa [f, w, e] using hCross.1.1
      · simpa [f, w, e] using hCross.2.1.1
      · simpa [f, w, e] using hCross.2.2.1.1
      · simpa [f, w, e] using hCross.2.2.2.1
    · constructor
      · simpa [f, w, e] using hCross.1.2
      · simpa [f, w, e] using hCross.2.2.1.2
    · constructor
      · simpa [f, w, e] using hCross.2.1.2
      · simpa [f, w, e] using hCross.2.2.2.2

/-- For three bridges, either some two families of common attachments interleave
and already yield a Kuratowski obstruction, or at every bridge its intersections
with the other two bridges are nonalternating. This is the normal form needed
for the remaining overlap analysis. -/
theorem obstruction_or_pairwise_intersections_non_alternating
    (B : Fin 3 ↪ C.Bridge) :
    (HasTopologicalMinor G K5 ∨ HasTopologicalMinor G K33) ∨
      (¬ C.Alternates
          ((B 0).attachments ∩ (B 1).attachments)
          ((B 0).attachments ∩ (B 2).attachments)) ∧
       ¬ C.Alternates
          ((B 1).attachments ∩ (B 0).attachments)
          ((B 1).attachments ∩ (B 2).attachments) ∧
       ¬ C.Alternates
          ((B 2).attachments ∩ (B 0).attachments)
          ((B 2).attachments ∩ (B 1).attachments) := by
  classical
  by_cases h0 : C.Alternates
      ((B 0).attachments ∩ (B 1).attachments)
      ((B 0).attachments ∩ (B 2).attachments)
  · exact Or.inl
      (C.hasTopologicalMinor_of_alternating_attachment_intersections B h0)
  by_cases h1 : C.Alternates
      ((B 1).attachments ∩ (B 0).attachments)
      ((B 1).attachments ∩ (B 2).attachments)
  · let e : Fin 3 ↪ Fin 3 := ⟨![1, 0, 2], by decide⟩
    have hObs :=
      C.hasTopologicalMinor_of_alternating_attachment_intersections
        (e.trans B) (by simpa [e] using h1)
    exact Or.inl hObs
  by_cases h2 : C.Alternates
      ((B 2).attachments ∩ (B 0).attachments)
      ((B 2).attachments ∩ (B 1).attachments)
  · let e : Fin 3 ↪ Fin 3 := ⟨![2, 0, 1], by decide⟩
    have hObs :=
      C.hasTopologicalMinor_of_alternating_attachment_intersections
        (e.trans B) (by simpa [e] using h2)
    exact Or.inl hObs
  exact Or.inr ⟨h0, h1, h2⟩

/-- A pairwise alternating triangle either gives a forbidden subdivision or has
overlapping attachment sets whose two intersections at each bridge do not
alternate. -/
theorem obstruction_or_noninterleaving_overlap_of_all_alternating_triangle
    (B : Fin 3 ↪ C.Bridge)
    (hAlt : ∀ i j, i ≠ j →
      C.Alternates (B i).attachments (B j).attachments) :
    (HasTopologicalMinor G K5 ∨ HasTopologicalMinor G K33) ∨
      ((¬ ∀ i j, i ≠ j →
          Disjoint (B i).attachments (B j).attachments) ∧
       ¬ C.Alternates
          ((B 0).attachments ∩ (B 1).attachments)
          ((B 0).attachments ∩ (B 2).attachments) ∧
       ¬ C.Alternates
          ((B 1).attachments ∩ (B 0).attachments)
          ((B 1).attachments ∩ (B 2).attachments) ∧
       ¬ C.Alternates
          ((B 2).attachments ∩ (B 0).attachments)
          ((B 2).attachments ∩ (B 1).attachments)) := by
  classical
  by_cases hd :
      ∀ i j, i ≠ j →
        Disjoint (B i).attachments (B j).attachments
  · exact Or.inl
      (Or.inr
        (C.hasTopologicalMinor_K33_of_disjoint_alternating_attachments
          B hd hAlt))
  rcases C.obstruction_or_pairwise_intersections_non_alternating B with
    hObs | hResidual
  · exact Or.inl hObs
  · exact Or.inr ⟨hd, hResidual⟩

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- Six cyclically ordered vertices with a tripod at positions 1, 3, 5,
a route from 0 to 2, and a route from 1 to 4 contain a subdivision of
`K₃,₃`. This is the first overlap configuration not covered by the
five-point tripod construction: one crossing route shares a tripod
attachment, while the other crosses the adjacent cycle gap. -/
theorem hasTopologicalMinor_K33_of_six_point_tripod_overlap
    (f : Fin 6 ↪o Fin C.walk.length) (B : Fin 3 ↪ C.Bridge)
    (hT : ∀ j : Fin 3,
      C.vertexAt (f (![1, 3, 5] j)) ∈ (B 0).attachments)
    (h02 : C.vertexAt (f 0) ∈ (B 1).attachments ∧
      C.vertexAt (f 2) ∈ (B 1).attachments)
    (h14 : C.vertexAt (f 1) ∈ (B 2).attachments ∧
      C.vertexAt (f 4) ∈ (B 2).attachments) :
    HasTopologicalMinor G K33 := by
  classical
  let a : Fin 6 ↪ V := f.toEmbedding.trans C.vertexAt
  let R : Fin 3 ↪ Fin 6 := ⟨![1, 3, 5], by decide⟩
  have ha (i : Fin 6) : a i ∈ C.vertices :=
    C.vertexAt_mem (f i)
  have hne (i j : Fin 6) (h : i ≠ j) : a i ≠ a j :=
    a.injective.ne h
  obtain ⟨T⟩ := (B 0).exists_tripod (R.trans a) hT
  let P := (B 1).route h02.1 h02.2 (hne 0 2 (by decide))
  let Q := (B 2).route h14.1 h14.2 (hne 1 4 (by decide))
  let A01 := C.forwardArc (f 0) (f 1) (f.monotone (by decide))
  let A23 := C.forwardArc (f 2) (f 3) (f.monotone (by decide))
  let A34 := C.forwardArc (f 3) (f 4) (f.monotone (by decide))
  let A45 := C.forwardArc (f 4) (f 5) (f.monotone (by decide))
  let A50 := C.wrapArc (f 5) (f 0)
  /- The route 0--2 and the cycle arc 2--3 meet only at position 2.
  Their concatenation is therefore a simple path from 0 to 3. -/
  have hPAmeet {x : V}
      (hxP : x ∈ P.walk.support) (hxA : x ∈ A23.support) :
      x = a 2 := by
    have hxC : x ∈ C.vertices := by
      change x ∈
        (C.forwardArc (f 2) (f 3)
          (f.monotone (by decide))).support at hxA
      obtain ⟨k, _, _, hk⟩ :=
        C.mem_forwardArc_support _ hxA
      exact hk ▸ C.vertexAt_mem k
    rcases (P.on_cycle_iff_endpoint hxP).mp hxC with h | h
    · subst x
      change a 0 ∈
        (C.forwardArc (f 2) (f 3)
          (f.monotone (by decide))).support at hxA
      obtain ⟨k, h2k, _, hk⟩ :=
        C.mem_forwardArc_support _ hxA
      have hk0 : k = f 0 := by
        apply C.vertexAt.injective
        simpa [a] using hk
      have h02' :=
        f.strictMono (show (0 : Fin 6) < 2 by decide)
      subst k
      exact (not_le_of_gt h02' h2k).elim
    · exact h
  have hPA : (P.walk.append A23).IsPath := by
    apply P.isPath.append_of_common_eq
      (C.forwardArc_isPath
        (f 2) (f 3) (f.monotone (by decide)))
    intro x hxP hxA
    exact hPAmeet hxP hxA
  /- The six non-tripod paths occupy five disjoint cycle gaps, the
  interiors of the two route bridges, and the single join vertex at
  position 2. -/
  let g : Fin 5 ↪ Fin 6 := ⟨![0, 2, 3, 4, 5], by decide⟩
  let region (t : Fin 8) (x : V) : Prop :=
    if ht : t.val < 5 then
      ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧ C.vertexAt k = x
    else if t.val = 5 then
      x ∈ (B 1).interior
    else if t.val = 6 then
      x ∈ (B 2).interior
    else
      x = a 2
  have gap_on_cycle {s : Fin 6} {x : V}
      (hx : ∃ k, C.Gap f s k ∧ C.vertexAt k = x) :
      x ∈ C.vertices := by
    obtain ⟨k, _, hk⟩ := hx
    exact hk ▸ C.vertexAt_mem k
  have gap_avoids_marked {s : Fin 6} {x : V}
      (hx : ∃ k, C.Gap f s k ∧ C.vertexAt k = x)
      (j : Fin 6) : x ≠ a j := by
    rintro rfl
    obtain ⟨k, hk, he⟩ := hx
    apply C.gap_avoids_marked f s j hk
    apply C.vertexAt.injective
    simpa [a] using he
  have h12B : B 1 ≠ B 2 :=
    fun h =>
      (show (1 : Fin 3) ≠ 2 by decide) (B.injective h)
  have h10B : B 1 ≠ B 0 :=
    fun h =>
      (show (1 : Fin 3) ≠ 0 by decide) (B.injective h)
  have h20B : B 2 ≠ B 0 :=
    fun h =>
      (show (2 : Fin 3) ≠ 0 by decide) (B.injective h)
  /- Distinct regions cannot meet. -/
  have hdisj {t u : Fin 8} (htu : t ≠ u) {x : V}
      (htx : region t x) (hux : region u x) : False := by
    by_cases ht : t.val < 5
    · have htx' :
          ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧
            C.vertexAt k = x := by
        simpa [region, ht] using htx
      by_cases hu : u.val < 5
      · have hux' :
            ∃ k, C.Gap f (g ⟨u.val, hu⟩) k ∧
              C.vertexAt k = x := by
          simpa [region, hu] using hux
        obtain ⟨k, hk, hkx⟩ := htx'
        obtain ⟨l, hl, hlx⟩ := hux'
        have hkl : k = l :=
          C.vertexAt.injective (hkx.trans hlx.symm)
        subst l
        have hgu :
            g ⟨t.val, ht⟩ ≠ g ⟨u.val, hu⟩ := by
          intro he
          have hidx :
              (⟨t.val, ht⟩ : Fin 5) =
                ⟨u.val, hu⟩ :=
            g.injective he
          have hval : t.val = u.val := by
            simpa using congrArg Fin.val hidx
          exact htu (Fin.ext hval)
        exact C.gap_disjoint f hgu hk hl
      · by_cases hu5 : u.val = 5
        · have huI : x ∈ (B 1).interior := by
            simpa [region, hu, hu5] using hux
          exact (B 1).interior_not_on_cycle huI
            (gap_on_cycle htx')
        · by_cases hu6 : u.val = 6
          · have huI : x ∈ (B 2).interior := by
              simpa [region, hu, hu5, hu6] using hux
            exact (B 2).interior_not_on_cycle huI
              (gap_on_cycle htx')
          · have hux' : x = a 2 := by
              simpa [region, hu, hu5, hu6] using hux
            exact (gap_avoids_marked htx' 2) hux'
    · by_cases hu : u.val < 5
      · have hux' :
            ∃ k, C.Gap f (g ⟨u.val, hu⟩) k ∧
              C.vertexAt k = x := by
          simpa [region, hu] using hux
        by_cases ht5 : t.val = 5
        · have htI : x ∈ (B 1).interior := by
            simpa [region, ht, ht5] using htx
          exact (B 1).interior_not_on_cycle htI
            (gap_on_cycle hux')
        · by_cases ht6 : t.val = 6
          · have htI : x ∈ (B 2).interior := by
              simpa [region, ht, ht5, ht6] using htx
            exact (B 2).interior_not_on_cycle htI
              (gap_on_cycle hux')
          · have htx' : x = a 2 := by
              simpa [region, ht, ht5, ht6] using htx
            exact (gap_avoids_marked hux' 2) htx'
      · by_cases ht5 : t.val = 5
        · have htI : x ∈ (B 1).interior := by
            simpa [region, ht, ht5] using htx
          by_cases hu5 : u.val = 5
          · exact htu (Fin.ext (ht5.trans hu5.symm))
          · by_cases hu6 : u.val = 6
            · have huI : x ∈ (B 2).interior := by
                simpa [region, hu, hu5, hu6] using hux
              exact Set.disjoint_left.mp
                (Bridge.interiors_disjoint h12B) htI huI
            · have hux' : x = a 2 := by
                simpa [region, hu, hu5, hu6] using hux
              exact (B 1).interior_not_on_cycle htI
                (hux'.symm ▸ ha 2)
        · by_cases ht6 : t.val = 6
          · have htI : x ∈ (B 2).interior := by
              simpa [region, ht, ht5, ht6] using htx
            by_cases hu5 : u.val = 5
            · have huI : x ∈ (B 1).interior := by
                simpa [region, hu, hu5] using hux
              exact Set.disjoint_left.mp
                (Bridge.interiors_disjoint h12B).symm
                htI huI
            · by_cases hu6 : u.val = 6
              · exact htu (Fin.ext (ht6.trans hu6.symm))
              · have hux' : x = a 2 := by
                  simpa [region, hu, hu5, hu6] using hux
                exact (B 2).interior_not_on_cycle htI
                  (hux'.symm ▸ ha 2)
          · have htx' : x = a 2 := by
              simpa [region, ht, ht5, ht6] using htx
            by_cases hu5 : u.val = 5
            · have huI : x ∈ (B 1).interior := by
                simpa [region, hu, hu5] using hux
              exact (B 1).interior_not_on_cycle huI
                (htx'.symm ▸ ha 2)
            · by_cases hu6 : u.val = 6
              · have huI : x ∈ (B 2).interior := by
                  simpa [region, hu, hu5, hu6] using hux
                exact (B 2).interior_not_on_cycle huI
                  (htx'.symm ▸ ha 2)
              · have ht7 : t.val = 7 := by
                  have := t.isLt
                  omega
                have hu7 : u.val = 7 := by
                  have := u.isLt
                  omega
                exact htu (Fin.ext (ht7.trans hu7.symm))
  /- No region used by the six auxiliary paths can enter the tripod
  bridge interior. -/
  have hout (t : Fin 8) {x : V} (hx : region t x) :
      x ∉ (B 0).interior := by
    intro hx0
    by_cases ht : t.val < 5
    · have hx' :
          ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧
            C.vertexAt k = x := by
        simpa [region, ht] using hx
      exact (B 0).interior_not_on_cycle hx0
        (gap_on_cycle hx')
    · by_cases ht5 : t.val = 5
      · have hx1 : x ∈ (B 1).interior := by
          simpa [region, ht, ht5] using hx
        exact Set.disjoint_left.mp
          (Bridge.interiors_disjoint h10B) hx1 hx0
      · by_cases ht6 : t.val = 6
        · have hx2 : x ∈ (B 2).interior := by
            simpa [region, ht, ht5, ht6] using hx
          exact Set.disjoint_left.mp
            (Bridge.interiors_disjoint h20B) hx2 hx0
        · have he : x = a 2 := by
            simpa [region, ht, ht5, ht6] using hx
          exact (B 0).interior_not_on_cycle hx0
            (he.symm ▸ ha 2)
  /-
  The explicit embedding of the two cycle branch vertices fixes the indices of
  the dependent path family.
  -/
  let L : Fin 2 ↪ Fin 6 := ⟨![0, 4], by decide⟩
  /- The six auxiliary paths join positions 0 and 4 to the three
  tripod attachments 1, 3 and 5. -/
  let q : ∀ i : Fin 2, ∀ j : Fin 3,
      G.Walk (a (L i)) (a (R j)) :=
    Fin.cases
      (Fin.cases A01
        (Fin.cases (P.walk.append A23)
          (Fin.cases A50.reverse
            (fun j => j.elim0))))
      (Fin.cases
        (Fin.cases Q.walk.reverse
          (Fin.cases A34.reverse
            (Fin.cases A45
              (fun j => j.elim0))))
        (fun i => i.elim0))
  let labels : Fin 2 → Fin 3 → Finset (Fin 8) :=
    ![![{0}, {1, 5, 7}, {4}],
      ![{6}, {2}, {3}]]
  have hlabels :
      ∀ i j k l, (i, j) ≠ (k, l) →
        Disjoint (labels i j) (labels k l) := by
    decide
  have hq (i : Fin 2) (j : Fin 3) :
      (q i j).IsPath := by
    fin_cases i <;> fin_cases j
    · exact C.forwardArc_isPath
        (f 0) (f 1) (f.monotone (by decide))
    · exact hPA
    · exact
        (C.wrapArc_isPath
          (f.strictMono
            (show (0 : Fin 6) < 5 by decide))).reverse
    · exact Q.isPath.reverse
    · exact
        (C.forwardArc_isPath
          (f 3) (f 4) (f.monotone (by decide))).reverse
    · exact C.forwardArc_isPath
        (f 4) (f 5) (f.monotone (by decide))
  /- Locate every internal vertex of an auxiliary path in one of its
  assigned disjoint regions. The concatenated 0--3 path has three
  possibilities: bridge-1 interior, the join vertex a₂, or gap 2--3. -/
  have hloc (i : Fin 2) (j : Fin 3) {x : V}
      (hx : x ∈ internalVertexSet (q i j)) :
      ∃ t ∈ labels i j, region t x := by
    fin_cases i <;> fin_cases j
    · change x ∈ internalVertexSet A01 at hx
      obtain ⟨k, hik, hkj, hk⟩ :=
        C.internal_forwardArc _ hx
      refine ⟨0, by simp [labels], ?_⟩
      have hgap :
          ∃ k, C.Gap f 0 k ∧ C.vertexAt k = x :=
        ⟨k, ⟨hik, hkj⟩, hk⟩
      simpa [region, g, Gap] using hgap
    · change x ∈
        internalVertexSet (P.walk.append A23) at hx
      rcases (Walk.mem_support_append_iff _ _).mp hx.1 with
        hxP | hxA
      · by_cases hx0 : x = a 0
        · exact (hx.2.1 hx0).elim
        by_cases hx2 : x = a 2
        · refine ⟨7, by simp [labels], ?_⟩
          simpa [region] using hx2
        · have hxI : x ∈ (B 1).interior :=
            P.internal_mem x hxP hx0 hx2
          refine ⟨5, by simp [labels], ?_⟩
          simpa [region] using hxI
      · by_cases hx2 : x = a 2
        · refine ⟨7, by simp [labels], ?_⟩
          simpa [region] using hx2
        by_cases hx3 : x = a 3
        · exact (hx.2.2 hx3).elim
        have hxA' : x ∈ internalVertexSet A23 :=
          ⟨hxA, hx2, hx3⟩
        obtain ⟨k, hik, hkj, hk⟩ :=
          C.internal_forwardArc _ hxA'
        refine ⟨1, by simp [labels], ?_⟩
        have hgap :
            ∃ k, C.Gap f 2 k ∧ C.vertexAt k = x :=
          ⟨k, ⟨hik, hkj⟩, hk⟩
        simpa [region, g, Gap] using hgap
    · change x ∈ internalVertexSet A50.reverse at hx
      rw [internalVertexSet_reverse] at hx
      obtain ⟨k, hk, he⟩ :=
        C.internal_wrapArc hx
      refine ⟨4, by simp [labels], ?_⟩
      have hgap :
          ∃ k, C.Gap f 5 k ∧ C.vertexAt k = x :=
        ⟨k, hk, he⟩
      simpa [region, g, Gap] using hgap
    · change x ∈ internalVertexSet Q.walk.reverse at hx
      rw [internalVertexSet_reverse] at hx
      have hxI : x ∈ (B 2).interior :=
        Q.internal_mem x hx.1 hx.2.1 hx.2.2
      refine ⟨6, by simp [labels], ?_⟩
      simpa [region] using hxI
    · change x ∈ internalVertexSet A34.reverse at hx
      rw [internalVertexSet_reverse] at hx
      obtain ⟨k, hik, hkj, hk⟩ :=
        C.internal_forwardArc _ hx
      refine ⟨2, by simp [labels], ?_⟩
      have hgap :
          ∃ k, C.Gap f 3 k ∧ C.vertexAt k = x :=
        ⟨k, ⟨hik, hkj⟩, hk⟩
      simpa [region, g, Gap] using hgap
    · change x ∈ internalVertexSet A45 at hx
      obtain ⟨k, hik, hkj, hk⟩ :=
        C.internal_forwardArc _ hx
      refine ⟨3, by simp [labels], ?_⟩
      have hgap :
          ∃ k, C.Gap f 4 k ∧ C.vertexAt k = x :=
        ⟨k, ⟨hik, hkj⟩, hk⟩
      simpa [region, g, Gap] using hgap
  have hcenter (i : Fin 6) : T.center ≠ a i :=
    fun he =>
      T.center_not_on_cycle (he.symm ▸ ha i)
  /- The left branch vertices are the tripod center and the cycle
  vertices at positions 0 and 4. The right branch vertices are the
  tripod attachments at positions 1, 3 and 5. -/
  let b : Fin 3 ⊕ Fin 3 ↪ V :=
    { toFun :=
        Sum.elim
          (Fin.cases T.center
            (Fin.cases (a 0)
              (Fin.cases (a 4)
                (fun i => i.elim0))))
          (fun j => a (R j))
      inj' := by
        rintro (i | i) (j | j) h <;>
          fin_cases i <;> fin_cases j <;>
          first
          | rfl
          | exact (hcenter _ h).elim
          | exact (hcenter _ h.symm).elim
          | exact (hne _ _ (by decide) h).elim }
  /- Every region avoids all six branch vertices of the intended
  `K₃,₃` model. -/
  have hav (t : Fin 8) {x : V}
      (hx : region t x) :
      x ∉ Set.range b := by
    rintro ⟨k | k, hk⟩
    · fin_cases k
      · change T.center = x at hk
        by_cases ht : t.val < 5
        · have hx' :
              ∃ r,
                C.Gap f (g ⟨t.val, ht⟩) r ∧
                  C.vertexAt r = x := by
            simpa [region, ht] using hx
          exact T.center_not_on_cycle
            (hk ▸ gap_on_cycle hx')
        · by_cases ht5 : t.val = 5
          · have hx1 : x ∈ (B 1).interior := by
              simpa [region, ht, ht5] using hx
            exact Set.disjoint_left.mp
              (Bridge.interiors_disjoint h10B)
              hx1 (hk ▸ T.center_mem)
          · by_cases ht6 : t.val = 6
            · have hx2 : x ∈ (B 2).interior := by
                simpa [region, ht, ht5, ht6] using hx
              exact Set.disjoint_left.mp
                (Bridge.interiors_disjoint h20B)
                hx2 (hk ▸ T.center_mem)
            · have he : x = a 2 := by
                simpa [region, ht, ht5, ht6] using hx
              exact hcenter 2 (hk.trans he)
      · change a 0 = x at hk
        by_cases ht : t.val < 5
        · have hx' :
              ∃ r,
                C.Gap f (g ⟨t.val, ht⟩) r ∧
                  C.vertexAt r = x := by
            simpa [region, ht] using hx
          exact (gap_avoids_marked hx' 0) hk.symm
        · by_cases ht5 : t.val = 5
          · have hx1 : x ∈ (B 1).interior := by
              simpa [region, ht, ht5] using hx
            exact (B 1).interior_not_on_cycle hx1
              (hk ▸ ha 0)
          · by_cases ht6 : t.val = 6
            · have hx2 : x ∈ (B 2).interior := by
                simpa [region, ht, ht5, ht6] using hx
              exact (B 2).interior_not_on_cycle hx2
                (hk ▸ ha 0)
            · have he : x = a 2 := by
                simpa [region, ht, ht5, ht6] using hx
              exact hne 0 2 (by decide) (hk.trans he)
      · change a 4 = x at hk
        by_cases ht : t.val < 5
        · have hx' :
              ∃ r,
                C.Gap f (g ⟨t.val, ht⟩) r ∧
                  C.vertexAt r = x := by
            simpa [region, ht] using hx
          exact (gap_avoids_marked hx' 4) hk.symm
        · by_cases ht5 : t.val = 5
          · have hx1 : x ∈ (B 1).interior := by
              simpa [region, ht, ht5] using hx
            exact (B 1).interior_not_on_cycle hx1
              (hk ▸ ha 4)
          · by_cases ht6 : t.val = 6
            · have hx2 : x ∈ (B 2).interior := by
                simpa [region, ht, ht5, ht6] using hx
              exact (B 2).interior_not_on_cycle hx2
                (hk ▸ ha 4)
            · have he : x = a 2 := by
                simpa [region, ht, ht5, ht6] using hx
              exact hne 4 2 (by decide) (hk.trans he)
    · change a (R k) = x at hk
      by_cases ht : t.val < 5
      · have hx' :
            ∃ r,
              C.Gap f (g ⟨t.val, ht⟩) r ∧
                C.vertexAt r = x := by
          simpa [region, ht] using hx
        exact
          (gap_avoids_marked hx' (R k)) hk.symm
      · by_cases ht5 : t.val = 5
        · have hx1 : x ∈ (B 1).interior := by
            simpa [region, ht, ht5] using hx
          exact (B 1).interior_not_on_cycle hx1
            (hk ▸ ha (R k))
        · by_cases ht6 : t.val = 6
          · have hx2 : x ∈ (B 2).interior := by
              simpa [region, ht, ht5, ht6] using hx
            exact (B 2).interior_not_on_cycle hx2
              (hk ▸ ha (R k))
          · have he : x = a 2 := by
              simpa [region, ht, ht5, ht6] using hx
            have hR2 : R k ≠ (2 : Fin 6) := by
              fin_cases k <;> decide
            exact hne (R k) 2 hR2 (hk.trans he)
  have hTa (j : Fin 3) {x : V}
      (hx : x ∈ internalVertexSet (T.arm j)) :
      x ∉ Set.range b := by
    have hxI :=
      T.mem_interior_of_mem_internalVertexSet_arm j hx
    rintro ⟨k | k, hk⟩
    · fin_cases k
      · exact hx.2.1 hk.symm
      · exact
          (B 0).interior_not_on_cycle hxI
            (hk ▸ ha 0)
      · exact
          (B 0).interior_not_on_cycle hxI
            (hk ▸ ha 4)
    · exact
        (B 0).interior_not_on_cycle hxI
          (hk ▸ ha (R k))
  have hqa (i : Fin 2) (j : Fin 3) {x : V}
      (hx : x ∈ internalVertexSet (q i j)) :
      x ∉ Set.range b := by
    obtain ⟨t, _, htx⟩ := hloc i j hx
    exact hav t htx
  have hTq (j : Fin 3) (i : Fin 2) (l : Fin 3) :
      Disjoint
        (internalVertexSet (T.arm j))
        (internalVertexSet (q i l)) := by
    apply Set.disjoint_left.mpr
    intro x hxT hxq
    obtain ⟨t, _, htx⟩ := hloc i l hxq
    exact hout t htx
      (T.support_mem j x hxT.1 hxT.2.2)
  have hqq (i k : Fin 2) (j l : Fin 3)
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
      exact Finset.disjoint_left.mp
        (hlabels i j k l hne') ht hu
    exact hdisj htu htx hux
  let p : ∀ i j : Fin 3,
      G.Walk (b (.inl i)) (b (.inr j)) :=
    Fin.cases T.arm
      (Fin.cases (q 0)
        (Fin.cases (q 1)
          (fun i => i.elim0)))
  refine ⟨Model.ofBipartitePaths b p ?_ ?_ ?_⟩
  · intro i j
    fin_cases i
    · exact T.arm_isPath j
    · exact hq 0 j
    · exact hq 1 j
  · intro i j x hx
    fin_cases i
    · exact hTa j hx
    · exact hqa 0 j hx
    · exact hqa 1 j hx
  · intro i j k l hne'
    fin_cases i <;> fin_cases k
    · exact Set.disjoint_left.mpr
        (fun x hx hy =>
          hx.2.1
            (T.common_eq_center j l
              (fun he => hne' (by rw [he]))
              x hx.1 hy.1))
    · exact hTq j 0 l
    · exact hTq j 1 l
    · exact (hTq l 0 j).symm
    · exact hqq 0 0 j l
        (fun he =>
          hne'
            (congrArg
              (fun t : Fin 2 × Fin 3 =>
                (t.1.succ, t.2))
              he))
    · exact hqq 0 1 j l
        (by
          intro he
          exact
            (show (0 : Fin 2) ≠ 1 by decide)
              (Prod.mk.inj he).1)
    · exact (hTq l 1 j).symm
    · exact hqq 1 0 j l
        (by
          intro he
          exact
            (show (1 : Fin 2) ≠ 0 by decide)
              (Prod.mk.inj he).1)
    · exact hqq 1 1 j l
        (fun he =>
          hne'
            (congrArg
              (fun t : Fin 2 × Fin 3 =>
                (t.1.succ, t.2))
              he))

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- Nonalternation of the two intersection families at one set is inherited
by smaller subsets. This lets the later overlap analysis discard irrelevant
attachments without losing the noninterleaving hypothesis. -/
lemma nonalternates_intersections_mono
    {A L R A' L' R' : Set V}
    (hA : A' ⊆ A) (hL : L' ⊆ L) (hR : R' ⊆ R)
    (hN : ¬ C.Alternates (A ∩ L) (A ∩ R)) :
    ¬ C.Alternates (A' ∩ L') (A' ∩ R') := by
  intro h
  have hAL : A' ∩ L' ⊆ A ∩ L := by
    intro x hx
    exact ⟨hA hx.1, hL hx.2⟩
  have hAR : A' ∩ R' ⊆ A ∩ R := by
    intro x hx
    exact ⟨hA hx.1, hR hx.2⟩
  exact hN (C.alternates_mono hAL hAR h)

/-- A pairwise alternating triple with an attachment overlap has a finite
normalized kernel. After cyclically relabelling the three sets, the first two
share a specified cycle vertex. Each set retains between two and five points,
all three alternating relations are preserved, and at most fourteen distinct
cycle vertices remain.

The common point is inserted only after choosing the alternating witnesses.
Thus it is retained even when the original overlap point does not participate
in any particular four-point witness for alternation. -/
theorem exists_small_normalized_overlap_kernel
    (B : Fin 3 ↪ C.Bridge)
    (hAlt : ∀ i j, i ≠ j →
      C.Alternates (B i).attachments (B j).attachments)
    (hOverlap : ¬ ∀ i j, i ≠ j →
      Disjoint (B i).attachments (B j).attachments) :
    ∃ e : Equiv.Perm (Fin 3),
      ∃ z : Fin C.walk.length,
        ∃ s : Fin 3 → Finset V,
          C.vertexAt z ∈ s 0 ∧
          C.vertexAt z ∈ s 1 ∧
          (∀ i, (s i : Set V) ⊆ (B (e i)).attachments) ∧
          (∀ i, 2 ≤ (s i).card ∧ (s i).card ≤ 5) ∧
          (∀ i j, i ≠ j → C.Alternates (s i) (s j)) ∧
          ((s 0 : Set V) ∪ (s 1 : Set V) ∪ (s 2 : Set V)).ncard ≤ 14 := by
  classical

  have meet (i j : Fin 3)
      (hnd : ¬ Disjoint (B i).attachments (B j).attachments) :
      ∃ x : V, x ∈ (B i).attachments ∧ x ∈ (B j).attachments := by
    by_contra h
    apply hnd
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    exact h ⟨x, hxi, hxj⟩

  have finish (e : Equiv.Perm (Fin 3))
      (hx : ∃ x : V,
        x ∈ (B (e 0)).attachments ∧
        x ∈ (B (e 1)).attachments) :
      ∃ z : Fin C.walk.length,
        ∃ s : Fin 3 → Finset V,
          C.vertexAt z ∈ s 0 ∧
          C.vertexAt z ∈ s 1 ∧
          (∀ i, (s i : Set V) ⊆ (B (e i)).attachments) ∧
          (∀ i, 2 ≤ (s i).card ∧ (s i).card ≤ 5) ∧
          (∀ i j, i ≠ j → C.Alternates (s i) (s j)) ∧
          ((s 0 : Set V) ∪ (s 1 : Set V) ∪ (s 2 : Set V)).ncard ≤ 14 := by
    obtain ⟨x, hx0, hx1⟩ := hx

    have hxC : x ∈ C.vertices :=
      (B (e 0)).attachments_subset hx0
    have hxRange : x ∈ Set.range C.vertexAt := by
      rw [C.range_vertexAt]
      exact hxC
    obtain ⟨z, hzx⟩ := hxRange
    subst x

    let A : Fin 3 → Set V :=
      fun i => (B (e i)).attachments

    have hA : ∀ i j, i ≠ j →
        C.Alternates (A i) (A j) := by
      intro i j hij
      exact hAlt (e i) (e j) (e.injective.ne hij)

    obtain ⟨t, htSub, htSize, htAlt, _⟩ :=
      C.exists_small_subsets_of_pairwise_alternates A hA

    /- Insert the shared attachment into the first two witness sets.
    The third set is unchanged. -/
    let s : Fin 3 → Finset V :=
      ![insert (C.vertexAt z) (t 0),
        insert (C.vertexAt z) (t 1),
        t 2]

    have hsSub (i : Fin 3) :
        (s i : Set V) ⊆ (B (e i)).attachments := by
      fin_cases i
      · intro y hy
        have hy' :
            y = C.vertexAt z ∨ y ∈ t 0 := by
          simpa [s] using hy
        rcases hy' with rfl | hy
        · exact hx0
        · exact htSub 0 hy

      · intro y hy
        have hy' :
            y = C.vertexAt z ∨ y ∈ t 1 := by
          simpa [s] using hy
        rcases hy' with rfl | hy
        · exact hx1
        · exact htSub 1 hy

      · intro y hy
        apply htSub 2
        simpa [s] using hy

    have hsize (i : Fin 3) :
        2 ≤ (s i).card ∧ (s i).card ≤ 5 := by
      fin_cases i
      · have ht := htSize 0
        by_cases hz : C.vertexAt z ∈ t 0
        · have h :
              2 ≤ (t 0).card ∧ (t 0).card ≤ 5 := by
            omega
          simpa [s, hz] using h
        · have h :
              2 ≤ (t 0).card + 1 ∧
                (t 0).card + 1 ≤ 5 := by
            omega
          simpa [s, hz] using h

      · have ht := htSize 1
        by_cases hz : C.vertexAt z ∈ t 1
        · have h :
              2 ≤ (t 1).card ∧ (t 1).card ≤ 5 := by
            omega
          simpa [s, hz] using h
        · have h :
              2 ≤ (t 1).card + 1 ∧
                (t 1).card + 1 ≤ 5 := by
            omega
          simpa [s, hz] using h

      · have ht := htSize 2
        change 2 ≤ (t 2).card ∧ (t 2).card ≤ 5
        omega

    have htMono (i : Fin 3) :
        (t i : Set V) ⊆ (s i : Set V) := by
      fin_cases i
      · intro x hx
        change x ∈ t 0 at hx
        change x ∈ insert (C.vertexAt z) (t 0)
        exact Finset.mem_insert_of_mem hx
      · intro x hx
        change x ∈ t 1 at hx
        change x ∈ insert (C.vertexAt z) (t 1)
        exact Finset.mem_insert_of_mem hx
      · intro x hx
        change x ∈ t 2 at hx
        change x ∈ t 2
        exact hx

    have hsAlt : ∀ i j, i ≠ j →
        C.Alternates (s i) (s j) := by
      intro i j hij
      exact C.alternates_mono
        (htMono i) (htMono j) (htAlt i j hij)

    have htotal :
        ((s 0 : Set V) ∪ (s 1 : Set V) ∪
          (s 2 : Set V)).ncard ≤ 14 := by
      simp only [← Finset.coe_union, Set.ncard_coe_finset]
      have h01 :=
        Finset.card_union_le (s 0) (s 1)
      have h012 :=
        Finset.card_union_le (s 0 ∪ s 1) (s 2)
      have h0 := (hsize 0).2
      have h1 := (hsize 1).2
      have h2 : (s 2).card ≤ 4 := by
        simpa [s] using (htSize 2).2
      omega

    refine ⟨z, s, ?_, ?_, hsSub, hsize, hsAlt, htotal⟩
    · simp [s]
    · simp [s]

  /- There are only three unordered pairs of bridges. Relabel so that
  an overlapping pair occupies positions 0 and 1. -/
  by_cases h01 :
      Disjoint (B 0).attachments (B 1).attachments
  · by_cases h02 :
        Disjoint (B 0).attachments (B 2).attachments
    · by_cases h12 :
          Disjoint (B 1).attachments (B 2).attachments
      · have hall :
            ∀ i j, i ≠ j →
              Disjoint (B i).attachments (B j).attachments := by
          intro i j hij
          fin_cases i <;> fin_cases j
          · exact (hij rfl).elim
          · exact h01
          · exact h02
          · exact h01.symm
          · exact (hij rfl).elim
          · exact h12
          · exact h02.symm
          · exact h12.symm
          · exact (hij rfl).elim
        exact (hOverlap hall).elim

      · let e : Equiv.Perm (Fin 3) :=
          finRotate 3
        have he0 : e 0 = 1 := by
          decide
        have he1 : e 1 = 2 := by
          decide
        refine ⟨e, ?_⟩
        apply finish e
        obtain ⟨x, hx1, hx2⟩ := meet 1 2 h12
        exact ⟨x, he0 ▸ hx1, he1 ▸ hx2⟩

    · let e : Equiv.Perm (Fin 3) :=
        Equiv.swap 1 2
      have he0 : e 0 = 0 := by
        decide
      have he1 : e 1 = 2 := by
        decide
      refine ⟨e, ?_⟩
      apply finish e
      obtain ⟨x, hx0, hx2⟩ := meet 0 2 h02
      exact ⟨x, he0 ▸ hx0, he1 ▸ hx2⟩

  · refine ⟨1, ?_⟩
    apply finish 1
    simpa using meet 0 1 h01

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- If two alternating sets share a cycle vertex, then one of the two sets
contains two further distinct cycle vertices besides the shared one.

Indeed, an alternation is witnessed by four strictly ordered cycle positions.
The common vertex can occupy at most one of those four positions. If it occurs
in the pair belonging to one set, the opposite pair belongs to the other set
and avoids the common vertex; otherwise the first pair itself avoids it. -/
lemma exists_two_other_attachments_of_common_alternates
    {A B : Set V} {z : Fin C.walk.length}
    (hzA : C.vertexAt z ∈ A)
    (hzB : C.vertexAt z ∈ B)
    (hAB : C.Alternates A B) :
    (∃ p q : Fin C.walk.length,
        p ≠ q ∧ p ≠ z ∧ q ≠ z ∧
        C.vertexAt z ∈ A ∧
        C.vertexAt p ∈ A ∧
        C.vertexAt q ∈ A) ∨
      ∃ p q : Fin C.walk.length,
        p ≠ q ∧ p ≠ z ∧ q ≠ z ∧
        C.vertexAt z ∈ B ∧
        C.vertexAt p ∈ B ∧
        C.vertexAt q ∈ B := by
  obtain ⟨i, j, k, l, hij, hjk, hkl, h | h⟩ := hAB

  · by_cases hz : z = i ∨ z = k
    · have hjz : j ≠ z := by
        rcases hz with hzi | hzk
        · subst z
          omega
        · subst z
          omega
      have hlz : l ≠ z := by
        rcases hz with hzi | hzk
        · subst z
          omega
        · subst z
          omega
      exact Or.inr
        ⟨j, l, by omega, hjz, hlz,
          hzB, h.2.1, h.2.2.2⟩

    · have hiz : i ≠ z := by
        intro he
        apply hz
        exact Or.inl he.symm
      have hkz : k ≠ z := by
        intro he
        apply hz
        exact Or.inr he.symm
      exact Or.inl
        ⟨i, k, by omega, hiz, hkz,
          hzA, h.1, h.2.2.1⟩

  · by_cases hz : z = j ∨ z = l
    · have hiz : i ≠ z := by
        rcases hz with hzj | hzl
        · subst z
          omega
        · subst z
          omega
      have hkz : k ≠ z := by
        rcases hz with hzj | hzl
        · subst z
          omega
        · subst z
          omega
      exact Or.inr
        ⟨i, k, by omega, hiz, hkz,
          hzB, h.1, h.2.2.1⟩

    · have hjz : j ≠ z := by
        intro he
        apply hz
        exact Or.inl he.symm
      have hlz : l ≠ z := by
        intro he
        apply hz
        exact Or.inr he.symm
      exact Or.inl
        ⟨j, l, by omega, hjz, hlz,
          hzA, h.2.1, h.2.2.2⟩

/-- An overlapping pair inside a pairwise alternating triangle can be
normalized so that bridge `0` contains three cyclically ordered attachments,
and one of these three attachments is also an attachment of bridge `1`.

The finite kernel is retained. Thus every bridge still has at most five
relevant attachments and all three alternating relations survive. The point
of the theorem is that the overlap now has a genuine tripod side rather than
merely a common attachment. This is the form used by the subsequent five-
and six-point obstruction analysis. -/
theorem exists_ordered_tripod_overlap_kernel
    (B : Fin 3 ↪ C.Bridge)
    (hAlt : ∀ i j, i ≠ j →
      C.Alternates (B i).attachments (B j).attachments)
    (hOverlap : ¬ ∀ i j, i ≠ j →
      Disjoint (B i).attachments (B j).attachments) :
    ∃ D : Fin 3 ↪ C.Bridge,
      ∃ s : Fin 3 → Finset V,
        ∃ f : Fin 3 ↪o Fin C.walk.length,
          ∃ r : Fin 3,
            (∀ i, (s i : Set V) ⊆ (D i).attachments) ∧
            (∀ i, 2 ≤ (s i).card ∧ (s i).card ≤ 5) ∧
            (∀ i j, i ≠ j →
              C.Alternates (s i) (s j)) ∧
            (∀ j, C.vertexAt (f j) ∈ s 0) ∧
            C.vertexAt (f r) ∈ s 1 := by
  classical

  obtain ⟨e, z, s, hz0, hz1, hsSub, hsize, hsAlt, _⟩ :=
    C.exists_small_normalized_overlap_kernel B hAlt hOverlap

  let D : Fin 3 ↪ C.Bridge :=
    e.toEmbedding.trans B

  have hsubD (i : Fin 3) :
      (s i : Set V) ⊆ (D i).attachments := by
    simpa [D] using hsSub i

  /- Order three distinct cycle positions consisting of a shared attachment
  and two further attachments of the same kernel set. The resulting ordered
  triple still contains the shared point, although its position in the
  ordered triple is not fixed in advance. -/
  have orderTripod
      (S : Fin 3 → Finset V)
      {z p q : Fin C.walk.length}
      (hpq : p ≠ q) (hpz : p ≠ z) (hqz : q ≠ z)
      (hzS0 : C.vertexAt z ∈ S 0)
      (hpS0 : C.vertexAt p ∈ S 0)
      (hqS0 : C.vertexAt q ∈ S 0)
      (hzS1 : C.vertexAt z ∈ S 1) :
      ∃ f : Fin 3 ↪o Fin C.walk.length,
        ∃ r : Fin 3,
          (∀ j, C.vertexAt (f j) ∈ S 0) ∧
          C.vertexAt (f r) ∈ S 1 := by
    have hzp :
        C.vertexAt z ≠ C.vertexAt p :=
      C.vertexAt.injective.ne (Ne.symm hpz)
    have hzq :
        C.vertexAt z ≠ C.vertexAt q :=
      C.vertexAt.injective.ne (Ne.symm hqz)
    have hpq' :
        C.vertexAt p ≠ C.vertexAt q :=
      C.vertexAt.injective.ne hpq

    obtain ⟨f, hf⟩ :=
      C.order_three_vertices hzp hzq hpq'
        (C.vertexAt_mem z)
        (C.vertexAt_mem p)
        (C.vertexAt_mem q)

    have hfS (j : Fin 3) :
        C.vertexAt (f j) ∈ S 0 := by
      have hj :
          C.vertexAt (f j) ∈
            ({C.vertexAt z,
              C.vertexAt p,
              C.vertexAt q} : Set V) :=
        hf ▸ Set.mem_range_self j
      rcases hj with hj | hj | hj
      · exact hj.symm ▸ hzS0
      · exact hj.symm ▸ hpS0
      · exact
          (Set.mem_singleton_iff.mp hj).symm ▸ hqS0

    have hzRange :
        C.vertexAt z ∈
          Set.range (f.toEmbedding.trans C.vertexAt) := by
      rw [hf]
      simp

    obtain ⟨r, hr⟩ := hzRange

    have hrz : f r = z := by
      apply C.vertexAt.injective
      simpa using hr

    refine ⟨f, r, hfS, ?_⟩
    simpa [hrz] using hzS1

  have h01 :
      C.Alternates (s 0) (s 1) :=
    hsAlt 0 1 (by decide)

  rcases
      C.exists_two_other_attachments_of_common_alternates
        (A := (s 0 : Set V))
        (B := (s 1 : Set V))
        (z := z) hz0 hz1 h01 with h0 | h1

  /- The first kernel set already supplies the tripod side. -/
  · obtain
      ⟨p, q, hpq, hpz, hqz, hzS0, hpS0, hqS0⟩ := h0

    obtain ⟨f, r, hfS, hfr⟩ :=
      orderTripod s hpq hpz hqz
        hzS0 hpS0 hqS0 hz1

    exact
      ⟨D, s, f, r,
        hsubD, hsize, hsAlt, hfS, hfr⟩

  /- Otherwise the second kernel set supplies the tripod side. Swap the
  first two bridge labels and the corresponding finite kernel sets. This
  preserves every alternating relation and places the tripod bridge at
  index zero, which is the convention used by the obstruction constructors. -/
  · obtain
      ⟨p, q, hpq, hpz, hqz, hzS1, hpS1, hqS1⟩ := h1

    let τ : Fin 3 ↪ Fin 3 :=
      ⟨![1, 0, 2], by decide⟩

    let E : Fin 3 ↪ C.Bridge :=
      τ.trans D

    let S : Fin 3 → Finset V :=
      fun i => s (τ i)

    have hsubE (i : Fin 3) :
        (S i : Set V) ⊆ (E i).attachments := by
      intro x hx
      change x ∈ (D (τ i)).attachments
      apply hsubD (τ i)
      simpa [S] using hx

    have hsizeS (i : Fin 3) :
        2 ≤ (S i).card ∧ (S i).card ≤ 5 := by
      simpa [S] using hsize (τ i)

    have hAltS :
        ∀ i j, i ≠ j →
          C.Alternates (S i) (S j) := by
      intro i j hij
      have hij' : τ i ≠ τ j :=
        τ.injective.ne hij
      simpa [S] using hsAlt (τ i) (τ j) hij'

    have hzS0' :
        C.vertexAt z ∈ S 0 := by
      simpa [S, τ] using hzS1

    have hpS0' :
        C.vertexAt p ∈ S 0 := by
      simpa [S, τ] using hpS1

    have hqS0' :
        C.vertexAt q ∈ S 0 := by
      simpa [S, τ] using hqS1

    have hzS1' :
        C.vertexAt z ∈ S 1 := by
      simpa [S, τ] using hz0

    obtain ⟨f, r, hfS, hfr⟩ :=
      orderTripod S hpq hpz hqz
        hzS0' hpS0' hqS0' hzS1'

    exact
      ⟨E, S, f, r,
        hsubE, hsizeS, hAltS, hfS, hfr⟩

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- If two alternating attachment sets share a cycle vertex, then after
possibly exchanging the two sets, one set contains the shared vertex and
two further attachments, while the other contains an alternating pair
crossing the latter two attachments.

Thus the first set already supplies the three leaves of a tripod, and the
second set supplies a genuine crossing route. The shared attachment is kept
separately; it need not itself occur among the four vertices witnessing the
alternation. -/
lemma exists_tripod_and_crossing_pair_of_common_alternates
    {A B : Set V} {z : Fin C.walk.length}
    (hzA : C.vertexAt z ∈ A)
    (hzB : C.vertexAt z ∈ B)
    (hAB : C.Alternates A B) :
    (∃ p q u v : Fin C.walk.length,
        p < q ∧ u < v ∧
        p ≠ z ∧ q ≠ z ∧
        C.vertexAt z ∈ A ∧
        C.vertexAt p ∈ A ∧
        C.vertexAt q ∈ A ∧
        C.vertexAt u ∈ B ∧
        C.vertexAt v ∈ B ∧
        C.Alternates
          {C.vertexAt p, C.vertexAt q}
          {C.vertexAt u, C.vertexAt v}) ∨
      ∃ p q u v : Fin C.walk.length,
        p < q ∧ u < v ∧
        p ≠ z ∧ q ≠ z ∧
        C.vertexAt z ∈ B ∧
        C.vertexAt p ∈ B ∧
        C.vertexAt q ∈ B ∧
        C.vertexAt u ∈ A ∧
        C.vertexAt v ∈ A ∧
        C.Alternates
          {C.vertexAt p, C.vertexAt q}
          {C.vertexAt u, C.vertexAt v} := by
  classical
  obtain ⟨i, j, k, l, hij, hjk, hkl, h | h⟩ := hAB

  · have hik : i < k := lt_trans hij hjk
    have hjl : j < l := lt_trans hjk hkl
    have hcross :
        C.Alternates
          {C.vertexAt i, C.vertexAt k}
          {C.vertexAt j, C.vertexAt l} := by
      apply
        (C.alternates_pairs_iff i k j l hik hjl).2
      exact Or.inl ⟨hij, hjk, hkl⟩

    by_cases hz : z = i ∨ z = k
    · have hjz : j ≠ z := by
        rcases hz with hzi | hzk
        · subst z
          omega
        · subst z
          omega
      have hlz : l ≠ z := by
        rcases hz with hzi | hzk
        · subst z
          omega
        · subst z
          omega
      exact Or.inr
        ⟨j, l, i, k,
          hjl, hik, hjz, hlz,
          hzB, h.2.1, h.2.2.2,
          h.1, h.2.2.1,
          C.alternates_symm hcross⟩

    · have hiz : i ≠ z := by
        intro he
        apply hz
        exact Or.inl he.symm
      have hkz : k ≠ z := by
        intro he
        apply hz
        exact Or.inr he.symm
      exact Or.inl
        ⟨i, k, j, l,
          hik, hjl, hiz, hkz,
          hzA, h.1, h.2.2.1,
          h.2.1, h.2.2.2,
          hcross⟩

  · have hik : i < k := lt_trans hij hjk
    have hjl : j < l := lt_trans hjk hkl
    have hcross :
        C.Alternates
          {C.vertexAt i, C.vertexAt k}
          {C.vertexAt j, C.vertexAt l} := by
      apply
        (C.alternates_pairs_iff i k j l hik hjl).2
      exact Or.inl ⟨hij, hjk, hkl⟩

    by_cases hz : z = j ∨ z = l
    · have hiz : i ≠ z := by
        rcases hz with hzj | hzl
        · subst z
          omega
        · subst z
          omega
      have hkz : k ≠ z := by
        rcases hz with hzj | hzl
        · subst z
          omega
        · subst z
          omega
      exact Or.inr
        ⟨i, k, j, l,
          hik, hjl, hiz, hkz,
          hzB, h.1, h.2.2.1,
          h.2.1, h.2.2.2,
          hcross⟩

    · have hjz : j ≠ z := by
        intro he
        apply hz
        exact Or.inl he.symm
      have hlz : l ≠ z := by
        intro he
        apply hz
        exact Or.inr he.symm
      exact Or.inl
        ⟨j, l, i, k,
          hjl, hik, hjz, hlz,
          hzA, h.2.1, h.2.2.2,
          h.1, h.2.2.1,
          C.alternates_symm hcross⟩

/-- A pairwise alternating triangle with overlapping attachments admits a
normalized finite kernel in which bridge `0` already contains a genuine
tripod base and bridge `1` contains a pair crossing two of its leaves.

More precisely, `z`, `p`, and `q` are three distinct attachments of bridge
`0`, while `u` and `v` are attachments of bridge `1` whose endpoint pair
alternates with `{p,q}`. The shared point `z` also belongs to bridge `1`.

All three finite attachment kernels remain pairwise alternating and retain
the size bounds from the overlap reduction. This is the local configuration
used in the subsequent five- and six-point obstruction split. -/
theorem exists_tripod_crossing_pair_overlap_kernel
    (B : Fin 3 ↪ C.Bridge)
    (hAlt : ∀ i j, i ≠ j →
      C.Alternates (B i).attachments (B j).attachments)
    (hOverlap : ¬ ∀ i j, i ≠ j →
      Disjoint (B i).attachments (B j).attachments) :
    ∃ D : Fin 3 ↪ C.Bridge,
      ∃ s : Fin 3 → Finset V,
        ∃ z p q u v : Fin C.walk.length,
          p < q ∧
          u < v ∧
          p ≠ z ∧
          q ≠ z ∧
          C.vertexAt z ∈ s 0 ∧
          C.vertexAt p ∈ s 0 ∧
          C.vertexAt q ∈ s 0 ∧
          C.vertexAt z ∈ s 1 ∧
          C.vertexAt u ∈ s 1 ∧
          C.vertexAt v ∈ s 1 ∧
          C.Alternates
            {C.vertexAt p, C.vertexAt q}
            {C.vertexAt u, C.vertexAt v} ∧
          (∀ i, (s i : Set V) ⊆ (D i).attachments) ∧
          (∀ i, 2 ≤ (s i).card ∧ (s i).card ≤ 5) ∧
          (∀ i j, i ≠ j →
            C.Alternates (s i) (s j)) := by
  classical

  obtain
      ⟨e, z, s, hz0, hz1, hsSub, hsize, hsAlt, _⟩ :=
    C.exists_small_normalized_overlap_kernel B hAlt hOverlap

  let D : Fin 3 ↪ C.Bridge :=
    e.toEmbedding.trans B

  have hsubD (i : Fin 3) :
      (s i : Set V) ⊆ (D i).attachments := by
    simpa [D] using hsSub i

  have h01 :
      C.Alternates (s 0) (s 1) :=
    hsAlt 0 1 (by decide)

  rcases
      C.exists_tripod_and_crossing_pair_of_common_alternates
        (A := (s 0 : Set V))
        (B := (s 1 : Set V))
        (z := z)
        hz0 hz1 h01 with h0 | h1

  · obtain
      ⟨p, q, u, v,
        hpq, huv, hpz, hqz,
        hz0', hp0, hq0,
        hu1, hv1, hcross⟩ := h0

    exact
      ⟨D, s, z, p, q, u, v,
        hpq, huv, hpz, hqz,
        hz0', hp0, hq0,
        hz1, hu1, hv1,
        hcross, hsubD, hsize, hsAlt⟩

  · obtain
      ⟨p, q, u, v,
        hpq, huv, hpz, hqz,
        hz1', hp1, hq1,
        hu0, hv0, hcross⟩ := h1

    /- The second kernel set supplied the tripod. Exchange the first two
    bridge labels and their finite kernels so that the tripod bridge is again
    bridge zero. -/
    let τ : Fin 3 ↪ Fin 3 :=
      ⟨![1, 0, 2], by decide⟩

    let E : Fin 3 ↪ C.Bridge :=
      τ.trans D

    let S : Fin 3 → Finset V :=
      fun i => s (τ i)

    have hsubE (i : Fin 3) :
        (S i : Set V) ⊆ (E i).attachments := by
      intro x hx
      change x ∈ (D (τ i)).attachments
      apply hsubD (τ i)
      simpa [S] using hx

    have hsizeS (i : Fin 3) :
        2 ≤ (S i).card ∧ (S i).card ≤ 5 := by
      simpa [S] using hsize (τ i)

    have hAltS :
        ∀ i j, i ≠ j →
          C.Alternates (S i) (S j) := by
      intro i j hij
      have hij' : τ i ≠ τ j :=
        τ.injective.ne hij
      simpa [S] using hsAlt (τ i) (τ j) hij'

    have hzS0 :
        C.vertexAt z ∈ S 0 := by
      simpa [S, τ] using hz1'

    have hpS0 :
        C.vertexAt p ∈ S 0 := by
      simpa [S, τ] using hp1

    have hqS0 :
        C.vertexAt q ∈ S 0 := by
      simpa [S, τ] using hq1

    have hzS1 :
        C.vertexAt z ∈ S 1 := by
      simpa [S, τ] using hz0

    have huS1 :
        C.vertexAt u ∈ S 1 := by
      simpa [S, τ] using hu0

    have hvS1 :
        C.vertexAt v ∈ S 1 := by
      simpa [S, τ] using hv0

    exact
      ⟨E, S, z, p, q, u, v,
        hpq, huv, hpz, hqz,
        hzS0, hpS0, hqS0,
        hzS1, huS1, hvS1,
        hcross, hsubE, hsizeS, hAltS⟩

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- Suppose a set `A` alternates with both `L` and `R`. Extract one
two-point witness in `A` for each alternating relation.

Either the same pair can be used for both relations, or the two witness
pairs are genuinely different. In the latter case their union contains
at least three distinct cycle positions. We retain both crossing witnesses
and explicitly choose a third position outside the first pair; this is the
three-attachment input needed to build a second tripod later. -/
lemma exists_common_crossing_pair_or_third_attachment
    {A L R : Set V}
    (hLA : C.Alternates L A)
    (hRA : C.Alternates R A) :
    (∃ a b : Fin C.walk.length,
        a < b ∧
        C.vertexAt a ∈ A ∧
        C.vertexAt b ∈ A ∧
        C.Alternates L
          {C.vertexAt a, C.vertexAt b} ∧
        C.Alternates R
          {C.vertexAt a, C.vertexAt b}) ∨
      ∃ a b c d r : Fin C.walk.length,
        a < b ∧
        c < d ∧
        C.vertexAt a ∈ A ∧
        C.vertexAt b ∈ A ∧
        C.vertexAt c ∈ A ∧
        C.vertexAt d ∈ A ∧
        C.Alternates L
          {C.vertexAt a, C.vertexAt b} ∧
        C.Alternates R
          {C.vertexAt c, C.vertexAt d} ∧
        C.vertexAt r ∈ A ∧
        r ≠ a ∧
        r ≠ b := by
  classical

  obtain ⟨a, b, hab, ha, hb, hL⟩ :=
    C.exists_pair_subset_alternates hLA
  obtain ⟨c, d, hcd, hc, hd, hR⟩ :=
    C.exists_pair_subset_alternates hRA

  by_cases he :
      ({C.vertexAt a, C.vertexAt b} : Set V) =
        {C.vertexAt c, C.vertexAt d}

  /- The two extracted pairs are the same set of cycle vertices.
  Since `vertexAt` is injective on the chosen cycle positions, the
  first ordered pair itself can be retained as the common witness. -/
  · have hR' :
        C.Alternates R
          {C.vertexAt a, C.vertexAt b} := by
      rw [he]
      exact hR

    exact Or.inl
      ⟨a, b, hab, ha, hb, hL, hR'⟩

  /-
  The second pair differs from `{a,b}`, so one of its endpoints gives a third
  position in `A`.
  -/
  · by_cases hca : c = a
    · subst c

      have hda : d ≠ a := by
        omega

      have hdb : d ≠ b := by
        intro hdb
        apply he
        subst d
        rfl

      exact Or.inr
        ⟨a, b, a, d, d,
          hab, hcd,
          ha, hb, ha, hd,
          hL, hR,
          hd, hda, hdb⟩

    · by_cases hcb : c = b
      · subst c

        have hda : d ≠ a := by
          omega
        have hdb : d ≠ b := by
          omega

        exact Or.inr
          ⟨a, b, b, d, d,
            hab, hcd,
            ha, hb, hb, hd,
            hL, hR,
            hd, hda, hdb⟩

      · exact Or.inr
          ⟨a, b, c, d, c,
            hab, hcd,
            ha, hb, hc, hd,
            hL, hR,
            hc, hca, hcb⟩

/-- For the tripod of bridge `0` and the crossing pair of bridge `1`, bridge `2`
either supplies a pair alternating with both sets or has three distinct
attachments witnessing the two alternations. -/
theorem exists_tripod_crossing_pair_with_third_split
    (B : Fin 3 ↪ C.Bridge)
    (hAlt : ∀ i j, i ≠ j →
      C.Alternates (B i).attachments (B j).attachments)
    (hOverlap : ¬ ∀ i j, i ≠ j →
      Disjoint (B i).attachments (B j).attachments) :
    ∃ D : Fin 3 ↪ C.Bridge,
      ∃ s : Fin 3 → Finset V,
        ∃ z p q u v : Fin C.walk.length,
          p < q ∧
          u < v ∧
          p ≠ z ∧
          q ≠ z ∧
          C.vertexAt z ∈ s 0 ∧
          C.vertexAt p ∈ s 0 ∧
          C.vertexAt q ∈ s 0 ∧
          C.vertexAt z ∈ s 1 ∧
          C.vertexAt u ∈ s 1 ∧
          C.vertexAt v ∈ s 1 ∧
          C.Alternates
            {C.vertexAt p, C.vertexAt q}
            {C.vertexAt u, C.vertexAt v} ∧
          (∀ i, (s i : Set V) ⊆
            (D i).attachments) ∧
          (∀ i, 2 ≤ (s i).card ∧
            (s i).card ≤ 5) ∧
          (∀ i j, i ≠ j →
            C.Alternates (s i) (s j)) ∧
          ((∃ a b : Fin C.walk.length,
              a < b ∧
              C.vertexAt a ∈ s 2 ∧
              C.vertexAt b ∈ s 2 ∧
              C.Alternates (s 0)
                {C.vertexAt a, C.vertexAt b} ∧
              C.Alternates (s 1)
                {C.vertexAt a, C.vertexAt b}) ∨
            ∃ a b c d r : Fin C.walk.length,
              a < b ∧
              c < d ∧
              C.vertexAt a ∈ s 2 ∧
              C.vertexAt b ∈ s 2 ∧
              C.vertexAt c ∈ s 2 ∧
              C.vertexAt d ∈ s 2 ∧
              C.Alternates (s 0)
                {C.vertexAt a, C.vertexAt b} ∧
              C.Alternates (s 1)
                {C.vertexAt c, C.vertexAt d} ∧
              C.vertexAt r ∈ s 2 ∧
              r ≠ a ∧
              r ≠ b) := by
  classical

  obtain
      ⟨D, s, z, p, q, u, v,
        hpq, huv, hpz, hqz,
        hz0, hp0, hq0,
        hz1, hu1, hv1,
        hcross, hsub, hsize, hsAlt⟩ :=
    C.exists_tripod_crossing_pair_overlap_kernel
      B hAlt hOverlap

  have h02 :
      C.Alternates (s 0) (s 2) :=
    hsAlt 0 2 (by decide)

  have h12 :
      C.Alternates (s 1) (s 2) :=
    hsAlt 1 2 (by decide)

  obtain hThird :=
    C.exists_common_crossing_pair_or_third_attachment
      (A := (s 2 : Set V))
      (L := (s 0 : Set V))
      (R := (s 1 : Set V))
      h02 h12

  exact
    ⟨D, s, z, p, q, u, v,
      hpq, huv, hpz, hqz,
      hz0, hp0, hq0,
      hz1, hu1, hv1,
      hcross, hsub, hsize, hsAlt,
      hThird⟩

/-- In the second branch of the preceding split, bridge `2` really has
three distinct attachments and therefore contains an actual tripod.
The construction is recorded explicitly here because the next obstruction
argument uses its arms, not merely the cardinality of the attachment set. -/
lemma exists_third_tripod_of_distinct_pair_witnesses
    {D : Fin 3 ↪ C.Bridge}
    {s : Fin 3 → Finset V}
    {a b r : Fin C.walk.length}
    (hsub : (s 2 : Set V) ⊆ (D 2).attachments)
    (ha : C.vertexAt a ∈ s 2)
    (hb : C.vertexAt b ∈ s 2)
    (hr : C.vertexAt r ∈ s 2)
    (hab : a ≠ b)
    (hra : r ≠ a)
    (hrb : r ≠ b) :
    ∃ t : Fin 3 ↪ V,
      (∀ i, t i ∈ (D 2).attachments) ∧
      Nonempty ((D 2).Tripod t) := by
  classical

  let t : Fin 3 ↪ V :=
    { toFun := ![
        C.vertexAt a,
        C.vertexAt b,
        C.vertexAt r]
      inj' := by
        intro i j hij
        fin_cases i <;> fin_cases j
        · rfl
        · exfalso
          exact hab
            (C.vertexAt.injective hij)
        · exfalso
          exact hra
            (C.vertexAt.injective hij).symm
        · exfalso
          exact hab
            (C.vertexAt.injective hij).symm
        · rfl
        · exfalso
          exact hrb
            (C.vertexAt.injective hij).symm
        · exfalso
          exact hra
            (C.vertexAt.injective hij)
        · exfalso
          exact hrb
            (C.vertexAt.injective hij)
        · rfl }

  have ht (i : Fin 3) :
      t i ∈ (D 2).attachments := by
    fin_cases i
    · exact hsub ha
    · exact hsub hb
    · exact hsub hr

  exact
    ⟨t, ht, (D 2).exists_tripod t ht⟩

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- A cyclic rotation of the five-point tripod obstruction.
The tripod uses positions 1, 2, 4, while the other bridges join
0--2 and 1--3. The resulting nine paths form a subdivision of `K₃,₃`. -/
theorem hasTopologicalMinor_K33_of_rotated_five_point_tripod
    (f : Fin 5 ↪o Fin C.walk.length) (B : Fin 3 ↪ C.Bridge)
    (hT : ∀ j : Fin 3,
      C.vertexAt (f (![1, 2, 4] j)) ∈ (B 0).attachments)
    (h02 : C.vertexAt (f 0) ∈ (B 1).attachments ∧
      C.vertexAt (f 2) ∈ (B 1).attachments)
    (h13 : C.vertexAt (f 1) ∈ (B 2).attachments ∧
      C.vertexAt (f 3) ∈ (B 2).attachments) :
    HasTopologicalMinor G K33 := by
  classical
  let a : Fin 5 ↪ V := f.toEmbedding.trans C.vertexAt
  have ha (i : Fin 5) : a i ∈ C.vertices := C.vertexAt_mem (f i)
  have hne (i j : Fin 5) (h : i ≠ j) : a i ≠ a j := a.injective.ne h

  let L : Fin 2 ↪ Fin 5 := ⟨![0, 3], by decide⟩
  let R : Fin 3 ↪ Fin 5 := ⟨![1, 2, 4], by decide⟩
  obtain ⟨T⟩ := (B 0).exists_tripod (R.trans a) hT
  let P := (B 1).route h02.1 h02.2 (hne 0 2 (by decide))
  let Q := (B 2).route h13.1 h13.2 (hne 1 3 (by decide))

  let A01 := C.forwardArc (f 0) (f 1) (f.monotone (by decide))
  let A23 := C.forwardArc (f 2) (f 3) (f.monotone (by decide))
  let A34 := C.forwardArc (f 3) (f 4) (f.monotone (by decide))
  let A40 := C.wrapArc (f 4) (f 0)

  /- Four cycle gaps and the interiors of the two route bridges are
  pairwise disjoint regions for all six non-tripod paths. -/
  let g : Fin 4 ↪ Fin 5 := ⟨![0, 2, 3, 4], by decide⟩
  let region (t : Fin 6) (x : V) : Prop :=
    if ht : t.val < 4 then
      ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧ C.vertexAt k = x
    else
      x ∈ (B ⟨t.val - 4 + 1, by have := t.isLt; omega⟩).interior

  have hav (t : Fin 6) {x : V} (hx : region t x) :
      x ∉ Set.range a := by
    rintro ⟨j, he⟩
    dsimp only [region] at hx
    split_ifs at hx with ht
    · obtain ⟨k, hk, hke⟩ := hx
      exact C.gap_avoids_marked f _ j hk
        (C.vertexAt.injective (hke.trans he.symm))
    · exact (B _).interior_not_on_cycle hx
        (he ▸ C.vertexAt_mem (f j))

  have hdisj {t u : Fin 6} (htu : t ≠ u) {x : V}
      (htx : region t x) (hux : region u x) : False := by
    dsimp only [region] at htx hux
    by_cases ht : t.val < 4 <;> by_cases hu : u.val < 4
    · simp [ht] at htx
      simp [hu] at hux
      obtain ⟨k, hk, hke⟩ := htx
      obtain ⟨l, hl, hle⟩ := hux
      have he : k = l :=
        C.vertexAt.injective (hke.trans hle.symm)
      subst l
      have hgu :
          g ⟨t.val, ht⟩ ≠ g ⟨u.val, hu⟩ := by
        intro h
        have hi :
            (⟨t.val, ht⟩ : Fin 4) =
              ⟨u.val, hu⟩ := g.injective h
        have hv : t.val = u.val := by
          simpa using congrArg Fin.val hi
        exact htu (Fin.ext hv)
      exact C.gap_disjoint f hgu hk hl

    · simp [ht] at htx
      simp [hu] at hux
      obtain ⟨k, _, hk⟩ := htx
      exact (B _).interior_not_on_cycle hux
        (hk ▸ C.vertexAt_mem k)

    · simp [ht] at htx
      simp [hu] at hux
      obtain ⟨k, _, hk⟩ := hux
      exact (B _).interior_not_on_cycle htx
        (hk ▸ C.vertexAt_mem k)

    · simp [ht] at htx
      simp [hu] at hux
      have hB :=
        B.injective (Bridge.eq_of_common_interior htx hux)
      have hv := congrArg Fin.val hB
      apply htu
      apply Fin.ext
      change t.val - 4 + 1 = u.val - 4 + 1 at hv
      omega

  have hout (t : Fin 6) {x : V} (hx : region t x) :
      x ∉ (B 0).interior := by
    intro hx0
    dsimp only [region] at hx
    split_ifs at hx with ht
    · obtain ⟨k, _, hk⟩ := hx
      exact (B 0).interior_not_on_cycle hx0
        (hk ▸ C.vertexAt_mem k)
    · have he :=
        congrArg Fin.val
          (B.injective (Bridge.eq_of_common_interior hx hx0))
      change t.val - 4 + 1 = 0 at he
      omega

  /- Left branch vertices are positions 0 and 3.
  The right side consists of the three tripod leaves 1, 2 and 4. -/
  let q : ∀ i : Fin 2, ∀ j : Fin 3,
      G.Walk (a (L i)) (a (R j)) :=
    Fin.cases
      (Fin.cases A01
        (Fin.cases P.walk
          (Fin.cases A40.reverse
            (fun j => j.elim0))))
      (Fin.cases
        (Fin.cases Q.walk.reverse
          (Fin.cases A23.reverse
            (Fin.cases A34
              (fun j => j.elim0))))
        (fun i => i.elim0))

  let label : Fin 2 → Fin 3 → Fin 6 :=
    ![![0, 4, 3], ![5, 1, 2]]

  have hlabel :
      ∀ i j k l, (i, j) ≠ (k, l) →
        label i j ≠ label k l := by
    decide

  have hq (i : Fin 2) (j : Fin 3) :
      (q i j).IsPath := by
    fin_cases i <;> fin_cases j
    · exact C.forwardArc_isPath
        (f 0) (f 1) (f.monotone (by decide))
    · exact P.isPath
    · exact
        (C.wrapArc_isPath
          (f.strictMono
            (show (0 : Fin 5) < 4 by decide))).reverse
    · exact Q.isPath.reverse
    · exact
        (C.forwardArc_isPath
          (f 2) (f 3) (f.monotone (by decide))).reverse
    · exact C.forwardArc_isPath
        (f 3) (f 4) (f.monotone (by decide))

  have hloc (i : Fin 2) (j : Fin 3) {x : V}
      (hx : x ∈ internalVertexSet (q i j)) :
      region (label i j) x := by
    fin_cases i <;> fin_cases j

    · change x ∈ internalVertexSet A01 at hx
      obtain ⟨k, h0k, hk1, hk⟩ :=
        C.internal_forwardArc _ hx
      change ∃ k,
        C.Gap f (g (0 : Fin 4)) k ∧
          C.vertexAt k = x
      exact ⟨k, by simpa [Gap, g] using And.intro h0k hk1, hk⟩

    · exact P.internal_mem x hx.1 hx.2.1 hx.2.2

    · change x ∈ internalVertexSet A40.reverse at hx
      rw [internalVertexSet_reverse] at hx
      obtain ⟨k, hk, he⟩ := C.internal_wrapArc hx
      change ∃ k,
        C.Gap f (g (3 : Fin 4)) k ∧
          C.vertexAt k = x
      exact ⟨k, by simpa [Gap, g] using hk, he⟩

    · change x ∈ internalVertexSet Q.walk.reverse at hx
      rw [internalVertexSet_reverse] at hx
      exact Q.internal_mem x hx.1 hx.2.1 hx.2.2

    · change x ∈ internalVertexSet A23.reverse at hx
      rw [internalVertexSet_reverse] at hx
      obtain ⟨k, h2k, hk3, hk⟩ :=
        C.internal_forwardArc _ hx
      change ∃ k,
        C.Gap f (g (1 : Fin 4)) k ∧
          C.vertexAt k = x
      exact ⟨k, by simpa [Gap, g] using And.intro h2k hk3, hk⟩

    · change x ∈ internalVertexSet A34 at hx
      obtain ⟨k, h3k, hk4, hk⟩ :=
        C.internal_forwardArc _ hx
      change ∃ k,
        C.Gap f (g (2 : Fin 4)) k ∧
          C.vertexAt k = x
      exact ⟨k, by simpa [Gap, g] using And.intro h3k hk4, hk⟩

  have hcenter (i : Fin 5) : T.center ≠ a i :=
    fun h => T.center_not_on_cycle (h.symm ▸ ha i)

  let b : Fin 3 ⊕ Fin 3 ↪ V :=
    { toFun :=
        Sum.elim
          (Fin.cases T.center
            (Fin.cases (a 0) (fun _ => a 3)))
          (fun j => a (R j))
      inj' := by
        rintro (i | i) (j | j) h <;>
          fin_cases i <;> fin_cases j <;>
          first
          | rfl
          | exact (hcenter _ h).elim
          | exact (hcenter _ h.symm).elim
          | exact (hne _ _ (by decide) h).elim }

  let p : ∀ i j : Fin 3,
      G.Walk (b (.inl i)) (b (.inr j)) :=
    Fin.cases T.arm
      (Fin.cases (q 0)
        (Fin.cases (q 1)
          (fun i => i.elim0)))

  have hTa (j : Fin 3) {x : V}
      (hx : x ∈ internalVertexSet (T.arm j)) :
      x ∉ Set.range b := by
    have hxI := T.mem_interior_of_mem_internalVertexSet_arm j hx
    rintro ⟨k | k, hk⟩
    · fin_cases k
      · exact hx.2.1 hk.symm
      · exact (B 0).interior_not_on_cycle hxI
          (hk ▸ ha 0)
      · exact (B 0).interior_not_on_cycle hxI
          (hk ▸ ha 3)
    · exact (B 0).interior_not_on_cycle hxI
        (hk ▸ ha (R k))

  have hqa (i : Fin 2) (j : Fin 3) {x : V}
      (hx : x ∈ internalVertexSet (q i j)) :
      x ∉ Set.range b := by
    have hl := hloc i j hx
    rintro ⟨k | k, hk⟩
    · fin_cases k
      · exact hout _ hl (hk ▸ T.center_mem)
      · exact hav _ hl ⟨0, hk⟩
      · exact hav _ hl ⟨3, hk⟩
    · exact hav _ hl ⟨R k, hk⟩

  have hTq (j : Fin 3) (i : Fin 2) (l : Fin 3) :
      Disjoint (internalVertexSet (T.arm j))
        (internalVertexSet (q i l)) :=
    Set.disjoint_left.mpr
      (fun x hx hy =>
        hout _ (hloc i l hy)
          (T.mem_interior_of_mem_internalVertexSet_arm j hx))

  have hqq (i k : Fin 2) (j l : Fin 3)
      (hne' : (i, j) ≠ (k, l)) :
      Disjoint (internalVertexSet (q i j))
        (internalVertexSet (q k l)) :=
    Set.disjoint_left.mpr
      (fun _ hx hy =>
        hdisj (hlabel i j k l hne')
          (hloc i j hx) (hloc k l hy))

  refine ⟨Model.ofBipartitePaths b p ?_ ?_ ?_⟩

  · intro i j
    fin_cases i
    · exact T.arm_isPath j
    · exact hq 0 j
    · exact hq 1 j

  · intro i j x hx
    fin_cases i
    · exact hTa j hx
    · exact hqa 0 j hx
    · exact hqa 1 j hx

  · intro i j k l hne'
    fin_cases i <;> fin_cases k
    · exact Set.disjoint_left.mpr
        (fun x hx hy =>
          hx.2.1
            (T.common_eq_center j l
              (fun h => hne' (by rw [h]))
              x hx.1 hy.1))
    · exact hTq j 0 l
    · exact hTq j 1 l
    · exact (hTq l 0 j).symm
    · exact hqq 0 0 j l
        (fun h =>
          hne'
            (congrArg
              (fun t : Fin 2 × Fin 3 =>
                (t.1.succ, t.2)) h))
    · exact hqq 0 1 j l
        (by
          intro h
          exact
            (show (0 : Fin 2) ≠ 1 by decide)
              (Prod.mk.inj h).1)
    · exact (hTq l 1 j).symm
    · exact hqq 1 0 j l
        (by
          intro h
          exact
            (show (1 : Fin 2) ≠ 0 by decide)
              (Prod.mk.inj h).1)
    · exact hqq 1 1 j l
        (fun h =>
          hne'
            (congrArg
              (fun t : Fin 2 × Fin 3 =>
                (t.1.succ, t.2)) h))

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle

universe u

open _root_.SimpleGraph
open TopologicalMinor

variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- If the four vertices of an alternating frame are not all contained in
`A`, then simultaneous alternation of `A` with the two crossing frame pairs
has a finite cyclic-order classification.

The first alternative is a two-point subset of `A` crossing both frame
pairs. Otherwise the remaining alternatives are exactly the four five-point
tripod sectors and the four six-point tripod sectors. -/
private lemma alternating_frame_sector_classification
    {A : Set V} {i j k l : Fin C.walk.length}
    (hij : i < j) (hjk : j < k) (hkl : k < l)
    (h0 : C.Alternates A {C.vertexAt i, C.vertexAt k})
    (h1 : C.Alternates A {C.vertexAt j, C.vertexAt l})
    (hfour : ¬ (C.vertexAt i ∈ A ∧ C.vertexAt j ∈ A ∧
      C.vertexAt k ∈ A ∧ C.vertexAt l ∈ A)) :
    (∃ a b : Fin C.walk.length,
        C.vertexAt a ∈ A ∧
        C.vertexAt b ∈ A ∧
        C.Alternates
          {C.vertexAt a, C.vertexAt b}
          {C.vertexAt i, C.vertexAt k} ∧
        C.Alternates
          {C.vertexAt a, C.vertexAt b}
          {C.vertexAt j, C.vertexAt l}) ∨
      ((∃ r : Fin C.walk.length,
          C.vertexAt r ∈ A ∧
          (r < i ∨ l < r) ∧
          C.vertexAt j ∈ A ∧
          C.vertexAt k ∈ A) ∨
       (∃ r : Fin C.walk.length,
          C.vertexAt r ∈ A ∧
          i < r ∧ r < j ∧
          C.vertexAt k ∈ A ∧
          C.vertexAt l ∈ A) ∨
       (∃ r : Fin C.walk.length,
          C.vertexAt r ∈ A ∧
          j < r ∧ r < k ∧
          C.vertexAt l ∈ A ∧
          C.vertexAt i ∈ A) ∨
       (∃ r : Fin C.walk.length,
          C.vertexAt r ∈ A ∧
          k < r ∧ r < l ∧
          C.vertexAt i ∈ A ∧
          C.vertexAt j ∈ A) ∨
       (∃ r s : Fin C.walk.length,
          C.vertexAt i ∈ A ∧
          C.vertexAt r ∈ A ∧
          j < r ∧ r < k ∧
          C.vertexAt s ∈ A ∧
          k < s ∧ s < l) ∨
       (∃ r s : Fin C.walk.length,
          C.vertexAt j ∈ A ∧
          C.vertexAt r ∈ A ∧
          k < r ∧ r < l ∧
          C.vertexAt s ∈ A ∧
          (s < i ∨ l < s)) ∨
       (∃ r s : Fin C.walk.length,
          C.vertexAt k ∈ A ∧
          C.vertexAt r ∈ A ∧
          (r < i ∨ l < r) ∧
          C.vertexAt s ∈ A ∧
          i < s ∧ s < j) ∨
       ∃ r s : Fin C.walk.length,
          C.vertexAt l ∈ A ∧
          C.vertexAt r ∈ A ∧
          i < r ∧ r < j ∧
          C.vertexAt s ∈ A ∧
          j < s ∧ s < k) := by
  classical

  have hik : i < k := lt_trans hij hjk
  have hjl : j < l := lt_trans hjk hkl

  let S0 : Prop :=
    ∃ r, C.vertexAt r ∈ A ∧ (r < i ∨ l < r)
  let S1 : Prop :=
    ∃ r, C.vertexAt r ∈ A ∧ i < r ∧ r < j
  let S2 : Prop :=
    ∃ r, C.vertexAt r ∈ A ∧ j < r ∧ r < k
  let S3 : Prop :=
    ∃ r, C.vertexAt r ∈ A ∧ k < r ∧ r < l

  let E0 : Prop := C.vertexAt i ∈ A
  let E1 : Prop := C.vertexAt j ∈ A
  let E2 : Prop := C.vertexAt k ∈ A
  let E3 : Prop := C.vertexAt l ∈ A

  obtain ⟨x, y, hxA, hyA, hix, hxk, hyout⟩ :=
    (C.alternates_pair_iff i k hik).mp h0

  have hI0 : S1 ∨ E1 ∨ S2 := by
    by_cases hxj : x < j
    · exact Or.inl ⟨x, hxA, hix, hxj⟩
    by_cases hjx : j < x
    · exact Or.inr (Or.inr ⟨x, hxA, hjx, hxk⟩)
    · have hx : x = j := by omega
      subst x
      exact Or.inr (Or.inl hxA)

  have hO0 : S3 ∨ E3 ∨ S0 := by
    rcases hyout with hyi | hky
    · exact Or.inr (Or.inr ⟨y, hyA, Or.inl hyi⟩)
    · by_cases hyl : y < l
      · exact Or.inl ⟨y, hyA, hky, hyl⟩
      by_cases hly : l < y
      · exact Or.inr (Or.inr ⟨y, hyA, Or.inr hly⟩)
      · have hy : y = l := by omega
        subst y
        exact Or.inr (Or.inl hyA)

  obtain ⟨u, v, huA, hvA, hju, hul, hvout⟩ :=
    (C.alternates_pair_iff j l hjl).mp h1

  have hI1 : S2 ∨ E2 ∨ S3 := by
    by_cases huk : u < k
    · exact Or.inl ⟨u, huA, hju, huk⟩
    by_cases hku : k < u
    · exact Or.inr (Or.inr ⟨u, huA, hku, hul⟩)
    · have hu : u = k := by omega
      subst u
      exact Or.inr (Or.inl huA)

  have hO1 : S0 ∨ E0 ∨ S1 := by
    rcases hvout with hvj | hlv
    · by_cases hvi : v < i
      · exact Or.inl ⟨v, hvA, Or.inl hvi⟩
      by_cases hiv : i < v
      · exact Or.inr (Or.inr ⟨v, hvA, hiv, hvj⟩)
      · have hv : v = i := by omega
        subst v
        exact Or.inr (Or.inl hvA)
    · exact Or.inl ⟨v, hvA, Or.inr hlv⟩

  /- Points in opposite open sectors themselves form a pair alternating
  with both crossing frame pairs. -/
  by_cases h02 : S0 ∧ S2
  · rcases h02 with
      ⟨⟨a, haA, hai | hla⟩, ⟨b, hbA, hjb, hbk⟩⟩

    · left
      refine ⟨a, b, haA, hbA, ?_, ?_⟩
      · exact
          ⟨a, i, b, k,
            hai, lt_trans hij hjb, hbk,
            Or.inl ⟨by simp, by simp, by simp, by simp⟩⟩
      · exact
          ⟨a, j, b, l,
            lt_trans hai hij, hjb, lt_trans hbk hkl,
            Or.inl ⟨by simp, by simp, by simp, by simp⟩⟩

    · left
      refine ⟨a, b, haA, hbA, ?_, ?_⟩
      · exact
          ⟨i, b, k, a,
            lt_trans hij hjb, hbk, lt_trans hkl hla,
            Or.inr ⟨by simp, by simp, by simp, by simp⟩⟩
      · exact
          ⟨j, b, l, a,
            hjb, lt_trans hbk hkl, hla,
            Or.inr ⟨by simp, by simp, by simp, by simp⟩⟩

  by_cases h13 : S1 ∧ S3
  · rcases h13 with
      ⟨⟨a, haA, hia, haj⟩,
        ⟨b, hbA, hkb, hbl⟩⟩

    left
    refine ⟨a, b, haA, hbA, ?_, ?_⟩
    · exact
        ⟨i, a, k, b,
          hia, lt_trans haj hjk, hkb,
          Or.inr ⟨by simp, by simp, by simp, by simp⟩⟩
    · exact
        ⟨a, j, b, l,
          haj, lt_trans hjk hkb, hbl,
          Or.inl ⟨by simp, by simp, by simp, by simp⟩⟩

  have hE : ¬ (E0 ∧ E1 ∧ E2 ∧ E3) := by
    simpa [E0, E1, E2, E3] using hfour

  /- With both opposite-sector pairs excluded, the four incidence
  conditions force exactly one of eight residual patterns. -/
  have hcases :
      (S0 ∧ E1 ∧ E2) ∨
      (S1 ∧ E2 ∧ E3) ∨
      (S2 ∧ E3 ∧ E0) ∨
      (S3 ∧ E0 ∧ E1) ∨
      (E0 ∧ S2 ∧ S3) ∨
      (E1 ∧ S3 ∧ S0) ∨
      (E2 ∧ S0 ∧ S1) ∨
      (E3 ∧ S1 ∧ S2) := by

    by_cases hs0 : S0

    · have hs2 : ¬ S2 := by
        intro hs2
        exact h02 ⟨hs0, hs2⟩

      by_cases hs1 : S1

      · have hs3 : ¬ S3 := by
          intro hs3
          exact h13 ⟨hs1, hs3⟩

        have he2 : E2 := by
          rcases hI1 with hs2' | he2 | hs3'
          · exact (hs2 hs2').elim
          · exact he2
          · exact (hs3 hs3').elim

        right
        right
        right
        right
        right
        right
        left
        exact ⟨he2, hs0, hs1⟩

      · have he1 : E1 := by
          rcases hI0 with hs1' | he1 | hs2'
          · exact (hs1 hs1').elim
          · exact he1
          · exact (hs2 hs2').elim

        by_cases hs3 : S3

        · right
          right
          right
          right
          right
          left
          exact ⟨he1, hs3, hs0⟩

        · have he2 : E2 := by
            rcases hI1 with hs2' | he2 | hs3'
            · exact (hs2 hs2').elim
            · exact he2
            · exact (hs3 hs3').elim

          left
          exact ⟨hs0, he1, he2⟩

    · by_cases hs2 : S2

      · by_cases hs1 : S1

        · have hs3 : ¬ S3 := by
            intro hs3
            exact h13 ⟨hs1, hs3⟩

          have he3 : E3 := by
            rcases hO0 with hs3' | he3 | hs0'
            · exact (hs3 hs3').elim
            · exact he3
            · exact (hs0 hs0').elim

          right
          right
          right
          right
          right
          right
          right
          exact ⟨he3, hs1, hs2⟩

        · have he0 : E0 := by
            rcases hO1 with hs0' | he0 | hs1'
            · exact (hs0 hs0').elim
            · exact he0
            · exact (hs1 hs1').elim

          by_cases hs3 : S3

          · right
            right
            right
            right
            left
            exact ⟨he0, hs2, hs3⟩

          · have he3 : E3 := by
              rcases hO0 with hs3' | he3 | hs0'
              · exact (hs3 hs3').elim
              · exact he3
              · exact (hs0 hs0').elim

            right
            right
            left
            exact ⟨hs2, he3, he0⟩

      · by_cases hs1 : S1

        · have hs3 : ¬ S3 := by
            intro hs3
            exact h13 ⟨hs1, hs3⟩

          have he2 : E2 := by
            rcases hI1 with hs2' | he2 | hs3'
            · exact (hs2 hs2').elim
            · exact he2
            · exact (hs3 hs3').elim

          have he3 : E3 := by
            rcases hO0 with hs3' | he3 | hs0'
            · exact (hs3 hs3').elim
            · exact he3
            · exact (hs0 hs0').elim

          right
          left
          exact ⟨hs1, he2, he3⟩

        · have he1 : E1 := by
            rcases hI0 with hs1' | he1 | hs2'
            · exact (hs1 hs1').elim
            · exact he1
            · exact (hs2 hs2').elim

          by_cases hs3 : S3

          · have he0 : E0 := by
              rcases hO1 with hs0' | he0 | hs1'
              · exact (hs0 hs0').elim
              · exact he0
              · exact (hs1 hs1').elim

            right
            right
            right
            left
            exact ⟨hs3, he0, he1⟩

          · have he2 : E2 := by
              rcases hI1 with hs2' | he2 | hs3'
              · exact (hs2 hs2').elim
              · exact he2
              · exact (hs3 hs3').elim

            have he3 : E3 := by
              rcases hO0 with hs3' | he3 | hs0'
              · exact (hs3 hs3').elim
              · exact he3
              · exact (hs0 hs0').elim

            have he0 : E0 := by
              rcases hO1 with hs0' | he0 | hs1'
              · exact (hs0 hs0').elim
              · exact he0
              · exact (hs1 hs1').elim

            exact (hE ⟨he0, he1, he2, he3⟩).elim

  right
  rcases hcases with h | h | h | h | h | h | h | h

  · rcases h with ⟨⟨r, hrA, hr⟩, hjA, hkA⟩
    left
    exact ⟨r, hrA, hr, hjA, hkA⟩

  · rcases h with
      ⟨⟨r, hrA, hir, hrj⟩, hkA, hlA⟩
    right
    left
    exact ⟨r, hrA, hir, hrj, hkA, hlA⟩

  · rcases h with
      ⟨⟨r, hrA, hjr, hrk⟩, hlA, hiA⟩
    right
    right
    left
    exact ⟨r, hrA, hjr, hrk, hlA, hiA⟩

  · rcases h with
      ⟨⟨r, hrA, hkr, hrl⟩, hiA, hjA⟩
    right
    right
    right
    left
    exact ⟨r, hrA, hkr, hrl, hiA, hjA⟩

  · rcases h with
      ⟨hiA,
        ⟨r, hrA, hjr, hrk⟩,
        ⟨s, hsA, hks, hsl⟩⟩
    right
    right
    right
    right
    left
    exact
      ⟨r, s, hiA,
        hrA, hjr, hrk,
        hsA, hks, hsl⟩

  · rcases h with
      ⟨hjA,
        ⟨r, hrA, hkr, hrl⟩,
        ⟨s, hsA, hs⟩⟩
    right
    right
    right
    right
    right
    left
    exact
      ⟨r, s, hjA,
        hrA, hkr, hrl,
        hsA, hs⟩

  · rcases h with
      ⟨hkA,
        ⟨r, hrA, hr⟩,
        ⟨s, hsA, his, hsj⟩⟩
    right
    right
    right
    right
    right
    right
    left
    exact
      ⟨r, s, hkA,
        hrA, hr,
        hsA, his, hsj⟩

  · rcases h with
      ⟨hlA,
        ⟨r, hrA, hir, hrj⟩,
        ⟨s, hsA, hjs, hsk⟩⟩
    right
    right
    right
    right
    right
    right
    right
    exact
      ⟨r, s, hlA,
        hrA, hir, hrj,
        hsA, hjs, hsk⟩

/-- The residual noninterleaving condition at a third attachment set rules
out the only four-frame degeneration: containing all four vertices of two
crossing endpoint pairs. -/
private lemma not_all_frame_vertices_of_noninterleaving
    {A L R : Set V} {i j k l : Fin C.walk.length}
    (hij : i < j) (hjk : j < k) (hkl : k < l)
    (hiL : C.vertexAt i ∈ L)
    (hkL : C.vertexAt k ∈ L)
    (hjR : C.vertexAt j ∈ R)
    (hlR : C.vertexAt l ∈ R)
    (hN : ¬ C.Alternates (A ∩ L) (A ∩ R)) :
    ¬ (C.vertexAt i ∈ A ∧ C.vertexAt j ∈ A ∧
      C.vertexAt k ∈ A ∧ C.vertexAt l ∈ A) := by
  rintro ⟨hiA, hjA, hkA, hlA⟩

  have hL :
      ({C.vertexAt i, C.vertexAt k} : Set V) ⊆ A ∩ L := by
    intro x hx
    rcases hx with hx | hx
    · subst x
      exact ⟨hiA, hiL⟩
    · have hx : x = C.vertexAt k :=
        Set.mem_singleton_iff.mp hx
      subst x
      exact ⟨hkA, hkL⟩

  have hR :
      ({C.vertexAt j, C.vertexAt l} : Set V) ⊆ A ∩ R := by
    intro x hx
    rcases hx with hx | hx
    · subst x
      exact ⟨hjA, hjR⟩
    · have hx : x = C.vertexAt l :=
        Set.mem_singleton_iff.mp hx
      subst x
      exact ⟨hlA, hlR⟩

  have hFrame :
      C.Alternates
        ({C.vertexAt i, C.vertexAt k} : Set V)
        ({C.vertexAt j, C.vertexAt l} : Set V) := by
    refine
      ⟨i, j, k, l, hij, hjk, hkl, Or.inl ?_⟩
    exact
      ⟨by simp, by simp, by simp, by simp⟩

  exact hN (C.alternates_mono hL hR hFrame)

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- Five cyclically ordered vertices with a tripod at positions 0, 2, 3,
a route from 1 to 3, and a route from 2 to 4 contain a subdivision of
`K₃,₃`.

This is the five-point orientation appearing when the extra tripod
attachment lies in the wrap sector before the first vertex of an
alternating four-point frame. -/
theorem hasTopologicalMinor_K33_of_five_point_tripod_023
    (f : Fin 5 ↪o Fin C.walk.length)
    (B : Fin 3 ↪ C.Bridge)
    (hT : ∀ j : Fin 3,
      C.vertexAt (f (![0, 2, 3] j)) ∈ (B 0).attachments)
    (h13 : C.vertexAt (f 1) ∈ (B 1).attachments ∧
      C.vertexAt (f 3) ∈ (B 1).attachments)
    (h24 : C.vertexAt (f 2) ∈ (B 2).attachments ∧
      C.vertexAt (f 4) ∈ (B 2).attachments) :
    HasTopologicalMinor G K33 := by
  classical

  let a : Fin 5 ↪ V := f.toEmbedding.trans C.vertexAt
  have ha (i : Fin 5) : a i ∈ C.vertices :=
    C.vertexAt_mem (f i)
  have hne (i j : Fin 5) (h : i ≠ j) :
      a i ≠ a j :=
    a.injective.ne h

  let L : Fin 2 ↪ Fin 5 := ⟨![1, 4], by decide⟩
  let R : Fin 3 ↪ Fin 5 := ⟨![0, 2, 3], by decide⟩

  obtain ⟨T⟩ :=
    (B 0).exists_tripod (R.trans a) hT

  let P :=
    (B 1).route h13.1 h13.2
      (hne 1 3 (by decide))

  let Q :=
    (B 2).route h24.1 h24.2
      (hne 2 4 (by decide))

  let A01 :=
    C.forwardArc (f 0) (f 1)
      (f.monotone (by decide))

  let A12 :=
    C.forwardArc (f 1) (f 2)
      (f.monotone (by decide))

  let A34 :=
    C.forwardArc (f 3) (f 4)
      (f.monotone (by decide))

  let A40 :=
    C.wrapArc (f 4) (f 0)

  /- The six non-tripod paths occupy four distinct cycle gaps and
  the interiors of the two route bridges. -/
  let g : Fin 4 ↪ Fin 5 :=
    ⟨![0, 1, 3, 4], by decide⟩

  let region (t : Fin 6) (x : V) : Prop :=
    if ht : t.val < 4 then
      ∃ k,
        C.Gap f (g ⟨t.val, ht⟩) k ∧
          C.vertexAt k = x
    else
      x ∈
        (B ⟨t.val - 4 + 1,
          by have := t.isLt; omega⟩).interior

  have hav (t : Fin 6) {x : V}
      (hx : region t x) :
      x ∉ Set.range a := by
    rintro ⟨j, he⟩
    dsimp only [region] at hx
    split_ifs at hx with ht
    · obtain ⟨k, hk, hke⟩ := hx
      exact
        C.gap_avoids_marked f _ j hk
          (C.vertexAt.injective
            (hke.trans he.symm))
    · exact
        (B _).interior_not_on_cycle hx
          (he ▸ C.vertexAt_mem (f j))

  have hdisj {t u : Fin 6}
      (htu : t ≠ u) {x : V}
      (htx : region t x)
      (hux : region u x) :
      False := by
    dsimp only [region] at htx hux
    by_cases ht : t.val < 4 <;>
      by_cases hu : u.val < 4

    · simp [ht] at htx
      simp [hu] at hux
      obtain ⟨k, hk, hke⟩ := htx
      obtain ⟨l, hl, hle⟩ := hux

      have he : k = l :=
        C.vertexAt.injective
          (hke.trans hle.symm)
      subst l

      have hgu :
          g ⟨t.val, ht⟩ ≠
            g ⟨u.val, hu⟩ := by
        intro h
        have hi :
            (⟨t.val, ht⟩ : Fin 4) =
              ⟨u.val, hu⟩ :=
          g.injective h
        have hv : t.val = u.val := by
          simpa using congrArg Fin.val hi
        exact htu (Fin.ext hv)

      exact C.gap_disjoint f hgu hk hl

    · simp [ht] at htx
      simp [hu] at hux
      obtain ⟨k, _, hk⟩ := htx
      exact
        (B _).interior_not_on_cycle hux
          (hk ▸ C.vertexAt_mem k)

    · simp [ht] at htx
      simp [hu] at hux
      obtain ⟨k, _, hk⟩ := hux
      exact
        (B _).interior_not_on_cycle htx
          (hk ▸ C.vertexAt_mem k)

    · simp [ht] at htx
      simp [hu] at hux
      have hB :=
        B.injective
          (Bridge.eq_of_common_interior
            htx hux)
      have hv := congrArg Fin.val hB
      apply htu
      apply Fin.ext
      change
        t.val - 4 + 1 =
          u.val - 4 + 1 at hv
      omega

  have hout (t : Fin 6) {x : V}
      (hx : region t x) :
      x ∉ (B 0).interior := by
    intro hx0
    dsimp only [region] at hx
    split_ifs at hx with ht
    · obtain ⟨k, _, hk⟩ := hx
      exact
        (B 0).interior_not_on_cycle hx0
          (hk ▸ C.vertexAt_mem k)
    · have he :=
        congrArg Fin.val
          (B.injective
            (Bridge.eq_of_common_interior
              hx hx0))
      change t.val - 4 + 1 = 0 at he
      omega

  /- The bipartition is
      {T.center, a₁, a₄} | {a₀, a₂, a₃}.

  The vertex a₁ reaches the three tripod leaves by
  A01⁻¹, A12, and P.
  The vertex a₄ reaches them by
  A40, Q⁻¹, and A34⁻¹. -/
  let q : ∀ i : Fin 2, ∀ j : Fin 3,
      G.Walk (a (L i)) (a (R j)) :=
    Fin.cases
      (Fin.cases
        A01.reverse
        (Fin.cases
          A12
          (Fin.cases
            P.walk
            (fun j => j.elim0))))
      (Fin.cases
        (Fin.cases
          A40
          (Fin.cases
            Q.walk.reverse
            (Fin.cases
              A34.reverse
              (fun j => j.elim0))))
        (fun i => i.elim0))

  let label : Fin 2 → Fin 3 → Fin 6 :=
    ![![0, 1, 4], ![3, 5, 2]]

  have hlabel :
      ∀ i j k l,
        (i, j) ≠ (k, l) →
          label i j ≠ label k l := by
    decide

  have hq (i : Fin 2) (j : Fin 3) :
      (q i j).IsPath := by
    fin_cases i <;> fin_cases j

    · exact
        (C.forwardArc_isPath
          (f 0) (f 1)
          (f.monotone (by decide))).reverse

    · exact
        C.forwardArc_isPath
          (f 1) (f 2)
          (f.monotone (by decide))

    · exact P.isPath

    · exact
        C.wrapArc_isPath
          (f.strictMono
            (show (0 : Fin 5) < 4 by decide))

    · exact Q.isPath.reverse

    · exact
        (C.forwardArc_isPath
          (f 3) (f 4)
          (f.monotone (by decide))).reverse

  have hloc (i : Fin 2) (j : Fin 3)
      {x : V}
      (hx : x ∈ internalVertexSet (q i j)) :
      region (label i j) x := by
    fin_cases i <;> fin_cases j

    · change x ∈
        internalVertexSet A01.reverse at hx
      rw [internalVertexSet_reverse] at hx
      obtain ⟨k, h0k, hk1, hk⟩ :=
        C.internal_forwardArc _ hx
      change
        ∃ k,
          C.Gap f (g (0 : Fin 4)) k ∧
            C.vertexAt k = x
      exact
        ⟨k,
          by
            simpa [Gap, g] using
              And.intro h0k hk1,
          hk⟩

    · change x ∈
        internalVertexSet A12 at hx
      obtain ⟨k, h1k, hk2, hk⟩ :=
        C.internal_forwardArc _ hx
      change
        ∃ k,
          C.Gap f (g (1 : Fin 4)) k ∧
            C.vertexAt k = x
      exact
        ⟨k,
          by
            simpa [Gap, g] using
              And.intro h1k hk2,
          hk⟩

    · exact
        P.internal_mem
          x hx.1 hx.2.1 hx.2.2

    · change x ∈
        internalVertexSet A40 at hx
      obtain ⟨k, hk, he⟩ :=
        C.internal_wrapArc hx
      change
        ∃ k,
          C.Gap f (g (3 : Fin 4)) k ∧
            C.vertexAt k = x
      exact
        ⟨k,
          by simpa [Gap, g] using hk,
          he⟩

    · change x ∈
        internalVertexSet Q.walk.reverse at hx
      rw [internalVertexSet_reverse] at hx
      exact
        Q.internal_mem
          x hx.1 hx.2.1 hx.2.2

    · change x ∈
        internalVertexSet A34.reverse at hx
      rw [internalVertexSet_reverse] at hx
      obtain ⟨k, h3k, hk4, hk⟩ :=
        C.internal_forwardArc _ hx
      change
        ∃ k,
          C.Gap f (g (2 : Fin 4)) k ∧
            C.vertexAt k = x
      exact
        ⟨k,
          by
            simpa [Gap, g] using
              And.intro h3k hk4,
          hk⟩

  have hcenter (i : Fin 5) :
      T.center ≠ a i :=
    fun h =>
      T.center_not_on_cycle
        (h.symm ▸ ha i)

  let b : Fin 3 ⊕ Fin 3 ↪ V :=
    {
      toFun :=
        Sum.elim
          (Fin.cases
            T.center
            (Fin.cases
              (a 1)
              (fun _ => a 4)))
          (fun j => a (R j))

      inj' := by
        rintro (i | i) (j | j) h <;>
          fin_cases i <;> fin_cases j <;>
          first
          | rfl
          | exact (hcenter _ h).elim
          | exact (hcenter _ h.symm).elim
          | exact
              (hne _ _ (by decide) h).elim
    }

  let p : ∀ i j : Fin 3,
      G.Walk
        (b (.inl i))
        (b (.inr j)) :=
    Fin.cases
      T.arm
      (Fin.cases
        (q 0)
        (Fin.cases
          (q 1)
          (fun i => i.elim0)))

  have hTa (j : Fin 3) {x : V}
      (hx : x ∈
        internalVertexSet (T.arm j)) :
      x ∉ Set.range b := by
    have hxI :=
      T.support_mem
        j x hx.1 hx.2.2

    rintro ⟨k | k, hk⟩

    · fin_cases k
      · exact hx.2.1 hk.symm
      · exact
          (B 0).interior_not_on_cycle
            hxI (hk ▸ ha 1)
      · exact
          (B 0).interior_not_on_cycle
            hxI (hk ▸ ha 4)

    · exact
        (B 0).interior_not_on_cycle
          hxI (hk ▸ ha (R k))

  have hqa (i : Fin 2) (j : Fin 3)
      {x : V}
      (hx : x ∈
        internalVertexSet (q i j)) :
      x ∉ Set.range b := by
    have hl := hloc i j hx
    rintro ⟨k | k, hk⟩

    · fin_cases k
      · exact
          hout _ hl
            (hk ▸ T.center_mem)
      · exact hav _ hl ⟨1, hk⟩
      · exact hav _ hl ⟨4, hk⟩

    · exact
        hav _ hl ⟨R k, hk⟩

  have hTq
      (j : Fin 3) (i : Fin 2) (l : Fin 3) :
      Disjoint
        (internalVertexSet (T.arm j))
        (internalVertexSet (q i l)) := by
    exact
      Set.disjoint_left.mpr
        (fun x hx hy =>
          hout _ (hloc i l hy)
            (T.support_mem
              j x hx.1 hx.2.2))

  have hqq
      (i k : Fin 2) (j l : Fin 3)
      (hne' : (i, j) ≠ (k, l)) :
      Disjoint
        (internalVertexSet (q i j))
        (internalVertexSet (q k l)) :=
    Set.disjoint_left.mpr
      (fun _ hx hy =>
        hdisj
          (hlabel i j k l hne')
          (hloc i j hx)
          (hloc k l hy))

  refine
    ⟨Model.ofBipartitePaths
      b p ?_ ?_ ?_⟩

  · intro i j
    fin_cases i
    · exact T.arm_isPath j
    · exact hq 0 j
    · exact hq 1 j

  · intro i j x hx
    fin_cases i
    · exact hTa j hx
    · exact hqa 0 j hx
    · exact hqa 1 j hx

  · intro i j k l hne'
    fin_cases i <;> fin_cases k

    · exact
        Set.disjoint_left.mpr
          (fun x hx hy =>
            hx.2.1
              (T.common_eq_center
                j l
                (fun h =>
                  hne' (by rw [h]))
                x hx.1 hy.1))

    · exact hTq j 0 l
    · exact hTq j 1 l
    · exact (hTq l 0 j).symm

    · exact
        hqq 0 0 j l
          (fun h =>
            hne'
              (congrArg
                (fun t : Fin 2 × Fin 3 =>
                  (t.1.succ, t.2))
                h))

    · exact
        hqq 0 1 j l
          (by
            intro h
            exact
              (show
                (0 : Fin 2) ≠ 1 by decide)
                (Prod.mk.inj h).1)

    · exact (hTq l 1 j).symm

    · exact
        hqq 1 0 j l
          (by
            intro h
            exact
              (show
                (1 : Fin 2) ≠ 0 by decide)
                (Prod.mk.inj h).1)

    · exact
        hqq 1 1 j l
          (fun h =>
            hne'
              (congrArg
                (fun t : Fin 2 × Fin 3 =>
                  (t.1.succ, t.2))
                h))

/-- The additional attachment lies before `i` or after `l` in the chosen linear
order. These cases give the five-point configurations `0,2,3` and `1,2,4`,
respectively. -/
theorem hasTopologicalMinor_K33_of_wrap_five_point_sector
    (B : Fin 3 ↪ C.Bridge)
    {i j k l r : Fin C.walk.length}
    (hij : i < j) (hjk : j < k) (hkl : k < l)
    (hi0 : C.vertexAt i ∈ (B 0).attachments)
    (hk0 : C.vertexAt k ∈ (B 0).attachments)
    (hj1 : C.vertexAt j ∈ (B 1).attachments)
    (hl1 : C.vertexAt l ∈ (B 1).attachments)
    (hr2 : C.vertexAt r ∈ (B 2).attachments)
    (hj2 : C.vertexAt j ∈ (B 2).attachments)
    (hk2 : C.vertexAt k ∈ (B 2).attachments)
    (hr : r < i ∨ l < r) :
    HasTopologicalMinor G K33 := by
  classical

  let e : Fin 3 ↪ Fin 3 :=
    ⟨![2, 0, 1], by decide⟩

  rcases hr with hri | hlr

  /- Linear order: r < i < j < k < l.
  The third bridge becomes the tripod bridge at positions 0,2,3. -/
  · let w : Fin 5 → Fin C.walk.length :=
      ![r, i, j, k, l]

    have hw : StrictMono w := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro t
      fin_cases t
      · exact hri
      · exact hij
      · exact hjk
      · exact hkl

    let f : Fin 5 ↪o Fin C.walk.length :=
      OrderEmbedding.ofStrictMono w hw

    apply
      C.hasTopologicalMinor_K33_of_five_point_tripod_023
        f (e.trans B)

    · intro t
      fin_cases t
      · simpa [f, w, e] using hr2
      · simpa [f, w, e] using hj2
      · simpa [f, w, e] using hk2

    · constructor
      · simpa [f, w, e] using hi0
      · simpa [f, w, e] using hk0

    · constructor
      · simpa [f, w, e] using hj1
      · simpa [f, w, e] using hl1

  /- In the order `i < j < k < l < r`, the tripod occupies positions `1,2,4`. -/
  · let w : Fin 5 → Fin C.walk.length :=
      ![i, j, k, l, r]

    have hw : StrictMono w := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro t
      fin_cases t
      · exact hij
      · exact hjk
      · exact hkl
      · exact hlr

    let f : Fin 5 ↪o Fin C.walk.length :=
      OrderEmbedding.ofStrictMono w hw

    apply
      C.hasTopologicalMinor_K33_of_rotated_five_point_tripod
        f (e.trans B)

    · intro t
      fin_cases t
      · simpa [f, w, e] using hj2
      · simpa [f, w, e] using hk2
      · simpa [f, w, e] using hr2

    · constructor
      · simpa [f, w, e] using hi0
      · simpa [f, w, e] using hk0

    · constructor
      · simpa [f, w, e] using hj1
      · simpa [f, w, e] using hl1

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- Five ordered vertices with a tripod at 0,1,3 and routes 0--2, 1--4
contain a subdivision of `K₃,₃`. -/
theorem hasTopologicalMinor_K33_of_five_point_tripod_013
    (f : Fin 5 ↪o Fin C.walk.length) (B : Fin 3 ↪ C.Bridge)
    (hT : ∀ j : Fin 3,
      C.vertexAt (f (![0, 1, 3] j)) ∈ (B 0).attachments)
    (h02 : C.vertexAt (f 0) ∈ (B 1).attachments ∧
      C.vertexAt (f 2) ∈ (B 1).attachments)
    (h14 : C.vertexAt (f 1) ∈ (B 2).attachments ∧
      C.vertexAt (f 4) ∈ (B 2).attachments) :
    HasTopologicalMinor G K33 := by
  classical
  let a : Fin 5 ↪ V := f.toEmbedding.trans C.vertexAt
  have ha (i : Fin 5) : a i ∈ C.vertices := C.vertexAt_mem (f i)
  have hne (i j : Fin 5) (h : i ≠ j) : a i ≠ a j := a.injective.ne h
  let L : Fin 2 ↪ Fin 5 := ⟨![2, 4], by decide⟩
  let R : Fin 3 ↪ Fin 5 := ⟨![0, 1, 3], by decide⟩
  obtain ⟨T⟩ := (B 0).exists_tripod (R.trans a) hT
  let P := (B 1).route h02.1 h02.2 (hne 0 2 (by decide))
  let Q := (B 2).route h14.1 h14.2 (hne 1 4 (by decide))
  let A12 := C.forwardArc (f 1) (f 2) (f.monotone (by decide))
  let A23 := C.forwardArc (f 2) (f 3) (f.monotone (by decide))
  let A34 := C.forwardArc (f 3) (f 4) (f.monotone (by decide))
  let A40 := C.wrapArc (f 4) (f 0)
  let g : Fin 4 ↪ Fin 5 := ⟨![1, 2, 3, 4], by decide⟩
  let region (t : Fin 6) (x : V) : Prop :=
    if ht : t.val < 4 then
      ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧ C.vertexAt k = x
    else x ∈ (B ⟨t.val - 4 + 1, by have := t.isLt; omega⟩).interior

  have hav (t : Fin 6) {x : V} (hx : region t x) : x ∉ Set.range a := by
    rintro ⟨j, he⟩
    dsimp only [region] at hx
    split_ifs at hx with ht
    · obtain ⟨k, hk, hke⟩ := hx
      exact C.gap_avoids_marked f _ j hk
        (C.vertexAt.injective (hke.trans he.symm))
    · exact (B _).interior_not_on_cycle hx (he ▸ C.vertexAt_mem (f j))

  have hdisj {t u : Fin 6} (htu : t ≠ u) {x : V}
      (htx : region t x) (hux : region u x) : False := by
    dsimp only [region] at htx hux
    by_cases ht : t.val < 4 <;> by_cases hu : u.val < 4
    · simp [ht] at htx
      simp [hu] at hux
      obtain ⟨k, hk, hke⟩ := htx
      obtain ⟨l, hl, hle⟩ := hux
      have he : k = l := C.vertexAt.injective (hke.trans hle.symm)
      subst l
      have hgu : g ⟨t.val, ht⟩ ≠ g ⟨u.val, hu⟩ := by
        intro h
        have hv : t.val = u.val := by
          simpa using congrArg Fin.val (g.injective h)
        exact htu (Fin.ext hv)
      exact C.gap_disjoint f hgu hk hl
    · simp [ht] at htx
      simp [hu] at hux
      obtain ⟨k, _, hk⟩ := htx
      exact (B _).interior_not_on_cycle hux (hk ▸ C.vertexAt_mem k)
    · simp [ht] at htx
      simp [hu] at hux
      obtain ⟨k, _, hk⟩ := hux
      exact (B _).interior_not_on_cycle htx (hk ▸ C.vertexAt_mem k)
    · simp [ht] at htx
      simp [hu] at hux
      have hB := B.injective (Bridge.eq_of_common_interior htx hux)
      have hv := congrArg Fin.val hB
      apply htu
      apply Fin.ext
      change t.val - 4 + 1 = u.val - 4 + 1 at hv
      omega

  have hout (t : Fin 6) {x : V} (hx : region t x) :
      x ∉ (B 0).interior := by
    intro h0
    dsimp only [region] at hx
    split_ifs at hx with ht
    · obtain ⟨k, _, hk⟩ := hx
      exact (B 0).interior_not_on_cycle h0 (hk ▸ C.vertexAt_mem k)
    · have he := congrArg Fin.val
        (B.injective (Bridge.eq_of_common_interior hx h0))
      change t.val - 4 + 1 = 0 at he
      omega

  /- Bipartition:
       {T.center, a₂, a₄} | {a₀, a₁, a₃}. -/
  let q : ∀ i : Fin 2, ∀ j : Fin 3, G.Walk (a (L i)) (a (R j)) :=
    Fin.cases
      (Fin.cases P.walk.reverse
        (Fin.cases A12.reverse (Fin.cases A23 (fun j => j.elim0))))
      (Fin.cases
        (Fin.cases A40
          (Fin.cases Q.walk.reverse
            (Fin.cases A34.reverse (fun j => j.elim0))))
        (fun i => i.elim0))
  let label : Fin 2 → Fin 3 → Fin 6 := ![![4, 0, 1], ![3, 5, 2]]
  have hlabel : ∀ i j k l, (i, j) ≠ (k, l) →
      label i j ≠ label k l := by decide

  have hq (i : Fin 2) (j : Fin 3) : (q i j).IsPath := by
    fin_cases i <;> fin_cases j
    · exact P.isPath.reverse
    · exact (C.forwardArc_isPath (f 1) (f 2)
        (f.monotone (by decide))).reverse
    · exact C.forwardArc_isPath (f 2) (f 3) (f.monotone (by decide))
    · exact C.wrapArc_isPath
        (f.strictMono (show (0 : Fin 5) < 4 by decide))
    · exact Q.isPath.reverse
    · exact (C.forwardArc_isPath (f 3) (f 4)
        (f.monotone (by decide))).reverse

  have hloc (i : Fin 2) (j : Fin 3) {x : V}
      (hx : x ∈ internalVertexSet (q i j)) : region (label i j) x := by
    fin_cases i <;> fin_cases j
    · change x ∈ internalVertexSet P.walk.reverse at hx
      rw [internalVertexSet_reverse] at hx
      exact P.internal_mem x hx.1 hx.2.1 hx.2.2
    · change x ∈ internalVertexSet A12.reverse at hx
      rw [internalVertexSet_reverse] at hx
      obtain ⟨k, h1k, hk2, hk⟩ := C.internal_forwardArc _ hx
      exact ⟨k, by simpa [Gap, g] using And.intro h1k hk2, hk⟩
    · change x ∈ internalVertexSet A23 at hx
      obtain ⟨k, h2k, hk3, hk⟩ := C.internal_forwardArc _ hx
      exact ⟨k, by simpa [Gap, g] using And.intro h2k hk3, hk⟩
    · change x ∈ internalVertexSet A40 at hx
      obtain ⟨k, hk, he⟩ := C.internal_wrapArc hx
      exact ⟨k, by simpa [Gap, g] using hk, he⟩
    · change x ∈ internalVertexSet Q.walk.reverse at hx
      rw [internalVertexSet_reverse] at hx
      exact Q.internal_mem x hx.1 hx.2.1 hx.2.2
    · change x ∈ internalVertexSet A34.reverse at hx
      rw [internalVertexSet_reverse] at hx
      obtain ⟨k, h3k, hk4, hk⟩ := C.internal_forwardArc _ hx
      exact ⟨k, by simpa [Gap, g] using And.intro h3k hk4, hk⟩

  have hc (i : Fin 5) : T.center ≠ a i :=
    fun h => T.center_not_on_cycle (h.symm ▸ ha i)
  let b : Fin 3 ⊕ Fin 3 ↪ V :=
    { toFun := Sum.elim
        (Fin.cases T.center (Fin.cases (a 2) (fun _ => a 4)))
        (fun j => a (R j))
      inj' := by
        rintro (i | i) (j | j) h <;> fin_cases i <;> fin_cases j <;>
          first | rfl | exact (hc _ h).elim | exact (hc _ h.symm).elim |
            exact (hne _ _ (by decide) h).elim }
  let p : ∀ i j : Fin 3, G.Walk (b (.inl i)) (b (.inr j)) :=
    Fin.cases T.arm (Fin.cases (q 0) (Fin.cases (q 1) (fun i => i.elim0)))

  have hTa (j : Fin 3) {x : V} (hx : x ∈ internalVertexSet (T.arm j)) :
      x ∉ Set.range b := by
    have hxI := T.mem_interior_of_mem_internalVertexSet_arm j hx
    rintro ⟨k | k, hk⟩
    · fin_cases k
      · exact hx.2.1 hk.symm
      · exact (B 0).interior_not_on_cycle hxI (hk ▸ ha 2)
      · exact (B 0).interior_not_on_cycle hxI (hk ▸ ha 4)
    · exact (B 0).interior_not_on_cycle hxI (hk ▸ ha (R k))

  have hqa (i : Fin 2) (j : Fin 3) {x : V}
      (hx : x ∈ internalVertexSet (q i j)) : x ∉ Set.range b := by
    have hl := hloc i j hx
    rintro ⟨k | k, hk⟩
    · fin_cases k
      · exact hout _ hl (hk ▸ T.center_mem)
      · exact hav _ hl ⟨2, hk⟩
      · exact hav _ hl ⟨4, hk⟩
    · exact hav _ hl ⟨R k, hk⟩

  have hTq (j : Fin 3) (i : Fin 2) (l : Fin 3) :
      Disjoint (internalVertexSet (T.arm j))
        (internalVertexSet (q i l)) :=
    Set.disjoint_left.mpr (fun x hx hy =>
      hout _ (hloc i l hy) (T.mem_interior_of_mem_internalVertexSet_arm j hx))
  have hqq (i k : Fin 2) (j l : Fin 3) (h : (i, j) ≠ (k, l)) :
      Disjoint (internalVertexSet (q i j)) (internalVertexSet (q k l)) :=
    Set.disjoint_left.mpr (fun _ hx hy =>
      hdisj (hlabel i j k l h) (hloc i j hx) (hloc k l hy))

  refine ⟨Model.ofBipartitePaths b p ?_ ?_ ?_⟩
  · intro i j
    fin_cases i
    · exact T.arm_isPath j
    · exact hq 0 j
    · exact hq 1 j
  · intro i j x hx
    fin_cases i
    · exact hTa j hx
    · exact hqa 0 j hx
    · exact hqa 1 j hx
  · intro i j k l h
    fin_cases i <;> fin_cases k
    · exact Set.disjoint_left.mpr (fun x hx hy => hx.2.1
        (T.common_eq_center j l (fun e => h (by rw [e])) x hx.1 hy.1))
    · exact hTq j 0 l
    · exact hTq j 1 l
    · exact (hTq l 0 j).symm
    · exact hqq 0 0 j l (fun e => h (congrArg
        (fun t : Fin 2 × Fin 3 => (t.1.succ, t.2)) e))
    · exact hqq 0 1 j l (by
        intro e; exact (show (0 : Fin 2) ≠ 1 by decide) (Prod.mk.inj e).1)
    · exact (hTq l 1 j).symm
    · exact hqq 1 0 j l (by
        intro e; exact (show (1 : Fin 2) ≠ 0 by decide) (Prod.mk.inj e).1)
    · exact hqq 1 1 j l (fun e => h (congrArg
        (fun t : Fin 2 × Fin 3 => (t.1.succ, t.2)) e))

/-- Five ordered vertices with a tripod at 1,3,4 and routes 0--3, 2--4
contain a subdivision of `K₃,₃`. -/
theorem hasTopologicalMinor_K33_of_five_point_tripod_134
    (f : Fin 5 ↪o Fin C.walk.length) (B : Fin 3 ↪ C.Bridge)
    (hT : ∀ j : Fin 3,
      C.vertexAt (f (![1, 3, 4] j)) ∈ (B 0).attachments)
    (h03 : C.vertexAt (f 0) ∈ (B 1).attachments ∧
      C.vertexAt (f 3) ∈ (B 1).attachments)
    (h24 : C.vertexAt (f 2) ∈ (B 2).attachments ∧
      C.vertexAt (f 4) ∈ (B 2).attachments) :
    HasTopologicalMinor G K33 := by
  classical
  let a : Fin 5 ↪ V := f.toEmbedding.trans C.vertexAt
  have ha (i : Fin 5) : a i ∈ C.vertices := C.vertexAt_mem (f i)
  have hne (i j : Fin 5) (h : i ≠ j) : a i ≠ a j := a.injective.ne h
  let L : Fin 2 ↪ Fin 5 := ⟨![0, 2], by decide⟩
  let R : Fin 3 ↪ Fin 5 := ⟨![1, 3, 4], by decide⟩
  obtain ⟨T⟩ := (B 0).exists_tripod (R.trans a) hT
  let P := (B 1).route h03.1 h03.2 (hne 0 3 (by decide))
  let Q := (B 2).route h24.1 h24.2 (hne 2 4 (by decide))
  let A01 := C.forwardArc (f 0) (f 1) (f.monotone (by decide))
  let A12 := C.forwardArc (f 1) (f 2) (f.monotone (by decide))
  let A23 := C.forwardArc (f 2) (f 3) (f.monotone (by decide))
  let A40 := C.wrapArc (f 4) (f 0)
  let g : Fin 4 ↪ Fin 5 := ⟨![0, 1, 2, 4], by decide⟩
  let region (t : Fin 6) (x : V) : Prop :=
    if ht : t.val < 4 then
      ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧ C.vertexAt k = x
    else x ∈ (B ⟨t.val - 4 + 1, by have := t.isLt; omega⟩).interior

  have hav (t : Fin 6) {x : V} (hx : region t x) : x ∉ Set.range a := by
    rintro ⟨j, he⟩
    dsimp only [region] at hx
    split_ifs at hx with ht
    · obtain ⟨k, hk, hke⟩ := hx
      exact C.gap_avoids_marked f _ j hk
        (C.vertexAt.injective (hke.trans he.symm))
    · exact (B _).interior_not_on_cycle hx (he ▸ C.vertexAt_mem (f j))

  have hdisj {t u : Fin 6} (htu : t ≠ u) {x : V}
      (htx : region t x) (hux : region u x) : False := by
    dsimp only [region] at htx hux
    by_cases ht : t.val < 4 <;> by_cases hu : u.val < 4
    · simp [ht] at htx
      simp [hu] at hux
      obtain ⟨k, hk, hke⟩ := htx
      obtain ⟨l, hl, hle⟩ := hux
      have he : k = l := C.vertexAt.injective (hke.trans hle.symm)
      subst l
      have hgu : g ⟨t.val, ht⟩ ≠ g ⟨u.val, hu⟩ := by
        intro e
        have hv : t.val = u.val := by
          simpa using congrArg Fin.val (g.injective e)
        exact htu (Fin.ext hv)
      exact C.gap_disjoint f hgu hk hl
    · simp [ht] at htx
      simp [hu] at hux
      obtain ⟨k, _, hk⟩ := htx
      exact (B _).interior_not_on_cycle hux (hk ▸ C.vertexAt_mem k)
    · simp [ht] at htx
      simp [hu] at hux
      obtain ⟨k, _, hk⟩ := hux
      exact (B _).interior_not_on_cycle htx (hk ▸ C.vertexAt_mem k)
    · simp [ht] at htx
      simp [hu] at hux
      have hB := B.injective (Bridge.eq_of_common_interior htx hux)
      have hv := congrArg Fin.val hB
      apply htu
      apply Fin.ext
      change t.val - 4 + 1 = u.val - 4 + 1 at hv
      omega

  have hout (t : Fin 6) {x : V} (hx : region t x) :
      x ∉ (B 0).interior := by
    intro h0
    dsimp only [region] at hx
    split_ifs at hx with ht
    · obtain ⟨k, _, hk⟩ := hx
      exact (B 0).interior_not_on_cycle h0 (hk ▸ C.vertexAt_mem k)
    · have he := congrArg Fin.val
        (B.injective (Bridge.eq_of_common_interior hx h0))
      change t.val - 4 + 1 = 0 at he
      omega

  /- Bipartition:
       {T.center, a₀, a₂} | {a₁, a₃, a₄}. -/
  let q : ∀ i : Fin 2, ∀ j : Fin 3, G.Walk (a (L i)) (a (R j)) :=
    Fin.cases
      (Fin.cases A01
        (Fin.cases P.walk (Fin.cases A40.reverse (fun j => j.elim0))))
      (Fin.cases
        (Fin.cases A12.reverse
          (Fin.cases A23 (Fin.cases Q.walk (fun j => j.elim0))))
        (fun i => i.elim0))
  let label : Fin 2 → Fin 3 → Fin 6 := ![![0, 4, 3], ![1, 2, 5]]
  have hlabel : ∀ i j k l, (i, j) ≠ (k, l) →
      label i j ≠ label k l := by decide

  have hq (i : Fin 2) (j : Fin 3) : (q i j).IsPath := by
    fin_cases i <;> fin_cases j
    · exact C.forwardArc_isPath (f 0) (f 1) (f.monotone (by decide))
    · exact P.isPath
    · exact (C.wrapArc_isPath
        (f.strictMono (show (0 : Fin 5) < 4 by decide))).reverse
    · exact (C.forwardArc_isPath (f 1) (f 2)
        (f.monotone (by decide))).reverse
    · exact C.forwardArc_isPath (f 2) (f 3) (f.monotone (by decide))
    · exact Q.isPath

  have hloc (i : Fin 2) (j : Fin 3) {x : V}
      (hx : x ∈ internalVertexSet (q i j)) : region (label i j) x := by
    fin_cases i <;> fin_cases j
    · change x ∈ internalVertexSet A01 at hx
      obtain ⟨k, h0k, hk1, hk⟩ := C.internal_forwardArc _ hx
      exact ⟨k, by simpa [Gap, g] using And.intro h0k hk1, hk⟩
    · exact P.internal_mem x hx.1 hx.2.1 hx.2.2
    · change x ∈ internalVertexSet A40.reverse at hx
      rw [internalVertexSet_reverse] at hx
      obtain ⟨k, hk, he⟩ := C.internal_wrapArc hx
      exact ⟨k, by simpa [Gap, g] using hk, he⟩
    · change x ∈ internalVertexSet A12.reverse at hx
      rw [internalVertexSet_reverse] at hx
      obtain ⟨k, h1k, hk2, hk⟩ := C.internal_forwardArc _ hx
      exact ⟨k, by simpa [Gap, g] using And.intro h1k hk2, hk⟩
    · change x ∈ internalVertexSet A23 at hx
      obtain ⟨k, h2k, hk3, hk⟩ := C.internal_forwardArc _ hx
      exact ⟨k, by simpa [Gap, g] using And.intro h2k hk3, hk⟩
    · exact Q.internal_mem x hx.1 hx.2.1 hx.2.2

  have hc (i : Fin 5) : T.center ≠ a i :=
    fun h => T.center_not_on_cycle (h.symm ▸ ha i)
  let b : Fin 3 ⊕ Fin 3 ↪ V :=
    { toFun := Sum.elim
        (Fin.cases T.center (Fin.cases (a 0) (fun _ => a 2)))
        (fun j => a (R j))
      inj' := by
        rintro (i | i) (j | j) h <;> fin_cases i <;> fin_cases j <;>
          first | rfl | exact (hc _ h).elim | exact (hc _ h.symm).elim |
            exact (hne _ _ (by decide) h).elim }
  let p : ∀ i j : Fin 3, G.Walk (b (.inl i)) (b (.inr j)) :=
    Fin.cases T.arm (Fin.cases (q 0) (Fin.cases (q 1) (fun i => i.elim0)))

  have hTa (j : Fin 3) {x : V} (hx : x ∈ internalVertexSet (T.arm j)) :
      x ∉ Set.range b := by
    have hxI := T.mem_interior_of_mem_internalVertexSet_arm j hx
    rintro ⟨k | k, hk⟩
    · fin_cases k
      · exact hx.2.1 hk.symm
      · exact (B 0).interior_not_on_cycle hxI (hk ▸ ha 0)
      · exact (B 0).interior_not_on_cycle hxI (hk ▸ ha 2)
    · exact (B 0).interior_not_on_cycle hxI (hk ▸ ha (R k))

  have hqa (i : Fin 2) (j : Fin 3) {x : V}
      (hx : x ∈ internalVertexSet (q i j)) : x ∉ Set.range b := by
    have hl := hloc i j hx
    rintro ⟨k | k, hk⟩
    · fin_cases k
      · exact hout _ hl (hk ▸ T.center_mem)
      · exact hav _ hl ⟨0, hk⟩
      · exact hav _ hl ⟨2, hk⟩
    · exact hav _ hl ⟨R k, hk⟩

  have hTq (j : Fin 3) (i : Fin 2) (l : Fin 3) :
      Disjoint (internalVertexSet (T.arm j))
        (internalVertexSet (q i l)) :=
    Set.disjoint_left.mpr (fun x hx hy =>
      hout _ (hloc i l hy) (T.mem_interior_of_mem_internalVertexSet_arm j hx))
  have hqq (i k : Fin 2) (j l : Fin 3) (h : (i, j) ≠ (k, l)) :
      Disjoint (internalVertexSet (q i j)) (internalVertexSet (q k l)) :=
    Set.disjoint_left.mpr (fun _ hx hy =>
      hdisj (hlabel i j k l h) (hloc i j hx) (hloc k l hy))

  refine ⟨Model.ofBipartitePaths b p ?_ ?_ ?_⟩
  · intro i j
    fin_cases i
    · exact T.arm_isPath j
    · exact hq 0 j
    · exact hq 1 j
  · intro i j x hx
    fin_cases i
    · exact hTa j hx
    · exact hqa 0 j hx
    · exact hqa 1 j hx
  · intro i j k l h
    fin_cases i <;> fin_cases k
    · exact Set.disjoint_left.mpr (fun x hx hy => hx.2.1
        (T.common_eq_center j l (fun e => h (by rw [e])) x hx.1 hy.1))
    · exact hTq j 0 l
    · exact hTq j 1 l
    · exact (hTq l 0 j).symm
    · exact hqq 0 0 j l (fun e => h (congrArg
        (fun t : Fin 2 × Fin 3 => (t.1.succ, t.2)) e))
    · exact hqq 0 1 j l (by
        intro e; exact (show (0 : Fin 2) ≠ 1 by decide) (Prod.mk.inj e).1)
    · exact (hTq l 1 j).symm
    · exact hqq 1 0 j l (by
        intro e; exact (show (1 : Fin 2) ≠ 0 by decide) (Prod.mk.inj e).1)
    · exact hqq 1 1 j l (fun e => h (congrArg
        (fun t : Fin 2 × Fin 3 => (t.1.succ, t.2)) e))

/-- The three non-wrap five-point sectors of an alternating frame all give
`K₃,₃`. Together with the wrap-sector theorem, this closes every five-point
outcome of `alternating_frame_sector_classification`. -/
theorem hasTopologicalMinor_K33_of_remaining_five_point_sectors
    (B : Fin 3 ↪ C.Bridge)
    {i j k l : Fin C.walk.length}
    (hij : i < j) (hjk : j < k) (hkl : k < l)
    (hi0 : C.vertexAt i ∈ (B 0).attachments)
    (hk0 : C.vertexAt k ∈ (B 0).attachments)
    (hj1 : C.vertexAt j ∈ (B 1).attachments)
    (hl1 : C.vertexAt l ∈ (B 1).attachments)
    (h :
      (∃ r, C.vertexAt r ∈ (B 2).attachments ∧
        i < r ∧ r < j ∧
        C.vertexAt k ∈ (B 2).attachments ∧
        C.vertexAt l ∈ (B 2).attachments) ∨
      (∃ r, C.vertexAt r ∈ (B 2).attachments ∧
        j < r ∧ r < k ∧
        C.vertexAt l ∈ (B 2).attachments ∧
        C.vertexAt i ∈ (B 2).attachments) ∨
      ∃ r, C.vertexAt r ∈ (B 2).attachments ∧
        k < r ∧ r < l ∧
        C.vertexAt i ∈ (B 2).attachments ∧
        C.vertexAt j ∈ (B 2).attachments) :
    HasTopologicalMinor G K33 := by
  classical
  let e : Fin 3 ↪ Fin 3 := ⟨![2, 0, 1], by decide⟩
  rcases h with h | h | h

  /- i < r < j < k < l:
     tripod 1,3,4; routes 0--3 and 2--4. -/
  · obtain ⟨r, hr2, hir, hrj, hk2, hl2⟩ := h
    let w : Fin 5 → Fin C.walk.length := ![i, r, j, k, l]
    have hw : StrictMono w := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro t
      fin_cases t
      · exact hir
      · exact hrj
      · exact hjk
      · exact hkl
    let f : Fin 5 ↪o Fin C.walk.length := OrderEmbedding.ofStrictMono w hw
    apply C.hasTopologicalMinor_K33_of_five_point_tripod_134 f (e.trans B)
    · intro t
      fin_cases t
      · simpa [f, w, e] using hr2
      · simpa [f, w, e] using hk2
      · simpa [f, w, e] using hl2
    · exact ⟨by simpa [f, w, e] using hi0,
        by simpa [f, w, e] using hk0⟩
    · exact ⟨by simpa [f, w, e] using hj1,
        by simpa [f, w, e] using hl1⟩

  /- i < j < r < k < l:
     tripod 0,2,4; this is the original five-point obstruction. -/
  · obtain ⟨r, hr2, hjr, hrk, hl2, hi2⟩ := h
    let w : Fin 5 → Fin C.walk.length := ![i, j, r, k, l]
    have hw : StrictMono w := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro t
      fin_cases t
      · exact hij
      · exact hjr
      · exact hrk
      · exact hkl
    let f : Fin 5 ↪o Fin C.walk.length := OrderEmbedding.ofStrictMono w hw
    apply C.hasTopologicalMinor_K33_of_tripod_and_two_crossing_routes f (e.trans B)
    · intro t
      fin_cases t
      · simpa [f, w, e] using hi2
      · simpa [f, w, e] using hr2
      · simpa [f, w, e] using hl2
    · exact ⟨by simpa [f, w, e] using hi0,
        by simpa [f, w, e] using hk0⟩
    · exact ⟨by simpa [f, w, e] using hj1,
        by simpa [f, w, e] using hl1⟩

  /- i < j < k < r < l:
     tripod 0,1,3; routes 0--2 and 1--4. -/
  · obtain ⟨r, hr2, hkr, hrl, hi2, hj2⟩ := h
    let w : Fin 5 → Fin C.walk.length := ![i, j, k, r, l]
    have hw : StrictMono w := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro t
      fin_cases t
      · exact hij
      · exact hjk
      · exact hkr
      · exact hrl
    let f : Fin 5 ↪o Fin C.walk.length := OrderEmbedding.ofStrictMono w hw
    apply C.hasTopologicalMinor_K33_of_five_point_tripod_013 f (e.trans B)
    · intro t
      fin_cases t
      · simpa [f, w, e] using hi2
      · simpa [f, w, e] using hj2
      · simpa [f, w, e] using hr2
    · exact ⟨by simpa [f, w, e] using hi0,
        by simpa [f, w, e] using hk0⟩
    · exact ⟨by simpa [f, w, e] using hj1,
        by simpa [f, w, e] using hl1⟩

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor

variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- The three residual noninterleaving hypotheses are invariant under any
relabeling of three distinct bridges. -/
lemma nonalternating_intersections_of_distinct
    (B : Fin 3 ↪ C.Bridge)
    (h0 : ¬ C.Alternates
      ((B 0).attachments ∩ (B 1).attachments)
      ((B 0).attachments ∩ (B 2).attachments))
    (h1 : ¬ C.Alternates
      ((B 1).attachments ∩ (B 0).attachments)
      ((B 1).attachments ∩ (B 2).attachments))
    (h2 : ¬ C.Alternates
      ((B 2).attachments ∩ (B 0).attachments)
      ((B 2).attachments ∩ (B 1).attachments))
    (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ¬ C.Alternates
      ((B i).attachments ∩ (B j).attachments)
      ((B i).attachments ∩ (B k).attachments) := by
  fin_cases i
  · have h :
        (j = 1 ∧ k = 2) ∨ (j = 2 ∧ k = 1) := by
      fin_cases j <;> fin_cases k <;> simp_all
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h0
    · exact fun h => h0 (C.alternates_symm h)
  · have h :
        (j = 0 ∧ k = 2) ∨ (j = 2 ∧ k = 0) := by
      fin_cases j <;> fin_cases k <;> simp_all
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h1
    · exact fun h => h1 (C.alternates_symm h)
  · have h :
        (j = 0 ∧ k = 1) ∨ (j = 1 ∧ k = 0) := by
      fin_cases j <;> fin_cases k <;> simp_all
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h2
    · exact fun h => h2 (C.alternates_symm h)

/-- The normalized overlap kernel can be chosen without losing any of the
residual noninterleaving information. In particular, after the arbitrary
bridge permutation used to expose an overlapping pair, every centered
intersection of the three finite kernels remains nonalternating. -/
theorem exists_small_noninterleaving_overlap_kernel
    (B : Fin 3 ↪ C.Bridge)
    (hAlt : ∀ i j, i ≠ j →
      C.Alternates (B i).attachments (B j).attachments)
    (hOverlap : ¬ ∀ i j, i ≠ j →
      Disjoint (B i).attachments (B j).attachments)
    (h0 : ¬ C.Alternates
      ((B 0).attachments ∩ (B 1).attachments)
      ((B 0).attachments ∩ (B 2).attachments))
    (h1 : ¬ C.Alternates
      ((B 1).attachments ∩ (B 0).attachments)
      ((B 1).attachments ∩ (B 2).attachments))
    (h2 : ¬ C.Alternates
      ((B 2).attachments ∩ (B 0).attachments)
      ((B 2).attachments ∩ (B 1).attachments)) :
    ∃ e : Equiv.Perm (Fin 3),
      ∃ z : Fin C.walk.length,
        ∃ s : Fin 3 → Finset V,
          C.vertexAt z ∈ s 0 ∧
          C.vertexAt z ∈ s 1 ∧
          (∀ i, (s i : Set V) ⊆ (B (e i)).attachments) ∧
          (∀ i, 2 ≤ (s i).card ∧ (s i).card ≤ 5) ∧
          (∀ i j, i ≠ j → C.Alternates (s i) (s j)) ∧
          ((s 0 : Set V) ∪ (s 1 : Set V) ∪
            (s 2 : Set V)).ncard ≤ 14 ∧
          ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
            ¬ C.Alternates
              ((s i : Set V) ∩ (s j : Set V))
              ((s i : Set V) ∩ (s k : Set V)) := by
  classical
  obtain ⟨e, z, s, hz0, hz1, hsub, hsize, hsAlt, hcard⟩ :=
    C.exists_small_normalized_overlap_kernel B hAlt hOverlap

  have hN :
      ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
        ¬ C.Alternates
          ((B i).attachments ∩ (B j).attachments)
          ((B i).attachments ∩ (B k).attachments) :=
    fun i j k hij hik hjk =>
      C.nonalternating_intersections_of_distinct
        B h0 h1 h2 i j k hij hik hjk

  refine ⟨e, z, s, hz0, hz1, hsub, hsize, hsAlt, hcard, ?_⟩
  intro i j k hij hik hjk

  have hN' :=
    hN (e i) (e j) (e k)
      (e.injective.ne hij)
      (e.injective.ne hik)
      (e.injective.ne hjk)

  exact C.nonalternates_intersections_mono
    (A := (B (e i)).attachments)
    (L := (B (e j)).attachments)
    (R := (B (e k)).attachments)
    (A' := (s i : Set V))
    (L' := (s j : Set V))
    (R' := (s k : Set V))
    (hsub i) (hsub j) (hsub k) hN'

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor

variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- Among three pairwise alternating sets, after relabeling the sets one can
choose an alternating endpoint pair from each of the first two sets such that
the third set alternates with both pairs. -/
theorem exists_permuted_sector_frame_of_pairwise_alternates
    (A : Fin 3 → Set V)
    (hAlt : ∀ i j, i ≠ j → C.Alternates (A i) (A j)) :
    ∃ e : Fin 3 ↪ Fin 3, ∃ x₀ y₀ x₁ y₁ : V,
      x₀ ∈ A (e 0) ∧ y₀ ∈ A (e 0) ∧ x₀ ≠ y₀ ∧
      x₁ ∈ A (e 1) ∧ y₁ ∈ A (e 1) ∧ x₁ ≠ y₁ ∧
      C.Alternates {x₀, y₀} {x₁, y₁} ∧
      C.Alternates (A (e 2)) {x₀, y₀} ∧
      C.Alternates (A (e 2)) {x₁, y₁} := by
  classical

  obtain ⟨i, j, hij, hi₁, hj₁, hL⟩ :=
    C.exists_pair_subset_alternates (hAlt 0 1 (by decide))
  obtain ⟨k, l, hkl, hk₂, hl₂, hR⟩ :=
    C.exists_pair_subset_alternates (hAlt 0 2 (by decide))

  let L : Set V := {C.vertexAt i, C.vertexAt j}
  let R : Set V := {C.vertexAt k, C.vertexAt l}

  have hL' : C.Alternates (A 0) L := by simpa [L] using hL
  have hR' : C.Alternates (A 0) R := by simpa [R] using hR
  have hLsub : L ⊆ A 1 := by
    simpa [L] using
      (Set.pair_subset hi₁ hj₁ :
        ({C.vertexAt i, C.vertexAt j} : Set V) ⊆ A 1)
  have hRsub : R ⊆ A 2 := by
    simpa [R] using
      (Set.pair_subset hk₂ hl₂ :
        ({C.vertexAt k, C.vertexAt l} : Set V) ⊆ A 2)

  /- If the two first witness pairs already cross, they form the frame and
  `A 0` is the third set. -/
  by_cases hLR : C.Alternates L R
  · let e : Fin 3 ↪ Fin 3 := ⟨![1, 2, 0], by decide⟩
    refine ⟨e, C.vertexAt i, C.vertexAt j,
      C.vertexAt k, C.vertexAt l, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [e] using hi₁
    · simpa [e] using hj₁
    · exact C.vertexAt.injective.ne hij.ne
    · simpa [e] using hk₂
    · simpa [e] using hl₂
    · exact C.vertexAt.injective.ne hkl.ne
    · simpa [L, R] using hLR
    · simpa [e, L] using hL'
    · simpa [e, R] using hR'

  /- Otherwise choose a pair in `A 0` crossing both witness pairs. -/
  obtain ⟨x₀, y₀, hx₀, hy₀, hxy₀, hPL, hPR⟩ :=
    C.exists_pair_alternating_both
      (A := A 0) (L := L) (R := R) hL' hR' hLR

  have hA₁P : C.Alternates (A 1) {x₀, y₀} := by
    apply C.alternates_symm
    exact C.alternates_mono Set.Subset.rfl hLsub hPL

  have hA₂P : C.Alternates (A 2) {x₀, y₀} := by
    apply C.alternates_symm
    exact C.alternates_mono Set.Subset.rfl hRsub hPR

  /- Choose a witness pair in `A 2` for the remaining relation `A 1 -- A 2`. -/
  obtain ⟨m, n, hmn, hm₂, hn₂, hQ⟩ :=
    C.exists_pair_subset_alternates (hAlt 1 2 (by decide))

  let Q : Set V := {C.vertexAt m, C.vertexAt n}
  have hQ' : C.Alternates (A 1) Q := by simpa [Q] using hQ
  have hQsub : Q ⊆ A 2 := by
    simpa [Q] using
      (Set.pair_subset hm₂ hn₂ :
        ({C.vertexAt m, C.vertexAt n} : Set V) ⊆ A 2)

  /- If `P` and `Q` cross, use them as the frame and `A 1` as the third set. -/
  by_cases hPQ : C.Alternates {x₀, y₀} Q
  · let e : Fin 3 ↪ Fin 3 := ⟨![0, 2, 1], by decide⟩
    refine ⟨e, x₀, y₀, C.vertexAt m, C.vertexAt n,
      ?_, ?_, hxy₀, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [e] using hx₀
    · simpa [e] using hy₀
    · simpa [e] using hm₂
    · simpa [e] using hn₂
    · exact C.vertexAt.injective.ne hmn.ne
    · simpa [Q] using hPQ
    · simpa [e] using hA₁P
    · simpa [e, Q] using hQ'

  /- In the final case `A 1` contains a pair crossing both `P` and `Q`.
  Then `A 2` alternates with that new pair because it contains `Q`. -/
  obtain ⟨x₁, y₁, hx₁, hy₁, hxy₁, h1P, h1Q⟩ :=
    C.exists_pair_alternating_both
      (A := A 1) (L := {x₀, y₀}) (R := Q)
      hA₁P hQ' hPQ

  have hA₂P₁ : C.Alternates (A 2) {x₁, y₁} := by
    apply C.alternates_symm
    exact C.alternates_mono Set.Subset.rfl hQsub h1Q

  let e : Fin 3 ↪ Fin 3 := ⟨![0, 1, 2], by decide⟩
  refine ⟨e, x₀, y₀, x₁, y₁,
    ?_, ?_, hxy₀, ?_, ?_, hxy₁, ?_, ?_, ?_⟩
  · simpa [e] using hx₀
  · simpa [e] using hy₀
  · simpa [e] using hx₁
  · simpa [e] using hy₁
  · exact C.alternates_symm h1P
  · simpa [e] using hA₂P
  · simpa [e] using hA₂P₁

/-- The preceding frame can be oriented by four increasing cycle positions.
Thus, after relabeling the three sets, the first two sets occupy opposite
vertices of an ordered alternating frame and the third set alternates with
both opposite pairs. -/
theorem exists_ordered_sector_frame_of_pairwise_alternates
    (A : Fin 3 → Set V)
    (hAlt : ∀ i j, i ≠ j → C.Alternates (A i) (A j)) :
    ∃ e : Fin 3 ↪ Fin 3,
      ∃ i j k l : Fin C.walk.length,
        i < j ∧ j < k ∧ k < l ∧
        C.vertexAt i ∈ A (e 0) ∧
        C.vertexAt k ∈ A (e 0) ∧
        C.vertexAt j ∈ A (e 1) ∧
        C.vertexAt l ∈ A (e 1) ∧
        C.Alternates (A (e 2))
          {C.vertexAt i, C.vertexAt k} ∧
        C.Alternates (A (e 2))
          {C.vertexAt j, C.vertexAt l} := by
  classical

  obtain ⟨e, x₀, y₀, x₁, y₁,
    hx₀, hy₀, hxy₀, hx₁, hy₁, hxy₁,
    h01, h20, h21⟩ :=
    C.exists_permuted_sector_frame_of_pairwise_alternates A hAlt

  have pair_eq {a b x y : V}
      (hab : a ≠ b)
      (hx : x ∈ ({a, b} : Set V))
      (hy : y ∈ ({a, b} : Set V))
      (hxy : x ≠ y) :
      ({x, y} : Set V) = {a, b} := by
    have hx' : x = a ∨ x = b := by simpa using hx
    have hy' : y = a ∨ y = b := by simpa using hy
    rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
    · exact (hxy rfl).elim
    · rfl
    · exact Set.pair_comm _ _
    · exact (hxy rfl).elim

  have hP₀ :
      ({x₀, y₀} : Set V) ⊆ A (e 0) :=
    Set.pair_subset hx₀ hy₀
  have hP₁ :
      ({x₁, y₁} : Set V) ⊆ A (e 1) :=
    Set.pair_subset hx₁ hy₁

  obtain ⟨i, j, k, l, hij, hjk, hkl, h | h⟩ := h01
  · have hik : i < k := lt_trans hij hjk
    have hjl : j < l := lt_trans hjk hkl
    have hIK : C.vertexAt i ≠ C.vertexAt k :=
      C.vertexAt.injective.ne hik.ne
    have hJL : C.vertexAt j ≠ C.vertexAt l :=
      C.vertexAt.injective.ne hjl.ne

    have hEq₀ :
        ({C.vertexAt i, C.vertexAt k} : Set V) = {x₀, y₀} :=
      pair_eq hxy₀ h.1 h.2.2.1 hIK
    have hEq₁ :
        ({C.vertexAt j, C.vertexAt l} : Set V) = {x₁, y₁} :=
      pair_eq hxy₁ h.2.1 h.2.2.2 hJL

    refine ⟨e, i, j, k, l, hij, hjk, hkl,
      hP₀ h.1, hP₀ h.2.2.1, hP₁ h.2.1, hP₁ h.2.2.2, ?_, ?_⟩
    · rw [hEq₀]
      exact h20
    · rw [hEq₁]
      exact h21

  · have hik : i < k := lt_trans hij hjk
    have hjl : j < l := lt_trans hjk hkl
    have hIK : C.vertexAt i ≠ C.vertexAt k :=
      C.vertexAt.injective.ne hik.ne
    have hJL : C.vertexAt j ≠ C.vertexAt l :=
      C.vertexAt.injective.ne hjl.ne

    have hEq₁ :
        ({C.vertexAt i, C.vertexAt k} : Set V) = {x₁, y₁} :=
      pair_eq hxy₁ h.1 h.2.2.1 hIK
    have hEq₀ :
        ({C.vertexAt j, C.vertexAt l} : Set V) = {x₀, y₀} :=
      pair_eq hxy₀ h.2.1 h.2.2.2 hJL

    let τ : Fin 3 ↪ Fin 3 := ⟨![1, 0, 2], by decide⟩
    let E : Fin 3 ↪ Fin 3 := τ.trans e

    refine ⟨E, i, j, k, l, hij, hjk, hkl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [E, τ] using hP₁ h.1
    · simpa [E, τ] using hP₁ h.2.2.1
    · simpa [E, τ] using hP₀ h.2.1
    · simpa [E, τ] using hP₀ h.2.2.2
    · have ht : C.Alternates (A (e 2))
          {C.vertexAt i, C.vertexAt k} := by
        rw [hEq₁]
        exact h21
      simpa [E, τ] using ht
    · have ht : C.Alternates (A (e 2))
          {C.vertexAt j, C.vertexAt l} := by
        rw [hEq₀]
        exact h20
      simpa [E, τ] using ht

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor

variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- In the residual overlapping all-alternating triangle, every configuration
already gives `K₃,₃` except for the four genuine six-point tripod sectors. -/
theorem hasTopologicalMinor_K33_or_six_point_sector_of_noninterleaving_overlap
    (B : Fin 3 ↪ C.Bridge)
    (hAlt : ∀ i j, i ≠ j →
      C.Alternates (B i).attachments (B j).attachments)
    (hOverlap : ¬ ∀ i j, i ≠ j →
      Disjoint (B i).attachments (B j).attachments)
    (h0 : ¬ C.Alternates
      ((B 0).attachments ∩ (B 1).attachments)
      ((B 0).attachments ∩ (B 2).attachments))
    (h1 : ¬ C.Alternates
      ((B 1).attachments ∩ (B 0).attachments)
      ((B 1).attachments ∩ (B 2).attachments))
    (h2 : ¬ C.Alternates
      ((B 2).attachments ∩ (B 0).attachments)
      ((B 2).attachments ∩ (B 1).attachments)) :
    HasTopologicalMinor G K33 ∨
      ∃ D : Fin 3 ↪ C.Bridge,
        ∃ i j k l : Fin C.walk.length,
          i < j ∧ j < k ∧ k < l ∧
          C.vertexAt i ∈ (D 0).attachments ∧
          C.vertexAt k ∈ (D 0).attachments ∧
          C.vertexAt j ∈ (D 1).attachments ∧
          C.vertexAt l ∈ (D 1).attachments ∧
          ((∃ r s : Fin C.walk.length,
              C.vertexAt i ∈ (D 2).attachments ∧
              C.vertexAt r ∈ (D 2).attachments ∧
              j < r ∧ r < k ∧
              C.vertexAt s ∈ (D 2).attachments ∧
              k < s ∧ s < l) ∨
           (∃ r s : Fin C.walk.length,
              C.vertexAt j ∈ (D 2).attachments ∧
              C.vertexAt r ∈ (D 2).attachments ∧
              k < r ∧ r < l ∧
              C.vertexAt s ∈ (D 2).attachments ∧
              (s < i ∨ l < s)) ∨
           (∃ r s : Fin C.walk.length,
              C.vertexAt k ∈ (D 2).attachments ∧
              C.vertexAt r ∈ (D 2).attachments ∧
              (r < i ∨ l < r) ∧
              C.vertexAt s ∈ (D 2).attachments ∧
              i < s ∧ s < j) ∨
           ∃ r s : Fin C.walk.length,
              C.vertexAt l ∈ (D 2).attachments ∧
              C.vertexAt r ∈ (D 2).attachments ∧
              i < r ∧ r < j ∧
              C.vertexAt s ∈ (D 2).attachments ∧
              j < s ∧ s < k) := by
  classical
  obtain ⟨ρ, z, s, hz0, hz1, hsub, hsize, hsAlt, hcard, hN⟩ :=
    C.exists_small_noninterleaving_overlap_kernel
      B hAlt hOverlap h0 h1 h2

  obtain ⟨τ, i, j, k, l, hij, hjk, hkl,
    hi0, hk0, hj1, hl1, h20, h21⟩ :=
    C.exists_ordered_sector_frame_of_pairwise_alternates
      (fun t => (s t : Set V))
      (by intro a b hab; simpa using hsAlt a b hab)

  let D₀ : Fin 3 ↪ C.Bridge := ρ.toEmbedding.trans B
  let D : Fin 3 ↪ C.Bridge := τ.trans D₀

  have hsubD (t : Fin 3) :
      (s (τ t) : Set V) ⊆ (D t).attachments := by
    intro x hx
    change x ∈ (B (ρ (τ t))).attachments
    exact hsub (τ t) hx

  have hiD := hsubD 0 hi0
  have hkD := hsubD 0 hk0
  have hjD := hsubD 1 hj1
  have hlD := hsubD 1 hl1

  have hN2 :
      ¬ C.Alternates
        ((s (τ 2) : Set V) ∩ (s (τ 0) : Set V))
        ((s (τ 2) : Set V) ∩ (s (τ 1) : Set V)) :=
    hN (τ 2) (τ 0) (τ 1)
      (τ.injective.ne (by decide))
      (τ.injective.ne (by decide))
      (τ.injective.ne (by decide))

  have hfour :
      ¬ (C.vertexAt i ∈ s (τ 2) ∧
         C.vertexAt j ∈ s (τ 2) ∧
         C.vertexAt k ∈ s (τ 2) ∧
         C.vertexAt l ∈ s (τ 2)) :=
    C.not_all_frame_vertices_of_noninterleaving
      (A := (s (τ 2) : Set V))
      (L := (s (τ 0) : Set V))
      (R := (s (τ 1) : Set V))
      hij hjk hkl hi0 hk0 hj1 hl1 hN2

  rcases C.alternating_frame_sector_classification
      (A := (s (τ 2) : Set V))
      hij hjk hkl h20 h21 hfour with hpair | hsector

  /- A third pair crossing both frame pairs gives three pairwise
  alternating bridge routes immediately. -/
  · obtain ⟨a, b, ha, hb, hA0, hA1⟩ := hpair
    let x : Fin 3 → V :=
      ![C.vertexAt i, C.vertexAt j, C.vertexAt a]
    let y : Fin 3 → V :=
      ![C.vertexAt k, C.vertexAt l, C.vertexAt b]

    have hik : i < k := lt_trans hij hjk
    have hjl : j < l := lt_trans hjk hkl
    have h01 :
        C.Alternates
          {C.vertexAt i, C.vertexAt k}
          {C.vertexAt j, C.vertexAt l} :=
      (C.alternates_pairs_iff i k j l hik hjl).2
        (Or.inl ⟨hij, hjk, hkl⟩)

    apply Or.inl
    apply C.hasTopologicalMinor_K33_of_pairwise_alternating_pairs D x y

    · intro t
      fin_cases t
      · exact hiD
      · exact hjD
      · exact hsubD 2 ha

    · intro t
      fin_cases t
      · exact hkD
      · exact hlD
      · exact hsubD 2 hb

    · intro p q hpq
      fin_cases p <;> fin_cases q
      · exact (hpq rfl).elim
      · simpa [x, y] using h01
      · simpa [x, y] using C.alternates_symm hA0
      · simpa [x, y] using C.alternates_symm h01
      · exact (hpq rfl).elim
      · simpa [x, y] using C.alternates_symm hA1
      · simpa [x, y] using hA0
      · simpa [x, y] using hA1
      · exact (hpq rfl).elim

  rcases hsector with
      h5₀ | h5₁ | h5₂ | h5₃ | h6₀ | h6₁ | h6₂ | h6₃

  /- All four five-point sectors are already closed. -/
  · obtain ⟨r, hr, hrange, hj2, hk2⟩ := h5₀
    exact Or.inl
      (C.hasTopologicalMinor_K33_of_wrap_five_point_sector
        D hij hjk hkl hiD hkD hjD hlD
        (hsubD 2 hr) (hsubD 2 hj2) (hsubD 2 hk2) hrange)

  · obtain ⟨r, hr, hir, hrj, hk2, hl2⟩ := h5₁
    apply Or.inl
    apply C.hasTopologicalMinor_K33_of_remaining_five_point_sectors
      D hij hjk hkl hiD hkD hjD hlD
    exact Or.inl
      ⟨r, hsubD 2 hr, hir, hrj, hsubD 2 hk2, hsubD 2 hl2⟩

  · obtain ⟨r, hr, hjr, hrk, hl2, hi2⟩ := h5₂
    apply Or.inl
    apply C.hasTopologicalMinor_K33_of_remaining_five_point_sectors
      D hij hjk hkl hiD hkD hjD hlD
    exact Or.inr (Or.inl
      ⟨r, hsubD 2 hr, hjr, hrk, hsubD 2 hl2, hsubD 2 hi2⟩)

  · obtain ⟨r, hr, hkr, hrl, hi2, hj2⟩ := h5₃
    apply Or.inl
    apply C.hasTopologicalMinor_K33_of_remaining_five_point_sectors
      D hij hjk hkl hiD hkD hjD hlD
    exact Or.inr (Or.inr
      ⟨r, hsubD 2 hr, hkr, hrl, hsubD 2 hi2, hsubD 2 hj2⟩)

  /- Only the four six-point sectors remain. -/
  · obtain ⟨r, t, hi2, hr2, hjr, hrk, ht2, hkt, htl⟩ := h6₀
    exact Or.inr
      ⟨D, i, j, k, l, hij, hjk, hkl, hiD, hkD, hjD, hlD,
        Or.inl
          ⟨r, t, hsubD 2 hi2, hsubD 2 hr2,
            hjr, hrk, hsubD 2 ht2, hkt, htl⟩⟩

  · obtain ⟨r, t, hj2, hr2, hkr, hrl, ht2, ht⟩ := h6₁
    exact Or.inr
      ⟨D, i, j, k, l, hij, hjk, hkl, hiD, hkD, hjD, hlD,
        Or.inr (Or.inl
          ⟨r, t, hsubD 2 hj2, hsubD 2 hr2,
            hkr, hrl, hsubD 2 ht2, ht⟩)⟩

  · obtain ⟨r, t, hk2, hr2, hrange, ht2, hit, htj⟩ := h6₂
    exact Or.inr
      ⟨D, i, j, k, l, hij, hjk, hkl, hiD, hkD, hjD, hlD,
        Or.inr (Or.inr (Or.inl
          ⟨r, t, hsubD 2 hk2, hsubD 2 hr2,
            hrange, hsubD 2 ht2, hit, htj⟩))⟩

  · obtain ⟨r, t, hl2, hr2, hir, hrj, ht2, hjt, htk⟩ := h6₃
    exact Or.inr
      ⟨D, i, j, k, l, hij, hjk, hkl, hiD, hkD, hjD, hlD,
        Or.inr (Or.inr (Or.inr
          ⟨r, t, hsubD 2 hl2, hsubD 2 hr2,
            hir, hrj, hsubD 2 ht2, hjt, htk⟩))⟩

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor

variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- Six ordered vertices with a tripod at 0,2,4 and routes 0--3, 1--5
contain a subdivision of `K₃,₃`. -/
theorem hasTopologicalMinor_K33_of_six_point_tripod_024
    (f : Fin 6 ↪o Fin C.walk.length) (B : Fin 3 ↪ C.Bridge)
    (hT : ∀ j : Fin 3,
      C.vertexAt (f (![0, 2, 4] j)) ∈ (B 0).attachments)
    (h03 : C.vertexAt (f 0) ∈ (B 1).attachments ∧
      C.vertexAt (f 3) ∈ (B 1).attachments)
    (h15 : C.vertexAt (f 1) ∈ (B 2).attachments ∧
      C.vertexAt (f 5) ∈ (B 2).attachments) :
    HasTopologicalMinor G K33 := by
  classical
  let a : Fin 6 ↪ V := f.toEmbedding.trans C.vertexAt
  let R : Fin 3 ↪ Fin 6 := ⟨![0, 2, 4], by decide⟩
  let L : Fin 2 ↪ Fin 6 := ⟨![3, 5], by decide⟩
  have ha (i : Fin 6) : a i ∈ C.vertices := C.vertexAt_mem (f i)
  have hne (i j : Fin 6) (h : i ≠ j) : a i ≠ a j := a.injective.ne h

  obtain ⟨T⟩ := (B 0).exists_tripod (R.trans a) hT
  let P := (B 1).route h03.1 h03.2 (hne 0 3 (by decide))
  let Q := (B 2).route h15.1 h15.2 (hne 1 5 (by decide))
  let A12 := C.forwardArc (f 1) (f 2) (f.monotone (by decide))
  let A23 := C.forwardArc (f 2) (f 3) (f.monotone (by decide))
  let A34 := C.forwardArc (f 3) (f 4) (f.monotone (by decide))
  let A45 := C.forwardArc (f 4) (f 5) (f.monotone (by decide))
  let A50 := C.wrapArc (f 5) (f 0)

  /- Q⁻¹ and the arc 1--2 meet only at position 1. -/
  have hQAmeet {x : V}
      (hxQ : x ∈ Q.walk.reverse.support) (hxA : x ∈ A12.support) :
      x = a 1 := by
    have hxQ' : x ∈ Q.walk.support := by
      simpa only [Walk.support_reverse, List.mem_reverse] using hxQ
    have hxC : x ∈ C.vertices := by
      obtain ⟨t, _, _, ht⟩ := C.mem_forwardArc_support _ hxA
      exact ht ▸ C.vertexAt_mem t
    rcases (Q.on_cycle_iff_endpoint hxQ').mp hxC with h | h
    · exact h
    · subst x
      obtain ⟨t, _, ht2, ht⟩ := C.mem_forwardArc_support _ hxA
      have ht5 : t = f 5 := by
        apply C.vertexAt.injective
        simpa [a] using ht
      subst t
      exact (not_le_of_gt
        (f.strictMono (show (2 : Fin 6) < 5 by decide)) ht2).elim

  have hQA : (Q.walk.reverse.append A12).IsPath := by
    apply Q.isPath.reverse.append_of_common_eq
      (C.forwardArc_isPath (f 1) (f 2) (f.monotone (by decide)))
    intro x hxQ hxA
    exact hQAmeet hxQ hxA

  /- Five cycle gaps, the two route interiors, and the join a₁ are
  pairwise separated regions. -/
  let g : Fin 5 ↪ Fin 6 := ⟨![1, 2, 3, 4, 5], by decide⟩
  let region (t : Fin 8) (x : V) : Prop :=
    if ht : t.val < 5 then
      ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧ C.vertexAt k = x
    else if t.val = 5 then x ∈ (B 1).interior
    else if t.val = 6 then x ∈ (B 2).interior
    else x = a 1

  have gap_on_cycle {s : Fin 6} {x : V}
      (hx : ∃ k, C.Gap f s k ∧ C.vertexAt k = x) :
      x ∈ C.vertices := by
    obtain ⟨k, _, rfl⟩ := hx
    exact C.vertexAt_mem k

  have gap_avoids {s : Fin 6} {x : V}
      (hx : ∃ k, C.Gap f s k ∧ C.vertexAt k = x)
      (j : Fin 6) : x ≠ a j := by
    rintro rfl
    obtain ⟨k, hk, he⟩ := hx
    apply C.gap_avoids_marked f s j hk
    apply C.vertexAt.injective
    simpa [a] using he

  have h12B : B 1 ≠ B 2 :=
    fun h => (show (1 : Fin 3) ≠ 2 by decide) (B.injective h)
  have h10B : B 1 ≠ B 0 :=
    fun h => (show (1 : Fin 3) ≠ 0 by decide) (B.injective h)
  have h20B : B 2 ≠ B 0 :=
    fun h => (show (2 : Fin 3) ≠ 0 by decide) (B.injective h)

  have hdisj {t u : Fin 8} (htu : t ≠ u) {x : V}
      (htx : region t x) (hux : region u x) : False := by
    by_cases ht : t.val < 5
    · have htx' :
          ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧ C.vertexAt k = x := by
        simpa [region, ht] using htx
      by_cases hu : u.val < 5
      · have hux' :
            ∃ k, C.Gap f (g ⟨u.val, hu⟩) k ∧ C.vertexAt k = x := by
          simpa [region, hu] using hux
        obtain ⟨k, hk, hkx⟩ := htx'
        obtain ⟨l, hl, hlx⟩ := hux'
        have hkl : k = l := C.vertexAt.injective (hkx.trans hlx.symm)
        subst l
        have hgu : g ⟨t.val, ht⟩ ≠ g ⟨u.val, hu⟩ := by
          intro he
          have hv : t.val = u.val := by
            simpa using congrArg Fin.val (g.injective he)
          exact htu (Fin.ext hv)
        exact C.gap_disjoint f hgu hk hl
      · by_cases hu5 : u.val = 5
        · have huI : x ∈ (B 1).interior := by
            simpa [region, hu, hu5] using hux
          exact (B 1).interior_not_on_cycle huI (gap_on_cycle htx')
        · by_cases hu6 : u.val = 6
          · have huI : x ∈ (B 2).interior := by
              simpa [region, hu, hu5, hu6] using hux
            exact (B 2).interior_not_on_cycle huI (gap_on_cycle htx')
          · have hux' : x = a 1 := by
              simpa [region, hu, hu5, hu6] using hux
            exact (gap_avoids htx' 1) hux'
    · by_cases hu : u.val < 5
      · have hux' :
            ∃ k, C.Gap f (g ⟨u.val, hu⟩) k ∧ C.vertexAt k = x := by
          simpa [region, hu] using hux
        by_cases ht5 : t.val = 5
        · have htI : x ∈ (B 1).interior := by
            simpa [region, ht, ht5] using htx
          exact (B 1).interior_not_on_cycle htI (gap_on_cycle hux')
        · by_cases ht6 : t.val = 6
          · have htI : x ∈ (B 2).interior := by
              simpa [region, ht, ht5, ht6] using htx
            exact (B 2).interior_not_on_cycle htI (gap_on_cycle hux')
          · have htx' : x = a 1 := by
              simpa [region, ht, ht5, ht6] using htx
            exact (gap_avoids hux' 1) htx'
      · by_cases ht5 : t.val = 5
        · have htI : x ∈ (B 1).interior := by
            simpa [region, ht, ht5] using htx
          by_cases hu5 : u.val = 5
          · exact htu (Fin.ext (ht5.trans hu5.symm))
          · by_cases hu6 : u.val = 6
            · have huI : x ∈ (B 2).interior := by
                simpa [region, hu, hu5, hu6] using hux
              exact Set.disjoint_left.mp
                (Bridge.interiors_disjoint h12B) htI huI
            · have hux' : x = a 1 := by
                simpa [region, hu, hu5, hu6] using hux
              exact (B 1).interior_not_on_cycle htI
                (hux'.symm ▸ ha 1)
        · by_cases ht6 : t.val = 6
          · have htI : x ∈ (B 2).interior := by
              simpa [region, ht, ht5, ht6] using htx
            by_cases hu5 : u.val = 5
            · have huI : x ∈ (B 1).interior := by
                simpa [region, hu, hu5] using hux
              exact Set.disjoint_left.mp
                (Bridge.interiors_disjoint h12B).symm htI huI
            · by_cases hu6 : u.val = 6
              · exact htu (Fin.ext (ht6.trans hu6.symm))
              · have hux' : x = a 1 := by
                  simpa [region, hu, hu5, hu6] using hux
                exact (B 2).interior_not_on_cycle htI
                  (hux'.symm ▸ ha 1)
          · have htx' : x = a 1 := by
              simpa [region, ht, ht5, ht6] using htx
            by_cases hu5 : u.val = 5
            · have huI : x ∈ (B 1).interior := by
                simpa [region, hu, hu5] using hux
              exact (B 1).interior_not_on_cycle huI
                (htx'.symm ▸ ha 1)
            · by_cases hu6 : u.val = 6
              · have huI : x ∈ (B 2).interior := by
                  simpa [region, hu, hu5, hu6] using hux
                exact (B 2).interior_not_on_cycle huI
                  (htx'.symm ▸ ha 1)
              · have ht7 : t.val = 7 := by
                  have := t.isLt
                  omega
                have hu7 : u.val = 7 := by
                  have := u.isLt
                  omega
                exact htu (Fin.ext (ht7.trans hu7.symm))

  have hout (t : Fin 8) {x : V} (hx : region t x) :
      x ∉ (B 0).interior := by
    intro hx0
    by_cases ht : t.val < 5
    · have hx' :
          ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧ C.vertexAt k = x := by
        simpa [region, ht] using hx
      exact (B 0).interior_not_on_cycle hx0 (gap_on_cycle hx')
    · by_cases ht5 : t.val = 5
      · have hx1 : x ∈ (B 1).interior := by
          simpa [region, ht, ht5] using hx
        exact Set.disjoint_left.mp
          (Bridge.interiors_disjoint h10B) hx1 hx0
      · by_cases ht6 : t.val = 6
        · have hx2 : x ∈ (B 2).interior := by
            simpa [region, ht, ht5, ht6] using hx
          exact Set.disjoint_left.mp
            (Bridge.interiors_disjoint h20B) hx2 hx0
        · have he : x = a 1 := by
            simpa [region, ht, ht5, ht6] using hx
          exact (B 0).interior_not_on_cycle hx0 (he.symm ▸ ha 1)

  /- The two cycle branch vertices are a₃ and a₅; the right side is
  the tripod leaves a₀,a₂,a₄. -/
  let q : ∀ i : Fin 2, ∀ j : Fin 3,
      G.Walk (a (L i)) (a (R j)) :=
    Fin.cases
      (Fin.cases P.walk.reverse
        (Fin.cases A23.reverse
          (Fin.cases A34 (fun j => j.elim0))))
      (Fin.cases
        (Fin.cases A50
          (Fin.cases (Q.walk.reverse.append A12)
            (Fin.cases A45.reverse (fun j => j.elim0))))
        (fun i => i.elim0))

  let labels : Fin 2 → Fin 3 → Finset (Fin 8) :=
    ![![{5}, {1}, {2}], ![{4}, {0, 6, 7}, {3}]]

  have hlabels : ∀ i j k l, (i, j) ≠ (k, l) →
      Disjoint (labels i j) (labels k l) := by decide

  have hq (i : Fin 2) (j : Fin 3) : (q i j).IsPath := by
    fin_cases i <;> fin_cases j
    · exact P.isPath.reverse
    · exact (C.forwardArc_isPath (f 2) (f 3)
        (f.monotone (by decide))).reverse
    · exact C.forwardArc_isPath (f 3) (f 4)
        (f.monotone (by decide))
    · exact C.wrapArc_isPath
        (f.strictMono (show (0 : Fin 6) < 5 by decide))
    · exact hQA
    · exact (C.forwardArc_isPath (f 4) (f 5)
        (f.monotone (by decide))).reverse

  have hloc (i : Fin 2) (j : Fin 3) {x : V}
      (hx : x ∈ internalVertexSet (q i j)) :
      ∃ t ∈ labels i j, region t x := by
    fin_cases i <;> fin_cases j
    · change x ∈ internalVertexSet P.walk.reverse at hx
      rw [internalVertexSet_reverse] at hx
      refine ⟨5, by simp [labels], ?_⟩
      simpa [region] using P.internal_mem x hx.1 hx.2.1 hx.2.2
    · change x ∈ internalVertexSet A23.reverse at hx
      rw [internalVertexSet_reverse] at hx
      obtain ⟨k, h2k, hk3, hk⟩ := C.internal_forwardArc _ hx
      refine ⟨1, by simp [labels], ?_⟩
      simpa [region, g, Gap] using
        (show ∃ t, C.Gap f 2 t ∧ C.vertexAt t = x from
          ⟨k, ⟨h2k, hk3⟩, hk⟩)
    · change x ∈ internalVertexSet A34 at hx
      obtain ⟨k, h3k, hk4, hk⟩ := C.internal_forwardArc _ hx
      refine ⟨2, by simp [labels], ?_⟩
      simpa [region, g, Gap] using
        (show ∃ t, C.Gap f 3 t ∧ C.vertexAt t = x from
          ⟨k, ⟨h3k, hk4⟩, hk⟩)
    · change x ∈ internalVertexSet A50 at hx
      obtain ⟨k, hk, he⟩ := C.internal_wrapArc hx
      refine ⟨4, by simp [labels], ?_⟩
      simpa [region, g, Gap] using
        (show ∃ t, C.Gap f 5 t ∧ C.vertexAt t = x from
          ⟨k, hk, he⟩)
    · change x ∈ internalVertexSet (Q.walk.reverse.append A12) at hx
      rcases (Walk.mem_support_append_iff _ _).mp hx.1 with hxQ | hxA
      · have hxQ' : x ∈ Q.walk.support := by
          simpa only [Walk.support_reverse, List.mem_reverse] using hxQ
        by_cases hx1 : x = a 1
        · exact ⟨7, by simp [labels], by simpa [region] using hx1⟩
        by_cases hx5 : x = a 5
        · exact (hx.2.1 hx5).elim
        refine ⟨6, by simp [labels], ?_⟩
        simpa [region] using Q.internal_mem x hxQ' hx1 hx5
      · by_cases hx1 : x = a 1
        · exact ⟨7, by simp [labels], by simpa [region] using hx1⟩
        by_cases hx2 : x = a 2
        · exact (hx.2.2 hx2).elim
        have hxA' : x ∈ internalVertexSet A12 := ⟨hxA, hx1, hx2⟩
        obtain ⟨k, h1k, hk2, hk⟩ := C.internal_forwardArc _ hxA'
        refine ⟨0, by simp [labels], ?_⟩
        simpa [region, g, Gap] using
          (show ∃ t, C.Gap f 1 t ∧ C.vertexAt t = x from
            ⟨k, ⟨h1k, hk2⟩, hk⟩)
    · change x ∈ internalVertexSet A45.reverse at hx
      rw [internalVertexSet_reverse] at hx
      obtain ⟨k, h4k, hk5, hk⟩ := C.internal_forwardArc _ hx
      refine ⟨3, by simp [labels], ?_⟩
      simpa [region, g, Gap] using
        (show ∃ t, C.Gap f 4 t ∧ C.vertexAt t = x from
          ⟨k, ⟨h4k, hk5⟩, hk⟩)

  have hmark (t : Fin 8) {x : V} (hx : region t x)
      (j : Fin 6) (hj : j ≠ 1) : x ≠ a j := by
    intro he
    subst x
    by_cases ht : t.val < 5
    · have hx' :
          ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧ C.vertexAt k = a j := by
        simpa [region, ht] using hx
      exact gap_avoids hx' j rfl
    · by_cases ht5 : t.val = 5
      · have hx1 : a j ∈ (B 1).interior := by
          simpa [region, ht, ht5] using hx
        exact (B 1).interior_not_on_cycle hx1 (ha j)
      · by_cases ht6 : t.val = 6
        · have hx2 : a j ∈ (B 2).interior := by
            simpa [region, ht, ht5, ht6] using hx
          exact (B 2).interior_not_on_cycle hx2 (ha j)
        · have he : a j = a 1 := by
            simpa [region, ht, ht5, ht6] using hx
          exact hj (a.injective he)

  have hcenterRegion (t : Fin 8) {x : V} (hx : region t x) :
      x ≠ T.center := by
    intro he
    subst x
    by_cases ht : t.val < 5
    · have hx' :
          ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧
            C.vertexAt k = T.center := by
        simpa [region, ht] using hx
      exact T.center_not_on_cycle (gap_on_cycle hx')
    · by_cases ht5 : t.val = 5
      · have hx1 : T.center ∈ (B 1).interior := by
          simpa [region, ht, ht5] using hx
        exact Set.disjoint_left.mp
          (Bridge.interiors_disjoint h10B) hx1 T.center_mem
      · by_cases ht6 : t.val = 6
        · have hx2 : T.center ∈ (B 2).interior := by
            simpa [region, ht, ht5, ht6] using hx
          exact Set.disjoint_left.mp
            (Bridge.interiors_disjoint h20B) hx2 T.center_mem
        · have he : T.center = a 1 := by
            simpa [region, ht, ht5, ht6] using hx
          exact T.center_not_on_cycle (he ▸ ha 1)

  have hc (i : Fin 6) : T.center ≠ a i := by
    intro h
    exact T.center_not_on_cycle (h.symm ▸ ha i)

  have h3R (j : Fin 3) : (3 : Fin 6) ≠ R j := by
    fin_cases j <;> decide
  have h5R (j : Fin 3) : (5 : Fin 6) ≠ R j := by
    fin_cases j <;> decide

  let b : Fin 3 ⊕ Fin 3 ↪ V :=
    { toFun := Sum.elim
        (Fin.cases T.center (Fin.cases (a 3) (fun _ => a 5)))
        (fun j => a (R j))
      inj' := by
        rintro (i | i) (j | j) h
        · fin_cases i <;> fin_cases j
          · rfl
          · change T.center = a 3 at h
            exact (hc 3 h).elim
          · change T.center = a 5 at h
            exact (hc 5 h).elim
          · change a 3 = T.center at h
            exact (hc 3 h.symm).elim
          · rfl
          · change a 3 = a 5 at h
            exact (hne 3 5 (by decide) h).elim
          · change a 5 = T.center at h
            exact (hc 5 h.symm).elim
          · change a 5 = a 3 at h
            exact (hne 5 3 (by decide) h).elim
          · rfl
        · fin_cases i
          · change T.center = a (R j) at h
            exact (hc (R j) h).elim
          · change a 3 = a (R j) at h
            exact (hne 3 (R j) (h3R j) h).elim
          · change a 5 = a (R j) at h
            exact (hne 5 (R j) (h5R j) h).elim
        · fin_cases j
          · change a (R i) = T.center at h
            exact (hc (R i) h.symm).elim
          · change a (R i) = a 3 at h
            exact (hne 3 (R i) (h3R i) h.symm).elim
          · change a (R i) = a 5 at h
            exact (hne 5 (R i) (h5R i) h.symm).elim
        · change a (R i) = a (R j) at h
          have hij : i = j := R.injective (a.injective h)
          subst j
          rfl }

  have hav (t : Fin 8) {x : V} (hx : region t x) :
      x ∉ Set.range b := by
    rintro ⟨k | k, hk⟩
    · fin_cases k
      · exact (hcenterRegion t hx) hk.symm
      · exact (hmark t hx 3 (by decide)) hk.symm
      · exact (hmark t hx 5 (by decide)) hk.symm
    · exact (hmark t hx (R k) (by fin_cases k <;> decide)) hk.symm

  have hTa (j : Fin 3) {x : V}
      (hx : x ∈ internalVertexSet (T.arm j)) :
      x ∉ Set.range b := by
    have hxI := T.mem_interior_of_mem_internalVertexSet_arm j hx
    rintro ⟨k | k, hk⟩
    · fin_cases k
      · exact hx.2.1 hk.symm
      · exact (B 0).interior_not_on_cycle hxI (hk ▸ ha 3)
      · exact (B 0).interior_not_on_cycle hxI (hk ▸ ha 5)
    · exact (B 0).interior_not_on_cycle hxI (hk ▸ ha (R k))

  have hqa (i : Fin 2) (j : Fin 3) {x : V}
      (hx : x ∈ internalVertexSet (q i j)) :
      x ∉ Set.range b := by
    obtain ⟨t, _, htx⟩ := hloc i j hx
    exact hav t htx

  have hTq (j : Fin 3) (i : Fin 2) (l : Fin 3) :
      Disjoint (internalVertexSet (T.arm j))
        (internalVertexSet (q i l)) := by
    apply Set.disjoint_left.mpr
    intro x hxT hxq
    obtain ⟨t, _, htx⟩ := hloc i l hxq
    exact hout t htx (T.support_mem j x hxT.1 hxT.2.2)

  have hqq (i k : Fin 2) (j l : Fin 3)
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

  let p : ∀ i j : Fin 3,
      G.Walk (b (.inl i)) (b (.inr j)) :=
    Fin.cases T.arm
      (Fin.cases (q 0) (Fin.cases (q 1) (fun i => i.elim0)))

  refine ⟨Model.ofBipartitePaths b p ?_ ?_ ?_⟩
  · intro i j
    fin_cases i
    · exact T.arm_isPath j
    · exact hq 0 j
    · exact hq 1 j
  · intro i j x hx
    fin_cases i
    · exact hTa j hx
    · exact hqa 0 j hx
    · exact hqa 1 j hx
  · intro i j k l hne'
    fin_cases i <;> fin_cases k
    · exact Set.disjoint_left.mpr (fun x hx hy => hx.2.1
        (T.common_eq_center j l
          (fun h => hne' (by rw [h])) x hx.1 hy.1))
    · exact hTq j 0 l
    · exact hTq j 1 l
    · exact (hTq l 0 j).symm
    · exact hqq 0 0 j l (fun h => hne'
        (congrArg (fun t : Fin 2 × Fin 3 => (t.1.succ, t.2)) h))
    · exact hqq 0 1 j l (by
        intro h
        exact (show (0 : Fin 2) ≠ 1 by decide) (Prod.mk.inj h).1)
    · exact (hTq l 1 j).symm
    · exact hqq 1 0 j l (by
        intro h
        exact (show (1 : Fin 2) ≠ 0 by decide) (Prod.mk.inj h).1)
    · exact hqq 1 1 j l (fun h => hne'
        (congrArg (fun t : Fin 2 × Fin 3 => (t.1.succ, t.2)) h))

/-- The `E₀ S₂ S₃` residual six-point sector is therefore impossible
without a `K₃,₃` subdivision. -/
theorem hasTopologicalMinor_K33_of_six_point_sector_0
    (D : Fin 3 ↪ C.Bridge)
    {i j k l r s : Fin C.walk.length}
    (hij : i < j) (hjr : j < r) (hrk : r < k)
    (hks : k < s) (hsl : s < l)
    (hi0 : C.vertexAt i ∈ (D 0).attachments)
    (hk0 : C.vertexAt k ∈ (D 0).attachments)
    (hj1 : C.vertexAt j ∈ (D 1).attachments)
    (hl1 : C.vertexAt l ∈ (D 1).attachments)
    (hi2 : C.vertexAt i ∈ (D 2).attachments)
    (hr2 : C.vertexAt r ∈ (D 2).attachments)
    (hs2 : C.vertexAt s ∈ (D 2).attachments) :
    HasTopologicalMinor G K33 := by
  classical
  let w : Fin 6 → Fin C.walk.length := ![i, j, r, k, s, l]
  have hw : StrictMono w := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro t
    fin_cases t
    · exact hij
    · exact hjr
    · exact hrk
    · exact hks
    · exact hsl
  let f : Fin 6 ↪o Fin C.walk.length := OrderEmbedding.ofStrictMono w hw
  let e : Fin 3 ↪ Fin 3 := ⟨![2, 0, 1], by decide⟩
  apply C.hasTopologicalMinor_K33_of_six_point_tripod_024 f (e.trans D)
  · intro t
    fin_cases t
    · simpa [f, w, e] using hi2
    · simpa [f, w, e] using hr2
    · simpa [f, w, e] using hs2
  · exact ⟨by simpa [f, w, e] using hi0,
      by simpa [f, w, e] using hk0⟩
  · exact ⟨by simpa [f, w, e] using hj1,
      by simpa [f, w, e] using hl1⟩

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor

variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- Six ordered vertices with a tripod at 0,2,4 and routes 1--3, 2--5
contain a subdivision of `K₃,₃`. -/
theorem hasTopologicalMinor_K33_of_six_point_tripod_024_13_25
    (f : Fin 6 ↪o Fin C.walk.length) (B : Fin 3 ↪ C.Bridge)
    (hT : ∀ j : Fin 3,
      C.vertexAt (f (![0, 2, 4] j)) ∈ (B 0).attachments)
    (h13 : C.vertexAt (f 1) ∈ (B 1).attachments ∧
      C.vertexAt (f 3) ∈ (B 1).attachments)
    (h25 : C.vertexAt (f 2) ∈ (B 2).attachments ∧
      C.vertexAt (f 5) ∈ (B 2).attachments) :
    HasTopologicalMinor G K33 := by
  classical
  let a : Fin 6 ↪ V := f.toEmbedding.trans C.vertexAt
  let R : Fin 3 ↪ Fin 6 := ⟨![0, 2, 4], by decide⟩
  let L : Fin 2 ↪ Fin 6 := ⟨![1, 5], by decide⟩
  have ha (i : Fin 6) : a i ∈ C.vertices := C.vertexAt_mem (f i)
  have hne (i j : Fin 6) (h : i ≠ j) : a i ≠ a j := a.injective.ne h

  obtain ⟨T⟩ := (B 0).exists_tripod (R.trans a) hT
  let P := (B 1).route h13.1 h13.2 (hne 1 3 (by decide))
  let Q := (B 2).route h25.1 h25.2 (hne 2 5 (by decide))
  let A01 := C.forwardArc (f 0) (f 1) (f.monotone (by decide))
  let A12 := C.forwardArc (f 1) (f 2) (f.monotone (by decide))
  let A34 := C.forwardArc (f 3) (f 4) (f.monotone (by decide))
  let A45 := C.forwardArc (f 4) (f 5) (f.monotone (by decide))
  let A50 := C.wrapArc (f 5) (f 0)

  have hPAmeet {x : V}
      (hxP : x ∈ P.walk.support) (hxA : x ∈ A34.support) :
      x = a 3 := by
    have hxC : x ∈ C.vertices := by
      obtain ⟨t, _, _, ht⟩ := C.mem_forwardArc_support _ hxA
      exact ht ▸ C.vertexAt_mem t
    rcases (P.on_cycle_iff_endpoint hxP).mp hxC with h | h
    · subst x
      obtain ⟨t, h3t, _, ht⟩ := C.mem_forwardArc_support _ hxA
      have ht1 : t = f 1 := by
        apply C.vertexAt.injective
        simpa [a] using ht
      subst t
      exact (not_le_of_gt
        (f.strictMono (show (1 : Fin 6) < 3 by decide)) h3t).elim
    · exact h

  have hPA : (P.walk.append A34).IsPath := by
    apply P.isPath.append_of_common_eq
      (C.forwardArc_isPath (f 3) (f 4) (f.monotone (by decide)))
    intro x hxP hxA
    exact hPAmeet hxP hxA

  let g : Fin 5 ↪ Fin 6 := ⟨![0, 1, 3, 4, 5], by decide⟩
  let region (t : Fin 8) (x : V) : Prop :=
    if ht : t.val < 5 then
      ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧ C.vertexAt k = x
    else if t.val = 5 then x ∈ (B 1).interior
    else if t.val = 6 then x ∈ (B 2).interior
    else x = a 3

  have gap_on_cycle {s : Fin 6} {x : V}
      (hx : ∃ k, C.Gap f s k ∧ C.vertexAt k = x) :
      x ∈ C.vertices := by
    obtain ⟨k, _, rfl⟩ := hx
    exact C.vertexAt_mem k

  have gap_avoids {s : Fin 6} {x : V}
      (hx : ∃ k, C.Gap f s k ∧ C.vertexAt k = x)
      (j : Fin 6) : x ≠ a j := by
    rintro rfl
    obtain ⟨k, hk, he⟩ := hx
    apply C.gap_avoids_marked f s j hk
    apply C.vertexAt.injective
    simpa [a] using he

  have h12B : B 1 ≠ B 2 :=
    fun h => (show (1 : Fin 3) ≠ 2 by decide) (B.injective h)
  have h10B : B 1 ≠ B 0 :=
    fun h => (show (1 : Fin 3) ≠ 0 by decide) (B.injective h)
  have h20B : B 2 ≠ B 0 :=
    fun h => (show (2 : Fin 3) ≠ 0 by decide) (B.injective h)

  have hdisj {t u : Fin 8} (htu : t ≠ u) {x : V}
      (htx : region t x) (hux : region u x) : False := by
    by_cases ht : t.val < 5
    · have htx' :
          ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧ C.vertexAt k = x := by
        simpa [region, ht] using htx
      by_cases hu : u.val < 5
      · have hux' :
            ∃ k, C.Gap f (g ⟨u.val, hu⟩) k ∧ C.vertexAt k = x := by
          simpa [region, hu] using hux
        obtain ⟨k, hk, hkx⟩ := htx'
        obtain ⟨l, hl, hlx⟩ := hux'
        have hkl : k = l := C.vertexAt.injective (hkx.trans hlx.symm)
        subst l
        have hgu : g ⟨t.val, ht⟩ ≠ g ⟨u.val, hu⟩ := by
          intro he
          have hv : t.val = u.val := by
            simpa using congrArg Fin.val (g.injective he)
          exact htu (Fin.ext hv)
        exact C.gap_disjoint f hgu hk hl
      · by_cases hu5 : u.val = 5
        · have huI : x ∈ (B 1).interior := by
            simpa [region, hu, hu5] using hux
          exact (B 1).interior_not_on_cycle huI (gap_on_cycle htx')
        · by_cases hu6 : u.val = 6
          · have huI : x ∈ (B 2).interior := by
              simpa [region, hu, hu5, hu6] using hux
            exact (B 2).interior_not_on_cycle huI (gap_on_cycle htx')
          · have hux' : x = a 3 := by
              simpa [region, hu, hu5, hu6] using hux
            exact (gap_avoids htx' 3) hux'
    · by_cases hu : u.val < 5
      · have hux' :
            ∃ k, C.Gap f (g ⟨u.val, hu⟩) k ∧ C.vertexAt k = x := by
          simpa [region, hu] using hux
        by_cases ht5 : t.val = 5
        · have htI : x ∈ (B 1).interior := by
            simpa [region, ht, ht5] using htx
          exact (B 1).interior_not_on_cycle htI (gap_on_cycle hux')
        · by_cases ht6 : t.val = 6
          · have htI : x ∈ (B 2).interior := by
              simpa [region, ht, ht5, ht6] using htx
            exact (B 2).interior_not_on_cycle htI (gap_on_cycle hux')
          · have htx' : x = a 3 := by
              simpa [region, ht, ht5, ht6] using htx
            exact (gap_avoids hux' 3) htx'
      · by_cases ht5 : t.val = 5
        · have htI : x ∈ (B 1).interior := by
            simpa [region, ht, ht5] using htx
          by_cases hu5 : u.val = 5
          · exact htu (Fin.ext (ht5.trans hu5.symm))
          · by_cases hu6 : u.val = 6
            · have huI : x ∈ (B 2).interior := by
                simpa [region, hu, hu5, hu6] using hux
              exact Set.disjoint_left.mp
                (Bridge.interiors_disjoint h12B) htI huI
            · have hux' : x = a 3 := by
                simpa [region, hu, hu5, hu6] using hux
              exact (B 1).interior_not_on_cycle htI
                (hux'.symm ▸ ha 3)
        · by_cases ht6 : t.val = 6
          · have htI : x ∈ (B 2).interior := by
              simpa [region, ht, ht5, ht6] using htx
            by_cases hu5 : u.val = 5
            · have huI : x ∈ (B 1).interior := by
                simpa [region, hu, hu5] using hux
              exact Set.disjoint_left.mp
                (Bridge.interiors_disjoint h12B).symm htI huI
            · by_cases hu6 : u.val = 6
              · exact htu (Fin.ext (ht6.trans hu6.symm))
              · have hux' : x = a 3 := by
                  simpa [region, hu, hu5, hu6] using hux
                exact (B 2).interior_not_on_cycle htI
                  (hux'.symm ▸ ha 3)
          · have htx' : x = a 3 := by
              simpa [region, ht, ht5, ht6] using htx
            by_cases hu5 : u.val = 5
            · have huI : x ∈ (B 1).interior := by
                simpa [region, hu, hu5] using hux
              exact (B 1).interior_not_on_cycle huI
                (htx'.symm ▸ ha 3)
            · by_cases hu6 : u.val = 6
              · have huI : x ∈ (B 2).interior := by
                  simpa [region, hu, hu5, hu6] using hux
                exact (B 2).interior_not_on_cycle huI
                  (htx'.symm ▸ ha 3)
              · have ht7 : t.val = 7 := by
                  have := t.isLt
                  omega
                have hu7 : u.val = 7 := by
                  have := u.isLt
                  omega
                exact htu (Fin.ext (ht7.trans hu7.symm))

  have hout (t : Fin 8) {x : V} (hx : region t x) :
      x ∉ (B 0).interior := by
    intro hx0
    by_cases ht : t.val < 5
    · have hx' :
          ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧ C.vertexAt k = x := by
        simpa [region, ht] using hx
      exact (B 0).interior_not_on_cycle hx0 (gap_on_cycle hx')
    · by_cases ht5 : t.val = 5
      · have hx1 : x ∈ (B 1).interior := by
          simpa [region, ht, ht5] using hx
        exact Set.disjoint_left.mp
          (Bridge.interiors_disjoint h10B) hx1 hx0
      · by_cases ht6 : t.val = 6
        · have hx2 : x ∈ (B 2).interior := by
            simpa [region, ht, ht5, ht6] using hx
          exact Set.disjoint_left.mp
            (Bridge.interiors_disjoint h20B) hx2 hx0
        · have he : x = a 3 := by
            simpa [region, ht, ht5, ht6] using hx
          exact (B 0).interior_not_on_cycle hx0 (he.symm ▸ ha 3)

  let q : ∀ i : Fin 2, ∀ j : Fin 3,
      G.Walk (a (L i)) (a (R j)) :=
    Fin.cases
      (Fin.cases A01.reverse
        (Fin.cases A12
          (Fin.cases (P.walk.append A34) (fun j => j.elim0))))
      (Fin.cases
        (Fin.cases A50
          (Fin.cases Q.walk.reverse
            (Fin.cases A45.reverse (fun j => j.elim0))))
        (fun i => i.elim0))

  let labels : Fin 2 → Fin 3 → Finset (Fin 8) :=
    ![![{0}, {1}, {2, 5, 7}], ![{4}, {6}, {3}]]

  have hlabels : ∀ i j k l, (i, j) ≠ (k, l) →
      Disjoint (labels i j) (labels k l) := by decide

  have hq (i : Fin 2) (j : Fin 3) : (q i j).IsPath := by
    fin_cases i <;> fin_cases j
    · exact (C.forwardArc_isPath (f 0) (f 1)
        (f.monotone (by decide))).reverse
    · exact C.forwardArc_isPath (f 1) (f 2) (f.monotone (by decide))
    · exact hPA
    · exact C.wrapArc_isPath
        (f.strictMono (show (0 : Fin 6) < 5 by decide))
    · exact Q.isPath.reverse
    · exact (C.forwardArc_isPath (f 4) (f 5)
        (f.monotone (by decide))).reverse

  have hloc (i : Fin 2) (j : Fin 3) {x : V}
      (hx : x ∈ internalVertexSet (q i j)) :
      ∃ t ∈ labels i j, region t x := by
    fin_cases i <;> fin_cases j
    · change x ∈ internalVertexSet A01.reverse at hx
      rw [internalVertexSet_reverse] at hx
      obtain ⟨k, hik, hkj, hk⟩ := C.internal_forwardArc _ hx
      refine ⟨0, by simp [labels], ?_⟩
      simpa [region, g, Gap] using
        (show ∃ t, C.Gap f 0 t ∧ C.vertexAt t = x from
          ⟨k, ⟨hik, hkj⟩, hk⟩)
    · change x ∈ internalVertexSet A12 at hx
      obtain ⟨k, hik, hkj, hk⟩ := C.internal_forwardArc _ hx
      refine ⟨1, by simp [labels], ?_⟩
      simpa [region, g, Gap] using
        (show ∃ t, C.Gap f 1 t ∧ C.vertexAt t = x from
          ⟨k, ⟨hik, hkj⟩, hk⟩)
    · change x ∈ internalVertexSet (P.walk.append A34) at hx
      rcases (Walk.mem_support_append_iff _ _).mp hx.1 with hxP | hxA
      · by_cases hx1 : x = a 1
        · exact (hx.2.1 hx1).elim
        by_cases hx3 : x = a 3
        · exact ⟨7, by simp [labels], by simpa [region] using hx3⟩
        refine ⟨5, by simp [labels], ?_⟩
        simpa [region] using P.internal_mem x hxP hx1 hx3
      · by_cases hx3 : x = a 3
        · exact ⟨7, by simp [labels], by simpa [region] using hx3⟩
        by_cases hx4 : x = a 4
        · exact (hx.2.2 hx4).elim
        have hxA' : x ∈ internalVertexSet A34 := ⟨hxA, hx3, hx4⟩
        obtain ⟨k, hik, hkj, hk⟩ := C.internal_forwardArc _ hxA'
        refine ⟨2, by simp [labels], ?_⟩
        simpa [region, g, Gap] using
          (show ∃ t, C.Gap f 3 t ∧ C.vertexAt t = x from
            ⟨k, ⟨hik, hkj⟩, hk⟩)
    · change x ∈ internalVertexSet A50 at hx
      obtain ⟨k, hk, he⟩ := C.internal_wrapArc hx
      refine ⟨4, by simp [labels], ?_⟩
      simpa [region, g, Gap] using
        (show ∃ t, C.Gap f 5 t ∧ C.vertexAt t = x from
          ⟨k, hk, he⟩)
    · change x ∈ internalVertexSet Q.walk.reverse at hx
      rw [internalVertexSet_reverse] at hx
      refine ⟨6, by simp [labels], ?_⟩
      simpa [region] using Q.internal_mem x hx.1 hx.2.1 hx.2.2
    · change x ∈ internalVertexSet A45.reverse at hx
      rw [internalVertexSet_reverse] at hx
      obtain ⟨k, hik, hkj, hk⟩ := C.internal_forwardArc _ hx
      refine ⟨3, by simp [labels], ?_⟩
      simpa [region, g, Gap] using
        (show ∃ t, C.Gap f 4 t ∧ C.vertexAt t = x from
          ⟨k, ⟨hik, hkj⟩, hk⟩)

  have hmark (t : Fin 8) {x : V} (hx : region t x)
      (j : Fin 6) (hj : j ≠ 3) : x ≠ a j := by
    intro he
    subst x
    by_cases ht : t.val < 5
    · have hx' :
          ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧ C.vertexAt k = a j := by
        simpa [region, ht] using hx
      exact gap_avoids hx' j rfl
    · by_cases ht5 : t.val = 5
      · have hx1 : a j ∈ (B 1).interior := by
          simpa [region, ht, ht5] using hx
        exact (B 1).interior_not_on_cycle hx1 (ha j)
      · by_cases ht6 : t.val = 6
        · have hx2 : a j ∈ (B 2).interior := by
            simpa [region, ht, ht5, ht6] using hx
          exact (B 2).interior_not_on_cycle hx2 (ha j)
        · have he : a j = a 3 := by
            simpa [region, ht, ht5, ht6] using hx
          exact hj (a.injective he)

  have hcenterRegion (t : Fin 8) {x : V} (hx : region t x) :
      x ≠ T.center := by
    intro he
    subst x
    by_cases ht : t.val < 5
    · have hx' :
          ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧
            C.vertexAt k = T.center := by
        simpa [region, ht] using hx
      exact T.center_not_on_cycle (gap_on_cycle hx')
    · by_cases ht5 : t.val = 5
      · have hx1 : T.center ∈ (B 1).interior := by
          simpa [region, ht, ht5] using hx
        exact Set.disjoint_left.mp
          (Bridge.interiors_disjoint h10B) hx1 T.center_mem
      · by_cases ht6 : t.val = 6
        · have hx2 : T.center ∈ (B 2).interior := by
            simpa [region, ht, ht5, ht6] using hx
          exact Set.disjoint_left.mp
            (Bridge.interiors_disjoint h20B) hx2 T.center_mem
        · have he : T.center = a 3 := by
            simpa [region, ht, ht5, ht6] using hx
          exact T.center_not_on_cycle (he ▸ ha 3)

  have hc (i : Fin 6) : T.center ≠ a i := by
    intro h
    exact T.center_not_on_cycle (h.symm ▸ ha i)

  have h1R (j : Fin 3) : (1 : Fin 6) ≠ R j := by
    fin_cases j <;> decide
  have h5R (j : Fin 3) : (5 : Fin 6) ≠ R j := by
    fin_cases j <;> decide

  let b : Fin 3 ⊕ Fin 3 ↪ V :=
    { toFun := Sum.elim
        (Fin.cases T.center (Fin.cases (a 1) (fun _ => a 5)))
        (fun j => a (R j))
      inj' := by
        rintro (i | i) (j | j) h
        · fin_cases i <;> fin_cases j
          · rfl
          · change T.center = a 1 at h
            exact (hc 1 h).elim
          · change T.center = a 5 at h
            exact (hc 5 h).elim
          · change a 1 = T.center at h
            exact (hc 1 h.symm).elim
          · rfl
          · change a 1 = a 5 at h
            exact (hne 1 5 (by decide) h).elim
          · change a 5 = T.center at h
            exact (hc 5 h.symm).elim
          · change a 5 = a 1 at h
            exact (hne 5 1 (by decide) h).elim
          · rfl
        · fin_cases i
          · change T.center = a (R j) at h
            exact (hc (R j) h).elim
          · change a 1 = a (R j) at h
            exact (hne 1 (R j) (h1R j) h).elim
          · change a 5 = a (R j) at h
            exact (hne 5 (R j) (h5R j) h).elim
        · fin_cases j
          · change a (R i) = T.center at h
            exact (hc (R i) h.symm).elim
          · change a (R i) = a 1 at h
            exact (hne 1 (R i) (h1R i) h.symm).elim
          · change a (R i) = a 5 at h
            exact (hne 5 (R i) (h5R i) h.symm).elim
        · change a (R i) = a (R j) at h
          have hij : i = j := R.injective (a.injective h)
          subst j
          rfl }

  have hav (t : Fin 8) {x : V} (hx : region t x) :
      x ∉ Set.range b := by
    rintro ⟨k | k, hk⟩
    · fin_cases k
      · exact (hcenterRegion t hx) hk.symm
      · exact (hmark t hx 1 (by decide)) hk.symm
      · exact (hmark t hx 5 (by decide)) hk.symm
    · exact (hmark t hx (R k) (by fin_cases k <;> decide)) hk.symm

  have hTa (j : Fin 3) {x : V}
      (hx : x ∈ internalVertexSet (T.arm j)) :
      x ∉ Set.range b := by
    have hxI := T.mem_interior_of_mem_internalVertexSet_arm j hx
    rintro ⟨k | k, hk⟩
    · fin_cases k
      · exact hx.2.1 hk.symm
      · exact (B 0).interior_not_on_cycle hxI (hk ▸ ha 1)
      · exact (B 0).interior_not_on_cycle hxI (hk ▸ ha 5)
    · exact (B 0).interior_not_on_cycle hxI (hk ▸ ha (R k))

  have hqa (i : Fin 2) (j : Fin 3) {x : V}
      (hx : x ∈ internalVertexSet (q i j)) :
      x ∉ Set.range b := by
    obtain ⟨t, _, htx⟩ := hloc i j hx
    exact hav t htx

  have hTq (j : Fin 3) (i : Fin 2) (l : Fin 3) :
      Disjoint (internalVertexSet (T.arm j))
        (internalVertexSet (q i l)) := by
    apply Set.disjoint_left.mpr
    intro x hxT hxq
    obtain ⟨t, _, htx⟩ := hloc i l hxq
    exact hout t htx (T.support_mem j x hxT.1 hxT.2.2)

  have hqq (i k : Fin 2) (j l : Fin 3)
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

  let p : ∀ i j : Fin 3,
      G.Walk (b (.inl i)) (b (.inr j)) :=
    Fin.cases T.arm
      (Fin.cases (q 0) (Fin.cases (q 1) (fun i => i.elim0)))

  refine ⟨Model.ofBipartitePaths b p ?_ ?_ ?_⟩
  · intro i j
    fin_cases i
    · exact T.arm_isPath j
    · exact hq 0 j
    · exact hq 1 j
  · intro i j x hx
    fin_cases i
    · exact hTa j hx
    · exact hqa 0 j hx
    · exact hqa 1 j hx
  · intro i j k l hne'
    fin_cases i <;> fin_cases k
    · exact Set.disjoint_left.mpr (fun x hx hy => hx.2.1
        (T.common_eq_center j l
          (fun h => hne' (by rw [h])) x hx.1 hy.1))
    · exact hTq j 0 l
    · exact hTq j 1 l
    · exact (hTq l 0 j).symm
    · exact hqq 0 0 j l (fun h => hne'
        (congrArg (fun t : Fin 2 × Fin 3 => (t.1.succ, t.2)) h))
    · exact hqq 0 1 j l (by
        intro h
        exact (show (0 : Fin 2) ≠ 1 by decide) (Prod.mk.inj h).1)
    · exact (hTq l 1 j).symm
    · exact hqq 1 0 j l (by
        intro h
        exact (show (1 : Fin 2) ≠ 0 by decide) (Prod.mk.inj h).1)
    · exact hqq 1 1 j l (fun h => hne'
        (congrArg (fun t : Fin 2 × Fin 3 => (t.1.succ, t.2)) h))

/-- The `E₁ S₃ S₀` residual sector always contains `K₃,₃`. -/
theorem hasTopologicalMinor_K33_of_six_point_sector_1
    (D : Fin 3 ↪ C.Bridge)
    {i j k l r s : Fin C.walk.length}
    (hij : i < j) (hjk : j < k) (hkr : k < r) (hrl : r < l)
    (hi0 : C.vertexAt i ∈ (D 0).attachments)
    (hk0 : C.vertexAt k ∈ (D 0).attachments)
    (hj1 : C.vertexAt j ∈ (D 1).attachments)
    (hl1 : C.vertexAt l ∈ (D 1).attachments)
    (hj2 : C.vertexAt j ∈ (D 2).attachments)
    (hr2 : C.vertexAt r ∈ (D 2).attachments)
    (hs2 : C.vertexAt s ∈ (D 2).attachments)
    (hs : s < i ∨ l < s) :
    HasTopologicalMinor G K33 := by
  classical
  let e : Fin 3 ↪ Fin 3 := ⟨![2, 0, 1], by decide⟩
  rcases hs with hsi | hls
  · let w : Fin 6 → Fin C.walk.length := ![s, i, j, k, r, l]
    have hw : StrictMono w := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro t
      fin_cases t
      · exact hsi
      · exact hij
      · exact hjk
      · exact hkr
      · exact hrl
    let f : Fin 6 ↪o Fin C.walk.length := OrderEmbedding.ofStrictMono w hw
    apply C.hasTopologicalMinor_K33_of_six_point_tripod_024_13_25
      f (e.trans D)
    · intro t
      fin_cases t
      · simpa [f, w, e] using hs2
      · simpa [f, w, e] using hj2
      · simpa [f, w, e] using hr2
    · exact ⟨by simpa [f, w, e] using hi0,
        by simpa [f, w, e] using hk0⟩
    · exact ⟨by simpa [f, w, e] using hj1,
        by simpa [f, w, e] using hl1⟩
  · let w : Fin 6 → Fin C.walk.length := ![i, j, k, r, l, s]
    have hw : StrictMono w := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro t
      fin_cases t
      · exact hij
      · exact hjk
      · exact hkr
      · exact hrl
      · exact hls
    let f : Fin 6 ↪o Fin C.walk.length := OrderEmbedding.ofStrictMono w hw
    apply C.hasTopologicalMinor_K33_of_six_point_tripod_overlap f (e.trans D)
    · intro t
      fin_cases t
      · simpa [f, w, e] using hj2
      · simpa [f, w, e] using hr2
      · simpa [f, w, e] using hs2
    · exact ⟨by simpa [f, w, e] using hi0,
        by simpa [f, w, e] using hk0⟩
    · exact ⟨by simpa [f, w, e] using hj1,
        by simpa [f, w, e] using hl1⟩

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor

variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- Tripod at 0,2,4 with routes 1--4 and 3--5. -/
theorem hasTopologicalMinor_K33_of_six_point_tripod_024_14_35
    (f : Fin 6 ↪o Fin C.walk.length) (B : Fin 3 ↪ C.Bridge)
    (hT : ∀ j : Fin 3,
      C.vertexAt (f (![0, 2, 4] j)) ∈ (B 0).attachments)
    (h14 : C.vertexAt (f 1) ∈ (B 1).attachments ∧
      C.vertexAt (f 4) ∈ (B 1).attachments)
    (h35 : C.vertexAt (f 3) ∈ (B 2).attachments ∧
      C.vertexAt (f 5) ∈ (B 2).attachments) :
    HasTopologicalMinor G K33 := by
  classical
  let a : Fin 6 ↪ V := f.toEmbedding.trans C.vertexAt
  let R : Fin 3 ↪ Fin 6 := ⟨![0, 2, 4], by decide⟩
  let L : Fin 2 ↪ Fin 6 := ⟨![1, 3], by decide⟩
  have ha (i : Fin 6) : a i ∈ C.vertices := C.vertexAt_mem (f i)
  have hne (i j : Fin 6) (h : i ≠ j) : a i ≠ a j := a.injective.ne h
  obtain ⟨T⟩ := (B 0).exists_tripod (R.trans a) hT
  let P := (B 1).route h14.1 h14.2 (hne 1 4 (by decide))
  let Q := (B 2).route h35.1 h35.2 (hne 3 5 (by decide))
  let A01 := C.forwardArc (f 0) (f 1) (f.monotone (by decide))
  let A12 := C.forwardArc (f 1) (f 2) (f.monotone (by decide))
  let A23 := C.forwardArc (f 2) (f 3) (f.monotone (by decide))
  let A34 := C.forwardArc (f 3) (f 4) (f.monotone (by decide))
  let A50 := C.wrapArc (f 5) (f 0)

  have hQAmeet {x : V}
      (hxQ : x ∈ Q.walk.support) (hxA : x ∈ A50.support) :
      x = a 5 := by
    have hxC : x ∈ C.vertices := by
      obtain ⟨t, _, ht⟩ := C.mem_wrapArc_support hxA
      exact ht ▸ C.vertexAt_mem t
    rcases (Q.on_cycle_iff_endpoint hxQ).mp hxC with h | h
    · subst x
      obtain ⟨t, ht, he⟩ := C.mem_wrapArc_support hxA
      have ht3 : t = f 3 := by
        apply C.vertexAt.injective
        simpa [a] using he
      subst t
      rcases ht with ht | ht
      · exact (not_le_of_gt
          (f.strictMono (show (3 : Fin 6) < 5 by decide)) ht).elim
      · exact (not_le_of_gt
          (f.strictMono (show (0 : Fin 6) < 3 by decide)) ht).elim
    · exact h

  have hQA : (Q.walk.append A50).IsPath := by
    apply Q.isPath.append_of_common_eq
      (C.wrapArc_isPath
        (f.strictMono (show (0 : Fin 6) < 5 by decide)))
    intro x hxQ hxA
    exact hQAmeet hxQ hxA

  let g : Fin 5 ↪ Fin 6 := ⟨![0, 1, 2, 3, 5], by decide⟩
  let region (t : Fin 8) (x : V) : Prop :=
    if ht : t.val < 5 then
      ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧ C.vertexAt k = x
    else if t.val = 5 then x ∈ (B 1).interior
    else if t.val = 6 then x ∈ (B 2).interior
    else x = a 5

  have gap_on_cycle {s : Fin 6} {x : V}
      (hx : ∃ k, C.Gap f s k ∧ C.vertexAt k = x) :
      x ∈ C.vertices := by
    obtain ⟨k, _, rfl⟩ := hx
    exact C.vertexAt_mem k

  have gap_avoids {s : Fin 6} {x : V}
      (hx : ∃ k, C.Gap f s k ∧ C.vertexAt k = x)
      (j : Fin 6) : x ≠ a j := by
    rintro rfl
    obtain ⟨k, hk, he⟩ := hx
    apply C.gap_avoids_marked f s j hk
    apply C.vertexAt.injective
    simpa [a] using he

  have h12B : B 1 ≠ B 2 :=
    fun h => (show (1 : Fin 3) ≠ 2 by decide) (B.injective h)
  have h10B : B 1 ≠ B 0 :=
    fun h => (show (1 : Fin 3) ≠ 0 by decide) (B.injective h)
  have h20B : B 2 ≠ B 0 :=
    fun h => (show (2 : Fin 3) ≠ 0 by decide) (B.injective h)

  have hdisj {t u : Fin 8} (htu : t ≠ u) {x : V}
      (htx : region t x) (hux : region u x) : False := by
    by_cases ht : t.val < 5
    · have htx' :
          ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧ C.vertexAt k = x := by
        simpa [region, ht] using htx
      by_cases hu : u.val < 5
      · have hux' :
            ∃ k, C.Gap f (g ⟨u.val, hu⟩) k ∧ C.vertexAt k = x := by
          simpa [region, hu] using hux
        obtain ⟨k, hk, hkx⟩ := htx'
        obtain ⟨l, hl, hlx⟩ := hux'
        have hkl : k = l := C.vertexAt.injective (hkx.trans hlx.symm)
        subst l
        have hgu : g ⟨t.val, ht⟩ ≠ g ⟨u.val, hu⟩ := by
          intro he
          have hv : t.val = u.val := by
            simpa using congrArg Fin.val (g.injective he)
          exact htu (Fin.ext hv)
        exact C.gap_disjoint f hgu hk hl
      · by_cases hu5 : u.val = 5
        · have huI : x ∈ (B 1).interior := by
            simpa [region, hu, hu5] using hux
          exact (B 1).interior_not_on_cycle huI (gap_on_cycle htx')
        · by_cases hu6 : u.val = 6
          · have huI : x ∈ (B 2).interior := by
              simpa [region, hu, hu5, hu6] using hux
            exact (B 2).interior_not_on_cycle huI (gap_on_cycle htx')
          · have hux' : x = a 5 := by
              simpa [region, hu, hu5, hu6] using hux
            exact (gap_avoids htx' 5) hux'
    · by_cases hu : u.val < 5
      · have hux' :
            ∃ k, C.Gap f (g ⟨u.val, hu⟩) k ∧ C.vertexAt k = x := by
          simpa [region, hu] using hux
        by_cases ht5 : t.val = 5
        · have htI : x ∈ (B 1).interior := by
            simpa [region, ht, ht5] using htx
          exact (B 1).interior_not_on_cycle htI (gap_on_cycle hux')
        · by_cases ht6 : t.val = 6
          · have htI : x ∈ (B 2).interior := by
              simpa [region, ht, ht5, ht6] using htx
            exact (B 2).interior_not_on_cycle htI (gap_on_cycle hux')
          · have htx' : x = a 5 := by
              simpa [region, ht, ht5, ht6] using htx
            exact (gap_avoids hux' 5) htx'
      · by_cases ht5 : t.val = 5
        · have htI : x ∈ (B 1).interior := by
            simpa [region, ht, ht5] using htx
          by_cases hu5 : u.val = 5
          · exact htu (Fin.ext (ht5.trans hu5.symm))
          · by_cases hu6 : u.val = 6
            · have huI : x ∈ (B 2).interior := by
                simpa [region, hu, hu5, hu6] using hux
              exact Set.disjoint_left.mp
                (Bridge.interiors_disjoint h12B) htI huI
            · have hux' : x = a 5 := by
                simpa [region, hu, hu5, hu6] using hux
              exact (B 1).interior_not_on_cycle htI
                (hux'.symm ▸ ha 5)
        · by_cases ht6 : t.val = 6
          · have htI : x ∈ (B 2).interior := by
              simpa [region, ht, ht5, ht6] using htx
            by_cases hu5 : u.val = 5
            · have huI : x ∈ (B 1).interior := by
                simpa [region, hu, hu5] using hux
              exact Set.disjoint_left.mp
                (Bridge.interiors_disjoint h12B).symm htI huI
            · by_cases hu6 : u.val = 6
              · exact htu (Fin.ext (ht6.trans hu6.symm))
              · have hux' : x = a 5 := by
                  simpa [region, hu, hu5, hu6] using hux
                exact (B 2).interior_not_on_cycle htI
                  (hux'.symm ▸ ha 5)
          · have htx' : x = a 5 := by
              simpa [region, ht, ht5, ht6] using htx
            by_cases hu5 : u.val = 5
            · have huI : x ∈ (B 1).interior := by
                simpa [region, hu, hu5] using hux
              exact (B 1).interior_not_on_cycle huI
                (htx'.symm ▸ ha 5)
            · by_cases hu6 : u.val = 6
              · have huI : x ∈ (B 2).interior := by
                  simpa [region, hu, hu5, hu6] using hux
                exact (B 2).interior_not_on_cycle huI
                  (htx'.symm ▸ ha 5)
              · have ht7 : t.val = 7 := by
                  have := t.isLt
                  omega
                have hu7 : u.val = 7 := by
                  have := u.isLt
                  omega
                exact htu (Fin.ext (ht7.trans hu7.symm))

  have hout (t : Fin 8) {x : V} (hx : region t x) :
      x ∉ (B 0).interior := by
    intro hx0
    by_cases ht : t.val < 5
    · have hx' :
          ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧ C.vertexAt k = x := by
        simpa [region, ht] using hx
      exact (B 0).interior_not_on_cycle hx0 (gap_on_cycle hx')
    · by_cases ht5 : t.val = 5
      · have hx1 : x ∈ (B 1).interior := by
          simpa [region, ht, ht5] using hx
        exact Set.disjoint_left.mp
          (Bridge.interiors_disjoint h10B) hx1 hx0
      · by_cases ht6 : t.val = 6
        · have hx2 : x ∈ (B 2).interior := by
            simpa [region, ht, ht5, ht6] using hx
          exact Set.disjoint_left.mp
            (Bridge.interiors_disjoint h20B) hx2 hx0
        · have he : x = a 5 := by
            simpa [region, ht, ht5, ht6] using hx
          exact (B 0).interior_not_on_cycle hx0 (he.symm ▸ ha 5)

  let q : ∀ i : Fin 2, ∀ j : Fin 3,
      G.Walk (a (L i)) (a (R j)) :=
    Fin.cases
      (Fin.cases A01.reverse
        (Fin.cases A12
          (Fin.cases P.walk (fun j => j.elim0))))
      (Fin.cases
        (Fin.cases (Q.walk.append A50)
          (Fin.cases A23.reverse
            (Fin.cases A34 (fun j => j.elim0))))
        (fun i => i.elim0))

  let labels : Fin 2 → Fin 3 → Finset (Fin 8) :=
    ![![{0}, {1}, {5}], ![{4, 6, 7}, {2}, {3}]]

  have hlabels : ∀ i j k l, (i, j) ≠ (k, l) →
      Disjoint (labels i j) (labels k l) := by decide

  have hq (i : Fin 2) (j : Fin 3) : (q i j).IsPath := by
    fin_cases i <;> fin_cases j
    · exact (C.forwardArc_isPath (f 0) (f 1)
        (f.monotone (by decide))).reverse
    · exact C.forwardArc_isPath (f 1) (f 2) (f.monotone (by decide))
    · exact P.isPath
    · exact hQA
    · exact (C.forwardArc_isPath (f 2) (f 3)
        (f.monotone (by decide))).reverse
    · exact C.forwardArc_isPath (f 3) (f 4) (f.monotone (by decide))

  have hloc (i : Fin 2) (j : Fin 3) {x : V}
      (hx : x ∈ internalVertexSet (q i j)) :
      ∃ t ∈ labels i j, region t x := by
    fin_cases i <;> fin_cases j
    · change x ∈ internalVertexSet A01.reverse at hx
      rw [internalVertexSet_reverse] at hx
      obtain ⟨k, h0k, hk1, hk⟩ := C.internal_forwardArc _ hx
      exact ⟨0, by simp [labels], by
        simpa [region, g, Gap] using
          (show ∃ t, C.Gap f 0 t ∧ C.vertexAt t = x from
            ⟨k, ⟨h0k, hk1⟩, hk⟩)⟩
    · change x ∈ internalVertexSet A12 at hx
      obtain ⟨k, h1k, hk2, hk⟩ := C.internal_forwardArc _ hx
      exact ⟨1, by simp [labels], by
        simpa [region, g, Gap] using
          (show ∃ t, C.Gap f 1 t ∧ C.vertexAt t = x from
            ⟨k, ⟨h1k, hk2⟩, hk⟩)⟩
    · change x ∈ internalVertexSet P.walk at hx
      exact ⟨5, by simp [labels], by
        simpa [region] using P.internal_mem x hx.1 hx.2.1 hx.2.2⟩
    · change x ∈ internalVertexSet (Q.walk.append A50) at hx
      rcases (Walk.mem_support_append_iff _ _).mp hx.1 with hxQ | hxA
      · by_cases hx3 : x = a 3
        · exact (hx.2.1 hx3).elim
        by_cases hx5 : x = a 5
        · exact ⟨7, by simp [labels], by simpa [region] using hx5⟩
        exact ⟨6, by simp [labels], by
          simpa [region] using Q.internal_mem x hxQ hx3 hx5⟩
      · by_cases hx5 : x = a 5
        · exact ⟨7, by simp [labels], by simpa [region] using hx5⟩
        by_cases hx0 : x = a 0
        · exact (hx.2.2 hx0).elim
        have hxA' : x ∈ internalVertexSet A50 := ⟨hxA, hx5, hx0⟩
        obtain ⟨k, hk, he⟩ := C.internal_wrapArc hxA'
        exact ⟨4, by simp [labels], by
          simpa [region, g, Gap] using
            (show ∃ t, C.Gap f 5 t ∧ C.vertexAt t = x from
              ⟨k, hk, he⟩)⟩
    · change x ∈ internalVertexSet A23.reverse at hx
      rw [internalVertexSet_reverse] at hx
      obtain ⟨k, h2k, hk3, hk⟩ := C.internal_forwardArc _ hx
      exact ⟨2, by simp [labels], by
        simpa [region, g, Gap] using
          (show ∃ t, C.Gap f 2 t ∧ C.vertexAt t = x from
            ⟨k, ⟨h2k, hk3⟩, hk⟩)⟩
    · change x ∈ internalVertexSet A34 at hx
      obtain ⟨k, h3k, hk4, hk⟩ := C.internal_forwardArc _ hx
      exact ⟨3, by simp [labels], by
        simpa [region, g, Gap] using
          (show ∃ t, C.Gap f 3 t ∧ C.vertexAt t = x from
            ⟨k, ⟨h3k, hk4⟩, hk⟩)⟩

  have hmark (t : Fin 8) {x : V} (hx : region t x)
      (j : Fin 6) (hj : j ≠ 5) : x ≠ a j := by
    intro he
    subst x
    by_cases ht : t.val < 5
    · have hx' :
          ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧ C.vertexAt k = a j := by
        simpa [region, ht] using hx
      exact gap_avoids hx' j rfl
    · by_cases ht5 : t.val = 5
      · have hx1 : a j ∈ (B 1).interior := by
          simpa [region, ht, ht5] using hx
        exact (B 1).interior_not_on_cycle hx1 (ha j)
      · by_cases ht6 : t.val = 6
        · have hx2 : a j ∈ (B 2).interior := by
            simpa [region, ht, ht5, ht6] using hx
          exact (B 2).interior_not_on_cycle hx2 (ha j)
        · have he : a j = a 5 := by
            simpa [region, ht, ht5, ht6] using hx
          exact hj (a.injective he)

  have hcenterRegion (t : Fin 8) {x : V} (hx : region t x) :
      x ≠ T.center := by
    intro he
    subst x
    by_cases ht : t.val < 5
    · have hx' :
          ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧
            C.vertexAt k = T.center := by
        simpa [region, ht] using hx
      exact T.center_not_on_cycle (gap_on_cycle hx')
    · by_cases ht5 : t.val = 5
      · have hx1 : T.center ∈ (B 1).interior := by
          simpa [region, ht, ht5] using hx
        exact Set.disjoint_left.mp
          (Bridge.interiors_disjoint h10B) hx1 T.center_mem
      · by_cases ht6 : t.val = 6
        · have hx2 : T.center ∈ (B 2).interior := by
            simpa [region, ht, ht5, ht6] using hx
          exact Set.disjoint_left.mp
            (Bridge.interiors_disjoint h20B) hx2 T.center_mem
        · have he : T.center = a 5 := by
            simpa [region, ht, ht5, ht6] using hx
          exact T.center_not_on_cycle (he ▸ ha 5)

  have hc (i : Fin 6) : T.center ≠ a i := by
    intro h
    exact T.center_not_on_cycle (h.symm ▸ ha i)
  have h1R (j : Fin 3) : (1 : Fin 6) ≠ R j := by
    fin_cases j <;> decide
  have h3R (j : Fin 3) : (3 : Fin 6) ≠ R j := by
    fin_cases j <;> decide

  let b : Fin 3 ⊕ Fin 3 ↪ V :=
    { toFun := Sum.elim
        (Fin.cases T.center (Fin.cases (a 1) (fun _ => a 3)))
        (fun j => a (R j))
      inj' := by
        rintro (i | i) (j | j) h
        · fin_cases i <;> fin_cases j
          · rfl
          · change T.center = a 1 at h; exact (hc 1 h).elim
          · change T.center = a 3 at h; exact (hc 3 h).elim
          · change a 1 = T.center at h; exact (hc 1 h.symm).elim
          · rfl
          · change a 1 = a 3 at h
            exact (hne 1 3 (by decide) h).elim
          · change a 3 = T.center at h; exact (hc 3 h.symm).elim
          · change a 3 = a 1 at h
            exact (hne 3 1 (by decide) h).elim
          · rfl
        · fin_cases i
          · change T.center = a (R j) at h
            exact (hc (R j) h).elim
          · change a 1 = a (R j) at h
            exact (hne 1 (R j) (h1R j) h).elim
          · change a 3 = a (R j) at h
            exact (hne 3 (R j) (h3R j) h).elim
        · fin_cases j
          · change a (R i) = T.center at h
            exact (hc (R i) h.symm).elim
          · change a (R i) = a 1 at h
            exact (hne 1 (R i) (h1R i) h.symm).elim
          · change a (R i) = a 3 at h
            exact (hne 3 (R i) (h3R i) h.symm).elim
        · change a (R i) = a (R j) at h
          have hij : i = j := R.injective (a.injective h)
          subst j
          rfl }

  have hav (t : Fin 8) {x : V} (hx : region t x) :
      x ∉ Set.range b := by
    rintro ⟨k | k, hk⟩
    · fin_cases k
      · exact (hcenterRegion t hx) hk.symm
      · exact (hmark t hx 1 (by decide)) hk.symm
      · exact (hmark t hx 3 (by decide)) hk.symm
    · exact (hmark t hx (R k) (by fin_cases k <;> decide)) hk.symm

  have hTa (j : Fin 3) {x : V}
      (hx : x ∈ internalVertexSet (T.arm j)) :
      x ∉ Set.range b := by
    have hxI := T.mem_interior_of_mem_internalVertexSet_arm j hx
    rintro ⟨k | k, hk⟩
    · fin_cases k
      · exact hx.2.1 hk.symm
      · exact (B 0).interior_not_on_cycle hxI (hk ▸ ha 1)
      · exact (B 0).interior_not_on_cycle hxI (hk ▸ ha 3)
    · exact (B 0).interior_not_on_cycle hxI (hk ▸ ha (R k))

  have hqa (i : Fin 2) (j : Fin 3) {x : V}
      (hx : x ∈ internalVertexSet (q i j)) :
      x ∉ Set.range b := by
    obtain ⟨t, _, htx⟩ := hloc i j hx
    exact hav t htx

  have hTq (j : Fin 3) (i : Fin 2) (l : Fin 3) :
      Disjoint (internalVertexSet (T.arm j))
        (internalVertexSet (q i l)) := by
    apply Set.disjoint_left.mpr
    intro x hxT hxq
    obtain ⟨t, _, htx⟩ := hloc i l hxq
    exact hout t htx (T.support_mem j x hxT.1 hxT.2.2)

  have hqq (i k : Fin 2) (j l : Fin 3)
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
      exact Finset.disjoint_left.mp (hlabels i j k l hne') ht hu
    exact hdisj htu htx hux

  let p : ∀ i j : Fin 3,
      G.Walk (b (.inl i)) (b (.inr j)) :=
    Fin.cases T.arm
      (Fin.cases (q 0) (Fin.cases (q 1) (fun i => i.elim0)))

  refine ⟨Model.ofBipartitePaths b p ?_ ?_ ?_⟩
  · intro i j
    fin_cases i
    · exact T.arm_isPath j
    · exact hq 0 j
    · exact hq 1 j
  · intro i j x hx
    fin_cases i
    · exact hTa j hx
    · exact hqa 0 j hx
    · exact hqa 1 j hx
  · intro i j k l hne'
    fin_cases i <;> fin_cases k
    · exact Set.disjoint_left.mpr (fun x hx hy => hx.2.1
        (T.common_eq_center j l
          (fun h => hne' (by rw [h])) x hx.1 hy.1))
    · exact hTq j 0 l
    · exact hTq j 1 l
    · exact (hTq l 0 j).symm
    · exact hqq 0 0 j l (fun h => hne'
        (congrArg (fun t : Fin 2 × Fin 3 => (t.1.succ, t.2)) h))
    · exact hqq 0 1 j l (by
        intro h
        exact (show (0 : Fin 2) ≠ 1 by decide) (Prod.mk.inj h).1)
    · exact (hTq l 1 j).symm
    · exact hqq 1 0 j l (by
        intro h
        exact (show (1 : Fin 2) ≠ 0 by decide) (Prod.mk.inj h).1)
    · exact hqq 1 1 j l (fun h => hne'
        (congrArg (fun t : Fin 2 × Fin 3 => (t.1.succ, t.2)) h))

/-- Tripod at 1,3,5 with routes 0--3 and 2--4. -/
theorem hasTopologicalMinor_K33_of_six_point_tripod_135_03_24
    (f : Fin 6 ↪o Fin C.walk.length) (B : Fin 3 ↪ C.Bridge)
    (hT : ∀ j : Fin 3,
      C.vertexAt (f (![1, 3, 5] j)) ∈ (B 0).attachments)
    (h03 : C.vertexAt (f 0) ∈ (B 1).attachments ∧
      C.vertexAt (f 3) ∈ (B 1).attachments)
    (h24 : C.vertexAt (f 2) ∈ (B 2).attachments ∧
      C.vertexAt (f 4) ∈ (B 2).attachments) :
    HasTopologicalMinor G K33 := by
  classical
  let a : Fin 6 ↪ V := f.toEmbedding.trans C.vertexAt
  let R : Fin 3 ↪ Fin 6 := ⟨![1, 3, 5], by decide⟩
  let L : Fin 2 ↪ Fin 6 := ⟨![0, 2], by decide⟩
  have ha (i : Fin 6) : a i ∈ C.vertices := C.vertexAt_mem (f i)
  have hne (i j : Fin 6) (h : i ≠ j) : a i ≠ a j := a.injective.ne h
  obtain ⟨T⟩ := (B 0).exists_tripod (R.trans a) hT
  let P := (B 1).route h03.1 h03.2 (hne 0 3 (by decide))
  let Q := (B 2).route h24.1 h24.2 (hne 2 4 (by decide))
  let A01 := C.forwardArc (f 0) (f 1) (f.monotone (by decide))
  let A12 := C.forwardArc (f 1) (f 2) (f.monotone (by decide))
  let A23 := C.forwardArc (f 2) (f 3) (f.monotone (by decide))
  let A45 := C.forwardArc (f 4) (f 5) (f.monotone (by decide))
  let A50 := C.wrapArc (f 5) (f 0)

  have hQAmeet {x : V}
      (hxQ : x ∈ Q.walk.support) (hxA : x ∈ A45.support) :
      x = a 4 := by
    have hxC : x ∈ C.vertices := by
      obtain ⟨t, _, _, ht⟩ := C.mem_forwardArc_support _ hxA
      exact ht ▸ C.vertexAt_mem t
    rcases (Q.on_cycle_iff_endpoint hxQ).mp hxC with h | h
    · subst x
      obtain ⟨t, h4t, _, ht⟩ := C.mem_forwardArc_support _ hxA
      have ht2 : t = f 2 := by
        apply C.vertexAt.injective
        simpa [a] using ht
      subst t
      exact (not_le_of_gt
        (f.strictMono (show (2 : Fin 6) < 4 by decide)) h4t).elim
    · exact h

  have hQA : (Q.walk.append A45).IsPath := by
    apply Q.isPath.append_of_common_eq
      (C.forwardArc_isPath (f 4) (f 5) (f.monotone (by decide)))
    intro x hxQ hxA
    exact hQAmeet hxQ hxA

  let g : Fin 5 ↪ Fin 6 := ⟨![0, 1, 2, 4, 5], by decide⟩
  let region (t : Fin 8) (x : V) : Prop :=
    if ht : t.val < 5 then
      ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧ C.vertexAt k = x
    else if t.val = 5 then x ∈ (B 1).interior
    else if t.val = 6 then x ∈ (B 2).interior
    else x = a 4

  have gap_on_cycle {s : Fin 6} {x : V}
      (hx : ∃ k, C.Gap f s k ∧ C.vertexAt k = x) :
      x ∈ C.vertices := by
    obtain ⟨k, _, rfl⟩ := hx
    exact C.vertexAt_mem k

  have gap_avoids {s : Fin 6} {x : V}
      (hx : ∃ k, C.Gap f s k ∧ C.vertexAt k = x)
      (j : Fin 6) : x ≠ a j := by
    rintro rfl
    obtain ⟨k, hk, he⟩ := hx
    apply C.gap_avoids_marked f s j hk
    apply C.vertexAt.injective
    simpa [a] using he

  have h12B : B 1 ≠ B 2 :=
    fun h => (show (1 : Fin 3) ≠ 2 by decide) (B.injective h)
  have h10B : B 1 ≠ B 0 :=
    fun h => (show (1 : Fin 3) ≠ 0 by decide) (B.injective h)
  have h20B : B 2 ≠ B 0 :=
    fun h => (show (2 : Fin 3) ≠ 0 by decide) (B.injective h)

  have hdisj {t u : Fin 8} (htu : t ≠ u) {x : V}
      (htx : region t x) (hux : region u x) : False := by
    by_cases ht : t.val < 5
    · have htx' :
          ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧ C.vertexAt k = x := by
        simpa [region, ht] using htx
      by_cases hu : u.val < 5
      · have hux' :
            ∃ k, C.Gap f (g ⟨u.val, hu⟩) k ∧ C.vertexAt k = x := by
          simpa [region, hu] using hux
        obtain ⟨k, hk, hkx⟩ := htx'
        obtain ⟨l, hl, hlx⟩ := hux'
        have hkl : k = l := C.vertexAt.injective (hkx.trans hlx.symm)
        subst l
        have hgu : g ⟨t.val, ht⟩ ≠ g ⟨u.val, hu⟩ := by
          intro he
          have hv : t.val = u.val := by
            simpa using congrArg Fin.val (g.injective he)
          exact htu (Fin.ext hv)
        exact C.gap_disjoint f hgu hk hl
      · by_cases hu5 : u.val = 5
        · have huI : x ∈ (B 1).interior := by
            simpa [region, hu, hu5] using hux
          exact (B 1).interior_not_on_cycle huI (gap_on_cycle htx')
        · by_cases hu6 : u.val = 6
          · have huI : x ∈ (B 2).interior := by
              simpa [region, hu, hu5, hu6] using hux
            exact (B 2).interior_not_on_cycle huI (gap_on_cycle htx')
          · have hux' : x = a 4 := by
              simpa [region, hu, hu5, hu6] using hux
            exact (gap_avoids htx' 4) hux'
    · by_cases hu : u.val < 5
      · have hux' :
            ∃ k, C.Gap f (g ⟨u.val, hu⟩) k ∧ C.vertexAt k = x := by
          simpa [region, hu] using hux
        by_cases ht5 : t.val = 5
        · have htI : x ∈ (B 1).interior := by
            simpa [region, ht, ht5] using htx
          exact (B 1).interior_not_on_cycle htI (gap_on_cycle hux')
        · by_cases ht6 : t.val = 6
          · have htI : x ∈ (B 2).interior := by
              simpa [region, ht, ht5, ht6] using htx
            exact (B 2).interior_not_on_cycle htI (gap_on_cycle hux')
          · have htx' : x = a 4 := by
              simpa [region, ht, ht5, ht6] using htx
            exact (gap_avoids hux' 4) htx'
      · by_cases ht5 : t.val = 5
        · have htI : x ∈ (B 1).interior := by
            simpa [region, ht, ht5] using htx
          by_cases hu5 : u.val = 5
          · exact htu (Fin.ext (ht5.trans hu5.symm))
          · by_cases hu6 : u.val = 6
            · have huI : x ∈ (B 2).interior := by
                simpa [region, hu, hu5, hu6] using hux
              exact Set.disjoint_left.mp
                (Bridge.interiors_disjoint h12B) htI huI
            · have hux' : x = a 4 := by
                simpa [region, hu, hu5, hu6] using hux
              exact (B 1).interior_not_on_cycle htI
                (hux'.symm ▸ ha 4)
        · by_cases ht6 : t.val = 6
          · have htI : x ∈ (B 2).interior := by
              simpa [region, ht, ht5, ht6] using htx
            by_cases hu5 : u.val = 5
            · have huI : x ∈ (B 1).interior := by
                simpa [region, hu, hu5] using hux
              exact Set.disjoint_left.mp
                (Bridge.interiors_disjoint h12B).symm htI huI
            · by_cases hu6 : u.val = 6
              · exact htu (Fin.ext (ht6.trans hu6.symm))
              · have hux' : x = a 4 := by
                  simpa [region, hu, hu5, hu6] using hux
                exact (B 2).interior_not_on_cycle htI
                  (hux'.symm ▸ ha 4)
          · have htx' : x = a 4 := by
              simpa [region, ht, ht5, ht6] using htx
            by_cases hu5 : u.val = 5
            · have huI : x ∈ (B 1).interior := by
                simpa [region, hu, hu5] using hux
              exact (B 1).interior_not_on_cycle huI
                (htx'.symm ▸ ha 4)
            · by_cases hu6 : u.val = 6
              · have huI : x ∈ (B 2).interior := by
                  simpa [region, hu, hu5, hu6] using hux
                exact (B 2).interior_not_on_cycle huI
                  (htx'.symm ▸ ha 4)
              · have ht7 : t.val = 7 := by
                  have := t.isLt
                  omega
                have hu7 : u.val = 7 := by
                  have := u.isLt
                  omega
                exact htu (Fin.ext (ht7.trans hu7.symm))

  have hout (t : Fin 8) {x : V} (hx : region t x) :
      x ∉ (B 0).interior := by
    intro hx0
    by_cases ht : t.val < 5
    · have hx' :
          ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧ C.vertexAt k = x := by
        simpa [region, ht] using hx
      exact (B 0).interior_not_on_cycle hx0 (gap_on_cycle hx')
    · by_cases ht5 : t.val = 5
      · have hx1 : x ∈ (B 1).interior := by
          simpa [region, ht, ht5] using hx
        exact Set.disjoint_left.mp
          (Bridge.interiors_disjoint h10B) hx1 hx0
      · by_cases ht6 : t.val = 6
        · have hx2 : x ∈ (B 2).interior := by
            simpa [region, ht, ht5, ht6] using hx
          exact Set.disjoint_left.mp
            (Bridge.interiors_disjoint h20B) hx2 hx0
        · have he : x = a 4 := by
            simpa [region, ht, ht5, ht6] using hx
          exact (B 0).interior_not_on_cycle hx0 (he.symm ▸ ha 4)

  let q : ∀ i : Fin 2, ∀ j : Fin 3,
      G.Walk (a (L i)) (a (R j)) :=
    Fin.cases
      (Fin.cases A01
        (Fin.cases P.walk
          (Fin.cases A50.reverse (fun j => j.elim0))))
      (Fin.cases
        (Fin.cases A12.reverse
          (Fin.cases A23
            (Fin.cases (Q.walk.append A45) (fun j => j.elim0))))
        (fun i => i.elim0))

  let labels : Fin 2 → Fin 3 → Finset (Fin 8) :=
    ![![{0}, {5}, {4}], ![{1}, {2}, {3, 6, 7}]]

  have hlabels : ∀ i j k l, (i, j) ≠ (k, l) →
      Disjoint (labels i j) (labels k l) := by decide

  have hq (i : Fin 2) (j : Fin 3) : (q i j).IsPath := by
    fin_cases i <;> fin_cases j
    · exact C.forwardArc_isPath (f 0) (f 1) (f.monotone (by decide))
    · exact P.isPath
    · exact (C.wrapArc_isPath
        (f.strictMono (show (0 : Fin 6) < 5 by decide))).reverse
    · exact (C.forwardArc_isPath (f 1) (f 2)
        (f.monotone (by decide))).reverse
    · exact C.forwardArc_isPath (f 2) (f 3) (f.monotone (by decide))
    · exact hQA

  have hloc (i : Fin 2) (j : Fin 3) {x : V}
      (hx : x ∈ internalVertexSet (q i j)) :
      ∃ t ∈ labels i j, region t x := by
    fin_cases i <;> fin_cases j
    · change x ∈ internalVertexSet A01 at hx
      obtain ⟨k, h0k, hk1, hk⟩ := C.internal_forwardArc _ hx
      exact ⟨0, by simp [labels], by
        simpa [region, g, Gap] using
          (show ∃ t, C.Gap f 0 t ∧ C.vertexAt t = x from
            ⟨k, ⟨h0k, hk1⟩, hk⟩)⟩
    · change x ∈ internalVertexSet P.walk at hx
      exact ⟨5, by simp [labels], by
        simpa [region] using P.internal_mem x hx.1 hx.2.1 hx.2.2⟩
    · change x ∈ internalVertexSet A50.reverse at hx
      rw [internalVertexSet_reverse] at hx
      obtain ⟨k, hk, he⟩ := C.internal_wrapArc hx
      exact ⟨4, by simp [labels], by
        simpa [region, g, Gap] using
          (show ∃ t, C.Gap f 5 t ∧ C.vertexAt t = x from
            ⟨k, hk, he⟩)⟩
    · change x ∈ internalVertexSet A12.reverse at hx
      rw [internalVertexSet_reverse] at hx
      obtain ⟨k, h1k, hk2, hk⟩ := C.internal_forwardArc _ hx
      exact ⟨1, by simp [labels], by
        simpa [region, g, Gap] using
          (show ∃ t, C.Gap f 1 t ∧ C.vertexAt t = x from
            ⟨k, ⟨h1k, hk2⟩, hk⟩)⟩
    · change x ∈ internalVertexSet A23 at hx
      obtain ⟨k, h2k, hk3, hk⟩ := C.internal_forwardArc _ hx
      exact ⟨2, by simp [labels], by
        simpa [region, g, Gap] using
          (show ∃ t, C.Gap f 2 t ∧ C.vertexAt t = x from
            ⟨k, ⟨h2k, hk3⟩, hk⟩)⟩
    · change x ∈ internalVertexSet (Q.walk.append A45) at hx
      rcases (Walk.mem_support_append_iff _ _).mp hx.1 with hxQ | hxA
      · by_cases hx2 : x = a 2
        · exact (hx.2.1 hx2).elim
        by_cases hx4 : x = a 4
        · exact ⟨7, by simp [labels], by simpa [region] using hx4⟩
        exact ⟨6, by simp [labels], by
          simpa [region] using Q.internal_mem x hxQ hx2 hx4⟩
      · by_cases hx4 : x = a 4
        · exact ⟨7, by simp [labels], by simpa [region] using hx4⟩
        by_cases hx5 : x = a 5
        · exact (hx.2.2 hx5).elim
        have hxA' : x ∈ internalVertexSet A45 := ⟨hxA, hx4, hx5⟩
        obtain ⟨k, h4k, hk5, hk⟩ := C.internal_forwardArc _ hxA'
        exact ⟨3, by simp [labels], by
          simpa [region, g, Gap] using
            (show ∃ t, C.Gap f 4 t ∧ C.vertexAt t = x from
              ⟨k, ⟨h4k, hk5⟩, hk⟩)⟩

  have hmark (t : Fin 8) {x : V} (hx : region t x)
      (j : Fin 6) (hj : j ≠ 4) : x ≠ a j := by
    intro he
    subst x
    by_cases ht : t.val < 5
    · have hx' :
          ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧ C.vertexAt k = a j := by
        simpa [region, ht] using hx
      exact gap_avoids hx' j rfl
    · by_cases ht5 : t.val = 5
      · have hx1 : a j ∈ (B 1).interior := by
          simpa [region, ht, ht5] using hx
        exact (B 1).interior_not_on_cycle hx1 (ha j)
      · by_cases ht6 : t.val = 6
        · have hx2 : a j ∈ (B 2).interior := by
            simpa [region, ht, ht5, ht6] using hx
          exact (B 2).interior_not_on_cycle hx2 (ha j)
        · have he : a j = a 4 := by
            simpa [region, ht, ht5, ht6] using hx
          exact hj (a.injective he)

  have hcenterRegion (t : Fin 8) {x : V} (hx : region t x) :
      x ≠ T.center := by
    intro he
    subst x
    by_cases ht : t.val < 5
    · have hx' :
          ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧
            C.vertexAt k = T.center := by
        simpa [region, ht] using hx
      exact T.center_not_on_cycle (gap_on_cycle hx')
    · by_cases ht5 : t.val = 5
      · have hx1 : T.center ∈ (B 1).interior := by
          simpa [region, ht, ht5] using hx
        exact Set.disjoint_left.mp
          (Bridge.interiors_disjoint h10B) hx1 T.center_mem
      · by_cases ht6 : t.val = 6
        · have hx2 : T.center ∈ (B 2).interior := by
            simpa [region, ht, ht5, ht6] using hx
          exact Set.disjoint_left.mp
            (Bridge.interiors_disjoint h20B) hx2 T.center_mem
        · have he : T.center = a 4 := by
            simpa [region, ht, ht5, ht6] using hx
          exact T.center_not_on_cycle (he ▸ ha 4)

  have hc (i : Fin 6) : T.center ≠ a i := by
    intro h
    exact T.center_not_on_cycle (h.symm ▸ ha i)
  have h0R (j : Fin 3) : (0 : Fin 6) ≠ R j := by
    fin_cases j <;> decide
  have h2R (j : Fin 3) : (2 : Fin 6) ≠ R j := by
    fin_cases j <;> decide

  let b : Fin 3 ⊕ Fin 3 ↪ V :=
    { toFun := Sum.elim
        (Fin.cases T.center (Fin.cases (a 0) (fun _ => a 2)))
        (fun j => a (R j))
      inj' := by
        rintro (i | i) (j | j) h
        · fin_cases i <;> fin_cases j
          · rfl
          · change T.center = a 0 at h; exact (hc 0 h).elim
          · change T.center = a 2 at h; exact (hc 2 h).elim
          · change a 0 = T.center at h; exact (hc 0 h.symm).elim
          · rfl
          · change a 0 = a 2 at h
            exact (hne 0 2 (by decide) h).elim
          · change a 2 = T.center at h; exact (hc 2 h.symm).elim
          · change a 2 = a 0 at h
            exact (hne 2 0 (by decide) h).elim
          · rfl
        · fin_cases i
          · change T.center = a (R j) at h
            exact (hc (R j) h).elim
          · change a 0 = a (R j) at h
            exact (hne 0 (R j) (h0R j) h).elim
          · change a 2 = a (R j) at h
            exact (hne 2 (R j) (h2R j) h).elim
        · fin_cases j
          · change a (R i) = T.center at h
            exact (hc (R i) h.symm).elim
          · change a (R i) = a 0 at h
            exact (hne 0 (R i) (h0R i) h.symm).elim
          · change a (R i) = a 2 at h
            exact (hne 2 (R i) (h2R i) h.symm).elim
        · change a (R i) = a (R j) at h
          have hij : i = j := R.injective (a.injective h)
          subst j
          rfl }

  have hav (t : Fin 8) {x : V} (hx : region t x) :
      x ∉ Set.range b := by
    rintro ⟨k | k, hk⟩
    · fin_cases k
      · exact (hcenterRegion t hx) hk.symm
      · exact (hmark t hx 0 (by decide)) hk.symm
      · exact (hmark t hx 2 (by decide)) hk.symm
    · exact (hmark t hx (R k) (by fin_cases k <;> decide)) hk.symm

  have hTa (j : Fin 3) {x : V}
      (hx : x ∈ internalVertexSet (T.arm j)) :
      x ∉ Set.range b := by
    have hxI := T.mem_interior_of_mem_internalVertexSet_arm j hx
    rintro ⟨k | k, hk⟩
    · fin_cases k
      · exact hx.2.1 hk.symm
      · exact (B 0).interior_not_on_cycle hxI (hk ▸ ha 0)
      · exact (B 0).interior_not_on_cycle hxI (hk ▸ ha 2)
    · exact (B 0).interior_not_on_cycle hxI (hk ▸ ha (R k))

  have hqa (i : Fin 2) (j : Fin 3) {x : V}
      (hx : x ∈ internalVertexSet (q i j)) :
      x ∉ Set.range b := by
    obtain ⟨t, _, htx⟩ := hloc i j hx
    exact hav t htx

  have hTq (j : Fin 3) (i : Fin 2) (l : Fin 3) :
      Disjoint (internalVertexSet (T.arm j))
        (internalVertexSet (q i l)) := by
    apply Set.disjoint_left.mpr
    intro x hxT hxq
    obtain ⟨t, _, htx⟩ := hloc i l hxq
    exact hout t htx (T.support_mem j x hxT.1 hxT.2.2)

  have hqq (i k : Fin 2) (j l : Fin 3)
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
      exact Finset.disjoint_left.mp (hlabels i j k l hne') ht hu
    exact hdisj htu htx hux

  let p : ∀ i j : Fin 3,
      G.Walk (b (.inl i)) (b (.inr j)) :=
    Fin.cases T.arm
      (Fin.cases (q 0) (Fin.cases (q 1) (fun i => i.elim0)))

  refine ⟨Model.ofBipartitePaths b p ?_ ?_ ?_⟩
  · intro i j
    fin_cases i
    · exact T.arm_isPath j
    · exact hq 0 j
    · exact hq 1 j
  · intro i j x hx
    fin_cases i
    · exact hTa j hx
    · exact hqa 0 j hx
    · exact hqa 1 j hx
  · intro i j k l hne'
    fin_cases i <;> fin_cases k
    · exact Set.disjoint_left.mpr (fun x hx hy => hx.2.1
        (T.common_eq_center j l
          (fun h => hne' (by rw [h])) x hx.1 hy.1))
    · exact hTq j 0 l
    · exact hTq j 1 l
    · exact (hTq l 0 j).symm
    · exact hqq 0 0 j l (fun h => hne'
        (congrArg (fun t : Fin 2 × Fin 3 => (t.1.succ, t.2)) h))
    · exact hqq 0 1 j l (by
        intro h
        exact (show (0 : Fin 2) ≠ 1 by decide) (Prod.mk.inj h).1)
    · exact (hTq l 1 j).symm
    · exact hqq 1 0 j l (by
        intro h
        exact (show (1 : Fin 2) ≠ 0 by decide) (Prod.mk.inj h).1)
    · exact hqq 1 1 j l (fun h => hne'
        (congrArg (fun t : Fin 2 × Fin 3 => (t.1.succ, t.2)) h))

/-- The `E₂ S₀ S₁` residual sector always contains `K₃,₃`. -/
@[deprecated_arg hij _hij (since := "2026-12-07")]
theorem hasTopologicalMinor_K33_of_six_point_sector_2
    (D : Fin 3 ↪ C.Bridge)
    {i j k l r s : Fin C.walk.length}
    (_hij : i < j) (hjk : j < k) (hkl : k < l)
    (hi0 : C.vertexAt i ∈ (D 0).attachments)
    (hk0 : C.vertexAt k ∈ (D 0).attachments)
    (hj1 : C.vertexAt j ∈ (D 1).attachments)
    (hl1 : C.vertexAt l ∈ (D 1).attachments)
    (hk2 : C.vertexAt k ∈ (D 2).attachments)
    (hr2 : C.vertexAt r ∈ (D 2).attachments)
    (hs2 : C.vertexAt s ∈ (D 2).attachments)
    (hr : r < i ∨ l < r)
    (his : i < s) (hsj : s < j) :
    HasTopologicalMinor G K33 := by
  classical
  let e : Fin 3 ↪ Fin 3 := ⟨![2, 0, 1], by decide⟩
  rcases hr with hri | hlr
  · let w : Fin 6 → Fin C.walk.length := ![r, i, s, j, k, l]
    have hw : StrictMono w := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro t
      fin_cases t
      · exact hri
      · exact his
      · exact hsj
      · exact hjk
      · exact hkl
    let f : Fin 6 ↪o Fin C.walk.length := OrderEmbedding.ofStrictMono w hw
    apply C.hasTopologicalMinor_K33_of_six_point_tripod_024_14_35
      f (e.trans D)
    · intro t
      fin_cases t
      · simpa [f, w, e] using hr2
      · simpa [f, w, e] using hs2
      · simpa [f, w, e] using hk2
    · exact ⟨by simpa [f, w, e] using hi0,
        by simpa [f, w, e] using hk0⟩
    · exact ⟨by simpa [f, w, e] using hj1,
        by simpa [f, w, e] using hl1⟩
  · let w : Fin 6 → Fin C.walk.length := ![i, s, j, k, l, r]
    have hw : StrictMono w := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro t
      fin_cases t
      · exact his
      · exact hsj
      · exact hjk
      · exact hkl
      · exact hlr
    let f : Fin 6 ↪o Fin C.walk.length := OrderEmbedding.ofStrictMono w hw
    apply C.hasTopologicalMinor_K33_of_six_point_tripod_135_03_24
      f (e.trans D)
    · intro t
      fin_cases t
      · simpa [f, w, e] using hs2
      · simpa [f, w, e] using hk2
      · simpa [f, w, e] using hr2
    · exact ⟨by simpa [f, w, e] using hi0,
        by simpa [f, w, e] using hk0⟩
    · exact ⟨by simpa [f, w, e] using hj1,
        by simpa [f, w, e] using hl1⟩

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor

variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-- Six ordered vertices with a tripod at 1,3,5 and routes 0--4, 2--5
contain a subdivision of `K₃,₃`. -/
theorem hasTopologicalMinor_K33_of_six_point_tripod_135_04_25
    (f : Fin 6 ↪o Fin C.walk.length) (B : Fin 3 ↪ C.Bridge)
    (hT : ∀ j : Fin 3,
      C.vertexAt (f (![1, 3, 5] j)) ∈ (B 0).attachments)
    (h04 : C.vertexAt (f 0) ∈ (B 1).attachments ∧
      C.vertexAt (f 4) ∈ (B 1).attachments)
    (h25 : C.vertexAt (f 2) ∈ (B 2).attachments ∧
      C.vertexAt (f 5) ∈ (B 2).attachments) :
    HasTopologicalMinor G K33 := by
  classical
  let a : Fin 6 ↪ V := f.toEmbedding.trans C.vertexAt
  let R : Fin 3 ↪ Fin 6 := ⟨![1, 3, 5], by decide⟩
  let L : Fin 2 ↪ Fin 6 := ⟨![0, 2], by decide⟩
  have ha (i : Fin 6) : a i ∈ C.vertices := C.vertexAt_mem (f i)
  have hne (i j : Fin 6) (h : i ≠ j) : a i ≠ a j :=
    a.injective.ne h

  obtain ⟨T⟩ := (B 0).exists_tripod (R.trans a) hT
  let P := (B 1).route h04.1 h04.2 (hne 0 4 (by decide))
  let Q := (B 2).route h25.1 h25.2 (hne 2 5 (by decide))
  let A01 := C.forwardArc (f 0) (f 1) (f.monotone (by decide))
  let A12 := C.forwardArc (f 1) (f 2) (f.monotone (by decide))
  let A23 := C.forwardArc (f 2) (f 3) (f.monotone (by decide))
  let A34 := C.forwardArc (f 3) (f 4) (f.monotone (by decide))
  let A50 := C.wrapArc (f 5) (f 0)

  have hPAmeet {x : V}
      (hxP : x ∈ P.walk.support) (hxA : x ∈ A34.reverse.support) :
      x = a 4 := by
    have hxA' : x ∈ A34.support := by
      simpa only [Walk.support_reverse, List.mem_reverse] using hxA
    have hxC : x ∈ C.vertices := by
      obtain ⟨t, _, _, ht⟩ := C.mem_forwardArc_support _ hxA'
      exact ht ▸ C.vertexAt_mem t
    rcases (P.on_cycle_iff_endpoint hxP).mp hxC with h | h
    · subst x
      obtain ⟨t, h3t, _, ht⟩ := C.mem_forwardArc_support _ hxA'
      have ht0 : t = f 0 := by
        apply C.vertexAt.injective
        simpa [a] using ht
      subst t
      exact (not_le_of_gt
        (f.strictMono (show (0 : Fin 6) < 3 by decide)) h3t).elim
    · exact h

  have hPA : (P.walk.append A34.reverse).IsPath := by
    apply P.isPath.append_of_common_eq
      (C.forwardArc_isPath (f 3) (f 4)
        (f.monotone (by decide))).reverse
    intro x hxP hxA
    exact hPAmeet hxP hxA

  let g : Fin 5 ↪ Fin 6 := ⟨![0, 1, 2, 3, 5], by decide⟩
  let region (t : Fin 8) (x : V) : Prop :=
    if ht : t.val < 5 then
      ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧ C.vertexAt k = x
    else if t.val = 5 then x ∈ (B 1).interior
    else if t.val = 6 then x ∈ (B 2).interior
    else x = a 4

  have gap_on_cycle {s : Fin 6} {x : V}
      (hx : ∃ k, C.Gap f s k ∧ C.vertexAt k = x) :
      x ∈ C.vertices := by
    obtain ⟨k, _, rfl⟩ := hx
    exact C.vertexAt_mem k

  have gap_avoids {s : Fin 6} {x : V}
      (hx : ∃ k, C.Gap f s k ∧ C.vertexAt k = x)
      (j : Fin 6) : x ≠ a j := by
    rintro rfl
    obtain ⟨k, hk, he⟩ := hx
    apply C.gap_avoids_marked f s j hk
    apply C.vertexAt.injective
    simpa [a] using he

  have h12B : B 1 ≠ B 2 :=
    fun h => (show (1 : Fin 3) ≠ 2 by decide) (B.injective h)
  have h10B : B 1 ≠ B 0 :=
    fun h => (show (1 : Fin 3) ≠ 0 by decide) (B.injective h)
  have h20B : B 2 ≠ B 0 :=
    fun h => (show (2 : Fin 3) ≠ 0 by decide) (B.injective h)

  have hdisj {t u : Fin 8} (htu : t ≠ u) {x : V}
      (htx : region t x) (hux : region u x) : False := by
    by_cases ht : t.val < 5
    · have htx' :
          ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧ C.vertexAt k = x := by
        simpa [region, ht] using htx
      by_cases hu : u.val < 5
      · have hux' :
            ∃ k, C.Gap f (g ⟨u.val, hu⟩) k ∧ C.vertexAt k = x := by
          simpa [region, hu] using hux
        obtain ⟨k, hk, hkx⟩ := htx'
        obtain ⟨l, hl, hlx⟩ := hux'
        have hkl : k = l := C.vertexAt.injective (hkx.trans hlx.symm)
        subst l
        have hgu : g ⟨t.val, ht⟩ ≠ g ⟨u.val, hu⟩ := by
          intro he
          have hv : t.val = u.val := by
            simpa using congrArg Fin.val (g.injective he)
          exact htu (Fin.ext hv)
        exact C.gap_disjoint f hgu hk hl
      · by_cases hu5 : u.val = 5
        · have huI : x ∈ (B 1).interior := by
            simpa [region, hu, hu5] using hux
          exact (B 1).interior_not_on_cycle huI (gap_on_cycle htx')
        · by_cases hu6 : u.val = 6
          · have huI : x ∈ (B 2).interior := by
              simpa [region, hu, hu5, hu6] using hux
            exact (B 2).interior_not_on_cycle huI (gap_on_cycle htx')
          · have hux' : x = a 4 := by
              simpa [region, hu, hu5, hu6] using hux
            exact (gap_avoids htx' 4) hux'
    · by_cases hu : u.val < 5
      · have hux' :
            ∃ k, C.Gap f (g ⟨u.val, hu⟩) k ∧ C.vertexAt k = x := by
          simpa [region, hu] using hux
        by_cases ht5 : t.val = 5
        · have htI : x ∈ (B 1).interior := by
            simpa [region, ht, ht5] using htx
          exact (B 1).interior_not_on_cycle htI (gap_on_cycle hux')
        · by_cases ht6 : t.val = 6
          · have htI : x ∈ (B 2).interior := by
              simpa [region, ht, ht5, ht6] using htx
            exact (B 2).interior_not_on_cycle htI (gap_on_cycle hux')
          · have htx' : x = a 4 := by
              simpa [region, ht, ht5, ht6] using htx
            exact (gap_avoids hux' 4) htx'
      · by_cases ht5 : t.val = 5
        · have htI : x ∈ (B 1).interior := by
            simpa [region, ht, ht5] using htx
          by_cases hu5 : u.val = 5
          · exact htu (Fin.ext (ht5.trans hu5.symm))
          · by_cases hu6 : u.val = 6
            · have huI : x ∈ (B 2).interior := by
                simpa [region, hu, hu5, hu6] using hux
              exact Set.disjoint_left.mp
                (Bridge.interiors_disjoint h12B) htI huI
            · have hux' : x = a 4 := by
                simpa [region, hu, hu5, hu6] using hux
              exact (B 1).interior_not_on_cycle htI
                (hux'.symm ▸ ha 4)
        · by_cases ht6 : t.val = 6
          · have htI : x ∈ (B 2).interior := by
              simpa [region, ht, ht5, ht6] using htx
            by_cases hu5 : u.val = 5
            · have huI : x ∈ (B 1).interior := by
                simpa [region, hu, hu5] using hux
              exact Set.disjoint_left.mp
                (Bridge.interiors_disjoint h12B).symm htI huI
            · by_cases hu6 : u.val = 6
              · exact htu (Fin.ext (ht6.trans hu6.symm))
              · have hux' : x = a 4 := by
                  simpa [region, hu, hu5, hu6] using hux
                exact (B 2).interior_not_on_cycle htI
                  (hux'.symm ▸ ha 4)
          · have htx' : x = a 4 := by
              simpa [region, ht, ht5, ht6] using htx
            by_cases hu5 : u.val = 5
            · have huI : x ∈ (B 1).interior := by
                simpa [region, hu, hu5] using hux
              exact (B 1).interior_not_on_cycle huI
                (htx'.symm ▸ ha 4)
            · by_cases hu6 : u.val = 6
              · have huI : x ∈ (B 2).interior := by
                  simpa [region, hu, hu5, hu6] using hux
                exact (B 2).interior_not_on_cycle huI
                  (htx'.symm ▸ ha 4)
              · have ht7 : t.val = 7 := by
                  have := t.isLt
                  omega
                have hu7 : u.val = 7 := by
                  have := u.isLt
                  omega
                exact htu (Fin.ext (ht7.trans hu7.symm))

  have hout (t : Fin 8) {x : V} (hx : region t x) :
      x ∉ (B 0).interior := by
    intro hx0
    by_cases ht : t.val < 5
    · have hx' :
          ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧ C.vertexAt k = x := by
        simpa [region, ht] using hx
      exact (B 0).interior_not_on_cycle hx0 (gap_on_cycle hx')
    · by_cases ht5 : t.val = 5
      · have hx1 : x ∈ (B 1).interior := by
          simpa [region, ht, ht5] using hx
        exact Set.disjoint_left.mp
          (Bridge.interiors_disjoint h10B) hx1 hx0
      · by_cases ht6 : t.val = 6
        · have hx2 : x ∈ (B 2).interior := by
            simpa [region, ht, ht5, ht6] using hx
          exact Set.disjoint_left.mp
            (Bridge.interiors_disjoint h20B) hx2 hx0
        · have he : x = a 4 := by
            simpa [region, ht, ht5, ht6] using hx
          exact (B 0).interior_not_on_cycle hx0 (he.symm ▸ ha 4)

  /- The six non-tripod paths form the remaining two rows of K₃,₃. -/
  let q : ∀ i : Fin 2, ∀ j : Fin 3,
      G.Walk (a (L i)) (a (R j)) :=
    Fin.cases
      (Fin.cases A01
        (Fin.cases (P.walk.append A34.reverse)
          (Fin.cases A50.reverse (fun j => j.elim0))))
      (Fin.cases
        (Fin.cases A12.reverse
          (Fin.cases A23
            (Fin.cases Q.walk (fun j => j.elim0))))
        (fun i => i.elim0))

  let labels : Fin 2 → Fin 3 → Finset (Fin 8) :=
    ![![{0}, {3, 5, 7}, {4}], ![{1}, {2}, {6}]]

  have hlabels : ∀ i j k l, (i, j) ≠ (k, l) →
      Disjoint (labels i j) (labels k l) := by decide

  have hq (i : Fin 2) (j : Fin 3) : (q i j).IsPath := by
    fin_cases i <;> fin_cases j
    · exact C.forwardArc_isPath (f 0) (f 1)
        (f.monotone (by decide))
    · exact hPA
    · exact (C.wrapArc_isPath
        (f.strictMono (show (0 : Fin 6) < 5 by decide))).reverse
    · exact (C.forwardArc_isPath (f 1) (f 2)
        (f.monotone (by decide))).reverse
    · exact C.forwardArc_isPath (f 2) (f 3)
        (f.monotone (by decide))
    · exact Q.isPath

  have hloc (i : Fin 2) (j : Fin 3) {x : V}
      (hx : x ∈ internalVertexSet (q i j)) :
      ∃ t ∈ labels i j, region t x := by
    fin_cases i <;> fin_cases j

    · change x ∈ internalVertexSet A01 at hx
      obtain ⟨k, h0k, hk1, hk⟩ := C.internal_forwardArc _ hx
      refine ⟨0, by simp [labels], ?_⟩
      simpa [region, g, Gap] using
        (show ∃ t, C.Gap f 0 t ∧ C.vertexAt t = x from
          ⟨k, ⟨h0k, hk1⟩, hk⟩)

    · change x ∈ internalVertexSet (P.walk.append A34.reverse) at hx
      rcases (Walk.mem_support_append_iff _ _).mp hx.1 with hxP | hxA
      · by_cases hx0 : x = a 0
        · exact (hx.2.1 hx0).elim
        by_cases hx4 : x = a 4
        · exact ⟨7, by simp [labels], by simpa [region] using hx4⟩
        refine ⟨5, by simp [labels], ?_⟩
        simpa [region] using P.internal_mem x hxP hx0 hx4
      · by_cases hx4 : x = a 4
        · exact ⟨7, by simp [labels], by simpa [region] using hx4⟩
        by_cases hx3 : x = a 3
        · exact (hx.2.2 hx3).elim
        have hxA' : x ∈ A34.support := by
          simpa only [Walk.support_reverse, List.mem_reverse] using hxA
        have hxAI : x ∈ internalVertexSet A34 :=
          ⟨hxA', hx3, hx4⟩
        obtain ⟨k, h3k, hk4, hk⟩ := C.internal_forwardArc _ hxAI
        refine ⟨3, by simp [labels], ?_⟩
        simpa [region, g, Gap] using
          (show ∃ t, C.Gap f 3 t ∧ C.vertexAt t = x from
            ⟨k, ⟨h3k, hk4⟩, hk⟩)

    · change x ∈ internalVertexSet A50.reverse at hx
      rw [internalVertexSet_reverse] at hx
      obtain ⟨k, hk, he⟩ := C.internal_wrapArc hx
      refine ⟨4, by simp [labels], ?_⟩
      simpa [region, g, Gap] using
        (show ∃ t, C.Gap f 5 t ∧ C.vertexAt t = x from
          ⟨k, hk, he⟩)

    · change x ∈ internalVertexSet A12.reverse at hx
      rw [internalVertexSet_reverse] at hx
      obtain ⟨k, h1k, hk2, hk⟩ := C.internal_forwardArc _ hx
      refine ⟨1, by simp [labels], ?_⟩
      simpa [region, g, Gap] using
        (show ∃ t, C.Gap f 1 t ∧ C.vertexAt t = x from
          ⟨k, ⟨h1k, hk2⟩, hk⟩)

    · change x ∈ internalVertexSet A23 at hx
      obtain ⟨k, h2k, hk3, hk⟩ := C.internal_forwardArc _ hx
      refine ⟨2, by simp [labels], ?_⟩
      simpa [region, g, Gap] using
        (show ∃ t, C.Gap f 2 t ∧ C.vertexAt t = x from
          ⟨k, ⟨h2k, hk3⟩, hk⟩)

    · change x ∈ internalVertexSet Q.walk at hx
      refine ⟨6, by simp [labels], ?_⟩
      simpa [region] using Q.internal_mem x hx.1 hx.2.1 hx.2.2

  have hmark (t : Fin 8) {x : V} (hx : region t x)
      (j : Fin 6) (hj : j ≠ 4) : x ≠ a j := by
    intro he
    subst x
    by_cases ht : t.val < 5
    · have hx' :
          ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧ C.vertexAt k = a j := by
        simpa [region, ht] using hx
      exact gap_avoids hx' j rfl
    · by_cases ht5 : t.val = 5
      · have hx1 : a j ∈ (B 1).interior := by
          simpa [region, ht, ht5] using hx
        exact (B 1).interior_not_on_cycle hx1 (ha j)
      · by_cases ht6 : t.val = 6
        · have hx2 : a j ∈ (B 2).interior := by
            simpa [region, ht, ht5, ht6] using hx
          exact (B 2).interior_not_on_cycle hx2 (ha j)
        · have he : a j = a 4 := by
            simpa [region, ht, ht5, ht6] using hx
          exact hj (a.injective he)

  have hcenterRegion (t : Fin 8) {x : V} (hx : region t x) :
      x ≠ T.center := by
    intro he
    subst x
    by_cases ht : t.val < 5
    · have hx' :
          ∃ k, C.Gap f (g ⟨t.val, ht⟩) k ∧
            C.vertexAt k = T.center := by
        simpa [region, ht] using hx
      exact T.center_not_on_cycle (gap_on_cycle hx')
    · by_cases ht5 : t.val = 5
      · have hx1 : T.center ∈ (B 1).interior := by
          simpa [region, ht, ht5] using hx
        exact Set.disjoint_left.mp
          (Bridge.interiors_disjoint h10B) hx1 T.center_mem
      · by_cases ht6 : t.val = 6
        · have hx2 : T.center ∈ (B 2).interior := by
            simpa [region, ht, ht5, ht6] using hx
          exact Set.disjoint_left.mp
            (Bridge.interiors_disjoint h20B) hx2 T.center_mem
        · have he : T.center = a 4 := by
            simpa [region, ht, ht5, ht6] using hx
          exact T.center_not_on_cycle (he ▸ ha 4)

  have hc (i : Fin 6) : T.center ≠ a i := by
    intro h
    exact T.center_not_on_cycle (h.symm ▸ ha i)

  have h0R (j : Fin 3) : (0 : Fin 6) ≠ R j := by
    fin_cases j <;> decide

  have h2R (j : Fin 3) : (2 : Fin 6) ≠ R j := by
    fin_cases j <;> decide

  let b : Fin 3 ⊕ Fin 3 ↪ V :=
    { toFun := Sum.elim
        (Fin.cases T.center (Fin.cases (a 0) (fun _ => a 2)))
        (fun j => a (R j))
      inj' := by
        rintro (i | i) (j | j) h
        · fin_cases i <;> fin_cases j
          · rfl
          · change T.center = a 0 at h
            exact (hc 0 h).elim
          · change T.center = a 2 at h
            exact (hc 2 h).elim
          · change a 0 = T.center at h
            exact (hc 0 h.symm).elim
          · rfl
          · change a 0 = a 2 at h
            exact (hne 0 2 (by decide) h).elim
          · change a 2 = T.center at h
            exact (hc 2 h.symm).elim
          · change a 2 = a 0 at h
            exact (hne 2 0 (by decide) h).elim
          · rfl
        · fin_cases i
          · change T.center = a (R j) at h
            exact (hc (R j) h).elim
          · change a 0 = a (R j) at h
            exact (hne 0 (R j) (h0R j) h).elim
          · change a 2 = a (R j) at h
            exact (hne 2 (R j) (h2R j) h).elim
        · fin_cases j
          · change a (R i) = T.center at h
            exact (hc (R i) h.symm).elim
          · change a (R i) = a 0 at h
            exact (hne 0 (R i) (h0R i) h.symm).elim
          · change a (R i) = a 2 at h
            exact (hne 2 (R i) (h2R i) h.symm).elim
        · change a (R i) = a (R j) at h
          have hij : i = j := R.injective (a.injective h)
          subst j
          rfl }

  have hav (t : Fin 8) {x : V} (hx : region t x) :
      x ∉ Set.range b := by
    rintro ⟨k | k, hk⟩
    · fin_cases k
      · exact (hcenterRegion t hx) hk.symm
      · exact (hmark t hx 0 (by decide)) hk.symm
      · exact (hmark t hx 2 (by decide)) hk.symm
    · exact (hmark t hx (R k) (by fin_cases k <;> decide)) hk.symm

  have hTa (j : Fin 3) {x : V}
      (hx : x ∈ internalVertexSet (T.arm j)) :
      x ∉ Set.range b := by
    have hxI := T.mem_interior_of_mem_internalVertexSet_arm j hx
    rintro ⟨k | k, hk⟩
    · fin_cases k
      · exact hx.2.1 hk.symm
      · exact (B 0).interior_not_on_cycle hxI (hk ▸ ha 0)
      · exact (B 0).interior_not_on_cycle hxI (hk ▸ ha 2)
    · exact (B 0).interior_not_on_cycle hxI (hk ▸ ha (R k))

  have hqa (i : Fin 2) (j : Fin 3) {x : V}
      (hx : x ∈ internalVertexSet (q i j)) :
      x ∉ Set.range b := by
    obtain ⟨t, _, htx⟩ := hloc i j hx
    exact hav t htx

  have hTq (j : Fin 3) (i : Fin 2) (l : Fin 3) :
      Disjoint (internalVertexSet (T.arm j))
        (internalVertexSet (q i l)) := by
    apply Set.disjoint_left.mpr
    intro x hxT hxq
    obtain ⟨t, _, htx⟩ := hloc i l hxq
    exact hout t htx (T.support_mem j x hxT.1 hxT.2.2)

  have hqq (i k : Fin 2) (j l : Fin 3)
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

  let p : ∀ i j : Fin 3,
      G.Walk (b (.inl i)) (b (.inr j)) :=
    Fin.cases T.arm
      (Fin.cases (q 0) (Fin.cases (q 1) (fun i => i.elim0)))

  refine ⟨Model.ofBipartitePaths b p ?_ ?_ ?_⟩
  · intro i j
    fin_cases i
    · exact T.arm_isPath j
    · exact hq 0 j
    · exact hq 1 j

  · intro i j x hx
    fin_cases i
    · exact hTa j hx
    · exact hqa 0 j hx
    · exact hqa 1 j hx

  · intro i j k l hne'
    fin_cases i <;> fin_cases k
    · exact Set.disjoint_left.mpr (fun x hx hy => hx.2.1
        (T.common_eq_center j l
          (fun h => hne' (by rw [h])) x hx.1 hy.1))
    · exact hTq j 0 l
    · exact hTq j 1 l
    · exact (hTq l 0 j).symm
    · exact hqq 0 0 j l (fun h => hne'
        (congrArg (fun t : Fin 2 × Fin 3 => (t.1.succ, t.2)) h))
    · exact hqq 0 1 j l (by
        intro h
        exact (show (0 : Fin 2) ≠ 1 by decide) (Prod.mk.inj h).1)
    · exact (hTq l 1 j).symm
    · exact hqq 1 0 j l (by
        intro h
        exact (show (1 : Fin 2) ≠ 0 by decide) (Prod.mk.inj h).1)
    · exact hqq 1 1 j l (fun h => hne'
        (congrArg (fun t : Fin 2 × Fin 3 => (t.1.succ, t.2)) h))

/-- The final `E₃ S₁ S₂` residual sector contains `K₃,₃`. -/
theorem hasTopologicalMinor_K33_of_six_point_sector_3
    (D : Fin 3 ↪ C.Bridge)
    {i j k l r s : Fin C.walk.length}
    (hir : i < r) (hrj : r < j)
    (hjs : j < s) (hsk : s < k) (hkl : k < l)
    (hi0 : C.vertexAt i ∈ (D 0).attachments)
    (hk0 : C.vertexAt k ∈ (D 0).attachments)
    (hj1 : C.vertexAt j ∈ (D 1).attachments)
    (hl1 : C.vertexAt l ∈ (D 1).attachments)
    (hl2 : C.vertexAt l ∈ (D 2).attachments)
    (hr2 : C.vertexAt r ∈ (D 2).attachments)
    (hs2 : C.vertexAt s ∈ (D 2).attachments) :
    HasTopologicalMinor G K33 := by
  classical
  let w : Fin 6 → Fin C.walk.length := ![i, r, j, s, k, l]
  have hw : StrictMono w := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro t
    fin_cases t
    · exact hir
    · exact hrj
    · exact hjs
    · exact hsk
    · exact hkl
  let f : Fin 6 ↪o Fin C.walk.length :=
    OrderEmbedding.ofStrictMono w hw
  let e : Fin 3 ↪ Fin 3 := ⟨![2, 0, 1], by decide⟩

  apply C.hasTopologicalMinor_K33_of_six_point_tripod_135_04_25
    f (e.trans D)
  · intro t
    fin_cases t
    · simpa [f, w, e] using hr2
    · simpa [f, w, e] using hs2
    · simpa [f, w, e] using hl2
  · exact ⟨by simpa [f, w, e] using hi0,
      by simpa [f, w, e] using hk0⟩
  · exact ⟨by simpa [f, w, e] using hj1,
      by simpa [f, w, e] using hl1⟩

/-- Every triangle of pairwise alternating bridges contains a subdivision
of `K₅` or `K₃,₃`. This closes the overlapping case as well as the
pairwise-disjoint case. -/
theorem hasTopologicalMinor_K5_or_K33_of_all_alternating_triangle
    (B : Fin 3 ↪ C.Bridge)
    (hAlt : ∀ i j, i ≠ j →
      C.Alternates (B i).attachments (B j).attachments) :
    HasTopologicalMinor G K5 ∨ HasTopologicalMinor G K33 := by
  classical

  rcases
      C.obstruction_or_noninterleaving_overlap_of_all_alternating_triangle
        B hAlt with
    hObs | ⟨hOverlap, h0, h1, h2⟩
  · exact hObs

  rcases
      C.hasTopologicalMinor_K33_or_six_point_sector_of_noninterleaving_overlap
        B hAlt hOverlap h0 h1 h2 with
    hK33 |
      ⟨D, i, j, k, l, hij, hjk, hkl,
        hi0, hk0, hj1, hl1, hSector⟩
  · exact Or.inr hK33

  rcases hSector with hS0 | hS1 | hS2 | hS3

  · obtain ⟨r, s, hi2, hr2, hjr, hrk, hs2, hks, hsl⟩ := hS0
    exact Or.inr
      (C.hasTopologicalMinor_K33_of_six_point_sector_0
        D hij hjr hrk hks hsl
        hi0 hk0 hj1 hl1 hi2 hr2 hs2)

  · obtain ⟨r, s, hj2, hr2, hkr, hrl, hs2, hs⟩ := hS1
    exact Or.inr
      (C.hasTopologicalMinor_K33_of_six_point_sector_1
        D hij hjk hkr hrl
        hi0 hk0 hj1 hl1 hj2 hr2 hs2 hs)

  · obtain ⟨r, s, hk2, hr2, hrange, hs2, his, hsj⟩ := hS2
    exact Or.inr
      (C.hasTopologicalMinor_K33_of_six_point_sector_2
        D hij hjk hkl
        hi0 hk0 hj1 hl1 hk2 hr2 hs2 hrange his hsj)

  · obtain ⟨r, s, hl2, hr2, hir, hrj, hs2, hjs, hsk⟩ := hS3
    exact Or.inr
      (C.hasTopologicalMinor_K33_of_six_point_sector_3
        D hir hrj hjs hsk hkl
        hi0 hk0 hj1 hl1 hl2 hr2 hs2)

/-- Every conflict triangle contains a subdivision of `K₅` or `K₃,₃`. -/
theorem hasTopologicalMinor_K5_or_K33_of_conflict_triangle
    (B : Fin 3 ↪ C.Bridge)
    (hconf : ∀ i j, i ≠ j → (B i).Conflicts (B j)) :
    HasTopologicalMinor G K5 ∨ HasTopologicalMinor G K33 := by
  classical
  by_cases hAlt :
      ∀ i j, i ≠ j →
        C.Alternates (B i).attachments (B j).attachments
  · exact C.hasTopologicalMinor_K5_or_K33_of_all_alternating_triangle
      B hAlt
  · exact Or.inr
      (C.hasTopologicalMinor_K33_of_conflict_triangle_not_all_alternates
        B hconf hAlt)

end GraphFormalization.CycleBridge.Cycle

end
