import GraphFormalization.Embeddings.BridgeObstructions.FiveCycleCases

section

set_option maxHeartbeats 200000000

namespace GraphFormalization.CycleBridge.Cycle

/-! # Reduction of ordered chord diagrams -/

/-- Interleaving is unchanged when the first unordered pair is swapped. -/
lemma endpointCross_swap_left
    {α : Type*} [LinearOrder α] (a b c d : α) :
    endpointCross a b c d ↔ endpointCross b a c d := by
  unfold endpointCross
  rw [min_comm a b, max_comm a b]

/-- Interleaving is unchanged when the second unordered pair is swapped. -/
lemma endpointCross_swap_right
    {α : Type*} [LinearOrder α] (a b c d : α) :
    endpointCross a b c d ↔ endpointCross a b d c := by
  unfold endpointCross
  rw [min_comm c d, max_comm c d]

/-- Interleaving is symmetric in the two unordered endpoint pairs. -/
lemma endpointCross_comm
    {α : Type*} [LinearOrder α] (a b c d : α) :
    endpointCross a b c d ↔ endpointCross c d a b := by
  unfold endpointCross
  constructor
  · rintro (h | h)
    · exact Or.inr h
    · exact Or.inl h
  · rintro (h | h)
    · exact Or.inr h
    · exact Or.inl h

/-- Replacing an endpoint pair by its increasing representative preserves
its crossing relation with every other pair. -/
lemma endpointCross_min_max_iff
    {α : Type*} [LinearOrder α] (a b c d : α) :
    endpointCross (min a b) (max a b) c d ↔
      endpointCross a b c d := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, max_eq_right hab]
  · rw [min_eq_right hba, max_eq_left hba]
    exact endpointCross_swap_left b a c d

/-- Sorting both endpoint pairs into increasing order preserves
their interleaving relation. -/
lemma endpointCross_min_max_pairs_iff
    {α : Type*} [LinearOrder α] (a b c d : α) :
    endpointCross (min a b) (max a b) (min c d) (max c d) ↔
      endpointCross a b c d := by
  calc
    endpointCross (min a b) (max a b) (min c d) (max c d) ↔
        endpointCross a b (min c d) (max c d) :=
      endpointCross_min_max_iff a b (min c d) (max c d)
    _ ↔ endpointCross (min c d) (max c d) a b :=
      endpointCross_comm a b (min c d) (max c d)
    _ ↔ endpointCross c d a b :=
      endpointCross_min_max_iff c d a b
    _ ↔ endpointCross a b c d :=
      endpointCross_comm c d a b

/-- A strictly monotone map preserves the interleaving relation
between two endpoint pairs. -/
lemma endpointCross_strictMono_iff
    {α β : Type*} [LinearOrder α] [LinearOrder β]
    (f : α → β) (hf : StrictMono f) (a b c d : α) :
    endpointCross (f a) (f b) (f c) (f d) ↔
      endpointCross a b c d := by
  simp only [endpointCross, ← hf.monotone.map_min, ← hf.monotone.map_max, hf.lt_iff_lt]

/-- A `Fin` map whose values are obtained by adding a fixed offset is
strictly monotone. -/
private theorem fin_strictMono_of_val_add
    {m n k : ℕ} (f : Fin m → Fin n)
    (hf : ∀ i, (f i).val = i.val + k) :
    StrictMono f := by
  intro i j hij
  change i.val < j.val at hij
  change (f i).val < (f j).val
  rw [hf i, hf j]
  omega

/-- A fixed-offset rank embedding commutes with cyclic successor away
from the wrap-around position. -/
private theorem fin_add_offset_map_finRotate_of_not_last
    {m n k : ℕ} [NeZero m] [NeZero n]
    (f : Fin m → Fin n)
    (hf : ∀ i, (f i).val = i.val + k)
    (a : Fin m) (ha : a.val + 1 < m)
    (hfa : (f a).val + 1 < n) :
    f (finRotate m a) = finRotate n (f a) := by
  apply Fin.ext
  rw [hf (finRotate m a), finRotate_apply, finRotate_apply,
    Fin.val_add_one_of_lt' ha, Fin.val_add_one_of_lt' hfa, hf a]
  omega

/-- An order-preserving map defined on a predicate-closed part of a
linear order commutes with `min`. -/
private theorem map_min_of_orderPreservingOn
    {α β : Type*} [LinearOrder α] [LinearOrder β]
    (P : α → Prop) (f : (a : α) → P a → β)
    (hminP : ∀ a b, P a → P b → P (min a b))
    (hle : ∀ a b (ha : P a) (hb : P b),
      f a ha ≤ f b hb ↔ a ≤ b)
    (a b : α) (ha : P a) (hb : P b) :
    f (min a b) (hminP a b ha hb) = min (f a ha) (f b hb) := by
  rcases le_total a b with hab | hba
  · have hmap : f a ha ≤ f b hb := (hle a b ha hb).2 hab
    simp only [min_eq_left hab, min_eq_left hmap]
  · have hmap : f b hb ≤ f a ha := (hle b a hb ha).2 hba
    simp only [min_eq_right hba, min_eq_right hmap]

/-- An order-preserving map defined on a predicate-closed part of a
linear order commutes with `max`. -/
private theorem map_max_of_orderPreservingOn
    {α β : Type*} [LinearOrder α] [LinearOrder β]
    (P : α → Prop) (f : (a : α) → P a → β)
    (hmaxP : ∀ a b, P a → P b → P (max a b))
    (hle : ∀ a b (ha : P a) (hb : P b),
      f a ha ≤ f b hb ↔ a ≤ b)
    (a b : α) (ha : P a) (hb : P b) :
    f (max a b) (hmaxP a b ha hb) = max (f a ha) (f b hb) := by
  rcases le_total a b with hab | hba
  · have hmap : f a ha ≤ f b hb := (hle a b ha hb).2 hab
    simp only [max_eq_right hab, max_eq_right hmap]
  · have hmap : f b hb ≤ f a ha := (hle b a hb ha).2 hba
    simp only [max_eq_left hba, max_eq_left hmap]

/-- Crossing is preserved by an order-preserving map defined on a
min/max-closed domain, provided it preserves the strict order relation. -/
private theorem endpointCross_map_iff
    {α β : Type*} [LinearOrder α] [LinearOrder β]
    (P : α → Prop) (f : (a : α) → P a → β)
    (hminP : ∀ a b, P a → P b → P (min a b))
    (hmaxP : ∀ a b, P a → P b → P (max a b))
    (hmin : ∀ a b (ha : P a) (hb : P b),
      f (min a b) (hminP a b ha hb) = min (f a ha) (f b hb))
    (hmax : ∀ a b (ha : P a) (hb : P b),
      f (max a b) (hmaxP a b ha hb) = max (f a ha) (f b hb))
    (hlt : ∀ a b (ha : P a) (hb : P b),
      (f a ha < f b hb ↔ a < b))
    (a b c d : α) (ha : P a) (hb : P b)
    (hc : P c) (hd : P d) :
    endpointCross (f a ha) (f b hb) (f c hc) (f d hd) ↔
      endpointCross a b c d := by
  unfold endpointCross
  rw [← hmin a b ha hb, ← hmin c d hc hd,
    ← hmax a b ha hb, ← hmax c d hc hd]
  simp only [hlt]

/-- If one endpoint is rank zero, crossing is exactly straddling the other
endpoint. -/
private lemma endpointCross_zero_iff_between
    {m : ℕ} [NeZero m]
    (b c d : Fin m)
    (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hcd : c ≠ d) :
    endpointCross (0 : Fin m) b c d ↔
      min c d < b ∧ b < max c d := by
  have hb0 : (0 : Fin m) < b :=
    (Fin.pos_iff_ne_zero' b).2 hb
  have hc0 : (0 : Fin m) < c :=
    (Fin.pos_iff_ne_zero' c).2 hc
  have hd0 : (0 : Fin m) < d :=
    (Fin.pos_iff_ne_zero' d).2 hd
  rcases lt_or_gt_of_ne hcd with hcd | hdc
  · simp only [endpointCross,
      min_eq_left hb0.le, max_eq_right hb0.le,
      min_eq_left hcd.le, max_eq_right hcd.le]
    omega
  · simp only [endpointCross,
      min_eq_left hb0.le, max_eq_right hb0.le,
      min_eq_right hdc.le, max_eq_left hdc.le]
    omega

/-- If a pair does not cross the chord from rank zero to `b`, then, provided
no endpoint coincides with `0` or `b`, both endpoints lie strictly on the
same side of `b`. -/
private lemma not_endpointCross_zero_iff_outside
    {m : ℕ} [NeZero m]
    (b c d : Fin m)
    (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hcb : c ≠ b) (hdb : d ≠ b) (hcd : c ≠ d) :
    ¬ endpointCross (0 : Fin m) b c d ↔
      max c d < b ∨ b < min c d := by
  rw [endpointCross_zero_iff_between b c d hb hc hd hcd]
  rcases lt_or_gt_of_ne hcd with hcd | hdc
  · simp only [min_eq_left hcd.le, max_eq_right hcd.le]
    rcases lt_or_gt_of_ne hcb with hcb | hbc <;>
      rcases lt_or_gt_of_ne hdb with hdb | hbd <;>
      omega
  · simp only [min_eq_right hdc.le, max_eq_left hdc.le]
    rcases lt_or_gt_of_ne hcb with hcb | hbc <;>
      rcases lt_or_gt_of_ne hdb with hdb | hbd <;>
      omega

/-- The two rank families together form a bijection from two copies of
`Fin n` onto all `2n` ranks. -/
private theorem ordered_pair_ranks_bijective
    {n : ℕ}
    (ru rv : Fin n → Fin (n + n))
    (hru : Function.Injective ru)
    (hrv : Function.Injective rv)
    (hruv : ∀ i j, ru i ≠ rv j) :
    Function.Bijective (Sum.elim ru rv) := by
  apply (Fintype.bijective_iff_injective_and_card
    (Sum.elim ru rv)).2
  refine ⟨?_, by simp⟩
  rintro (i | i) (j | j) h
  · exact congrArg Sum.inl (hru h)
  · exact (hruv i j h).elim
  · exact (hruv j i h.symm).elim
  · exact congrArg Sum.inr (hrv h)

/-- Every one of the `2n` ranks is one of the two endpoints of a unique
selected pair. This is the cardinality step needed before starting the
double-occurrence-word recursion. -/
private theorem ordered_pair_ranks_cover
    {n : ℕ}
    (ru rv : Fin n → Fin (n + n))
    (hru : Function.Injective ru)
    (hrv : Function.Injective rv)
    (hruv : ∀ i j, ru i ≠ rv j)
    (k : Fin (n + n)) :
    (∃ i, ru i = k) ∨ ∃ i, rv i = k := by
  have hb :=
    ordered_pair_ranks_bijective ru rv hru hrv hruv
  obtain ⟨z, hz⟩ := hb.2 k
  rcases z with i | i
  · exact Or.inl ⟨i, by simpa using hz⟩
  · exact Or.inr ⟨i, by simpa using hz⟩

/-- More precisely, the representation of every rank as a left or right
endpoint is unique. -/
private theorem ordered_pair_rank_unique
    {n : ℕ}
    (ru rv : Fin n → Fin (n + n))
    (hru : Function.Injective ru)
    (hrv : Function.Injective rv)
    (hruv : ∀ i j, ru i ≠ rv j)
    (k : Fin (n + n)) :
    ∃! z : Fin n ⊕ Fin n, Sum.elim ru rv z = k := by
  have hb :=
    ordered_pair_ranks_bijective ru rv hru hrv hruv
  obtain ⟨z, hz⟩ := hb.2 k
  refine ⟨z, hz, ?_⟩
  intro w hw
  exact hb.1 (hw.trans hz.symm)

/-- Assume the first endpoint of chord `i` is rank zero. The other endpoint
cuts the remaining ordered endpoints into two regions. Neighbours of `i`
cross that cut, while every non-neighbour lies wholly on one side. -/
private theorem zero_chord_cut_left
    {n : ℕ} [NeZero (n + n)]
    (A : Fin n → Fin n → Prop)
    (ru rv : Fin n → Fin (n + n))
    (hru : Function.Injective ru)
    (hrv : Function.Injective rv)
    (hruv : ∀ i j, ru i ≠ rv j)
    (hcross : ∀ i j, i ≠ j →
      (endpointCross (ru i) (rv i) (ru j) (rv j) ↔ A i j))
    {i : Fin n} (hi : ru i = 0) :
    0 < rv i ∧
      ∀ j, j ≠ i →
        ((A i j →
            min (ru j) (rv j) < rv i ∧
              rv i < max (ru j) (rv j)) ∧
         (¬ A i j →
            max (ru j) (rv j) < rv i ∨
              rv i < min (ru j) (rv j))) := by
  have ht0 : rv i ≠ 0 := by
    intro h
    apply hruv i i
    rw [hi, h]
  have htpos : (0 : Fin (n + n)) < rv i :=
    (Fin.pos_iff_ne_zero' (rv i)).2 ht0
  refine ⟨htpos, ?_⟩
  intro j hij

  have hru0 : ru j ≠ 0 := by
    intro h
    apply hij
    apply hru
    rw [h, hi]

  have hrv0 : rv j ≠ 0 := by
    intro h
    apply hruv i j
    rw [hi, h]

  have hrut : ru j ≠ rv i :=
    hruv j i

  have hrvt : rv j ≠ rv i := by
    intro h
    apply hij
    exact hrv h

  have hpair : ru j ≠ rv j :=
    hruv j j

  constructor
  · intro hA
    have hc :
        endpointCross (0 : Fin (n + n)) (rv i)
          (ru j) (rv j) := by
      have h :=
        (hcross i j hij.symm).2 hA
      simpa only [hi] using h
    exact
      (endpointCross_zero_iff_between
        (rv i) (ru j) (rv j)
        ht0 hru0 hrv0 hpair).1 hc

  · intro hnA
    have hnc :
        ¬ endpointCross (0 : Fin (n + n)) (rv i)
          (ru j) (rv j) := by
      intro hc
      apply hnA
      apply (hcross i j hij.symm).1
      simpa only [hi] using hc
    exact
      (not_endpointCross_zero_iff_outside
        (rv i) (ru j) (rv j)
        ht0 hru0 hrv0 hrut hrvt hpair).1 hnc

/-- In every exact ordered chord diagram, rank zero belongs to one chord.
Its other endpoint is a cut with the expected crossing/noncrossing behaviour.

This statement is invariant under swapping the two endpoints of every chord,
so no global endpoint orientation is required. -/
private theorem exists_zero_chord_cut
    {n : ℕ} [NeZero (n + n)]
    (A : Fin n → Fin n → Prop)
    (ru rv : Fin n → Fin (n + n))
    (hru : Function.Injective ru)
    (hrv : Function.Injective rv)
    (hruv : ∀ i j, ru i ≠ rv j)
    (hcross : ∀ i j, i ≠ j →
      (endpointCross (ru i) (rv i) (ru j) (rv j) ↔ A i j)) :
    ∃ i t,
      ((ru i = 0 ∧ t = rv i) ∨
       (rv i = 0 ∧ t = ru i)) ∧
      0 < t ∧
      ∀ j, j ≠ i →
        ((A i j →
            min (ru j) (rv j) < t ∧
              t < max (ru j) (rv j)) ∧
         (¬ A i j →
            max (ru j) (rv j) < t ∨
              t < min (ru j) (rv j))) := by
  rcases
      ordered_pair_ranks_cover ru rv hru hrv hruv 0 with
    ⟨i, hi⟩ | ⟨i, hi⟩

  · obtain ⟨ht, hcut⟩ :=
      zero_chord_cut_left A ru rv hru hrv hruv hcross hi
    exact ⟨i, rv i, Or.inl ⟨hi, rfl⟩, ht, hcut⟩

  · have hruv' : ∀ a b, rv a ≠ ru b := by
      intro a b h
      exact hruv b a h.symm

    have hcross' :
        ∀ a b, a ≠ b →
          (endpointCross (rv a) (ru a) (rv b) (ru b) ↔ A a b) := by
      intro a b hab
      exact
        (endpointCross_swap_left
          (rv a) (ru a) (rv b) (ru b)).trans
          ((endpointCross_swap_right
            (ru a) (rv a) (rv b) (ru b)).trans
            (hcross a b hab))

    obtain ⟨ht, hcut⟩ :=
      zero_chord_cut_left A rv ru hrv hru hruv' hcross' hi

    have hcut' :
        ∀ j, j ≠ i →
          ((A i j →
              min (ru j) (rv j) < ru i ∧
                ru i < max (ru j) (rv j)) ∧
           (¬ A i j →
              max (ru j) (rv j) < ru i ∨
                ru i < min (ru j) (rv j))) := by
      intro j hj
      have h := hcut j hj
      constructor
      · intro hA
        have q := h.1 hA
        simpa only [min_comm, max_comm] using q
      · intro hnA
        have q := h.2 hnA
        simpa only [min_comm, max_comm] using q

    exact ⟨i, ru i, Or.inr ⟨hi, rfl⟩, ht, hcut'⟩

/-- Specialization to an ordered chord diagram whose intersection graph is
the cycle `Cₙ`. Rank zero determines a distinguished chord. Exactly its two
cyclic neighbours straddle the cut; every other chord lies wholly on one
side. -/
private theorem ordered_cycle_chord_diagram_has_zero_cut
    {n : ℕ} [NeZero n] [NeZero (n + n)]
    (ru rv : Fin n → Fin (n + n))
    (hru : Function.Injective ru)
    (hrv : Function.Injective rv)
    (hruv : ∀ i j, ru i ≠ rv j)
    (hcross : ∀ i j, i ≠ j →
      (endpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i)) :
    ∃ i t,
      ((ru i = 0 ∧ t = rv i) ∨
       (rv i = 0 ∧ t = ru i)) ∧
      0 < t ∧
      ∀ j, j ≠ i →
        (((finRotate n i = j ∨ finRotate n j = i) →
            min (ru j) (rv j) < t ∧
              t < max (ru j) (rv j)) ∧
         (¬ (finRotate n i = j ∨ finRotate n j = i) →
            max (ru j) (rv j) < t ∨
              t < min (ru j) (rv j))) := exists_zero_chord_cut
    (fun i j =>
      finRotate n i = j ∨ finRotate n j = i)
    ru rv hru hrv hruv hcross

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle

/-! ## Propagation across the zero cut -/

/-- Two pairs which both avoid a cut but cross each other must lie on the
same side of the cut. -/
private lemma endpointCross_same_side_of_outside
    {m : ℕ} (t a b c d : Fin m)
    (hab : max a b < t ∨ t < min a b)
    (hcd : max c d < t ∨ t < min c d)
    (hcross : endpointCross a b c d) :
    (max a b < t ∧ max c d < t) ∨
      (t < min a b ∧ t < min c d) := by
  rcases hab with hab | hab <;>
    rcases hcd with hcd | hcd
  · exact Or.inl ⟨hab, hcd⟩
  · exfalso
    unfold endpointCross at hcross
    rcases hcross with hcross | hcross <;> omega
  · exfalso
    unfold endpointCross at hcross
    rcases hcross with hcross | hcross <;> omega
  · exact Or.inr ⟨hab, hcd⟩

/-- Equivalently, for two crossing pairs which avoid the cut, "being on the
left side" is the same condition for both pairs. -/
private lemma endpointCross_left_iff_left_of_outside
    {m : ℕ} (t a b c d : Fin m)
    (hab : max a b < t ∨ t < min a b)
    (hcd : max c d < t ∨ t < min c d)
    (hcross : endpointCross a b c d) :
    max a b < t ↔ max c d < t := by
  have hs :=
    endpointCross_same_side_of_outside
      t a b c d hab hcd hcross
  constructor
  · intro ha
    rcases hs with hs | hs
    · exact hs.2
    · have hm : min a b ≤ max a b := min_le_max
      omega
  · intro hc
    rcases hs with hs | hs
    · exact hs.1
    · have hm : min c d ≤ max c d := min_le_max
      omega

/-- Adding a nonzero proper natural offset in `Fin n` changes the point. -/
private lemma fin_add_nat_ne_self
    {n : ℕ} [NeZero n] (i : Fin n) (r : ℕ)
    (hr : 0 < r) (hrn : r < n) :
    i + (⟨r, hrn⟩ : Fin n) ≠ i := by
  intro h
  have h0 : (⟨r, hrn⟩ : Fin n) = 0 := by
    apply add_left_cancel (a := i)
    simpa using h
  have hv := congrArg (fun z : Fin n => z.val) h0
  simp only [Fin.val_zero] at hv
  omega

/-- For `n ≥ 4`, the two cyclic neighbours of a vertex are distinct from
that vertex and from each other. -/
lemma finRotate_two_neighbours
    {n : ℕ} [NeZero n] (hn : 4 ≤ n) (i : Fin n) :
    finRotate n i ≠ i ∧
      (finRotate n).symm i ≠ i ∧
      finRotate n i ≠ (finRotate n).symm i := by
  let σ : Equiv.Perm (Fin n) := finRotate n

  have hone : (1 : Fin n) ≠ 0 := by
    intro h
    have h' := congrArg (fun z : Fin n => z.val) h
    simp at h'
    omega

  have htwo : (1 + 1 : Fin n) ≠ 0 := by
    intro h
    have h' := congrArg (fun z : Fin n => z.val) h
    simp only [Fin.val_add, Fin.val_one', Fin.val_zero] at h'
    have h1n : 1 < n := by omega
    simp only [Nat.mod_eq_of_lt h1n] at h'
    have h2n : 1 + 1 < n := by omega
    rw [Nat.mod_eq_of_lt h2n] at h'
    omega

  have hstep (k : Fin n) (hk : k ≠ 0) (a : Fin n) :
      a + k ≠ a := by
    intro h
    apply hk
    apply add_left_cancel (a := a)
    simpa using h

  have h1 (a : Fin n) : σ a ≠ a := by
    change finRotate n a ≠ a
    rw [finRotate_apply]
    exact hstep 1 hone a

  have h2 (a : Fin n) : σ (σ a) ≠ a := by
    change finRotate n (finRotate n a) ≠ a
    simp only [finRotate_apply, add_assoc]
    exact hstep (1 + 1) htwo a

  have hp : σ.symm i ≠ i := by
    intro h
    have hh := congrArg σ h
    have hh' : i = σ i := by
      simpa only [σ.apply_symm_apply] using hh
    exact h1 i hh'.symm

  have hsp : σ i ≠ σ.symm i := by
    intro h
    have hh := congrArg σ h
    have hh' : σ (σ i) = i := by
      simpa only [σ.apply_symm_apply] using hh
    exact h2 i hh'

  exact ⟨h1 i, hp, hsp⟩

/-- Strengthen the zero-cut theorem for an exact cycle chord diagram.

The distinguished chord has rank zero as one endpoint. Its two cyclic
neighbours are distinct and both straddle the other endpoint `t`; every
remaining chord lies completely to one side of `t`. -/
private theorem ordered_cycle_chord_diagram_zero_cut_exact_neighbours
    {n : ℕ} [NeZero n] [NeZero (n + n)]
    (hn : 4 ≤ n)
    (ru rv : Fin n → Fin (n + n))
    (hru : Function.Injective ru)
    (hrv : Function.Injective rv)
    (hruv : ∀ i j, ru i ≠ rv j)
    (hcross : ∀ i j, i ≠ j →
      (endpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i)) :
    ∃ i t,
      ((ru i = 0 ∧ t = rv i) ∨
       (rv i = 0 ∧ t = ru i)) ∧
      0 < t ∧
      finRotate n i ≠ (finRotate n).symm i ∧
      (min (ru (finRotate n i)) (rv (finRotate n i)) < t ∧
        t < max (ru (finRotate n i)) (rv (finRotate n i))) ∧
      (min (ru ((finRotate n).symm i))
          (rv ((finRotate n).symm i)) < t ∧
        t < max (ru ((finRotate n).symm i))
          (rv ((finRotate n).symm i))) ∧
      ∀ j,
        j ≠ i →
        j ≠ finRotate n i →
        j ≠ (finRotate n).symm i →
          max (ru j) (rv j) < t ∨
            t < min (ru j) (rv j) := by
  obtain ⟨i, t, hzero, ht, hcut⟩ :=
    ordered_cycle_chord_diagram_has_zero_cut
      ru rv hru hrv hruv hcross

  obtain ⟨hsi, hpi, hsp⟩ :=
    finRotate_two_neighbours hn i

  have hsucc :
      min (ru (finRotate n i)) (rv (finRotate n i)) < t ∧
        t < max (ru (finRotate n i)) (rv (finRotate n i)) := by
    exact
      (hcut (finRotate n i) hsi).1
        (Or.inl rfl)

  have hpred :
      min (ru ((finRotate n).symm i))
          (rv ((finRotate n).symm i)) < t ∧
        t < max (ru ((finRotate n).symm i))
          (rv ((finRotate n).symm i)) := by
    exact
      (hcut ((finRotate n).symm i) hpi).1
        (Or.inr ((finRotate n).apply_symm_apply i))

  refine ⟨i, t, hzero, ht, hsp, hsucc, hpred, ?_⟩
  intro j hji hjs hjp
  apply (hcut j hji).2
  rintro (h | h)
  · exact hjs h.symm
  · apply hjp
    apply (finRotate n).injective
    simpa only [(finRotate n).apply_symm_apply] using h

/-- Two adjacent chords which both avoid the cut lie on the same side of it. -/
private theorem ordered_cycle_zero_cut_side_eq_of_adjacent_outside
    {n : ℕ} [NeZero n]
    (ru rv : Fin n → Fin (n + n))
    (hcross : ∀ i j, i ≠ j →
      (endpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    {j k : Fin n} {t : Fin (n + n)}
    (hjout :
      max (ru j) (rv j) < t ∨
        t < min (ru j) (rv j))
    (hkout :
      max (ru k) (rv k) < t ∨
        t < min (ru k) (rv k))
    (hjk : j ≠ k)
    (hadj :
      finRotate n j = k ∨ finRotate n k = j) :
    max (ru j) (rv j) < t ↔
      max (ru k) (rv k) < t := by
  have hc :
      endpointCross (ru j) (rv j) (ru k) (rv k) :=
    (hcross j k hjk).2 hadj
  exact endpointCross_left_iff_left_of_outside
    t (ru j) (rv j) (ru k) (rv k)
    hjout hkout hc

/-- All chords other than the distinguished chord and its two cyclic
neighbours lie on the same side of the zero cut. -/
private theorem ordered_cycle_zero_cut_all_outside_same_side
    {n : ℕ} [NeZero n] (hn : 7 ≤ n)
    (ru rv : Fin n → Fin (n + n))
    (hcross : ∀ i j, i ≠ j →
      (endpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    {i : Fin n} {t : Fin (n + n)}
    (hout : ∀ j,
      j ≠ i →
      j ≠ finRotate n i →
      j ≠ (finRotate n).symm i →
        max (ru j) (rv j) < t ∨
          t < min (ru j) (rv j)) :
    (∀ j,
      j ≠ i →
      j ≠ finRotate n i →
      j ≠ (finRotate n).symm i →
        max (ru j) (rv j) < t) ∨
    (∀ j,
      j ≠ i →
      j ≠ finRotate n i →
      j ≠ (finRotate n).symm i →
        t < min (ru j) (rv j)) := by
  classical
  have hpos : 0 < n := by omega

  let q : ℕ → Fin n := fun r =>
    i + ⟨r % n, Nat.mod_lt _ hpos⟩

  have hq0 : q 0 = i := by
    simp [q]

  have hqsucc (r : ℕ) (hr : r + 1 < n) :
      finRotate n (q r) = q (r + 1) := by
    rw [finRotate_apply]
    dsimp [q]
    rw [add_assoc]
    apply congrArg (fun z : Fin n => i + z)
    apply Fin.ext
    simp only [Fin.val_add, Fin.val_one']
    have hr0 : r < n := by omega
    have h1n : 1 < n := by omega
    change (r % n + 1 % n) % n = (r + 1) % n
    rw [Nat.mod_eq_of_lt hr0,
      Nat.mod_eq_of_lt h1n,
      Nat.mod_eq_of_lt hr]

  have hqeq {r s : ℕ}
      (hr : r < n) (hs : s < n)
      (h : q r = q s) : r = s := by
    dsimp [q] at h
    have h' :
        (⟨r % n, Nat.mod_lt _ hpos⟩ : Fin n) =
          ⟨s % n, Nat.mod_lt _ hpos⟩ :=
      add_left_cancel h
    have hv :=
      congrArg (fun z : Fin n => z.val) h'
    change r % n = s % n at hv
    simpa only [Nat.mod_eq_of_lt hr,
      Nat.mod_eq_of_lt hs] using hv

  have hq1 : q 1 = finRotate n i := by
    have h := hqsucc 0 (by omega)
    rw [hq0] at h
    simpa using h.symm

  have hqpred :
      q (n - 1) = (finRotate n).symm i := by
    have hnlast : n - 1 < n := by omega
    have h1n : 1 < n := by omega

    have hlast :
        (⟨(n - 1) % n, Nat.mod_lt _ hpos⟩ : Fin n) +
            (1 : Fin n) = 0 := by
      apply Fin.ext
      simp only [Fin.val_add, Fin.val_one', Fin.val_zero]
      rw [Nat.mod_eq_of_lt hnlast,
        Nat.mod_eq_of_lt h1n]
      have he : n - 1 + 1 = n := by omega
      rw [he, Nat.mod_self]

    have hwrap :
        finRotate n (q (n - 1)) = i := by
      rw [finRotate_apply]
      dsimp [q]
      rw [add_assoc, hlast, add_zero]

    apply (finRotate n).injective
    simpa only [(finRotate n).apply_symm_apply] using hwrap

  have hnon (r : ℕ)
      (h2r : 2 ≤ r) (hrlast : r ≤ n - 2) :
      q r ≠ i ∧
        q r ≠ finRotate n i ∧
        q r ≠ (finRotate n).symm i := by
    have hrn : r < n := by omega
    have h0n : 0 < n := by omega
    have h1n : 1 < n := by omega
    have hlastn : n - 1 < n := by omega
    refine ⟨?_, ?_, ?_⟩

    · intro h
      have he : q r = q 0 :=
        h.trans hq0.symm
      have hr0 := hqeq hrn h0n he
      omega

    · intro h
      have he : q r = q 1 :=
        h.trans hq1.symm
      have hr1 := hqeq hrn h1n he
      omega

    · intro h
      have he : q r = q (n - 1) :=
        h.trans hqpred.symm
      have hrp := hqeq hrn hlastn he
      omega

  have houtq (r : ℕ)
      (h2r : 2 ≤ r) (hrlast : r ≤ n - 2) :
      max (ru (q r)) (rv (q r)) < t ∨
        t < min (ru (q r)) (rv (q r)) := by
    obtain ⟨hri, hrs, hrp⟩ :=
      hnon r h2r hrlast
    exact hout (q r) hri hrs hrp

  have hside :
      ∀ r : ℕ,
        2 ≤ r →
        r ≤ n - 2 →
          (max (ru (q r)) (rv (q r)) < t ↔
            max (ru (q 2)) (rv (q 2)) < t) := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
        intro h2r hrlast
        by_cases hr2 : r = 2
        · subst r
          rfl
        · have hr3 : 3 ≤ r := by omega
          let p : ℕ := r - 1
          have hp2 : 2 ≤ p := by
            dsimp [p]
            omega
          have hplast : p ≤ n - 2 := by
            dsimp [p]
            omega
          have hpr : p < r := by
            dsimp [p]
            omega
          have hpn : p < n := by omega
          have hrn : r < n := by omega

          have hpout :=
            houtq p hp2 hplast
          have hrout :=
            houtq r h2r hrlast

          have hpne : q p ≠ q r := by
            intro he
            have hval := hqeq hpn hrn he
            dsimp [p] at hval
            omega

          have hp1 : p + 1 = r := by
            dsimp [p]
            omega

          have hadj :
              finRotate n (q p) = q r := by
            have hs := hqsucc p (by omega)
            rw [hp1] at hs
            exact hs

          have hlocal :=
            ordered_cycle_zero_cut_side_eq_of_adjacent_outside
              ru rv hcross
              hpout hrout hpne (Or.inl hadj)

          have hind :=
            ih p hpr hp2 hplast

          exact hlocal.symm.trans hind

  have hside_of_nonneighbour
      (j : Fin n)
      (hji : j ≠ i)
      (hjs : j ≠ finRotate n i)
      (hjp : j ≠ (finRotate n).symm i) :
      max (ru j) (rv j) < t ↔
        max (ru (q 2)) (rv (q 2)) < t := by
    let d : Fin n := j - i
    let r : ℕ := d.val

    have hrn : r < n := d.isLt

    have hoff :
        (⟨r % n, Nat.mod_lt _ hpos⟩ : Fin n) = d := by
      apply Fin.ext
      dsimp [r]
      rw [Nat.mod_eq_of_lt d.isLt]

    have hqj : q r = j := by
      dsimp [q]
      rw [hoff]
      dsimp [d]
      rw [add_comm, sub_add_cancel]

    have hr0 : r ≠ 0 := by
      intro h
      apply hji
      calc
        j = q r := hqj.symm
        _ = q 0 := by rw [h]
        _ = i := hq0

    have hr1 : r ≠ 1 := by
      intro h
      apply hjs
      calc
        j = q r := hqj.symm
        _ = q 1 := by rw [h]
        _ = finRotate n i := hq1

    have hrpred : r ≠ n - 1 := by
      intro h
      apply hjp
      calc
        j = q r := hqj.symm
        _ = q (n - 1) := by rw [h]
        _ = (finRotate n).symm i := hqpred

    have h2r : 2 ≤ r := by
      omega

    have hrlast : r ≤ n - 2 := by
      omega

    have hs := hside r h2r hrlast
    simpa only [hqj] using hs

  have h2ne :=
    hnon 2 (by omega) (by omega)
  have h2out :=
    hout (q 2) h2ne.1 h2ne.2.1 h2ne.2.2

  rcases h2out with hleft | hright

  · left
    intro j hji hjs hjp
    exact
      (hside_of_nonneighbour j hji hjs hjp).2 hleft

  · right
    intro j hji hjs hjp
    have hjout := hout j hji hjs hjp
    rcases hjout with hjleft | hjright
    · have h2left :=
        (hside_of_nonneighbour j hji hjs hjp).1 hjleft
      have hm :
          min (ru (q 2)) (rv (q 2)) ≤
            max (ru (q 2)) (rv (q 2)) :=
        min_le_max
      omega
    · exact hjright

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle

/-! ## Exact ranks around the zero cut -/

/-- For a chord crossing the cut, an endpoint below the cut is necessarily
the smaller endpoint of that chord. -/
private lemma endpoint_eq_min_of_endpoint_lt_cut
    {m : ℕ} {a b t k : Fin m}
    (hk : k = a ∨ k = b)
    (hkt : k < t)
    (hcross : min a b < t ∧ t < max a b) :
    k = min a b := by
  rcases le_total a b with hab | hba
  · simp only [min_eq_left hab, max_eq_right hab] at hcross ⊢
    rcases hk with rfl | rfl
    · rfl
    · omega
  · simp only [min_eq_right hba, max_eq_left hba] at hcross ⊢
    rcases hk with rfl | rfl
    · omega
    · rfl

/-- For a chord crossing the cut, an endpoint above the cut is necessarily
the larger endpoint of that chord. -/
private lemma endpoint_eq_max_of_cut_lt_endpoint
    {m : ℕ} {a b t k : Fin m}
    (hk : k = a ∨ k = b)
    (htk : t < k)
    (hcross : min a b < t ∧ t < max a b) :
    k = max a b := by
  rcases le_total a b with hab | hba
  · simp only [min_eq_left hab, max_eq_right hab] at hcross ⊢
    rcases hk with rfl | rfl
    · omega
    · rfl
  · simp only [min_eq_right hba, max_eq_left hba] at hcross ⊢
    rcases hk with rfl | rfl
    · rfl
    · omega

/-- If every non-neighbour of the distinguished chord lies to the right of
the cut, then every rank below the cut is either rank zero or the smaller
endpoint of one of the two cyclic neighbours. -/
private theorem ordered_cycle_zero_cut_rank_below_of_all_right
    {n : ℕ} [NeZero n] [NeZero (n + n)]
    (ru rv : Fin n → Fin (n + n))
    (hru : Function.Injective ru)
    (hrv : Function.Injective rv)
    (hruv : ∀ i j, ru i ≠ rv j)
    {i : Fin n} {t : Fin (n + n)}
    (hzero :
      (ru i = 0 ∧ t = rv i) ∨
        (rv i = 0 ∧ t = ru i))
    (hsucc :
      min (ru (finRotate n i)) (rv (finRotate n i)) < t ∧
        t < max (ru (finRotate n i)) (rv (finRotate n i)))
    (hpred :
      min (ru ((finRotate n).symm i))
          (rv ((finRotate n).symm i)) < t ∧
        t < max (ru ((finRotate n).symm i))
          (rv ((finRotate n).symm i)))
    (hright : ∀ j,
      j ≠ i →
      j ≠ finRotate n i →
      j ≠ (finRotate n).symm i →
        t < min (ru j) (rv j))
    {k : Fin (n + n)} (hkt : k < t) :
    k = 0 ∨
      k =
        min (ru (finRotate n i))
          (rv (finRotate n i)) ∨
      k =
        min (ru ((finRotate n).symm i))
          (rv ((finRotate n).symm i)) := by
  have howner
      (j : Fin n)
      (hj : ru j = k ∨ rv j = k) :
      k = 0 ∨
        k =
          min (ru (finRotate n i))
            (rv (finRotate n i)) ∨
        k =
          min (ru ((finRotate n).symm i))
            (rv ((finRotate n).symm i)) := by
    by_cases hji : j = i
    · subst j
      rcases hzero with hz | hz
      · rcases hz with ⟨hru0, hrvt⟩
        rcases hj with hj | hj
        · exact Or.inl (hj.symm.trans hru0)
        · have htk : t = k := hrvt.trans hj
          omega
      · rcases hz with ⟨hrv0, hrut⟩
        rcases hj with hj | hj
        · have htk : t = k := hrut.trans hj
          omega
        · exact Or.inl (hj.symm.trans hrv0)

    · by_cases hjs : j = finRotate n i
      · subst j
        right
        left
        apply endpoint_eq_min_of_endpoint_lt_cut
          (hk := hj.imp Eq.symm Eq.symm) hkt hsucc

      · by_cases hjp : j = (finRotate n).symm i
        · subst j
          right
          right
          apply endpoint_eq_min_of_endpoint_lt_cut
            (hk := hj.imp Eq.symm Eq.symm) hkt hpred

        · have hmin :
              t < min (ru j) (rv j) :=
            hright j hji hjs hjp
          have hmk : min (ru j) (rv j) ≤ k := by
            rcases hj with hj | hj
            · calc
                min (ru j) (rv j) ≤ ru j := min_le_left _ _
                _ = k := hj
            · calc
                min (ru j) (rv j) ≤ rv j := min_le_right _ _
                _ = k := hj
          omega

  rcases ordered_pair_ranks_cover
      ru rv hru hrv hruv k with
    ⟨j, hj⟩ | ⟨j, hj⟩
  · exact howner j (Or.inl hj)
  · exact howner j (Or.inr hj)

/-- If every non-neighbour of the distinguished chord lies to the left of
the cut, then every rank above the cut is the larger endpoint of one of the
two cyclic neighbours. -/
private theorem ordered_cycle_zero_cut_rank_above_of_all_left
    {n : ℕ} [NeZero n] [NeZero (n + n)]
    (ru rv : Fin n → Fin (n + n))
    (hru : Function.Injective ru)
    (hrv : Function.Injective rv)
    (hruv : ∀ i j, ru i ≠ rv j)
    {i : Fin n} {t : Fin (n + n)}
    (hzero :
      (ru i = 0 ∧ t = rv i) ∨
        (rv i = 0 ∧ t = ru i))
    (hsucc :
      min (ru (finRotate n i)) (rv (finRotate n i)) < t ∧
        t < max (ru (finRotate n i)) (rv (finRotate n i)))
    (hpred :
      min (ru ((finRotate n).symm i))
          (rv ((finRotate n).symm i)) < t ∧
        t < max (ru ((finRotate n).symm i))
          (rv ((finRotate n).symm i)))
    (hleft : ∀ j,
      j ≠ i →
      j ≠ finRotate n i →
      j ≠ (finRotate n).symm i →
        max (ru j) (rv j) < t)
    {k : Fin (n + n)} (htk : t < k) :
    k =
        max (ru (finRotate n i))
          (rv (finRotate n i)) ∨
      k =
        max (ru ((finRotate n).symm i))
          (rv ((finRotate n).symm i)) := by
  have howner
      (j : Fin n)
      (hj : ru j = k ∨ rv j = k) :
      k =
          max (ru (finRotate n i))
            (rv (finRotate n i)) ∨
        k =
          max (ru ((finRotate n).symm i))
            (rv ((finRotate n).symm i)) := by
    by_cases hji : j = i
    · subst j
      rcases hzero with hz | hz
      · rcases hz with ⟨hru0, hrvt⟩
        rcases hj with hj | hj
        · have hk0 : k = 0 := hj.symm.trans hru0
          have ht0 : (0 : Fin (n + n)) ≤ t := Fin.zero_le t
          omega
        · have htk : t = k := hrvt.trans hj
          omega
      · rcases hz with ⟨hrv0, hrut⟩
        rcases hj with hj | hj
        · have htk : t = k := hrut.trans hj
          omega
        · have hk0 : k = 0 := hj.symm.trans hrv0
          have ht0 : (0 : Fin (n + n)) ≤ t := Fin.zero_le t
          omega

    · by_cases hjs : j = finRotate n i
      · subst j
        left
        apply endpoint_eq_max_of_cut_lt_endpoint
          (hk := hj.imp Eq.symm Eq.symm) htk hsucc

      · by_cases hjp : j = (finRotate n).symm i
        · subst j
          right
          apply endpoint_eq_max_of_cut_lt_endpoint
            (hk := hj.imp Eq.symm Eq.symm) htk hpred

        · have hmax :
              max (ru j) (rv j) < t :=
            hleft j hji hjs hjp
          have hkm : k ≤ max (ru j) (rv j) := by
            rcases hj with hj | hj
            · calc
                k = ru j := hj.symm
                _ ≤ max (ru j) (rv j) := le_max_left _ _
            · calc
                k = rv j := hj.symm
                _ ≤ max (ru j) (rv j) := le_max_right _ _
          omega

  rcases ordered_pair_ranks_cover
      ru rv hru hrv hruv k with
    ⟨j, hj⟩ | ⟨j, hj⟩
  · exact howner j (Or.inl hj)
  · exact howner j (Or.inr hj)

/-- In the all-right case the two ranks below the cut other than zero are
distinct and nonzero. -/
private theorem ordered_cycle_zero_cut_two_low_ranks_distinct
    {n : ℕ} [NeZero n] [NeZero (n + n)]
    (hn : 4 ≤ n)
    (ru rv : Fin n → Fin (n + n))
    (hru : Function.Injective ru)
    (hrv : Function.Injective rv)
    (hruv : ∀ i j, ru i ≠ rv j)
    {i : Fin n} {t : Fin (n + n)}
    (hzero :
      (ru i = 0 ∧ t = rv i) ∨
        (rv i = 0 ∧ t = ru i))
    (_hsucc :
      min (ru (finRotate n i)) (rv (finRotate n i)) < t ∧
        t < max (ru (finRotate n i)) (rv (finRotate n i)))
    (_hpred :
      min (ru ((finRotate n).symm i))
          (rv ((finRotate n).symm i)) < t ∧
        t < max (ru ((finRotate n).symm i))
          (rv ((finRotate n).symm i))) :
    min (ru (finRotate n i)) (rv (finRotate n i)) ≠ 0 ∧
      min (ru ((finRotate n).symm i))
          (rv ((finRotate n).symm i)) ≠ 0 ∧
      min (ru (finRotate n i)) (rv (finRotate n i)) ≠
        min (ru ((finRotate n).symm i))
          (rv ((finRotate n).symm i)) := by
  obtain ⟨hsi, hpi, hsp⟩ :=
    finRotate_two_neighbours hn i

  let s : Fin n := finRotate n i
  let p : Fin n := (finRotate n).symm i

  have hsne : s ≠ i := hsi

  have hpne : p ≠ i := hpi

  have hsp' : s ≠ p := hsp

  have hs0 :
      min (ru s) (rv s) ≠ 0 := by
    intro h
    rcases le_total (ru s) (rv s) with hle | hle
    · have hmin :
          min (ru s) (rv s) = ru s :=
        min_eq_left hle
      have hru0 : ru s = 0 := by
        rw [← hmin]
        exact h
      rcases hzero with hz | hz
      · have hii : ru i = ru s := by
          rw [hz.1, hru0]
        exact hsne (hru hii).symm
      · have hii : rv i = ru s := by
          rw [hz.1, hru0]
        exact hruv s i hii.symm
    · have hmin :
          min (ru s) (rv s) = rv s :=
        min_eq_right hle
      have hrv0 : rv s = 0 := by
        rw [← hmin]
        exact h
      rcases hzero with hz | hz
      · have hii : ru i = rv s := by
          rw [hz.1, hrv0]
        exact hruv i s hii
      · have hii : rv i = rv s := by
          rw [hz.1, hrv0]
        exact hsne (hrv hii).symm

  have hp0 :
      min (ru p) (rv p) ≠ 0 := by
    intro h
    rcases le_total (ru p) (rv p) with hle | hle
    · have hmin :
          min (ru p) (rv p) = ru p :=
        min_eq_left hle
      have hru0 : ru p = 0 := by
        rw [← hmin]
        exact h
      rcases hzero with hz | hz
      · have hii : ru i = ru p := by
          rw [hz.1, hru0]
        exact hpne (hru hii).symm
      · have hii : rv i = ru p := by
          rw [hz.1, hru0]
        exact hruv p i hii.symm
    · have hmin :
          min (ru p) (rv p) = rv p :=
        min_eq_right hle
      have hrv0 : rv p = 0 := by
        rw [← hmin]
        exact h
      rcases hzero with hz | hz
      · have hii : ru i = rv p := by
          rw [hz.1, hrv0]
        exact hruv i p hii
      · have hii : rv i = rv p := by
          rw [hz.1, hrv0]
        exact hpne (hrv hii).symm

  have hminsp :
      min (ru s) (rv s) ≠
        min (ru p) (rv p) := by
    intro h
    rcases le_total (ru s) (rv s) with hs | hs <;>
      rcases le_total (ru p) (rv p) with hp | hp
    · have he : ru s = ru p := by
        simpa only [min_eq_left hs, min_eq_left hp] using h
      exact hsp' (hru he)
    · have he : ru s = rv p := by
        simpa only [min_eq_left hs, min_eq_right hp] using h
      exact hruv s p he
    · have he : rv s = ru p := by
        simpa only [min_eq_right hs, min_eq_left hp] using h
      exact hruv p s he.symm
    · have he : rv s = rv p := by
        simpa only [min_eq_right hs, min_eq_right hp] using h
      exact hsp' (hrv he)

  simpa only [s, p] using ⟨hs0, hp0, hminsp⟩

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle

/-!
## Exact position of the zero chord

The preceding cut argument shows that all non-neighbours of the
distinguished chord lie on the same side.  We now finish the counting
argument.  In the right-hand case exactly three ranks lie before the
second endpoint: rank zero and one endpoint of each cyclic neighbour.
The left-hand case is the reversed statement.
-/

/-- Three pairwise distinct objects cannot all take only two values. -/
private lemma three_distinct_not_two_values
    {α : Type*} {x y z a b : α}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : x = a ∨ x = b)
    (hy : y = a ∨ y = b)
    (hz : z = a ∨ z = b) : False := by
  rcases hx with hxa | hxb
  · rcases hy with hya | hyb
    · exact hxy (hxa.trans hya.symm)
    · rcases hz with hza | hzb
      · exact hxz (hxa.trans hza.symm)
      · exact hyz (hyb.trans hzb.symm)
  · rcases hy with hya | hyb
    · rcases hz with hza | hzb
      · exact hyz (hya.trans hza.symm)
      · exact hxz (hxb.trans hzb.symm)
    · exact hxy (hxb.trans hyb.symm)

/-- The larger endpoints of the two cyclic neighbours of a chord are
distinct. This is only the endpoint-injectivity part of the argument;
no cut information is needed. -/
private theorem ordered_cycle_zero_cut_two_high_ranks_distinct
    {n : ℕ} [NeZero n]
    (hn : 4 ≤ n)
    (ru rv : Fin n → Fin (n + n))
    (hru : Function.Injective ru)
    (hrv : Function.Injective rv)
    (hruv : ∀ i j, ru i ≠ rv j)
    {i : Fin n} :
    max (ru (finRotate n i)) (rv (finRotate n i)) ≠
      max (ru ((finRotate n).symm i))
        (rv ((finRotate n).symm i)) := by
  obtain ⟨_, _, hsp⟩ :=
    finRotate_two_neighbours hn i

  let s : Fin n := finRotate n i
  let p : Fin n := (finRotate n).symm i

  have hsp' : s ≠ p := by
    simpa [s, p] using hsp

  intro h

  change
    max (ru s) (rv s) =
      max (ru p) (rv p) at h

  rcases le_total (ru s) (rv s) with hs | hs <;>
    rcases le_total (ru p) (rv p) with hp | hp

  · have he : rv s = rv p := by
      simpa only [max_eq_right hs, max_eq_right hp] using h
    exact hsp' (hrv he)

  · have he : rv s = ru p := by
      simpa only [max_eq_right hs, max_eq_left hp] using h
    exact hruv p s he.symm

  · have he : ru s = rv p := by
      simpa only [max_eq_left hs, max_eq_right hp] using h
    exact hruv s p he

  · have he : ru s = ru p := by
      simpa only [max_eq_left hs, max_eq_left hp] using h
    exact hsp' (hru he)

/-- In the all-right case the second endpoint of the zero chord is
exactly rank three. -/
private theorem ordered_cycle_zero_cut_eq_three_of_all_right
    {n : ℕ} [NeZero n] [NeZero (n + n)]
    (hn : 7 ≤ n)
    (ru rv : Fin n → Fin (n + n))
    (hru : Function.Injective ru)
    (hrv : Function.Injective rv)
    (hruv : ∀ i j, ru i ≠ rv j)
    {i : Fin n} {t : Fin (n + n)}
    (hzero :
      (ru i = 0 ∧ t = rv i) ∨
        (rv i = 0 ∧ t = ru i))
    (hsucc :
      min (ru (finRotate n i)) (rv (finRotate n i)) < t ∧
        t < max (ru (finRotate n i)) (rv (finRotate n i)))
    (hpred :
      min (ru ((finRotate n).symm i))
          (rv ((finRotate n).symm i)) < t ∧
        t < max (ru ((finRotate n).symm i))
          (rv ((finRotate n).symm i)))
    (hright : ∀ j,
      j ≠ i →
      j ≠ finRotate n i →
      j ≠ (finRotate n).symm i →
        t < min (ru j) (rv j)) :
    t.val = 3 := by
  let a : Fin (n + n) :=
    min (ru (finRotate n i)) (rv (finRotate n i))
  let b : Fin (n + n) :=
    min (ru ((finRotate n).symm i))
      (rv ((finRotate n).symm i))

  have hd :=
    ordered_cycle_zero_cut_two_low_ranks_distinct
      (by omega : 4 ≤ n)
      ru rv hru hrv hruv
      hzero hsucc hpred

  have ha0 : a ≠ 0 := by
    simpa only [a] using hd.1

  have hb0 : b ≠ 0 := by
    simpa only [b] using hd.2.1

  have hab : a ≠ b := by
    simpa only [a, b] using hd.2.2

  have haPosFin : (0 : Fin (n + n)) < a :=
    (Fin.pos_iff_ne_zero' a).2 ha0
  have hbPosFin : (0 : Fin (n + n)) < b :=
    (Fin.pos_iff_ne_zero' b).2 hb0

  have haPos : 0 < a.val := haPosFin
  have hbPos : 0 < b.val := hbPosFin

  have hat : a.val < t.val := hsucc.1

  have hbt : b.val < t.val := hpred.1

  have habv : a.val ≠ b.val := by
    intro h
    exact hab (Fin.ext h)

  have hge : 3 ≤ t.val := by
    omega

  by_contra hne
  have hfour : 4 ≤ t.val := by
    omega

  let k1 : Fin (n + n) := ⟨1, by omega⟩
  let k2 : Fin (n + n) := ⟨2, by omega⟩
  let k3 : Fin (n + n) := ⟨3, by omega⟩

  have hk10 : k1 ≠ 0 := by
    intro h
    have hv :=
      congrArg (fun z : Fin (n + n) => z.val) h
    change 1 = 0 at hv
    omega

  have hk20 : k2 ≠ 0 := by
    intro h
    have hv :=
      congrArg (fun z : Fin (n + n) => z.val) h
    change 2 = 0 at hv
    omega

  have hk30 : k3 ≠ 0 := by
    intro h
    have hv :=
      congrArg (fun z : Fin (n + n) => z.val) h
    change 3 = 0 at hv
    omega

  have hk1t : k1 < t := by
    change 1 < t.val
    omega

  have hk2t : k2 < t := by
    change 2 < t.val
    omega

  have hk3t : k3 < t := by
    change 3 < t.val
    omega

  have hk1raw :=
    ordered_cycle_zero_cut_rank_below_of_all_right
      ru rv hru hrv hruv
      hzero hsucc hpred hright hk1t

  have hk2raw :=
    ordered_cycle_zero_cut_rank_below_of_all_right
      ru rv hru hrv hruv
      hzero hsucc hpred hright hk2t

  have hk3raw :=
    ordered_cycle_zero_cut_rank_below_of_all_right
      ru rv hru hrv hruv
      hzero hsucc hpred hright hk3t

  have hk1 : k1 = a ∨ k1 = b := hk1raw.resolve_left hk10

  have hk2 : k2 = a ∨ k2 = b := hk2raw.resolve_left hk20

  have hk3 : k3 = a ∨ k3 = b := hk3raw.resolve_left hk30

  have hk12 : k1 ≠ k2 := by
    intro h
    have hv :=
      congrArg (fun z : Fin (n + n) => z.val) h
    change 1 = 2 at hv
    omega

  have hk13 : k1 ≠ k3 := by
    intro h
    have hv :=
      congrArg (fun z : Fin (n + n) => z.val) h
    change 1 = 3 at hv
    omega

  have hk23 : k2 ≠ k3 := by
    intro h
    have hv :=
      congrArg (fun z : Fin (n + n) => z.val) h
    change 2 = 3 at hv
    omega

  exact
    three_distinct_not_two_values
      hk12 hk13 hk23 hk1 hk2 hk3

/-- In the all-left case exactly two ranks occur above the cut, hence
the cut is three positions from the other end. -/
private theorem ordered_cycle_zero_cut_eq_three_from_right_of_all_left
    {n : ℕ} [NeZero n] [NeZero (n + n)]
    (hn : 7 ≤ n)
    (ru rv : Fin n → Fin (n + n))
    (hru : Function.Injective ru)
    (hrv : Function.Injective rv)
    (hruv : ∀ i j, ru i ≠ rv j)
    {i : Fin n} {t : Fin (n + n)}
    (hzero :
      (ru i = 0 ∧ t = rv i) ∨
        (rv i = 0 ∧ t = ru i))
    (hsucc :
      min (ru (finRotate n i)) (rv (finRotate n i)) < t ∧
        t < max (ru (finRotate n i)) (rv (finRotate n i)))
    (hpred :
      min (ru ((finRotate n).symm i))
          (rv ((finRotate n).symm i)) < t ∧
        t < max (ru ((finRotate n).symm i))
          (rv ((finRotate n).symm i)))
    (hleft : ∀ j,
      j ≠ i →
      j ≠ finRotate n i →
      j ≠ (finRotate n).symm i →
        max (ru j) (rv j) < t) :
    t.val + 3 = n + n := by
  let a : Fin (n + n) :=
    max (ru (finRotate n i)) (rv (finRotate n i))
  let b : Fin (n + n) :=
    max (ru ((finRotate n).symm i))
      (rv ((finRotate n).symm i))

  have hab : a ≠ b := by
    simpa only [a, b] using
      (ordered_cycle_zero_cut_two_high_ranks_distinct
        (by omega : 4 ≤ n)
        ru rv hru hrv hruv (i := i))

  have hta : t.val < a.val := hsucc.2

  have htb : t.val < b.val := hpred.2

  have haN : a.val < n + n := a.isLt
  have hbN : b.val < n + n := b.isLt

  have habv : a.val ≠ b.val := by
    intro h
    exact hab (Fin.ext h)

  have hle : t.val + 3 ≤ n + n := by
    omega

  by_contra hne
  have hroom : t.val + 3 < n + n := by
    omega

  let k1 : Fin (n + n) :=
    ⟨t.val + 1, by omega⟩
  let k2 : Fin (n + n) :=
    ⟨t.val + 2, by omega⟩
  let k3 : Fin (n + n) :=
    ⟨t.val + 3, by omega⟩

  have htk1 : t < k1 := by
    change t.val < t.val + 1
    omega

  have htk2 : t < k2 := by
    change t.val < t.val + 2
    omega

  have htk3 : t < k3 := by
    change t.val < t.val + 3
    omega

  have hk1 :=
    ordered_cycle_zero_cut_rank_above_of_all_left
      ru rv hru hrv hruv
      hzero hsucc hpred hleft htk1

  have hk2 :=
    ordered_cycle_zero_cut_rank_above_of_all_left
      ru rv hru hrv hruv
      hzero hsucc hpred hleft htk2

  have hk3 :=
    ordered_cycle_zero_cut_rank_above_of_all_left
      ru rv hru hrv hruv
      hzero hsucc hpred hleft htk3

  have hk12 : k1 ≠ k2 := by
    intro h
    have hv :=
      congrArg (fun z : Fin (n + n) => z.val) h
    change t.val + 1 = t.val + 2 at hv
    omega

  have hk13 : k1 ≠ k3 := by
    intro h
    have hv :=
      congrArg (fun z : Fin (n + n) => z.val) h
    change t.val + 1 = t.val + 3 at hv
    omega

  have hk23 : k2 ≠ k3 := by
    intro h
    have hv :=
      congrArg (fun z : Fin (n + n) => z.val) h
    change t.val + 2 = t.val + 3 at hv
    omega

  exact
    three_distinct_not_two_values
      hk12 hk13 hk23 hk1 hk2 hk3

/-- Starting at the rank-zero endpoint, the other endpoint lies three steps away in
one of the two cyclic directions. -/
theorem ordered_cycle_chord_diagram_zero_cut_exact_three
    {n : ℕ} [NeZero n] [NeZero (n + n)]
    (hn : 7 ≤ n)
    (ru rv : Fin n → Fin (n + n))
    (hru : Function.Injective ru)
    (hrv : Function.Injective rv)
    (hruv : ∀ i j, ru i ≠ rv j)
    (hcross : ∀ i j, i ≠ j →
      (endpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i)) :
    ∃ i t,
      ((ru i = 0 ∧ t = rv i) ∨
        (rv i = 0 ∧ t = ru i)) ∧
      0 < t ∧
      finRotate n i ≠ (finRotate n).symm i ∧
      (min (ru (finRotate n i)) (rv (finRotate n i)) < t ∧
        t < max (ru (finRotate n i)) (rv (finRotate n i))) ∧
      (min (ru ((finRotate n).symm i))
          (rv ((finRotate n).symm i)) < t ∧
        t < max (ru ((finRotate n).symm i))
          (rv ((finRotate n).symm i))) ∧
      (
        ((∀ j,
            j ≠ i →
            j ≠ finRotate n i →
            j ≠ (finRotate n).symm i →
              t < min (ru j) (rv j)) ∧
          t.val = 3)
        ∨
        ((∀ j,
            j ≠ i →
            j ≠ finRotate n i →
            j ≠ (finRotate n).symm i →
              max (ru j) (rv j) < t) ∧
          t.val + 3 = n + n)
      ) := by
  obtain
    ⟨i, t, hzero, ht, hsp, hsucc, hpred, hout⟩ :=
      ordered_cycle_chord_diagram_zero_cut_exact_neighbours
        (by omega : 4 ≤ n)
        ru rv hru hrv hruv hcross

  have hsides :=
    ordered_cycle_zero_cut_all_outside_same_side
      hn ru rv hcross hout

  refine
    ⟨i, t, hzero, ht, hsp, hsucc, hpred, ?_⟩

  rcases hsides with hleft | hright

  · right
    refine ⟨hleft, ?_⟩
    exact
      ordered_cycle_zero_cut_eq_three_from_right_of_all_left
        hn ru rv hru hrv hruv
        hzero hsucc hpred hleft

  · left
    refine ⟨hright, ?_⟩
    exact
      ordered_cycle_zero_cut_eq_three_of_all_right
        hn ru rv hru hrv hruv
        hzero hsucc hpred hright

/-- In the forward orientation, the two lower endpoints of the cyclic
neighbours are exactly ranks one and two, in one of the two possible
orders. -/
private theorem ordered_cycle_zero_cut_neighbour_low_rank_values
    {n : ℕ} [NeZero n] [NeZero (n + n)]
    (hn : 7 ≤ n)
    (ru rv : Fin n → Fin (n + n))
    (hru : Function.Injective ru)
    (hrv : Function.Injective rv)
    (hruv : ∀ i j, ru i ≠ rv j)
    {i : Fin n} {t : Fin (n + n)}
    (hzero :
      (ru i = 0 ∧ t = rv i) ∨
        (rv i = 0 ∧ t = ru i))
    (hsucc :
      min (ru (finRotate n i)) (rv (finRotate n i)) < t ∧
        t < max (ru (finRotate n i)) (rv (finRotate n i)))
    (hpred :
      min (ru ((finRotate n).symm i))
          (rv ((finRotate n).symm i)) < t ∧
        t < max (ru ((finRotate n).symm i))
          (rv ((finRotate n).symm i)))
    (ht : t.val = 3) :
    (
      (min (ru (finRotate n i))
          (rv (finRotate n i))).val = 1 ∧
      (min (ru ((finRotate n).symm i))
          (rv ((finRotate n).symm i))).val = 2
    ) ∨
    (
      (min (ru (finRotate n i))
          (rv (finRotate n i))).val = 2 ∧
      (min (ru ((finRotate n).symm i))
          (rv ((finRotate n).symm i))).val = 1
    ) := by
  let a : Fin (n + n) :=
    min (ru (finRotate n i)) (rv (finRotate n i))
  let b : Fin (n + n) :=
    min (ru ((finRotate n).symm i))
      (rv ((finRotate n).symm i))

  have hd :=
    ordered_cycle_zero_cut_two_low_ranks_distinct
      (by omega : 4 ≤ n)
      ru rv hru hrv hruv
      hzero hsucc hpred

  have ha0 : a ≠ 0 := by
    simpa only [a] using hd.1

  have hb0 : b ≠ 0 := by
    simpa only [b] using hd.2.1

  have hab : a ≠ b := by
    simpa only [a, b] using hd.2.2

  have haPosFin : (0 : Fin (n + n)) < a :=
    (Fin.pos_iff_ne_zero' a).2 ha0
  have hbPosFin : (0 : Fin (n + n)) < b :=
    (Fin.pos_iff_ne_zero' b).2 hb0

  have haPos : 0 < a.val := haPosFin
  have hbPos : 0 < b.val := hbPosFin

  have hat : a.val < t.val := hsucc.1

  have hbt : b.val < t.val := hpred.1

  have habv : a.val ≠ b.val := by
    intro h
    exact hab (Fin.ext h)

  by_cases hablt : a.val < b.val

  · left
    change a.val = 1 ∧ b.val = 2
    constructor <;> omega

  · right
    have hblt : b.val < a.val := by
      omega
    change a.val = 2 ∧ b.val = 1
    constructor <;> omega

/-!
The zero chord has ranks `0` and `3`. Its neighbors have near endpoints at `1`
and `2`. Removing the gaps between `0` and `1` and between `2` and `3` leaves
four degree-two vertices. Suppression joins the two neighboring chords and
reduces the chord count by two.
-/

end GraphFormalization.CycleBridge.Cycle


namespace GraphFormalization.CycleBridge.Cycle

universe u
open _root_.SimpleGraph
open TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-!
## Chordless conflict cycles of length five

Index the five bridges by `Fin 5` and apply
`hasTopologicalMinor_K5_or_K33_of_exact_C5` to their routed endpoints.
-/

/-- Reindex the five positions of a conflict cycle of length five. -/
private noncomputable def conflictC5Index
    (D : Cycle C.conflictGraph)
    (hlen : D.walk.length = 5) :
    Fin 5 ↪ Fin D.walk.length where
  toFun i :=
    ⟨i.val, by
      rw [hlen]
      exact i.isLt⟩
  inj' := by
    intro i j h
    apply Fin.ext
    exact congrArg
      (fun z : Fin D.walk.length => z.val) h

/-- Reindex the five bridges of a length-five conflict cycle. -/
private noncomputable def conflictC5Embedding
    (D : Cycle C.conflictGraph)
    (hlen : D.walk.length = 5) :
    Fin 5 ↪ C.Bridge :=
  (C.conflictC5Index D hlen).trans D.vertexAt

/-- Reindexing commutes with one cyclic rotation. -/
private theorem conflictC5Index_finRotate
    (D : Cycle C.conflictGraph)
    (hlen : D.walk.length = 5)
    (i : Fin 5) :
    C.conflictC5Index D hlen (finRotate 5 i) =
      finRotate D.walk.length
        (C.conflictC5Index D hlen i) := by
  apply Fin.ext
  fin_cases i <;>
    simp [conflictC5Index, hlen, finRotate_apply, Fin.val_add]

/-- Every chordless conflict cycle of length five already yields a
Kuratowski subdivision. -/
theorem hasTopologicalMinor_K5_or_K33_of_chordless_conflict_C5
    (D : Cycle C.conflictGraph)
    (hD : D.walk.IsChordless)
    (hlen : D.walk.length = 5) :
    HasTopologicalMinor G K5 ∨
      HasTopologicalMinor G K33 := by
  classical

  obtain
    ⟨x, y, routes, hAlt, _hInt⟩ :=
      C.exists_routes_of_isChordless_conflict_cycle
        D hD (by omega)

  let e : Fin 5 ↪ Fin D.walk.length :=
    C.conflictC5Index D hlen

  let B : Fin 5 ↪ C.Bridge :=
    C.conflictC5Embedding D hlen

  let x5 : Fin 5 → V :=
    fun i => x (e i)

  let y5 : Fin 5 → V :=
    fun i => y (e i)

  have hx5 (i : Fin 5) :
      x5 i ∈ (B i).attachments := by
    simpa [x5, B, e,
      conflictC5Embedding, conflictC5Index] using
      (routes (e i)).left_attachment

  have hy5 (i : Fin 5) :
      y5 i ∈ (B i).attachments := by
    simpa [y5, B, e,
      conflictC5Embedding, conflictC5Index] using
      (routes (e i)).right_attachment

  have hrot (i : Fin 5) :
      e (finRotate 5 i) =
        finRotate D.walk.length (e i) := by
    simpa [e] using
      C.conflictC5Index_finRotate D hlen i

  have hAlt5 :
      ∀ i j : Fin 5, i ≠ j →
        (C.Alternates
            {x5 i, y5 i}
            {x5 j, y5 j} ↔
          finRotate 5 i = j ∨
            finRotate 5 j = i) := by
    intro i j hij

    have heij : e i ≠ e j :=
      e.injective.ne hij

    have h :=
      hAlt (e i) (e j) heij

    have hcycle :
        (finRotate D.walk.length (e i) = e j ∨
          finRotate D.walk.length (e j) = e i) ↔
        (finRotate 5 i = j ∨
          finRotate 5 j = i) := by
      rw [← hrot i, ← hrot j]
      constructor
      · rintro (hij' | hji')
        · exact Or.inl (e.injective hij')
        · exact Or.inr (e.injective hji')
      · rintro (hij' | hji')
        · exact Or.inl (congrArg e hij')
        · exact Or.inr (congrArg e hji')

    simpa [x5, y5] using h.trans hcycle

  exact
    C.hasTopologicalMinor_K5_or_K33_of_exact_C5
      B x5 y5 hx5 hy5 hAlt5

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle

universe u

open _root_.SimpleGraph
open TopologicalMinor

variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-!
## Smoothing the ordered long-cycle chord diagram

For a separated long odd conflict cycle, the zero-cut analysis gives a
distinguished chord `i`, its successor `s`, and its predecessor `p`.

Deleting `i` and merging the two neighbouring chords must reduce the
intersection cycle from `Cₙ` to `Cₙ₋₂`.  The lemmas below prove the exact
crossing relation of that merged chord.
-/

/-- The minimum and maximum endpoints of one selected pair are distinct
from both endpoints of every other pair. -/
lemma ordered_pair_min_max_ne_endpoints_of_ne
    {n : ℕ}
    (ru rv : Fin n → Fin (n + n))
    (hru : Function.Injective ru)
    (hrv : Function.Injective rv)
    (hruv : ∀ i j, ru i ≠ rv j)
    {i j : Fin n} (hij : i ≠ j) :
    (min (ru i) (rv i) ≠ ru j ∧
      min (ru i) (rv i) ≠ rv j) ∧
    (max (ru i) (rv i) ≠ ru j ∧
      max (ru i) (rv i) ≠ rv j) := by
  have huu : ru i ≠ ru j := hru.ne hij
  have hvv : rv i ≠ rv j := hrv.ne hij
  have huv : ru i ≠ rv j := hruv i j
  have hvu : rv i ≠ ru j := (hruv j i).symm
  rcases le_total (ru i) (rv i) with hle | hle
  · rw [min_eq_left hle, max_eq_right hle]
    exact ⟨⟨huu, huv⟩, ⟨hvu, hvv⟩⟩
  · rw [min_eq_right hle, max_eq_left hle]
    exact ⟨⟨hvu, hvv⟩, ⟨huu, huv⟩⟩

/-- The larger endpoint of one pair is distinct from both endpoints of
every other pair. -/
private lemma ordered_pair_max_ne_endpoints_of_ne
    {n : ℕ}
    (ru rv : Fin n → Fin (n + n))
    (hru : Function.Injective ru)
    (hrv : Function.Injective rv)
    (hruv : ∀ i j, ru i ≠ rv j)
    {i j : Fin n} (hij : i ≠ j) :
    max (ru i) (rv i) ≠ ru j ∧
      max (ru i) (rv i) ≠ rv j :=
  (ordered_pair_min_max_ne_endpoints_of_ne
    ru rv hru hrv hruv hij).2

/-- The smaller endpoint of one pair is distinct from both endpoints of
every other pair. -/
private lemma ordered_pair_min_ne_endpoints_of_ne
    {n : ℕ}
    (ru rv : Fin n → Fin (n + n))
    (hru : Function.Injective ru)
    (hrv : Function.Injective rv)
    (hruv : ∀ i j, ru i ≠ rv j)
    {i j : Fin n} (hij : i ≠ j) :
    min (ru i) (rv i) ≠ ru j ∧
      min (ru i) (rv i) ≠ rv j :=
  (ordered_pair_min_max_ne_endpoints_of_ne
    ru rv hru hrv hruv hij).1

/-- If two anchored chords start below a third chord, then the chord joining
their free endpoints crosses the third chord exactly when precisely one of
the two anchored chords crosses it. -/
private lemma endpointCross_low_anchors_xor
    {m : ℕ}
    (l r a b c d : Fin m)
    (hla : l < a)
    (hrb : r < b)
    (hlc : l < c)
    (hld : l < d)
    (hrc : r < c)
    (hrd : r < d)
    (hab : a ≠ b)
    (hac : a ≠ c)
    (had : a ≠ d)
    (hbc : b ≠ c)
    (hbd : b ≠ d)
    (hcd : c ≠ d) :
    endpointCross a b c d ↔
      (endpointCross l a c d ∧
          ¬ endpointCross r b c d) ∨
        (¬ endpointCross l a c d ∧
          endpointCross r b c d) := by
  rcases lt_or_gt_of_ne hab with hab | hba
  · rcases lt_or_gt_of_ne hcd with hcd | hdc
    · unfold endpointCross
      simp only [
        min_eq_left hab.le, max_eq_right hab.le,
        min_eq_left hcd.le, max_eq_right hcd.le,
        min_eq_left hla.le, max_eq_right hla.le,
        min_eq_left hrb.le, max_eq_right hrb.le
      ]
      omega
    · unfold endpointCross
      simp only [
        min_eq_left hab.le, max_eq_right hab.le,
        min_eq_right hdc.le, max_eq_left hdc.le,
        min_eq_left hla.le, max_eq_right hla.le,
        min_eq_left hrb.le, max_eq_right hrb.le
      ]
      omega
  · rcases lt_or_gt_of_ne hcd with hcd | hdc
    · unfold endpointCross
      simp only [
        min_eq_right hba.le, max_eq_left hba.le,
        min_eq_left hcd.le, max_eq_right hcd.le,
        min_eq_left hla.le, max_eq_right hla.le,
        min_eq_left hrb.le, max_eq_right hrb.le
      ]
      omega
    · unfold endpointCross
      simp only [
        min_eq_right hba.le, max_eq_left hba.le,
        min_eq_right hdc.le, max_eq_left hdc.le,
        min_eq_left hla.le, max_eq_right hla.le,
        min_eq_left hrb.le, max_eq_right hrb.le
      ]
      omega

/-- Reverse version of `endpointCross_low_anchors_xor`. -/
private lemma endpointCross_high_anchors_xor
    {m : ℕ}
    (a b l r c d : Fin m)
    (hal : a < l)
    (hbr : b < r)
    (hcl : c < l)
    (hdl : d < l)
    (hcr : c < r)
    (hdr : d < r)
    (hab : a ≠ b)
    (hac : a ≠ c)
    (had : a ≠ d)
    (hbc : b ≠ c)
    (hbd : b ≠ d)
    (hcd : c ≠ d) :
    endpointCross a b c d ↔
      (endpointCross a l c d ∧
          ¬ endpointCross b r c d) ∨
        (¬ endpointCross a l c d ∧
          endpointCross b r c d) := by
  rcases lt_or_gt_of_ne hab with hab | hba
  · rcases lt_or_gt_of_ne hcd with hcd | hdc
    · unfold endpointCross
      simp only [
        min_eq_left hab.le, max_eq_right hab.le,
        min_eq_left hcd.le, max_eq_right hcd.le,
        min_eq_left hal.le, max_eq_right hal.le,
        min_eq_left hbr.le, max_eq_right hbr.le
      ]
      omega
    · unfold endpointCross
      simp only [
        min_eq_left hab.le, max_eq_right hab.le,
        min_eq_right hdc.le, max_eq_left hdc.le,
        min_eq_left hal.le, max_eq_right hal.le,
        min_eq_left hbr.le, max_eq_right hbr.le
      ]
      omega
  · rcases lt_or_gt_of_ne hcd with hcd | hdc
    · unfold endpointCross
      simp only [
        min_eq_right hba.le, max_eq_left hba.le,
        min_eq_left hcd.le, max_eq_right hcd.le,
        min_eq_left hal.le, max_eq_right hal.le,
        min_eq_left hbr.le, max_eq_right hbr.le
      ]
      omega
    · unfold endpointCross
      simp only [
        min_eq_right hba.le, max_eq_left hba.le,
        min_eq_right hdc.le, max_eq_left hdc.le,
        min_eq_left hal.le, max_eq_right hal.le,
        min_eq_left hbr.le, max_eq_right hbr.le
      ]
      omega

/-- The successor chord crosses a surviving chord precisely when that
surviving chord is the second successor of `i`. -/
private lemma ordered_cycle_successor_cross_iff
    {n : ℕ} [NeZero n]
    (ru rv : Fin n → Fin (n + n))
    (hcross : ∀ a b, a ≠ b →
      (endpointCross (ru a) (rv a) (ru b) (rv b) ↔
        finRotate n a = b ∨
          finRotate n b = a))
    {i j : Fin n}
    (hji : j ≠ i)
    (hjs : j ≠ finRotate n i) :
    endpointCross
        (ru (finRotate n i))
        (rv (finRotate n i))
        (ru j) (rv j) ↔
      finRotate n (finRotate n i) = j := by
  have hsne :
      finRotate n i ≠ j :=
    hjs.symm

  have h :=
    hcross (finRotate n i) j hsne

  constructor
  · intro hc
    rcases h.mp hc with hs | hj
    · exact hs
    · exfalso
      apply hji
      apply (finRotate n).injective
      exact hj
  · intro hs
    exact h.mpr (Or.inl hs)

/-- The predecessor chord crosses a surviving chord precisely when that
surviving chord is the second predecessor of `i`. -/
private lemma ordered_cycle_predecessor_cross_iff
    {n : ℕ} [NeZero n]
    (ru rv : Fin n → Fin (n + n))
    (hcross : ∀ a b, a ≠ b →
      (endpointCross (ru a) (rv a) (ru b) (rv b) ↔
        finRotate n a = b ∨
          finRotate n b = a))
    {i j : Fin n}
    (hji : j ≠ i)
    (hjp : j ≠ (finRotate n).symm i) :
    endpointCross
        (ru ((finRotate n).symm i))
        (rv ((finRotate n).symm i))
        (ru j) (rv j) ↔
      finRotate n j = (finRotate n).symm i := by
  have hpne :
      (finRotate n).symm i ≠ j :=
    hjp.symm

  have h :=
    hcross ((finRotate n).symm i) j hpne

  constructor
  · intro hc
    rcases h.mp hc with hp | hj
    · exfalso
      apply hji
      have hpi :
          finRotate n ((finRotate n).symm i) = i :=
        (finRotate n).apply_symm_apply i
      exact (hpi.symm.trans hp).symm
    · exact hj
  · intro hj
    exact h.mpr (Or.inr hj)

/-- The second successor and second predecessor of a vertex of `Cₙ` are
different for `n ≥ 7`. -/
lemma finRotate_second_successor_ne_second_predecessor
    {n : ℕ} [NeZero n]
    (hn : 7 ≤ n)
    (i : Fin n) :
    finRotate n (finRotate n i) ≠
      (finRotate n).symm ((finRotate n).symm i) := by
  let σ : Equiv.Perm (Fin n) := finRotate n

  intro h

  change
    σ (σ i) = σ.symm (σ.symm i) at h

  have hfour :
      σ (σ (σ (σ i))) = i := by
    have hh :=
      congrArg
        (fun z : Fin n => σ (σ z)) h
    simpa only [σ.apply_symm_apply] using hh

  have hpos : 0 < n := by
    omega

  let q : ℕ → Fin n := fun r =>
    i + ⟨r % n, Nat.mod_lt _ hpos⟩

  have hq0 :
      q 0 = i := by
    simp [q]

  have hqsucc
      (r : ℕ) (hr : r + 1 < n) :
      σ (q r) = q (r + 1) := by
    change
      finRotate n (q r) = q (r + 1)
    rw [finRotate_apply]
    dsimp [q]
    rw [add_assoc]
    apply congrArg (fun z : Fin n => i + z)
    apply Fin.ext
    simp only [Fin.val_add, Fin.val_one']
    have hr0 : r < n := by
      omega
    have h1n : 1 < n := by
      omega
    change
      (r % n + 1 % n) % n =
        (r + 1) % n
    rw [
      Nat.mod_eq_of_lt hr0,
      Nat.mod_eq_of_lt h1n,
      Nat.mod_eq_of_lt hr
    ]

  have hqeq
      {r s : ℕ}
      (hr : r < n)
      (hs : s < n)
      (h : q r = q s) :
      r = s := by
    dsimp [q] at h
    have h' :
        (⟨r % n, Nat.mod_lt _ hpos⟩ : Fin n) =
          ⟨s % n, Nat.mod_lt _ hpos⟩ :=
      add_left_cancel h
    have hv :=
      congrArg
        (fun z : Fin n => z.val) h'
    change r % n = s % n at hv
    simpa only [
      Nat.mod_eq_of_lt hr,
      Nat.mod_eq_of_lt hs
    ] using hv

  have hq1 :
      q 1 = σ i := by
    have h := hqsucc 0 (by omega)
    rw [hq0] at h
    exact h.symm

  have hq2 :
      q 2 = σ (σ i) := by
    have h := hqsucc 1 (by omega)
    rw [hq1] at h
    exact h.symm

  have hq3 :
      q 3 = σ (σ (σ i)) := by
    have h := hqsucc 2 (by omega)
    rw [hq2] at h
    exact h.symm

  have hq4 :
      q 4 = σ (σ (σ (σ i))) := by
    have h := hqsucc 3 (by omega)
    rw [hq3] at h
    exact h.symm

  have h40 :
      q 4 = q 0 := by
    rw [hq4, hfour, hq0]

  have hbad :
      (4 : ℕ) = 0 :=
    hqeq
      (r := 4) (s := 0)
      (by omega) (by omega) h40

  omega

/-- A smoothed chord cannot acquire the same surviving chord as both of
its new neighbours. -/
private lemma ordered_cycle_smoothing_neighbour_exclusive
    {n : ℕ} [NeZero n]
    (hn : 7 ≤ n)
    {i j : Fin n} :
    ¬ (
      finRotate n (finRotate n i) = j ∧
      finRotate n j = (finRotate n).symm i
    ) := by
  rintro ⟨hs, hp⟩

  have hp' :
      j =
        (finRotate n).symm
          ((finRotate n).symm i) := by
    apply (finRotate n).injective
    calc
      finRotate n j =
          (finRotate n).symm i := hp
      _ =
          finRotate n
            ((finRotate n).symm
              ((finRotate n).symm i)) := by
            symm
            exact
              (finRotate n).apply_symm_apply
                ((finRotate n).symm i)

  exact
    finRotate_second_successor_ne_second_predecessor
      hn i (hs.trans hp')

/-- Forward zero-cut smoothing: joining the two far endpoints of the
successor and predecessor chords crosses exactly the second successor and
second predecessor. -/
private theorem ordered_cycle_zero_cut_merged_high_cross_iff
    {n : ℕ} [NeZero n] [NeZero (n + n)]
    (hn : 7 ≤ n)
    (ru rv : Fin n → Fin (n + n))
    (hru : Function.Injective ru)
    (hrv : Function.Injective rv)
    (hruv : ∀ a b, ru a ≠ rv b)
    (hcross : ∀ a b, a ≠ b →
      (endpointCross (ru a) (rv a) (ru b) (rv b) ↔
        finRotate n a = b ∨
          finRotate n b = a))
    {i : Fin n} {t : Fin (n + n)}
    (hsucc :
      min (ru (finRotate n i))
          (rv (finRotate n i)) < t ∧
        t <
          max (ru (finRotate n i))
            (rv (finRotate n i)))
    (hpred :
      min (ru ((finRotate n).symm i))
          (rv ((finRotate n).symm i)) < t ∧
        t <
          max (ru ((finRotate n).symm i))
            (rv ((finRotate n).symm i)))
    (hright : ∀ j,
      j ≠ i →
      j ≠ finRotate n i →
      j ≠ (finRotate n).symm i →
        t < min (ru j) (rv j))
    {j : Fin n}
    (hji : j ≠ i)
    (hjs : j ≠ finRotate n i)
    (hjp : j ≠ (finRotate n).symm i) :
    endpointCross
        (max (ru (finRotate n i))
          (rv (finRotate n i)))
        (max (ru ((finRotate n).symm i))
          (rv ((finRotate n).symm i)))
        (ru j) (rv j) ↔
      finRotate n (finRotate n i) = j ∨
        finRotate n j = (finRotate n).symm i := by
  let s : Fin n := finRotate n i
  let p : Fin n := (finRotate n).symm i

  let ls : Fin (n + n) :=
    min (ru s) (rv s)
  let lp : Fin (n + n) :=
    min (ru p) (rv p)
  let as : Fin (n + n) :=
    max (ru s) (rv s)
  let ap : Fin (n + n) :=
    max (ru p) (rv p)

  have hsji : s ≠ j := by
    simpa only [s] using hjs.symm

  have hpji : p ≠ j := by
    simpa only [p] using hjp.symm

  have hjmin :
      t < min (ru j) (rv j) :=
    hright j hji hjs hjp

  have htuj : t < ru j :=
    lt_of_lt_of_le
      hjmin (min_le_left _ _)

  have htvj : t < rv j :=
    lt_of_lt_of_le
      hjmin (min_le_right _ _)

  have hls_t : ls < t := by
    simpa only [ls, s] using hsucc.1

  have hlp_t : lp < t := by
    simpa only [lp, p] using hpred.1

  have ht_as : t < as := by
    simpa only [as, s] using hsucc.2

  have ht_ap : t < ap := by
    simpa only [ap, p] using hpred.2

  have hls_as : ls < as :=
    lt_trans hls_t ht_as

  have hlp_ap : lp < ap :=
    lt_trans hlp_t ht_ap

  have hls_uj : ls < ru j :=
    lt_trans hls_t htuj

  have hls_vj : ls < rv j :=
    lt_trans hls_t htvj

  have hlp_uj : lp < ru j :=
    lt_trans hlp_t htuj

  have hlp_vj : lp < rv j :=
    lt_trans hlp_t htvj

  have hsap :
      as ≠ ap := by
    simpa only [as, ap, s, p] using
      (ordered_cycle_zero_cut_two_high_ranks_distinct
        (by omega : 4 ≤ n)
        ru rv hru hrv hruv (i := i))

  have hsne :=
    ordered_pair_max_ne_endpoints_of_ne
      ru rv hru hrv hruv hsji

  have hpne :=
    ordered_pair_max_ne_endpoints_of_ne
      ru rv hru hrv hruv hpji

  have has_ru : as ≠ ru j := by
    simpa only [as] using hsne.1

  have has_rv : as ≠ rv j := by
    simpa only [as] using hsne.2

  have hap_ru : ap ≠ ru j := by
    simpa only [ap] using hpne.1

  have hap_rv : ap ≠ rv j := by
    simpa only [ap] using hpne.2

  have hruvrv : ru j ≠ rv j :=
    hruv j j

  have hxor :
      endpointCross as ap (ru j) (rv j) ↔
        (endpointCross ls as (ru j) (rv j) ∧
            ¬ endpointCross lp ap (ru j) (rv j)) ∨
          (¬ endpointCross ls as (ru j) (rv j) ∧
            endpointCross lp ap (ru j) (rv j)) := by
    exact
      endpointCross_low_anchors_xor
        ls lp as ap (ru j) (rv j)
        hls_as hlp_ap
        hls_uj hls_vj
        hlp_uj hlp_vj
        hsap
        has_ru has_rv
        hap_ru hap_rv
        hruvrv

  have hsNorm :
      endpointCross ls as (ru j) (rv j) ↔
        endpointCross (ru s) (rv s)
          (ru j) (rv j) := by
    simpa only [ls, as] using
      (endpointCross_min_max_iff
        (ru s) (rv s)
        (ru j) (rv j))

  have hpNorm :
      endpointCross lp ap (ru j) (rv j) ↔
        endpointCross (ru p) (rv p)
          (ru j) (rv j) := by
    simpa only [lp, ap] using
      (endpointCross_min_max_iff
        (ru p) (rv p)
        (ru j) (rv j))

  have hsCross :
      endpointCross ls as (ru j) (rv j) ↔
        finRotate n (finRotate n i) = j := by
    calc
      endpointCross ls as (ru j) (rv j) ↔
          endpointCross (ru s) (rv s)
            (ru j) (rv j) := hsNorm
      _ ↔ finRotate n (finRotate n i) = j := by
        simpa only [s] using
          (ordered_cycle_successor_cross_iff
            ru rv hcross hji hjs)

  have hpCross :
      endpointCross lp ap (ru j) (rv j) ↔
        finRotate n j = (finRotate n).symm i := by
    calc
      endpointCross lp ap (ru j) (rv j) ↔
          endpointCross (ru p) (rv p)
            (ru j) (rv j) := hpNorm
      _ ↔ finRotate n j =
          (finRotate n).symm i := by
        simpa only [p] using
          (ordered_cycle_predecessor_cross_iff
            ru rv hcross hji hjp)

  have hExclusive :
      ¬ (
        finRotate n (finRotate n i) = j ∧
        finRotate n j = (finRotate n).symm i
      ) :=
    ordered_cycle_smoothing_neighbour_exclusive hn

  constructor

  · intro hc
    rcases hxor.mp hc with hx | hx
    · exact Or.inl (hsCross.mp hx.1)
    · exact Or.inr (hpCross.mp hx.2)

  · intro h
    apply hxor.mpr
    rcases h with hs | hp
    · left
      refine ⟨hsCross.mpr hs, ?_⟩
      intro hpc
      exact hExclusive
        ⟨hs, hpCross.mp hpc⟩
    · right
      refine ⟨?_, hpCross.mpr hp⟩
      intro hsc
      exact hExclusive
        ⟨hsCross.mp hsc, hp⟩

/-- Reverse zero-cut smoothing.  The zero ownership is included explicitly
because it is needed to prove that the two lower endpoints are distinct. -/
private theorem ordered_cycle_zero_cut_merged_low_cross_iff_of_zero
    {n : ℕ} [NeZero n] [NeZero (n + n)]
    (hn : 7 ≤ n)
    (ru rv : Fin n → Fin (n + n))
    (hru : Function.Injective ru)
    (hrv : Function.Injective rv)
    (hruv : ∀ a b, ru a ≠ rv b)
    (hcross : ∀ a b, a ≠ b →
      (endpointCross (ru a) (rv a) (ru b) (rv b) ↔
        finRotate n a = b ∨
          finRotate n b = a))
    {i : Fin n} {t : Fin (n + n)}
    (hzero :
      (ru i = 0 ∧ t = rv i) ∨
        (rv i = 0 ∧ t = ru i))
    (hsucc :
      min (ru (finRotate n i))
          (rv (finRotate n i)) < t ∧
        t <
          max (ru (finRotate n i))
            (rv (finRotate n i)))
    (hpred :
      min (ru ((finRotate n).symm i))
          (rv ((finRotate n).symm i)) < t ∧
        t <
          max (ru ((finRotate n).symm i))
            (rv ((finRotate n).symm i)))
    (hleft : ∀ j,
      j ≠ i →
      j ≠ finRotate n i →
      j ≠ (finRotate n).symm i →
        max (ru j) (rv j) < t)
    {j : Fin n}
    (hji : j ≠ i)
    (hjs : j ≠ finRotate n i)
    (hjp : j ≠ (finRotate n).symm i) :
    endpointCross
        (min (ru (finRotate n i))
          (rv (finRotate n i)))
        (min (ru ((finRotate n).symm i))
          (rv ((finRotate n).symm i)))
        (ru j) (rv j) ↔
      finRotate n (finRotate n i) = j ∨
        finRotate n j = (finRotate n).symm i := by
  let s : Fin n := finRotate n i
  let p : Fin n := (finRotate n).symm i

  let as : Fin (n + n) :=
    min (ru s) (rv s)
  let ap : Fin (n + n) :=
    min (ru p) (rv p)
  let hs : Fin (n + n) :=
    max (ru s) (rv s)
  let hp : Fin (n + n) :=
    max (ru p) (rv p)

  have hsji : s ≠ j := by
    simpa only [s] using hjs.symm

  have hpji : p ≠ j := by
    simpa only [p] using hjp.symm

  have hjmax :
      max (ru j) (rv j) < t :=
    hleft j hji hjs hjp

  have hujt : ru j < t :=
    lt_of_le_of_lt
      (le_max_left _ _) hjmax

  have hvjt : rv j < t :=
    lt_of_le_of_lt
      (le_max_right _ _) hjmax

  have has_t : as < t := by
    simpa only [as, s] using hsucc.1

  have hap_t : ap < t := by
    simpa only [ap, p] using hpred.1

  have ht_hs : t < hs := by
    simpa only [hs, s] using hsucc.2

  have ht_hp : t < hp := by
    simpa only [hp, p] using hpred.2

  have has_hs : as < hs :=
    lt_trans has_t ht_hs

  have hap_hp : ap < hp :=
    lt_trans hap_t ht_hp

  have huj_hs : ru j < hs :=
    lt_trans hujt ht_hs

  have hvj_hs : rv j < hs :=
    lt_trans hvjt ht_hs

  have huj_hp : ru j < hp :=
    lt_trans hujt ht_hp

  have hvj_hp : rv j < hp :=
    lt_trans hvjt ht_hp

  have hasap :
      as ≠ ap := by
    simpa only [as, ap, s, p] using
      (ordered_cycle_zero_cut_two_low_ranks_distinct
        (by omega : 4 ≤ n)
        ru rv hru hrv hruv
        hzero hsucc hpred).2.2

  have hsne :=
    ordered_pair_min_ne_endpoints_of_ne
      ru rv hru hrv hruv hsji

  have hpne :=
    ordered_pair_min_ne_endpoints_of_ne
      ru rv hru hrv hruv hpji

  have has_ru : as ≠ ru j := by
    simpa only [as] using hsne.1

  have has_rv : as ≠ rv j := by
    simpa only [as] using hsne.2

  have hap_ru : ap ≠ ru j := by
    simpa only [ap] using hpne.1

  have hap_rv : ap ≠ rv j := by
    simpa only [ap] using hpne.2

  have hruvrv : ru j ≠ rv j :=
    hruv j j

  have hxor :
      endpointCross as ap (ru j) (rv j) ↔
        (endpointCross as hs (ru j) (rv j) ∧
            ¬ endpointCross ap hp (ru j) (rv j)) ∨
          (¬ endpointCross as hs (ru j) (rv j) ∧
            endpointCross ap hp (ru j) (rv j)) := by
    exact
      endpointCross_high_anchors_xor
        as ap hs hp (ru j) (rv j)
        has_hs hap_hp
        huj_hs hvj_hs
        huj_hp hvj_hp
        hasap
        has_ru has_rv
        hap_ru hap_rv
        hruvrv

  have hsNorm :
      endpointCross as hs (ru j) (rv j) ↔
        endpointCross (ru s) (rv s)
          (ru j) (rv j) := by
    simpa only [as, hs] using
      (endpointCross_min_max_iff
        (ru s) (rv s)
        (ru j) (rv j))

  have hpNorm :
      endpointCross ap hp (ru j) (rv j) ↔
        endpointCross (ru p) (rv p)
          (ru j) (rv j) := by
    simpa only [ap, hp] using
      (endpointCross_min_max_iff
        (ru p) (rv p)
        (ru j) (rv j))

  have hsCross :
      endpointCross as hs (ru j) (rv j) ↔
        finRotate n (finRotate n i) = j := by
    calc
      endpointCross as hs (ru j) (rv j) ↔
          endpointCross (ru s) (rv s)
            (ru j) (rv j) := hsNorm
      _ ↔ finRotate n (finRotate n i) = j := by
        simpa only [s] using
          (ordered_cycle_successor_cross_iff
            ru rv hcross hji hjs)

  have hpCross :
      endpointCross ap hp (ru j) (rv j) ↔
        finRotate n j =
          (finRotate n).symm i := by
    calc
      endpointCross ap hp (ru j) (rv j) ↔
          endpointCross (ru p) (rv p)
            (ru j) (rv j) := hpNorm
      _ ↔ finRotate n j =
          (finRotate n).symm i := by
        simpa only [p] using
          (ordered_cycle_predecessor_cross_iff
            ru rv hcross hji hjp)

  have hExclusive :
      ¬ (
        finRotate n (finRotate n i) = j ∧
        finRotate n j =
          (finRotate n).symm i
      ) :=
    ordered_cycle_smoothing_neighbour_exclusive hn

  constructor

  · intro hc
    rcases hxor.mp hc with hx | hx
    · exact Or.inl (hsCross.mp hx.1)
    · exact Or.inr (hpCross.mp hx.2)

  · intro h
    apply hxor.mpr
    rcases h with hs' | hp'
    · left
      refine ⟨hsCross.mpr hs', ?_⟩
      intro hpc
      exact hExclusive
        ⟨hs', hpCross.mp hpc⟩
    · right
      refine ⟨?_, hpCross.mpr hp'⟩
      intro hsc
      exact hExclusive
        ⟨hsCross.mp hsc, hp'⟩

/-- Exact smoothing kernel for every separated cycle chord diagram of
length at least seven. -/
private theorem ordered_cycle_chord_diagram_smoothing_crossing
    {n : ℕ} [NeZero n] [NeZero (n + n)]
    (hn : 7 ≤ n)
    (ru rv : Fin n → Fin (n + n))
    (hru : Function.Injective ru)
    (hrv : Function.Injective rv)
    (hruv : ∀ a b, ru a ≠ rv b)
    (hcross : ∀ a b, a ≠ b →
      (endpointCross (ru a) (rv a) (ru b) (rv b) ↔
        finRotate n a = b ∨
          finRotate n b = a)) :
    ∃ i t,
      ((ru i = 0 ∧ t = rv i) ∨
        (rv i = 0 ∧ t = ru i)) ∧
      0 < t ∧
      (
        (
          t.val = 3 ∧
          (∀ j,
            j ≠ i →
            j ≠ finRotate n i →
            j ≠ (finRotate n).symm i →
              t < min (ru j) (rv j)) ∧
          ∀ j,
            j ≠ i →
            j ≠ finRotate n i →
            j ≠ (finRotate n).symm i →
              (endpointCross
                  (max (ru (finRotate n i))
                    (rv (finRotate n i)))
                  (max (ru ((finRotate n).symm i))
                    (rv ((finRotate n).symm i)))
                  (ru j) (rv j) ↔
                finRotate n (finRotate n i) = j ∨
                  finRotate n j =
                    (finRotate n).symm i)
        )
        ∨
        (
          t.val + 3 = n + n ∧
          (∀ j,
            j ≠ i →
            j ≠ finRotate n i →
            j ≠ (finRotate n).symm i →
              max (ru j) (rv j) < t) ∧
          ∀ j,
            j ≠ i →
            j ≠ finRotate n i →
            j ≠ (finRotate n).symm i →
              (endpointCross
                  (min (ru (finRotate n i))
                    (rv (finRotate n i)))
                  (min (ru ((finRotate n).symm i))
                    (rv ((finRotate n).symm i)))
                  (ru j) (rv j) ↔
                finRotate n (finRotate n i) = j ∨
                  finRotate n j =
                    (finRotate n).symm i)
        )
      ) := by
  obtain
    ⟨i, t, hzero, ht, _hsp,
      hsucc, hpred, hside⟩ :=
    ordered_cycle_chord_diagram_zero_cut_exact_three
      hn ru rv hru hrv hruv hcross

  refine ⟨i, t, hzero, ht, ?_⟩

  rcases hside with hright | hleft

  · left
    refine
      ⟨hright.2, hright.1, ?_⟩

    intro j hji hjs hjp

    exact
      ordered_cycle_zero_cut_merged_high_cross_iff
        hn ru rv hru hrv hruv hcross
        hsucc hpred hright.1
        hji hjs hjp

  · right
    refine
      ⟨hleft.2, hleft.1, ?_⟩

    intro j hji hjs hjp

    exact
      ordered_cycle_zero_cut_merged_low_cross_iff_of_zero
        hn ru rv hru hrv hruv hcross
        hzero hsucc hpred hleft.1
        hji hjs hjp

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle

universe u

open _root_.SimpleGraph
open TopologicalMinor

variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-!
## Smoothing a separated long conflict cycle

Follow the successor route from its far endpoint to its near endpoint, cross the gap
on the carrier cycle, and follow the predecessor route outwards. The disjoint
interiors of the routes and the gap make the concatenation simple.
-/

/-- Distinct routed chords in a separated endpoint family have disjoint
supports, not merely disjoint interiors. -/
private theorem separated_route_supports_disjoint
    {n : ℕ}
    (B : Fin n ↪ C.Bridge)
    (x y : Fin n → V)
    (routes : ∀ i, (B i).Route (x i) (y i))
    (f : Fin (n + n) ↪o Fin C.walk.length)
    (ru rv : Fin n → Fin (n + n))
    (hru : Function.Injective ru)
    (hrv : Function.Injective rv)
    (hruv : ∀ i j, ru i ≠ rv j)
    (hfx : ∀ i, C.vertexAt (f (ru i)) = x i)
    (hfy : ∀ i, C.vertexAt (f (rv i)) = y i)
    {i j : Fin n}
    (hij : i ≠ j) :
    Disjoint
      {z | z ∈ (routes i).walk.support}
      {z | z ∈ (routes j).walk.support} := by
  have hxx : x i ≠ x j := by
    intro h
    apply hru.ne hij
    apply f.injective
    apply C.vertexAt.injective
    exact (hfx i).trans (h.trans (hfx j).symm)

  have hxy : x i ≠ y j := by
    intro h
    apply hruv i j
    apply f.injective
    apply C.vertexAt.injective
    exact (hfx i).trans (h.trans (hfy j).symm)

  have hyx : y i ≠ x j := by
    intro h
    apply hruv j i
    apply f.injective
    apply C.vertexAt.injective
    exact (hfx j).trans (h.symm.trans (hfy i).symm)

  have hyy : y i ≠ y j := by
    intro h
    apply hrv.ne hij
    apply f.injective
    apply C.vertexAt.injective
    exact (hfy i).trans (h.trans (hfy j).symm)

  apply Set.disjoint_left.mpr
  intro z hzi hzj

  have hBij : B i ≠ B j :=
    B.injective.ne hij

  obtain ⟨hi, hj⟩ :=
    (routes i).common_vertex_is_endpoint
      (routes j) hBij hzi hzj

  rcases hi with hi | hi <;>
    rcases hj with hj | hj

  · exact hxx (hi.symm.trans hj)
  · exact hxy (hi.symm.trans hj)
  · exact hyx (hi.symm.trans hj)
  · exact hyy (hi.symm.trans hj)

/-- Orient an old route from its larger endpoint rank to its smaller endpoint
rank. Its vertex support is unchanged. -/
private theorem exists_route_from_max_to_min
    {n : ℕ}
    {B : C.Bridge}
    (f : Fin (n + n) ↪o Fin C.walk.length)
    (ru rv : Fin n → Fin (n + n))
    (x y : Fin n → V)
    {i : Fin n}
    (P : B.Route (x i) (y i))
    (hfx : ∀ k, C.vertexAt (f (ru k)) = x k)
    (hfy : ∀ k, C.vertexAt (f (rv k)) = y k) :
    ∃ Q :
        G.Walk
          (C.vertexAt (f (max (ru i) (rv i))))
          (C.vertexAt (f (min (ru i) (rv i)))),
      Q.IsPath ∧
      ∀ z,
        z ∈ Q.support ↔
          z ∈ P.walk.support := by
  rcases le_total (ru i) (rv i) with hle | hle

  · have hmin :
        min (ru i) (rv i) = ru i :=
      min_eq_left hle

    have hmax :
        max (ru i) (rv i) = rv i :=
      max_eq_right hle

    let Q :
        G.Walk
          (C.vertexAt (f (max (ru i) (rv i))))
          (C.vertexAt (f (min (ru i) (rv i)))) :=
      P.walk.reverse.copy
        (by
          rw [hmax]
          exact (hfy i).symm)
        (by
          rw [hmin]
          exact (hfx i).symm)

    refine ⟨Q, ?_, ?_⟩

    · apply
        (Walk.isPath_copy
          P.walk.reverse _ _).mpr
      exact P.isPath.reverse

    · intro z

      have hcopy :
          Q.support =
            P.walk.reverse.support :=
        Walk.support_copy
          P.walk.reverse
          (by
            rw [hmax]
            exact (hfy i).symm)
          (by
            rw [hmin]
            exact (hfx i).symm)

      rw [hcopy, Walk.support_reverse]
      exact List.mem_reverse

  · have hmin :
        min (ru i) (rv i) = rv i :=
      min_eq_right hle

    have hmax :
        max (ru i) (rv i) = ru i :=
      max_eq_left hle

    let Q :
        G.Walk
          (C.vertexAt (f (max (ru i) (rv i))))
          (C.vertexAt (f (min (ru i) (rv i)))) :=
      P.walk.copy
        (by
          rw [hmax]
          exact (hfx i).symm)
        (by
          rw [hmin]
          exact (hfy i).symm)

    refine ⟨Q, ?_, ?_⟩

    · apply
        (Walk.isPath_copy
          P.walk _ _).mpr
      exact P.isPath

    · intro z

      have hcopy :
          Q.support =
            P.walk.support :=
        Walk.support_copy
          P.walk
          (by
            rw [hmax]
            exact (hfx i).symm)
          (by
            rw [hmin]
            exact (hfy i).symm)

      rw [hcopy]

/-- Two consecutive endpoint ranks determine a carrier-cycle path whose only
marked vertices are its two endpoints. -/
private theorem exists_arc_between_rank_one_two
    {n : ℕ}
    [NeZero (n + n)]
    (f : Fin (n + n) ↪o Fin C.walk.length)
    {a b : Fin (n + n)}
    (hab :
      (a.val = 1 ∧ b.val = 2) ∨
        (a.val = 2 ∧ b.val = 1)) :
    ∃ A :
        G.Walk
          (C.vertexAt (f a))
          (C.vertexAt (f b)),
      A.IsPath ∧
      (∀ z ∈ A.support,
        z ∈ C.vertices) ∧
      ∀ q : Fin (n + n),
        C.vertexAt (f q) ∈ A.support →
          q = a ∨ q = b := by
  classical

  rcases hab with hab | hab

  · have hab' : a < b := by
      change a.val < b.val
      omega

    let A :=
      C.forwardArc
        (f a) (f b)
        (f.monotone hab'.le)

    refine
      ⟨A,
        C.forwardArc_isPath
          (f a) (f b)
          (f.monotone hab'.le),
        ?_, ?_⟩

    · intro z hz
      obtain ⟨k, _, _, hk⟩ :=
        C.mem_forwardArc_support
          (f.monotone hab'.le) hz
      exact hk ▸ C.vertexAt_mem k

    · intro q hq

      obtain ⟨k, hak, hkb, hk⟩ :=
        C.mem_forwardArc_support
          (f.monotone hab'.le) hq

      have hkq : k = f q := by
        apply C.vertexAt.injective
        exact hk.trans rfl

      subst k

      have haq : a ≤ q :=
        f.le_iff_le.mp hak

      have hqb : q ≤ b :=
        f.le_iff_le.mp hkb

      by_cases hqa : q = a
      · exact Or.inl hqa

      right
      apply Fin.ext
      have hqa' : a.val < q.val := by
        change a < q
        exact lt_of_le_of_ne haq
          (fun h => hqa h.symm)
      have hqb' : q.val ≤ b.val := hqb
      omega

  · have hba' : b < a := by
      change b.val < a.val
      omega

    let A0 :=
      C.forwardArc
        (f b) (f a)
        (f.monotone hba'.le)

    let A :
        G.Walk
          (C.vertexAt (f a))
          (C.vertexAt (f b)) :=
      A0.reverse

    refine
      ⟨A,
        (C.forwardArc_isPath
          (f b) (f a)
          (f.monotone hba'.le)).reverse,
        ?_, ?_⟩

    · intro z hz

      have hz0 :
          z ∈ A0.support := by
        change z ∈ A0.reverse.support at hz
        rw [Walk.support_reverse] at hz
        exact List.mem_reverse.mp hz

      obtain ⟨k, _, _, hk⟩ :=
        C.mem_forwardArc_support
          (f.monotone hba'.le) hz0

      exact hk ▸ C.vertexAt_mem k

    · intro q hq

      have hq0 :
          C.vertexAt (f q) ∈ A0.support := by
        change
          C.vertexAt (f q) ∈
            A0.reverse.support at hq
        rw [Walk.support_reverse] at hq
        exact List.mem_reverse.mp hq

      obtain ⟨k, hbk, hka, hk⟩ :=
        C.mem_forwardArc_support
          (f.monotone hba'.le) hq0

      have hkq : k = f q := by
        apply C.vertexAt.injective
        exact hk.trans rfl

      subst k

      have hbq : b ≤ q :=
        f.le_iff_le.mp hbk

      have hqa : q ≤ a :=
        f.le_iff_le.mp hka

      by_cases hqa' : q = a
      · exact Or.inl hqa'

      right
      apply Fin.ext

      have hbq' : b.val ≤ q.val := hbq
      have hqa'' : q.val < a.val := by
        change q < a
        exact lt_of_le_of_ne hqa hqa'

      omega

/-- The forward zero-cut smoothing is realized by an actual simple path.

The new path joins the two far endpoints of the successor and predecessor
routes.  Its support is disjoint from every route whose index survives the
smoothing. -/
private theorem exists_forward_smoothed_path
    {n : ℕ}
    [NeZero n] [NeZero (n + n)]
    (hn : 7 ≤ n)
    (B : Fin n ↪ C.Bridge)
    (x y : Fin n → V)
    (routes : ∀ i, (B i).Route (x i) (y i))
    (f : Fin (n + n) ↪o Fin C.walk.length)
    (ru rv : Fin n → Fin (n + n))
    (hru : Function.Injective ru)
    (hrv : Function.Injective rv)
    (hruv : ∀ i j, ru i ≠ rv j)
    (hfx : ∀ i, C.vertexAt (f (ru i)) = x i)
    (hfy : ∀ i, C.vertexAt (f (rv i)) = y i)
    {i : Fin n} {t : Fin (n + n)}
    (hzero :
      (ru i = 0 ∧ t = rv i) ∨
        (rv i = 0 ∧ t = ru i))
    (hsucc :
      min (ru (finRotate n i))
          (rv (finRotate n i)) < t ∧
        t <
          max (ru (finRotate n i))
            (rv (finRotate n i)))
    (hpred :
      min (ru ((finRotate n).symm i))
          (rv ((finRotate n).symm i)) < t ∧
        t <
          max (ru ((finRotate n).symm i))
            (rv ((finRotate n).symm i)))
    (ht : t.val = 3) :
    ∃ W :
        G.Walk
          (C.vertexAt
            (f
              (max
                (ru (finRotate n i))
                (rv (finRotate n i)))))
          (C.vertexAt
            (f
              (max
                (ru ((finRotate n).symm i))
                (rv ((finRotate n).symm i))))),
      W.IsPath ∧
      ∀ j,
        j ≠ i →
        j ≠ finRotate n i →
        j ≠ (finRotate n).symm i →
          Disjoint
            {z | z ∈ W.support}
            {z | z ∈ (routes j).walk.support} := by
  classical

  let s : Fin n := finRotate n i
  let p : Fin n := (finRotate n).symm i

  let ls : Fin (n + n) :=
    min (ru s) (rv s)

  let lp : Fin (n + n) :=
    min (ru p) (rv p)

  let hs : Fin (n + n) :=
    max (ru s) (rv s)

  let hp : Fin (n + n) :=
    max (ru p) (rv p)

  obtain ⟨hsi, hpi, hsp⟩ :=
    finRotate_two_neighbours
      (by omega : 4 ≤ n) i

  have hsi' : s ≠ i := by
    simpa only [s] using hsi

  have hpi' : p ≠ i := by
    simpa only [p] using hpi

  have hsp' : s ≠ p := by
    simpa only [s, p] using hsp

  obtain ⟨Qs, hQs, hQsSupp⟩ :=
    C.exists_route_from_max_to_min
      f ru rv x y
      (i := s)
      (routes s) hfx hfy

  obtain ⟨Qp, hQp, hQpSupp⟩ :=
    C.exists_route_from_max_to_min
      f ru rv x y
      (i := p)
      (routes p) hfx hfy

  have hlow :
      (ls.val = 1 ∧ lp.val = 2) ∨
        (ls.val = 2 ∧ lp.val = 1) := by
    simpa only [ls, lp, s, p] using
      (ordered_cycle_zero_cut_neighbour_low_rank_values
        hn ru rv hru hrv hruv
        hzero hsucc hpred ht)

  obtain ⟨A, hA, hAC, hAmarked⟩ :=
    C.exists_arc_between_rank_one_two
      f hlow

  have hpMinNeS :=
    ordered_pair_min_ne_endpoints_of_ne
      ru rv hru hrv hruv
      (i := p) (j := s) hsp'.symm

  have hsMinNeP :=
    ordered_pair_min_ne_endpoints_of_ne
      ru rv hru hrv hruv
      (i := s) (j := p) hsp'

  have hrouteSP :
      Disjoint
        {z | z ∈ (routes s).walk.support}
        {z | z ∈ (routes p).walk.support} :=
    C.separated_route_supports_disjoint
      B x y routes f ru rv
      hru hrv hruv hfx hfy hsp'

  have hQsA :
      ∀ z,
        z ∈ Qs.support →
        z ∈ A.support →
          z = C.vertexAt (f ls) := by
    intro z hzQ hzA

    have hzOld :
        z ∈ (routes s).walk.support :=
      (hQsSupp z).mp hzQ

    have hzC : z ∈ C.vertices :=
      hAC z hzA

    rcases
        ((routes s).on_cycle_iff_endpoint hzOld).mp hzC with
      hzx | hzy

    · have hzRank :
          C.vertexAt (f (ru s)) ∈ A.support := by
        rw [hfx s]
        exact hzx ▸ hzA

      rcases hAmarked (ru s) hzRank with hruLs | hruLp

      · calc
          z = x s := hzx
          _ = C.vertexAt (f (ru s)) :=
            (hfx s).symm
          _ = C.vertexAt (f ls) := by
            rw [hruLs]

      · exact
          (hpMinNeS.1 hruLp.symm).elim

    · have hzRank :
          C.vertexAt (f (rv s)) ∈ A.support := by
        rw [hfy s]
        exact hzy ▸ hzA

      rcases hAmarked (rv s) hzRank with hrvLs | hrvLp

      · calc
          z = y s := hzy
          _ = C.vertexAt (f (rv s)) :=
            (hfy s).symm
          _ = C.vertexAt (f ls) := by
            rw [hrvLs]

      · exact
          (hpMinNeS.2 hrvLp.symm).elim

  have hAQp :
      ∀ z,
        z ∈ A.support →
        z ∈ Qp.reverse.support →
          z = C.vertexAt (f lp) := by
    intro z hzA hzQrev

    have hzQ :
        z ∈ Qp.support := by
      rw [Walk.support_reverse] at hzQrev
      exact List.mem_reverse.mp hzQrev

    have hzOld :
        z ∈ (routes p).walk.support :=
      (hQpSupp z).mp hzQ

    have hzC : z ∈ C.vertices :=
      hAC z hzA

    rcases
        ((routes p).on_cycle_iff_endpoint hzOld).mp hzC with
      hzx | hzy

    · have hzRank :
          C.vertexAt (f (ru p)) ∈ A.support := by
        rw [hfx p]
        exact hzx ▸ hzA

      rcases hAmarked (ru p) hzRank with hruLs | hruLp

      · exact
          (hsMinNeP.1 hruLs.symm).elim

      · calc
          z = x p := hzx
          _ = C.vertexAt (f (ru p)) :=
            (hfx p).symm
          _ = C.vertexAt (f lp) := by
            rw [hruLp]

    · have hzRank :
          C.vertexAt (f (rv p)) ∈ A.support := by
        rw [hfy p]
        exact hzy ▸ hzA

      rcases hAmarked (rv p) hzRank with hrvLs | hrvLp

      · exact
          (hsMinNeP.2 hrvLs.symm).elim

      · calc
          z = y p := hzy
          _ = C.vertexAt (f (rv p)) :=
            (hfy p).symm
          _ = C.vertexAt (f lp) := by
            rw [hrvLp]

  let U := Qs.append A

  have hU : U.IsPath := by
    apply hQs.append_of_common_eq hA
    intro z hzQs hzA
    exact hQsA z hzQs hzA

  have hUQp :
      ∀ z,
        z ∈ U.support →
        z ∈ Qp.reverse.support →
          z = C.vertexAt (f lp) := by
    intro z hzU hzQp

    rcases
        (Walk.mem_support_append_iff Qs A).mp hzU with
      hzQs | hzA

    · have hzQsOld :
          z ∈ (routes s).walk.support :=
        (hQsSupp z).mp hzQs

      have hzQp0 :
          z ∈ Qp.support := by
        rw [Walk.support_reverse] at hzQp
        exact List.mem_reverse.mp hzQp

      have hzQpOld :
          z ∈ (routes p).walk.support :=
        (hQpSupp z).mp hzQp0

      exact
        (Set.disjoint_left.mp
          hrouteSP hzQsOld hzQpOld).elim

    · exact hAQp z hzA hzQp

  let W := U.append Qp.reverse

  have hW : W.IsPath := by
    apply hU.append_of_common_eq hQp.reverse
    intro z hzU hzQp
    exact hUQp z hzU hzQp

  refine ⟨W, hW, ?_⟩

  intro j hji hjs hjp

  have hsj : s ≠ j := by
    intro h
    apply hjs
    simpa only [s] using h.symm

  have hpj : p ≠ j := by
    intro h
    apply hjp
    simpa only [p] using h.symm

  have hrouteSJ :
      Disjoint
        {z | z ∈ (routes s).walk.support}
        {z | z ∈ (routes j).walk.support} :=
    C.separated_route_supports_disjoint
      B x y routes f ru rv
      hru hrv hruv hfx hfy hsj

  have hroutePJ :
      Disjoint
        {z | z ∈ (routes p).walk.support}
        {z | z ∈ (routes j).walk.support} :=
    C.separated_route_supports_disjoint
      B x y routes f ru rv
      hru hrv hruv hfx hfy hpj

  have hlsJ :=
    ordered_pair_min_ne_endpoints_of_ne
      ru rv hru hrv hruv
      (i := s) (j := j) hsj

  have hlpJ :=
    ordered_pair_min_ne_endpoints_of_ne
      ru rv hru hrv hruv
      (i := p) (j := j) hpj

  have hAJ :
      Disjoint
        {z | z ∈ A.support}
        {z | z ∈ (routes j).walk.support} := by
    apply Set.disjoint_left.mpr

    intro z hzA hzJ

    have hzC : z ∈ C.vertices :=
      hAC z hzA

    rcases
        ((routes j).on_cycle_iff_endpoint hzJ).mp hzC with
      hzx | hzy

    · have hzRank :
          C.vertexAt (f (ru j)) ∈ A.support := by
        rw [hfx j]
        exact hzx ▸ hzA

      rcases hAmarked (ru j) hzRank with hruLs | hruLp

      · exact hlsJ.1 hruLs.symm
      · exact hlpJ.1 hruLp.symm

    · have hzRank :
          C.vertexAt (f (rv j)) ∈ A.support := by
        rw [hfy j]
        exact hzy ▸ hzA

      rcases hAmarked (rv j) hzRank with hrvLs | hrvLp

      · exact hlsJ.2 hrvLs.symm
      · exact hlpJ.2 hrvLp.symm

  apply Set.disjoint_left.mpr

  intro z hzW hzJ

  change
    z ∈ (U.append Qp.reverse).support at hzW

  rcases
      (Walk.mem_support_append_iff U Qp.reverse).mp hzW with
    hzU | hzQp

  · change
      z ∈ (Qs.append A).support at hzU

    rcases
        (Walk.mem_support_append_iff Qs A).mp hzU with
      hzQs | hzA

    · have hzOld :
          z ∈ (routes s).walk.support :=
        (hQsSupp z).mp hzQs

      exact
        Set.disjoint_left.mp
          hrouteSJ hzOld hzJ

    · exact
        Set.disjoint_left.mp
          hAJ hzA hzJ

  · have hzQp0 :
        z ∈ Qp.support := by
      rw [Walk.support_reverse] at hzQp
      exact List.mem_reverse.mp hzQp

    have hzOld :
        z ∈ (routes p).walk.support :=
      (hQpSupp z).mp hzQp0

    exact
      Set.disjoint_left.mp
        hroutePJ hzOld hzJ

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle

universe u

open _root_.SimpleGraph
open TopologicalMinor

variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-!
## Smoothing in the reverse order

When `t.val + 3 = 2 * n`, the upper endpoints of the successor and predecessor chords
occupy the two ranks after `t`. Join their routes along the gap between these
consecutive endpoints.
-/

/-- In the reverse zero-cut orientation, the two larger endpoints of the
cyclic neighbours are exactly the two ranks immediately following the cut,
in one of the two possible orders. -/
private theorem ordered_cycle_zero_cut_neighbour_high_rank_values
    {n : ℕ} [NeZero n] [NeZero (n + n)]
    (hn : 7 ≤ n)
    (ru rv : Fin n → Fin (n + n))
    (hru : Function.Injective ru)
    (hrv : Function.Injective rv)
    (hruv : ∀ i j, ru i ≠ rv j)
    {i : Fin n} {t : Fin (n + n)}
    (hsucc :
      min (ru (finRotate n i))
          (rv (finRotate n i)) < t ∧
        t <
          max (ru (finRotate n i))
            (rv (finRotate n i)))
    (hpred :
      min (ru ((finRotate n).symm i))
          (rv ((finRotate n).symm i)) < t ∧
        t <
          max (ru ((finRotate n).symm i))
            (rv ((finRotate n).symm i)))
    (ht : t.val + 3 = n + n) :
    (
      (max (ru (finRotate n i))
          (rv (finRotate n i))).val =
          t.val + 1 ∧
      (max (ru ((finRotate n).symm i))
          (rv ((finRotate n).symm i))).val =
          t.val + 2
    ) ∨
    (
      (max (ru (finRotate n i))
          (rv (finRotate n i))).val =
          t.val + 2 ∧
      (max (ru ((finRotate n).symm i))
          (rv ((finRotate n).symm i))).val =
          t.val + 1
    ) := by
  let a : Fin (n + n) :=
    max
      (ru (finRotate n i))
      (rv (finRotate n i))

  let b : Fin (n + n) :=
    max
      (ru ((finRotate n).symm i))
      (rv ((finRotate n).symm i))

  have hab : a ≠ b := by
    simpa only [a, b] using
      (ordered_cycle_zero_cut_two_high_ranks_distinct
        (by omega : 4 ≤ n)
        ru rv hru hrv hruv
        (i := i))

  have hta : t.val < a.val := hsucc.2

  have htb : t.val < b.val := hpred.2

  have haN : a.val < n + n :=
    a.isLt

  have hbN : b.val < n + n :=
    b.isLt

  have habv : a.val ≠ b.val := by
    intro h
    exact hab (Fin.ext h)

  by_cases hablt : a.val < b.val

  · left
    change
      a.val = t.val + 1 ∧
        b.val = t.val + 2
    constructor <;> omega

  · right
    have hbalt : b.val < a.val := by
      omega
    change
      a.val = t.val + 2 ∧
        b.val = t.val + 1
    constructor <;> omega

/-- Two consecutive endpoint ranks determine a carrier-cycle path whose only
marked vertices are its two endpoints. -/
private theorem exists_arc_between_consecutive_ranks
    {m : ℕ}
    (f : Fin m ↪o Fin C.walk.length)
    {a b : Fin m}
    (hab : a.val + 1 = b.val ∨ b.val + 1 = a.val) :
    ∃ A :
        G.Walk
          (C.vertexAt (f a))
          (C.vertexAt (f b)),
      A.IsPath ∧
      (∀ z ∈ A.support, z ∈ C.vertices) ∧
      ∀ q : Fin m,
        C.vertexAt (f q) ∈ A.support →
          q = a ∨ q = b := by
  classical
  rcases hab with hab | hba
  · have hablt : a < b := by
      change a.val < b.val
      omega
    let A :=
      C.forwardArc
        (f a) (f b)
        (f.monotone hablt.le)
    refine
      ⟨A,
        C.forwardArc_isPath
          (f a) (f b)
          (f.monotone hablt.le),
        ?_, ?_⟩
    · intro z hz
      obtain ⟨k, _, _, hk⟩ :=
        C.mem_forwardArc_support
          (f.monotone hablt.le) hz
      exact hk ▸ C.vertexAt_mem k
    · intro q hq
      obtain ⟨k, hak, hkb, hk⟩ :=
        C.mem_forwardArc_support
          (f.monotone hablt.le) hq
      have hkq : k = f q := by
        apply C.vertexAt.injective
        exact hk
      subst k
      have haq : a ≤ q :=
        f.le_iff_le.mp hak
      have hqb : q ≤ b :=
        f.le_iff_le.mp hkb
      by_cases hqa : q = a
      · exact Or.inl hqa
      · right
        apply Fin.ext
        have haqlt : a.val < q.val := by
          have haq' : a.val ≤ q.val := haq
          have hne : a.val ≠ q.val := by
            intro h
            apply hqa
            exact Fin.ext h.symm
          omega
        have hqb' : q.val ≤ b.val := hqb
        omega
  · have hbalt : b < a := by
      change b.val < a.val
      omega
    let A0 :=
      C.forwardArc
        (f b) (f a)
        (f.monotone hbalt.le)
    let A :
        G.Walk
          (C.vertexAt (f a))
          (C.vertexAt (f b)) :=
      A0.reverse
    refine
      ⟨A,
        (C.forwardArc_isPath
          (f b) (f a)
          (f.monotone hbalt.le)).reverse,
        ?_, ?_⟩
    · intro z hz
      have hz0 : z ∈ A0.support := by
        change z ∈ A0.reverse.support at hz
        rw [Walk.support_reverse] at hz
        exact List.mem_reverse.mp hz
      obtain ⟨k, _, _, hk⟩ :=
        C.mem_forwardArc_support
          (f.monotone hbalt.le) hz0
      exact hk ▸ C.vertexAt_mem k
    · intro q hq
      have hq0 :
          C.vertexAt (f q) ∈ A0.support := by
        change
          C.vertexAt (f q) ∈
            A0.reverse.support at hq
        rw [Walk.support_reverse] at hq
        exact List.mem_reverse.mp hq
      obtain ⟨k, hbk, hka, hk⟩ :=
        C.mem_forwardArc_support
          (f.monotone hbalt.le) hq0
      have hkq : k = f q := by
        apply C.vertexAt.injective
        exact hk
      subst k
      have hbq : b ≤ q :=
        f.le_iff_le.mp hbk
      have hqa : q ≤ a :=
        f.le_iff_le.mp hka
      by_cases hqa' : q = a
      · exact Or.inl hqa'
      · right
        apply Fin.ext
        have hbq' : b.val ≤ q.val := hbq
        have hqalt : q.val < a.val := by
          have hqaVal : q.val ≤ a.val := hqa
          have hne : q.val ≠ a.val := by
            intro h
            apply hqa'
            exact Fin.ext h
          omega
        omega

/-- The reverse zero-cut smoothing is realized by an actual simple path.

The new path joins the two lower endpoints of the successor and predecessor
routes. Its complete support is disjoint from every surviving route. -/
private theorem exists_reverse_smoothed_path
    {n : ℕ} [NeZero n] [NeZero (n + n)]
    (hn : 7 ≤ n)
    (B : Fin n ↪ C.Bridge)
    (x y : Fin n → V)
    (routes : ∀ i, (B i).Route (x i) (y i))
    (f : Fin (n + n) ↪o Fin C.walk.length)
    (ru rv : Fin n → Fin (n + n))
    (hru : Function.Injective ru)
    (hrv : Function.Injective rv)
    (hruv : ∀ i j, ru i ≠ rv j)
    (hfx : ∀ i, C.vertexAt (f (ru i)) = x i)
    (hfy : ∀ i, C.vertexAt (f (rv i)) = y i)
    {i : Fin n} {t : Fin (n + n)}
    (hsucc :
      min (ru (finRotate n i)) (rv (finRotate n i)) < t ∧
        t < max (ru (finRotate n i)) (rv (finRotate n i)))
    (hpred :
      min (ru ((finRotate n).symm i)) (rv ((finRotate n).symm i)) < t ∧
        t < max (ru ((finRotate n).symm i)) (rv ((finRotate n).symm i)))
    (ht : t.val + 3 = n + n) :
    ∃ W :
        G.Walk
          (C.vertexAt (f (min (ru (finRotate n i)) (rv (finRotate n i)))))
          (C.vertexAt
            (f (min (ru ((finRotate n).symm i))
              (rv ((finRotate n).symm i))))),
      W.IsPath ∧
      ∀ j,
        j ≠ i →
        j ≠ finRotate n i →
        j ≠ (finRotate n).symm i →
          Disjoint
            {z | z ∈ W.support}
            {z | z ∈ (routes j).walk.support} := by
  classical
  let s : Fin n := finRotate n i
  let p : Fin n := (finRotate n).symm i
  let ls : Fin (n + n) := min (ru s) (rv s)
  let lp : Fin (n + n) := min (ru p) (rv p)
  let hs : Fin (n + n) := max (ru s) (rv s)
  let hp : Fin (n + n) := max (ru p) (rv p)

  obtain ⟨hsi, hpi, hsp⟩ :=
    finRotate_two_neighbours (by omega : 4 ≤ n) i
  have hsi' : s ≠ i := by
    simpa only [s] using hsi
  have hpi' : p ≠ i := by
    simpa only [p] using hpi
  have hsp' : s ≠ p := by
    simpa only [s, p] using hsp

  obtain ⟨Qs, hQs, hQsSupp⟩ :=
    C.exists_route_from_max_to_min
      f ru rv x y (i := s) (routes s) hfx hfy
  obtain ⟨Qp, hQp, hQpSupp⟩ :=
    C.exists_route_from_max_to_min
      f ru rv x y (i := p) (routes p) hfx hfy

  have hhigh :
      (hs.val = t.val + 1 ∧ hp.val = t.val + 2) ∨
        (hs.val = t.val + 2 ∧ hp.val = t.val + 1) := by
    simpa only [hs, hp, s, p] using
      (ordered_cycle_zero_cut_neighbour_high_rank_values
        hn ru rv hru hrv hruv hsucc hpred ht)

  have hconsec :
      hs.val + 1 = hp.val ∨ hp.val + 1 = hs.val := by
    rcases hhigh with hhigh | hhigh
    · left; omega
    · right; omega

  obtain ⟨A, hA, hAC, hAmarked⟩ :=
    C.exists_arc_between_consecutive_ranks f hconsec

  have hpMaxNeS :=
    ordered_pair_max_ne_endpoints_of_ne
      ru rv hru hrv hruv (i := p) (j := s) hsp'.symm
  have hsMaxNeP :=
    ordered_pair_max_ne_endpoints_of_ne
      ru rv hru hrv hruv (i := s) (j := p) hsp'

  have hrouteSP :
      Disjoint
        {z | z ∈ (routes s).walk.support}
        {z | z ∈ (routes p).walk.support} :=
    C.separated_route_supports_disjoint
      B x y routes f ru rv hru hrv hruv hfx hfy hsp'

  have hQsA :
      ∀ z, z ∈ Qs.reverse.support → z ∈ A.support →
        z = C.vertexAt (f hs) := by
    intro z hzQrev hzA
    have hzQ : z ∈ Qs.support := by
      rw [Walk.support_reverse] at hzQrev
      exact List.mem_reverse.mp hzQrev
    have hzOld : z ∈ (routes s).walk.support :=
      (hQsSupp z).mp hzQ
    have hzC : z ∈ C.vertices := hAC z hzA
    rcases ((routes s).on_cycle_iff_endpoint hzOld).mp hzC with hzx | hzy
    · have hzRank : C.vertexAt (f (ru s)) ∈ A.support := by
        rw [hfx s]
        exact hzx ▸ hzA
      rcases hAmarked (ru s) hzRank with hruHs | hruHp
      · calc
          z = x s := hzx
          _ = C.vertexAt (f (ru s)) := (hfx s).symm
          _ = C.vertexAt (f hs) := by rw [hruHs]
      · exact (hpMaxNeS.1 hruHp.symm).elim
    · have hzRank : C.vertexAt (f (rv s)) ∈ A.support := by
        rw [hfy s]
        exact hzy ▸ hzA
      rcases hAmarked (rv s) hzRank with hrvHs | hrvHp
      · calc
          z = y s := hzy
          _ = C.vertexAt (f (rv s)) := (hfy s).symm
          _ = C.vertexAt (f hs) := by rw [hrvHs]
      · exact (hpMaxNeS.2 hrvHp.symm).elim

  have hAQp :
      ∀ z, z ∈ A.support → z ∈ Qp.support →
        z = C.vertexAt (f hp) := by
    intro z hzA hzQp
    have hzOld : z ∈ (routes p).walk.support :=
      (hQpSupp z).mp hzQp
    have hzC : z ∈ C.vertices := hAC z hzA
    rcases ((routes p).on_cycle_iff_endpoint hzOld).mp hzC with hzx | hzy
    · have hzRank : C.vertexAt (f (ru p)) ∈ A.support := by
        rw [hfx p]
        exact hzx ▸ hzA
      rcases hAmarked (ru p) hzRank with hruHs | hruHp
      · exact (hsMaxNeP.1 hruHs.symm).elim
      · calc
          z = x p := hzx
          _ = C.vertexAt (f (ru p)) := (hfx p).symm
          _ = C.vertexAt (f hp) := by rw [hruHp]
    · have hzRank : C.vertexAt (f (rv p)) ∈ A.support := by
        rw [hfy p]
        exact hzy ▸ hzA
      rcases hAmarked (rv p) hzRank with hrvHs | hrvHp
      · exact (hsMaxNeP.2 hrvHs.symm).elim
      · calc
          z = y p := hzy
          _ = C.vertexAt (f (rv p)) := (hfy p).symm
          _ = C.vertexAt (f hp) := by rw [hrvHp]

  let U := Qs.reverse.append A
  have hU : U.IsPath := by
    apply hQs.reverse.append_of_common_eq hA
    intro z hzQs hzA
    exact hQsA z hzQs hzA

  have hUQp :
      ∀ z, z ∈ U.support → z ∈ Qp.support →
        z = C.vertexAt (f hp) := by
    intro z hzU hzQp
    rcases
        (Walk.mem_support_append_iff Qs.reverse A).mp hzU with
      hzQs | hzA
    · have hzQs0 : z ∈ Qs.support := by
        rw [Walk.support_reverse] at hzQs
        exact List.mem_reverse.mp hzQs
      have hzQsOld : z ∈ (routes s).walk.support :=
        (hQsSupp z).mp hzQs0
      have hzQpOld : z ∈ (routes p).walk.support :=
        (hQpSupp z).mp hzQp
      exact
        (Set.disjoint_left.mp hrouteSP hzQsOld hzQpOld).elim
    · exact hAQp z hzA hzQp

  let W := U.append Qp
  have hW : W.IsPath := by
    apply hU.append_of_common_eq hQp
    intro z hzU hzQp
    exact hUQp z hzU hzQp

  refine ⟨W, hW, ?_⟩
  intro j hji hjs hjp

  have hsj : s ≠ j := by
    simpa only [s] using hjs.symm
  have hpj : p ≠ j := by
    simpa only [p] using hjp.symm

  have hrouteSJ :
      Disjoint
        {z | z ∈ (routes s).walk.support}
        {z | z ∈ (routes j).walk.support} :=
    C.separated_route_supports_disjoint
      B x y routes f ru rv hru hrv hruv hfx hfy hsj

  have hroutePJ :
      Disjoint
        {z | z ∈ (routes p).walk.support}
        {z | z ∈ (routes j).walk.support} :=
    C.separated_route_supports_disjoint
      B x y routes f ru rv hru hrv hruv hfx hfy hpj

  have hsMaxNeJ :=
    ordered_pair_max_ne_endpoints_of_ne
      ru rv hru hrv hruv (i := s) (j := j) hsj
  have hpMaxNeJ :=
    ordered_pair_max_ne_endpoints_of_ne
      ru rv hru hrv hruv (i := p) (j := j) hpj

  have hAJ :
      Disjoint
        {z | z ∈ A.support}
        {z | z ∈ (routes j).walk.support} := by
    apply Set.disjoint_left.mpr
    intro z hzA hzJ
    have hzC : z ∈ C.vertices := hAC z hzA
    rcases ((routes j).on_cycle_iff_endpoint hzJ).mp hzC with hzx | hzy
    · have hzRank : C.vertexAt (f (ru j)) ∈ A.support := by
        rw [hfx j]
        exact hzx ▸ hzA
      rcases hAmarked (ru j) hzRank with hruHs | hruHp
      · exact hsMaxNeJ.1 hruHs.symm
      · exact hpMaxNeJ.1 hruHp.symm
    · have hzRank : C.vertexAt (f (rv j)) ∈ A.support := by
        rw [hfy j]
        exact hzy ▸ hzA
      rcases hAmarked (rv j) hzRank with hrvHs | hrvHp
      · exact hsMaxNeJ.2 hrvHs.symm
      · exact hpMaxNeJ.2 hrvHp.symm

  apply Set.disjoint_left.mpr
  intro z hzW hzJ
  change z ∈ (U.append Qp).support at hzW
  rcases
      (Walk.mem_support_append_iff U Qp).mp hzW with
    hzU | hzQp
  · change z ∈ (Qs.reverse.append A).support at hzU
    rcases
        (Walk.mem_support_append_iff Qs.reverse A).mp hzU with
      hzQs | hzA
    · have hzQs0 : z ∈ Qs.support := by
        rw [Walk.support_reverse] at hzQs
        exact List.mem_reverse.mp hzQs
      have hzOld : z ∈ (routes s).walk.support :=
        (hQsSupp z).mp hzQs0
      exact Set.disjoint_left.mp hrouteSJ hzOld hzJ
    · exact Set.disjoint_left.mp hAJ hzA hzJ
  · have hzOld : z ∈ (routes p).walk.support :=
      (hQpSupp z).mp hzQp
    exact Set.disjoint_left.mp hroutePJ hzOld hzJ

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle

universe u
open _root_.SimpleGraph
open TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-! ## The abstract ordered chord graph -/

/-- The finite graph consisting of the cyclic boundary on the `2n` endpoint
ranks together with the `n` routed chords. -/
def orderedChordGraph
    {n : ℕ} [NeZero (n + n)]
    (ru rv : Fin n → Fin (n + n)) :
    SimpleGraph (Fin (n + n)) where
  Adj a b :=
    a ≠ b ∧
      (finRotate (n + n) a = b ∨
       finRotate (n + n) b = a ∨
       ∃ i : Fin n,
         (a = ru i ∧ b = rv i) ∨
         (a = rv i ∧ b = ru i))
  symm := by
    intro a b h
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with h | h | ⟨i, h | h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨i, Or.inr ⟨h.2, h.1⟩⟩)
    · exact Or.inr (Or.inr ⟨i, Or.inl ⟨h.2, h.1⟩⟩)
  loopless := ⟨by
    intro a h
    exact h.1 rfl⟩

@[simp] private theorem orderedChordGraph_adj_iff
    {n : ℕ} [NeZero (n + n)]
    (ru rv : Fin n → Fin (n + n)) (a b : Fin (n + n)) :
    (orderedChordGraph ru rv).Adj a b ↔
      a ≠ b ∧
        (finRotate (n + n) a = b ∨
         finRotate (n + n) b = a ∨
         ∃ i : Fin n,
           (a = ru i ∧ b = rv i) ∨
           (a = rv i ∧ b = ru i)) :=
  Iff.rfl

/-- A canonical linear orientation of one undirected edge. -/
abbrev OrderedChordEdgeKey
    {m : ℕ} (H : SimpleGraph (Fin m)) :=
  {p : Fin m × Fin m // p.1 < p.2 ∧ H.Adj p.1 p.2}

/-- Turn an oriented dart into its increasing endpoint pair. -/
def orderedChordDartKey
    {m : ℕ} {H : SimpleGraph (Fin m)}
    (d : H.Dart) : OrderedChordEdgeKey H := by
  by_cases h : d.fst < d.snd
  · exact ⟨(d.fst, d.snd), h, d.adj⟩
  · have h' : d.snd < d.fst :=
      lt_of_le_of_ne (le_of_not_gt h) d.fst_ne_snd.symm
    exact ⟨(d.snd, d.fst), h', d.adj.symm⟩

private theorem orderedChordDartKey_symm
    {m : ℕ} {H : SimpleGraph (Fin m)}
    (d : H.Dart) :
    orderedChordDartKey d.symm = orderedChordDartKey d := by
  apply Subtype.ext
  by_cases h : d.fst < d.snd
  · have hn : ¬ d.snd < d.fst := not_lt_of_ge h.le
    simp [orderedChordDartKey, h, hn]
  · have hg : d.snd < d.fst :=
      lt_of_le_of_ne (le_of_not_gt h) d.fst_ne_snd.symm
    have hn : ¬ d.fst < d.snd := h
    simp [orderedChordDartKey, h, hg]

/-- The unordered edge represented by the increasing key is the original
dart edge. -/
theorem orderedChordDartKey_edge
    {m : ℕ} {H : SimpleGraph (Fin m)}
    (d : H.Dart) :
    s((orderedChordDartKey d).1.1,
      (orderedChordDartKey d).1.2) = d.edge := by
  by_cases h : d.fst < d.snd
  · simp [orderedChordDartKey, h, Dart.edge]
  · have hg : d.snd < d.fst :=
      lt_of_le_of_ne (le_of_not_gt h) d.fst_ne_snd.symm
    simp [orderedChordDartKey, h, Dart.edge, Sym2.eq_swap]

/-! ## Geometric realization of one ordered edge -/

/-- Internal vertices assigned to one abstract edge live either in one cyclic
gap or in the interior of one bridge. -/
private def orderedChordRegion
    {n : ℕ} [NeZero (n + n)]
    (C : Cycle G)
    (f : Fin (n + n) ↪o Fin C.walk.length)
    (B : Fin n ↪ C.Bridge) :
    Fin (n + n) ⊕ Fin n → Set V
  | .inl s =>
      {z | ∃ q : Fin C.walk.length,
        C.Gap f s q ∧ C.vertexAt q = z}
  | .inr i => (B i).interior

/-- The abstract unordered edge attached to a region label. -/
private def orderedChordKindEdge
    {n : ℕ} [NeZero (n + n)]
    (ru rv : Fin n → Fin (n + n)) :
    Fin (n + n) ⊕ Fin n → Sym2 (Fin (n + n))
  | .inl s => s(s, finRotate (n + n) s)
  | .inr i => s(ru i, rv i)

/-- A geometrically realized increasing edge of the ordered chord graph. -/
private structure OrderedChordRealization
    {n : ℕ} [NeZero (n + n)]
    (C : Cycle G)
    (f : Fin (n + n) ↪o Fin C.walk.length)
    (B : Fin n ↪ C.Bridge)
    (ru rv : Fin n → Fin (n + n))
    (k : OrderedChordEdgeKey (orderedChordGraph ru rv)) where
  kind : Fin (n + n) ⊕ Fin n
  walk :
    G.Walk
      (C.vertexAt (f k.1.1))
      (C.vertexAt (f k.1.2))
  isPath : walk.IsPath
  internal :
    ∀ {z : V}, z ∈ internalVertexSet walk →
      z ∈ orderedChordRegion C f B kind
  edge_eq :
    s(k.1.1, k.1.2) =
      orderedChordKindEdge ru rv kind

/-- Every increasing abstract edge has an actual geometric realization in
the host: a cyclic-gap arc for a boundary edge, or a bridge route for a
chord edge. -/
private theorem exists_orderedChordRealization
    {n : ℕ} [NeZero n] [NeZero (n + n)]
    (hn : 2 ≤ n + n)
    (B : Fin n ↪ C.Bridge)
    (x y : Fin n → V)
    (routes : ∀ i, (B i).Route (x i) (y i))
    (f : Fin (n + n) ↪o Fin C.walk.length)
    (ru rv : Fin n → Fin (n + n))
    (hfx : ∀ i, C.vertexAt (f (ru i)) = x i)
    (hfy : ∀ i, C.vertexAt (f (rv i)) = y i)
    (k : OrderedChordEdgeKey (orderedChordGraph ru rv)) :
    Nonempty (OrderedChordRealization C f B ru rv k) := by
  classical
  let a := k.1.1
  let b := k.1.2
  have hab := k.2.2
  change
    a ≠ b ∧
      (finRotate (n + n) a = b ∨
       finRotate (n + n) b = a ∨
       ∃ i,
         (a = ru i ∧ b = rv i) ∨
         (a = rv i ∧ b = ru i)) at hab
  rcases hab.2 with hab | hba | ⟨i, hi | hi⟩

  · have hgap := C.exists_cyclicGapArc (n := n + n) hn f a
    rw [hab] at hgap
    obtain ⟨A, hA, hAI⟩ := hgap
    exact ⟨{
      kind := .inl a
      walk := A
      isPath := hA
      internal := by
        intro z hz
        exact hAI hz
      edge_eq := by
        simp [orderedChordKindEdge, a, b, hab]
    }⟩

  · have hgap := C.exists_cyclicGapArc (n := n + n) hn f b
    rw [hba] at hgap
    obtain ⟨A, hA, hAI⟩ := hgap
    exact ⟨{
      kind := .inl b
      walk := A.reverse
      isPath := hA.reverse
      internal := by
        intro z hz
        rw [internalVertexSet_reverse] at hz
        exact hAI hz
      edge_eq := by
        simp [orderedChordKindEdge, a, b, hba, Sym2.eq_swap]
    }⟩

  · have ha : C.vertexAt (f a) = x i := by
      simpa [a, hi.1] using hfx i
    have hb : C.vertexAt (f b) = y i := by
      simpa [b, hi.2] using hfy i
    let P :
        G.Walk (C.vertexAt (f a)) (C.vertexAt (f b)) :=
      (routes i).walk.copy ha.symm hb.symm
    have hP : P.IsPath := by
      apply (Walk.isPath_copy (routes i).walk _ _).mpr
      exact (routes i).isPath
    have hPsupp :
        P.support = (routes i).walk.support :=
      Walk.support_copy (routes i).walk ha.symm hb.symm
    exact ⟨{
      kind := .inr i
      walk := P
      isPath := hP
      internal := by
        intro z hz
        change z ∈ (B i).interior
        have hzS : z ∈ (routes i).walk.support := by
          rw [← hPsupp]
          exact hz.1
        apply (routes i).internal_mem z hzS
        · intro hzx
          apply hz.2.1
          exact hzx.trans ha.symm
        · intro hzy
          apply hz.2.2
          exact hzy.trans hb.symm
      edge_eq := by
        simp [orderedChordKindEdge, a, b, hi.1, hi.2]
    }⟩

  · have ha : C.vertexAt (f a) = y i := by
      simpa [a, hi.1] using hfy i
    have hb : C.vertexAt (f b) = x i := by
      simpa [b, hi.2] using hfx i
    let P0 :
        G.Walk (C.vertexAt (f b)) (C.vertexAt (f a)) :=
      (routes i).walk.copy hb.symm ha.symm
    let P : G.Walk (C.vertexAt (f a)) (C.vertexAt (f b)) :=
      P0.reverse
    have hP0 : P0.IsPath := by
      apply (Walk.isPath_copy (routes i).walk _ _).mpr
      exact (routes i).isPath
    have hP0supp :
        P0.support = (routes i).walk.support :=
      Walk.support_copy (routes i).walk hb.symm ha.symm
    exact ⟨{
      kind := .inr i
      walk := P
      isPath := hP0.reverse
      internal := by
        intro z hz
        change z ∈ (B i).interior
        change z ∈ internalVertexSet P0.reverse at hz
        rw [internalVertexSet_reverse] at hz
        have hzS : z ∈ (routes i).walk.support := by
          rw [← hP0supp]
          exact hz.1
        apply (routes i).internal_mem z hzS
        · intro hzx
          apply hz.2.1
          exact hzx.trans hb.symm
        · intro hzy
          apply hz.2.2
          exact hzy.trans ha.symm
      edge_eq := by
        simp [orderedChordKindEdge, a, b, hi.1, hi.2, Sym2.eq_swap]
    }⟩

/-- Fix one realization for every increasing edge. -/
private noncomputable def orderedChordRealization
    {n : ℕ} [NeZero n] [NeZero (n + n)]
    (hn : 2 ≤ n + n)
    (B : Fin n ↪ C.Bridge)
    (x y : Fin n → V)
    (routes : ∀ i, (B i).Route (x i) (y i))
    (f : Fin (n + n) ↪o Fin C.walk.length)
    (ru rv : Fin n → Fin (n + n))
    (hfx : ∀ i, C.vertexAt (f (ru i)) = x i)
    (hfy : ∀ i, C.vertexAt (f (rv i)) = y i)
    (k : OrderedChordEdgeKey (orderedChordGraph ru rv)) :
    OrderedChordRealization C f B ru rv k :=
  Classical.choice
    (C.exists_orderedChordRealization
      hn B x y routes f ru rv hfx hfy k)

/-! ## The ordered chord graph occurs as a subdivision in `G` -/

/-- The branch embedding sends an endpoint rank to the corresponding marked
vertex of the carrier cycle. -/
private def orderedChordBranch
    {n : ℕ}
    (f : Fin (n + n) ↪o Fin C.walk.length) :
    Fin (n + n) ↪ V :=
  f.toEmbedding.trans C.vertexAt


/-- Orient a realization of each increasing edge consistently with an
arbitrary dart. This isolates the common `Dart` symmetry bookkeeping from
the reduction-specific path construction. -/
private def orderedChordDartPath
    {α β : Type*} [LinearOrder α] {H : SimpleGraph α} {K : SimpleGraph β}
    (branch : α → β) (d : H.Dart)
    (realize : ∀ {a b : α}, a < b → H.Adj a b →
      K.Walk (branch a) (branch b)) :
    K.Walk (branch d.fst) (branch d.snd) := by
  by_cases h : d.fst < d.snd
  · exact realize h d.adj
  · have hg : d.snd < d.fst :=
      lt_of_le_of_ne (le_of_not_gt h) d.fst_ne_snd.symm
    exact (realize hg d.adj.symm).reverse

private theorem orderedChordDartPath_eq_of_lt
    {α β : Type*} [LinearOrder α] {H : SimpleGraph α} {K : SimpleGraph β}
    (branch : α → β) (d : H.Dart)
    (realize : ∀ {a b : α}, a < b → H.Adj a b →
      K.Walk (branch a) (branch b))
    (h : d.fst < d.snd) :
    orderedChordDartPath branch d realize = realize h d.adj := by
  unfold orderedChordDartPath
  split
  · rfl
  · rename_i h'
    exact (h' h).elim

private theorem orderedChordDartPath_eq_of_not_lt
    {α β : Type*} [LinearOrder α] {H : SimpleGraph α} {K : SimpleGraph β}
    (branch : α → β) (d : H.Dart)
    (realize : ∀ {a b : α}, a < b → H.Adj a b →
      K.Walk (branch a) (branch b))
    (h : ¬ d.fst < d.snd) :
    orderedChordDartPath branch d realize =
      (realize
        (lt_of_le_of_ne (le_of_not_gt h) d.fst_ne_snd.symm)
        d.adj.symm).reverse := by
  unfold orderedChordDartPath
  split
  · rename_i h'
    exact (h h').elim
  · rfl


/-- The chosen realization of an abstract edge, oriented according to the dart. -/
private noncomputable def orderedChordModelPath
    {n : ℕ} [NeZero n] [NeZero (n + n)]
    (hn : 2 ≤ n + n)
    (B : Fin n ↪ C.Bridge)
    (x y : Fin n → V)
    (routes : ∀ i, (B i).Route (x i) (y i))
    (f : Fin (n + n) ↪o Fin C.walk.length)
    (ru rv : Fin n → Fin (n + n))
    (hfx : ∀ i, C.vertexAt (f (ru i)) = x i)
    (hfy : ∀ i, C.vertexAt (f (rv i)) = y i)
    (d : (orderedChordGraph ru rv).Dart) :
    G.Walk
      (orderedChordBranch C f d.fst)
      (orderedChordBranch C f d.snd) :=
  orderedChordDartPath (orderedChordBranch C f) d
    (fun {a b} hab hadj =>
      (orderedChordRealization C hn B x y routes f ru rv hfx hfy
        ⟨(a, b), ⟨hab, hadj⟩⟩).walk)

private theorem orderedChordModelPath_eq_of_lt
    {n : ℕ} [NeZero n] [NeZero (n + n)]
    (hn : 2 ≤ n + n)
    (B : Fin n ↪ C.Bridge)
    (x y : Fin n → V)
    (routes : ∀ i, (B i).Route (x i) (y i))
    (f : Fin (n + n) ↪o Fin C.walk.length)
    (ru rv : Fin n → Fin (n + n))
    (hfx : ∀ i, C.vertexAt (f (ru i)) = x i)
    (hfy : ∀ i, C.vertexAt (f (rv i)) = y i)
    (d : (orderedChordGraph ru rv).Dart)
    (h : d.fst < d.snd) :
    orderedChordModelPath C hn B x y routes f ru rv hfx hfy d =
      (orderedChordRealization C hn B x y routes f ru rv hfx hfy
        ⟨(d.fst, d.snd), ⟨h, d.adj⟩⟩).walk := by
  unfold orderedChordModelPath
  exact orderedChordDartPath_eq_of_lt
    (orderedChordBranch C f) d
    (fun {a b} hab hadj =>
      (orderedChordRealization C hn B x y routes f ru rv hfx hfy
        ⟨(a, b), ⟨hab, hadj⟩⟩).walk)
    h

private theorem orderedChordModelPath_eq_of_not_lt
    {n : ℕ} [NeZero n] [NeZero (n + n)]
    (hn : 2 ≤ n + n)
    (B : Fin n ↪ C.Bridge)
    (x y : Fin n → V)
    (routes : ∀ i, (B i).Route (x i) (y i))
    (f : Fin (n + n) ↪o Fin C.walk.length)
    (ru rv : Fin n → Fin (n + n))
    (hfx : ∀ i, C.vertexAt (f (ru i)) = x i)
    (hfy : ∀ i, C.vertexAt (f (rv i)) = y i)
    (d : (orderedChordGraph ru rv).Dart)
    (h : ¬ d.fst < d.snd) :
    orderedChordModelPath C hn B x y routes f ru rv hfx hfy d =
      (orderedChordRealization C hn B x y routes f ru rv hfx hfy
        ⟨(d.snd, d.fst),
          ⟨lt_of_le_of_ne (le_of_not_gt h) d.fst_ne_snd.symm,
            d.adj.symm⟩⟩).walk.reverse := by
  unfold orderedChordModelPath
  exact orderedChordDartPath_eq_of_not_lt
    (orderedChordBranch C f) d
    (fun {a b} hab hadj =>
      (orderedChordRealization C hn B x y routes f ru rv hfx hfy
        ⟨(a, b), ⟨hab, hadj⟩⟩).walk)
    h

private theorem orderedChordModelPath_isPath
    {n : ℕ} [NeZero n] [NeZero (n + n)]
    (hn : 2 ≤ n + n)
    (B : Fin n ↪ C.Bridge)
    (x y : Fin n → V)
    (routes : ∀ i, (B i).Route (x i) (y i))
    (f : Fin (n + n) ↪o Fin C.walk.length)
    (ru rv : Fin n → Fin (n + n))
    (hfx : ∀ i, C.vertexAt (f (ru i)) = x i)
    (hfy : ∀ i, C.vertexAt (f (rv i)) = y i)
    (d : (orderedChordGraph ru rv).Dart) :
    (orderedChordModelPath C hn B x y routes f ru rv hfx hfy d).IsPath := by
  classical
  by_cases h : d.fst < d.snd
  · rw [orderedChordModelPath_eq_of_lt
      C hn B x y routes f ru rv hfx hfy d h]
    exact
      (orderedChordRealization C hn B x y routes f ru rv hfx hfy
        ⟨(d.fst, d.snd), ⟨h, d.adj⟩⟩).isPath
  · rw [orderedChordModelPath_eq_of_not_lt
      C hn B x y routes f ru rv hfx hfy d h]
    exact
      (orderedChordRealization C hn B x y routes f ru rv hfx hfy
        ⟨(d.snd, d.fst),
          ⟨lt_of_le_of_ne (le_of_not_gt h) d.fst_ne_snd.symm,
            d.adj.symm⟩⟩).isPath.reverse

private theorem orderedChordModelPath_reverse
    {n : ℕ} [NeZero n] [NeZero (n + n)]
    (hn : 2 ≤ n + n)
    (B : Fin n ↪ C.Bridge)
    (x y : Fin n → V)
    (routes : ∀ i, (B i).Route (x i) (y i))
    (f : Fin (n + n) ↪o Fin C.walk.length)
    (ru rv : Fin n → Fin (n + n))
    (hfx : ∀ i, C.vertexAt (f (ru i)) = x i)
    (hfy : ∀ i, C.vertexAt (f (rv i)) = y i)
    (d : (orderedChordGraph ru rv).Dart) :
    orderedChordModelPath C hn B x y routes f ru rv hfx hfy d.symm =
      (orderedChordModelPath C hn B x y routes f ru rv hfx hfy d).reverse := by
  classical
  by_cases h : d.fst < d.snd
  · have hs : ¬ d.symm.fst < d.symm.snd := by
      change ¬ d.snd < d.fst
      exact not_lt_of_ge h.le
    rw [orderedChordModelPath_eq_of_not_lt
      C hn B x y routes f ru rv hfx hfy d.symm hs]
    rw [orderedChordModelPath_eq_of_lt
      C hn B x y routes f ru rv hfx hfy d h]
    rfl
  · have hg : d.snd < d.fst :=
      lt_of_le_of_ne (le_of_not_gt h) d.fst_ne_snd.symm
    have hs : d.symm.fst < d.symm.snd := by
      change d.snd < d.fst
      exact hg
    rw [orderedChordModelPath_eq_of_lt
      C hn B x y routes f ru rv hfx hfy d.symm hs]
    rw [orderedChordModelPath_eq_of_not_lt
      C hn B x y routes f ru rv hfx hfy d h]
    exact
      (Walk.reverse_reverse
        (orderedChordRealization C hn B x y routes f ru rv hfx hfy
          ⟨(d.snd, d.fst), ⟨hg, d.adj.symm⟩⟩).walk).symm

/-- The geometric region used by the model path of one oriented dart. -/
private noncomputable def orderedChordModelKind
    {n : ℕ} [NeZero n] [NeZero (n + n)]
    (hn : 2 ≤ n + n)
    (B : Fin n ↪ C.Bridge)
    (x y : Fin n → V)
    (routes : ∀ i, (B i).Route (x i) (y i))
    (f : Fin (n + n) ↪o Fin C.walk.length)
    (ru rv : Fin n → Fin (n + n))
    (hfx : ∀ i, C.vertexAt (f (ru i)) = x i)
    (hfy : ∀ i, C.vertexAt (f (rv i)) = y i)
    (d : (orderedChordGraph ru rv).Dart) :
    Fin (n + n) ⊕ Fin n := by
  classical
  by_cases h : d.fst < d.snd
  · exact
      (orderedChordRealization C hn B x y routes f ru rv hfx hfy
        ⟨(d.fst, d.snd), ⟨h, d.adj⟩⟩).kind
  · exact
      (orderedChordRealization C hn B x y routes f ru rv hfx hfy
        ⟨(d.snd, d.fst),
          ⟨lt_of_le_of_ne (le_of_not_gt h) d.fst_ne_snd.symm,
            d.adj.symm⟩⟩).kind

private theorem orderedChordModelKind_eq_of_lt
    {n : ℕ} [NeZero n] [NeZero (n + n)]
    (hn : 2 ≤ n + n)
    (B : Fin n ↪ C.Bridge)
    (x y : Fin n → V)
    (routes : ∀ i, (B i).Route (x i) (y i))
    (f : Fin (n + n) ↪o Fin C.walk.length)
    (ru rv : Fin n → Fin (n + n))
    (hfx : ∀ i, C.vertexAt (f (ru i)) = x i)
    (hfy : ∀ i, C.vertexAt (f (rv i)) = y i)
    (d : (orderedChordGraph ru rv).Dart)
    (h : d.fst < d.snd) :
    orderedChordModelKind C hn B x y routes f ru rv hfx hfy d =
      (orderedChordRealization C hn B x y routes f ru rv hfx hfy
        ⟨(d.fst, d.snd), ⟨h, d.adj⟩⟩).kind := by
  unfold orderedChordModelKind
  split
  · rfl
  · rename_i h'
    exact (h' h).elim

private theorem orderedChordModelKind_eq_of_not_lt
    {n : ℕ} [NeZero n] [NeZero (n + n)]
    (hn : 2 ≤ n + n)
    (B : Fin n ↪ C.Bridge)
    (x y : Fin n → V)
    (routes : ∀ i, (B i).Route (x i) (y i))
    (f : Fin (n + n) ↪o Fin C.walk.length)
    (ru rv : Fin n → Fin (n + n))
    (hfx : ∀ i, C.vertexAt (f (ru i)) = x i)
    (hfy : ∀ i, C.vertexAt (f (rv i)) = y i)
    (d : (orderedChordGraph ru rv).Dart)
    (h : ¬ d.fst < d.snd) :
    orderedChordModelKind C hn B x y routes f ru rv hfx hfy d =
      (orderedChordRealization C hn B x y routes f ru rv hfx hfy
        ⟨(d.snd, d.fst),
          ⟨lt_of_le_of_ne (le_of_not_gt h) d.fst_ne_snd.symm,
            d.adj.symm⟩⟩).kind := by
  unfold orderedChordModelKind
  split
  · rename_i h'
    exact (h h').elim
  · rfl

/-- Internal vertices of an oriented model path belong to its geometric
realization region. -/
private theorem orderedChordModelPath_internal_region
    {n : ℕ} [NeZero n] [NeZero (n + n)]
    (hn : 2 ≤ n + n)
    (B : Fin n ↪ C.Bridge)
    (x y : Fin n → V)
    (routes : ∀ i, (B i).Route (x i) (y i))
    (f : Fin (n + n) ↪o Fin C.walk.length)
    (ru rv : Fin n → Fin (n + n))
    (hfx : ∀ i, C.vertexAt (f (ru i)) = x i)
    (hfy : ∀ i, C.vertexAt (f (rv i)) = y i)
    (d : (orderedChordGraph ru rv).Dart) {z : V}
    (hz :
      z ∈ internalVertexSet
        (orderedChordModelPath C hn B x y routes f ru rv hfx hfy d)) :
    z ∈ orderedChordRegion C f B
      (orderedChordModelKind C hn B x y routes f ru rv hfx hfy d) := by
  classical
  by_cases h : d.fst < d.snd
  · let R :=
      orderedChordRealization C hn B x y routes f ru rv hfx hfy
        ⟨(d.fst, d.snd), ⟨h, d.adj⟩⟩
    have hzR : z ∈ internalVertexSet R.walk := by
      rw [orderedChordModelPath_eq_of_lt
        C hn B x y routes f ru rv hfx hfy d h] at hz
      exact hz
    have hk :
        orderedChordModelKind C hn B x y routes f ru rv hfx hfy d =
          R.kind := orderedChordModelKind_eq_of_lt
        C hn B x y routes f ru rv hfx hfy d h
    rw [hk]
    exact R.internal hzR
  · have hg : d.snd < d.fst :=
      lt_of_le_of_ne (le_of_not_gt h) d.fst_ne_snd.symm
    let R :=
      orderedChordRealization C hn B x y routes f ru rv hfx hfy
        ⟨(d.snd, d.fst), ⟨hg, d.adj.symm⟩⟩
    have hzRev : z ∈ internalVertexSet R.walk.reverse := by
      rw [orderedChordModelPath_eq_of_not_lt
        C hn B x y routes f ru rv hfx hfy d h] at hz
      exact hz
    have hzR : z ∈ internalVertexSet R.walk := by
      rw [internalVertexSet_reverse] at hzRev
      exact hzRev
    have hk :
        orderedChordModelKind C hn B x y routes f ru rv hfx hfy d =
          R.kind := orderedChordModelKind_eq_of_not_lt
        C hn B x y routes f ru rv hfx hfy d h
    rw [hk]
    exact R.internal hzR

/-- The region label chosen for a dart represents exactly its undirected edge. -/
private theorem orderedChordModelKind_edge
    {n : ℕ} [NeZero n] [NeZero (n + n)]
    (hn : 2 ≤ n + n)
    (B : Fin n ↪ C.Bridge)
    (x y : Fin n → V)
    (routes : ∀ i, (B i).Route (x i) (y i))
    (f : Fin (n + n) ↪o Fin C.walk.length)
    (ru rv : Fin n → Fin (n + n))
    (hfx : ∀ i, C.vertexAt (f (ru i)) = x i)
    (hfy : ∀ i, C.vertexAt (f (rv i)) = y i)
    (d : (orderedChordGraph ru rv).Dart) :
    d.edge =
      orderedChordKindEdge ru rv
        (orderedChordModelKind
          C hn B x y routes f ru rv hfx hfy d) := by
  classical
  by_cases h : d.fst < d.snd
  · rw [orderedChordModelKind_eq_of_lt
      C hn B x y routes f ru rv hfx hfy d h]
    change
      s(d.fst, d.snd) =
        orderedChordKindEdge ru rv
          (orderedChordRealization C hn B x y routes f ru rv hfx hfy
            ⟨(d.fst, d.snd), ⟨h, d.adj⟩⟩).kind
    exact
      (orderedChordRealization C hn B x y routes f ru rv hfx hfy
        ⟨(d.fst, d.snd), ⟨h, d.adj⟩⟩).edge_eq
  · have hg : d.snd < d.fst :=
      lt_of_le_of_ne (le_of_not_gt h) d.fst_ne_snd.symm
    rw [orderedChordModelKind_eq_of_not_lt
      C hn B x y routes f ru rv hfx hfy d h]
    calc
      d.edge = s(d.fst, d.snd) := rfl
      _ = s(d.snd, d.fst) := Sym2.eq_swap
      _ =
          orderedChordKindEdge ru rv
            (orderedChordRealization C hn B x y routes f ru rv hfx hfy
              ⟨(d.snd, d.fst), ⟨hg, d.adj.symm⟩⟩).kind :=
        (orderedChordRealization C hn B x y routes f ru rv hfx hfy
          ⟨(d.snd, d.fst), ⟨hg, d.adj.symm⟩⟩).edge_eq

/-- Distinct abstract edges use distinct geometric regions. -/
private theorem orderedChordModel_kind_ne
    {n : ℕ} [NeZero n] [NeZero (n + n)]
    (hn : 2 ≤ n + n)
    (B : Fin n ↪ C.Bridge)
    (x y : Fin n → V)
    (routes : ∀ i, (B i).Route (x i) (y i))
    (f : Fin (n + n) ↪o Fin C.walk.length)
    (ru rv : Fin n → Fin (n + n))
    (hfx : ∀ i, C.vertexAt (f (ru i)) = x i)
    (hfy : ∀ i, C.vertexAt (f (rv i)) = y i)
    {d e : (orderedChordGraph ru rv).Dart}
    (hde : d.edge ≠ e.edge) :
    orderedChordModelKind C hn B x y routes f ru rv hfx hfy d ≠
      orderedChordModelKind C hn B x y routes f ru rv hfx hfy e := by
  intro hk
  apply hde
  calc
    d.edge =
        orderedChordKindEdge ru rv
          (orderedChordModelKind
            C hn B x y routes f ru rv hfx hfy d) :=
      orderedChordModelKind_edge
        C hn B x y routes f ru rv hfx hfy d
    _ =
        orderedChordKindEdge ru rv
          (orderedChordModelKind
            C hn B x y routes f ru rv hfx hfy e) := by
      rw [hk]
    _ = e.edge :=
      (orderedChordModelKind_edge
        C hn B x y routes f ru rv hfx hfy e).symm

/-- The whole abstract cycle-plus-chords graph occurs as a subdivision in
the original host graph. -/
private theorem orderedChordGraph_topologicalMinor
    {n : ℕ} [NeZero n] [NeZero (n + n)]
    (hn : 2 ≤ n + n)
    (B : Fin n ↪ C.Bridge)
    (x y : Fin n → V)
    (routes : ∀ i, (B i).Route (x i) (y i))
    (f : Fin (n + n) ↪o Fin C.walk.length)
    (ru rv : Fin n → Fin (n + n))
    (hfx : ∀ i, C.vertexAt (f (ru i)) = x i)
    (hfy : ∀ i, C.vertexAt (f (rv i)) = y i) :
    HasTopologicalMinor G (orderedChordGraph ru rv) := by
  classical

  have hbranch
      (d : (orderedChordGraph ru rv).Dart) (z : V)
      (hz :
        z ∈ internalVertexSet
          (orderedChordModelPath
            C hn B x y routes f ru rv hfx hfy d)) :
      z ∉ Set.range (orderedChordBranch C f) := by
    have hzR :
        z ∈ orderedChordRegion C f B
          (orderedChordModelKind
            C hn B x y routes f ru rv hfx hfy d) :=
      orderedChordModelPath_internal_region
        C hn B x y routes f ru rv hfx hfy d hz
    rintro ⟨j, hj⟩
    cases hk :
        orderedChordModelKind
          C hn B x y routes f ru rv hfx hfy d with
    | inl s =>
        rw [hk] at hzR
        change
          ∃ q : Fin C.walk.length,
            C.Gap f s q ∧ C.vertexAt q = z at hzR
        obtain ⟨q, hq, hqz⟩ := hzR
        apply C.gap_avoids_marked f s j hq
        apply C.vertexAt.injective
        change C.vertexAt q = C.vertexAt (f j)
        exact hqz.trans hj.symm
    | inr i =>
        rw [hk] at hzR
        change z ∈ (B i).interior at hzR
        apply (B i).interior_not_on_cycle hzR
        rw [← hj]
        change C.vertexAt (f j) ∈ C.vertices
        exact C.vertexAt_mem (f j)

  have hdisj
      (d e : (orderedChordGraph ru rv).Dart)
      (hde : d.edge ≠ e.edge) :
      Disjoint
        (internalVertexSet
          (orderedChordModelPath
            C hn B x y routes f ru rv hfx hfy d))
        (internalVertexSet
          (orderedChordModelPath
            C hn B x y routes f ru rv hfx hfy e)) := by
    apply Set.disjoint_left.mpr
    intro z hzd hze
    have hzdR :
        z ∈ orderedChordRegion C f B
          (orderedChordModelKind
            C hn B x y routes f ru rv hfx hfy d) :=
      orderedChordModelPath_internal_region
        C hn B x y routes f ru rv hfx hfy d hzd
    have hzeR :
        z ∈ orderedChordRegion C f B
          (orderedChordModelKind
            C hn B x y routes f ru rv hfx hfy e) :=
      orderedChordModelPath_internal_region
        C hn B x y routes f ru rv hfx hfy e hze
    have hkne :
        orderedChordModelKind
            C hn B x y routes f ru rv hfx hfy d ≠
          orderedChordModelKind
            C hn B x y routes f ru rv hfx hfy e :=
      orderedChordModel_kind_ne
        C hn B x y routes f ru rv hfx hfy hde

    cases hd :
        orderedChordModelKind
          C hn B x y routes f ru rv hfx hfy d with
    | inl s =>
        rw [hd] at hzdR
        change
          ∃ q : Fin C.walk.length,
            C.Gap f s q ∧ C.vertexAt q = z at hzdR
        cases he :
            orderedChordModelKind
              C hn B x y routes f ru rv hfx hfy e with
        | inl t =>
            rw [he] at hzeR
            change
              ∃ q : Fin C.walk.length,
                C.Gap f t q ∧ C.vertexAt q = z at hzeR
            have hst : s ≠ t := by
              intro hst
              subst t
              exact hkne (hd.trans he.symm)
            obtain ⟨q, hq, hqz⟩ := hzdR
            obtain ⟨r, hr, hrz⟩ := hzeR
            have hqr : q = r :=
              C.vertexAt.injective (hqz.trans hrz.symm)
            subst r
            exact C.gap_disjoint f hst hq hr
        | inr j =>
            rw [he] at hzeR
            change z ∈ (B j).interior at hzeR
            obtain ⟨q, _, hqz⟩ := hzdR
            exact
              (B j).interior_not_on_cycle hzeR
                (hqz ▸ C.vertexAt_mem q)

    | inr i =>
        rw [hd] at hzdR
        change z ∈ (B i).interior at hzdR
        cases he :
            orderedChordModelKind
              C hn B x y routes f ru rv hfx hfy e with
        | inl t =>
            rw [he] at hzeR
            change
              ∃ q : Fin C.walk.length,
                C.Gap f t q ∧ C.vertexAt q = z at hzeR
            obtain ⟨q, _, hqz⟩ := hzeR
            exact
              (B i).interior_not_on_cycle hzdR
                (hqz ▸ C.vertexAt_mem q)
        | inr j =>
            rw [he] at hzeR
            change z ∈ (B j).interior at hzeR
            have hij : i ≠ j := by
              intro hij
              subst j
              exact hkne (hd.trans he.symm)
            exact
              Set.disjoint_left.mp
                (Bridge.interiors_disjoint
                  (fun h => hij (B.injective h)))
                hzdR hzeR

  exact ⟨{
    branch := orderedChordBranch C f
    path :=
      orderedChordModelPath
        C hn B x y routes f ru rv hfx hfy
    path_isPath := by
      intro d
      exact
        orderedChordModelPath_isPath
          C hn B x y routes f ru rv hfx hfy d
    path_reverse := by
      intro d
      exact
        orderedChordModelPath_reverse
          C hn B x y routes f ru rv hfx hfy d
    branch_avoids_internal := by
      intro d z hz
      exact hbranch d z hz
    internally_disjoint := by
      intro d e hde
      exact hdisj d e hde
  }⟩

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-!
## Edges of the ordered chord graph

Every edge is a boundary edge of the cycle of length `2 * n` or one of the `n`
chords.
-/

/-- Rotation by one has no fixed point once the finite cycle has at least
two vertices. -/
theorem finRotate_ne_self_of_two_le
    {m : ℕ} [NeZero m] (hm : 2 ≤ m) (a : Fin m) :
    finRotate m a ≠ a := by
  have h1 : (1 : Fin m) ≠ 0 := by
    intro h
    have hv := congrArg (fun z : Fin m => z.val) h
    simp at hv
    omega
  rw [finRotate_apply]
  intro h
  apply h1
  apply add_left_cancel (a := a)
  simpa using h

/-- The unordered boundary edge starting at rank `a`. -/
private def orderedChordBoundaryEdge
    {n : ℕ} [NeZero (n + n)] (a : Fin (n + n)) :
    Sym2 (Fin (n + n)) :=
  s(a, finRotate (n + n) a)

/-- The unordered edge corresponding to chord `i`. -/
private def orderedChordChordEdge
    {n : ℕ} [NeZero (n + n)]
    (ru rv : Fin n → Fin (n + n)) (i : Fin n) :
    Sym2 (Fin (n + n)) :=
  s(ru i, rv i)

@[simp] private theorem orderedChordKindEdge_boundary
    {n : ℕ} [NeZero (n + n)]
    (ru rv : Fin n → Fin (n + n)) (a : Fin (n + n)) :
    orderedChordKindEdge ru rv (.inl a) =
      orderedChordBoundaryEdge a :=
  rfl

@[simp] private theorem orderedChordKindEdge_chord
    {n : ℕ} [NeZero (n + n)]
    (ru rv : Fin n → Fin (n + n)) (i : Fin n) :
    orderedChordKindEdge ru rv (.inr i) =
      orderedChordChordEdge ru rv i :=
  rfl

/-- Every boundary edge is present in the ordered chord graph. -/
private theorem orderedChordGraph_boundary_adj
    {n : ℕ} [NeZero (n + n)]
    (hn : 2 ≤ n + n)
    (ru rv : Fin n → Fin (n + n))
    (a : Fin (n + n)) :
    (orderedChordGraph ru rv).Adj
      a (finRotate (n + n) a) := by
  refine ⟨(finRotate_ne_self_of_two_le hn a).symm, Or.inl rfl⟩

/-- Every selected chord is present once its two endpoint families are
disjoint. -/
private theorem orderedChordGraph_chord_adj
    {n : ℕ} [NeZero (n + n)]
    (ru rv : Fin n → Fin (n + n))
    (hruv : ∀ i j, ru i ≠ rv j)
    (i : Fin n) :
    (orderedChordGraph ru rv).Adj (ru i) (rv i) := ⟨hruv i i, Or.inr (Or.inr ⟨i, Or.inl ⟨rfl, rfl⟩⟩)⟩

/-- The reverse orientation of a boundary edge is also present. -/
private theorem orderedChordGraph_boundary_adj_rev
    {n : ℕ} [NeZero (n + n)]
    (hn : 2 ≤ n + n)
    (ru rv : Fin n → Fin (n + n))
    (a : Fin (n + n)) :
    (orderedChordGraph ru rv).Adj
      (finRotate (n + n) a) a :=
  (orderedChordGraph_boundary_adj hn ru rv a).symm

/-- The reverse orientation of a chord edge is also present. -/
private theorem orderedChordGraph_chord_adj_rev
    {n : ℕ} [NeZero (n + n)]
    (ru rv : Fin n → Fin (n + n))
    (hruv : ∀ i j, ru i ≠ rv j)
    (i : Fin n) :
    (orderedChordGraph ru rv).Adj (rv i) (ru i) :=
  (orderedChordGraph_chord_adj ru rv hruv i).symm

/-- Split an ordered-chord adjacency into its boundary and chord cases. -/
private theorem orderedChordGraph_adj_cases
    {n : ℕ} [NeZero (n + n)]
    (ru rv : Fin n → Fin (n + n))
    {a b : Fin (n + n)}
    (h : (orderedChordGraph ru rv).Adj a b) :
    (a ≠ b ∧
      (finRotate (n + n) a = b ∨
       finRotate (n + n) b = a)) ∨
    (a ≠ b ∧
      ∃ i : Fin n,
        (a = ru i ∧ b = rv i) ∨
        (a = rv i ∧ b = ru i)) := by
  rcases h with ⟨hne, hab | hba | hc⟩
  · exact Or.inl ⟨hne, Or.inl hab⟩
  · exact Or.inl ⟨hne, Or.inr hba⟩
  · exact Or.inr ⟨hne, hc⟩

/-- Every abstract adjacency has an explicit boundary-or-chord region label. -/
private theorem orderedChordGraph_adj_has_kind
    {n : ℕ} [NeZero (n + n)]
    (ru rv : Fin n → Fin (n + n))
    {a b : Fin (n + n)}
    (h : (orderedChordGraph ru rv).Adj a b) :
    ∃ k : Fin (n + n) ⊕ Fin n,
      s(a, b) = orderedChordKindEdge ru rv k := by
  rcases h with ⟨_, hab | hba | ⟨i, hi | hi⟩⟩
  · exact ⟨.inl a, by
      rw [orderedChordKindEdge_boundary, orderedChordBoundaryEdge, hab]⟩
  · refine ⟨.inl b, ?_⟩
    rw [orderedChordKindEdge_boundary, orderedChordBoundaryEdge, hba]
    exact Sym2.eq_swap
  · refine ⟨.inr i, ?_⟩
    rw [orderedChordKindEdge_chord, orderedChordChordEdge, hi.1, hi.2]
  · refine ⟨.inr i, ?_⟩
    rw [orderedChordKindEdge_chord, orderedChordChordEdge, hi.1, hi.2]
    exact Sym2.eq_swap

/-- Conversely, every boundary region label denotes an actual graph edge. -/
private theorem orderedChordBoundaryEdge_adj
    {n : ℕ} [NeZero (n + n)]
    (hn : 2 ≤ n + n)
    (ru rv : Fin n → Fin (n + n))
    (a : Fin (n + n)) :
    ∃ h : (orderedChordGraph ru rv).Adj
        a (finRotate (n + n) a),
      (⟨(a, finRotate (n + n) a), h⟩ :
        (orderedChordGraph ru rv).Dart).edge =
        orderedChordBoundaryEdge a := by
  let h := orderedChordGraph_boundary_adj hn ru rv a
  refine ⟨h, ?_⟩
  rfl

/-- Conversely, every chord region label denotes an actual graph edge. -/
private theorem orderedChordChordEdge_adj
    {n : ℕ} [NeZero (n + n)]
    (ru rv : Fin n → Fin (n + n))
    (hruv : ∀ i j, ru i ≠ rv j)
    (i : Fin n) :
    ∃ h : (orderedChordGraph ru rv).Adj (ru i) (rv i),
      (⟨(ru i, rv i), h⟩ :
        (orderedChordGraph ru rv).Dart).edge =
        orderedChordChordEdge ru rv i := by
  let h := orderedChordGraph_chord_adj ru rv hruv i
  refine ⟨h, ?_⟩
  rfl

/-- A boundary edge gives the canonical one-edge path in the abstract graph. -/
private def orderedChordBoundaryWalk
    {n : ℕ} [NeZero (n + n)]
    (hn : 2 ≤ n + n)
    (ru rv : Fin n → Fin (n + n))
    (a : Fin (n + n)) :
    (orderedChordGraph ru rv).Walk
      a (finRotate (n + n) a) :=
  (orderedChordGraph_boundary_adj hn ru rv a).toWalk

/-- A chord gives the canonical one-edge path in the abstract graph. -/
private def orderedChordChordWalk
    {n : ℕ} [NeZero (n + n)]
    (ru rv : Fin n → Fin (n + n))
    (hruv : ∀ i j, ru i ≠ rv j)
    (i : Fin n) :
    (orderedChordGraph ru rv).Walk (ru i) (rv i) :=
  (orderedChordGraph_chord_adj ru rv hruv i).toWalk

/-- The one-edge walk associated to an adjacency is a path. -/
private theorem adj_toWalk_isPath
    {W : Type*} {H : SimpleGraph W} {a b : W}
    (h : H.Adj a b) : h.toWalk.IsPath :=
  Walk.IsPath.of_adj h

private theorem orderedChordBoundaryWalk_isPath
    {n : ℕ} [NeZero (n + n)]
    (hn : 2 ≤ n + n)
    (ru rv : Fin n → Fin (n + n))
    (a : Fin (n + n)) :
    (orderedChordBoundaryWalk hn ru rv a).IsPath :=
  adj_toWalk_isPath (orderedChordGraph_boundary_adj hn ru rv a)

private theorem orderedChordChordWalk_isPath
    {n : ℕ} [NeZero (n + n)]
    (ru rv : Fin n → Fin (n + n))
    (hruv : ∀ i j, ru i ≠ rv j)
    (i : Fin n) :
    (orderedChordChordWalk ru rv hruv i).IsPath :=
  adj_toWalk_isPath (orderedChordGraph_chord_adj ru rv hruv i)

/-- One-edge boundary paths have no internal vertices. -/
private theorem orderedChordBoundaryWalk_internal_empty
    {n : ℕ} [NeZero (n + n)]
    (hn : 2 ≤ n + n)
    (ru rv : Fin n → Fin (n + n))
    (a : Fin (n + n)) :
    internalVertexSet
      (orderedChordBoundaryWalk hn ru rv a) = ∅ := by
  change internalVertexSet
    ((orderedChordGraph_boundary_adj hn ru rv a).toWalk) = ∅
  exact internalVertexSet_toWalk _

/-- One-edge chord paths have no internal vertices. -/
private theorem orderedChordChordWalk_internal_empty
    {n : ℕ} [NeZero (n + n)]
    (ru rv : Fin n → Fin (n + n))
    (hruv : ∀ i j, ru i ≠ rv j)
    (i : Fin n) :
    internalVertexSet
      (orderedChordChordWalk ru rv hruv i) = ∅ := by
  change internalVertexSet
    ((orderedChordGraph_chord_adj ru rv hruv i).toWalk) = ∅
  exact internalVertexSet_toWalk _

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-! ## Forward smoothing: compression of endpoint ranks -/

/-- After forward smoothing, the surviving endpoint ranks are
`4,...,2n-1`. -/
private def forwardRankEmbed {n : ℕ} (hn : 7 ≤ n) :
    Fin ((n - 2) + (n - 2)) ↪ Fin (n + n) where
  toFun a := ⟨a.val + 4, by
    have ha := a.isLt
    omega⟩
  inj' := by
    intro a b h
    apply Fin.ext
    have hv := congrArg (fun z : Fin (n + n) => z.val) h
    change a.val + 4 = b.val + 4 at hv
    omega

@[simp] private theorem forwardRankEmbed_val
    {n : ℕ} (hn : 7 ≤ n)
    (a : Fin ((n - 2) + (n - 2))) :
    (forwardRankEmbed hn a).val = a.val + 4 :=
  rfl

/-- The image of the compression consists exactly of ranks at least four. -/
private theorem forwardRankEmbed_mem_range_iff
    {n : ℕ} (hn : 7 ≤ n) (a : Fin (n + n)) :
    a ∈ Set.range (forwardRankEmbed hn) ↔ 4 ≤ a.val := by
  constructor
  · rintro ⟨q, rfl⟩
    change 4 ≤ q.val + 4
    omega
  · intro ha
    let q : Fin ((n - 2) + (n - 2)) :=
      ⟨a.val - 4, by
        have hlt := a.isLt
        omega⟩
    refine ⟨q, ?_⟩
    apply Fin.ext
    change (a.val - 4) + 4 = a.val
    omega

/-- Every new branch rank avoids the four deleted ranks. -/
private theorem forwardRankEmbed_four_le
    {n : ℕ} (hn : 7 ≤ n)
    (a : Fin ((n - 2) + (n - 2))) :
    4 ≤ (forwardRankEmbed hn a).val := by
  rw [forwardRankEmbed_val]
  omega

/-- Ranks below four are not branch vertices of the reduced graph. -/
private theorem forwardRankEmbed_not_mem_range_of_lt_four
    {n : ℕ} (hn : 7 ≤ n) {a : Fin (n + n)}
    (ha : a.val < 4) :
    a ∉ Set.range (forwardRankEmbed hn) := by
  intro h
  have h4 := (forwardRankEmbed_mem_range_iff hn a).mp h
  omega

/-- Away from the new closing edge, cyclic successor commutes with the
rank embedding. -/
private theorem forwardRankEmbed_finRotate_of_not_last
    {n : ℕ} [NeZero (n + n)]
    [NeZero ((n - 2) + (n - 2))]
    (hn : 7 ≤ n)
    (a : Fin ((n - 2) + (n - 2)))
    (ha : a.val + 1 < (n - 2) + (n - 2)) :
    forwardRankEmbed hn
        (finRotate ((n - 2) + (n - 2)) a) =
      finRotate (n + n) (forwardRankEmbed hn a) := by
  have hfa : (forwardRankEmbed hn a).val + 1 < n + n := by
    rw [forwardRankEmbed_val]
    omega
  exact fin_add_offset_map_finRotate_of_not_last
    (forwardRankEmbed hn) (forwardRankEmbed_val hn) a ha hfa

/-- At the last reduced rank, the reduced rotation returns to rank zero,
whose old rank is four. -/
private theorem forwardRankEmbed_finRotate_of_last
    {n : ℕ} [NeZero ((n - 2) + (n - 2))]
    (hn : 7 ≤ n)
    (a : Fin ((n - 2) + (n - 2)))
    (ha : a.val + 1 = (n - 2) + (n - 2)) :
    forwardRankEmbed hn
        (finRotate ((n - 2) + (n - 2)) a) =
      ⟨4, by omega⟩ := by
  apply Fin.ext
  change
    (finRotate ((n - 2) + (n - 2)) a).val + 4 = 4
  rw [finRotate_apply]
  simp only [Fin.val_add, Fin.val_one']
  have h1 : 1 < (n - 2) + (n - 2) := by omega
  rw [Nat.mod_eq_of_lt h1, ha, Nat.mod_self]

/-- The old image of the last reduced rank is the last rank of the old
`2n`-cycle. -/
private theorem forwardRankEmbed_last_val
    {n : ℕ} (hn : 7 ≤ n)
    {a : Fin ((n - 2) + (n - 2))}
    (ha : a.val + 1 = (n - 2) + (n - 2)) :
    (forwardRankEmbed hn a).val + 1 = n + n := by
  rw [forwardRankEmbed_val]
  omega

/-- The successor of the last surviving rank is rank zero, giving the first edge of
the closing path. -/
private theorem forwardRankEmbed_last_old_rotate
    {n : ℕ} [NeZero (n + n)]
    (hn : 7 ≤ n)
    {a : Fin ((n - 2) + (n - 2))}
    (ha : a.val + 1 = (n - 2) + (n - 2)) :
    finRotate (n + n) (forwardRankEmbed hn a) = 0 := by
  apply Fin.ext
  rw [finRotate_apply]
  simp only [Fin.val_add, Fin.val_one', Fin.val_zero]
  change
    ((a.val + 4 + 1 % (n + n)) % (n + n)) = 0
  have h1 : 1 < n + n := by omega
  have hsum : a.val + 4 + 1 = n + n := by omega
  rw [Nat.mod_eq_of_lt h1, hsum, Nat.mod_self]

/-- Every reduced rank is either an ordinary boundary position or the unique
position whose successor is the new closing edge. -/
private theorem forwardRank_boundary_cases
    {n : ℕ} (_hn : 7 ≤ n)
    (a : Fin ((n - 2) + (n - 2))) :
    a.val + 1 < (n - 2) + (n - 2) ∨
      a.val + 1 = (n - 2) + (n - 2) := by
  have ha := a.isLt
  omega

/-- Every non-closing boundary edge of the reduced cycle is already one
ordinary boundary edge of the original ordered chord graph. -/
private theorem forwardRankEmbed_boundary_adj_of_not_last
    {n : ℕ} [NeZero (n + n)]
    [NeZero ((n - 2) + (n - 2))]
    (hn : 7 ≤ n)
    (ru rv : Fin n → Fin (n + n))
    (a : Fin ((n - 2) + (n - 2)))
    (ha : a.val + 1 < (n - 2) + (n - 2)) :
    (orderedChordGraph ru rv).Adj
      (forwardRankEmbed hn a)
      (forwardRankEmbed hn
        (finRotate ((n - 2) + (n - 2)) a)) := by
  rw [forwardRankEmbed_finRotate_of_not_last hn a ha]
  exact orderedChordGraph_boundary_adj
    (by omega : 2 ≤ n + n) ru rv (forwardRankEmbed hn a)

/-- The actual old one-edge walk representing every ordinary reduced
boundary edge. -/
private def forwardRankBoundaryWalk
    {n : ℕ} [NeZero (n + n)]
    [NeZero ((n - 2) + (n - 2))]
    (hn : 7 ≤ n)
    (ru rv : Fin n → Fin (n + n))
    (a : Fin ((n - 2) + (n - 2)))
    (ha : a.val + 1 < (n - 2) + (n - 2)) :
    (orderedChordGraph ru rv).Walk
      (forwardRankEmbed hn a)
      (forwardRankEmbed hn
        (finRotate ((n - 2) + (n - 2)) a)) :=
  (forwardRankEmbed_boundary_adj_of_not_last hn ru rv a ha).toWalk

private theorem forwardRankBoundaryWalk_isPath
    {n : ℕ} [NeZero (n + n)]
    [NeZero ((n - 2) + (n - 2))]
    (hn : 7 ≤ n)
    (ru rv : Fin n → Fin (n + n))
    (a : Fin ((n - 2) + (n - 2)))
    (ha : a.val + 1 < (n - 2) + (n - 2)) :
    (forwardRankBoundaryWalk hn ru rv a ha).IsPath :=
  adj_toWalk_isPath
    (forwardRankEmbed_boundary_adj_of_not_last hn ru rv a ha)

/-- Ordinary reduced boundary edges introduce no internal vertices in the
reduction model. -/
private theorem forwardRankBoundaryWalk_internal_empty
    {n : ℕ} [NeZero (n + n)]
    [NeZero ((n - 2) + (n - 2))]
    (hn : 7 ≤ n)
    (ru rv : Fin n → Fin (n + n))
    (a : Fin ((n - 2) + (n - 2)))
    (ha : a.val + 1 < (n - 2) + (n - 2)) :
    internalVertexSet
      (forwardRankBoundaryWalk hn ru rv a ha) = ∅ := by
  change internalVertexSet
    ((forwardRankEmbed_boundary_adj_of_not_last
      hn ru rv a ha).toWalk) = ∅
  exact internalVertexSet_toWalk _

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-! ## Forward smoothing: the new closing boundary path -/

/-- A three-edge walk. This is used both by the new closing boundary and
the merged neighbour chord. -/
private def threeEdgeWalk {W : Type*} {H : SimpleGraph W}
    {a b c d : W} (hab : H.Adj a b) (hbc : H.Adj b c)
    (hcd : H.Adj c d) : H.Walk a d :=
  .cons hab (.cons hbc hcd.toWalk)

/-- A three-edge walk is simple when its two nonadjacent endpoint pairs
do not collapse. -/
private theorem threeEdgeWalk_isPath {W : Type*} {H : SimpleGraph W}
    {a b c d : W} (hab : H.Adj a b) (hbc : H.Adj b c)
    (hcd : H.Adj c d) (hac : a ≠ c) (had : a ≠ d)
    (hbd : b ≠ d) :
    (threeEdgeWalk hab hbc hcd).IsPath := by
  unfold threeEdgeWalk
  apply (Walk.cons_isPath_iff hab _).2
  constructor
  · apply (Walk.cons_isPath_iff hbc _).2
    constructor
    · exact Walk.IsPath.of_adj hcd
    · simp [SimpleGraph.Adj.toWalk, hbc.ne, hbd]
  · simp [SimpleGraph.Adj.toWalk, hab.ne, hac, had]

/-- Only the two middle vertices can be internal in a three-edge walk. -/
private theorem threeEdgeWalk_internal {W : Type*} {H : SimpleGraph W}
    {a b c d : W} (hab : H.Adj a b) (hbc : H.Adj b c)
    (hcd : H.Adj c d) {z : W}
    (hz : z ∈ internalVertexSet (threeEdgeWalk hab hbc hcd)) :
    z = b ∨ z = c := by
  have hs : z = a ∨ z = b ∨ z = c ∨ z = d := by
    simpa [threeEdgeWalk, SimpleGraph.Adj.toWalk] using hz.1
  rcases hs with h | h | h | h
  · exact (hz.2.1 h).elim
  · exact Or.inl h
  · exact Or.inr h
  · exact (hz.2.2 h).elim

/-- In the forward zero-cut configuration the deleted chord is exactly
the edge between old ranks zero and three. -/
private theorem forward_zero_chord_adj
    {n : ℕ} [NeZero (n + n)]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin (n + n))
    (i : Fin n) (t : Fin (n + n))
    (hzero : (ru i = 0 ∧ t = rv i) ∨
      (rv i = 0 ∧ t = ru i))
    (ht : t.val = 3) :
    (orderedChordGraph ru rv).Adj
      0 (⟨3, by omega⟩ : Fin (n + n)) := by
  let r3 : Fin (n + n) := ⟨3, by omega⟩
  have ht3 : t = r3 := by
    apply Fin.ext
    exact ht
  refine ⟨?_, Or.inr (Or.inr ⟨i, ?_⟩)⟩
  · intro h
    have hv := congrArg (fun q : Fin (n + n) => q.val) h
    change 0 = 3 at hv
    omega
  · rcases hzero with h | h
    · left
      exact ⟨h.1.symm, ht3.symm.trans h.2⟩
    · right
      exact ⟨h.1.symm, ht3.symm.trans h.2⟩

/-- Old rank three is followed by old rank four. -/
private theorem finRotate_three_eq_four
    {n : ℕ} [NeZero (n + n)] (hn : 7 ≤ n) :
    finRotate (n + n) (⟨3, by omega⟩ : Fin (n + n)) =
      (⟨4, by omega⟩ : Fin (n + n)) := by
  apply Fin.ext
  rw [finRotate_apply]
  simp only [Fin.val_add, Fin.val_one']
  have h1 : 1 < n + n := by omega
  have h4 : 3 + 1 < n + n := by omega
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h4]

/-- The closing edge of the reduced boundary is represented in the old
ordered-chord graph by the path
`(2n-1) -- 0 -- 3 -- 4`.
Its only internal ranks are zero and three, hence it avoids every surviving
branch rank. -/
private theorem exists_forwardClosingBoundaryWalk
    {n : ℕ} [NeZero (n + n)]
    [NeZero ((n - 2) + (n - 2))]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin (n + n))
    (i : Fin n) (t : Fin (n + n))
    (hzero : (ru i = 0 ∧ t = rv i) ∨
      (rv i = 0 ∧ t = ru i))
    (ht : t.val = 3)
    (a : Fin ((n - 2) + (n - 2)))
    (ha : a.val + 1 = (n - 2) + (n - 2)) :
    ∃ W : (orderedChordGraph ru rv).Walk
        (forwardRankEmbed hn a)
        (forwardRankEmbed hn
          (finRotate ((n - 2) + (n - 2)) a)),
      W.IsPath ∧
      (∀ {z}, z ∈ internalVertexSet W →
        z.val = 0 ∨ z.val = 3) ∧
      ∀ {z}, z ∈ internalVertexSet W →
        z ∉ Set.range (forwardRankEmbed hn) := by
  let r3 : Fin (n + n) := ⟨3, by omega⟩
  let r4 : Fin (n + n) := ⟨4, by omega⟩
  have hL0 : (orderedChordGraph ru rv).Adj
      (forwardRankEmbed hn a) 0 := by
    have h := orderedChordGraph_boundary_adj
      (by omega : 2 ≤ n + n) ru rv (forwardRankEmbed hn a)
    rw [forwardRankEmbed_last_old_rotate hn ha] at h
    exact h
  have h03 : (orderedChordGraph ru rv).Adj 0 r3 := forward_zero_chord_adj hn ru rv i t hzero ht
  have h34 : (orderedChordGraph ru rv).Adj r3 r4 := by
    have h := orderedChordGraph_boundary_adj
      (by omega : 2 ≤ n + n) ru rv r3
    rw [finRotate_three_eq_four hn] at h
    exact h
  have hlast := forwardRankEmbed_last_val hn ha
  have hA3 : forwardRankEmbed hn a ≠ r3 := by
    intro h
    have hv := congrArg (fun q : Fin (n + n) => q.val) h
    change (forwardRankEmbed hn a).val = 3 at hv
    omega
  have hA4 : forwardRankEmbed hn a ≠ r4 := by
    intro h
    have hv := congrArg (fun q : Fin (n + n) => q.val) h
    change (forwardRankEmbed hn a).val = 4 at hv
    omega
  have h04 : (0 : Fin (n + n)) ≠ r4 := by
    intro h
    have hv := congrArg (fun q : Fin (n + n) => q.val) h
    change 0 = 4 at hv
    omega
  have hEnd :
      forwardRankEmbed hn
          (finRotate ((n - 2) + (n - 2)) a) = r4 := by
    apply Fin.ext
    have h := congrArg (fun q : Fin (n + n) => q.val)
      (forwardRankEmbed_finRotate_of_last hn a ha)
    exact h
  rw [hEnd]
  let W := threeEdgeWalk hL0 h03 h34
  have hW : W.IsPath :=
    threeEdgeWalk_isPath hL0 h03 h34 hA3 hA4 h04
  have hloc : ∀ {z}, z ∈ internalVertexSet W →
      z.val = 0 ∨ z.val = 3 := by
    intro z hz
    rcases threeEdgeWalk_internal hL0 h03 h34 hz with h | h
    · subst z
      exact Or.inl rfl
    · subst z
      exact Or.inr rfl
  refine ⟨W, hW, hloc, ?_⟩
  intro z hz
  apply forwardRankEmbed_not_mem_range_of_lt_four hn
  rcases hloc hz with h | h <;> omega

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-! ## Forward smoothing: merged neighbour chord -/

/-- Inverse rank compression on the surviving ranks `4,...,2n-1`. -/
private def forwardRankCompress {n : ℕ} (hn : 7 ≤ n)
    (a : Fin (n + n)) (ha : 4 ≤ a.val) :
    Fin ((n - 2) + (n - 2)) :=
  ⟨a.val - 4, by
    have h := a.isLt
    omega⟩

@[simp] private theorem forwardRankCompress_val
    {n : ℕ} (hn : 7 ≤ n) (a : Fin (n + n))
    (ha : 4 ≤ a.val) :
    (forwardRankCompress hn a ha).val = a.val - 4 :=
  rfl

private theorem forwardRankEmbed_compress
    {n : ℕ} (hn : 7 ≤ n) (a : Fin (n + n))
    (ha : 4 ≤ a.val) :
    forwardRankEmbed hn (forwardRankCompress hn a ha) = a := by
  apply Fin.ext
  change (a.val - 4) + 4 = a.val
  omega

/-- Rotation is determined by ordinary successor values away from the wrap. -/
private theorem finRotate_eq_of_val_succ
    {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {a b : Fin m} (h : a.val + 1 = b.val) :
    finRotate m a = b := by
  apply Fin.ext
  rw [finRotate_apply]
  simp only [Fin.val_add, Fin.val_one']
  have h1 : 1 < m := by omega
  have hab : a.val + 1 < m := by
    rw [h]
    exact b.isLt
  change ((a.val + 1 % m) % m) = b.val
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt hab, h]

/-- A chord can be traversed from its larger rank to its smaller rank. -/
private theorem orderedChordGraph_max_min_adj
    {n : ℕ} [NeZero (n + n)]
    (ru rv : Fin n → Fin (n + n))
    (hruv : ∀ i j, ru i ≠ rv j) (i : Fin n) :
    (orderedChordGraph ru rv).Adj
      (max (ru i) (rv i)) (min (ru i) (rv i)) := by
  rcases le_total (ru i) (rv i) with h | h
  · rw [max_eq_right h, min_eq_left h]
    exact orderedChordGraph_chord_adj_rev ru rv hruv i
  · rw [max_eq_left h, min_eq_right h]
    exact orderedChordGraph_chord_adj ru rv hruv i

/-- A chord can also be traversed from its smaller rank to its larger rank. -/
private theorem orderedChordGraph_min_max_adj
    {n : ℕ} [NeZero (n + n)]
    (ru rv : Fin n → Fin (n + n))
    (hruv : ∀ i j, ru i ≠ rv j) (i : Fin n) :
    (orderedChordGraph ru rv).Adj
      (min (ru i) (rv i)) (max (ru i) (rv i)) :=
  (orderedChordGraph_max_min_adj ru rv hruv i).symm

private theorem ordered_pair_max_ne_min_of_ne
    {n : ℕ} (ru rv : Fin n → Fin (n + n))
    (hru : Function.Injective ru) (hrv : Function.Injective rv)
    (hruv : ∀ i j, ru i ≠ rv j)
    {i j : Fin n} (hij : i ≠ j) :
    max (ru i) (rv i) ≠ min (ru j) (rv j) := by
  have h := ordered_pair_max_ne_endpoints_of_ne
    ru rv hru hrv hruv hij
  rcases le_total (ru j) (rv j) with hj | hj
  · rw [min_eq_left hj]
    exact h.1
  · rw [min_eq_right hj]
    exact h.2

private theorem ordered_pair_max_ne_max_of_ne
    {n : ℕ} (ru rv : Fin n → Fin (n + n))
    (hru : Function.Injective ru) (hrv : Function.Injective rv)
    (hruv : ∀ i j, ru i ≠ rv j)
    {i j : Fin n} (hij : i ≠ j) :
    max (ru i) (rv i) ≠ max (ru j) (rv j) := by
  have h := ordered_pair_max_ne_endpoints_of_ne
    ru rv hru hrv hruv hij
  rcases le_total (ru j) (rv j) with hj | hj
  · rw [max_eq_right hj]
    exact h.2
  · rw [max_eq_left hj]
    exact h.1

private theorem ordered_pair_min_ne_max_of_ne
    {n : ℕ} (ru rv : Fin n → Fin (n + n))
    (hru : Function.Injective ru) (hrv : Function.Injective rv)
    (hruv : ∀ i j, ru i ≠ rv j)
    {i j : Fin n} (hij : i ≠ j) :
    min (ru i) (rv i) ≠ max (ru j) (rv j) := by
  have h := ordered_pair_min_ne_endpoints_of_ne
    ru rv hru hrv hruv hij
  rcases le_total (ru j) (rv j) with hj | hj
  · rw [max_eq_right hj]
    exact h.2
  · rw [max_eq_left hj]
    exact h.1

/-- The two near endpoints of the successor and predecessor chords form the
old boundary edge `1--2`. -/
private theorem forwardNeighbourLow_adj
    {n : ℕ} [NeZero n] [NeZero (n + n)]
    (hn : 7 ≤ n)
    (ru rv : Fin n → Fin (n + n))
    (hru : Function.Injective ru)
    (hrv : Function.Injective rv)
    (hruv : ∀ i j, ru i ≠ rv j)
    (i : Fin n) (t : Fin (n + n))
    (hzero : (ru i = 0 ∧ t = rv i) ∨
      (rv i = 0 ∧ t = ru i))
    (hsucc :
      min (ru (finRotate n i)) (rv (finRotate n i)) < t ∧
      t < max (ru (finRotate n i)) (rv (finRotate n i)))
    (hpred :
      min (ru ((finRotate n).symm i))
          (rv ((finRotate n).symm i)) < t ∧
      t < max (ru ((finRotate n).symm i))
          (rv ((finRotate n).symm i)))
    (ht : t.val = 3) :
    (orderedChordGraph ru rv).Adj
      (min (ru (finRotate n i)) (rv (finRotate n i)))
      (min (ru ((finRotate n).symm i))
        (rv ((finRotate n).symm i))) := by
  let a := min (ru (finRotate n i)) (rv (finRotate n i))
  let b := min (ru ((finRotate n).symm i))
    (rv ((finRotate n).symm i))
  have hlow :=
    ordered_cycle_zero_cut_neighbour_low_rank_values
      hn ru rv hru hrv hruv hzero hsucc hpred ht
  have hab : a ≠ b := by
    intro h
    have hv := congrArg (fun z : Fin (n + n) => z.val) h
    rcases hlow with h | h <;> change a.val = b.val at hv <;>
      change a.val = _ ∧ b.val = _ at h <;> omega
  refine ⟨hab, ?_⟩
  rcases hlow with h | h
  · left
    apply finRotate_eq_of_val_succ (by omega : 2 ≤ n + n)
    change a.val + 1 = b.val
    omega
  · right
    left
    apply finRotate_eq_of_val_succ (by omega : 2 ≤ n + n)
    change b.val + 1 = a.val
    omega

/-- The two cyclic neighbours merge into one path:
`high(s) -- low(s) -- low(p) -- high(p)`.
The only internal ranks are one and two. -/
private theorem exists_forwardMergedChordWalk
    {n : ℕ} [NeZero n] [NeZero (n + n)]
    (hn : 7 ≤ n)
    (ru rv : Fin n → Fin (n + n))
    (hru : Function.Injective ru)
    (hrv : Function.Injective rv)
    (hruv : ∀ i j, ru i ≠ rv j)
    (i : Fin n) (t : Fin (n + n))
    (hzero : (ru i = 0 ∧ t = rv i) ∨
      (rv i = 0 ∧ t = ru i))
    (hsucc :
      min (ru (finRotate n i)) (rv (finRotate n i)) < t ∧
      t < max (ru (finRotate n i)) (rv (finRotate n i)))
    (hpred :
      min (ru ((finRotate n).symm i))
          (rv ((finRotate n).symm i)) < t ∧
      t < max (ru ((finRotate n).symm i))
          (rv ((finRotate n).symm i)))
    (ht : t.val = 3) :
    ∃ a b : Fin ((n - 2) + (n - 2)),
      forwardRankEmbed hn a =
        max (ru (finRotate n i)) (rv (finRotate n i)) ∧
      forwardRankEmbed hn b =
        max (ru ((finRotate n).symm i))
          (rv ((finRotate n).symm i)) ∧
      ∃ W : (orderedChordGraph ru rv).Walk
          (forwardRankEmbed hn a) (forwardRankEmbed hn b),
        W.IsPath ∧
        (∀ {z}, z ∈ internalVertexSet W →
          z.val = 1 ∨ z.val = 2) ∧
        ∀ {z}, z ∈ internalVertexSet W →
          z ∉ Set.range (forwardRankEmbed hn) := by
  let s : Fin n := finRotate n i
  let p : Fin n := (finRotate n).symm i
  let ls := min (ru s) (rv s)
  let hs := max (ru s) (rv s)
  let lp := min (ru p) (rv p)
  let hp := max (ru p) (rv p)
  obtain ⟨_, _, hsp⟩ := finRotate_two_neighbours
    (by omega : 4 ≤ n) i
  have hsp' : s ≠ p := by simpa only [s, p] using hsp
  have hlow :=
    ordered_cycle_zero_cut_neighbour_low_rank_values
      hn ru rv hru hrv hruv hzero hsucc hpred ht
  have hhs4 : 4 ≤ hs.val := by
    have h := hsucc.2
    change t.val < hs.val at h
    omega
  have hhp4 : 4 ≤ hp.val := by
    have h := hpred.2
    change t.val < hp.val at h
    omega
  let a := forwardRankCompress hn hs hhs4
  let b := forwardRankCompress hn hp hhp4
  have hea : forwardRankEmbed hn a = hs :=
    forwardRankEmbed_compress hn hs hhs4
  have heb : forwardRankEmbed hn b = hp :=
    forwardRankEmbed_compress hn hp hhp4
  have hSL : (orderedChordGraph ru rv).Adj hs ls := by
    simpa only [s, hs, ls] using
      orderedChordGraph_max_min_adj ru rv hruv s
  have hLP : (orderedChordGraph ru rv).Adj ls lp := by
    simpa only [s, p, ls, lp] using
      forwardNeighbourLow_adj hn ru rv hru hrv hruv
        i t hzero hsucc hpred ht
  have hPH : (orderedChordGraph ru rv).Adj lp hp := by
    simpa only [p, lp, hp] using
      orderedChordGraph_min_max_adj ru rv hruv p
  have hHsLp : hs ≠ lp := by
    simpa only [s, p, hs, lp] using
      ordered_pair_max_ne_min_of_ne ru rv hru hrv hruv hsp'
  have hHsHp : hs ≠ hp := by
    simpa only [s, p, hs, hp] using
      ordered_pair_max_ne_max_of_ne ru rv hru hrv hruv hsp'
  have hLsHp : ls ≠ hp := by
    simpa only [s, p, ls, hp] using
      ordered_pair_min_ne_max_of_ne ru rv hru hrv hruv hsp'
  let W0 := threeEdgeWalk hSL hLP hPH
  have hW0 : W0.IsPath :=
    threeEdgeWalk_isPath hSL hLP hPH hHsLp hHsHp hLsHp
  let W : (orderedChordGraph ru rv).Walk
      (forwardRankEmbed hn a) (forwardRankEmbed hn b) :=
    W0.copy hea.symm heb.symm
  have hW : W.IsPath := by
    apply (Walk.isPath_copy W0 hea.symm heb.symm).mpr
    exact hW0
  have hWsupp : W.support = W0.support :=
    Walk.support_copy W0 hea.symm heb.symm
  have hloc : ∀ {z}, z ∈ internalVertexSet W →
      z.val = 1 ∨ z.val = 2 := by
    intro z hz
    have hz0 : z ∈ internalVertexSet W0 := by
      refine ⟨?_, ?_, ?_⟩
      · rw [← hWsupp]
        exact hz.1
      · intro h
        apply hz.2.1
        exact h.trans hea.symm
      · intro h
        apply hz.2.2
        exact h.trans heb.symm
    rcases threeEdgeWalk_internal hSL hLP hPH hz0 with h | h
    · subst z
      rcases hlow with h | h
      · exact Or.inl h.1
      · exact Or.inr h.1
    · subst z
      rcases hlow with h | h
      · exact Or.inr h.2
      · exact Or.inl h.2
  refine ⟨a, b, hea, heb, W, hW, hloc, ?_⟩
  intro z hz
  apply forwardRankEmbed_not_mem_range_of_lt_four hn
  rcases hloc hz with h | h <;> omega

/-- The two exceptional forward-smoothing paths have disjoint interiors:
the closing boundary uses only ranks `0,3`, while the merged chord uses
only ranks `1,2`. -/
private theorem forwardSpecialPaths_internal_disjoint
    {n : ℕ} {H : SimpleGraph (Fin (n + n))}
    {P Q : ∀ a b : Fin (n + n), H.Walk a b}
    {a b c d : Fin (n + n)}
    (hP : ∀ {z}, z ∈ internalVertexSet (P a b) →
      z.val = 0 ∨ z.val = 3)
    (hQ : ∀ {z}, z ∈ internalVertexSet (Q c d) →
      z.val = 1 ∨ z.val = 2) :
    Disjoint (internalVertexSet (P a b))
      (internalVertexSet (Q c d)) := by
  apply Set.disjoint_left.mpr
  intro z hzP hzQ
  rcases hP hzP with h | h <;>
    rcases hQ hzQ with k | k <;> omega

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-! ## Forward reduction: chord reindexing and crossing transport -/

/-- New chord index `k` corresponds cyclically to the old index
`i + (k+1)`. Index zero is reserved for the merged chord; hence every
positive new index represents an old surviving chord. -/
private def forwardOldChordIndex {n : ℕ} [NeZero n]
    (hn : 7 ≤ n) (i : Fin n) (k : Fin (n - 2)) : Fin n :=
  i + ⟨k.val + 1, by
    have hk := k.isLt
    omega⟩

private theorem forwardOldChordIndex_injective
    {n : ℕ} [NeZero n] (hn : 7 ≤ n) (i : Fin n) :
    Function.Injective (forwardOldChordIndex hn i) := by
  intro a b h
  unfold forwardOldChordIndex at h
  have h' :
      (⟨a.val + 1, by have := a.isLt; omega⟩ : Fin n) =
        ⟨b.val + 1, by have := b.isLt; omega⟩ :=
    add_left_cancel h
  apply Fin.ext
  have hv := congrArg (fun z : Fin n => z.val) h'
  change a.val + 1 = b.val + 1 at hv
  omega

/-- New index zero points to the old successor of the distinguished chord.
It is not itself retained: its place will be occupied by the merged chord. -/
private theorem forwardOldChordIndex_zero
    {n : ℕ} [NeZero n] (hn : 7 ≤ n) (i : Fin n) :
    forwardOldChordIndex hn i
        (⟨0, by omega⟩ : Fin (n - 2)) =
      finRotate n i := by
  rw [finRotate_apply]
  unfold forwardOldChordIndex
  apply congrArg (fun z : Fin n => i + z)
  apply Fin.ext
  change 1 = 1 % n
  rw [Nat.mod_eq_of_lt (by omega : 1 < n)]

/-- The predecessor of `i` is addition by the final rank `n-1`. -/
private theorem finRotate_symm_eq_add_last
    {n : ℕ} [NeZero n] (hn : 7 ≤ n) (i : Fin n) :
    (finRotate n).symm i =
      i + (⟨n - 1, by omega⟩ : Fin n) := by
  apply (finRotate n).injective
  rw [(finRotate n).apply_symm_apply, finRotate_apply]
  let q : Fin n := ⟨n - 1, by omega⟩
  have hq : q + 1 = 0 := by
    apply Fin.ext
    simp only [q, Fin.val_add, Fin.val_one', Fin.val_zero]
    rw [Nat.mod_eq_of_lt (by omega : 1 < n)]
    have h : n - 1 + 1 = n := by omega
    rw [h, Nat.mod_self]
  change i = (i + q) + 1
  rw [add_assoc, hq, add_zero]

/-- Every positive new chord index corresponds to an old chord different
from the distinguished chord and its two cyclic neighbours. -/
private theorem forwardOldChordIndex_avoids_deleted
    {n : ℕ} [NeZero n] (hn : 7 ≤ n)
    (i : Fin n) (k : Fin (n - 2)) (hk : 0 < k.val) :
    forwardOldChordIndex hn i k ≠ i ∧
    forwardOldChordIndex hn i k ≠ finRotate n i ∧
    forwardOldChordIndex hn i k ≠ (finRotate n).symm i := by
  let q : Fin n := ⟨k.val + 1, by
    have hlt := k.isLt
    omega⟩
  have hq0 : q ≠ 0 := by
    intro h
    have hv := congrArg (fun z : Fin n => z.val) h
    change k.val + 1 = 0 at hv
    omega
  have hqi : i + q ≠ i := by
    intro h
    apply hq0
    apply add_left_cancel (a := i)
    exact h.trans (add_zero i).symm
  refine ⟨?_, ?_, ?_⟩
  · exact hqi
  · intro h
    rw [finRotate_apply] at h
    unfold forwardOldChordIndex at h
    have he :
        (⟨k.val + 1, by
          have hlt := k.isLt
          omega⟩ : Fin n) = 1 :=
      add_left_cancel h
    have hv := congrArg (fun z : Fin n => z.val) he
    change k.val + 1 = 1 % n at hv
    rw [Nat.mod_eq_of_lt (by omega : 1 < n)] at hv
    omega
  · intro h
    unfold forwardOldChordIndex at h
    rw [finRotate_symm_eq_add_last hn i] at h
    have he :
        (⟨k.val + 1, by
          have hlt := k.isLt
          omega⟩ : Fin n) =
        ⟨n - 1, by omega⟩ :=
      add_left_cancel h
    have hv := congrArg (fun z : Fin n => z.val) he
    change k.val + 1 = n - 1 at hv
    have hlt := k.isLt
    omega

/-- Rank compression preserves strict order on surviving ranks. -/
private theorem forwardRankCompress_lt_iff
    {n : ℕ} (hn : 7 ≤ n)
    {a b : Fin (n + n)} (ha : 4 ≤ a.val) (hb : 4 ≤ b.val) :
    forwardRankCompress hn a ha < forwardRankCompress hn b hb ↔ a < b := by
  change a.val - 4 < b.val - 4 ↔ a.val < b.val
  omega

/-- Rank compression preserves weak order on surviving ranks. -/
private theorem forwardRankCompress_le_iff
    {n : ℕ} (hn : 7 ≤ n)
    {a b : Fin (n + n)} (ha : 4 ≤ a.val) (hb : 4 ≤ b.val) :
    forwardRankCompress hn a ha ≤ forwardRankCompress hn b hb ↔ a ≤ b := by
  change a.val - 4 ≤ b.val - 4 ↔ a.val ≤ b.val
  omega

private theorem four_le_min_val
    {m : ℕ} {a b : Fin m}
    (ha : 4 ≤ a.val) (hb : 4 ≤ b.val) :
    4 ≤ (min a b).val := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]
    exact ha
  · rw [min_eq_right h]
    exact hb

private theorem four_le_max_val
    {m : ℕ} {a b : Fin m}
    (ha : 4 ≤ a.val) (hb : 4 ≤ b.val) :
    4 ≤ (max a b).val := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]
    exact hb
  · rw [max_eq_left h]
    exact ha

/-- Deleting the first four ranks and subtracting four preserves
interleaving of every pair of surviving endpoint pairs. -/
private theorem endpointCross_forwardRankCompress_iff
    {n : ℕ} (hn : 7 ≤ n)
    (a b c d : Fin (n + n))
    (ha : 4 ≤ a.val) (hb : 4 ≤ b.val)
    (hc : 4 ≤ c.val) (hd : 4 ≤ d.val) :
    endpointCross
        (forwardRankCompress hn a ha)
        (forwardRankCompress hn b hb)
        (forwardRankCompress hn c hc)
        (forwardRankCompress hn d hd) ↔
      endpointCross a b c d := by
  let P : Fin (n + n) → Prop := fun x => 4 ≤ x.val
  let f : (x : Fin (n + n)) → P x → Fin ((n - 2) + (n - 2)) :=
    fun x hx => forwardRankCompress hn x hx
  have hminP : ∀ x y, P x → P y → P (min x y) :=
    fun x y hx hy => four_le_min_val hx hy
  have hmaxP : ∀ x y, P x → P y → P (max x y) :=
    fun x y hx hy => four_le_max_val hx hy
  have hle : ∀ x y (hx : P x) (hy : P y),
      f x hx ≤ f y hy ↔ x ≤ y := by
    intro x y hx hy
    exact forwardRankCompress_le_iff hn hx hy
  have hmin : ∀ x y (hx : P x) (hy : P y),
      f (min x y) (hminP x y hx hy) = min (f x hx) (f y hy) := by
    intro x y hx hy
    exact map_min_of_orderPreservingOn P f hminP hle x y hx hy
  have hmax : ∀ x y (hx : P x) (hy : P y),
      f (max x y) (hmaxP x y hx hy) = max (f x hx) (f y hy) := by
    intro x y hx hy
    exact map_max_of_orderPreservingOn P f hmaxP hle x y hx hy
  have hlt : ∀ x y (hx : P x) (hy : P y),
      (f x hx < f y hy ↔ x < y) := by
    intro x y hx hy
    exact forwardRankCompress_lt_iff hn hx hy
  simpa [P, f] using
    endpointCross_map_iff P f hminP hmaxP hmin hmax hlt
      a b c d ha hb hc hd

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-! ## Exact forward reduced chord data -/

private theorem finRotate_eq_iff_val_succ_of_pos_target
    {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {a b : Fin m} (hb : 0 < b.val) :
    finRotate m a = b ↔ a.val + 1 = b.val := by
  constructor
  · intro h
    have hv := congrArg (fun z : Fin m => z.val) h
    rw [finRotate_apply] at hv
    simp only [Fin.val_add, Fin.val_one'] at hv
    have h1 : 1 < m := by omega
    rw [Nat.mod_eq_of_lt h1] at hv
    by_cases ha : a.val + 1 < m
    · rw [Nat.mod_eq_of_lt ha] at hv
      exact hv
    · have he : a.val + 1 = m := by omega
      rw [he, Nat.mod_self] at hv
      omega
  · exact finRotate_eq_of_val_succ hm

private theorem finRotate_eq_zero_iff_val_last
    {m : ℕ} [NeZero m] (hm : 2 ≤ m) (a : Fin m) :
    finRotate m a = (⟨0, by omega⟩ : Fin m) ↔ a.val + 1 = m := by
  constructor
  · intro h
    have hv := congrArg (fun z : Fin m => z.val) h
    rw [finRotate_apply] at hv
    simp only [Fin.val_add, Fin.val_one'] at hv
    have h1 : 1 < m := by omega
    rw [Nat.mod_eq_of_lt h1] at hv
    by_cases ha : a.val + 1 < m
    · rw [Nat.mod_eq_of_lt ha] at hv
      omega
    · omega
  · intro h
    apply Fin.ext
    rw [finRotate_apply]
    simp only [Fin.val_add, Fin.val_one']
    rw [Nat.mod_eq_of_lt (by omega : 1 < m), h, Nat.mod_self]


private theorem forwardOldChordIndex_rotate_iff
    {n : ℕ} [NeZero n] [NeZero (n - 2)]
    (hn : 7 ≤ n) (i : Fin n)
    (a b : Fin (n - 2)) (hb : 0 < b.val) :
    finRotate n (forwardOldChordIndex hn i a) =
        forwardOldChordIndex hn i b ↔
      finRotate (n - 2) a = b := by
  let qa : Fin n := ⟨a.val + 1, by have := a.isLt; omega⟩
  let qb : Fin n := ⟨b.val + 1, by have := b.isLt; omega⟩
  have hqb : 0 < qb.val := by
    change 0 < b.val + 1
    omega
  constructor
  · intro h
    change finRotate n (i + qa) = i + qb at h
    rw [finRotate_apply, add_assoc] at h
    have hq : qa + 1 = qb := add_left_cancel h
    have hqr : finRotate n qa = qb := by
      simpa only [finRotate_apply] using hq
    have hv :=
      (finRotate_eq_iff_val_succ_of_pos_target
        (m := n) (by omega) hqb).1 hqr
    change a.val + 1 + 1 = b.val + 1 at hv
    apply finRotate_eq_of_val_succ (by omega : 2 ≤ n - 2)
    omega
  · intro h
    have hab :=
      (finRotate_eq_iff_val_succ_of_pos_target
        (m := n - 2) (by omega) hb).1 h
    have hqr : finRotate n qa = qb := by
      apply finRotate_eq_of_val_succ (by omega : 2 ≤ n)
      change a.val + 1 + 1 = b.val + 1
      omega
    change finRotate n (i + qa) = i + qb
    rw [finRotate_apply, add_assoc]
    have hq : qa + 1 = qb := by
      simpa only [finRotate_apply] using hqr
    rw [hq]

private theorem forwardOldChordIndex_rotate_pred_iff
    {n : ℕ} [NeZero n] [NeZero (n - 2)]
    (hn : 7 ≤ n) (i : Fin n) (k : Fin (n - 2)) :
    finRotate n (forwardOldChordIndex hn i k) =
        (finRotate n).symm i ↔
      finRotate (n - 2) k =
        (⟨0, by omega⟩ : Fin (n - 2)) := by
  let q : Fin n := ⟨k.val + 1, by have := k.isLt; omega⟩
  let last : Fin n := ⟨n - 1, by omega⟩
  have hlast : 0 < last.val := by
    change 0 < n - 1
    omega
  rw [finRotate_symm_eq_add_last hn i]
  change finRotate n (i + q) = i + last ↔ _
  constructor
  · intro h
    rw [finRotate_apply, add_assoc] at h
    have hq : q + 1 = last := add_left_cancel h
    have hqr : finRotate n q = last := by
      simpa only [finRotate_apply] using hq
    have hv :=
      (finRotate_eq_iff_val_succ_of_pos_target
        (m := n) (by omega) hlast).1 hqr
    change k.val + 1 + 1 = n - 1 at hv
    apply (finRotate_eq_zero_iff_val_last
      (m := n - 2) (by omega) k).2
    omega
  · intro h
    have hk :=
      (finRotate_eq_zero_iff_val_last
        (m := n - 2) (by omega) k).1 h
    have hqr : finRotate n q = last := by
      apply (finRotate_eq_iff_val_succ_of_pos_target
        (m := n) (by omega) hlast).2
      change k.val + 1 + 1 = n - 1
      omega
    rw [finRotate_apply, add_assoc]
    have hq : q + 1 = last := by
      simpa only [finRotate_apply] using hqr
    rw [hq]

private theorem forwardRankCompress_inj
    {n : ℕ} (hn : 7 ≤ n)
    {a b : Fin (n + n)}
    (ha : 4 ≤ a.val) (hb : 4 ≤ b.val)
    (h : forwardRankCompress hn a ha =
      forwardRankCompress hn b hb) : a = b := by
  calc
    a = forwardRankEmbed hn (forwardRankCompress hn a ha) :=
      (forwardRankEmbed_compress hn a ha).symm
    _ = forwardRankEmbed hn (forwardRankCompress hn b hb) :=
      congrArg (forwardRankEmbed hn) h
    _ = b := forwardRankEmbed_compress hn b hb

/-- Forward smoothing gives a genuine exact `C_(n-2)` chord diagram. -/
private theorem exists_forwardReducedChordData
    {n : ℕ} [NeZero n] [NeZero (n + n)] [NeZero (n - 2)]
    (hn : 7 ≤ n)
    (ru rv : Fin n → Fin (n + n))
    (hru : Function.Injective ru)
    (hrv : Function.Injective rv)
    (hruv : ∀ a b, ru a ≠ rv b)
    (hcross : ∀ a b, a ≠ b →
      (endpointCross (ru a) (rv a) (ru b) (rv b) ↔
        finRotate n a = b ∨ finRotate n b = a))
    {i : Fin n} {t : Fin (n + n)}
    (ht : t.val = 3)
    (hsucc :
      min (ru (finRotate n i)) (rv (finRotate n i)) < t ∧
      t < max (ru (finRotate n i)) (rv (finRotate n i)))
    (hpred :
      min (ru ((finRotate n).symm i))
          (rv ((finRotate n).symm i)) < t ∧
      t < max (ru ((finRotate n).symm i))
          (rv ((finRotate n).symm i)))
    (hright : ∀ j,
      j ≠ i → j ≠ finRotate n i → j ≠ (finRotate n).symm i →
        t < min (ru j) (rv j))
    (hmerge : ∀ j,
      j ≠ i → j ≠ finRotate n i → j ≠ (finRotate n).symm i →
        (endpointCross
            (max (ru (finRotate n i)) (rv (finRotate n i)))
            (max (ru ((finRotate n).symm i))
              (rv ((finRotate n).symm i)))
            (ru j) (rv j) ↔
          finRotate n (finRotate n i) = j ∨
            finRotate n j = (finRotate n).symm i)) :
    ∃ ru' rv' : Fin (n - 2) → Fin ((n - 2) + (n - 2)),
      Function.Injective ru' ∧
      Function.Injective rv' ∧
      (∀ a b, ru' a ≠ rv' b) ∧
      ∀ a b, a ≠ b →
        (endpointCross (ru' a) (rv' a) (ru' b) (rv' b) ↔
          finRotate (n - 2) a = b ∨
            finRotate (n - 2) b = a) := by
  let z : Fin (n - 2) := ⟨0, by omega⟩
  let s : Fin n := finRotate n i
  let p : Fin n := (finRotate n).symm i
  let hs : Fin (n + n) := max (ru s) (rv s)
  let hp : Fin (n + n) := max (ru p) (rv p)
  obtain ⟨_, _, hsp0⟩ :=
    finRotate_two_neighbours (by omega : 4 ≤ n) i
  have hsp : s ≠ p := by
    simpa [s, p] using hsp0
  have hhs4 : 4 ≤ hs.val := by
    have h := hsucc.2
    change t.val < hs.val at h
    omega
  have hhp4 : 4 ≤ hp.val := by
    have h := hpred.2
    change t.val < hp.val at h
    omega
  have hsurv (k : Fin (n - 2)) (hk : 0 < k.val) :
      4 ≤ (ru (forwardOldChordIndex hn i k)).val ∧
      4 ≤ (rv (forwardOldChordIndex hn i k)).val := by
    have hd := forwardOldChordIndex_avoids_deleted hn i k hk
    have hj := hright _ hd.1 hd.2.1 hd.2.2
    have hu : t < ru (forwardOldChordIndex hn i k) :=
      lt_of_lt_of_le hj (min_le_left _ _)
    have hv : t < rv (forwardOldChordIndex hn i k) :=
      lt_of_lt_of_le hj (min_le_right _ _)
    change t.val < (ru (forwardOldChordIndex hn i k)).val at hu
    change t.val < (rv (forwardOldChordIndex hn i k)).val at hv
    constructor <;> omega
  have hpos (k : Fin (n - 2)) (hk : k ≠ z) : 0 < k.val := by
    by_contra h
    apply hk
    apply Fin.ext
    change k.val = z.val
    dsimp [z]
    omega
  let oldL : Fin (n - 2) → Fin (n + n) := fun k =>
    if k = z then hs else ru (forwardOldChordIndex hn i k)
  let oldR : Fin (n - 2) → Fin (n + n) := fun k =>
    if k = z then hp else rv (forwardOldChordIndex hn i k)
  have hL4 (k : Fin (n - 2)) : 4 ≤ (oldL k).val := by
    by_cases hk : k = z
    · subst k
      simpa [oldL] using hhs4
    · have h := (hsurv k (hpos k hk)).1
      simpa [oldL, hk] using h
  have hR4 (k : Fin (n - 2)) : 4 ≤ (oldR k).val := by
    by_cases hk : k = z
    · subst k
      simpa [oldR] using hhp4
    · have h := (hsurv k (hpos k hk)).2
      simpa [oldR, hk] using h
  have hLinj : Function.Injective oldL := by
    intro a b h
    by_cases ha : a = z
    · subst a
      by_cases hb : b = z
      · exact hb.symm
      · have hd :=
          forwardOldChordIndex_avoids_deleted hn i b (hpos b hb)
        have hsj : s ≠ forwardOldChordIndex hn i b := by
          simpa [s] using hd.2.1.symm
        have hne :=
          (ordered_pair_max_ne_endpoints_of_ne
            ru rv hru hrv hruv hsj).1
        apply (hne ?_).elim
        simpa [oldL, hb, hs] using h
    · by_cases hb : b = z
      · subst b
        have hd :=
          forwardOldChordIndex_avoids_deleted hn i a (hpos a ha)
        have hsj : s ≠ forwardOldChordIndex hn i a := by
          simpa [s] using hd.2.1.symm
        have hne :=
          (ordered_pair_max_ne_endpoints_of_ne
            ru rv hru hrv hruv hsj).1
        apply (hne ?_).elim
        simpa [oldL, ha, hs] using h.symm
      · have he :
          ru (forwardOldChordIndex hn i a) =
            ru (forwardOldChordIndex hn i b) := by
          simpa [oldL, ha, hb] using h
        exact forwardOldChordIndex_injective hn i (hru he)
  have hRinj : Function.Injective oldR := by
    intro a b h
    by_cases ha : a = z
    · subst a
      by_cases hb : b = z
      · exact hb.symm
      · have hd :=
          forwardOldChordIndex_avoids_deleted hn i b (hpos b hb)
        have hpj : p ≠ forwardOldChordIndex hn i b := by
          simpa [p] using hd.2.2.symm
        have hne :=
          (ordered_pair_max_ne_endpoints_of_ne
            ru rv hru hrv hruv hpj).2
        apply (hne ?_).elim
        simpa [oldR, hb, hp] using h
    · by_cases hb : b = z
      · subst b
        have hd :=
          forwardOldChordIndex_avoids_deleted hn i a (hpos a ha)
        have hpj : p ≠ forwardOldChordIndex hn i a := by
          simpa [p] using hd.2.2.symm
        have hne :=
          (ordered_pair_max_ne_endpoints_of_ne
            ru rv hru hrv hruv hpj).2
        apply (hne ?_).elim
        simpa [oldR, ha, hp] using h.symm
      · have he :
          rv (forwardOldChordIndex hn i a) =
            rv (forwardOldChordIndex hn i b) := by
          simpa [oldR, ha, hb] using h
        exact forwardOldChordIndex_injective hn i (hrv he)
  have hLR (a b : Fin (n - 2)) : oldL a ≠ oldR b := by
    by_cases ha : a = z
    · subst a
      by_cases hb : b = z
      · subst b
        have hne :=
          ordered_pair_max_ne_max_of_ne
            ru rv hru hrv hruv hsp
        simpa [oldL, oldR, hs, hp] using hne
      · have hd :=
          forwardOldChordIndex_avoids_deleted hn i b (hpos b hb)
        have hsj : s ≠ forwardOldChordIndex hn i b := by
          simpa [s] using hd.2.1.symm
        have hne :=
          (ordered_pair_max_ne_endpoints_of_ne
            ru rv hru hrv hruv hsj).2
        simpa [oldL, oldR, hb, hs] using hne
    · by_cases hb : b = z
      · subst b
        have hd :=
          forwardOldChordIndex_avoids_deleted hn i a (hpos a ha)
        have hpj : p ≠ forwardOldChordIndex hn i a := by
          simpa [p] using hd.2.2.symm
        have hne :=
          (ordered_pair_max_ne_endpoints_of_ne
            ru rv hru hrv hruv hpj).1
        intro h
        apply hne
        simpa [oldL, oldR, ha, hp] using h.symm
      · simpa [oldL, oldR, ha, hb] using
          hruv (forwardOldChordIndex hn i a)
            (forwardOldChordIndex hn i b)
  let ru' : Fin (n - 2) → Fin ((n - 2) + (n - 2)) := fun k =>
    forwardRankCompress hn (oldL k) (hL4 k)
  let rv' : Fin (n - 2) → Fin ((n - 2) + (n - 2)) := fun k =>
    forwardRankCompress hn (oldR k) (hR4 k)
  have hru' : Function.Injective ru' := by
    intro a b h
    apply hLinj
    exact forwardRankCompress_inj hn (hL4 a) (hL4 b)
      (by simpa [ru'] using h)
  have hrv' : Function.Injective rv' := by
    intro a b h
    apply hRinj
    exact forwardRankCompress_inj hn (hR4 a) (hR4 b)
      (by simpa [rv'] using h)
  have hruv' (a b : Fin (n - 2)) : ru' a ≠ rv' b := by
    intro h
    apply hLR a b
    exact forwardRankCompress_inj hn (hL4 a) (hR4 b)
      (by simpa [ru', rv'] using h)
  have hq0 : forwardOldChordIndex hn i z = s := by
    simpa [z, s] using forwardOldChordIndex_zero hn i
  have hzeroCross (k : Fin (n - 2)) (hk : k ≠ z) :
      endpointCross hs hp
          (ru (forwardOldChordIndex hn i k))
          (rv (forwardOldChordIndex hn i k)) ↔
        finRotate (n - 2) z = k ∨
          finRotate (n - 2) k = z := by
    have hkpos := hpos k hk
    have hd := forwardOldChordIndex_avoids_deleted hn i k hkpos
    have hm := hmerge _ hd.1 hd.2.1 hd.2.2
    have h1 :
        finRotate n s = forwardOldChordIndex hn i k ↔
          finRotate (n - 2) z = k := by
      simpa only [hq0] using
        (forwardOldChordIndex_rotate_iff hn i z k hkpos)
    have h2 :
        finRotate n (forwardOldChordIndex hn i k) = p ↔
          finRotate (n - 2) k = z := by
      simpa only [p] using
        (forwardOldChordIndex_rotate_pred_iff hn i k)
    constructor
    · intro h
      rcases hm.mp h with h | h
      · exact Or.inl (h1.mp (by simpa [s] using h))
      · exact Or.inr (h2.mp (by simpa [p] using h))
    · rintro (h | h)
      · exact hm.mpr
          (Or.inl (by simpa [s] using h1.mpr h))
      · exact hm.mpr
          (Or.inr (by simpa [p] using h2.mpr h))
  have hcrossOld :
      ∀ a b : Fin (n - 2), a ≠ b →
        (endpointCross
            (oldL a) (oldR a) (oldL b) (oldR b) ↔
          finRotate (n - 2) a = b ∨
            finRotate (n - 2) b = a) := by
    intro a b hab
    by_cases ha : a = z
    · subst a
      have hb : b ≠ z := by
        intro h
        exact hab h.symm
      simpa [oldL, oldR, hb] using hzeroCross b hb
    · by_cases hb : b = z
      · subst b
        have hz := hzeroCross a ha
        calc
          endpointCross
              (oldL a) (oldR a) (oldL z) (oldR z) ↔
              endpointCross hs hp
                (ru (forwardOldChordIndex hn i a))
                (rv (forwardOldChordIndex hn i a)) := by
            simpa [oldL, oldR, ha] using
              (endpointCross_comm
                (ru (forwardOldChordIndex hn i a))
                (rv (forwardOldChordIndex hn i a))
                hs hp)
          _ ↔ finRotate (n - 2) z = a ∨
                finRotate (n - 2) a = z := hz
          _ ↔ finRotate (n - 2) a = z ∨
                finRotate (n - 2) z = a := or_comm
      · have hne :
          forwardOldChordIndex hn i a ≠
            forwardOldChordIndex hn i b := by
          intro h
          exact hab (forwardOldChordIndex_injective hn i h)
        have hc := hcross _ _ hne
        have h1 :=
          forwardOldChordIndex_rotate_iff
            hn i a b (hpos b hb)
        have h2 :=
          forwardOldChordIndex_rotate_iff
            hn i b a (hpos a ha)
        have hold :
            endpointCross
                (ru (forwardOldChordIndex hn i a))
                (rv (forwardOldChordIndex hn i a))
                (ru (forwardOldChordIndex hn i b))
                (rv (forwardOldChordIndex hn i b)) ↔
              finRotate (n - 2) a = b ∨
                finRotate (n - 2) b = a := by
          constructor
          · intro h
            rcases hc.mp h with h | h
            · exact Or.inl (h1.mp h)
            · exact Or.inr (h2.mp h)
          · rintro (h | h)
            · exact hc.mpr (Or.inl (h1.mpr h))
            · exact hc.mpr (Or.inr (h2.mpr h))
        simpa [oldL, oldR, ha, hb] using hold
  have hcross' :
      ∀ a b : Fin (n - 2), a ≠ b →
        (endpointCross
            (ru' a) (rv' a) (ru' b) (rv' b) ↔
          finRotate (n - 2) a = b ∨
            finRotate (n - 2) b = a) := by
    intro a b hab
    have hc :=
      endpointCross_forwardRankCompress_iff hn
        (oldL a) (oldR a) (oldL b) (oldR b)
        (hL4 a) (hR4 a) (hL4 b) (hR4 b)
    simpa only [ru', rv'] using
      hc.trans (hcrossOld a b hab)
  exact ⟨ru', rv', hru', hrv', hruv', hcross'⟩

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-! ## Forward reduction model -/

private def forwardReducedZero {n : ℕ} (hn : 7 ≤ n) : Fin (n - 2) :=
  ⟨0, by omega⟩

private def forwardReducedLastRank {n : ℕ} (hn : 7 ≤ n) :
    Fin ((n - 2) + (n - 2)) :=
  ⟨(n - 2) + (n - 2) - 1, by omega⟩

@[simp] private theorem forwardReducedLastRank_val
    {n : ℕ} (hn : 7 ≤ n) :
    (forwardReducedLastRank hn).val =
      (n - 2) + (n - 2) - 1 := rfl

private theorem forwardReducedLastRank_succ
    {n : ℕ} (hn : 7 ≤ n) :
    (forwardReducedLastRank hn).val + 1 =
      (n - 2) + (n - 2) := by
  simp [forwardReducedLastRank]
  omega

private theorem internal_of_copy
    {W : Type*} {H : SimpleGraph W}
    {a b a' b' z : W} (P : H.Walk a b)
    (ha : a = a') (hb : b = b')
    (hz : z ∈ internalVertexSet (P.copy ha hb)) :
    z ∈ internalVertexSet P := by
  have hs : (P.copy ha hb).support = P.support :=
    Walk.support_copy P ha hb
  refine ⟨?_, ?_, ?_⟩
  · rw [← hs]
    exact hz.1
  · intro h
    exact hz.2.1 (h.trans ha)
  · intro h
    exact hz.2.2 (h.trans hb)

private structure ForwardReductionData
    {n : ℕ} [NeZero n] [NeZero (n + n)] [NeZero (n - 2)]
    [NeZero ((n - 2) + (n - 2))]
    (hn : 7 ≤ n)
    (ru rv : Fin n → Fin (n + n))
    (ru' rv' : Fin (n - 2) → Fin ((n - 2) + (n - 2))) where
  i : Fin n
  t : Fin (n + n)
  zero :
    (ru i = 0 ∧ t = rv i) ∨
      (rv i = 0 ∧ t = ru i)
  succ :
    min (ru (finRotate n i)) (rv (finRotate n i)) < t ∧
      t < max (ru (finRotate n i)) (rv (finRotate n i))
  pred :
    min (ru ((finRotate n).symm i))
        (rv ((finRotate n).symm i)) < t ∧
      t < max (ru ((finRotate n).symm i))
        (rv ((finRotate n).symm i))
  cut : t.val = 3
  zeroL :
    forwardRankEmbed hn (ru' (forwardReducedZero hn)) =
      max (ru (finRotate n i)) (rv (finRotate n i))
  zeroR :
    forwardRankEmbed hn (rv' (forwardReducedZero hn)) =
      max (ru ((finRotate n).symm i))
        (rv ((finRotate n).symm i))
  survL : ∀ k, k ≠ forwardReducedZero hn →
    forwardRankEmbed hn (ru' k) =
      ru (forwardOldChordIndex hn i k)
  survR : ∀ k, k ≠ forwardReducedZero hn →
    forwardRankEmbed hn (rv' k) =
      rv (forwardOldChordIndex hn i k)

private structure OrderedChordReductionModel
    {n : ℕ} [NeZero n] [NeZero (n + n)] [NeZero (n - 2)]
    [NeZero ((n - 2) + (n - 2))]
    (ru rv : Fin n → Fin (n + n))
    (ru' rv' : Fin (n - 2) → Fin ((n - 2) + (n - 2)))
    (rank : Fin ((n - 2) + (n - 2)) → Fin (n + n))
    (internalCondition :
      OrderedChordEdgeKey (orderedChordGraph ru' rv') → Fin (n + n) → Prop)
    (k : OrderedChordEdgeKey (orderedChordGraph ru' rv')) where
  /-- A path in the original ordered-chord graph joining the lifted endpoints. -/
  walk :
    (orderedChordGraph ru rv).Walk
      (rank k.1.1) (rank k.1.2)
  /-- The realizing walk is a simple path. -/
  isPath : walk.IsPath
  /-- Every internal vertex satisfies the reduction-specific localization
  condition attached to this reduced edge. -/
  internal : ∀ {z}, z ∈ internalVertexSet walk →
    internalCondition k z

private abbrev ForwardReductionRealization
    {n : ℕ} [NeZero n] [NeZero (n + n)] [NeZero (n - 2)]
    [NeZero ((n - 2) + (n - 2))]
    (hn : 7 ≤ n)
    (ru rv : Fin n → Fin (n + n))
    (ru' rv' : Fin (n - 2) → Fin ((n - 2) + (n - 2)))
    (_D : ForwardReductionData hn ru rv ru' rv')
    (k : OrderedChordEdgeKey (orderedChordGraph ru' rv')) :=
  OrderedChordReductionModel ru rv ru' rv' (forwardRankEmbed hn)
    (fun e z =>
      (s(e.1.1, e.1.2) =
          orderedChordBoundaryEdge
            (n := n - 2) (forwardReducedLastRank hn) ∧
        (z.val = 0 ∨ z.val = 3)) ∨
      (s(e.1.1, e.1.2) =
          orderedChordChordEdge ru' rv' (forwardReducedZero hn) ∧
        (z.val = 1 ∨ z.val = 2)))
    k

private theorem exists_forwardReductionRealization
    {n : ℕ} [NeZero n] [NeZero (n + n)] [NeZero (n - 2)]
    [NeZero ((n - 2) + (n - 2))]
    (hn : 7 ≤ n)
    (ru rv : Fin n → Fin (n + n))
    (hru : Function.Injective ru)
    (hrv : Function.Injective rv)
    (hruv : ∀ a b, ru a ≠ rv b)
    (ru' rv' : Fin (n - 2) → Fin ((n - 2) + (n - 2)))
    (D : ForwardReductionData hn ru rv ru' rv')
    (k : OrderedChordEdgeKey (orderedChordGraph ru' rv')) :
    Nonempty (ForwardReductionRealization hn ru rv ru' rv' D k) := by
  classical
  let a := k.1.1
  let b := k.1.2
  have hadj := k.2.2
  rcases orderedChordGraph_adj_cases ru' rv' hadj with
      ⟨_, hab | hba⟩ | ⟨_, j, hj | hj⟩
  · rcases forwardRank_boundary_cases hn a with ha | ha
    · let P0 := forwardRankBoundaryWalk hn ru rv a ha
      let he := congrArg (forwardRankEmbed hn) hab
      let P := P0.copy rfl he
      have hP : P.IsPath :=
        (Walk.isPath_copy P0 rfl he).mpr
          (forwardRankBoundaryWalk_isPath hn ru rv a ha)
      exact ⟨{
        walk := P
        isPath := hP
        internal := by
          intro z hz
          have hz0 := internal_of_copy P0 rfl he hz
          rw [forwardRankBoundaryWalk_internal_empty hn ru rv a ha] at hz0
          exact hz0.elim }⟩
    · obtain ⟨W, hW, hloc, _⟩ :=
        exists_forwardClosingBoundaryWalk
          hn ru rv D.i D.t D.zero D.cut a ha
      let he := congrArg (forwardRankEmbed hn) hab
      let P := W.copy rfl he
      have hal : a = forwardReducedLastRank hn := by
        apply Fin.ext
        rw [forwardReducedLastRank_val]
        omega
      have hedge :
          s(a, b) =
            orderedChordBoundaryEdge
              (n := n - 2) (forwardReducedLastRank hn) := by
        change s(a, b) =
          s(forwardReducedLastRank hn,
            finRotate ((n - 2) + (n - 2))
              (forwardReducedLastRank hn))
        rw [← hal, hab]
      have hP : P.IsPath := (Walk.isPath_copy W rfl he).mpr hW
      exact ⟨{
        walk := P
        isPath := hP
        internal := by
          intro z hz
          have hz0 := internal_of_copy W rfl he hz
          exact Or.inl ⟨hedge, hloc hz0⟩ }⟩
  · rcases forwardRank_boundary_cases hn b with hb | hb
    · let P0 := forwardRankBoundaryWalk hn ru rv b hb
      let he := congrArg (forwardRankEmbed hn) hba
      let Q := P0.copy rfl he
      let P := Q.reverse
      have hQ : Q.IsPath :=
        (Walk.isPath_copy P0 rfl he).mpr
          (forwardRankBoundaryWalk_isPath hn ru rv b hb)
      exact ⟨{
        walk := P
        isPath := hQ.reverse
        internal := by
          intro z hz
          change z ∈ internalVertexSet Q.reverse at hz
          rw [internalVertexSet_reverse] at hz
          have hz0 := internal_of_copy P0 rfl he hz
          rw [forwardRankBoundaryWalk_internal_empty hn ru rv b hb] at hz0
          exact hz0.elim }⟩
    · obtain ⟨W, hW, hloc, _⟩ :=
        exists_forwardClosingBoundaryWalk
          hn ru rv D.i D.t D.zero D.cut b hb
      let he := congrArg (forwardRankEmbed hn) hba
      let Q := W.copy rfl he
      let P := Q.reverse
      have hbl : b = forwardReducedLastRank hn := by
        apply Fin.ext
        rw [forwardReducedLastRank_val]
        omega
      have hedge :
          s(a, b) =
            orderedChordBoundaryEdge
              (n := n - 2) (forwardReducedLastRank hn) := by
        change s(a, b) =
          s(forwardReducedLastRank hn,
            finRotate ((n - 2) + (n - 2))
              (forwardReducedLastRank hn))
        calc
          s(a, b) = s(b, a) := Sym2.eq_swap
          _ = s(b, finRotate ((n - 2) + (n - 2)) b) := by rw [hba]
          _ = s(forwardReducedLastRank hn,
              finRotate ((n - 2) + (n - 2))
                (forwardReducedLastRank hn)) := by rw [hbl]
      have hQ : Q.IsPath := (Walk.isPath_copy W rfl he).mpr hW
      exact ⟨{
        walk := P
        isPath := hQ.reverse
        internal := by
          intro z hz
          change z ∈ internalVertexSet Q.reverse at hz
          rw [internalVertexSet_reverse] at hz
          have hz0 := internal_of_copy W rfl he hz
          exact Or.inl ⟨hedge, hloc hz0⟩ }⟩
  · by_cases hj0 : j = forwardReducedZero hn
    · subst j
      obtain ⟨q, r, hq, hr, W, hW, hloc, _⟩ :=
        exists_forwardMergedChordWalk
          hn ru rv hru hrv hruv D.i D.t
          D.zero D.succ D.pred D.cut
      have hqa :
          forwardRankEmbed hn q = forwardRankEmbed hn a :=
        hq.trans <| D.zeroL.symm.trans
          (congrArg (forwardRankEmbed hn) hj.1).symm
      have hrb :
          forwardRankEmbed hn r = forwardRankEmbed hn b :=
        hr.trans <| D.zeroR.symm.trans
          (congrArg (forwardRankEmbed hn) hj.2).symm
      let P := W.copy hqa hrb
      have hedge :
          s(a, b) =
            orderedChordChordEdge ru' rv'
              (forwardReducedZero hn) := by
        change s(a, b) =
          s(ru' (forwardReducedZero hn),
            rv' (forwardReducedZero hn))
        dsimp [a, b]
        rw [hj.1, hj.2]
      have hP : P.IsPath := (Walk.isPath_copy W hqa hrb).mpr hW
      exact ⟨{
        walk := P
        isPath := hP
        internal := by
          intro z hz
          have hz0 := internal_of_copy W hqa hrb hz
          exact Or.inr ⟨hedge, hloc hz0⟩ }⟩
    · let j0 := forwardOldChordIndex hn D.i j
      let P0 := orderedChordChordWalk ru rv hruv j0
      have hqa :
          ru j0 = forwardRankEmbed hn a :=
        (D.survL j hj0).symm.trans
          (congrArg (forwardRankEmbed hn) hj.1).symm
      have hrb :
          rv j0 = forwardRankEmbed hn b :=
        (D.survR j hj0).symm.trans
          (congrArg (forwardRankEmbed hn) hj.2).symm
      let P := P0.copy hqa hrb
      have hP : P.IsPath :=
        (Walk.isPath_copy P0 hqa hrb).mpr
          (orderedChordChordWalk_isPath ru rv hruv j0)
      exact ⟨{
        walk := P
        isPath := hP
        internal := by
          intro z hz
          have hz0 := internal_of_copy P0 hqa hrb hz
          rw [orderedChordChordWalk_internal_empty ru rv hruv j0] at hz0
          exact hz0.elim }⟩
  · by_cases hj0 : j = forwardReducedZero hn
    · subst j
      obtain ⟨q, r, hq, hr, W, hW, hloc, _⟩ :=
        exists_forwardMergedChordWalk
          hn ru rv hru hrv hruv D.i D.t
          D.zero D.succ D.pred D.cut
      have hqb :
          forwardRankEmbed hn q = forwardRankEmbed hn b :=
        hq.trans <| D.zeroL.symm.trans
          (congrArg (forwardRankEmbed hn) hj.2).symm
      have hra :
          forwardRankEmbed hn r = forwardRankEmbed hn a :=
        hr.trans <| D.zeroR.symm.trans
          (congrArg (forwardRankEmbed hn) hj.1).symm
      let Q := W.copy hqb hra
      let P := Q.reverse
      have hedge :
          s(a, b) =
            orderedChordChordEdge ru' rv'
              (forwardReducedZero hn) := by
        change s(a, b) =
          s(ru' (forwardReducedZero hn),
            rv' (forwardReducedZero hn))
        dsimp [a, b]
        rw [hj.1, hj.2]
        exact Sym2.eq_swap
      have hQ : Q.IsPath := (Walk.isPath_copy W hqb hra).mpr hW
      exact ⟨{
        walk := P
        isPath := hQ.reverse
        internal := by
          intro z hz
          change z ∈ internalVertexSet Q.reverse at hz
          rw [internalVertexSet_reverse] at hz
          have hz0 := internal_of_copy W hqb hra hz
          exact Or.inr ⟨hedge, hloc hz0⟩ }⟩
    · let j0 := forwardOldChordIndex hn D.i j
      let P0 := orderedChordChordWalk ru rv hruv j0
      have hqb :
          ru j0 = forwardRankEmbed hn b :=
        (D.survL j hj0).symm.trans
          (congrArg (forwardRankEmbed hn) hj.2).symm
      have hra :
          rv j0 = forwardRankEmbed hn a :=
        (D.survR j hj0).symm.trans
          (congrArg (forwardRankEmbed hn) hj.1).symm
      let Q := P0.copy hqb hra
      let P := Q.reverse
      have hQ : Q.IsPath :=
        (Walk.isPath_copy P0 hqb hra).mpr
          (orderedChordChordWalk_isPath ru rv hruv j0)
      exact ⟨{
        walk := P
        isPath := hQ.reverse
        internal := by
          intro z hz
          change z ∈ internalVertexSet Q.reverse at hz
          rw [internalVertexSet_reverse] at hz
          have hz0 := internal_of_copy P0 hqb hra hz
          rw [orderedChordChordWalk_internal_empty ru rv hruv j0] at hz0
          exact hz0.elim }⟩

private noncomputable def forwardReductionRealization
    {n : ℕ} [NeZero n] [NeZero (n + n)] [NeZero (n - 2)]
    [NeZero ((n - 2) + (n - 2))]
    (hn : 7 ≤ n)
    (ru rv : Fin n → Fin (n + n))
    (hru : Function.Injective ru)
    (hrv : Function.Injective rv)
    (hruv : ∀ a b, ru a ≠ rv b)
    (ru' rv' : Fin (n - 2) → Fin ((n - 2) + (n - 2)))
    (D : ForwardReductionData hn ru rv ru' rv')
    (k : OrderedChordEdgeKey (orderedChordGraph ru' rv')) :
    ForwardReductionRealization hn ru rv ru' rv' D k :=
  Classical.choice
    (exists_forwardReductionRealization
      hn ru rv hru hrv hruv ru' rv' D k)

private noncomputable def forwardReductionModelPath
    {n : ℕ} [NeZero n] [NeZero (n + n)] [NeZero (n - 2)]
    [NeZero ((n - 2) + (n - 2))]
    (hn : 7 ≤ n)
    (ru rv : Fin n → Fin (n + n))
    (hru : Function.Injective ru)
    (hrv : Function.Injective rv)
    (hruv : ∀ a b, ru a ≠ rv b)
    (ru' rv' : Fin (n - 2) → Fin ((n - 2) + (n - 2)))
    (D : ForwardReductionData hn ru rv ru' rv')
    (d : (orderedChordGraph ru' rv').Dart) :
    (orderedChordGraph ru rv).Walk
      (forwardRankEmbed hn d.fst)
      (forwardRankEmbed hn d.snd) :=
  orderedChordDartPath (forwardRankEmbed hn) d
    (fun {a b} hab hadj =>
      (forwardReductionRealization
        hn ru rv hru hrv hruv ru' rv' D
        ⟨(a, b), ⟨hab, hadj⟩⟩).walk)

private theorem forwardReductionModelPath_eq_of_lt
    {n : ℕ} [NeZero n] [NeZero (n + n)] [NeZero (n - 2)]
    [NeZero ((n - 2) + (n - 2))]
    (hn : 7 ≤ n)
    (ru rv : Fin n → Fin (n + n))
    (hru : Function.Injective ru)
    (hrv : Function.Injective rv)
    (hruv : ∀ a b, ru a ≠ rv b)
    (ru' rv' : Fin (n - 2) → Fin ((n - 2) + (n - 2)))
    (D : ForwardReductionData hn ru rv ru' rv')
    (d : (orderedChordGraph ru' rv').Dart)
    (h : d.fst < d.snd) :
    forwardReductionModelPath
        hn ru rv hru hrv hruv ru' rv' D d =
      (forwardReductionRealization
        hn ru rv hru hrv hruv ru' rv' D
          ⟨(d.fst, d.snd), ⟨h, d.adj⟩⟩).walk := by
  unfold forwardReductionModelPath
  exact orderedChordDartPath_eq_of_lt
    (forwardRankEmbed hn) d
    (fun {a b} hab hadj =>
      (forwardReductionRealization
        hn ru rv hru hrv hruv ru' rv' D
        ⟨(a, b), ⟨hab, hadj⟩⟩).walk)
    h

private theorem forwardReductionModelPath_eq_of_not_lt
    {n : ℕ} [NeZero n] [NeZero (n + n)] [NeZero (n - 2)]
    [NeZero ((n - 2) + (n - 2))]
    (hn : 7 ≤ n)
    (ru rv : Fin n → Fin (n + n))
    (hru : Function.Injective ru)
    (hrv : Function.Injective rv)
    (hruv : ∀ a b, ru a ≠ rv b)
    (ru' rv' : Fin (n - 2) → Fin ((n - 2) + (n - 2)))
    (D : ForwardReductionData hn ru rv ru' rv')
    (d : (orderedChordGraph ru' rv').Dart)
    (h : ¬ d.fst < d.snd) :
    forwardReductionModelPath
        hn ru rv hru hrv hruv ru' rv' D d =
      (forwardReductionRealization
        hn ru rv hru hrv hruv ru' rv' D
          ⟨(d.snd, d.fst),
            ⟨lt_of_le_of_ne (le_of_not_gt h)
              d.fst_ne_snd.symm, d.adj.symm⟩⟩).walk.reverse := by
  unfold forwardReductionModelPath
  exact orderedChordDartPath_eq_of_not_lt
    (forwardRankEmbed hn) d
    (fun {a b} hab hadj =>
      (forwardReductionRealization
        hn ru rv hru hrv hruv ru' rv' D
        ⟨(a, b), ⟨hab, hadj⟩⟩).walk)
    h

private theorem forwardReductionModelPath_isPath
    {n : ℕ} [NeZero n] [NeZero (n + n)] [NeZero (n - 2)]
    [NeZero ((n - 2) + (n - 2))]
    (hn : 7 ≤ n)
    (ru rv : Fin n → Fin (n + n))
    (hru : Function.Injective ru)
    (hrv : Function.Injective rv)
    (hruv : ∀ a b, ru a ≠ rv b)
    (ru' rv' : Fin (n - 2) → Fin ((n - 2) + (n - 2)))
    (D : ForwardReductionData hn ru rv ru' rv')
    (d : (orderedChordGraph ru' rv').Dart) :
    (forwardReductionModelPath
      hn ru rv hru hrv hruv ru' rv' D d).IsPath := by
  classical
  by_cases h : d.fst < d.snd
  · rw [forwardReductionModelPath_eq_of_lt
      hn ru rv hru hrv hruv ru' rv' D d h]
    exact (forwardReductionRealization
      hn ru rv hru hrv hruv ru' rv' D
        ⟨(d.fst, d.snd), ⟨h, d.adj⟩⟩).isPath
  · rw [forwardReductionModelPath_eq_of_not_lt
      hn ru rv hru hrv hruv ru' rv' D d h]
    exact (forwardReductionRealization
      hn ru rv hru hrv hruv ru' rv' D
        ⟨(d.snd, d.fst),
          ⟨lt_of_le_of_ne (le_of_not_gt h)
            d.fst_ne_snd.symm, d.adj.symm⟩⟩).isPath.reverse

private theorem forwardReductionModelPath_reverse
    {n : ℕ} [NeZero n] [NeZero (n + n)] [NeZero (n - 2)]
    [NeZero ((n - 2) + (n - 2))]
    (hn : 7 ≤ n)
    (ru rv : Fin n → Fin (n + n))
    (hru : Function.Injective ru)
    (hrv : Function.Injective rv)
    (hruv : ∀ a b, ru a ≠ rv b)
    (ru' rv' : Fin (n - 2) → Fin ((n - 2) + (n - 2)))
    (D : ForwardReductionData hn ru rv ru' rv')
    (d : (orderedChordGraph ru' rv').Dart) :
    forwardReductionModelPath
        hn ru rv hru hrv hruv ru' rv' D d.symm =
      (forwardReductionModelPath
        hn ru rv hru hrv hruv ru' rv' D d).reverse := by
  classical
  by_cases h : d.fst < d.snd
  · have hs : ¬ d.symm.fst < d.symm.snd := by
      change ¬ d.snd < d.fst
      exact not_lt_of_ge h.le
    rw [forwardReductionModelPath_eq_of_not_lt
      hn ru rv hru hrv hruv ru' rv' D d.symm hs]
    rw [forwardReductionModelPath_eq_of_lt
      hn ru rv hru hrv hruv ru' rv' D d h]
    rfl
  · have hg : d.snd < d.fst :=
      lt_of_le_of_ne (le_of_not_gt h) d.fst_ne_snd.symm
    have hs : d.symm.fst < d.symm.snd := hg
    rw [forwardReductionModelPath_eq_of_lt
      hn ru rv hru hrv hruv ru' rv' D d.symm hs]
    rw [forwardReductionModelPath_eq_of_not_lt
      hn ru rv hru hrv hruv ru' rv' D d h]
    exact (Walk.reverse_reverse
      (forwardReductionRealization
        hn ru rv hru hrv hruv ru' rv' D
          ⟨(d.snd, d.fst), ⟨hg, d.adj.symm⟩⟩).walk).symm

private theorem forwardReductionModelPath_internal
    {n : ℕ} [NeZero n] [NeZero (n + n)] [NeZero (n - 2)]
    [NeZero ((n - 2) + (n - 2))]
    (hn : 7 ≤ n)
    (ru rv : Fin n → Fin (n + n))
    (hru : Function.Injective ru)
    (hrv : Function.Injective rv)
    (hruv : ∀ a b, ru a ≠ rv b)
    (ru' rv' : Fin (n - 2) → Fin ((n - 2) + (n - 2)))
    (D : ForwardReductionData hn ru rv ru' rv')
    (d : (orderedChordGraph ru' rv').Dart) {z : Fin (n + n)}
    (hz : z ∈ internalVertexSet
      (forwardReductionModelPath
        hn ru rv hru hrv hruv ru' rv' D d)) :
    (d.edge =
        orderedChordBoundaryEdge
          (n := n - 2) (forwardReducedLastRank hn) ∧
      (z.val = 0 ∨ z.val = 3)) ∨
    (d.edge =
        orderedChordChordEdge ru' rv' (forwardReducedZero hn) ∧
      (z.val = 1 ∨ z.val = 2)) := by
  classical
  by_cases h : d.fst < d.snd
  · let R :=
      forwardReductionRealization
        hn ru rv hru hrv hruv ru' rv' D
          ⟨(d.fst, d.snd), ⟨h, d.adj⟩⟩
    have hzR : z ∈ internalVertexSet R.walk := by
      rw [forwardReductionModelPath_eq_of_lt
        hn ru rv hru hrv hruv ru' rv' D d h] at hz
      exact hz
    rcases R.internal hzR with ⟨he, hv⟩ | ⟨he, hv⟩
    · exact Or.inl ⟨he, hv⟩
    · exact Or.inr ⟨he, hv⟩
  · have hg : d.snd < d.fst :=
      lt_of_le_of_ne (le_of_not_gt h) d.fst_ne_snd.symm
    let R :=
      forwardReductionRealization
        hn ru rv hru hrv hruv ru' rv' D
          ⟨(d.snd, d.fst), ⟨hg, d.adj.symm⟩⟩
    have hzR : z ∈ internalVertexSet R.walk := by
      have hz' : z ∈ internalVertexSet R.walk.reverse := by
        rw [forwardReductionModelPath_eq_of_not_lt
          hn ru rv hru hrv hruv ru' rv' D d h] at hz
        exact hz
      rwa [internalVertexSet_reverse] at hz'
    rcases R.internal hzR with ⟨he, hv⟩ | ⟨he, hv⟩
    · refine Or.inl ⟨?_, hv⟩
      calc
        d.edge = s(d.fst, d.snd) := rfl
        _ = s(d.snd, d.fst) := Sym2.eq_swap
        _ = orderedChordBoundaryEdge
              (n := n - 2) (forwardReducedLastRank hn) := he
    · refine Or.inr ⟨?_, hv⟩
      calc
        d.edge = s(d.fst, d.snd) := rfl
        _ = s(d.snd, d.fst) := Sym2.eq_swap
        _ = orderedChordChordEdge
              ru' rv' (forwardReducedZero hn) := he

/-- Forward smoothing realizes the reduced ordered chord graph as a
topological minor of the old ordered chord graph. -/
private theorem forwardReduction_topologicalMinor_of_data
    {n : ℕ} [NeZero n] [NeZero (n + n)] [NeZero (n - 2)]
    [NeZero ((n - 2) + (n - 2))]
    (hn : 7 ≤ n)
    (ru rv : Fin n → Fin (n + n))
    (hru : Function.Injective ru)
    (hrv : Function.Injective rv)
    (hruv : ∀ a b, ru a ≠ rv b)
    (ru' rv' : Fin (n - 2) → Fin ((n - 2) + (n - 2)))
    (D : ForwardReductionData hn ru rv ru' rv') :
    HasTopologicalMinor
      (orderedChordGraph ru rv)
      (orderedChordGraph ru' rv') := by
  classical
  refine ⟨{
    branch := forwardRankEmbed hn
    path := fun d =>
      forwardReductionModelPath
        hn ru rv hru hrv hruv ru' rv' D d
    path_isPath := fun d =>
      forwardReductionModelPath_isPath
        hn ru rv hru hrv hruv ru' rv' D d
    path_reverse := fun d =>
      forwardReductionModelPath_reverse
        hn ru rv hru hrv hruv ru' rv' D d
    branch_avoids_internal := ?_
    internally_disjoint := ?_ }⟩
  · intro d z hz
    rintro ⟨q, rfl⟩
    have h4 := forwardRankEmbed_four_le hn q
    rcases forwardReductionModelPath_internal
        hn ru rv hru hrv hruv ru' rv' D d hz with
      ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> omega
  · intro d e hde
    apply Set.disjoint_left.mpr
    intro z hzd hze
    have hd :=
      forwardReductionModelPath_internal
        hn ru rv hru hrv hruv ru' rv' D d hzd
    have he :=
      forwardReductionModelPath_internal
        hn ru rv hru hrv hruv ru' rv' D e hze
    rcases hd with ⟨hdb, hdv⟩ | ⟨hdc, hdv⟩
    · rcases he with ⟨heb, hev⟩ | ⟨hec, hev⟩
      · exact hde (hdb.trans heb.symm)
      · rcases hdv with h | h <;>
          rcases hev with k | k <;> omega
    · rcases he with ⟨heb, hev⟩ | ⟨hec, hev⟩
      · rcases hdv with h | h <;>
          rcases hev with k | k <;> omega
      · exact hde (hdc.trans hec.symm)

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-! ## Reverse reduction model -/

private def reverseRankEmbed {n : ℕ} (hn : 7 ≤ n) :
    Fin ((n - 2) + (n - 2)) ↪ Fin (n + n) where
  toFun a := ⟨a.val + 1, by have := a.isLt; omega⟩
  inj' := by
    intro a b h
    apply Fin.ext
    have hv := congrArg (fun z : Fin (n + n) => z.val) h
    change a.val + 1 = b.val + 1 at hv
    omega

@[simp] private theorem reverseRankEmbed_val
    {n : ℕ} (hn : 7 ≤ n)
    (a : Fin ((n - 2) + (n - 2))) :
    (reverseRankEmbed hn a).val = a.val + 1 := rfl

private def reverseRankCompress {n : ℕ} (hn : 7 ≤ n)
    (a : Fin (n + n)) (ha : 1 ≤ a.val)
    (ht : a.val + 3 < n + n) :
    Fin ((n - 2) + (n - 2)) :=
  ⟨a.val - 1, by omega⟩

@[simp] private theorem reverseRankCompress_val
    {n : ℕ} (hn : 7 ≤ n) (a : Fin (n + n))
    (ha : 1 ≤ a.val) (ht : a.val + 3 < n + n) :
    (reverseRankCompress hn a ha ht).val = a.val - 1 := rfl

private theorem reverseRankEmbed_compress
    {n : ℕ} (hn : 7 ≤ n) (a : Fin (n + n))
    (ha : 1 ≤ a.val) (ht : a.val + 3 < n + n) :
    reverseRankEmbed hn (reverseRankCompress hn a ha ht) = a := by
  apply Fin.ext
  change (a.val - 1) + 1 = a.val
  omega

private theorem reverseRankCompress_inj
    {n : ℕ} (hn : 7 ≤ n)
    {a b : Fin (n + n)}
    (ha : 1 ≤ a.val) (hb : 1 ≤ b.val)
    (hta : a.val + 3 < n + n) (htb : b.val + 3 < n + n)
    (h : reverseRankCompress hn a ha hta =
      reverseRankCompress hn b hb htb) : a = b := by
  calc
    a = reverseRankEmbed hn (reverseRankCompress hn a ha hta) :=
      (reverseRankEmbed_compress hn a ha hta).symm
    _ = reverseRankEmbed hn (reverseRankCompress hn b hb htb) :=
      congrArg (reverseRankEmbed hn) h
    _ = b := reverseRankEmbed_compress hn b hb htb

private theorem reverseRankCompress_lt_iff
    {n : ℕ} (hn : 7 ≤ n)
    {a b : Fin (n + n)}
    (ha : 1 ≤ a.val) (hb : 1 ≤ b.val)
    (hta : a.val + 3 < n + n) (htb : b.val + 3 < n + n) :
    reverseRankCompress hn a ha hta <
        reverseRankCompress hn b hb htb ↔ a < b := by
  change a.val - 1 < b.val - 1 ↔ a.val < b.val
  omega

private theorem reverseRankCompress_le_iff
    {n : ℕ} (hn : 7 ≤ n)
    {a b : Fin (n + n)}
    (ha : 1 ≤ a.val) (hb : 1 ≤ b.val)
    (hta : a.val + 3 < n + n) (htb : b.val + 3 < n + n) :
    reverseRankCompress hn a ha hta ≤
        reverseRankCompress hn b hb htb ↔ a ≤ b := by
  change a.val - 1 ≤ b.val - 1 ↔ a.val ≤ b.val
  omega

private theorem one_le_min_val
    {m : ℕ} {a b : Fin m}
    (ha : 1 ≤ a.val) (hb : 1 ≤ b.val) :
    1 ≤ (min a b).val := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]
    exact ha
  · rw [min_eq_right h]
    exact hb

private theorem one_le_max_val
    {m : ℕ} {a b : Fin m}
    (ha : 1 ≤ a.val) (hb : 1 ≤ b.val) :
    1 ≤ (max a b).val := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]
    exact hb
  · rw [max_eq_left h]
    exact ha

private theorem add_three_lt_min_val
    {m : ℕ} {a b : Fin m}
    (ha : a.val + 3 < m) (hb : b.val + 3 < m) :
    (min a b).val + 3 < m := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]
    exact ha
  · rw [min_eq_right h]
    exact hb

private theorem add_three_lt_max_val
    {m : ℕ} {a b : Fin m}
    (ha : a.val + 3 < m) (hb : b.val + 3 < m) :
    (max a b).val + 3 < m := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]
    exact hb
  · rw [max_eq_left h]
    exact ha

private theorem endpointCross_reverseRankCompress_iff
    {n : ℕ} (hn : 7 ≤ n)
    (a b c d : Fin (n + n))
    (ha : 1 ≤ a.val) (hb : 1 ≤ b.val)
    (hc : 1 ≤ c.val) (hd : 1 ≤ d.val)
    (hta : a.val + 3 < n + n) (htb : b.val + 3 < n + n)
    (htc : c.val + 3 < n + n) (htd : d.val + 3 < n + n) :
    endpointCross
        (reverseRankCompress hn a ha hta)
        (reverseRankCompress hn b hb htb)
        (reverseRankCompress hn c hc htc)
        (reverseRankCompress hn d hd htd) ↔
      endpointCross a b c d := by
  let P : Fin (n + n) → Prop :=
    fun x => 1 ≤ x.val ∧ x.val + 3 < n + n
  let f : (x : Fin (n + n)) → P x → Fin ((n - 2) + (n - 2)) :=
    fun x hx => reverseRankCompress hn x hx.1 hx.2
  have hminP : ∀ x y, P x → P y → P (min x y) := by
    intro x y hx hy
    exact ⟨one_le_min_val hx.1 hy.1,
      add_three_lt_min_val hx.2 hy.2⟩
  have hmaxP : ∀ x y, P x → P y → P (max x y) := by
    intro x y hx hy
    exact ⟨one_le_max_val hx.1 hy.1,
      add_three_lt_max_val hx.2 hy.2⟩
  have hle : ∀ x y (hx : P x) (hy : P y),
      f x hx ≤ f y hy ↔ x ≤ y := by
    intro x y hx hy
    exact reverseRankCompress_le_iff hn hx.1 hy.1 hx.2 hy.2
  have hmin : ∀ x y (hx : P x) (hy : P y),
      f (min x y) (hminP x y hx hy) = min (f x hx) (f y hy) := by
    intro x y hx hy
    exact map_min_of_orderPreservingOn P f hminP hle x y hx hy
  have hmax : ∀ x y (hx : P x) (hy : P y),
      f (max x y) (hmaxP x y hx hy) = max (f x hx) (f y hy) := by
    intro x y hx hy
    exact map_max_of_orderPreservingOn P f hmaxP hle x y hx hy
  have hlt : ∀ x y (hx : P x) (hy : P y),
      (f x hx < f y hy ↔ x < y) := by
    intro x y hx hy
    exact reverseRankCompress_lt_iff hn hx.1 hy.1 hx.2 hy.2
  simpa [P, f] using
    endpointCross_map_iff P f hminP hmaxP hmin hmax hlt
      a b c d ⟨ha, hta⟩ ⟨hb, htb⟩ ⟨hc, htc⟩ ⟨hd, htd⟩

private theorem reverseRankEmbed_finRotate_of_not_last
    {n : ℕ} [NeZero (n + n)]
    [NeZero ((n - 2) + (n - 2))]
    (hn : 7 ≤ n)
    (a : Fin ((n - 2) + (n - 2)))
    (ha : a.val + 1 < (n - 2) + (n - 2)) :
    reverseRankEmbed hn
        (finRotate ((n - 2) + (n - 2)) a) =
      finRotate (n + n) (reverseRankEmbed hn a) := by
  have hfa : (reverseRankEmbed hn a).val + 1 < n + n := by
    rw [reverseRankEmbed_val]
    omega
  exact fin_add_offset_map_finRotate_of_not_last
    (reverseRankEmbed hn) (reverseRankEmbed_val hn) a ha hfa

private theorem reverseRank_boundary_cases
    {n : ℕ} (_hn : 7 ≤ n)
    (a : Fin ((n - 2) + (n - 2))) :
    a.val + 1 < (n - 2) + (n - 2) ∨
      a.val + 1 = (n - 2) + (n - 2) := by
  have := a.isLt
  omega

private theorem reverseRankEmbed_boundary_adj_of_not_last
    {n : ℕ} [NeZero (n + n)]
    [NeZero ((n - 2) + (n - 2))]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin (n + n))
    (a : Fin ((n - 2) + (n - 2)))
    (ha : a.val + 1 < (n - 2) + (n - 2)) :
    (orderedChordGraph ru rv).Adj
      (reverseRankEmbed hn a)
      (reverseRankEmbed hn
        (finRotate ((n - 2) + (n - 2)) a)) := by
  rw [reverseRankEmbed_finRotate_of_not_last hn a ha]
  exact orderedChordGraph_boundary_adj
    (by omega : 2 ≤ n + n) ru rv (reverseRankEmbed hn a)

private def reverseRankBoundaryWalk
    {n : ℕ} [NeZero (n + n)]
    [NeZero ((n - 2) + (n - 2))]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin (n + n))
    (a : Fin ((n - 2) + (n - 2)))
    (ha : a.val + 1 < (n - 2) + (n - 2)) :
    (orderedChordGraph ru rv).Walk
      (reverseRankEmbed hn a)
      (reverseRankEmbed hn
        (finRotate ((n - 2) + (n - 2)) a)) :=
  (reverseRankEmbed_boundary_adj_of_not_last hn ru rv a ha).toWalk

private theorem reverseRankBoundaryWalk_isPath
    {n : ℕ} [NeZero (n + n)]
    [NeZero ((n - 2) + (n - 2))]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin (n + n))
    (a : Fin ((n - 2) + (n - 2)))
    (ha : a.val + 1 < (n - 2) + (n - 2)) :
    (reverseRankBoundaryWalk hn ru rv a ha).IsPath :=
  adj_toWalk_isPath
    (reverseRankEmbed_boundary_adj_of_not_last hn ru rv a ha)

private theorem reverseRankBoundaryWalk_internal_empty
    {n : ℕ} [NeZero (n + n)]
    [NeZero ((n - 2) + (n - 2))]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin (n + n))
    (a : Fin ((n - 2) + (n - 2)))
    (ha : a.val + 1 < (n - 2) + (n - 2)) :
    internalVertexSet
      (reverseRankBoundaryWalk hn ru rv a ha) = ∅ := by
  change internalVertexSet
    ((reverseRankEmbed_boundary_adj_of_not_last
      hn ru rv a ha).toWalk) = ∅
  exact internalVertexSet_toWalk _

private theorem reverse_endpoint_pos_of_ne_distinguished
    {n : ℕ} [NeZero (n + n)]
    (ru rv : Fin n → Fin (n + n))
    (hru : Function.Injective ru)
    (hrv : Function.Injective rv)
    (hruv : ∀ a b, ru a ≠ rv b)
    {i j : Fin n}
    (hzero : (ru i = 0 ∧ rv i ≠ 0) ∨
      (rv i = 0 ∧ ru i ≠ 0))
    (hji : j ≠ i) :
    0 < (ru j).val ∧ 0 < (rv j).val := by
  have hu0 : ru j ≠ (0 : Fin (n + n)) := by
    rcases hzero with h | h
    · intro hz
      exact (hru.ne hji) (hz.trans h.1.symm)
    · intro hz
      exact hruv j i (hz.trans h.1.symm)
  have hv0 : rv j ≠ (0 : Fin (n + n)) := by
    rcases hzero with h | h
    · intro hz
      exact hruv i j (h.1.trans hz.symm)
    · intro hz
      exact (hrv.ne hji) (hz.trans h.1.symm)
  constructor
  · apply Nat.pos_of_ne_zero
    intro h
    apply hu0
    apply Fin.ext
    simpa using h
  · apply Nat.pos_of_ne_zero
    intro h
    apply hv0
    apply Fin.ext
    simpa using h

private theorem ordered_pair_min_ne_min_of_ne
    {n : ℕ} (ru rv : Fin n → Fin (n + n))
    (hru : Function.Injective ru) (hrv : Function.Injective rv)
    (hruv : ∀ i j, ru i ≠ rv j)
    {i j : Fin n} (hij : i ≠ j) :
    min (ru i) (rv i) ≠ min (ru j) (rv j) := by
  have h := ordered_pair_min_ne_endpoints_of_ne
    ru rv hru hrv hruv hij
  rcases le_total (ru j) (rv j) with hj | hj
  · rw [min_eq_left hj]
    exact h.1
  · rw [min_eq_right hj]
    exact h.2

private theorem reverse_zero_chord_adj
    {n : ℕ} [NeZero (n + n)]
    (_hn : 7 ≤ n) (ru rv : Fin n → Fin (n + n))
    (i : Fin n) (t : Fin (n + n))
    (hzero : (ru i = 0 ∧ t = rv i) ∨
      (rv i = 0 ∧ t = ru i))
    (ht : t.val + 3 = n + n) :
    (orderedChordGraph ru rv).Adj t 0 := by
  refine ⟨?_, Or.inr (Or.inr ⟨i, ?_⟩)⟩
  · intro h
    have hv := congrArg (fun z : Fin (n + n) => z.val) h
    change t.val = 0 at hv
    omega
  · rcases hzero with h | h
    · exact Or.inr ⟨h.2, h.1.symm⟩
    · exact Or.inl ⟨h.2, h.1.symm⟩

private theorem reverseNeighbourHigh_adj
    {n : ℕ} [NeZero n] [NeZero (n + n)]
    (hn : 7 ≤ n)
    (ru rv : Fin n → Fin (n + n))
    (hru : Function.Injective ru)
    (hrv : Function.Injective rv)
    (hruv : ∀ i j, ru i ≠ rv j)
    (i : Fin n) (t : Fin (n + n))
    (hsucc :
      min (ru (finRotate n i)) (rv (finRotate n i)) < t ∧
      t < max (ru (finRotate n i)) (rv (finRotate n i)))
    (hpred :
      min (ru ((finRotate n).symm i))
          (rv ((finRotate n).symm i)) < t ∧
      t < max (ru ((finRotate n).symm i))
          (rv ((finRotate n).symm i)))
    (ht : t.val + 3 = n + n) :
    (orderedChordGraph ru rv).Adj
      (max (ru (finRotate n i)) (rv (finRotate n i)))
      (max (ru ((finRotate n).symm i))
        (rv ((finRotate n).symm i))) := by
  let a := max (ru (finRotate n i)) (rv (finRotate n i))
  let b := max (ru ((finRotate n).symm i))
    (rv ((finRotate n).symm i))
  have hv :=
    ordered_cycle_zero_cut_neighbour_high_rank_values
      hn ru rv hru hrv hruv hsucc hpred ht
  have hab : a ≠ b := by
    intro h
    have he := congrArg (fun z : Fin (n + n) => z.val) h
    rcases hv with h | h <;>
      change a.val = b.val at he <;>
      change a.val = _ ∧ b.val = _ at h <;> omega
  refine ⟨hab, ?_⟩
  rcases hv with h | h
  · left
    apply finRotate_eq_of_val_succ (by omega : 2 ≤ n + n)
    change a.val + 1 = b.val
    omega
  · right
    left
    apply finRotate_eq_of_val_succ (by omega : 2 ≤ n + n)
    change b.val + 1 = a.val
    omega

private theorem exists_reverseClosingBoundaryWalk
    {n : ℕ} [NeZero n] [NeZero (n + n)]
    [NeZero ((n - 2) + (n - 2))]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin (n + n))
    (i : Fin n) (t : Fin (n + n))
    (hzero : (ru i = 0 ∧ t = rv i) ∨
      (rv i = 0 ∧ t = ru i))
    (ht : t.val + 3 = n + n)
    (a : Fin ((n - 2) + (n - 2)))
    (ha : a.val + 1 = (n - 2) + (n - 2)) :
    ∃ W : (orderedChordGraph ru rv).Walk
        (reverseRankEmbed hn a)
        (reverseRankEmbed hn
          (finRotate ((n - 2) + (n - 2)) a)),
      W.IsPath ∧
      ∀ {z}, z ∈ internalVertexSet W →
        z.val = t.val ∨ z.val = 0 := by
  let r1 : Fin (n + n) := ⟨1, by omega⟩
  have hAt : (orderedChordGraph ru rv).Adj
      (reverseRankEmbed hn a) t := by
    have hrot :
        finRotate (n + n) (reverseRankEmbed hn a) = t := by
      apply finRotate_eq_of_val_succ (by omega)
      simp only [reverseRankEmbed_val]
      omega
    have h := orderedChordGraph_boundary_adj
      (by omega : 2 ≤ n + n) ru rv (reverseRankEmbed hn a)
    rwa [hrot] at h
  have ht0 := reverse_zero_chord_adj hn ru rv i t hzero ht
  have h01 : (orderedChordGraph ru rv).Adj 0 r1 := by
    have h := orderedChordGraph_boundary_adj
      (by omega : 2 ≤ n + n) ru rv (0 : Fin (n + n))
    have hr : finRotate (n + n) (0 : Fin (n + n)) = r1 := by
      apply finRotate_eq_of_val_succ (by omega)
      rfl
    rwa [hr] at h
  have hA0 : reverseRankEmbed hn a ≠ (0 : Fin (n + n)) := by
    intro h
    have hv := congrArg (fun z : Fin (n + n) => z.val) h
    simp only [reverseRankEmbed_val, Fin.val_zero] at hv
    omega
  have hA1 : reverseRankEmbed hn a ≠ r1 := by
    intro h
    have hv := congrArg (fun z : Fin (n + n) => z.val) h
    simp only [reverseRankEmbed_val, r1] at hv
    omega
  have ht1 : t ≠ r1 := by
    intro h
    have hv := congrArg (fun z : Fin (n + n) => z.val) h
    change t.val = 1 at hv
    omega
  have hEnd :
      reverseRankEmbed hn
          (finRotate ((n - 2) + (n - 2)) a) = r1 := by
    have hrot :
        finRotate ((n - 2) + (n - 2)) a =
          (0 : Fin ((n - 2) + (n - 2))) :=
      (finRotate_eq_zero_iff_val_last
        (m := (n - 2) + (n - 2)) (by omega) a).2 ha
    rw [hrot]
    rfl
  rw [hEnd]
  let W := threeEdgeWalk hAt ht0 h01
  have hW : W.IsPath :=
    threeEdgeWalk_isPath hAt ht0 h01 hA0 hA1 ht1
  refine ⟨W, hW, ?_⟩
  intro z hz
  rcases threeEdgeWalk_internal hAt ht0 h01 hz with h | h
  · subst z
    exact Or.inl rfl
  · subst z
    exact Or.inr rfl

private theorem exists_reverseMergedChordWalk
    {n : ℕ} [NeZero n] [NeZero (n + n)]
    (hn : 7 ≤ n)
    (ru rv : Fin n → Fin (n + n))
    (hru : Function.Injective ru)
    (hrv : Function.Injective rv)
    (hruv : ∀ i j, ru i ≠ rv j)
    (i : Fin n) (t : Fin (n + n))
    (hzero : (ru i = 0 ∧ t = rv i) ∨
      (rv i = 0 ∧ t = ru i))
    (hsucc :
      min (ru (finRotate n i)) (rv (finRotate n i)) < t ∧
      t < max (ru (finRotate n i)) (rv (finRotate n i)))
    (hpred :
      min (ru ((finRotate n).symm i))
          (rv ((finRotate n).symm i)) < t ∧
      t < max (ru ((finRotate n).symm i))
          (rv ((finRotate n).symm i)))
    (ht : t.val + 3 = n + n) :
    ∃ a b : Fin ((n - 2) + (n - 2)),
      reverseRankEmbed hn a =
        min (ru (finRotate n i)) (rv (finRotate n i)) ∧
      reverseRankEmbed hn b =
        min (ru ((finRotate n).symm i))
          (rv ((finRotate n).symm i)) ∧
      ∃ W : (orderedChordGraph ru rv).Walk
          (reverseRankEmbed hn a) (reverseRankEmbed hn b),
        W.IsPath ∧
        ∀ {z}, z ∈ internalVertexSet W →
          z.val = t.val + 1 ∨ z.val = t.val + 2 := by
  let s := finRotate n i
  let p := (finRotate n).symm i
  let ls := min (ru s) (rv s)
  let hs := max (ru s) (rv s)
  let lp := min (ru p) (rv p)
  let hp := max (ru p) (rv p)
  obtain ⟨hsi, hpi, hsp⟩ :=
    finRotate_two_neighbours (by omega : 4 ≤ n) i
  have hsi' : s ≠ i := by simpa [s] using hsi
  have hpi' : p ≠ i := by simpa [p] using hpi
  have hsp' : s ≠ p := by simpa [s, p] using hsp
  have hzform :
      (ru i = 0 ∧ rv i ≠ 0) ∨
        (rv i = 0 ∧ ru i ≠ 0) := by
    rcases hzero with h | h
    · left
      refine ⟨h.1, ?_⟩
      intro he
      have ht0 := h.2.trans he
      have hv := congrArg (fun z : Fin (n + n) => z.val) ht0
      change t.val = 0 at hv
      omega
    · right
      refine ⟨h.1, ?_⟩
      intro he
      have ht0 := h.2.trans he
      have hv := congrArg (fun z : Fin (n + n) => z.val) ht0
      change t.val = 0 at hv
      omega
  have hposS :=
    reverse_endpoint_pos_of_ne_distinguished
      ru rv hru hrv hruv hzform hsi'
  have hposP :=
    reverse_endpoint_pos_of_ne_distinguished
      ru rv hru hrv hruv hzform hpi'
  have hls1 : 1 ≤ ls.val := by
    simpa [ls] using one_le_min_val hposS.1 hposS.2
  have hlp1 : 1 ≤ lp.val := by
    simpa [lp] using one_le_min_val hposP.1 hposP.2
  have hlsT : ls.val + 3 < n + n := by
    have h := hsucc.1
    change ls.val < t.val at h
    omega
  have hlpT : lp.val + 3 < n + n := by
    have h := hpred.1
    change lp.val < t.val at h
    omega
  let a := reverseRankCompress hn ls hls1 hlsT
  let b := reverseRankCompress hn lp hlp1 hlpT
  have hea : reverseRankEmbed hn a = ls :=
    reverseRankEmbed_compress hn ls hls1 hlsT
  have heb : reverseRankEmbed hn b = lp :=
    reverseRankEmbed_compress hn lp hlp1 hlpT
  have hLH : (orderedChordGraph ru rv).Adj ls hs := by
    simpa [s, ls, hs] using
      orderedChordGraph_min_max_adj ru rv hruv s
  have hHP : (orderedChordGraph ru rv).Adj hs hp := by
    simpa [s, p, hs, hp] using
      reverseNeighbourHigh_adj hn ru rv hru hrv hruv
        i t hsucc hpred ht
  have hPL : (orderedChordGraph ru rv).Adj hp lp := by
    simpa [p, hp, lp] using
      orderedChordGraph_max_min_adj ru rv hruv p
  have hLsHp : ls ≠ hp := by
    simpa [s, p, ls, hp] using
      ordered_pair_min_ne_max_of_ne ru rv hru hrv hruv hsp'
  have hLsLp : ls ≠ lp := by
    simpa [s, p, ls, lp] using
      ordered_pair_min_ne_min_of_ne ru rv hru hrv hruv hsp'
  have hHsLp : hs ≠ lp := by
    simpa [s, p, hs, lp] using
      ordered_pair_max_ne_min_of_ne ru rv hru hrv hruv hsp'
  let W0 := threeEdgeWalk hLH hHP hPL
  have hW0 : W0.IsPath :=
    threeEdgeWalk_isPath hLH hHP hPL hLsHp hLsLp hHsLp
  let W : (orderedChordGraph ru rv).Walk
      (reverseRankEmbed hn a) (reverseRankEmbed hn b) :=
    W0.copy hea.symm heb.symm
  have hW : W.IsPath :=
    (Walk.isPath_copy W0 hea.symm heb.symm).mpr hW0
  have hWsupp : W.support = W0.support :=
    Walk.support_copy W0 hea.symm heb.symm
  have hhigh :=
    ordered_cycle_zero_cut_neighbour_high_rank_values
      hn ru rv hru hrv hruv hsucc hpred ht
  refine ⟨a, b, hea, heb, W, hW, ?_⟩
  intro z hz
  have hz0 : z ∈ internalVertexSet W0 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [← hWsupp]
      exact hz.1
    · intro h
      exact hz.2.1 (h.trans hea.symm)
    · intro h
      exact hz.2.2 (h.trans heb.symm)
  rcases threeEdgeWalk_internal hLH hHP hPL hz0 with h | h
  · subst z
    rcases hhigh with h | h
    · exact Or.inl (by simpa [hs, s] using h.1)
    · exact Or.inr (by simpa [hs, s] using h.1)
  · subst z
    rcases hhigh with h | h
    · exact Or.inr (by simpa [hp, p] using h.2)
    · exact Or.inl (by simpa [hp, p] using h.2)

private structure ReverseReductionData
    {n : ℕ} [NeZero n] [NeZero (n + n)] [NeZero (n - 2)]
    [NeZero ((n - 2) + (n - 2))]
    (hn : 7 ≤ n)
    (ru rv : Fin n → Fin (n + n))
    (ru' rv' : Fin (n - 2) → Fin ((n - 2) + (n - 2))) where
  i : Fin n
  t : Fin (n + n)
  zero :
    (ru i = 0 ∧ t = rv i) ∨
      (rv i = 0 ∧ t = ru i)
  succ :
    min (ru (finRotate n i)) (rv (finRotate n i)) < t ∧
      t < max (ru (finRotate n i)) (rv (finRotate n i))
  pred :
    min (ru ((finRotate n).symm i))
        (rv ((finRotate n).symm i)) < t ∧
      t < max (ru ((finRotate n).symm i))
        (rv ((finRotate n).symm i))
  cut : t.val + 3 = n + n
  zeroL :
    reverseRankEmbed hn (ru' (forwardReducedZero hn)) =
      min (ru (finRotate n i)) (rv (finRotate n i))
  zeroR :
    reverseRankEmbed hn (rv' (forwardReducedZero hn)) =
      min (ru ((finRotate n).symm i))
        (rv ((finRotate n).symm i))
  survL : ∀ k, k ≠ forwardReducedZero hn →
    reverseRankEmbed hn (ru' k) =
      ru (forwardOldChordIndex hn i k)
  survR : ∀ k, k ≠ forwardReducedZero hn →
    reverseRankEmbed hn (rv' k) =
      rv (forwardOldChordIndex hn i k)

private abbrev ReverseReductionRealization
    {n : ℕ} [NeZero n] [NeZero (n + n)] [NeZero (n - 2)]
    [NeZero ((n - 2) + (n - 2))]
    (hn : 7 ≤ n)
    (ru rv : Fin n → Fin (n + n))
    (ru' rv' : Fin (n - 2) → Fin ((n - 2) + (n - 2)))
    (D : ReverseReductionData hn ru rv ru' rv')
    (k : OrderedChordEdgeKey (orderedChordGraph ru' rv')) :=
  OrderedChordReductionModel ru rv ru' rv' (reverseRankEmbed hn)
    (fun e z =>
      (s(e.1.1, e.1.2) =
          orderedChordBoundaryEdge
            (n := n - 2) (forwardReducedLastRank hn) ∧
        (z.val = D.t.val ∨ z.val = 0)) ∨
      (s(e.1.1, e.1.2) =
          orderedChordChordEdge ru' rv' (forwardReducedZero hn) ∧
        (z.val = D.t.val + 1 ∨ z.val = D.t.val + 2)))
    k

private theorem exists_reverseReductionRealization
    {n : ℕ} [NeZero n] [NeZero (n + n)] [NeZero (n - 2)]
    [NeZero ((n - 2) + (n - 2))]
    (hn : 7 ≤ n)
    (ru rv : Fin n → Fin (n + n))
    (hru : Function.Injective ru)
    (hrv : Function.Injective rv)
    (hruv : ∀ a b, ru a ≠ rv b)
    (ru' rv' : Fin (n - 2) → Fin ((n - 2) + (n - 2)))
    (D : ReverseReductionData hn ru rv ru' rv')
    (k : OrderedChordEdgeKey (orderedChordGraph ru' rv')) :
    Nonempty (ReverseReductionRealization hn ru rv ru' rv' D k) := by
  classical
  let a := k.1.1
  let b := k.1.2
  have hadj := k.2.2
  rcases orderedChordGraph_adj_cases ru' rv' hadj with
      ⟨_, hab | hba⟩ | ⟨_, j, hj | hj⟩
  · rcases reverseRank_boundary_cases hn a with ha | ha
    · let P0 := reverseRankBoundaryWalk hn ru rv a ha
      let he := congrArg (reverseRankEmbed hn) hab
      let P := P0.copy rfl he
      have hP : P.IsPath :=
        (Walk.isPath_copy P0 rfl he).mpr
          (reverseRankBoundaryWalk_isPath hn ru rv a ha)
      exact ⟨{
        walk := P
        isPath := hP
        internal := by
          intro z hz
          have hz0 := internal_of_copy P0 rfl he hz
          rw [reverseRankBoundaryWalk_internal_empty hn ru rv a ha] at hz0
          exact hz0.elim }⟩
    · obtain ⟨W, hW, hloc⟩ :=
        exists_reverseClosingBoundaryWalk
          hn ru rv D.i D.t D.zero D.cut a ha
      let he := congrArg (reverseRankEmbed hn) hab
      let P := W.copy rfl he
      have hal : a = forwardReducedLastRank hn := by
        apply Fin.ext
        rw [forwardReducedLastRank_val]
        omega
      have hedge :
          s(a, b) =
            orderedChordBoundaryEdge
              (n := n - 2) (forwardReducedLastRank hn) := by
        change s(a, b) =
          s(forwardReducedLastRank hn,
            finRotate ((n - 2) + (n - 2))
              (forwardReducedLastRank hn))
        rw [← hal, hab]
      exact ⟨{
        walk := P
        isPath := (Walk.isPath_copy W rfl he).mpr hW
        internal := by
          intro z hz
          exact Or.inl
            ⟨hedge, hloc (internal_of_copy W rfl he hz)⟩ }⟩
  · rcases reverseRank_boundary_cases hn b with hb | hb
    · let P0 := reverseRankBoundaryWalk hn ru rv b hb
      let he := congrArg (reverseRankEmbed hn) hba
      let Q := P0.copy rfl he
      let P := Q.reverse
      have hQ : Q.IsPath :=
        (Walk.isPath_copy P0 rfl he).mpr
          (reverseRankBoundaryWalk_isPath hn ru rv b hb)
      exact ⟨{
        walk := P
        isPath := hQ.reverse
        internal := by
          intro z hz
          change z ∈ internalVertexSet Q.reverse at hz
          rw [internalVertexSet_reverse] at hz
          have hz0 := internal_of_copy P0 rfl he hz
          rw [reverseRankBoundaryWalk_internal_empty hn ru rv b hb] at hz0
          exact hz0.elim }⟩
    · obtain ⟨W, hW, hloc⟩ :=
        exists_reverseClosingBoundaryWalk
          hn ru rv D.i D.t D.zero D.cut b hb
      let he := congrArg (reverseRankEmbed hn) hba
      let Q := W.copy rfl he
      let P := Q.reverse
      have hbl : b = forwardReducedLastRank hn := by
        apply Fin.ext
        rw [forwardReducedLastRank_val]
        omega
      have hedge :
          s(a, b) =
            orderedChordBoundaryEdge
              (n := n - 2) (forwardReducedLastRank hn) := by
        change s(a, b) =
          s(forwardReducedLastRank hn,
            finRotate ((n - 2) + (n - 2))
              (forwardReducedLastRank hn))
        calc
          s(a, b) = s(b, a) := Sym2.eq_swap
          _ = s(b, finRotate ((n - 2) + (n - 2)) b) := by rw [hba]
          _ = s(forwardReducedLastRank hn,
              finRotate ((n - 2) + (n - 2))
                (forwardReducedLastRank hn)) := by rw [hbl]
      have hQ : Q.IsPath := (Walk.isPath_copy W rfl he).mpr hW
      exact ⟨{
        walk := P
        isPath := hQ.reverse
        internal := by
          intro z hz
          change z ∈ internalVertexSet Q.reverse at hz
          rw [internalVertexSet_reverse] at hz
          exact Or.inl
            ⟨hedge, hloc (internal_of_copy W rfl he hz)⟩ }⟩
  · by_cases hj0 : j = forwardReducedZero hn
    · subst j
      obtain ⟨q, r, hq, hr, W, hW, hloc⟩ :=
        exists_reverseMergedChordWalk
          hn ru rv hru hrv hruv D.i D.t
          D.zero D.succ D.pred D.cut
      have hqa :
          reverseRankEmbed hn q = reverseRankEmbed hn a :=
        hq.trans <| D.zeroL.symm.trans
          (congrArg (reverseRankEmbed hn) hj.1).symm
      have hrb :
          reverseRankEmbed hn r = reverseRankEmbed hn b :=
        hr.trans <| D.zeroR.symm.trans
          (congrArg (reverseRankEmbed hn) hj.2).symm
      let P := W.copy hqa hrb
      have hedge :
          s(a, b) =
            orderedChordChordEdge ru' rv'
              (forwardReducedZero hn) := by
        change s(a, b) =
          s(ru' (forwardReducedZero hn),
            rv' (forwardReducedZero hn))
        dsimp [a, b]
        rw [hj.1, hj.2]
      exact ⟨{
        walk := P
        isPath := (Walk.isPath_copy W hqa hrb).mpr hW
        internal := by
          intro z hz
          exact Or.inr
            ⟨hedge, hloc (internal_of_copy W hqa hrb hz)⟩ }⟩
    · let j0 := forwardOldChordIndex hn D.i j
      let P0 := orderedChordChordWalk ru rv hruv j0
      have hqa :
          ru j0 = reverseRankEmbed hn a :=
        (D.survL j hj0).symm.trans
          (congrArg (reverseRankEmbed hn) hj.1).symm
      have hrb :
          rv j0 = reverseRankEmbed hn b :=
        (D.survR j hj0).symm.trans
          (congrArg (reverseRankEmbed hn) hj.2).symm
      let P := P0.copy hqa hrb
      have hP : P.IsPath :=
        (Walk.isPath_copy P0 hqa hrb).mpr
          (orderedChordChordWalk_isPath ru rv hruv j0)
      exact ⟨{
        walk := P
        isPath := hP
        internal := by
          intro z hz
          have hz0 := internal_of_copy P0 hqa hrb hz
          rw [orderedChordChordWalk_internal_empty ru rv hruv j0] at hz0
          exact hz0.elim }⟩
  · by_cases hj0 : j = forwardReducedZero hn
    · subst j
      obtain ⟨q, r, hq, hr, W, hW, hloc⟩ :=
        exists_reverseMergedChordWalk
          hn ru rv hru hrv hruv D.i D.t
          D.zero D.succ D.pred D.cut
      have hqb :
          reverseRankEmbed hn q = reverseRankEmbed hn b :=
        hq.trans <| D.zeroL.symm.trans
          (congrArg (reverseRankEmbed hn) hj.2).symm
      have hra :
          reverseRankEmbed hn r = reverseRankEmbed hn a :=
        hr.trans <| D.zeroR.symm.trans
          (congrArg (reverseRankEmbed hn) hj.1).symm
      let Q := W.copy hqb hra
      let P := Q.reverse
      have hedge :
          s(a, b) =
            orderedChordChordEdge ru' rv'
              (forwardReducedZero hn) := by
        change s(a, b) =
          s(ru' (forwardReducedZero hn),
            rv' (forwardReducedZero hn))
        dsimp [a, b]
        rw [hj.1, hj.2]
        exact Sym2.eq_swap
      have hQ : Q.IsPath := (Walk.isPath_copy W hqb hra).mpr hW
      exact ⟨{
        walk := P
        isPath := hQ.reverse
        internal := by
          intro z hz
          change z ∈ internalVertexSet Q.reverse at hz
          rw [internalVertexSet_reverse] at hz
          exact Or.inr
            ⟨hedge, hloc (internal_of_copy W hqb hra hz)⟩ }⟩
    · let j0 := forwardOldChordIndex hn D.i j
      let P0 := orderedChordChordWalk ru rv hruv j0
      have hqb :
          ru j0 = reverseRankEmbed hn b :=
        (D.survL j hj0).symm.trans
          (congrArg (reverseRankEmbed hn) hj.2).symm
      have hra :
          rv j0 = reverseRankEmbed hn a :=
        (D.survR j hj0).symm.trans
          (congrArg (reverseRankEmbed hn) hj.1).symm
      let Q := P0.copy hqb hra
      let P := Q.reverse
      have hQ : Q.IsPath :=
        (Walk.isPath_copy P0 hqb hra).mpr
          (orderedChordChordWalk_isPath ru rv hruv j0)
      exact ⟨{
        walk := P
        isPath := hQ.reverse
        internal := by
          intro z hz
          change z ∈ internalVertexSet Q.reverse at hz
          rw [internalVertexSet_reverse] at hz
          have hz0 := internal_of_copy P0 hqb hra hz
          rw [orderedChordChordWalk_internal_empty ru rv hruv j0] at hz0
          exact hz0.elim }⟩

private noncomputable def reverseReductionRealization
    {n : ℕ} [NeZero n] [NeZero (n + n)] [NeZero (n - 2)]
    [NeZero ((n - 2) + (n - 2))]
    (hn : 7 ≤ n)
    (ru rv : Fin n → Fin (n + n))
    (hru : Function.Injective ru)
    (hrv : Function.Injective rv)
    (hruv : ∀ a b, ru a ≠ rv b)
    (ru' rv' : Fin (n - 2) → Fin ((n - 2) + (n - 2)))
    (D : ReverseReductionData hn ru rv ru' rv')
    (k : OrderedChordEdgeKey (orderedChordGraph ru' rv')) :
    ReverseReductionRealization hn ru rv ru' rv' D k :=
  Classical.choice
    (exists_reverseReductionRealization
      hn ru rv hru hrv hruv ru' rv' D k)

private noncomputable def reverseReductionModelPath
    {n : ℕ} [NeZero n] [NeZero (n + n)] [NeZero (n - 2)]
    [NeZero ((n - 2) + (n - 2))]
    (hn : 7 ≤ n)
    (ru rv : Fin n → Fin (n + n))
    (hru : Function.Injective ru)
    (hrv : Function.Injective rv)
    (hruv : ∀ a b, ru a ≠ rv b)
    (ru' rv' : Fin (n - 2) → Fin ((n - 2) + (n - 2)))
    (D : ReverseReductionData hn ru rv ru' rv')
    (d : (orderedChordGraph ru' rv').Dart) :
    (orderedChordGraph ru rv).Walk
      (reverseRankEmbed hn d.fst)
      (reverseRankEmbed hn d.snd) :=
  orderedChordDartPath (reverseRankEmbed hn) d
    (fun {a b} hab hadj =>
      (reverseReductionRealization
        hn ru rv hru hrv hruv ru' rv' D
        ⟨(a, b), ⟨hab, hadj⟩⟩).walk)

private theorem reverseReductionModelPath_eq_of_lt
    {n : ℕ} [NeZero n] [NeZero (n + n)] [NeZero (n - 2)]
    [NeZero ((n - 2) + (n - 2))]
    (hn : 7 ≤ n)
    (ru rv : Fin n → Fin (n + n))
    (hru : Function.Injective ru)
    (hrv : Function.Injective rv)
    (hruv : ∀ a b, ru a ≠ rv b)
    (ru' rv' : Fin (n - 2) → Fin ((n - 2) + (n - 2)))
    (D : ReverseReductionData hn ru rv ru' rv')
    (d : (orderedChordGraph ru' rv').Dart)
    (h : d.fst < d.snd) :
    reverseReductionModelPath
        hn ru rv hru hrv hruv ru' rv' D d =
      (reverseReductionRealization
        hn ru rv hru hrv hruv ru' rv' D
          ⟨(d.fst, d.snd), ⟨h, d.adj⟩⟩).walk := by
  unfold reverseReductionModelPath
  exact orderedChordDartPath_eq_of_lt
    (reverseRankEmbed hn) d
    (fun {a b} hab hadj =>
      (reverseReductionRealization
        hn ru rv hru hrv hruv ru' rv' D
        ⟨(a, b), ⟨hab, hadj⟩⟩).walk)
    h

private theorem reverseReductionModelPath_eq_of_not_lt
    {n : ℕ} [NeZero n] [NeZero (n + n)] [NeZero (n - 2)]
    [NeZero ((n - 2) + (n - 2))]
    (hn : 7 ≤ n)
    (ru rv : Fin n → Fin (n + n))
    (hru : Function.Injective ru)
    (hrv : Function.Injective rv)
    (hruv : ∀ a b, ru a ≠ rv b)
    (ru' rv' : Fin (n - 2) → Fin ((n - 2) + (n - 2)))
    (D : ReverseReductionData hn ru rv ru' rv')
    (d : (orderedChordGraph ru' rv').Dart)
    (h : ¬d.fst < d.snd) :
    reverseReductionModelPath
        hn ru rv hru hrv hruv ru' rv' D d =
      (reverseReductionRealization
        hn ru rv hru hrv hruv ru' rv' D
          ⟨(d.snd, d.fst),
            ⟨lt_of_le_of_ne (le_of_not_gt h)
              d.fst_ne_snd.symm, d.adj.symm⟩⟩).walk.reverse := by
  unfold reverseReductionModelPath
  exact orderedChordDartPath_eq_of_not_lt
    (reverseRankEmbed hn) d
    (fun {a b} hab hadj =>
      (reverseReductionRealization
        hn ru rv hru hrv hruv ru' rv' D
        ⟨(a, b), ⟨hab, hadj⟩⟩).walk)
    h

private theorem reverseReductionModelPath_isPath
    {n : ℕ} [NeZero n] [NeZero (n + n)] [NeZero (n - 2)]
    [NeZero ((n - 2) + (n - 2))]
    (hn : 7 ≤ n)
    (ru rv : Fin n → Fin (n + n))
    (hru : Function.Injective ru)
    (hrv : Function.Injective rv)
    (hruv : ∀ a b, ru a ≠ rv b)
    (ru' rv' : Fin (n - 2) → Fin ((n - 2) + (n - 2)))
    (D : ReverseReductionData hn ru rv ru' rv')
    (d : (orderedChordGraph ru' rv').Dart) :
    (reverseReductionModelPath
      hn ru rv hru hrv hruv ru' rv' D d).IsPath := by
  classical
  by_cases h : d.fst < d.snd
  · rw [reverseReductionModelPath_eq_of_lt
      hn ru rv hru hrv hruv ru' rv' D d h]
    exact (reverseReductionRealization
      hn ru rv hru hrv hruv ru' rv' D
        ⟨(d.fst, d.snd), ⟨h, d.adj⟩⟩).isPath
  · rw [reverseReductionModelPath_eq_of_not_lt
      hn ru rv hru hrv hruv ru' rv' D d h]
    exact (reverseReductionRealization
      hn ru rv hru hrv hruv ru' rv' D
        ⟨(d.snd, d.fst),
          ⟨lt_of_le_of_ne (le_of_not_gt h)
            d.fst_ne_snd.symm, d.adj.symm⟩⟩).isPath.reverse

private theorem reverseReductionModelPath_reverse
    {n : ℕ} [NeZero n] [NeZero (n + n)] [NeZero (n - 2)]
    [NeZero ((n - 2) + (n - 2))]
    (hn : 7 ≤ n)
    (ru rv : Fin n → Fin (n + n))
    (hru : Function.Injective ru)
    (hrv : Function.Injective rv)
    (hruv : ∀ a b, ru a ≠ rv b)
    (ru' rv' : Fin (n - 2) → Fin ((n - 2) + (n - 2)))
    (D : ReverseReductionData hn ru rv ru' rv')
    (d : (orderedChordGraph ru' rv').Dart) :
    reverseReductionModelPath
        hn ru rv hru hrv hruv ru' rv' D d.symm =
      (reverseReductionModelPath
        hn ru rv hru hrv hruv ru' rv' D d).reverse := by
  classical
  by_cases h : d.fst < d.snd
  · have hs : ¬d.symm.fst < d.symm.snd := by
      change ¬d.snd < d.fst
      exact not_lt_of_ge h.le
    rw [reverseReductionModelPath_eq_of_not_lt
      hn ru rv hru hrv hruv ru' rv' D d.symm hs]
    rw [reverseReductionModelPath_eq_of_lt
      hn ru rv hru hrv hruv ru' rv' D d h]
    rfl
  · have hg : d.snd < d.fst :=
      lt_of_le_of_ne (le_of_not_gt h) d.fst_ne_snd.symm
    have hs : d.symm.fst < d.symm.snd := hg
    rw [reverseReductionModelPath_eq_of_lt
      hn ru rv hru hrv hruv ru' rv' D d.symm hs]
    rw [reverseReductionModelPath_eq_of_not_lt
      hn ru rv hru hrv hruv ru' rv' D d h]
    exact (Walk.reverse_reverse
      (reverseReductionRealization
        hn ru rv hru hrv hruv ru' rv' D
          ⟨(d.snd, d.fst), ⟨hg, d.adj.symm⟩⟩).walk).symm

private theorem reverseReductionModelPath_internal
    {n : ℕ} [NeZero n] [NeZero (n + n)] [NeZero (n - 2)]
    [NeZero ((n - 2) + (n - 2))]
    (hn : 7 ≤ n)
    (ru rv : Fin n → Fin (n + n))
    (hru : Function.Injective ru)
    (hrv : Function.Injective rv)
    (hruv : ∀ a b, ru a ≠ rv b)
    (ru' rv' : Fin (n - 2) → Fin ((n - 2) + (n - 2)))
    (D : ReverseReductionData hn ru rv ru' rv')
    (d : (orderedChordGraph ru' rv').Dart)
    {z : Fin (n + n)}
    (hz : z ∈ internalVertexSet
      (reverseReductionModelPath
        hn ru rv hru hrv hruv ru' rv' D d)) :
    (d.edge =
        orderedChordBoundaryEdge
          (n := n - 2) (forwardReducedLastRank hn) ∧
      (z.val = D.t.val ∨ z.val = 0)) ∨
    (d.edge =
        orderedChordChordEdge ru' rv' (forwardReducedZero hn) ∧
      (z.val = D.t.val + 1 ∨ z.val = D.t.val + 2)) := by
  classical
  by_cases h : d.fst < d.snd
  · let R :=
      reverseReductionRealization
        hn ru rv hru hrv hruv ru' rv' D
          ⟨(d.fst, d.snd), ⟨h, d.adj⟩⟩
    have hzR : z ∈ internalVertexSet R.walk := by
      rw [reverseReductionModelPath_eq_of_lt
        hn ru rv hru hrv hruv ru' rv' D d h] at hz
      exact hz
    exact R.internal hzR
  · have hg : d.snd < d.fst :=
      lt_of_le_of_ne (le_of_not_gt h) d.fst_ne_snd.symm
    let R :=
      reverseReductionRealization
        hn ru rv hru hrv hruv ru' rv' D
          ⟨(d.snd, d.fst), ⟨hg, d.adj.symm⟩⟩
    have hzR : z ∈ internalVertexSet R.walk := by
      have hz' : z ∈ internalVertexSet R.walk.reverse := by
        rw [reverseReductionModelPath_eq_of_not_lt
          hn ru rv hru hrv hruv ru' rv' D d h] at hz
        exact hz
      rwa [internalVertexSet_reverse] at hz'
    rcases R.internal hzR with ⟨he, hv⟩ | ⟨he, hv⟩
    · refine Or.inl ⟨?_, hv⟩
      calc
        d.edge = s(d.fst, d.snd) := rfl
        _ = s(d.snd, d.fst) := Sym2.eq_swap
        _ = orderedChordBoundaryEdge
              (n := n - 2) (forwardReducedLastRank hn) := he
    · refine Or.inr ⟨?_, hv⟩
      calc
        d.edge = s(d.fst, d.snd) := rfl
        _ = s(d.snd, d.fst) := Sym2.eq_swap
        _ = orderedChordChordEdge
              ru' rv' (forwardReducedZero hn) := he

private theorem reverseReduction_topologicalMinor_of_data
    {n : ℕ} [NeZero n] [NeZero (n + n)] [NeZero (n - 2)]
    [NeZero ((n - 2) + (n - 2))]
    (hn : 7 ≤ n)
    (ru rv : Fin n → Fin (n + n))
    (hru : Function.Injective ru)
    (hrv : Function.Injective rv)
    (hruv : ∀ a b, ru a ≠ rv b)
    (ru' rv' : Fin (n - 2) → Fin ((n - 2) + (n - 2)))
    (D : ReverseReductionData hn ru rv ru' rv') :
    HasTopologicalMinor
      (orderedChordGraph ru rv)
      (orderedChordGraph ru' rv') := by
  classical
  refine ⟨{
    branch := reverseRankEmbed hn
    path := fun d =>
      reverseReductionModelPath
        hn ru rv hru hrv hruv ru' rv' D d
    path_isPath := fun d =>
      reverseReductionModelPath_isPath
        hn ru rv hru hrv hruv ru' rv' D d
    path_reverse := fun d =>
      reverseReductionModelPath_reverse
        hn ru rv hru hrv hruv ru' rv' D d
    branch_avoids_internal := ?_
    internally_disjoint := ?_ }⟩
  · intro d z hz
    rintro ⟨q, rfl⟩
    have hq : q.val < (n - 2) + (n - 2) := q.isLt
    have hcut : D.t.val + 3 = n + n := D.cut
    have hq4 : q.val + 4 < n + n := by omega
    have hd :=
      reverseReductionModelPath_internal
        hn ru rv hru hrv hruv ru' rv' D d hz
    rcases hd with ⟨_, h | h⟩ | ⟨_, h | h⟩
    · simp only [reverseRankEmbed_val] at h
      omega
    · simp only [reverseRankEmbed_val] at h
      omega
    · simp only [reverseRankEmbed_val] at h
      omega
    · simp only [reverseRankEmbed_val] at h
      omega
  · intro d e hde
    apply Set.disjoint_left.mpr
    intro z hzd hze
    have hd :=
      reverseReductionModelPath_internal
        hn ru rv hru hrv hruv ru' rv' D d hzd
    have he :=
      reverseReductionModelPath_internal
        hn ru rv hru hrv hruv ru' rv' D e hze
    rcases hd with ⟨hdb, hdv⟩ | ⟨hdc, hdv⟩
    · rcases he with ⟨heb, hev⟩ | ⟨hec, hev⟩
      · exact hde (hdb.trans heb.symm)
      · rcases hdv with h | h <;>
          rcases hev with k | k <;> omega
    · rcases he with ⟨heb, hev⟩ | ⟨hec, hev⟩
      · rcases hdv with h | h <;>
          rcases hev with k | k <;> omega
      · exact hde (hdc.trans hec.symm)

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-! ## Unified ordered-chord reduction -/

private theorem forwardRankCompress_embed
    {n : ℕ} (hn : 7 ≤ n) (a : Fin ((n - 2) + (n - 2))) :
    forwardRankCompress hn (forwardRankEmbed hn a)
      (forwardRankEmbed_four_le hn a) = a := by
  apply Fin.ext
  change (a.val + 4) - 4 = a.val
  omega

private theorem endpointCross_forwardRankEmbed_iff
    {n : ℕ} (hn : 7 ≤ n)
    (a b c d : Fin ((n - 2) + (n - 2))) :
    endpointCross (forwardRankEmbed hn a) (forwardRankEmbed hn b)
        (forwardRankEmbed hn c) (forwardRankEmbed hn d) ↔
      endpointCross a b c d := by
  exact endpointCross_strictMono_iff (forwardRankEmbed hn)
    (fin_strictMono_of_val_add (forwardRankEmbed hn)
      (forwardRankEmbed_val hn))
    a b c d

private theorem reverseRankEmbed_one_le
    {n : ℕ} (hn : 7 ≤ n) (a : Fin ((n - 2) + (n - 2))) :
    1 ≤ (reverseRankEmbed hn a).val := by
  simp only [reverseRankEmbed_val]
  omega

private theorem reverseRankEmbed_add_three_lt
    {n : ℕ} (hn : 7 ≤ n) (a : Fin ((n - 2) + (n - 2))) :
    (reverseRankEmbed hn a).val + 3 < n + n := by
  have ha := a.isLt
  simp only [reverseRankEmbed_val]
  omega

private theorem reverseRankCompress_embed
    {n : ℕ} (hn : 7 ≤ n) (a : Fin ((n - 2) + (n - 2))) :
    reverseRankCompress hn (reverseRankEmbed hn a)
      (reverseRankEmbed_one_le hn a)
      (reverseRankEmbed_add_three_lt hn a) = a := by
  apply Fin.ext
  change (a.val + 1) - 1 = a.val
  omega

private theorem endpointCross_reverseRankEmbed_iff
    {n : ℕ} (hn : 7 ≤ n)
    (a b c d : Fin ((n - 2) + (n - 2))) :
    endpointCross (reverseRankEmbed hn a) (reverseRankEmbed hn b)
        (reverseRankEmbed hn c) (reverseRankEmbed hn d) ↔
      endpointCross a b c d := by
  exact endpointCross_strictMono_iff (reverseRankEmbed hn)
    (fin_strictMono_of_val_add (reverseRankEmbed hn)
      (reverseRankEmbed_val hn))
    a b c d

private theorem exists_forwardReductionData_of_cut
    {n : ℕ} [NeZero n] [NeZero (n + n)] [NeZero (n - 2)]
    [NeZero ((n - 2) + (n - 2))]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin (n + n))
    {i : Fin n} {t : Fin (n + n)}
    (hzero : (ru i = 0 ∧ t = rv i) ∨ (rv i = 0 ∧ t = ru i))
    (hsucc : min (ru (finRotate n i)) (rv (finRotate n i)) < t ∧
      t < max (ru (finRotate n i)) (rv (finRotate n i)))
    (hpred : min (ru ((finRotate n).symm i)) (rv ((finRotate n).symm i)) < t ∧
      t < max (ru ((finRotate n).symm i)) (rv ((finRotate n).symm i)))
    (ht : t.val = 3)
    (hright : ∀ j, j ≠ i → j ≠ finRotate n i →
      j ≠ (finRotate n).symm i → t < min (ru j) (rv j)) :
    ∃ ru' rv' : Fin (n - 2) → Fin ((n - 2) + (n - 2)),
      Nonempty (ForwardReductionData hn ru rv ru' rv') := by
  let z := forwardReducedZero hn
  let s := finRotate n i
  let p := (finRotate n).symm i
  let hs := max (ru s) (rv s)
  let hp := max (ru p) (rv p)
  have hhs4 : 4 ≤ hs.val := by
    have h := hsucc.2
    change t.val < hs.val at h
    omega
  have hhp4 : 4 ≤ hp.val := by
    have h := hpred.2
    change t.val < hp.val at h
    omega
  have hpos (k : Fin (n - 2)) (hk : k ≠ z) : 0 < k.val := by
    by_contra h
    apply hk
    apply Fin.ext
    change k.val = z.val
    dsimp [z, forwardReducedZero]
    omega
  have hsurv (k : Fin (n - 2)) (hk : k ≠ z) :
      4 ≤ (ru (forwardOldChordIndex hn i k)).val ∧
      4 ≤ (rv (forwardOldChordIndex hn i k)).val := by
    have hd := forwardOldChordIndex_avoids_deleted hn i k (hpos k hk)
    have hj := hright _ hd.1 hd.2.1 hd.2.2
    have hu := lt_of_lt_of_le hj
      (min_le_left
        (ru (forwardOldChordIndex hn i k))
        (rv (forwardOldChordIndex hn i k)))
    have hv := lt_of_lt_of_le hj
      (min_le_right
        (ru (forwardOldChordIndex hn i k))
        (rv (forwardOldChordIndex hn i k)))
    change t.val < (ru (forwardOldChordIndex hn i k)).val at hu
    change t.val < (rv (forwardOldChordIndex hn i k)).val at hv
    constructor <;> omega
  let oldL : Fin (n - 2) → Fin (n + n) := fun k =>
    if k = z then hs else ru (forwardOldChordIndex hn i k)
  let oldR : Fin (n - 2) → Fin (n + n) := fun k =>
    if k = z then hp else rv (forwardOldChordIndex hn i k)
  have hL4 (k : Fin (n - 2)) : 4 ≤ (oldL k).val := by
    by_cases hk : k = z
    · subst k
      simpa [oldL] using hhs4
    · simpa [oldL, hk] using (hsurv k hk).1
  have hR4 (k : Fin (n - 2)) : 4 ≤ (oldR k).val := by
    by_cases hk : k = z
    · subst k
      simpa [oldR] using hhp4
    · simpa [oldR, hk] using (hsurv k hk).2
  let ru' : Fin (n - 2) → Fin ((n - 2) + (n - 2)) :=
    fun k => forwardRankCompress hn (oldL k) (hL4 k)
  let rv' : Fin (n - 2) → Fin ((n - 2) + (n - 2)) :=
    fun k => forwardRankCompress hn (oldR k) (hR4 k)
  refine ⟨ru', rv', ⟨{
    i := i
    t := t
    zero := hzero
    succ := hsucc
    pred := hpred
    cut := ht
    zeroL := ?_
    zeroR := ?_
    survL := ?_
    survR := ?_ }⟩⟩
  · change forwardRankEmbed hn
      (forwardRankCompress hn (oldL z) (hL4 z)) =
        max (ru (finRotate n i)) (rv (finRotate n i))
    rw [forwardRankEmbed_compress]
    simp [oldL, z, hs, s]
  · change forwardRankEmbed hn
      (forwardRankCompress hn (oldR z) (hR4 z)) =
        max (ru ((finRotate n).symm i))
          (rv ((finRotate n).symm i))
    rw [forwardRankEmbed_compress]
    simp [oldR, z, hp, p]
  · intro k hk
    change forwardRankEmbed hn
      (forwardRankCompress hn (oldL k) (hL4 k)) =
        ru (forwardOldChordIndex hn i k)
    rw [forwardRankEmbed_compress]
    simp [oldL, z, hk]
  · intro k hk
    change forwardRankEmbed hn
      (forwardRankCompress hn (oldR k) (hR4 k)) =
        rv (forwardOldChordIndex hn i k)
    rw [forwardRankEmbed_compress]
    simp [oldR, z, hk]

private theorem exists_reverseReductionData_of_cut
    {n : ℕ} [NeZero n] [NeZero (n + n)] [NeZero (n - 2)]
    [NeZero ((n - 2) + (n - 2))]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin (n + n))
    (hru : Function.Injective ru) (hrv : Function.Injective rv)
    (hruv : ∀ a b, ru a ≠ rv b)
    {i : Fin n} {t : Fin (n + n)}
    (hzero : (ru i = 0 ∧ t = rv i) ∨ (rv i = 0 ∧ t = ru i))
    (htpos : 0 < t)
    (hsucc : min (ru (finRotate n i)) (rv (finRotate n i)) < t ∧
      t < max (ru (finRotate n i)) (rv (finRotate n i)))
    (hpred : min (ru ((finRotate n).symm i))
        (rv ((finRotate n).symm i)) < t ∧
      t < max (ru ((finRotate n).symm i))
        (rv ((finRotate n).symm i)))
    (ht : t.val + 3 = n + n)
    (hleft : ∀ j, j ≠ i → j ≠ finRotate n i →
      j ≠ (finRotate n).symm i → max (ru j) (rv j) < t) :
    ∃ ru' rv' : Fin (n - 2) → Fin ((n - 2) + (n - 2)),
      Nonempty (ReverseReductionData hn ru rv ru' rv') := by
  let z := forwardReducedZero hn
  let s := finRotate n i
  let p := (finRotate n).symm i
  let ls := min (ru s) (rv s)
  let lp := min (ru p) (rv p)
  obtain ⟨hsi, hpi, _⟩ :=
    finRotate_two_neighbours (by omega : 4 ≤ n) i
  have hsi' : s ≠ i := by
    simpa [s] using hsi
  have hpi' : p ≠ i := by
    simpa [p] using hpi
  have ht0 : t ≠ (0 : Fin (n + n)) := ne_of_gt htpos
  have hzform :
      (ru i = 0 ∧ rv i ≠ 0) ∨
        (rv i = 0 ∧ ru i ≠ 0) := by
    rcases hzero with h | h
    · exact Or.inl ⟨h.1, fun he => ht0 (h.2.trans he)⟩
    · exact Or.inr ⟨h.1, fun he => ht0 (h.2.trans he)⟩
  have hpos (j : Fin n) (hji : j ≠ i) :
      0 < (ru j).val ∧ 0 < (rv j).val :=
    reverse_endpoint_pos_of_ne_distinguished
      ru rv hru hrv hruv hzform hji
  have hls1 : 1 ≤ ls.val := by
    have h := hpos s hsi'
    simpa [ls] using one_le_min_val h.1 h.2
  have hlp1 : 1 ≤ lp.val := by
    have h := hpos p hpi'
    simpa [lp] using one_le_min_val h.1 h.2
  have hlsT : ls.val + 3 < n + n := by
    have h := hsucc.1
    change ls.val < t.val at h
    omega
  have hlpT : lp.val + 3 < n + n := by
    have h := hpred.1
    change lp.val < t.val at h
    omega
  have hkpos (k : Fin (n - 2)) (hk : k ≠ z) : 0 < k.val := by
    by_contra h
    apply hk
    apply Fin.ext
    change k.val = z.val
    dsimp [z, forwardReducedZero]
    omega
  have hsurv (k : Fin (n - 2)) (hk : k ≠ z) :
      1 ≤ (ru (forwardOldChordIndex hn i k)).val ∧
      1 ≤ (rv (forwardOldChordIndex hn i k)).val ∧
      (ru (forwardOldChordIndex hn i k)).val + 3 < n + n ∧
      (rv (forwardOldChordIndex hn i k)).val + 3 < n + n := by
    have hd :=
      forwardOldChordIndex_avoids_deleted hn i k (hkpos k hk)
    have hp0 := hpos _ hd.1
    have hj := hleft _ hd.1 hd.2.1 hd.2.2
    have hu : ru (forwardOldChordIndex hn i k) < t :=
      lt_of_le_of_lt (le_max_left _ _) hj
    have hv : rv (forwardOldChordIndex hn i k) < t :=
      lt_of_le_of_lt (le_max_right _ _) hj
    refine ⟨hp0.1, hp0.2, ?_, ?_⟩
    · change (ru (forwardOldChordIndex hn i k)).val < t.val at hu
      omega
    · change (rv (forwardOldChordIndex hn i k)).val < t.val at hv
      omega
  let oldL : Fin (n - 2) → Fin (n + n) := fun k =>
    if k = z then ls else ru (forwardOldChordIndex hn i k)
  let oldR : Fin (n - 2) → Fin (n + n) := fun k =>
    if k = z then lp else rv (forwardOldChordIndex hn i k)
  have hL1 (k : Fin (n - 2)) : 1 ≤ (oldL k).val := by
    by_cases hk : k = z
    · subst k
      simpa [oldL] using hls1
    · simpa [oldL, hk] using (hsurv k hk).1
  have hR1 (k : Fin (n - 2)) : 1 ≤ (oldR k).val := by
    by_cases hk : k = z
    · subst k
      simpa [oldR] using hlp1
    · simpa [oldR, hk] using (hsurv k hk).2.1
  have hLT (k : Fin (n - 2)) :
      (oldL k).val + 3 < n + n := by
    by_cases hk : k = z
    · subst k
      simpa [oldL] using hlsT
    · simpa [oldL, hk] using (hsurv k hk).2.2.1
  have hRT (k : Fin (n - 2)) :
      (oldR k).val + 3 < n + n := by
    by_cases hk : k = z
    · subst k
      simpa [oldR] using hlpT
    · simpa [oldR, hk] using (hsurv k hk).2.2.2
  let ru' : Fin (n - 2) → Fin ((n - 2) + (n - 2)) :=
    fun k =>
      reverseRankCompress hn (oldL k) (hL1 k) (hLT k)
  let rv' : Fin (n - 2) → Fin ((n - 2) + (n - 2)) :=
    fun k =>
      reverseRankCompress hn (oldR k) (hR1 k) (hRT k)
  refine ⟨ru', rv', ⟨{
    i := i
    t := t
    zero := hzero
    succ := hsucc
    pred := hpred
    cut := ht
    zeroL := ?_
    zeroR := ?_
    survL := ?_
    survR := ?_ }⟩⟩
  · change reverseRankEmbed hn
      (reverseRankCompress hn (oldL z) (hL1 z) (hLT z)) =
        min (ru (finRotate n i)) (rv (finRotate n i))
    rw [reverseRankEmbed_compress]
    simp [oldL, z, ls, s]
  · change reverseRankEmbed hn
      (reverseRankCompress hn (oldR z) (hR1 z) (hRT z)) =
        min (ru ((finRotate n).symm i))
          (rv ((finRotate n).symm i))
    rw [reverseRankEmbed_compress]
    simp [oldR, z, lp, p]
  · intro k hk
    change reverseRankEmbed hn
      (reverseRankCompress hn (oldL k) (hL1 k) (hLT k)) =
        ru (forwardOldChordIndex hn i k)
    rw [reverseRankEmbed_compress]
    simp [oldL, z, hk]
  · intro k hk
    change reverseRankEmbed hn
      (reverseRankCompress hn (oldR k) (hR1 k) (hRT k)) =
        rv (forwardOldChordIndex hn i k)
    rw [reverseRankEmbed_compress]
    simp [oldR, z, hk]

private theorem forwardReductionData_exact
    {n : ℕ} [NeZero n] [NeZero (n + n)] [NeZero (n - 2)]
    [NeZero ((n - 2) + (n - 2))]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin (n + n))
    (hru : Function.Injective ru) (hrv : Function.Injective rv)
    (hruv : ∀ a b, ru a ≠ rv b)
    (hcross : ∀ a b, a ≠ b →
      (endpointCross (ru a) (rv a) (ru b) (rv b) ↔
        finRotate n a = b ∨ finRotate n b = a))
    (ru' rv' : Fin (n - 2) → Fin ((n - 2) + (n - 2)))
    (D : ForwardReductionData hn ru rv ru' rv')
    (hmerge : ∀ j, j ≠ D.i → j ≠ finRotate n D.i →
      j ≠ (finRotate n).symm D.i →
      (endpointCross
        (max (ru (finRotate n D.i)) (rv (finRotate n D.i)))
        (max (ru ((finRotate n).symm D.i))
          (rv ((finRotate n).symm D.i)))
        (ru j) (rv j) ↔
        finRotate n (finRotate n D.i) = j ∨
        finRotate n j = (finRotate n).symm D.i)) :
    Function.Injective ru' ∧ Function.Injective rv' ∧
    (∀ a b, ru' a ≠ rv' b) ∧
    ∀ a b, a ≠ b →
      (endpointCross (ru' a) (rv' a) (ru' b) (rv' b) ↔
        finRotate (n - 2) a = b ∨ finRotate (n - 2) b = a) := by
  let z := forwardReducedZero hn
  let s := finRotate n D.i
  let p := (finRotate n).symm D.i
  let hs := max (ru s) (rv s)
  let hp := max (ru p) (rv p)
  obtain ⟨_, _, hsp0⟩ :=
    finRotate_two_neighbours (by omega : 4 ≤ n) D.i
  have hsp : s ≠ p := by
    simpa [s, p] using hsp0
  have hpos (k : Fin (n - 2)) (hk : k ≠ z) : 0 < k.val := by
    by_contra h
    apply hk
    apply Fin.ext
    change k.val = z.val
    dsimp [z, forwardReducedZero]
    omega
  have hdel (k : Fin (n - 2)) (hk : k ≠ z) :=
    forwardOldChordIndex_avoids_deleted hn D.i k (hpos k hk)
  have hzL : forwardRankEmbed hn (ru' z) = hs := by
    simpa [z, s, hs] using D.zeroL
  have hzR : forwardRankEmbed hn (rv' z) = hp := by
    simpa [z, p, hp] using D.zeroR
  have hLinj : Function.Injective ru' := by
    intro a b h
    by_cases ha : a = z
    · subst a
      by_cases hb : b = z
      · exact hb.symm
      · have hd := hdel b hb
        have hsj : s ≠ forwardOldChordIndex hn D.i b := by
          simpa [s] using hd.2.1.symm
        have hne :=
          (ordered_pair_max_ne_endpoints_of_ne
            ru rv hru hrv hruv hsj).1
        apply (hne ?_).elim
        calc
          hs = forwardRankEmbed hn (ru' z) := hzL.symm
          _ = forwardRankEmbed hn (ru' b) := congrArg _ h
          _ = ru (forwardOldChordIndex hn D.i b) := D.survL b hb
    · by_cases hb : b = z
      · subst b
        have hd := hdel a ha
        have hsj : s ≠ forwardOldChordIndex hn D.i a := by
          simpa [s] using hd.2.1.symm
        have hne :=
          (ordered_pair_max_ne_endpoints_of_ne
            ru rv hru hrv hruv hsj).1
        apply (hne ?_).elim
        calc
          hs = forwardRankEmbed hn (ru' z) := hzL.symm
          _ = forwardRankEmbed hn (ru' a) := congrArg _ h.symm
          _ = ru (forwardOldChordIndex hn D.i a) := D.survL a ha
      · apply forwardOldChordIndex_injective hn D.i
        apply hru
        calc
          ru (forwardOldChordIndex hn D.i a) =
              forwardRankEmbed hn (ru' a) :=
            (D.survL a ha).symm
          _ = forwardRankEmbed hn (ru' b) := congrArg _ h
          _ = ru (forwardOldChordIndex hn D.i b) := D.survL b hb
  have hRinj : Function.Injective rv' := by
    intro a b h
    by_cases ha : a = z
    · subst a
      by_cases hb : b = z
      · exact hb.symm
      · have hd := hdel b hb
        have hpj : p ≠ forwardOldChordIndex hn D.i b := by
          simpa [p] using hd.2.2.symm
        have hne :=
          (ordered_pair_max_ne_endpoints_of_ne
            ru rv hru hrv hruv hpj).2
        apply (hne ?_).elim
        calc
          hp = forwardRankEmbed hn (rv' z) := hzR.symm
          _ = forwardRankEmbed hn (rv' b) := congrArg _ h
          _ = rv (forwardOldChordIndex hn D.i b) := D.survR b hb
    · by_cases hb : b = z
      · subst b
        have hd := hdel a ha
        have hpj : p ≠ forwardOldChordIndex hn D.i a := by
          simpa [p] using hd.2.2.symm
        have hne :=
          (ordered_pair_max_ne_endpoints_of_ne
            ru rv hru hrv hruv hpj).2
        apply (hne ?_).elim
        calc
          hp = forwardRankEmbed hn (rv' z) := hzR.symm
          _ = forwardRankEmbed hn (rv' a) := congrArg _ h.symm
          _ = rv (forwardOldChordIndex hn D.i a) := D.survR a ha
      · apply forwardOldChordIndex_injective hn D.i
        apply hrv
        calc
          rv (forwardOldChordIndex hn D.i a) =
              forwardRankEmbed hn (rv' a) :=
            (D.survR a ha).symm
          _ = forwardRankEmbed hn (rv' b) := congrArg _ h
          _ = rv (forwardOldChordIndex hn D.i b) := D.survR b hb
  have hLR (a b : Fin (n - 2)) : ru' a ≠ rv' b := by
    intro h
    have he := congrArg (forwardRankEmbed hn) h
    by_cases ha : a = z
    · subst a
      by_cases hb : b = z
      · subst b
        exact
          (ordered_pair_max_ne_max_of_ne
            ru rv hru hrv hruv hsp)
            (hzL.symm.trans (he.trans hzR))
      · have hd := hdel b hb
        have hsj : s ≠ forwardOldChordIndex hn D.i b := by
          simpa [s] using hd.2.1.symm
        exact
          (ordered_pair_max_ne_endpoints_of_ne
            ru rv hru hrv hruv hsj).2
            (hzL.symm.trans (he.trans (D.survR b hb)))
    · by_cases hb : b = z
      · subst b
        have hd := hdel a ha
        have hpj : p ≠ forwardOldChordIndex hn D.i a := by
          simpa [p] using hd.2.2.symm
        exact
          (ordered_pair_max_ne_endpoints_of_ne
            ru rv hru hrv hruv hpj).1
            (hzR.symm.trans (he.symm.trans (D.survL a ha)))
      · exact hruv _ _
          ((D.survL a ha).symm.trans
            (he.trans (D.survR b hb)))
  have hq0 : forwardOldChordIndex hn D.i z = s := by
    simpa [z, s] using forwardOldChordIndex_zero hn D.i
  have hzeroCross (k : Fin (n - 2)) (hk : k ≠ z) :
      endpointCross hs hp
          (ru (forwardOldChordIndex hn D.i k))
          (rv (forwardOldChordIndex hn D.i k)) ↔
        finRotate (n - 2) z = k ∨
          finRotate (n - 2) k = z := by
    have hd := hdel k hk
    have hm := hmerge _ hd.1 hd.2.1 hd.2.2
    have h1 :
        finRotate n s = forwardOldChordIndex hn D.i k ↔
          finRotate (n - 2) z = k := by
      simpa only [hq0] using
        (forwardOldChordIndex_rotate_iff
          hn D.i z k (hpos k hk))
    have h2 :
        finRotate n (forwardOldChordIndex hn D.i k) = p ↔
          finRotate (n - 2) k = z := by
      simpa [p] using
        forwardOldChordIndex_rotate_pred_iff hn D.i k
    constructor
    · intro h
      rcases hm.mp h with h | h
      · exact Or.inl (h1.mp (by simpa [s] using h))
      · exact Or.inr (h2.mp (by simpa [p] using h))
    · rintro (h | h)
      · exact hm.mpr
          (Or.inl (by simpa [s] using h1.mpr h))
      · exact hm.mpr
          (Or.inr (by simpa [p] using h2.mpr h))
  refine ⟨hLinj, hRinj, hLR, ?_⟩
  intro a b hab
  have hemb :=
    endpointCross_forwardRankEmbed_iff
      hn (ru' a) (rv' a) (ru' b) (rv' b)
  by_cases ha : a = z
  · subst a
    have hb : b ≠ z := by
      intro h
      exact hab h.symm
    calc
      endpointCross (ru' z) (rv' z) (ru' b) (rv' b) ↔
          endpointCross
            (forwardRankEmbed hn (ru' z))
            (forwardRankEmbed hn (rv' z))
            (forwardRankEmbed hn (ru' b))
            (forwardRankEmbed hn (rv' b)) := hemb.symm
      _ ↔ endpointCross hs hp
          (ru (forwardOldChordIndex hn D.i b))
          (rv (forwardOldChordIndex hn D.i b)) := by
            rw [hzL, hzR, D.survL b hb, D.survR b hb]
      _ ↔ finRotate (n - 2) z = b ∨
          finRotate (n - 2) b = z := hzeroCross b hb
  · by_cases hb : b = z
    · subst b
      calc
        endpointCross (ru' a) (rv' a) (ru' z) (rv' z) ↔
            endpointCross
              (forwardRankEmbed hn (ru' a))
              (forwardRankEmbed hn (rv' a))
              (forwardRankEmbed hn (ru' z))
              (forwardRankEmbed hn (rv' z)) := hemb.symm
        _ ↔ endpointCross
            (ru (forwardOldChordIndex hn D.i a))
            (rv (forwardOldChordIndex hn D.i a))
            hs hp := by
              rw [D.survL a ha, D.survR a ha, hzL, hzR]
        _ ↔ endpointCross hs hp
            (ru (forwardOldChordIndex hn D.i a))
            (rv (forwardOldChordIndex hn D.i a)) :=
              endpointCross_comm _ _ _ _
        _ ↔ finRotate (n - 2) z = a ∨
            finRotate (n - 2) a = z := hzeroCross a ha
        _ ↔ finRotate (n - 2) a = z ∨
            finRotate (n - 2) z = a := or_comm
    · have hne :
          forwardOldChordIndex hn D.i a ≠
            forwardOldChordIndex hn D.i b := by
        intro h
        exact hab
          (forwardOldChordIndex_injective hn D.i h)
      have hc := hcross _ _ hne
      have h1 :=
        forwardOldChordIndex_rotate_iff
          hn D.i a b (hpos b hb)
      have h2 :=
        forwardOldChordIndex_rotate_iff
          hn D.i b a (hpos a ha)
      calc
        endpointCross (ru' a) (rv' a) (ru' b) (rv' b) ↔
            endpointCross
              (forwardRankEmbed hn (ru' a))
              (forwardRankEmbed hn (rv' a))
              (forwardRankEmbed hn (ru' b))
              (forwardRankEmbed hn (rv' b)) := hemb.symm
        _ ↔ endpointCross
            (ru (forwardOldChordIndex hn D.i a))
            (rv (forwardOldChordIndex hn D.i a))
            (ru (forwardOldChordIndex hn D.i b))
            (rv (forwardOldChordIndex hn D.i b)) := by
              rw [D.survL a ha, D.survR a ha,
                D.survL b hb, D.survR b hb]
        _ ↔ finRotate n (forwardOldChordIndex hn D.i a) =
              forwardOldChordIndex hn D.i b ∨
            finRotate n (forwardOldChordIndex hn D.i b) =
              forwardOldChordIndex hn D.i a := hc
        _ ↔ finRotate (n - 2) a = b ∨
            finRotate (n - 2) b = a := or_congr h1 h2

private theorem reverseReductionData_exact
    {n : ℕ} [NeZero n] [NeZero (n + n)] [NeZero (n - 2)]
    [NeZero ((n - 2) + (n - 2))]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin (n + n))
    (hru : Function.Injective ru) (hrv : Function.Injective rv)
    (hruv : ∀ a b, ru a ≠ rv b)
    (hcross : ∀ a b, a ≠ b →
      (endpointCross (ru a) (rv a) (ru b) (rv b) ↔
        finRotate n a = b ∨ finRotate n b = a))
    (ru' rv' : Fin (n - 2) → Fin ((n - 2) + (n - 2)))
    (D : ReverseReductionData hn ru rv ru' rv')
    (hmerge : ∀ j, j ≠ D.i → j ≠ finRotate n D.i →
      j ≠ (finRotate n).symm D.i →
      (endpointCross
        (min (ru (finRotate n D.i)) (rv (finRotate n D.i)))
        (min (ru ((finRotate n).symm D.i))
          (rv ((finRotate n).symm D.i)))
        (ru j) (rv j) ↔
        finRotate n (finRotate n D.i) = j ∨
        finRotate n j = (finRotate n).symm D.i)) :
    Function.Injective ru' ∧ Function.Injective rv' ∧
    (∀ a b, ru' a ≠ rv' b) ∧
    ∀ a b, a ≠ b →
      (endpointCross (ru' a) (rv' a) (ru' b) (rv' b) ↔
        finRotate (n - 2) a = b ∨ finRotate (n - 2) b = a) := by
  let z := forwardReducedZero hn
  let s := finRotate n D.i
  let p := (finRotate n).symm D.i
  let ls := min (ru s) (rv s)
  let lp := min (ru p) (rv p)
  obtain ⟨_, _, hsp0⟩ :=
    finRotate_two_neighbours (by omega : 4 ≤ n) D.i
  have hsp : s ≠ p := by
    simpa [s, p] using hsp0
  have hpos (k : Fin (n - 2)) (hk : k ≠ z) : 0 < k.val := by
    by_contra h
    apply hk
    apply Fin.ext
    change k.val = z.val
    dsimp [z, forwardReducedZero]
    omega
  have hdel (k : Fin (n - 2)) (hk : k ≠ z) :=
    forwardOldChordIndex_avoids_deleted hn D.i k (hpos k hk)
  have hzL : reverseRankEmbed hn (ru' z) = ls := by
    simpa [z, s, ls] using D.zeroL
  have hzR : reverseRankEmbed hn (rv' z) = lp := by
    simpa [z, p, lp] using D.zeroR
  have hLinj : Function.Injective ru' := by
    intro a b h
    by_cases ha : a = z
    · subst a
      by_cases hb : b = z
      · exact hb.symm
      · have hd := hdel b hb
        have hsj : s ≠ forwardOldChordIndex hn D.i b := by
          simpa [s] using hd.2.1.symm
        have hne :=
          (ordered_pair_min_ne_endpoints_of_ne
            ru rv hru hrv hruv hsj).1
        apply (hne ?_).elim
        calc
          ls = reverseRankEmbed hn (ru' z) := hzL.symm
          _ = reverseRankEmbed hn (ru' b) := congrArg _ h
          _ = ru (forwardOldChordIndex hn D.i b) := D.survL b hb
    · by_cases hb : b = z
      · subst b
        have hd := hdel a ha
        have hsj : s ≠ forwardOldChordIndex hn D.i a := by
          simpa [s] using hd.2.1.symm
        have hne :=
          (ordered_pair_min_ne_endpoints_of_ne
            ru rv hru hrv hruv hsj).1
        apply (hne ?_).elim
        calc
          ls = reverseRankEmbed hn (ru' z) := hzL.symm
          _ = reverseRankEmbed hn (ru' a) := congrArg _ h.symm
          _ = ru (forwardOldChordIndex hn D.i a) := D.survL a ha
      · apply forwardOldChordIndex_injective hn D.i
        apply hru
        calc
          ru (forwardOldChordIndex hn D.i a) =
              reverseRankEmbed hn (ru' a) := (D.survL a ha).symm
          _ = reverseRankEmbed hn (ru' b) := congrArg _ h
          _ = ru (forwardOldChordIndex hn D.i b) := D.survL b hb
  have hRinj : Function.Injective rv' := by
    intro a b h
    by_cases ha : a = z
    · subst a
      by_cases hb : b = z
      · exact hb.symm
      · have hd := hdel b hb
        have hpj : p ≠ forwardOldChordIndex hn D.i b := by
          simpa [p] using hd.2.2.symm
        have hne :=
          (ordered_pair_min_ne_endpoints_of_ne
            ru rv hru hrv hruv hpj).2
        apply (hne ?_).elim
        calc
          lp = reverseRankEmbed hn (rv' z) := hzR.symm
          _ = reverseRankEmbed hn (rv' b) := congrArg _ h
          _ = rv (forwardOldChordIndex hn D.i b) := D.survR b hb
    · by_cases hb : b = z
      · subst b
        have hd := hdel a ha
        have hpj : p ≠ forwardOldChordIndex hn D.i a := by
          simpa [p] using hd.2.2.symm
        have hne :=
          (ordered_pair_min_ne_endpoints_of_ne
            ru rv hru hrv hruv hpj).2
        apply (hne ?_).elim
        calc
          lp = reverseRankEmbed hn (rv' z) := hzR.symm
          _ = reverseRankEmbed hn (rv' a) := congrArg _ h.symm
          _ = rv (forwardOldChordIndex hn D.i a) := D.survR a ha
      · apply forwardOldChordIndex_injective hn D.i
        apply hrv
        calc
          rv (forwardOldChordIndex hn D.i a) =
              reverseRankEmbed hn (rv' a) := (D.survR a ha).symm
          _ = reverseRankEmbed hn (rv' b) := congrArg _ h
          _ = rv (forwardOldChordIndex hn D.i b) := D.survR b hb
  have hLR (a b : Fin (n - 2)) : ru' a ≠ rv' b := by
    intro h
    have he := congrArg (reverseRankEmbed hn) h
    by_cases ha : a = z
    · subst a
      by_cases hb : b = z
      · subst b
        exact
          (ordered_pair_min_ne_min_of_ne
            ru rv hru hrv hruv hsp)
            (hzL.symm.trans (he.trans hzR))
      · have hd := hdel b hb
        have hsj : s ≠ forwardOldChordIndex hn D.i b := by
          simpa [s] using hd.2.1.symm
        exact
          (ordered_pair_min_ne_endpoints_of_ne
            ru rv hru hrv hruv hsj).2
            (hzL.symm.trans (he.trans (D.survR b hb)))
    · by_cases hb : b = z
      · subst b
        have hd := hdel a ha
        have hpj : p ≠ forwardOldChordIndex hn D.i a := by
          simpa [p] using hd.2.2.symm
        exact
          (ordered_pair_min_ne_endpoints_of_ne
            ru rv hru hrv hruv hpj).1
            (hzR.symm.trans (he.symm.trans (D.survL a ha)))
      · exact hruv _ _
          ((D.survL a ha).symm.trans
            (he.trans (D.survR b hb)))
  have hq0 : forwardOldChordIndex hn D.i z = s := by
    simpa [z, s] using forwardOldChordIndex_zero hn D.i
  have hzeroCross (k : Fin (n - 2)) (hk : k ≠ z) :
      endpointCross ls lp
          (ru (forwardOldChordIndex hn D.i k))
          (rv (forwardOldChordIndex hn D.i k)) ↔
        finRotate (n - 2) z = k ∨
          finRotate (n - 2) k = z := by
    have hd := hdel k hk
    have hm := hmerge _ hd.1 hd.2.1 hd.2.2
    have h1 :
        finRotate n s = forwardOldChordIndex hn D.i k ↔
          finRotate (n - 2) z = k := by
      simpa only [hq0] using
        (forwardOldChordIndex_rotate_iff
          hn D.i z k (hpos k hk))
    have h2 :
        finRotate n (forwardOldChordIndex hn D.i k) = p ↔
          finRotate (n - 2) k = z := by
      simpa [p] using
        forwardOldChordIndex_rotate_pred_iff hn D.i k
    constructor
    · intro h
      rcases hm.mp h with h | h
      · exact Or.inl (h1.mp (by simpa [s] using h))
      · exact Or.inr (h2.mp (by simpa [p] using h))
    · rintro (h | h)
      · exact hm.mpr
          (Or.inl (by simpa [s] using h1.mpr h))
      · exact hm.mpr
          (Or.inr (by simpa [p] using h2.mpr h))
  refine ⟨hLinj, hRinj, hLR, ?_⟩
  intro a b hab
  have hemb :=
    endpointCross_reverseRankEmbed_iff
      hn (ru' a) (rv' a) (ru' b) (rv' b)
  by_cases ha : a = z
  · subst a
    have hb : b ≠ z := by
      intro h
      exact hab h.symm
    calc
      endpointCross (ru' z) (rv' z) (ru' b) (rv' b) ↔
          endpointCross
            (reverseRankEmbed hn (ru' z))
            (reverseRankEmbed hn (rv' z))
            (reverseRankEmbed hn (ru' b))
            (reverseRankEmbed hn (rv' b)) := hemb.symm
      _ ↔ endpointCross ls lp
          (ru (forwardOldChordIndex hn D.i b))
          (rv (forwardOldChordIndex hn D.i b)) := by
            rw [hzL, hzR, D.survL b hb, D.survR b hb]
      _ ↔ finRotate (n - 2) z = b ∨
          finRotate (n - 2) b = z := hzeroCross b hb
  · by_cases hb : b = z
    · subst b
      calc
        endpointCross (ru' a) (rv' a) (ru' z) (rv' z) ↔
            endpointCross
              (reverseRankEmbed hn (ru' a))
              (reverseRankEmbed hn (rv' a))
              (reverseRankEmbed hn (ru' z))
              (reverseRankEmbed hn (rv' z)) := hemb.symm
        _ ↔ endpointCross
            (ru (forwardOldChordIndex hn D.i a))
            (rv (forwardOldChordIndex hn D.i a))
            ls lp := by
              rw [D.survL a ha, D.survR a ha, hzL, hzR]
        _ ↔ endpointCross ls lp
            (ru (forwardOldChordIndex hn D.i a))
            (rv (forwardOldChordIndex hn D.i a)) :=
              endpointCross_comm _ _ _ _
        _ ↔ finRotate (n - 2) z = a ∨
            finRotate (n - 2) a = z := hzeroCross a ha
        _ ↔ finRotate (n - 2) a = z ∨
            finRotate (n - 2) z = a := or_comm
    · have hne :
          forwardOldChordIndex hn D.i a ≠
            forwardOldChordIndex hn D.i b := by
        intro h
        exact hab
          (forwardOldChordIndex_injective hn D.i h)
      have hc := hcross _ _ hne
      have h1 :=
        forwardOldChordIndex_rotate_iff
          hn D.i a b (hpos b hb)
      have h2 :=
        forwardOldChordIndex_rotate_iff
          hn D.i b a (hpos a ha)
      calc
        endpointCross (ru' a) (rv' a) (ru' b) (rv' b) ↔
            endpointCross
              (reverseRankEmbed hn (ru' a))
              (reverseRankEmbed hn (rv' a))
              (reverseRankEmbed hn (ru' b))
              (reverseRankEmbed hn (rv' b)) := hemb.symm
        _ ↔ endpointCross
            (ru (forwardOldChordIndex hn D.i a))
            (rv (forwardOldChordIndex hn D.i a))
            (ru (forwardOldChordIndex hn D.i b))
            (rv (forwardOldChordIndex hn D.i b)) := by
              rw [D.survL a ha, D.survR a ha,
                D.survL b hb, D.survR b hb]
        _ ↔ finRotate n (forwardOldChordIndex hn D.i a) =
              forwardOldChordIndex hn D.i b ∨
            finRotate n (forwardOldChordIndex hn D.i b) =
              forwardOldChordIndex hn D.i a := hc
        _ ↔ finRotate (n - 2) a = b ∨
            finRotate (n - 2) b = a := or_congr h1 h2

/-- Every exact ordered chord cycle of length at least seven reduces by two. -/
private theorem exists_orderedChordGraph_reduction
    {n : ℕ} [NeZero n] [NeZero (n + n)] [NeZero (n - 2)]
    [NeZero ((n - 2) + (n - 2))]
    (hn : 7 ≤ n)
    (ru rv : Fin n → Fin (n + n))
    (hru : Function.Injective ru)
    (hrv : Function.Injective rv)
    (hruv : ∀ a b, ru a ≠ rv b)
    (hcross : ∀ a b, a ≠ b →
      (endpointCross (ru a) (rv a) (ru b) (rv b) ↔
        finRotate n a = b ∨ finRotate n b = a)) :
    ∃ ru' rv' : Fin (n - 2) → Fin ((n - 2) + (n - 2)),
      Function.Injective ru' ∧ Function.Injective rv' ∧
      (∀ a b, ru' a ≠ rv' b) ∧
      (∀ a b, a ≠ b →
        (endpointCross (ru' a) (rv' a) (ru' b) (rv' b) ↔
          finRotate (n - 2) a = b ∨ finRotate (n - 2) b = a)) ∧
      HasTopologicalMinor
        (orderedChordGraph ru rv)
        (orderedChordGraph ru' rv') := by
  classical
  obtain ⟨i, t, hzero, htpos, _, hsucc, hpred, hside⟩ :=
    ordered_cycle_chord_diagram_zero_cut_exact_three
      hn ru rv hru hrv hruv hcross
  rcases hside with ⟨hright, ht⟩ | ⟨hleft, ht⟩
  · have hmerge : ∀ j, j ≠ i → j ≠ finRotate n i →
        j ≠ (finRotate n).symm i →
        (endpointCross
          (max (ru (finRotate n i)) (rv (finRotate n i)))
          (max (ru ((finRotate n).symm i))
            (rv ((finRotate n).symm i)))
          (ru j) (rv j) ↔
          finRotate n (finRotate n i) = j ∨
          finRotate n j = (finRotate n).symm i) := by
      intro j hji hjs hjp
      exact ordered_cycle_zero_cut_merged_high_cross_iff
        hn ru rv hru hrv hruv hcross
        hsucc hpred hright hji hjs hjp
    obtain ⟨ru', rv', ⟨D⟩⟩ :=
      exists_forwardReductionData_of_cut
        hn ru rv hzero hsucc hpred ht hright
    have hDi : D.i = i := by
      rcases D.zero with hD | hD <;> rcases hzero with hi | hi
      · exact hru (hD.1.trans hi.1.symm)
      · exact (hruv D.i i (hD.1.trans hi.1.symm)).elim
      · exact (hruv i D.i (hi.1.trans hD.1.symm)).elim
      · exact hrv (hD.1.trans hi.1.symm)
    have hmergeD := hmerge
    rw [← hDi] at hmergeD
    obtain ⟨hru', hrv', hruv', hcross'⟩ :=
      forwardReductionData_exact
        hn ru rv hru hrv hruv hcross ru' rv' D hmergeD
    exact ⟨ru', rv', hru', hrv', hruv', hcross',
      forwardReduction_topologicalMinor_of_data
        hn ru rv hru hrv hruv ru' rv' D⟩
  · have hmerge : ∀ j, j ≠ i → j ≠ finRotate n i →
        j ≠ (finRotate n).symm i →
        (endpointCross
          (min (ru (finRotate n i)) (rv (finRotate n i)))
          (min (ru ((finRotate n).symm i))
            (rv ((finRotate n).symm i)))
          (ru j) (rv j) ↔
          finRotate n (finRotate n i) = j ∨
          finRotate n j = (finRotate n).symm i) := by
      intro j hji hjs hjp
      exact ordered_cycle_zero_cut_merged_low_cross_iff_of_zero
        hn ru rv hru hrv hruv hcross hzero
        hsucc hpred hleft hji hjs hjp
    obtain ⟨ru', rv', ⟨D⟩⟩ :=
      exists_reverseReductionData_of_cut
        hn ru rv hru hrv hruv
        hzero htpos hsucc hpred ht hleft
    have hDi : D.i = i := by
      rcases D.zero with hD | hD <;> rcases hzero with hi | hi
      · exact hru (hD.1.trans hi.1.symm)
      · exact (hruv D.i i (hD.1.trans hi.1.symm)).elim
      · exact (hruv i D.i (hi.1.trans hD.1.symm)).elim
      · exact hrv (hD.1.trans hi.1.symm)
    have hmergeD := hmerge
    rw [← hDi] at hmergeD
    obtain ⟨hru', hrv', hruv', hcross'⟩ :=
      reverseReductionData_exact
        hn ru rv hru hrv hruv hcross ru' rv' D hmergeD
    exact ⟨ru', rv', hru', hrv', hruv', hcross',
      reverseReduction_topologicalMinor_of_data
        hn ru rv hru hrv hruv ru' rv' D⟩
end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-! ## Iteration of the ordered-chord reduction -/

private theorem hasTopologicalMinor_refl {W : Type*} (H : SimpleGraph W) :
    HasTopologicalMinor H H := by
  let f : H →g H := ⟨id, by intro a b h; exact h⟩
  exact ⟨Model.ofInjectiveHom f (by intro a b h; exact h)⟩

/-- Every exact odd ordered chord cycle with at least five chords contains
an exact five-chord ordered diagram as a topological minor. -/
private theorem exists_orderedChordGraph_reduction_to_five
    {n : ℕ} [NeZero n] [NeZero (n + n)]
    (hn : 5 ≤ n) (hodd : n % 2 = 1)
    (ru rv : Fin n → Fin (n + n))
    (hru : Function.Injective ru)
    (hrv : Function.Injective rv)
    (hruv : ∀ a b, ru a ≠ rv b)
    (hcross : ∀ a b, a ≠ b →
      (endpointCross (ru a) (rv a) (ru b) (rv b) ↔
        finRotate n a = b ∨ finRotate n b = a)) :
    ∃ ru5 rv5 : Fin 5 → Fin 10,
      Function.Injective ru5 ∧ Function.Injective rv5 ∧
      (∀ a b, ru5 a ≠ rv5 b) ∧
      (∀ a b, a ≠ b →
        (endpointCross (ru5 a) (rv5 a) (ru5 b) (rv5 b) ↔
          finRotate 5 a = b ∨ finRotate 5 b = a)) ∧
      HasTopologicalMinor
        (orderedChordGraph ru rv)
        (orderedChordGraph ru5 rv5) := by
  classical
  have aux :
      ∀ m : ℕ, ∀ [NeZero m] [NeZero (m + m)]
        (u v : Fin m → Fin (m + m)),
        Function.Injective u →
        Function.Injective v →
        (∀ a b, u a ≠ v b) →
        (∀ a b, a ≠ b →
          (endpointCross (u a) (v a) (u b) (v b) ↔
            finRotate m a = b ∨ finRotate m b = a)) →
        5 ≤ m → m % 2 = 1 →
        ∃ u5 v5 : Fin 5 → Fin 10,
          Function.Injective u5 ∧ Function.Injective v5 ∧
          (∀ a b, u5 a ≠ v5 b) ∧
          (∀ a b, a ≠ b →
            (endpointCross (u5 a) (v5 a) (u5 b) (v5 b) ↔
              finRotate 5 a = b ∨ finRotate 5 b = a)) ∧
          HasTopologicalMinor
            (orderedChordGraph u v)
            (orderedChordGraph u5 v5) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro _ _ u v hu hv huv hc hm5 hmo
      by_cases hm : m = 5
      · subst m
        exact ⟨u, v, hu, hv, huv, hc,
          hasTopologicalMinor_refl (orderedChordGraph u v)⟩
      · have hm7 : 7 ≤ m := by omega
        letI : NeZero (m - 2) := ⟨by omega⟩
        letI : NeZero ((m - 2) + (m - 2)) := ⟨by omega⟩
        obtain ⟨u', v', hu', hv', huv', hc', hred⟩ :=
          exists_orderedChordGraph_reduction
            hm7 u v hu hv huv hc
        have hlt : m - 2 < m := by omega
        have hm5' : 5 ≤ m - 2 := by omega
        have hmo' : (m - 2) % 2 = 1 := by omega
        obtain ⟨u5, v5, hu5, hv5, huv5, hc5, hred5⟩ :=
          ih (m - 2) hlt u' v' hu' hv' huv' hc' hm5' hmo'
        exact ⟨u5, v5, hu5, hv5, huv5, hc5, hred.trans hred5⟩
  exact aux n ru rv hru hrv hruv hcross hn hodd

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-! ## The exact five-chord base case -/

private theorem five_rank_C5_order_of_minimal
    (l r : Fin 5 → Fin 10)
    (hlr : ∀ i, l i < r i)
    (hmin : ∀ i, l 0 ≤ l i)
    (hsep : ∀ i j, i ≠ j →
      l i ≠ l j ∧ l i ≠ r j ∧ r i ≠ l j ∧ r i ≠ r j)
    (hcross : ∀ i j, i ≠ j →
      (endpointCross (l i) (r i) (l j) (r j) ↔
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
      (l j < l i ∧ l i < r j ∧ r j < r i) := by
    have h := (hcross i j hij).2 hc
    simpa only [endpointCross, min_eq_left (hlr i).le,
      max_eq_right (hlr i).le, min_eq_left (hlr j).le,
      max_eq_right (hlr j).le] using h
  have noncross (i j : Fin 5) (hij : i ≠ j)
      (hc : ¬(finRotate 5 i = j ∨ finRotate 5 j = i)) :
      ¬((l i < l j ∧ l j < r i ∧ r i < r j) ∨
        (l j < l i ∧ l i < r j ∧ r j < r i)) := by
    intro h
    apply hc
    apply (hcross i j hij).1
    simpa only [endpointCross, min_eq_left (hlr i).le,
      max_eq_right (hlr i).le, min_eq_left (hlr j).le,
      max_eq_right (hlr j).le] using h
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

private theorem orderedChordGraph_K33_standard
    (ru rv : Fin 5 → Fin 10)
    (h03 : (orderedChordGraph ru rv).Adj 0 3)
    (h18 : (orderedChordGraph ru rv).Adj 1 8)
    (h69 : (orderedChordGraph ru rv).Adj 6 9)
    (h47 : (orderedChordGraph ru rv).Adj 4 7)
    (h25 : (orderedChordGraph ru rv).Adj 2 5) :
    HasTopologicalMinor (orderedChordGraph ru rv) K33 := by
  classical
  let H := orderedChordGraph ru rv
  have hb (a : Fin 10) : H.Adj a (finRotate 10 a) := by
    simp [H]
  have h01 : H.Adj 0 1 := by
    simpa [finRotate_apply, Fin.val_add] using hb 0
  have h12 : H.Adj 1 2 := by
    simpa [finRotate_apply, Fin.val_add] using hb 1
  have h23 : H.Adj 2 3 := by
    simpa [finRotate_apply, Fin.val_add] using hb 2
  have h34 : H.Adj 3 4 := by
    simpa [finRotate_apply, Fin.val_add] using hb 3
  have h45 : H.Adj 4 5 := by
    simpa [finRotate_apply, Fin.val_add] using hb 4
  have h56 : H.Adj 5 6 := by
    simpa [finRotate_apply, Fin.val_add] using hb 5
  have h78 : H.Adj 7 8 := by
    simpa [finRotate_apply, Fin.val_add] using hb 7
  have h90 : H.Adj 9 0 := by
    simpa [finRotate_apply, Fin.val_add] using hb 9
  let U : H.Walk 0 5 :=
    threeEdgeWalk h90.symm h69.symm h56.symm
  let W : H.Walk 4 1 :=
    threeEdgeWalk h47 h78 h18.symm
  have hU : U.IsPath :=
    threeEdgeWalk_isPath h90.symm h69.symm h56.symm
      (by decide) (by decide) (by decide)
  have hW : W.IsPath :=
    threeEdgeWalk_isPath h47 h78 h18.symm
      (by decide) (by decide) (by decide)
  let A01 := h01.toWalk
  let A12 := h12.toWalk
  let A23 := h23.toWalk
  let A34 := h34.toWalk
  let A45 := h45.toWalk
  let P03 := h03.toWalk
  let P25 := h25.toWalk
  let b : Fin 3 ⊕ Fin 3 ↪ Fin 10 :=
    { toFun := Sum.elim ![0, 2, 4] ![1, 3, 5]
      inj' := by decide }
  let q : ∀ i j : Fin 3, H.Walk (b (.inl i)) (b (.inr j)) :=
    Fin.cases
      (Fin.cases A01
        (Fin.cases P03 (Fin.cases U (fun j => j.elim0))))
      (Fin.cases
        (Fin.cases A12.reverse
          (Fin.cases A23 (Fin.cases P25 (fun j => j.elim0))))
        (Fin.cases
          (Fin.cases W
            (Fin.cases A34.reverse
              (Fin.cases A45 (fun j => j.elim0))))
          (fun i => i.elim0)))
  let labels : Fin 3 → Fin 3 → Finset (Fin 10) :=
    ![![∅, ∅, {9, 6}], ![∅, ∅, ∅], ![{7, 8}, ∅, ∅]]
  have hq (i j : Fin 3) : (q i j).IsPath := by
    fin_cases i <;> fin_cases j
    · exact Walk.IsPath.of_adj h01
    · exact Walk.IsPath.of_adj h03
    · exact hU
    · exact (Walk.IsPath.of_adj h12).reverse
    · exact Walk.IsPath.of_adj h23
    · exact Walk.IsPath.of_adj h25
    · exact hW
    · exact (Walk.IsPath.of_adj h34).reverse
    · exact Walk.IsPath.of_adj h45
  have hloc (i j : Fin 3) {z : Fin 10}
      (hz : z ∈ internalVertexSet (q i j)) :
      z ∈ labels i j := by
    fin_cases i <;> fin_cases j
    · change z ∈ internalVertexSet A01 at hz
      simp [A01] at hz
    · change z ∈ internalVertexSet P03 at hz
      simp [P03] at hz
    · change z ∈ internalVertexSet U at hz
      rcases threeEdgeWalk_internal h90.symm h69.symm h56.symm hz with rfl | rfl <;>
        simp [labels]
    · change z ∈ internalVertexSet A12.reverse at hz
      rw [internalVertexSet_reverse] at hz
      simp [A12] at hz
    · change z ∈ internalVertexSet A23 at hz
      simp [A23] at hz
    · change z ∈ internalVertexSet P25 at hz
      simp [P25] at hz
    · change z ∈ internalVertexSet W at hz
      rcases threeEdgeWalk_internal h47 h78 h18.symm hz with rfl | rfl <;>
        simp [labels]
    · change z ∈ internalVertexSet A34.reverse at hz
      rw [internalVertexSet_reverse] at hz
      simp [A34] at hz
    · change z ∈ internalVertexSet A45 at hz
      simp [A45] at hz
  have havoid (i j : Fin 3) {z : Fin 10}
      (hz : z ∈ internalVertexSet (q i j)) :
      z ∉ Set.range b := by
    have hz' := hloc i j hz
    rintro ⟨w, rfl⟩
    fin_cases i <;> fin_cases j <;>
      rcases w with w | w <;> fin_cases w <;>
      simp [b, labels] at hz'
  have hlabels : ∀ i j k l, (i, j) ≠ (k, l) →
      Disjoint (labels i j) (labels k l) := by
    decide
  have hd (i j k l : Fin 3) (hne : (i, j) ≠ (k, l)) :
      Disjoint (internalVertexSet (q i j))
        (internalVertexSet (q k l)) := by
    apply Set.disjoint_left.mpr
    intro z hz hz'
    exact Finset.disjoint_left.mp (hlabels i j k l hne)
      (hloc i j hz) (hloc k l hz')
  exact ⟨Model.ofBipartitePaths b q hq
    (fun i j _ hz => havoid i j hz) hd⟩

private theorem orderedChordGraph_K33_shifted
    (ru rv : Fin 5 → Fin 10)
    (h07 : (orderedChordGraph ru rv).Adj 0 7)
    (h29 : (orderedChordGraph ru rv).Adj 2 9)
    (h14 : (orderedChordGraph ru rv).Adj 1 4)
    (h36 : (orderedChordGraph ru rv).Adj 3 6)
    (h58 : (orderedChordGraph ru rv).Adj 5 8) :
    HasTopologicalMinor (orderedChordGraph ru rv) K33 := by
  classical
  let H := orderedChordGraph ru rv
  have hb (a : Fin 10) : H.Adj a (finRotate 10 a) := by
    simp [H]
  have h01 : H.Adj 0 1 := by
    simpa [finRotate_apply, Fin.val_add] using hb 0
  have h23 : H.Adj 2 3 := by
    simpa [finRotate_apply, Fin.val_add] using hb 2
  have h34 : H.Adj 3 4 := by
    simpa [finRotate_apply, Fin.val_add] using hb 3
  have h45 : H.Adj 4 5 := by
    simpa [finRotate_apply, Fin.val_add] using hb 4
  have h56 : H.Adj 5 6 := by
    simpa [finRotate_apply, Fin.val_add] using hb 5
  have h67 : H.Adj 6 7 := by
    simpa [finRotate_apply, Fin.val_add] using hb 6
  have h78 : H.Adj 7 8 := by
    simpa [finRotate_apply, Fin.val_add] using hb 7
  have h89 : H.Adj 8 9 := by
    simpa [finRotate_apply, Fin.val_add] using hb 8
  let L : H.Walk 4 7 :=
    threeEdgeWalk h14.symm h01.symm h07
  let M : H.Walk 8 3 :=
    threeEdgeWalk h89 h29.symm h23
  have hL : L.IsPath :=
    threeEdgeWalk_isPath h14.symm h01.symm h07
      (by decide) (by decide) (by decide)
  have hM : M.IsPath :=
    threeEdgeWalk_isPath h89 h29.symm h23
      (by decide) (by decide) (by decide)
  let A34 := h34.toWalk
  let A45 := h45.toWalk
  let A56 := h56.toWalk
  let A67 := h67.toWalk
  let A78 := h78.toWalk
  let P36 := h36.toWalk
  let P58 := h58.toWalk
  let b : Fin 3 ⊕ Fin 3 ↪ Fin 10 :=
    { toFun := Sum.elim ![4, 6, 8] ![3, 5, 7]
      inj' := by decide }
  let q : ∀ i j : Fin 3, H.Walk (b (.inl i)) (b (.inr j)) :=
    Fin.cases
      (Fin.cases A34.reverse
        (Fin.cases A45 (Fin.cases L (fun j => j.elim0))))
      (Fin.cases
        (Fin.cases P36.reverse
          (Fin.cases A56.reverse (Fin.cases A67 (fun j => j.elim0))))
        (Fin.cases
          (Fin.cases M
            (Fin.cases P58.reverse
              (Fin.cases A78.reverse (fun j => j.elim0))))
          (fun i => i.elim0)))
  let labels : Fin 3 → Fin 3 → Finset (Fin 10) :=
    ![![∅, ∅, {1, 0}], ![∅, ∅, ∅], ![{9, 2}, ∅, ∅]]
  have hq (i j : Fin 3) : (q i j).IsPath := by
    fin_cases i <;> fin_cases j
    · exact (Walk.IsPath.of_adj h34).reverse
    · exact Walk.IsPath.of_adj h45
    · exact hL
    · exact (Walk.IsPath.of_adj h36).reverse
    · exact (Walk.IsPath.of_adj h56).reverse
    · exact Walk.IsPath.of_adj h67
    · exact hM
    · exact (Walk.IsPath.of_adj h58).reverse
    · exact (Walk.IsPath.of_adj h78).reverse
  have hloc (i j : Fin 3) {z : Fin 10}
      (hz : z ∈ internalVertexSet (q i j)) :
      z ∈ labels i j := by
    fin_cases i <;> fin_cases j
    · change z ∈ internalVertexSet A34.reverse at hz
      rw [internalVertexSet_reverse] at hz
      simp [A34] at hz
    · change z ∈ internalVertexSet A45 at hz
      simp [A45] at hz
    · change z ∈ internalVertexSet L at hz
      rcases threeEdgeWalk_internal h14.symm h01.symm h07 hz with rfl | rfl <;>
        simp [labels]
    · change z ∈ internalVertexSet P36.reverse at hz
      rw [internalVertexSet_reverse] at hz
      simp [P36] at hz
    · change z ∈ internalVertexSet A56.reverse at hz
      rw [internalVertexSet_reverse] at hz
      simp [A56] at hz
    · change z ∈ internalVertexSet A67 at hz
      simp [A67] at hz
    · change z ∈ internalVertexSet M at hz
      rcases threeEdgeWalk_internal h89 h29.symm h23 hz with rfl | rfl <;>
        simp [labels]
    · change z ∈ internalVertexSet P58.reverse at hz
      rw [internalVertexSet_reverse] at hz
      simp [P58] at hz
    · change z ∈ internalVertexSet A78.reverse at hz
      rw [internalVertexSet_reverse] at hz
      simp [A78] at hz
  have havoid (i j : Fin 3) {z : Fin 10}
      (hz : z ∈ internalVertexSet (q i j)) :
      z ∉ Set.range b := by
    have hz' := hloc i j hz
    rintro ⟨w, rfl⟩
    fin_cases i <;> fin_cases j <;>
      rcases w with w | w <;> fin_cases w <;>
      simp [b, labels] at hz'
  have hlabels : ∀ i j k l, (i, j) ≠ (k, l) →
      Disjoint (labels i j) (labels k l) := by
    decide
  have hd (i j k l : Fin 3) (hne : (i, j) ≠ (k, l)) :
      Disjoint (internalVertexSet (q i j))
        (internalVertexSet (q k l)) := by
    apply Set.disjoint_left.mpr
    intro z hz hz'
    exact Finset.disjoint_left.mp (hlabels i j k l hne)
      (hloc i j hz) (hloc k l hz')
  exact ⟨Model.ofBipartitePaths b q hq
    (fun i j _ hz => havoid i j hz) hd⟩

private theorem orderedChordGraph_K33_C5_minimal
    (ru rv : Fin 5 → Fin 10)
    (hru : Function.Injective ru)
    (hrv : Function.Injective rv)
    (hruv : ∀ a b, ru a ≠ rv b)
    (e : Fin 5 ↪ Fin 5)
    (hmin : ∀ i,
      min (ru (e 0)) (rv (e 0)) ≤
        min (ru (e i)) (rv (e i)))
    (hcross : ∀ i j, i ≠ j →
      (endpointCross
        (ru (e i)) (rv (e i))
        (ru (e j)) (rv (e j)) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i)) :
    HasTopologicalMinor (orderedChordGraph ru rv) K33 := by
  classical
  let l : Fin 5 → Fin 10 := fun i => min (ru (e i)) (rv (e i))
  let r : Fin 5 → Fin 10 := fun i => max (ru (e i)) (rv (e i))
  have hlr (i : Fin 5) : l i < r i := by
    have hne : ru (e i) ≠ rv (e i) := hruv _ _
    rcases lt_or_gt_of_ne hne with h | h
    · simpa [l, r, min_eq_left h.le, max_eq_right h.le] using h
    · simpa [l, r, min_eq_right h.le, max_eq_left h.le] using h
  have hsep : ∀ i j, i ≠ j →
      l i ≠ l j ∧ l i ≠ r j ∧ r i ≠ l j ∧ r i ≠ r j := by
    intro i j hij
    have hij' : e i ≠ e j := e.injective.ne hij
    exact ⟨by simpa [l] using
      ordered_pair_min_ne_min_of_ne ru rv hru hrv hruv hij',
      by simpa [l, r] using
        ordered_pair_min_ne_max_of_ne ru rv hru hrv hruv hij',
      by simpa [l, r] using
        ordered_pair_max_ne_min_of_ne ru rv hru hrv hruv hij',
      by simpa [r] using
        ordered_pair_max_ne_max_of_ne ru rv hru hrv hruv hij'⟩
  have hcross' : ∀ i j, i ≠ j →
      (endpointCross (l i) (r i) (l j) (r j) ↔
        finRotate 5 i = j ∨ finRotate 5 j = i) := by
    intro i j hij
    calc
      endpointCross (l i) (r i) (l j) (r j) ↔
          endpointCross (ru (e i)) (rv (e i))
            (ru (e j)) (rv (e j)) := by
        simpa [l, r] using
          endpointCross_min_max_pairs_iff
            (ru (e i)) (rv (e i)) (ru (e j)) (rv (e j))
      _ ↔ finRotate 5 i = j ∨ finRotate 5 j = i :=
        hcross i j hij
  have hmin' (i : Fin 5) : l 0 ≤ l i := by
    simpa [l] using hmin i
  have chain10 :
      ∀ {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Fin 10},
        a0 < a1 → a1 < a2 → a2 < a3 → a3 < a4 →
        a4 < a5 → a5 < a6 → a6 < a7 → a7 < a8 → a8 < a9 →
        a0 = 0 ∧ a1 = 1 ∧ a2 = 2 ∧ a3 = 3 ∧ a4 = 4 ∧
        a5 = 5 ∧ a6 = 6 ∧ a7 = 7 ∧ a8 = 8 ∧ a9 = 9 := by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
      h01 h12 h23 h34 h45 h56 h67 h78 h89
    have v0 : a0.val = 0 := by omega
    have v1 : a1.val = 1 := by omega
    have v2 : a2.val = 2 := by omega
    have v3 : a3.val = 3 := by omega
    have v4 : a4.val = 4 := by omega
    have v5 : a5.val = 5 := by omega
    have v6 : a6.val = 6 := by omega
    have v7 : a7.val = 7 := by omega
    have v8 : a8.val = 8 := by omega
    have v9 : a9.val = 9 := by omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply Fin.ext
      simpa using v0
    · apply Fin.ext
      simpa using v1
    · apply Fin.ext
      simpa using v2
    · apply Fin.ext
      simpa using v3
    · apply Fin.ext
      simpa using v4
    · apply Fin.ext
      simpa using v5
    · apply Fin.ext
      simpa using v6
    · apply Fin.ext
      simpa using v7
    · apply Fin.ext
      simpa using v8
    · apply Fin.ext
      simpa using v9
  rcases five_rank_C5_order_of_minimal
      l r hlr hmin' hsep hcross' with hA | hB | hC | hD
  · rcases hA with
      ⟨h01, h14, h40, h03, h34, h42, h23, h31, h12⟩
    obtain ⟨el0, el1, el4, er0, el3, er4, el2, er3, er1, er2⟩ :=
      chain10 h01 h14 h40 h03 h34 h42 h23 h31 h12
    have q03 := orderedChordGraph_min_max_adj ru rv hruv (e 0)
    have q18 := orderedChordGraph_min_max_adj ru rv hruv (e 1)
    have q69 := orderedChordGraph_min_max_adj ru rv hruv (e 2)
    have q47 := orderedChordGraph_min_max_adj ru rv hruv (e 3)
    have q25 := orderedChordGraph_min_max_adj ru rv hruv (e 4)
    change (orderedChordGraph ru rv).Adj (l 0) (r 0) at q03
    change (orderedChordGraph ru rv).Adj (l 1) (r 1) at q18
    change (orderedChordGraph ru rv).Adj (l 2) (r 2) at q69
    change (orderedChordGraph ru rv).Adj (l 3) (r 3) at q47
    change (orderedChordGraph ru rv).Adj (l 4) (r 4) at q25
    exact orderedChordGraph_K33_standard ru rv
      (by simpa [el0, er0] using q03)
      (by simpa [el1, er1] using q18)
      (by simpa [el2, er2] using q69)
      (by simpa [el3, er3] using q47)
      (by simpa [el4, er4] using q25)
  · rcases hB with
      ⟨h02, h21, h13, h32, h24, h43, h30, h04, h41⟩
    obtain ⟨el0, el2, el1, el3, er2, el4, er3, er0, er4, er1⟩ :=
      chain10 h02 h21 h13 h32 h24 h43 h30 h04 h41
    have q07 := orderedChordGraph_min_max_adj ru rv hruv (e 0)
    have q29 := orderedChordGraph_min_max_adj ru rv hruv (e 1)
    have q14 := orderedChordGraph_min_max_adj ru rv hruv (e 2)
    have q36 := orderedChordGraph_min_max_adj ru rv hruv (e 3)
    have q58 := orderedChordGraph_min_max_adj ru rv hruv (e 4)
    change (orderedChordGraph ru rv).Adj (l 0) (r 0) at q07
    change (orderedChordGraph ru rv).Adj (l 1) (r 1) at q29
    change (orderedChordGraph ru rv).Adj (l 2) (r 2) at q14
    change (orderedChordGraph ru rv).Adj (l 3) (r 3) at q36
    change (orderedChordGraph ru rv).Adj (l 4) (r 4) at q58
    exact orderedChordGraph_K33_shifted ru rv
      (by simpa [el0, er0] using q07)
      (by simpa [el1, er1] using q29)
      (by simpa [el2, er2] using q14)
      (by simpa [el3, er3] using q36)
      (by simpa [el4, er4] using q58)
  · rcases hC with
      ⟨h03, h34, h42, h23, h31, h12, h20, h01, h14⟩
    obtain ⟨el0, el3, el4, el2, er3, el1, er2, er0, er1, er4⟩ :=
      chain10 h03 h34 h42 h23 h31 h12 h20 h01 h14
    have q07 := orderedChordGraph_min_max_adj ru rv hruv (e 0)
    have q29 := orderedChordGraph_min_max_adj ru rv hruv (e 4)
    have q14 := orderedChordGraph_min_max_adj ru rv hruv (e 3)
    have q36 := orderedChordGraph_min_max_adj ru rv hruv (e 2)
    have q58 := orderedChordGraph_min_max_adj ru rv hruv (e 1)
    change (orderedChordGraph ru rv).Adj (l 0) (r 0) at q07
    change (orderedChordGraph ru rv).Adj (l 4) (r 4) at q29
    change (orderedChordGraph ru rv).Adj (l 3) (r 3) at q14
    change (orderedChordGraph ru rv).Adj (l 2) (r 2) at q36
    change (orderedChordGraph ru rv).Adj (l 1) (r 1) at q58
    exact orderedChordGraph_K33_shifted ru rv
      (by simpa [el0, er0] using q07)
      (by simpa [el4, er4] using q29)
      (by simpa [el3, er3] using q14)
      (by simpa [el2, er2] using q36)
      (by simpa [el1, er1] using q58)
  · rcases hD with
      ⟨h04, h41, h10, h02, h21, h13, h32, h24, h43⟩
    obtain ⟨el0, el4, el1, er0, el2, er1, el3, er2, er4, er3⟩ :=
      chain10 h04 h41 h10 h02 h21 h13 h32 h24 h43
    have q03 := orderedChordGraph_min_max_adj ru rv hruv (e 0)
    have q18 := orderedChordGraph_min_max_adj ru rv hruv (e 4)
    have q69 := orderedChordGraph_min_max_adj ru rv hruv (e 3)
    have q47 := orderedChordGraph_min_max_adj ru rv hruv (e 2)
    have q25 := orderedChordGraph_min_max_adj ru rv hruv (e 1)
    change (orderedChordGraph ru rv).Adj (l 0) (r 0) at q03
    change (orderedChordGraph ru rv).Adj (l 4) (r 4) at q18
    change (orderedChordGraph ru rv).Adj (l 3) (r 3) at q69
    change (orderedChordGraph ru rv).Adj (l 2) (r 2) at q47
    change (orderedChordGraph ru rv).Adj (l 1) (r 1) at q25
    exact orderedChordGraph_K33_standard ru rv
      (by simpa [el0, er0] using q03)
      (by simpa [el4, er4] using q18)
      (by simpa [el3, er3] using q69)
      (by simpa [el2, er2] using q47)
      (by simpa [el1, er1] using q25)

/-- Every exact five-chord ordered diagram contains a subdivision of K33. -/
private theorem hasTopologicalMinor_K33_of_orderedChordGraph_C5
    (ru rv : Fin 5 → Fin 10)
    (hru : Function.Injective ru)
    (hrv : Function.Injective rv)
    (hruv : ∀ a b, ru a ≠ rv b)
    (hcross : ∀ a b, a ≠ b →
      (endpointCross (ru a) (rv a) (ru b) (rv b) ↔
        finRotate 5 a = b ∨ finRotate 5 b = a)) :
    HasTopologicalMinor (orderedChordGraph ru rv) K33 := by
  classical
  let l : Fin 5 → Fin 10 := fun i => min (ru i) (rv i)
  let k01 : Fin 5 := if l 0 ≤ l 1 then 0 else 1
  let k012 : Fin 5 := if l k01 ≤ l 2 then k01 else 2
  let k0123 : Fin 5 := if l k012 ≤ l 3 then k012 else 3
  let k : Fin 5 := if l k0123 ≤ l 4 then k0123 else 4
  have hk01 : l k01 ≤ l 0 ∧ l k01 ≤ l 1 := by
    dsimp [k01]
    split_ifs with h
    · exact ⟨le_rfl, h⟩
    · constructor <;> omega
  have hk012 : l k012 ≤ l 0 ∧ l k012 ≤ l 1 ∧ l k012 ≤ l 2 := by
    dsimp [k012]
    split_ifs with h
    · exact ⟨hk01.1, hk01.2, h⟩
    · have h2 : l 2 ≤ l k01 := by omega
      exact ⟨h2.trans hk01.1, h2.trans hk01.2, le_rfl⟩
  have hk0123 : l k0123 ≤ l 0 ∧ l k0123 ≤ l 1 ∧
      l k0123 ≤ l 2 ∧ l k0123 ≤ l 3 := by
    dsimp [k0123]
    split_ifs with h
    · exact ⟨hk012.1, hk012.2.1, hk012.2.2, h⟩
    · have h3 : l 3 ≤ l k012 := by omega
      exact ⟨h3.trans hk012.1, h3.trans hk012.2.1,
        h3.trans hk012.2.2, le_rfl⟩
  have hkall : l k ≤ l 0 ∧ l k ≤ l 1 ∧ l k ≤ l 2 ∧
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
  have relabel
      (e : Fin 5 ↪ Fin 5)
      (he0 : e 0 = k)
      (hrot : ∀ i, e (finRotate 5 i) = finRotate 5 (e i)) :
      HasTopologicalMinor (orderedChordGraph ru rv) K33 := by
    have hmin' (i : Fin 5) :
        min (ru (e 0)) (rv (e 0)) ≤
          min (ru (e i)) (rv (e i)) := by
      change l (e 0) ≤ l (e i)
      rw [he0]
      exact hminK (e i)
    have hcross' : ∀ i j, i ≠ j →
        (endpointCross
          (ru (e i)) (rv (e i))
          (ru (e j)) (rv (e j)) ↔
          finRotate 5 i = j ∨ finRotate 5 j = i) := by
      intro i j hij
      have hij' : e i ≠ e j := e.injective.ne hij
      constructor
      · intro h
        rcases (hcross (e i) (e j) hij').1 h with h | h
        · left
          apply e.injective
          rw [hrot i]
          exact h
        · right
          apply e.injective
          rw [hrot j]
          exact h
      · rintro (h | h)
        · apply (hcross (e i) (e j) hij').2
          left
          exact (hrot i).symm.trans (congrArg e h)
        · apply (hcross (e i) (e j) hij').2
          right
          exact (hrot j).symm.trans (congrArg e h)
    exact orderedChordGraph_K33_C5_minimal
      ru rv hru hrv hruv e hmin' hcross'
  have hkval : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨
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

/-- Every exact odd ordered chord diagram with at least five chords
contains a subdivision of K33. -/
theorem hasTopologicalMinor_K33_of_odd_orderedChordGraph
    {n : ℕ} [NeZero n] [NeZero (n + n)]
    (hn : 5 ≤ n) (hodd : n % 2 = 1)
    (ru rv : Fin n → Fin (n + n))
    (hru : Function.Injective ru)
    (hrv : Function.Injective rv)
    (hruv : ∀ a b, ru a ≠ rv b)
    (hcross : ∀ a b, a ≠ b →
      (endpointCross (ru a) (rv a) (ru b) (rv b) ↔
        finRotate n a = b ∨ finRotate n b = a)) :
    HasTopologicalMinor (orderedChordGraph ru rv) K33 := by
  obtain ⟨ru5, rv5, hru5, hrv5, hruv5, hcross5, hred⟩ :=
    exists_orderedChordGraph_reduction_to_five
      hn hodd ru rv hru hrv hruv hcross
  exact hred.trans
    (hasTopologicalMinor_K33_of_orderedChordGraph_C5
      ru5 rv5 hru5 hrv5 hruv5 hcross5)

end GraphFormalization.CycleBridge.Cycle

namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)

/-! ## Close the separated long odd conflict-cycle branch -/

/-- A long chordless odd conflict cycle either already contains `K₃,₃`,
or its selected endpoint pairs have a nonconsecutive overlap. -/
theorem hasTopologicalMinor_K33_or_nonconsecutive_overlap_of_long_cycle
    (D : Cycle C.conflictGraph)
    (hD : D.walk.IsChordless)
    (hodd : D.walk.length % 2 = 1)
    (hlen : 7 ≤ D.walk.length) :
    HasTopologicalMinor G K33 ∨
      ∃ x y : Fin D.walk.length → V,
        ∃ routes : ∀ i, (D.vertexAt i).Route (x i) (y i),
          (∀ i j, i ≠ j →
            (C.Alternates ({x i, y i} : Set V) ({x j, y j} : Set V) ↔
              finRotate D.walk.length i = j ∨
              finRotate D.walk.length j = i)) ∧
          (∀ i j, i ≠ j →
            Disjoint (internalVertexSet (routes i).walk)
              (internalVertexSet (routes j).walk)) ∧
          ∃ i j : Fin D.walk.length,
            i ≠ j ∧
            finRotate D.walk.length i ≠ j ∧
            finRotate D.walk.length j ≠ i ∧
            ¬ Disjoint ({x i, y i} : Set V) ({x j, y j} : Set V) := by
  classical
  obtain ⟨x, y, routes, hAlt, hInt, hsep | hov⟩ :=
    C.exists_ordered_chord_diagram_or_nonconsecutive_overlap D hD hlen
  · obtain ⟨f, ru, rv, hru, hrv, hruv, hfx, hfy, hcross⟩ := hsep
    letI : NeZero D.walk.length := ⟨by omega⟩
    letI : NeZero (D.walk.length + D.walk.length) := ⟨by omega⟩
    have hGO :
        HasTopologicalMinor G (orderedChordGraph ru rv) :=
      orderedChordGraph_topologicalMinor
        C (by omega) D.vertexAt x y routes f ru rv hfx hfy
    have hOK :
        HasTopologicalMinor (orderedChordGraph ru rv) K33 :=
      hasTopologicalMinor_K33_of_odd_orderedChordGraph
        (n := D.walk.length) (by omega) hodd
        ru rv hru hrv hruv hcross
    exact Or.inl (hGO.trans hOK)
  · exact Or.inr ⟨x, y, routes, hAlt, hInt, hov⟩

end GraphFormalization.CycleBridge.Cycle

end
