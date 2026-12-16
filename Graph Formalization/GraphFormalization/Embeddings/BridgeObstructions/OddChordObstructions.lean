import GraphFormalization.Embeddings.BridgeObstructions.Core

section

set_option maxHeartbeats 200000000


/-!
## Splitting endpoint occurrences

Order the occurrences at each shared endpoint to obtain distinct positions in the
cyclic word.
-/
namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph
open TopologicalMinor
variable {V : Type u} {G : SimpleGraph V} (C : Cycle G)


/-- Each chord has two distinct endpoint occurrences, even when two
    different chords use the same vertex of the boundary cycle. -/
abbrev FiniteChordOccurrence (n : ℕ) := Fin n ⊕ Fin n

/-- The chord containing an endpoint occurrence. -/
def finiteOddChord_occurrenceChord {n : ℕ} :
    FiniteChordOccurrence n → Fin n :=
  Sum.elim id id

/-- The actual boundary vertex of an endpoint occurrence. -/
def finiteOddChord_occurrencePoint {n m : ℕ}
    (ru rv : Fin n → Fin m) : FiniteChordOccurrence n → Fin m :=
  Sum.elim ru rv

/-- The other boundary endpoint on the same chord. -/
def finiteOddChord_occurrenceOther {n m : ℕ}
    (ru rv : Fin n → Fin m) : FiniteChordOccurrence n → Fin m :=
  Sum.elim rv ru

/-- The unordered pair associated to an occurrence is the pair
    belonging to the corresponding chord. -/
private theorem finiteOddChord_occurrence_pair {n m : ℕ}
    (ru rv : Fin n → Fin m) (o : FiniteChordOccurrence n) :
    ({finiteOddChord_occurrencePoint ru rv o,
       finiteOddChord_occurrenceOther ru rv o} : Set (Fin m)) =
      {ru (finiteOddChord_occurrenceChord o),
       rv (finiteOddChord_occurrenceChord o)} := by
  cases o with
  | inl i => rfl
  | inr i => exact Set.pair_comm _ _

/-- The two occurrences of a chord are at different boundary vertices. -/
theorem finiteOddChord_occurrence_point_ne_other {n m : ℕ}
    (ru rv : Fin n → Fin m) (hne : ∀ i, ru i ≠ rv i)
    (o : FiniteChordOccurrence n) :
    finiteOddChord_occurrencePoint ru rv o ≠
      finiteOddChord_occurrenceOther ru rv o := by
  cases o with
  | inl i => exact hne i
  | inr i => exact (hne i).symm

/-- Occurrences sharing their physical endpoint have distinct opposite
endpoints. -/
theorem finiteOddChord_occurrence_point_ne_other_of_eq_point
    {n m : ℕ} (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    {o p : FiniteChordOccurrence n}
    (hpoint :
      finiteOddChord_occurrencePoint ru rv o =
        finiteOddChord_occurrencePoint ru rv p) :
    finiteOddChord_occurrencePoint ru rv o ≠
      finiteOddChord_occurrenceOther ru rv p := by
  intro h
  have hp :
      finiteOddChord_occurrencePoint ru rv p =
        finiteOddChord_occurrenceOther ru rv p :=
    hpoint.symm.trans h
  exact
    (finiteOddChord_occurrence_point_ne_other ru rv hne p) hp

/-- For a fixed chord, specifying the endpoint vertex fixes the occurrence. -/
private theorem finiteOddChord_occurrence_eq_of_chord_and_point
    {n m : ℕ} (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    {o p : FiniteChordOccurrence n}
    (hc : finiteOddChord_occurrenceChord o =
      finiteOddChord_occurrenceChord p)
    (hp : finiteOddChord_occurrencePoint ru rv o =
      finiteOddChord_occurrencePoint ru rv p) : o = p := by
  cases o with
  | inl i =>
    cases p with
    | inl j =>
      change i = j at hc
      subst j
      rfl
    | inr j =>
      change i = j at hc
      subst j
      exact ((hne i) hp).elim
  | inr i =>
    cases p with
    | inl j =>
      change i = j at hc
      subst j
      exact ((hne i).symm hp).elim
    | inr j =>
      change i = j at hc
      subst j
      rfl

/-- In a long induced chord cycle, a point and its opposite endpoint
    uniquely identify an occurrence.  This is the nonduplicated-endpoint
    prerequisite for splitting actual shared boundary vertices. -/
theorem finiteOddChord_occurrence_determined
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    {o p : FiniteChordOccurrence n}
    (hp : finiteOddChord_occurrencePoint ru rv o =
      finiteOddChord_occurrencePoint ru rv p)
    (hq : finiteOddChord_occurrenceOther ru rv o =
      finiteOddChord_occurrenceOther ru rv p) : o = p := by
  classical
  have hc : finiteOddChord_occurrenceChord o =
      finiteOddChord_occurrenceChord p := by
    by_contra hij
    have hcross' : ∀ i j, i ≠ j →
        (endpointCross (ru i) (rv i) (ru j) (rv j) ↔
          finRotate n i = j ∨ finRotate n j = i) := by
      intro i j h
      exact hcross i j h
    have hd := Cycle.long_overlap_distinct_endpoint_pairs
      hn ru rv hne hcross' hij
    apply hd
    calc
      ({ru (finiteOddChord_occurrenceChord o),
         rv (finiteOddChord_occurrenceChord o)} : Set (Fin m))
          = {finiteOddChord_occurrencePoint ru rv o,
             finiteOddChord_occurrenceOther ru rv o} :=
              (finiteOddChord_occurrence_pair ru rv o).symm
      _ = {finiteOddChord_occurrencePoint ru rv p,
             finiteOddChord_occurrenceOther ru rv p} := by
              rw [hp, hq]
      _ = {ru (finiteOddChord_occurrenceChord p),
             rv (finiteOddChord_occurrenceChord p)} :=
              finiteOddChord_occurrence_pair ru rv p
  exact finiteOddChord_occurrence_eq_of_chord_and_point ru rv hne hc hp

/-- Distance in the positive boundary direction, measured from a vertex
    to another endpoint. It is `m` on the diagonal and belongs to
    `1, ..., m-1` for different endpoints. -/
def finiteOddChord_cyclicDistance {m : ℕ}
    (z a : Fin m) : ℕ :=
  if z < a then a.val - z.val else m + a.val - z.val

theorem finiteOddChord_cyclicDistance_pos_le {m : ℕ}
    (z a : Fin m) :
    0 < finiteOddChord_cyclicDistance z a ∧
      finiteOddChord_cyclicDistance z a ≤ m := by
  have hz := z.isLt
  have ha := a.isLt
  unfold finiteOddChord_cyclicDistance
  split_ifs <;> omega

/-- For a fixed start vertex, forward cyclic distance determines
    its target, even when the target equals the start. -/
theorem finiteOddChord_cyclicDistance_injective {m : ℕ}
    (z : Fin m) :
    Function.Injective (finiteOddChord_cyclicDistance z) := by
  intro a b h
  have hz := z.isLt
  have ha := a.isLt
  have hb := b.isLt
  unfold finiteOddChord_cyclicDistance at h
  split_ifs at h <;> apply Fin.ext <;> omega

/-- The two coordinates are: physical boundary position and the
    reverse cyclic distance of the opposite endpoint. -/
def finiteOddChord_occurrenceOrderKey {n m : ℕ}
    (ru rv : Fin n → Fin m) (o : FiniteChordOccurrence n) :
    Fin m × ℕ :=
  (finiteOddChord_occurrencePoint ru rv o,
    m - finiteOddChord_cyclicDistance
      (finiteOddChord_occurrencePoint ru rv o)
      (finiteOddChord_occurrenceOther ru rv o))

/-- Distinct occurrences get distinct splitting keys. In particular,
    the reverse-distance rule never needs an arbitrary tie breaker. -/
theorem finiteOddChord_occurrenceOrderKey_injective
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i)) :
    Function.Injective (finiteOddChord_occurrenceOrderKey ru rv) := by
  intro o p h
  have hp : finiteOddChord_occurrencePoint ru rv o =
      finiteOddChord_occurrencePoint ru rv p :=
    congrArg Prod.fst h
  have hr := congrArg Prod.snd h
  dsimp [finiteOddChord_occurrenceOrderKey] at hp hr
  have hb1 := finiteOddChord_cyclicDistance_pos_le
    (finiteOddChord_occurrencePoint ru rv o)
    (finiteOddChord_occurrenceOther ru rv o)
  have hb2 := finiteOddChord_cyclicDistance_pos_le
    (finiteOddChord_occurrencePoint ru rv p)
    (finiteOddChord_occurrenceOther ru rv p)
  have hd : finiteOddChord_cyclicDistance
      (finiteOddChord_occurrencePoint ru rv o)
      (finiteOddChord_occurrenceOther ru rv o) =
      finiteOddChord_cyclicDistance
      (finiteOddChord_occurrencePoint ru rv o)
      (finiteOddChord_occurrenceOther ru rv p) := by
    rw [← hp] at hr hb2
    omega
  have hq := finiteOddChord_cyclicDistance_injective
    (finiteOddChord_occurrencePoint ru rv o) hd
  exact finiteOddChord_occurrence_determined
    hn ru rv hne hcross hp hq

/-- A strict order on the occurrences: different physical positions
    preserve boundary order, while shared positions are split in
    descending cyclic distance to the opposite endpoint. -/
def finiteOddChord_occurrenceBefore {n m : ℕ}
    (ru rv : Fin n → Fin m)
    (o p : FiniteChordOccurrence n) : Prop :=
  finiteOddChord_occurrencePoint ru rv o <
    finiteOddChord_occurrencePoint ru rv p ∨
  (finiteOddChord_occurrencePoint ru rv o =
      finiteOddChord_occurrencePoint ru rv p ∧
    finiteOddChord_cyclicDistance
        (finiteOddChord_occurrencePoint ru rv o)
        (finiteOddChord_occurrenceOther ru rv p) <
      finiteOddChord_cyclicDistance
        (finiteOddChord_occurrencePoint ru rv o)
        (finiteOddChord_occurrenceOther ru rv o))

/-- Splitting preserves the strict order of two different boundary points. -/
theorem finiteOddChord_occurrenceBefore_of_point_lt
    {n m : ℕ} (ru rv : Fin n → Fin m)
    {o p : FiniteChordOccurrence n}
    (h : finiteOddChord_occurrencePoint ru rv o <
      finiteOddChord_occurrencePoint ru rv p) :
    finiteOddChord_occurrenceBefore ru rv o p :=
  Or.inl h

/-- For distinct physical vertices, the splitting order agrees exactly
    with the old boundary order. -/
theorem finiteOddChord_occurrenceBefore_iff_point_lt
    {n m : ℕ} (ru rv : Fin n → Fin m)
    {o p : FiniteChordOccurrence n}
    (hne : finiteOddChord_occurrencePoint ru rv o ≠
      finiteOddChord_occurrencePoint ru rv p) :
    finiteOddChord_occurrenceBefore ru rv o p ↔
      finiteOddChord_occurrencePoint ru rv o <
        finiteOddChord_occurrencePoint ru rv p := by
  constructor
  · intro h
    rcases h with h | ⟨he, _⟩
    · exact h
    · exact (hne he).elim
  · intro h
    exact Or.inl h

/-- No occurrence precedes itself. -/
theorem finiteOddChord_occurrenceBefore_irrefl
    {n m : ℕ} (ru rv : Fin n → Fin m)
    (o : FiniteChordOccurrence n) :
    ¬ finiteOddChord_occurrenceBefore ru rv o o := by
  intro h
  rcases h with h | ⟨_, h⟩
  · exact (lt_irrefl _) h
  · exact (lt_irrefl _) h

/-- The splitting order is transitive (also across different vertices). -/
theorem finiteOddChord_occurrenceBefore_trans
    {n m : ℕ} (ru rv : Fin n → Fin m)
    {o p q : FiniteChordOccurrence n}
    (hop : finiteOddChord_occurrenceBefore ru rv o p)
    (hpq : finiteOddChord_occurrenceBefore ru rv p q) :
    finiteOddChord_occurrenceBefore ru rv o q := by
  rcases hop with h | ⟨he, h⟩
  · rcases hpq with h' | ⟨he', _⟩
    · exact Or.inl (lt_trans h h')
    · exact Or.inl (lt_of_lt_of_eq h he')
  · rcases hpq with h' | ⟨he', h'⟩
    · exact Or.inl (lt_of_eq_of_lt he h')
    · right
      refine ⟨he.trans he', ?_⟩
      rw [he] at h ⊢
      exact lt_trans h' h


/-- Two distinct occurrences are comparable in the splitting order. -/
theorem finiteOddChord_occurrenceBefore_total
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    {o p : FiniteChordOccurrence n} (hop : o ≠ p) :
    finiteOddChord_occurrenceBefore ru rv o p ∨
      finiteOddChord_occurrenceBefore ru rv p o := by
  let x := finiteOddChord_occurrencePoint ru rv o
  let y := finiteOddChord_occurrencePoint ru rv p
  rcases lt_trichotomy x y with hxy | hxy | hyx
  · exact Or.inl (Or.inl hxy)
  · have hother : finiteOddChord_occurrenceOther ru rv o ≠
        finiteOddChord_occurrenceOther ru rv p := by
      intro he
      exact hop (finiteOddChord_occurrence_determined
        hn ru rv hne hcross hxy he)
    have hd : finiteOddChord_cyclicDistance x
        (finiteOddChord_occurrenceOther ru rv o) ≠
        finiteOddChord_cyclicDistance x
        (finiteOddChord_occurrenceOther ru rv p) := by
      intro he
      exact hother (finiteOddChord_cyclicDistance_injective x he)
    rcases lt_trichotomy
      (finiteOddChord_cyclicDistance x
        (finiteOddChord_occurrenceOther ru rv o))
      (finiteOddChord_cyclicDistance x
        (finiteOddChord_occurrenceOther ru rv p)) with h | h | h
    · right
      right
      refine ⟨hxy.symm, ?_⟩
      change
        finiteOddChord_cyclicDistance y
          (finiteOddChord_occurrenceOther ru rv o) <
        finiteOddChord_cyclicDistance y
          (finiteOddChord_occurrenceOther ru rv p)
      rw [← hxy]
      exact h
    · exact (hd h).elim
    · left
      right
      exact ⟨hxy, h⟩
  · exact Or.inr (Or.inl hyx)


/-- A concrete (zero-based) rank in the split double-occurrence word.
    It counts how many occurrences precede the given occurrence.
    Injectivity and its range in `Fin (2*n)` are the next proof step. -/
noncomputable def finiteOddChord_splitRank {n m : ℕ}
    (ru rv : Fin n → Fin m) (o : FiniteChordOccurrence n) : ℕ := by
  classical
  exact ((Finset.univ : Finset (FiniteChordOccurrence n)).filter
    (fun p => finiteOddChord_occurrenceBefore ru rv p o)).card

/-- A remote endpoint to the left of the shared vertex is farther
    in the forward cyclic order than any remote endpoint to its right. -/
theorem finiteOddChord_cyclicDistance_left_gt_right
    {m : ℕ} {z a b : Fin m}
    (ha : a < z) (hb : z < b) :
    finiteOddChord_cyclicDistance z b <
      finiteOddChord_cyclicDistance z a := by
  have hz := z.isLt
  have hb' := b.isLt
  simp only [finiteOddChord_cyclicDistance,
    if_pos hb, if_neg (not_lt.mpr ha.le)]
  omega


/-- Forward distance is strictly increasing with the other endpoint
    on each side of a fixed boundary point. -/
theorem finiteOddChord_cyclicDistance_mono_right
    {m : ℕ} {z a b : Fin m}
    (hza : z < a) (hab : a < b) :
    finiteOddChord_cyclicDistance z a <
      finiteOddChord_cyclicDistance z b := by
  have hzb : z < b := lt_trans hza hab
  have hz := z.isLt
  have ha := a.isLt
  have hb := b.isLt
  simp only [finiteOddChord_cyclicDistance,
    if_pos hza, if_pos hzb]
  omega

/-- The same monotonicity holds on the wrapped side of the cut. -/
theorem finiteOddChord_cyclicDistance_mono_left
    {m : ℕ} {z a b : Fin m}
    (hab : a < b) (hbz : b < z) :
    finiteOddChord_cyclicDistance z a <
      finiteOddChord_cyclicDistance z b := by
  have haz : a < z := lt_trans hab hbz
  have hza : ¬ z < a := not_lt.mpr haz.le
  have hzb : ¬ z < b := not_lt.mpr hbz.le
  have hz := z.isLt
  have ha := a.isLt
  have hb := b.isLt
  simp only [finiteOddChord_cyclicDistance,
    if_neg hza, if_neg hzb]
  omega

/-- Consequently the splitting order places an occurrence whose
    opposite endpoint is left of `z` before one whose opposite endpoint
    is right of `z`. This is the first local no-new-crossing rule. -/
theorem finiteOddChord_occurrenceBefore_left_right
    {n m : ℕ} (ru rv : Fin n → Fin m)
    {o p : FiniteChordOccurrence n} {z : Fin m}
    (ho : finiteOddChord_occurrencePoint ru rv o = z)
    (hp : finiteOddChord_occurrencePoint ru rv p = z)
    (ha : finiteOddChord_occurrenceOther ru rv o < z)
    (hb : z < finiteOddChord_occurrenceOther ru rv p) :
    finiteOddChord_occurrenceBefore ru rv o p := by
  right
  refine ⟨ho.trans hp.symm, ?_⟩
  rw [ho]
  exact finiteOddChord_cyclicDistance_left_gt_right ha hb

end GraphFormalization.CycleBridge.Cycle

/-!
## Positions in the split chord word

The strict occurrence order gives an injection into `Fin (2 * n)`.
-/
namespace GraphFormalization.CycleBridge.Cycle

/-- The split rank increases strictly along the occurrence order. -/
theorem finiteOddChord_splitRank_lt_of_before
    {n m : ℕ} (ru rv : Fin n → Fin m)
    {o p : FiniteChordOccurrence n}
    (hop : finiteOddChord_occurrenceBefore ru rv o p) :
    finiteOddChord_splitRank ru rv o <
      finiteOddChord_splitRank ru rv p := by
  classical
  let A : Finset (FiniteChordOccurrence n) :=
    Finset.univ.filter (fun q => finiteOddChord_occurrenceBefore ru rv q o)
  let B : Finset (FiniteChordOccurrence n) :=
    Finset.univ.filter (fun q => finiteOddChord_occurrenceBefore ru rv q p)
  have hsub : A ⊆ B := by
    intro q hq
    have hqo : finiteOddChord_occurrenceBefore ru rv q o :=
      (Finset.mem_filter.mp hq).2
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ q,
        finiteOddChord_occurrenceBefore_trans ru rv hqo hop⟩
  have hstrict : A ⊂ B := by
    apply (Finset.ssubset_iff_of_subset hsub).2
    refine ⟨o, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ o, hop⟩
    · intro ho
      exact finiteOddChord_occurrenceBefore_irrefl ru rv o
        (Finset.mem_filter.mp ho).2
  change A.card < B.card
  exact Finset.card_lt_card hstrict

/-- Every split rank lies in the interval `0, ..., 2*n-1`. -/
theorem finiteOddChord_splitRank_lt_card
    {n m : ℕ} (ru rv : Fin n → Fin m)
    (o : FiniteChordOccurrence n) :
    finiteOddChord_splitRank ru rv o < 2 * n := by
  classical
  let A : Finset (FiniteChordOccurrence n) :=
    Finset.univ.filter (fun q => finiteOddChord_occurrenceBefore ru rv q o)
  have hsub : A ⊆ (Finset.univ : Finset (FiniteChordOccurrence n)) := by
    intro q _
    exact Finset.mem_univ q
  have hstrict : A ⊂ (Finset.univ : Finset (FiniteChordOccurrence n)) := by
    apply (Finset.ssubset_iff_of_subset hsub).2
    refine ⟨o, Finset.mem_univ o, ?_⟩
    intro ho
    exact finiteOddChord_occurrenceBefore_irrefl ru rv o
      (Finset.mem_filter.mp ho).2
  have hc := Finset.card_lt_card hstrict
  have hu : (Finset.univ : Finset (FiniteChordOccurrence n)).card = n + n := by
    simp [FiniteChordOccurrence]
  change A.card < 2 * n
  omega

/-- Distinct endpoint occurrences have different split ranks. -/
theorem finiteOddChord_splitRank_injective
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i)) :
    Function.Injective (finiteOddChord_splitRank ru rv) := by
  intro o p hr
  by_contra hop
  rcases finiteOddChord_occurrenceBefore_total
      hn ru rv hne hcross hop with h | h
  · have hh := finiteOddChord_splitRank_lt_of_before ru rv h
    omega
  · have hh := finiteOddChord_splitRank_lt_of_before ru rv h
    omega

/-- Concrete, uniquely numbered positions of all `2*n` occurrences. -/
noncomputable def finiteOddChord_splitEmbedding
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i)) :
    FiniteChordOccurrence n ↪ Fin (2 * n) where
  toFun := fun o =>
    ⟨finiteOddChord_splitRank ru rv o,
      finiteOddChord_splitRank_lt_card ru rv o⟩
  inj' := by
    intro o p hp
    apply finiteOddChord_splitRank_injective hn ru rv hne hcross
    exact congrArg Fin.val hp

/-- All comparisons in the new boundary are exactly the splitting order. -/
theorem finiteOddChord_splitRank_lt_iff_before
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    (o p : FiniteChordOccurrence n) :
    finiteOddChord_splitRank ru rv o <
      finiteOddChord_splitRank ru rv p ↔
        finiteOddChord_occurrenceBefore ru rv o p := by
  constructor
  · intro h
    by_cases he : o = p
    · subst p
      exact (Nat.lt_irrefl _ h).elim
    · rcases finiteOddChord_occurrenceBefore_total
        hn ru rv hne hcross he with hop | hpo
      · exact hop
      · have hh := finiteOddChord_splitRank_lt_of_before ru rv hpo
        omega
  · exact finiteOddChord_splitRank_lt_of_before ru rv

/-- At distinct physical vertices, splitting preserves and reflects order. -/
theorem finiteOddChord_splitRank_lt_iff_point_lt
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    (o p : FiniteChordOccurrence n)
    (hop : finiteOddChord_occurrencePoint ru rv o ≠
      finiteOddChord_occurrencePoint ru rv p) :
    finiteOddChord_splitRank ru rv o <
      finiteOddChord_splitRank ru rv p ↔
        finiteOddChord_occurrencePoint ru rv o <
          finiteOddChord_occurrencePoint ru rv p := by
  rw [finiteOddChord_splitRank_lt_iff_before hn ru rv hne hcross]
  exact finiteOddChord_occurrenceBefore_iff_point_lt ru rv hop

/-- At the same physical vertex, splitting is governed exactly by the
reverse cyclic order of the opposite chord endpoints. -/
theorem finiteOddChord_splitRank_lt_iff_same_point
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    (o p : FiniteChordOccurrence n)
    (hop : finiteOddChord_occurrencePoint ru rv o =
      finiteOddChord_occurrencePoint ru rv p) :
    finiteOddChord_splitRank ru rv o <
      finiteOddChord_splitRank ru rv p ↔
        finiteOddChord_cyclicDistance
            (finiteOddChord_occurrencePoint ru rv o)
            (finiteOddChord_occurrenceOther ru rv p) <
          finiteOddChord_cyclicDistance
            (finiteOddChord_occurrencePoint ru rv o)
            (finiteOddChord_occurrenceOther ru rv o) := by
  rw [finiteOddChord_splitRank_lt_iff_before hn ru rv hne hcross]
  constructor
  · rintro (h | ⟨_, h⟩)
    · have hbad : finiteOddChord_occurrencePoint ru rv o <
        finiteOddChord_occurrencePoint ru rv o := by
        simpa only [← hop] using h
      exact (lt_irrefl _ hbad).elim
    · exact h
  · intro h
    exact Or.inr ⟨hop, h⟩

/-- Actual split positions of a chord's two occurrences are distinct. -/
theorem finiteOddChord_split_endpoints_ne
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    (i : Fin n) :
    finiteOddChord_splitEmbedding hn ru rv hne hcross (.inl i) ≠
      finiteOddChord_splitEmbedding hn ru rv hne hcross (.inr i) := by
  intro h
  have hh := (finiteOddChord_splitEmbedding hn ru rv hne hcross).injective h
  exact Sum.inl_ne_inr hh

/-- The first endpoint of chord `i` in the split boundary word. -/
noncomputable def finiteOddChord_splitU
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i)) :
    Fin n → Fin (2 * n) :=
  fun i => finiteOddChord_splitEmbedding hn ru rv hne hcross (.inl i)

/-- The second endpoint of chord `i` in the split boundary word. -/
noncomputable def finiteOddChord_splitV
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i)) :
    Fin n → Fin (2 * n) :=
  fun i => finiteOddChord_splitEmbedding hn ru rv hne hcross (.inr i)

/-- Every chord in the split word has two different endpoints. -/
theorem finiteOddChord_splitUV_ne
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    (i : Fin n) :
    finiteOddChord_splitU hn ru rv hne hcross i ≠
      finiteOddChord_splitV hn ru rv hne hcross i :=
  finiteOddChord_split_endpoints_ne hn ru rv hne hcross i

/-- All first endpoint positions in the split word are distinct. -/
theorem finiteOddChord_splitU_injective
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i)) :
    Function.Injective (finiteOddChord_splitU hn ru rv hne hcross) := by
  intro i j hij
  have hh := (finiteOddChord_splitEmbedding hn ru rv hne hcross).injective hij
  exact Sum.inl_injective hh

/-- All second endpoint positions in the split word are distinct. -/
theorem finiteOddChord_splitV_injective
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i)) :
    Function.Injective (finiteOddChord_splitV hn ru rv hne hcross) := by
  intro i j hij
  have hh := (finiteOddChord_splitEmbedding hn ru rv hne hcross).injective hij
  exact Sum.inr_injective hh

/-- No first occurrence coincides with any second occurrence. -/
theorem finiteOddChord_splitU_ne_splitV
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    (i j : Fin n) :
    finiteOddChord_splitU hn ru rv hne hcross i ≠
      finiteOddChord_splitV hn ru rv hne hcross j := by
  intro hij
  have hh := (finiteOddChord_splitEmbedding hn ru rv hne hcross).injective hij
  exact Sum.inl_ne_inr hh

end GraphFormalization.CycleBridge.Cycle


/-!
## Preservation of crossings

Splitting must preserve interleaving. For a shared endpoint the order of the two
occurrences is determined by their opposite endpoints.
-/
namespace GraphFormalization.CycleBridge.Cycle

/-- The reverse-distance comparison at a shared boundary vertex is
an explicit three-case statement about the original linear order.
The endpoints compared with `z` must differ from `z`. -/
theorem finiteOddChord_cyclicDistance_lt_iff_three_orders
    {m : ℕ} {z a b : Fin m}
    (hza : z ≠ a) (hzb : z ≠ b) :
    finiteOddChord_cyclicDistance z b <
        finiteOddChord_cyclicDistance z a ↔
      (z < b ∧ b < a) ∨
      (b < a ∧ a < z) ∨
      (a < z ∧ z < b) := by
  have hz := z.isLt
  have ha := a.isLt
  have hb := b.isLt
  unfold finiteOddChord_cyclicDistance
  split_ifs <;> omega

/-- At a shared endpoint, inequalities among the original boundary vertices determine
the order of the split ranks. -/
theorem finiteOddChord_splitRank_shared_lt_iff_three_orders
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    (o p : FiniteChordOccurrence n)
    (hop : finiteOddChord_occurrencePoint ru rv o =
      finiteOddChord_occurrencePoint ru rv p) :
    finiteOddChord_splitRank ru rv o <
        finiteOddChord_splitRank ru rv p ↔
      (finiteOddChord_occurrencePoint ru rv o <
          finiteOddChord_occurrenceOther ru rv p ∧
        finiteOddChord_occurrenceOther ru rv p <
          finiteOddChord_occurrenceOther ru rv o) ∨
      (finiteOddChord_occurrenceOther ru rv p <
          finiteOddChord_occurrenceOther ru rv o ∧
        finiteOddChord_occurrenceOther ru rv o <
          finiteOddChord_occurrencePoint ru rv o) ∨
      (finiteOddChord_occurrenceOther ru rv o <
          finiteOddChord_occurrencePoint ru rv o ∧
        finiteOddChord_occurrencePoint ru rv o <
          finiteOddChord_occurrenceOther ru rv p) := by
  rw [finiteOddChord_splitRank_lt_iff_same_point
    hn ru rv hne hcross o p hop]
  have hza := finiteOddChord_occurrence_point_ne_other ru rv hne o
  have hzb : finiteOddChord_occurrencePoint ru rv o ≠
      finiteOddChord_occurrenceOther ru rv p :=
    finiteOddChord_occurrence_point_ne_other_of_eq_point
      ru rv hne hop
  exact finiteOddChord_cyclicDistance_lt_iff_three_orders hza hzb

/-- An order preserving relabeling of four (possibly repeated) points
preserves the strict alternation predicate. Only comparisons of the
four selected points matter. -/
private theorem finiteEndpointCross_congr_four_order
    {m k : ℕ} (f : Fin 4 → Fin m) (g : Fin 4 → Fin k)
    (hord : ∀ x y : Fin 4, g x < g y ↔ f x < f y) :
    finiteEndpointCross (g 0) (g 1) (g 2) (g 3) ↔
      finiteEndpointCross (f 0) (f 1) (f 2) (f 3) := by
  have h01 := hord 0 1
  have h10 := hord 1 0
  have h02 := hord 0 2
  have h20 := hord 2 0
  have h03 := hord 0 3
  have h30 := hord 3 0
  have h12 := hord 1 2
  have h21 := hord 2 1
  have h13 := hord 1 3
  have h31 := hord 3 1
  have h23 := hord 2 3
  have h32 := hord 3 2
  unfold finiteEndpointCross endpointCross
  simp only [min_def, max_def]
  split_ifs <;> omega

/-- When four physical chord endpoints are pairwise distinct, splitting
preserves and reflects strict interleaving. The proof is constructive:
we place the four occurrences into the actual split word and transport
all their order comparisons. No Kuratowski assertion is used. -/
theorem finiteOddChord_split_cross_iff_of_distinct_endpoints
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    (i j : Fin n)
    (huu : ru i ≠ ru j) (hvv : rv i ≠ rv j)
    (huv : ru i ≠ rv j) (hvu : rv i ≠ ru j) :
    finiteEndpointCross
        (finiteOddChord_splitU hn ru rv hne hcross i)
        (finiteOddChord_splitV hn ru rv hne hcross i)
        (finiteOddChord_splitU hn ru rv hne hcross j)
        (finiteOddChord_splitV hn ru rv hne hcross j) ↔
      finiteEndpointCross (ru i) (rv i) (ru j) (rv j) := by
  classical
  let occ : Fin 4 → FiniteChordOccurrence n :=
    ![Sum.inl i, Sum.inr i, Sum.inl j, Sum.inr j]
  let f : Fin 4 → Fin m := fun t =>
    finiteOddChord_occurrencePoint ru rv (occ t)
  let g : Fin 4 → Fin (2 * n) := fun t =>
    finiteOddChord_splitEmbedding hn ru rv hne hcross (occ t)
  have hf : Function.Injective f := by
    intro x y he
    fin_cases x <;> fin_cases y <;>
      simp_all [f, occ, finiteOddChord_occurrencePoint]
    · exact (hne i) he.symm
    · exact (hne j) he.symm
  have hord (x y : Fin 4) : g x < g y ↔ f x < f y := by
    by_cases hxy : x = y
    · subst y
      simp
    · have hnep : f x ≠ f y := hf.ne hxy
      change finiteOddChord_splitRank ru rv (occ x) <
          finiteOddChord_splitRank ru rv (occ y) ↔
        finiteOddChord_occurrencePoint ru rv (occ x) <
          finiteOddChord_occurrencePoint ru rv (occ y)
      exact finiteOddChord_splitRank_lt_iff_point_lt
        hn ru rv hne hcross (occ x) (occ y) hnep
  change finiteEndpointCross (g 0) (g 1) (g 2) (g 3) ↔
    finiteEndpointCross (f 0) (f 1) (f 2) (f 3)
  exact finiteEndpointCross_congr_four_order f g hord

end GraphFormalization.CycleBridge.Cycle

/-! ### A first shared-endpoint case: both first endpoints coincide -/

namespace GraphFormalization.CycleBridge.Cycle

/-- Pure order-theoretic noncrossing lemma for two split chords having
one common original endpoint. The split endpoints are denoted `P,Q`
and `R,S`; the old chords were `z-a` and `z-b`. -/
private theorem finiteEndpointCross_not_of_shared_split_orders
    {m k : ℕ} (z a b : Fin m) (P Q R S : Fin k)
    (_hza : z ≠ a) (_hzb : z ≠ b) (_hab : a ≠ b)
    (_hPQ : (P < Q ↔ z < a))
    (hPS : (P < S ↔ z < b))
    (hRQ : (R < Q ↔ z < a))
    (hRS : (R < S ↔ z < b))
    (hQS : (Q < S ↔ a < b))
    (hSQ : (S < Q ↔ b < a))
    (hPR : (P < R ↔
      (z < b ∧ b < a) ∨
      (b < a ∧ a < z) ∨
      (a < z ∧ z < b)))
    (hRP : (R < P ↔
      (z < a ∧ a < b) ∨
      (a < b ∧ b < z) ∨
      (b < z ∧ z < a))) :
    ¬ finiteEndpointCross P Q R S := by
  unfold finiteEndpointCross endpointCross
  simp only [min_def, max_def]
  split_ifs <;> omega


/-- If two different chords share their first physical endpoint but have
different other endpoints, the prescribed split order does not turn them
into a strictly crossing pair. -/
theorem finiteOddChord_split_not_cross_of_common_first
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    (i j : Fin n)
    (hshared : ru i = ru j)
    (hother : rv i ≠ rv j) :
    ¬ finiteEndpointCross
      (finiteOddChord_splitU hn ru rv hne hcross i)
      (finiteOddChord_splitV hn ru rv hne hcross i)
      (finiteOddChord_splitU hn ru rv hne hcross j)
      (finiteOddChord_splitV hn ru rv hne hcross j) := by
  let z := ru i
  let a := rv i
  let b := rv j
  let P := finiteOddChord_splitU hn ru rv hne hcross i
  let Q := finiteOddChord_splitV hn ru rv hne hcross i
  let R := finiteOddChord_splitU hn ru rv hne hcross j
  let S := finiteOddChord_splitV hn ru rv hne hcross j

  have hpair (o p : FiniteChordOccurrence n)
      (hop : finiteOddChord_occurrencePoint ru rv o ≠
        finiteOddChord_occurrencePoint ru rv p) :
      finiteOddChord_splitRank ru rv o <
          finiteOddChord_splitRank ru rv p ↔
        finiteOddChord_occurrencePoint ru rv o <
          finiteOddChord_occurrencePoint ru rv p :=
    finiteOddChord_splitRank_lt_iff_point_lt
      hn ru rv hne hcross o p hop

  have hPQ : P < Q ↔ z < a := by
    change
      finiteOddChord_splitRank ru rv (.inl i) <
        finiteOddChord_splitRank ru rv (.inr i) ↔
      ru i < rv i
    exact hpair (.inl i) (.inr i) (hne i)

  have hPS : P < S ↔ z < b := by
    change
      finiteOddChord_splitRank ru rv (.inl i) <
        finiteOddChord_splitRank ru rv (.inr j) ↔
      ru i < rv j
    apply hpair (.inl i) (.inr j)
    change ru i ≠ rv j
    intro he
    exact hne j (hshared.symm.trans he)

  have hRQ : R < Q ↔ z < a := by
    have hji : ru j ≠ rv i := by
      rw [← hshared]
      exact hne i
    have h :=
      hpair (.inl j) (.inr i) hji
    change
      finiteOddChord_splitRank ru rv (.inl j) <
        finiteOddChord_splitRank ru rv (.inr i) ↔
      ru i < rv i
    rw [hshared]
    exact h

  have hRS : R < S ↔ z < b := by
    have h :=
      hpair (.inl j) (.inr j) (hne j)
    change
      finiteOddChord_splitRank ru rv (.inl j) <
        finiteOddChord_splitRank ru rv (.inr j) ↔
      ru i < rv j
    rw [hshared]
    exact h

  have hQS : Q < S ↔ a < b := by
    change
      finiteOddChord_splitRank ru rv (.inr i) <
        finiteOddChord_splitRank ru rv (.inr j) ↔
      rv i < rv j
    exact hpair (.inr i) (.inr j) hother

  have hSQ : S < Q ↔ b < a := by
    change
      finiteOddChord_splitRank ru rv (.inr j) <
        finiteOddChord_splitRank ru rv (.inr i) ↔
      rv j < rv i
    exact hpair (.inr j) (.inr i) hother.symm

  have hPR : P < R ↔
      (z < b ∧ b < a) ∨
      (b < a ∧ a < z) ∨
      (a < z ∧ z < b) := by
    have hbase :
        finiteOddChord_splitRank ru rv (.inl i) <
          finiteOddChord_splitRank ru rv (.inl j) ↔
        (ru i < rv j ∧ rv j < rv i) ∨
        (rv j < rv i ∧ rv i < ru i) ∨
        (rv i < ru i ∧ ru i < rv j) := finiteOddChord_splitRank_shared_lt_iff_three_orders
        hn ru rv hne hcross
        (.inl i) (.inl j) hshared
    change
      finiteOddChord_splitRank ru rv (.inl i) <
        finiteOddChord_splitRank ru rv (.inl j) ↔
      (ru i < rv j ∧ rv j < rv i) ∨
      (rv j < rv i ∧ rv i < ru i) ∨
      (rv i < ru i ∧ ru i < rv j)
    exact hbase

  have hRP : R < P ↔
      (z < a ∧ a < b) ∨
      (a < b ∧ b < z) ∨
      (b < z ∧ z < a) := by
    have hbase :
        finiteOddChord_splitRank ru rv (.inl j) <
          finiteOddChord_splitRank ru rv (.inl i) ↔
        (ru j < rv i ∧ rv i < rv j) ∨
        (rv i < rv j ∧ rv j < ru j) ∨
        (rv j < ru j ∧ ru j < rv i) := finiteOddChord_splitRank_shared_lt_iff_three_orders
        hn ru rv hne hcross
        (.inl j) (.inl i) hshared.symm
    change
      finiteOddChord_splitRank ru rv (.inl j) <
        finiteOddChord_splitRank ru rv (.inl i) ↔
      (ru i < rv i ∧ rv i < rv j) ∨
      (rv i < rv j ∧ rv j < ru i) ∨
      (rv j < ru i ∧ ru i < rv i)
    rw [hshared]
    exact hbase

  exact finiteEndpointCross_not_of_shared_split_orders
    z a b P Q R S
    (hne i)
    (by
      change ru i ≠ rv j
      rw [hshared]
      exact hne j)
    hother
    hPQ hPS hRQ hRS hQS hSQ hPR hRP


end GraphFormalization.CycleBridge.Cycle


/-! ## Shared endpoints: all orientations and full splitting-crossing equivalence -/

namespace GraphFormalization.CycleBridge.Cycle

/-- The other occurrence of the same chord. -/
def finiteOddChord_oppositeOccurrence {n : ℕ} :
    FiniteChordOccurrence n → FiniteChordOccurrence n
  | .inl i => .inr i
  | .inr i => .inl i

@[simp] theorem finiteOddChord_point_oppositeOccurrence
    {n m : ℕ} (ru rv : Fin n → Fin m)
    (o : FiniteChordOccurrence n) :
    finiteOddChord_occurrencePoint ru rv
        (finiteOddChord_oppositeOccurrence o) =
      finiteOddChord_occurrenceOther ru rv o := by
  cases o <;> rfl


/-- Noncrossing of two split chords which share an actual endpoint,
regardless of which occurrence represents that endpoint. -/
theorem finiteOddChord_split_not_cross_of_shared_occurrences
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    (o p : FiniteChordOccurrence n)
    (hshared : finiteOddChord_occurrencePoint ru rv o =
      finiteOddChord_occurrencePoint ru rv p)
    (hother : finiteOddChord_occurrenceOther ru rv o ≠
      finiteOddChord_occurrenceOther ru rv p) :
    ¬ finiteEndpointCross
        (finiteOddChord_splitEmbedding hn ru rv hne hcross o)
        (finiteOddChord_splitEmbedding hn ru rv hne hcross
          (finiteOddChord_oppositeOccurrence o))
        (finiteOddChord_splitEmbedding hn ru rv hne hcross p)
        (finiteOddChord_splitEmbedding hn ru rv hne hcross
          (finiteOddChord_oppositeOccurrence p)) := by
  classical

  let flip : FiniteChordOccurrence n → FiniteChordOccurrence n :=
    finiteOddChord_oppositeOccurrence

  let point : FiniteChordOccurrence n → Fin m :=
    finiteOddChord_occurrencePoint ru rv

  let other : FiniteChordOccurrence n → Fin m :=
    finiteOddChord_occurrenceOther ru rv

  let E :=
    finiteOddChord_splitEmbedding hn ru rv hne hcross

  let z := point o
  let a := other o
  let b := other p

  let P := E o
  let Q := E (flip o)
  let R := E p
  let S := E (flip p)

  -- Express the original common-endpoint equality
  -- using the local function `point`.
  have hshared' : point o = point p := hshared

  have hpointflip (t : FiniteChordOccurrence n) :
      point (flip t) = other t := by
    cases t <;> rfl

  have hza : z ≠ a :=
    finiteOddChord_occurrence_point_ne_other ru rv hne o

  have hzb : z ≠ b := by
    change point o ≠ other p
    exact
      finiteOddChord_occurrence_point_ne_other_of_eq_point
        ru rv hne hshared'

  have hra : point p ≠ other o := by
    change point p ≠ other o
    exact
      finiteOddChord_occurrence_point_ne_other_of_eq_point
        ru rv hne hshared'.symm

  have hrb : point p ≠ other p :=
    finiteOddChord_occurrence_point_ne_other ru rv hne p

  -- Transport inequalities between different physical
  -- vertices to their actual split positions.
  have hpair (s t : FiniteChordOccurrence n)
      (hst : point s ≠ point t) :
      E s < E t ↔ point s < point t := by
    change
      finiteOddChord_splitRank ru rv s <
        finiteOddChord_splitRank ru rv t ↔
      finiteOddChord_occurrencePoint ru rv s <
        finiteOddChord_occurrencePoint ru rv t
    exact finiteOddChord_splitRank_lt_iff_point_lt
      hn ru rv hne hcross s t hst

  have hPQ : P < Q ↔ z < a := by
    change E o < E (flip o) ↔ point o < other o
    simpa only [hpointflip] using
      (hpair o (flip o) (by
        simpa only [hpointflip] using hza))

  have hPS : P < S ↔ z < b := by
    change E o < E (flip p) ↔ point o < other p
    simpa only [hpointflip] using
      (hpair o (flip p) (by
        simpa only [hpointflip] using hzb))

  have hRQ : R < Q ↔ z < a := by
    have h :
        E p < E (flip o) ↔
          point p < other o := by
      simpa only [hpointflip] using
        (hpair p (flip o) (by
          simpa only [hpointflip] using hra))
    change E p < E (flip o) ↔ point o < other o
    calc
      E p < E (flip o) ↔ point p < other o := h
      _ ↔ point o < other o := by
        rw [hshared']

  have hRS : R < S ↔ z < b := by
    have h :
        E p < E (flip p) ↔
          point p < other p := by
      simpa only [hpointflip] using
        (hpair p (flip p) (by
          simpa only [hpointflip] using hrb))
    change E p < E (flip p) ↔ point o < other p
    calc
      E p < E (flip p) ↔ point p < other p := h
      _ ↔ point o < other p := by
        rw [hshared']

  have hQS : Q < S ↔ a < b := by
    change
      E (flip o) < E (flip p) ↔
        other o < other p
    simpa only [hpointflip] using
      (hpair (flip o) (flip p) (by
        simpa only [hpointflip] using hother))

  have hSQ : S < Q ↔ b < a := by
    change
      E (flip p) < E (flip o) ↔
        other p < other o
    simpa only [hpointflip] using
      (hpair (flip p) (flip o) (by
        simpa only [hpointflip] using hother.symm))

  -- Shared occurrences are ordered by reverse
  -- circular distance to their other endpoints.
  have hPR : P < R ↔
      (z < b ∧ b < a) ∨
      (b < a ∧ a < z) ∨
      (a < z ∧ z < b) := by
    change
      finiteOddChord_splitRank ru rv o <
        finiteOddChord_splitRank ru rv p ↔
      (point o < other p ∧ other p < other o) ∨
      (other p < other o ∧ other o < point o) ∨
      (other o < point o ∧ point o < other p)
    exact finiteOddChord_splitRank_shared_lt_iff_three_orders
      hn ru rv hne hcross o p hshared

  have hRP : R < P ↔
      (z < a ∧ a < b) ∨
      (a < b ∧ b < z) ∨
      (b < z ∧ z < a) := by
    have hbase :
        finiteOddChord_splitRank ru rv p <
          finiteOddChord_splitRank ru rv o ↔
        (point p < other o ∧ other o < other p) ∨
        (other o < other p ∧ other p < point p) ∨
        (other p < point p ∧ point p < other o) := finiteOddChord_splitRank_shared_lt_iff_three_orders
        hn ru rv hne hcross p o hshared.symm

    change
      finiteOddChord_splitRank ru rv p <
        finiteOddChord_splitRank ru rv o ↔
      (point o < other o ∧ other o < other p) ∨
      (other o < other p ∧ other p < point o) ∨
      (other p < point o ∧ point o < other o)

    calc
      finiteOddChord_splitRank ru rv p <
          finiteOddChord_splitRank ru rv o ↔
        (point p < other o ∧ other o < other p) ∨
        (other o < other p ∧ other p < point p) ∨
        (other p < point p ∧ point p < other o) := hbase
      _ ↔
        (point o < other o ∧ other o < other p) ∨
        (other o < other p ∧ other p < point o) ∨
        (other p < point o ∧ point o < other o) := by
          rw [hshared']

  exact finiteEndpointCross_not_of_shared_split_orders
    z a b P Q R S
    hza hzb hother
    hPQ hPS hRQ hRS hQS hSQ hPR hRP


/-- Every common endpoint orientation reduces to the same
noncrossing construction on endpoint occurrences. -/
theorem finiteOddChord_split_not_cross_of_shared
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    (i j : Fin n) (hij : i ≠ j)
    (hshared : ru i = ru j ∨ ru i = rv j ∨
      rv i = ru j ∨ rv i = rv j) :
    ¬ finiteEndpointCross
      (finiteOddChord_splitU hn ru rv hne hcross i)
      (finiteOddChord_splitV hn ru rv hne hcross i)
      (finiteOddChord_splitU hn ru rv hne hcross j)
      (finiteOddChord_splitV hn ru rv hne hcross j) := by
  classical
  let U := finiteOddChord_splitU hn ru rv hne hcross
  let V := finiteOddChord_splitV hn ru rv hne hcross
  rcases hshared with hxx | hxy | hyx | hyy

  · have hother : rv i ≠ rv j := by
      intro he
      have hh : (Sum.inl i : FiniteChordOccurrence n) = Sum.inl j :=
        finiteOddChord_occurrence_determined
          hn ru rv hne hcross hxx he
      exact hij (Sum.inl_injective hh)
    have hh := finiteOddChord_split_not_cross_of_shared_occurrences
      hn ru rv hne hcross (.inl i) (.inl j) hxx hother
    change ¬ finiteEndpointCross (U i) (V i) (U j) (V j) at hh
    exact hh

  · have hother : rv i ≠ ru j := by
      intro he
      have hh : (Sum.inl i : FiniteChordOccurrence n) = Sum.inr j :=
        finiteOddChord_occurrence_determined
          hn ru rv hne hcross hxy he
      exact Sum.inl_ne_inr hh
    have hh := finiteOddChord_split_not_cross_of_shared_occurrences
      hn ru rv hne hcross (.inl i) (.inr j) hxy hother
    change ¬ finiteEndpointCross (U i) (V i) (V j) (U j) at hh
    intro hc
    exact hh ((endpointCross_swap_right
      (U i) (V i) (U j) (V j)).mp hc)

  · have hother : ru i ≠ rv j := by
      intro he
      have hh : (Sum.inr i : FiniteChordOccurrence n) = Sum.inl j :=
        finiteOddChord_occurrence_determined
          hn ru rv hne hcross hyx he
      cases hh
    have hh := finiteOddChord_split_not_cross_of_shared_occurrences
      hn ru rv hne hcross (.inr i) (.inl j) hyx hother
    change ¬ finiteEndpointCross (V i) (U i) (U j) (V j) at hh
    intro hc
    exact hh ((endpointCross_swap_left
      (U i) (V i) (U j) (V j)).mp hc)

  · have hother : ru i ≠ ru j := by
      intro he
      have hh : (Sum.inr i : FiniteChordOccurrence n) = Sum.inr j :=
        finiteOddChord_occurrence_determined
          hn ru rv hne hcross hyy he
      exact hij (Sum.inr_injective hh)
    have hh := finiteOddChord_split_not_cross_of_shared_occurrences
      hn ru rv hne hcross (.inr i) (.inr j) hyy hother
    change ¬ finiteEndpointCross (V i) (U i) (V j) (U j) at hh
    intro hc
    have hc' :
        finiteEndpointCross (V i) (U i) (U j) (V j) :=
      (endpointCross_swap_left
        (U i) (V i) (U j) (V j)).mp hc
    exact hh ((endpointCross_swap_right
      (V i) (U i) (U j) (V j)).mp hc')

/-- A strict crossing requires four pairwise different physical endpoints. -/
private theorem finiteOddChord_original_cross_no_shared
    {m : ℕ} (a b c d : Fin m)
    (hc : finiteEndpointCross a b c d) :
    a ≠ c ∧ b ≠ d ∧ a ≠ d ∧ b ≠ c := by
  have hd := Cycle.endpointCross_disjoint_pairs hc
  have hne (x y : Fin m)
      (hx : x ∈ ({a, b} : Set (Fin m)))
      (hy : y ∈ ({c, d} : Set (Fin m))) : x ≠ y := by
    intro hxy
    rw [hxy] at hx
    exact (Set.disjoint_left.mp hd hx hy).elim
  exact ⟨hne a c (by simp) (by simp),
    hne b d (by simp) (by simp),
    hne a d (by simp) (by simp),
    hne b c (by simp) (by simp)⟩

/-- Splitting a common boundary vertex in reverse circular order preserves
and reflects the whole strict-interleaving relation, for every chord pair. -/
theorem finiteOddChord_split_cross_iff
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    (i j : Fin n) (hij : i ≠ j) :
    finiteEndpointCross
        (finiteOddChord_splitU hn ru rv hne hcross i)
        (finiteOddChord_splitV hn ru rv hne hcross i)
        (finiteOddChord_splitU hn ru rv hne hcross j)
        (finiteOddChord_splitV hn ru rv hne hcross j) ↔
      finiteEndpointCross (ru i) (rv i) (ru j) (rv j) := by
  by_cases hsep : ru i ≠ ru j ∧ rv i ≠ rv j ∧
      ru i ≠ rv j ∧ rv i ≠ ru j
  · exact finiteOddChord_split_cross_iff_of_distinct_endpoints
      hn ru rv hne hcross i j
      hsep.1 hsep.2.1 hsep.2.2.1 hsep.2.2.2
  · have hshared : ru i = ru j ∨ ru i = rv j ∨
        rv i = ru j ∨ rv i = rv j := by
      by_contra h
      apply hsep
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro hh; exact h (Or.inl hh)
      · intro hh; exact h (Or.inr (Or.inr (Or.inr hh)))
      · intro hh; exact h (Or.inr (Or.inl hh))
      · intro hh; exact h (Or.inr (Or.inr (Or.inl hh)))

    have hnSplit := finiteOddChord_split_not_cross_of_shared
      hn ru rv hne hcross i j hij hshared
    have hnOld :
        ¬ finiteEndpointCross (ru i) (rv i) (ru j) (rv j) := by
      intro hc
      have hfour := finiteOddChord_original_cross_no_shared
        (ru i) (rv i) (ru j) (rv j) hc
      rcases hshared with hh | hh | hh | hh
      · exact hfour.1 hh
      · exact hfour.2.2.1 hh
      · exact hfour.2.2.2 hh
      · exact hfour.2.1 hh
    exact ⟨fun hc => (hnSplit hc).elim,
      fun hc => (hnOld hc).elim⟩

/-- The split chord diagram still has exactly the original chordless
cycle as its strict crossing graph. -/
theorem finiteOddChord_split_cross_iff_rotate
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    (i j : Fin n) (hij : i ≠ j) :
    finiteEndpointCross
        (finiteOddChord_splitU hn ru rv hne hcross i)
        (finiteOddChord_splitV hn ru rv hne hcross i)
        (finiteOddChord_splitU hn ru rv hne hcross j)
        (finiteOddChord_splitV hn ru rv hne hcross j) ↔
      finRotate n i = j ∨ finRotate n j = i := (finiteOddChord_split_cross_iff
    hn ru rv hne hcross i j hij).trans (hcross i j hij)

end GraphFormalization.CycleBridge.Cycle


/-!
## Matching the split endpoint occurrences

All `2 * n` slots are occupied. Exchanging the two endpoints of each chord induces a
fixed-point-free involution on the slots.
-/

namespace GraphFormalization.CycleBridge.Cycle

/-- Each of the `2 * n` split slots represents exactly one endpoint occurrence. -/
noncomputable def finiteOddChord_splitEquiv
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i)) :
    FiniteChordOccurrence n ≃ Fin (2 * n) := by
  classical
  let e := finiteOddChord_splitEmbedding hn ru rv hne hcross
  have hcard : Fintype.card (FiniteChordOccurrence n) =
      Fintype.card (Fin (2 * n)) := by
    change Fintype.card (Fin n ⊕ Fin n) =
      Fintype.card (Fin (2 * n))
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have hsurj : Function.Surjective
      (fun o : FiniteChordOccurrence n => e o) := by
    by_contra hs
    have hlt := Fintype.card_lt_of_injective_not_surjective
      (fun o : FiniteChordOccurrence n => e o) e.injective hs
    omega
  have hb : Function.Bijective
      (fun o : FiniteChordOccurrence n => e o) :=
    ⟨e.injective, hsurj⟩
  exact Equiv.ofBijective
    (fun o : FiniteChordOccurrence n => e o) hb

/-- The split occurrence which occupies a particular position. -/
noncomputable def finiteOddChord_occurrenceAt
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i)) :
    Fin (2 * n) → FiniteChordOccurrence n :=
  (finiteOddChord_splitEquiv hn ru rv hne hcross).symm

/-- An endpoint occurrence is recovered after splitting it into a slot. -/
theorem finiteOddChord_occurrenceAt_splitEmbedding
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    (o : FiniteChordOccurrence n) :
    finiteOddChord_occurrenceAt hn ru rv hne hcross
      (finiteOddChord_splitEmbedding hn ru rv hne hcross o) = o := by
  let e := finiteOddChord_splitEquiv hn ru rv hne hcross
  change e.symm (e o) = o
  exact e.symm_apply_apply o

/-- Each slot carries the label of the chord incident to it. -/
noncomputable def finiteOddChord_splitWord
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i)) :
    Fin (2 * n) → Fin n :=
  fun t => finiteOddChord_occurrenceChord
    (finiteOddChord_occurrenceAt hn ru rv hne hcross t)

/-- The first occurrence of chord `i` carries label `i`. -/
@[simp] theorem finiteOddChord_splitWord_splitU
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    (i : Fin n) :
    finiteOddChord_splitWord hn ru rv hne hcross
      (finiteOddChord_splitU hn ru rv hne hcross i) = i := by
  change finiteOddChord_occurrenceChord
    (finiteOddChord_occurrenceAt hn ru rv hne hcross
      (finiteOddChord_splitEmbedding
        hn ru rv hne hcross (.inl i))) = i
  rw [finiteOddChord_occurrenceAt_splitEmbedding]
  rfl

/-- The second occurrence of chord `i` carries label `i`. -/
@[simp] theorem finiteOddChord_splitWord_splitV
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    (i : Fin n) :
    finiteOddChord_splitWord hn ru rv hne hcross
      (finiteOddChord_splitV hn ru rv hne hcross i) = i := by
  change finiteOddChord_occurrenceChord
    (finiteOddChord_occurrenceAt hn ru rv hne hcross
      (finiteOddChord_splitEmbedding
        hn ru rv hne hcross (.inr i))) = i
  rw [finiteOddChord_occurrenceAt_splitEmbedding]
  rfl

/-- The endpoint-swap on occurrences is involutive. -/
theorem finiteOddChord_oppositeOccurrence_involutive {n : ℕ} :
    Function.Involutive
      (finiteOddChord_oppositeOccurrence (n := n)) := by
  intro o
  cases o <;> rfl

/-- The canonical matching of all 2*n split slots.
The mate of a position is the other endpoint of its chord. -/
noncomputable def finiteOddChord_splitMate
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i)) :
    Equiv.Perm (Fin (2 * n)) := by
  classical
  let e := finiteOddChord_splitEquiv hn ru rv hne hcross
  let f : Fin (2 * n) → Fin (2 * n) :=
    fun t => e (finiteOddChord_oppositeOccurrence (e.symm t))
  have hf : Function.Involutive f := by
    intro t
    change e (finiteOddChord_oppositeOccurrence
      (e.symm (e (finiteOddChord_oppositeOccurrence (e.symm t))))) = t
    rw [e.symm_apply_apply]
    rw [finiteOddChord_oppositeOccurrence_involutive]
    exact e.apply_symm_apply t
  exact {
    toFun := f
    invFun := f
    left_inv := hf
    right_inv := hf
  }

/-- The matching exchanges the first and second endpoints. -/
@[simp] theorem finiteOddChord_splitMate_splitU
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    (i : Fin n) :
    finiteOddChord_splitMate hn ru rv hne hcross
      (finiteOddChord_splitU hn ru rv hne hcross i) =
        finiteOddChord_splitV hn ru rv hne hcross i := by
  let e := finiteOddChord_splitEquiv hn ru rv hne hcross
  change e (finiteOddChord_oppositeOccurrence
    (e.symm (e (.inl i)))) = e (.inr i)
  rw [e.symm_apply_apply]
  rfl

@[simp] theorem finiteOddChord_splitMate_splitV
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    (i : Fin n) :
    finiteOddChord_splitMate hn ru rv hne hcross
      (finiteOddChord_splitV hn ru rv hne hcross i) =
        finiteOddChord_splitU hn ru rv hne hcross i := by
  let e := finiteOddChord_splitEquiv hn ru rv hne hcross
  change e (finiteOddChord_oppositeOccurrence
    (e.symm (e (.inr i)))) = e (.inl i)
  rw [e.symm_apply_apply]
  rfl

/-- The split matching has no fixed points. -/
theorem finiteOddChord_splitMate_ne_self
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    (t : Fin (2 * n)) :
    finiteOddChord_splitMate hn ru rv hne hcross t ≠ t := by
  let e := finiteOddChord_splitEquiv hn ru rv hne hcross
  intro ht
  have hmate :
      e (finiteOddChord_oppositeOccurrence (e.symm t)) = t := ht
  have hh :
      finiteOddChord_oppositeOccurrence (e.symm t) = e.symm t := by
    apply e.injective
    exact hmate.trans (e.apply_symm_apply t).symm
  cases h : e.symm t with
  | inl i =>
      simp [finiteOddChord_oppositeOccurrence, h] at hh
  | inr i =>
      simp [finiteOddChord_oppositeOccurrence, h] at hh

/-- Every slot belongs to one of the two occurrences of its chord. -/
theorem finiteOddChord_splitWord_fiber
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    (t : Fin (2 * n)) :
    t = finiteOddChord_splitU hn ru rv hne hcross
          (finiteOddChord_splitWord hn ru rv hne hcross t) ∨
      t = finiteOddChord_splitV hn ru rv hne hcross
          (finiteOddChord_splitWord hn ru rv hne hcross t) := by
  let e := finiteOddChord_splitEquiv hn ru rv hne hcross
  have ht : t = e (e.symm t) := (e.apply_symm_apply t).symm
  cases hocc : e.symm t with
  | inl i =>
      left
      have hw : finiteOddChord_splitWord
          hn ru rv hne hcross t = i := by
        change finiteOddChord_occurrenceChord (e.symm t) = i
        rw [hocc]
        rfl
      rw [hw]
      change t = e (.inl i)
      exact ht.trans (congrArg e hocc)
  | inr i =>
      right
      have hw : finiteOddChord_splitWord
          hn ru rv hne hcross t = i := by
        change finiteOddChord_occurrenceChord (e.symm t) = i
        rw [hocc]
        rfl
      rw [hw]
      change t = e (.inr i)
      exact ht.trans (congrArg e hocc)

/-- A chord label occurs at exactly its two distinguished positions. -/
theorem finiteOddChord_splitWord_eq_iff
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    (t : Fin (2 * n)) (i : Fin n) :
    finiteOddChord_splitWord hn ru rv hne hcross t = i ↔
      t = finiteOddChord_splitU hn ru rv hne hcross i ∨
      t = finiteOddChord_splitV hn ru rv hne hcross i := by
  constructor
  · intro hi
    rcases finiteOddChord_splitWord_fiber
        hn ru rv hne hcross t with h | h
    · exact Or.inl (hi ▸ h)
    · exact Or.inr (hi ▸ h)
  · rintro (h | h)
    · rw [h]
      exact finiteOddChord_splitWord_splitU hn ru rv hne hcross i
    · rw [h]
      exact finiteOddChord_splitWord_splitV hn ru rv hne hcross i

/-- Matching two positions does not change their chord label. -/
@[simp] theorem finiteOddChord_splitWord_mate
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    (t : Fin (2 * n)) :
    finiteOddChord_splitWord hn ru rv hne hcross
      (finiteOddChord_splitMate hn ru rv hne hcross t) =
    finiteOddChord_splitWord hn ru rv hne hcross t := by
  let e := finiteOddChord_splitEquiv hn ru rv hne hcross
  change finiteOddChord_occurrenceChord
      (e.symm (e (finiteOddChord_oppositeOccurrence (e.symm t)))) =
    finiteOddChord_occurrenceChord (e.symm t)
  rw [e.symm_apply_apply]
  cases e.symm t <;> rfl

end GraphFormalization.CycleBridge.Cycle


/-! ## Applying the ordered-cycle reduction to the split diagram -/

namespace GraphFormalization.CycleBridge.Cycle

/-- Reindexing the same finite interval preserves strict alternation. -/
private theorem finiteOddChord_endpointCross_cast
    {r s : ℕ} (h : r = s) (a b c d : Fin r) :
    finiteEndpointCross
        (a.cast h) (b.cast h) (c.cast h) (d.cast h) ↔
      finiteEndpointCross a b c d := by
  let f : Fin 4 → Fin r := ![a, b, c, d]
  let g : Fin 4 → Fin s := fun t => (f t).cast h
  have hord (x y : Fin 4) :
      g x < g y ↔ f x < f y := by
    change
      (f x).val < (f y).val ↔
        (f x).val < (f y).val
    rfl
  simpa [f, g] using
    finiteEndpointCross_congr_four_order f g hord

/-- First endpoint in the old Fin (n+n) coordinate convention. -/
noncomputable def finiteOddChord_splitOrderedU
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i)) :
    Fin n → Fin (n + n) :=
  fun i =>
    (finiteOddChord_splitU hn ru rv hne hcross i).cast
      (by omega : 2 * n = n + n)

/-- Second endpoint in the old Fin (n+n) convention. -/
noncomputable def finiteOddChord_splitOrderedV
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i)) :
    Fin n → Fin (n + n) :=
  fun i =>
    (finiteOddChord_splitV hn ru rv hne hcross i).cast
      (by omega : 2 * n = n + n)


/-- The split diagram satisfies the exact ordered-cycle hypotheses. -/
theorem finiteOddChord_splitOrdered_data
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i)) :
    let U := finiteOddChord_splitOrderedU hn ru rv hne hcross
    let V := finiteOddChord_splitOrderedV hn ru rv hne hcross
    Function.Injective U ∧
      Function.Injective V ∧
      (∀ i j, U i ≠ V j) ∧
      (∀ i j, i ≠ j →
        (endpointCross (U i) (V i) (U j) (V j) ↔
          finRotate n i = j ∨ finRotate n j = i)) := by
  classical
  dsimp only

  let U := finiteOddChord_splitU hn ru rv hne hcross
  let V := finiteOddChord_splitV hn ru rv hne hcross
  let h : 2 * n = n + n := by omega

  have hU : Function.Injective
      (finiteOddChord_splitOrderedU
        hn ru rv hne hcross) := by
    intro i j hij
    apply finiteOddChord_splitU_injective
      hn ru rv hne hcross
    apply Fin.ext
    have hval := congrArg Fin.val hij
    simpa only
      [finiteOddChord_splitOrderedU, Fin.val_cast]
      using hval

  have hV : Function.Injective
      (finiteOddChord_splitOrderedV
        hn ru rv hne hcross) := by
    intro i j hij
    apply finiteOddChord_splitV_injective
      hn ru rv hne hcross
    apply Fin.ext
    have hval := congrArg Fin.val hij
    simpa only
      [finiteOddChord_splitOrderedV, Fin.val_cast]
      using hval

  have hUV : ∀ i j,
      finiteOddChord_splitOrderedU hn ru rv hne hcross i ≠
        finiteOddChord_splitOrderedV
          hn ru rv hne hcross j := by
    intro i j hij
    apply finiteOddChord_splitU_ne_splitV
      hn ru rv hne hcross i j
    apply Fin.ext
    have hval := congrArg Fin.val hij
    simpa only
      [finiteOddChord_splitOrderedU,
       finiteOddChord_splitOrderedV,
       Fin.val_cast]
      using hval

  refine ⟨hU, hV, hUV, ?_⟩

  intro i j hij

  have hcast :=
    finiteOddChord_endpointCross_cast h
      (U i) (V i) (U j) (V j)

  have hcycle :=
    finiteOddChord_split_cross_iff_rotate
      hn ru rv hne hcross i j hij

  change
    endpointCross
        ((U i).cast h) ((V i).cast h)
        ((U j).cast h) ((V j).cast h) ↔
      finRotate n i = j ∨ finRotate n j = i

  exact hcast.trans hcycle


/-- The zero-cut matching has circular distance three. -/
theorem finiteOddChord_splitOrdered_zero_cut_three
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i)) :
    let U := finiteOddChord_splitOrderedU hn ru rv hne hcross
    let V := finiteOddChord_splitOrderedV hn ru rv hne hcross
    ∃ i : Fin n, ∃ t : Fin (n + n),
      ((U i = 0 ∧ t = V i) ∨
        (V i = 0 ∧ t = U i)) ∧
      (t.val = 3 ∨ t.val + 3 = n + n) := by
  classical

  letI : NeZero (n + n) := ⟨by omega⟩

  let U := finiteOddChord_splitOrderedU hn ru rv hne hcross
  let V := finiteOddChord_splitOrderedV hn ru rv hne hcross

  obtain ⟨hU, hV, hUV, hX⟩ :=
    finiteOddChord_splitOrdered_data hn ru rv hne hcross

  obtain
      ⟨i, t, hzero, _ht, _hsp, _hsucc, _hpred, hside⟩ :=
    ordered_cycle_chord_diagram_zero_cut_exact_three
      hn U V hU hV hUV hX

  refine ⟨i, t, hzero, ?_⟩

  rcases hside with hthree | hreverse
  · exact Or.inl hthree.2
  · exact Or.inr hreverse.2


/-- The fully split ordered graph contains a subdivision of K33. -/
theorem finiteOddChord_splitOrdered_hasTopologicalMinor_K33
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (hodd : n % 2 = 1)
    (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i)) :
    _root_.GraphFormalization.TopologicalMinor.HasTopologicalMinor
      (orderedChordGraph
        (finiteOddChord_splitOrderedU hn ru rv hne hcross)
        (finiteOddChord_splitOrderedV hn ru rv hne hcross)) K33 := by
  classical

  letI : NeZero (n + n) := ⟨by omega⟩

  obtain ⟨hU, hV, hUV, hX⟩ :=
    finiteOddChord_splitOrdered_data
      hn ru rv hne hcross

  exact hasTopologicalMinor_K33_of_odd_orderedChordGraph
    (by omega : 5 ≤ n)
    hodd
    (finiteOddChord_splitOrderedU hn ru rv hne hcross)
    (finiteOddChord_splitOrderedV hn ru rv hne hcross)
    hU hV hUV hX



/-- The mate of slot zero has circular distance three. -/
theorem finiteOddChord_splitMate_zero_three
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i)) :
    (finiteOddChord_splitMate hn ru rv hne hcross
      (0 : Fin (2 * n))).val = 3 ∨
    (finiteOddChord_splitMate hn ru rv hne hcross
      (0 : Fin (2 * n))).val + 3 = 2 * n := by
  classical

  let U := finiteOddChord_splitU hn ru rv hne hcross
  let V := finiteOddChord_splitV hn ru rv hne hcross
  let M := finiteOddChord_splitMate hn ru rv hne hcross

  obtain ⟨i, t, hzero, ht⟩ :=
    finiteOddChord_splitOrdered_zero_cut_three
      hn ru rv hne hcross

  have hm : (M (0 : Fin (2 * n))).val = t.val := by
    rcases hzero with ⟨hu0, htv⟩ | ⟨hv0, htu⟩

    · have h0 : U i = 0 := by
        apply Fin.ext
        have h := congrArg Fin.val hu0
        simpa only
          [finiteOddChord_splitOrderedU, Fin.val_cast]
          using h

      have hval : (V i).val = t.val := by
        have h := congrArg Fin.val htv.symm
        simpa only
          [finiteOddChord_splitOrderedV, Fin.val_cast]
          using h

      calc
        (M 0).val = (M (U i)).val :=
          congrArg Fin.val (congrArg M h0.symm)
        _ = (V i).val := congrArg Fin.val
            (finiteOddChord_splitMate_splitU
              hn ru rv hne hcross i)
        _ = t.val := hval

    · have h0 : V i = 0 := by
        apply Fin.ext
        have h := congrArg Fin.val hv0
        simpa only
          [finiteOddChord_splitOrderedV, Fin.val_cast]
          using h

      have hval : (U i).val = t.val := by
        have h := congrArg Fin.val htu.symm
        simpa only
          [finiteOddChord_splitOrderedU, Fin.val_cast]
          using h

      calc
        (M 0).val = (M (V i)).val :=
          congrArg Fin.val (congrArg M h0.symm)
        _ = (U i).val := congrArg Fin.val
            (finiteOddChord_splitMate_splitV
              hn ru rv hne hcross i)
        _ = t.val := hval

  rcases ht with ht | ht
  · exact Or.inl (hm.trans ht)
  · apply Or.inr
    change (M (0 : Fin (2 * n))).val + 3 = 2 * n
    calc
      (M (0 : Fin (2 * n))).val + 3
          = t.val + 3 :=
            congrArg (fun x : ℕ => x + 3) hm
      _ = n + n := ht
      _ = 2 * n := by omega


end GraphFormalization.CycleBridge.Cycle

/-!
## Physical projection from the split double-occurrence word

The split K33 model cannot simply be mapped into the unsplit graph:
identifying endpoints can destroy a subdivision. This section proves the
projection facts needed for a connected-fiber construction in the unsplit graph.
-/
namespace GraphFormalization.CycleBridge.Cycle

/-- The original boundary vertex represented by a split slot. -/
noncomputable def finiteOddChord_splitPhysicalPoint
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i)) :
    Fin (2 * n) → Fin m :=
  fun t => finiteOddChord_occurrencePoint ru rv
    (finiteOddChord_occurrenceAt hn ru rv hne hcross t)

@[simp] theorem finiteOddChord_splitPhysicalPoint_splitU
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    (i : Fin n) :
    finiteOddChord_splitPhysicalPoint hn ru rv hne hcross
      (finiteOddChord_splitU hn ru rv hne hcross i) = ru i := by
  change finiteOddChord_occurrencePoint ru rv
    (finiteOddChord_occurrenceAt hn ru rv hne hcross
      (finiteOddChord_splitEmbedding hn ru rv hne hcross (.inl i))) = ru i
  rw [finiteOddChord_occurrenceAt_splitEmbedding]
  rfl

@[simp] theorem finiteOddChord_splitPhysicalPoint_splitV
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    (i : Fin n) :
    finiteOddChord_splitPhysicalPoint hn ru rv hne hcross
      (finiteOddChord_splitV hn ru rv hne hcross i) = rv i := by
  change finiteOddChord_occurrencePoint ru rv
    (finiteOddChord_occurrenceAt hn ru rv hne hcross
      (finiteOddChord_splitEmbedding hn ru rv hne hcross (.inr i))) = rv i
  rw [finiteOddChord_occurrenceAt_splitEmbedding]
  rfl

/-- Compression covers every actual boundary vertex. -/
theorem finiteOddChord_splitPhysicalPoint_surjective
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    (hcover : ∀ t : Fin m, ∃ i : Fin n, t = ru i ∨ t = rv i) :
    Function.Surjective
      (finiteOddChord_splitPhysicalPoint hn ru rv hne hcross) := by
  intro z
  obtain ⟨i, hi | hi⟩ := hcover z
  · exact ⟨finiteOddChord_splitU hn ru rv hne hcross i,
      (finiteOddChord_splitPhysicalPoint_splitU hn ru rv hne hcross i).trans hi.symm⟩
  · exact ⟨finiteOddChord_splitV hn ru rv hne hcross i,
      (finiteOddChord_splitPhysicalPoint_splitV hn ru rv hne hcross i).trans hi.symm⟩

/-- Strict ordering of two split slots at distinct physical vertices is
exactly the ordering of the corresponding physical boundary vertices. -/
theorem finiteOddChord_splitPhysicalPoint_lt_iff
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    (s t : Fin (2 * n))
    (hst : finiteOddChord_splitPhysicalPoint hn ru rv hne hcross s ≠
      finiteOddChord_splitPhysicalPoint hn ru rv hne hcross t) :
    s < t ↔
      finiteOddChord_splitPhysicalPoint hn ru rv hne hcross s <
      finiteOddChord_splitPhysicalPoint hn ru rv hne hcross t := by
  let e := finiteOddChord_splitEquiv hn ru rv hne hcross
  let o := e.symm s
  let p := e.symm t
  have hneq : finiteOddChord_occurrencePoint ru rv o ≠
      finiteOddChord_occurrencePoint ru rv p := hst
  have h := finiteOddChord_splitRank_lt_iff_point_lt
    hn ru rv hne hcross o p hneq
  change e (e.symm s) < e (e.symm t) ↔
    finiteOddChord_occurrencePoint ru rv (e.symm s) <
      finiteOddChord_occurrencePoint ru rv (e.symm t) at h
  simpa only [e.apply_symm_apply] using h

/-- The physical projection is weakly increasing along the linear slot order. -/
theorem finiteOddChord_splitPhysicalPoint_monotone
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i)) :
    Monotone (finiteOddChord_splitPhysicalPoint hn ru rv hne hcross) := by
  intro s t hst
  let q := finiteOddChord_splitPhysicalPoint hn ru rv hne hcross
  by_cases he : q s = q t
  · exact le_of_eq he
  · rcases lt_or_eq_of_le hst with hlt | hEq
    · exact le_of_lt
        ((finiteOddChord_splitPhysicalPoint_lt_iff
          hn ru rv hne hcross s t he).mp hlt)
    · exact (he (congrArg q hEq)).elim

/-- Each original boundary vertex occupies one consecutive interval
of the split word. In particular a physical fiber cannot reappear
later after an occurrence of a different boundary vertex. -/
theorem finiteOddChord_splitPhysicalPoint_fiber_convex
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    (s t u : Fin (2 * n)) (hst : s ≤ t) (htu : t ≤ u)
    (hsu : finiteOddChord_splitPhysicalPoint hn ru rv hne hcross s =
      finiteOddChord_splitPhysicalPoint hn ru rv hne hcross u) :
    finiteOddChord_splitPhysicalPoint hn ru rv hne hcross t =
      finiteOddChord_splitPhysicalPoint hn ru rv hne hcross s := by
  let q := finiteOddChord_splitPhysicalPoint hn ru rv hne hcross
  have hmono := finiteOddChord_splitPhysicalPoint_monotone
    hn ru rv hne hcross
  apply le_antisymm
  · calc
      q t ≤ q u := hmono htu
      _ = q s := hsu.symm
  · exact hmono hst


/-- Two consecutive split positions either refer to the same original
vertex or refer to consecutive original vertices. The compressed
endpoint-cover assumption excludes gaps in the boundary order. -/
theorem finiteOddChord_splitPhysicalPoint_consecutive
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    (hcover : ∀ t : Fin m, ∃ i : Fin n, t = ru i ∨ t = rv i)
    (s t : Fin (2 * n)) (hst : s.val + 1 = t.val) :
    finiteOddChord_splitPhysicalPoint hn ru rv hne hcross s =
        finiteOddChord_splitPhysicalPoint hn ru rv hne hcross t ∨
      (finiteOddChord_splitPhysicalPoint hn ru rv hne hcross s).val + 1 =
        (finiteOddChord_splitPhysicalPoint hn ru rv hne hcross t).val := by
  classical

  let q := finiteOddChord_splitPhysicalPoint hn ru rv hne hcross

  have hslt : s < t := by
    change s.val < t.val
    omega

  have hle : q s ≤ q t :=
    (finiteOddChord_splitPhysicalPoint_monotone
      hn ru rv hne hcross) hslt.le

  by_cases he : q s = q t
  · exact Or.inl he

  right
  change (q s).val + 1 = (q t).val

  have hlt : q s < q t := lt_of_le_of_ne hle he

  have hltval : (q s).val < (q t).val := hlt

  by_contra hgap

  have hgap' : (q s).val + 1 < (q t).val := by
    omega
  -- A physical vertex strictly between the two endpoint positions.
  let z : Fin m :=
    ⟨(q s).val + 1, lt_trans hgap' (q t).isLt⟩

  -- Every physical vertex is represented by some split occurrence.
  obtain ⟨u, hu⟩ :=
    finiteOddChord_splitPhysicalPoint_surjective
      hn ru rv hne hcross hcover z

  have hu' : q u = z := hu

  have hsz : q s < z := by
    change (q s).val < (q s).val + 1
    omega

  have hzt : z < q t := by
    change (q s).val + 1 < (q t).val
    exact hgap'

  have hsneq : q s ≠ q u := by
    intro he'
    have hzEq : q s = z := he'.trans hu'
    exact (ne_of_lt hsz) hzEq
  have hutneq : q u ≠ q t := by
    intro he'
    have hzEq : z = q t := hu'.symm.trans he'
    exact (ne_of_lt hzt) hzEq
  have hsuPoint : q s < q u := by
    calc
      q s < z := hsz
      _ = q u := hu'.symm
  have hutPoint : q u < q t := by
    calc
      q u = z := hu'
      _ < q t := hzt
  have hsu : s < u :=
    (finiteOddChord_splitPhysicalPoint_lt_iff
      hn ru rv hne hcross s u hsneq).2 hsuPoint
  have hut : u < t :=
    (finiteOddChord_splitPhysicalPoint_lt_iff
      hn ru rv hne hcross u t hutneq).2 hutPoint
  have hsval : s.val < u.val := hsu
  have htval : u.val < t.val := hut
  omega



/-- A consecutive boundary edge survives projection unless its two
slots were split occurrences of the same actual boundary vertex. -/
theorem finiteOddChord_splitPhysicalPoint_boundary_adj_or_eq
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (hm : 2 ≤ m)
    (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    (hcover : ∀ t : Fin m, ∃ i : Fin n, t = ru i ∨ t = rv i)
    (s t : Fin (2 * n)) (hst : s.val + 1 = t.val) :
    let q := finiteOddChord_splitPhysicalPoint hn ru rv hne hcross
    q s = q t ∨
      (finiteOverlapChordGraph ru rv).Adj (q s) (q t) := by
  classical
  dsimp only
  let q := finiteOddChord_splitPhysicalPoint hn ru rv hne hcross
  rcases finiteOddChord_splitPhysicalPoint_consecutive
      hn ru rv hne hcross hcover s t hst with he | hs
  · exact Or.inl he
  · right
    -- Express the consecutive relation with the local abbreviation q.
    have hs' : (q s).val + 1 = (q t).val := hs
    have hne' : q s ≠ q t := by
      intro he
      have hv : (q s).val = (q t).val :=
        congrArg Fin.val he
      omega
    have hrot : finRotate m (q s) = q t := by
      rw [finRotate_apply]
      apply Fin.ext
      simp only [Fin.val_add, Fin.val_one']
      have h1 : 1 % m = 1 := by
        apply Nat.mod_eq_of_lt
        omega
      rw [h1]
      have hbound : (q s).val + 1 < m := by
        calc
          (q s).val + 1 = (q t).val := hs'
          _ < m := (q t).isLt
      rw [Nat.mod_eq_of_lt hbound]
      exact hs'
    exact ⟨hne', Or.inl hrot⟩

/-- The smallest split slot represents the first actual boundary vertex. -/
theorem finiteOddChord_splitPhysicalPoint_zero
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    (hcover : ∀ t : Fin m, ∃ i : Fin n, t = ru i ∨ t = rv i) :
    finiteOddChord_splitPhysicalPoint hn ru rv hne hcross
      (0 : Fin (2 * n)) = 0 := by
  let q := finiteOddChord_splitPhysicalPoint hn ru rv hne hcross
  obtain ⟨t, ht⟩ := finiteOddChord_splitPhysicalPoint_surjective
    hn ru rv hne hcross hcover (0 : Fin m)
  have ht' : q t = 0 := ht
  have hle : q (0 : Fin (2 * n)) ≤ q t :=
    (finiteOddChord_splitPhysicalPoint_monotone
      hn ru rv hne hcross) (Fin.zero_le t)
  rw [ht'] at hle
  change q (0 : Fin (2 * n)) = 0
  exact le_antisymm hle (Fin.zero_le _)


/-- Every split chord becomes an actual chord edge after projection,
including when other chords have shared endpoints. -/
theorem finiteOddChord_splitPhysicalPoint_mate_adj
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    (t : Fin (2 * n)) :
    (finiteOverlapChordGraph ru rv).Adj
      (finiteOddChord_splitPhysicalPoint hn ru rv hne hcross t)
      (finiteOddChord_splitPhysicalPoint hn ru rv hne hcross
        (finiteOddChord_splitMate hn ru rv hne hcross t)) := by
  classical
  let i := finiteOddChord_splitWord hn ru rv hne hcross t
  rcases finiteOddChord_splitWord_fiber
      hn ru rv hne hcross t with ht | ht
  · rw [ht, finiteOddChord_splitMate_splitU,
      finiteOddChord_splitPhysicalPoint_splitU,
      finiteOddChord_splitPhysicalPoint_splitV]
    exact Cycle.overlapChordGraph_chord_adj ru rv hne i
  · rw [ht, finiteOddChord_splitMate_splitV,
      finiteOddChord_splitPhysicalPoint_splitV,
      finiteOddChord_splitPhysicalPoint_splitU]
    exact (Cycle.overlapChordGraph_chord_adj ru rv hne i).symm

end GraphFormalization.CycleBridge.Cycle

/-! ## Physical separation at crossing cuts of the split chord word -/
namespace GraphFormalization.CycleBridge.Cycle

/-- The original endpoint under a split slot is an endpoint of its chord label. -/
theorem finiteOddChord_splitPhysicalPoint_mem_chord
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    (t : Fin (2 * n)) :
    finiteOddChord_splitPhysicalPoint hn ru rv hne hcross t ∈
      ({ru (finiteOddChord_splitWord hn ru rv hne hcross t),
        rv (finiteOddChord_splitWord hn ru rv hne hcross t)} : Set (Fin m)) := by
  rcases finiteOddChord_splitWord_fiber hn ru rv hne hcross t with ht | ht
  · rw [ht, finiteOddChord_splitWord_splitU,
      finiteOddChord_splitPhysicalPoint_splitU]
    simp
  · rw [ht, finiteOddChord_splitWord_splitV,
      finiteOddChord_splitPhysicalPoint_splitV]
    simp


/-- Positions whose chord labels are adjacent in the conflict cycle
cannot be identified by the physical boundary projection. -/
theorem finiteOddChord_splitPhysicalPoint_ne_of_crossing_labels
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    (s t : Fin (2 * n))
    (hadj :
      finRotate n (finiteOddChord_splitWord hn ru rv hne hcross s) =
        finiteOddChord_splitWord hn ru rv hne hcross t ∨
      finRotate n (finiteOddChord_splitWord hn ru rv hne hcross t) =
        finiteOddChord_splitWord hn ru rv hne hcross s) :
    finiteOddChord_splitPhysicalPoint hn ru rv hne hcross s ≠
      finiteOddChord_splitPhysicalPoint hn ru rv hne hcross t := by
  let w := finiteOddChord_splitWord hn ru rv hne hcross
  let q := finiteOddChord_splitPhysicalPoint hn ru rv hne hcross
  let i := w s
  let j := w t
  have hij : i ≠ j := by
    intro he
    rcases hadj with h | h
    · exact (finRotate_ne_self_of_two_le (by omega : 2 ≤ n) i)
        (h.trans he.symm)
    · exact (finRotate_ne_self_of_two_le (by omega : 2 ≤ n) j)
        (h.trans he)
  have hc : endpointCross (ru i) (rv i) (ru j) (rv j) :=
    (hcross i j hij).2 hadj
  have hd := Cycle.endpointCross_disjoint_pairs hc
  have hs : q s ∈ ({ru i, rv i} : Set (Fin m)) :=
    finiteOddChord_splitPhysicalPoint_mem_chord hn ru rv hne hcross s
  have ht : q t ∈ ({ru j, rv j} : Set (Fin m)) :=
    finiteOddChord_splitPhysicalPoint_mem_chord hn ru rv hne hcross t
  intro he
  have he' : q s = q t := he
  have ht' : q s ∈ ({ru j, rv j} : Set (Fin m)) := by
    rw [he']
    exact ht
  exact (Set.disjoint_left.mp hd) hs ht'


/-- Ordered crossing labels separate physical points strictly. -/
theorem finiteOddChord_splitPhysicalPoint_lt_of_crossing_labels
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    (s t : Fin (2 * n)) (hst : s < t)
    (hadj :
      finRotate n (finiteOddChord_splitWord hn ru rv hne hcross s) =
        finiteOddChord_splitWord hn ru rv hne hcross t ∨
      finRotate n (finiteOddChord_splitWord hn ru rv hne hcross t) =
        finiteOddChord_splitWord hn ru rv hne hcross s) :
    finiteOddChord_splitPhysicalPoint hn ru rv hne hcross s <
      finiteOddChord_splitPhysicalPoint hn ru rv hne hcross t := by
  have hle := (finiteOddChord_splitPhysicalPoint_monotone
    hn ru rv hne hcross) hst.le
  have hne' := finiteOddChord_splitPhysicalPoint_ne_of_crossing_labels
    hn ru rv hne hcross s t hadj
  exact lt_of_le_of_ne hle hne'

/-- A certified crossing between slots 2*k and 2*k+1
separates every physical endpoint to its left from every endpoint
to its right, not just the two endpoints of the cut. -/
theorem finiteOddChord_splitPhysicalPoint_even_cut_strict
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    (k : ℕ) (hk : 2 * k + 1 < 2 * n)
    (s t : Fin (2 * n)) (hs : s.val ≤ 2 * k)
    (ht : 2 * k + 1 ≤ t.val)
    (hadj :
      finRotate n
          (finiteOddChord_splitWord hn ru rv hne hcross
            ⟨2 * k, by omega⟩) =
        finiteOddChord_splitWord hn ru rv hne hcross ⟨2 * k + 1, hk⟩ ∨
      finRotate n
          (finiteOddChord_splitWord hn ru rv hne hcross
            ⟨2 * k + 1, hk⟩) =
        finiteOddChord_splitWord hn ru rv hne hcross ⟨2 * k, by omega⟩) :
    finiteOddChord_splitPhysicalPoint hn ru rv hne hcross s <
      finiteOddChord_splitPhysicalPoint hn ru rv hne hcross t := by
  let q := finiteOddChord_splitPhysicalPoint hn ru rv hne hcross
  let a : Fin (2 * n) := ⟨2 * k, by omega⟩
  let b : Fin (2 * n) := ⟨2 * k + 1, hk⟩
  have hsa : s ≤ a := by change s.val ≤ 2 * k; exact hs
  have hbt : b ≤ t := by change 2 * k + 1 ≤ t.val; exact ht
  have hab : a < b := by change 2 * k < 2 * k + 1; omega
  have hcross' : finRotate n
      (finiteOddChord_splitWord hn ru rv hne hcross a) =
        finiteOddChord_splitWord hn ru rv hne hcross b ∨
      finRotate n
      (finiteOddChord_splitWord hn ru rv hne hcross b) =
        finiteOddChord_splitWord hn ru rv hne hcross a := hadj
  have hsep : q a < q b := finiteOddChord_splitPhysicalPoint_lt_of_crossing_labels
    hn ru rv hne hcross a b hab hcross'
  exact lt_of_le_of_lt
    ((finiteOddChord_splitPhysicalPoint_monotone hn ru rv hne hcross) hsa)
    (lt_of_lt_of_le hsep
      ((finiteOddChord_splitPhysicalPoint_monotone hn ru rv hne hcross) hbt))

/-- Shared physical endpoints cannot straddle a crossing cut.
This is the obstruction that the canonical-phase lemma must exploit. -/
theorem finiteOddChord_shared_point_excludes_crossing_cut
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    (k : ℕ) (hk : 2 * k + 1 < 2 * n)
    (s t : Fin (2 * n)) (hs : s.val ≤ 2 * k)
    (ht : 2 * k + 1 ≤ t.val)
    (heq : finiteOddChord_splitPhysicalPoint hn ru rv hne hcross s =
      finiteOddChord_splitPhysicalPoint hn ru rv hne hcross t) :
    ¬ (finRotate n
          (finiteOddChord_splitWord hn ru rv hne hcross
            ⟨2 * k, by omega⟩) =
        finiteOddChord_splitWord hn ru rv hne hcross ⟨2 * k + 1, hk⟩ ∨
      finRotate n
          (finiteOddChord_splitWord hn ru rv hne hcross
            ⟨2 * k + 1, hk⟩) =
        finiteOddChord_splitWord hn ru rv hne hcross ⟨2 * k, by omega⟩) := by
  intro hadj
  have hlt := finiteOddChord_splitPhysicalPoint_even_cut_strict
    hn ru rv hne hcross k hk s t hs ht hadj
  exact (ne_of_lt hlt) heq


/-- If every even-to-odd boundary is a crossing boundary, two occurrences
of one original vertex can only be the consecutive odd/even pair.
This is the global non-identification statement needed for port fibers. -/
theorem finiteOddChord_shared_point_odd_pair_of_even_crossing_cuts
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    (hcuts : ∀ (k : ℕ) (hk : 2 * k + 1 < 2 * n),
      finRotate n
          (finiteOddChord_splitWord hn ru rv hne hcross
            ⟨2 * k, by omega⟩) =
        finiteOddChord_splitWord hn ru rv hne hcross ⟨2 * k + 1, hk⟩ ∨
      finRotate n
          (finiteOddChord_splitWord hn ru rv hne hcross
            ⟨2 * k + 1, hk⟩) =
        finiteOddChord_splitWord hn ru rv hne hcross ⟨2 * k, by omega⟩)
    (s t : Fin (2 * n))
    (heq : finiteOddChord_splitPhysicalPoint hn ru rv hne hcross s =
      finiteOddChord_splitPhysicalPoint hn ru rv hne hcross t) :
    s = t ∨
      (s.val + 1 = t.val ∧ s.val % 2 = 1) ∨
      (t.val + 1 = s.val ∧ t.val % 2 = 1) := by
  let q := finiteOddChord_splitPhysicalPoint hn ru rv hne hcross
  have hno (a b : Fin (2 * n)) (hab : q a = q b)
      (k : ℕ) (hk : 2 * k + 1 < 2 * n)
      (ha : a.val ≤ 2 * k) (hb : 2 * k + 1 ≤ b.val) : False := by
    have hlt := finiteOddChord_splitPhysicalPoint_even_cut_strict
      hn ru rv hne hcross k hk a b ha hb (hcuts k hk)
    exact (ne_of_lt hlt) hab
  have hfwd (a b : Fin (2 * n)) (hab : q a = q b)
      (hlt : a.val < b.val) :
      a.val + 1 = b.val ∧ a.val % 2 = 1 := by
    have hodd : a.val % 2 = 1 := by
      by_contra hh
      have heven : a.val % 2 = 0 := by omega
      let k := a.val / 2
      have hak : a.val = 2 * k := by dsimp [k]; omega
      have hk : 2 * k + 1 < 2 * n := by
        have hbLt := b.isLt
        omega
      exact hno a b hab k hk (by omega) (by omega)
    have hnext : a.val + 1 = b.val := by
      by_contra hh
      have hgap : a.val + 2 ≤ b.val := by omega
      let k := (a.val + 1) / 2
      have hak : 2 * k = a.val + 1 := by dsimp [k]; omega
      have hk : 2 * k + 1 < 2 * n := by
        have hbLt := b.isLt
        omega
      exact hno a b hab k hk (by omega) (by omega)
    exact ⟨hnext, hodd⟩
  rcases lt_trichotomy s.val t.val with hlt | he | hgt
  · exact Or.inr (Or.inl (hfwd s t heq hlt))
  · exact Or.inl (Fin.ext he)
  · exact Or.inr (Or.inr (hfwd t s heq.symm hgt))


/-- Slot zero is paired with the last slot as a two-port cell;
all other cells consist of a consecutive odd/even pair. -/
def finiteOddChord_oddPortIndex (n : ℕ) (t : Fin (2 * n)) : Fin n :=
  if h : t.val = 0 then
    ⟨n - 1, by have ht := t.isLt; omega⟩
  else
    ⟨(t.val - 1) / 2, by have ht := t.isLt; omega⟩

/-- Equal physical vertices have the same odd-phase port index, provided
the standard even crossing cuts have been established. -/
theorem finiteOddChord_oddPortIndex_eq_of_same_physical_point
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    (hcuts : ∀ (k : ℕ) (hk : 2 * k + 1 < 2 * n),
      finRotate n
          (finiteOddChord_splitWord hn ru rv hne hcross
            ⟨2 * k, by omega⟩) =
        finiteOddChord_splitWord hn ru rv hne hcross ⟨2 * k + 1, hk⟩ ∨
      finRotate n
          (finiteOddChord_splitWord hn ru rv hne hcross
            ⟨2 * k + 1, hk⟩) =
        finiteOddChord_splitWord hn ru rv hne hcross ⟨2 * k, by omega⟩)
    (s t : Fin (2 * n))
    (heq : finiteOddChord_splitPhysicalPoint hn ru rv hne hcross s =
      finiteOddChord_splitPhysicalPoint hn ru rv hne hcross t) :
    finiteOddChord_oddPortIndex n s = finiteOddChord_oddPortIndex n t := by
  rcases finiteOddChord_shared_point_odd_pair_of_even_crossing_cuts
      hn ru rv hne hcross hcuts s t heq with he | ⟨hnext, hodd⟩ | ⟨hnext, hodd⟩
  · rw [he]
  · have hs : s.val ≠ 0 := by omega
    have ht : t.val ≠ 0 := by omega
    apply Fin.ext
    simp only [finiteOddChord_oddPortIndex, dif_neg hs, dif_neg ht]
    omega
  · have hs : s.val ≠ 0 := by omega
    have ht : t.val ≠ 0 := by omega
    apply Fin.ext
    simp only [finiteOddChord_oddPortIndex, dif_neg hs, dif_neg ht]
    omega

/-- An actual physical fiber, with slots assigned to the odd-phase cells. -/
noncomputable def finiteOddChord_oddPortFiber
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    (i : Fin n) : Set (Fin m) :=
  {x | ∃ t : Fin (2 * n),
    finiteOddChord_oddPortIndex n t = i ∧
    finiteOddChord_splitPhysicalPoint hn ru rv hne hcross t = x}

/-- The global crossing-cut condition gives genuinely disjoint fibers
in the original compressed graph, not merely in the split graph. -/
theorem finiteOddChord_oddPortFiber_disjoint_of_even_crossing_cuts
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    (hcuts : ∀ (k : ℕ) (hk : 2 * k + 1 < 2 * n),
      finRotate n
          (finiteOddChord_splitWord hn ru rv hne hcross
            ⟨2 * k, by omega⟩) =
        finiteOddChord_splitWord hn ru rv hne hcross ⟨2 * k + 1, hk⟩ ∨
      finRotate n
          (finiteOddChord_splitWord hn ru rv hne hcross
            ⟨2 * k + 1, hk⟩) =
        finiteOddChord_splitWord hn ru rv hne hcross ⟨2 * k, by omega⟩) :
    ∀ i j, i ≠ j →
      Disjoint (finiteOddChord_oddPortFiber hn ru rv hne hcross i)
        (finiteOddChord_oddPortFiber hn ru rv hne hcross j) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨s, hs, hxs⟩ := hx
  obtain ⟨t, ht, hxt⟩ := hy
  have hq : finiteOddChord_splitPhysicalPoint hn ru rv hne hcross s =
      finiteOddChord_splitPhysicalPoint hn ru rv hne hcross t :=
    hxs.trans hxt.symm
  have hindex := finiteOddChord_oddPortIndex_eq_of_same_physical_point
    hn ru rv hne hcross hcuts s t hq
  exact hij (hs.symm.trans (hindex.trans ht))

end GraphFormalization.CycleBridge.Cycle

/-! ## Two-port cells for both phases -/
namespace GraphFormalization.CycleBridge.Cycle
open _root_.SimpleGraph GraphFormalization.TopologicalMinor


/-- The last split occurrence is at the last physical boundary vertex. -/
theorem finiteOddChord_splitPhysicalPoint_last
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (hm : 2 ≤ m)
    (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    (hcover : ∀ t : Fin m, ∃ i : Fin n, t = ru i ∨ t = rv i) :
    finiteOddChord_splitPhysicalPoint hn ru rv hne hcross
      (⟨2 * n - 1, by omega⟩ : Fin (2 * n)) =
      (⟨m - 1, by omega⟩ : Fin m) := by
  let q := finiteOddChord_splitPhysicalPoint hn ru rv hne hcross
  let a : Fin (2 * n) := ⟨2 * n - 1, by omega⟩
  let b : Fin m := ⟨m - 1, by omega⟩
  obtain ⟨t, ht⟩ := finiteOddChord_splitPhysicalPoint_surjective
    hn ru rv hne hcross hcover b
  have ht' : q t = b := ht
  have hta : t ≤ a := by
    change t.val ≤ 2 * n - 1
    have h := t.isLt
    omega
  have hle : b ≤ q a := by
    calc
      b = q t := ht'.symm
      _ ≤ q a := (finiteOddChord_splitPhysicalPoint_monotone
        hn ru rv hne hcross) hta
  change q a = b
  apply Fin.ext
  have hv : m - 1 ≤ (q a).val := hle
  have hlt := (q a).isLt
  change (q a).val = m - 1
  omega


/-- Closing the split cycle projects to an actual boundary edge. -/
theorem finiteOddChord_splitPhysicalPoint_wrap_adj
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (hm : 2 ≤ m)
    (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    (hcover : ∀ t : Fin m, ∃ i : Fin n, t = ru i ∨ t = rv i) :
    (finiteOverlapChordGraph ru rv).Adj
      (finiteOddChord_splitPhysicalPoint hn ru rv hne hcross
        (⟨2 * n - 1, by omega⟩ : Fin (2 * n)))
      (finiteOddChord_splitPhysicalPoint hn ru rv hne hcross 0) := by
  let q := finiteOddChord_splitPhysicalPoint hn ru rv hne hcross
  have hl : q (⟨2 * n - 1, by omega⟩ : Fin (2 * n)) =
      (⟨m - 1, by omega⟩ : Fin m) :=
    finiteOddChord_splitPhysicalPoint_last hn hm ru rv hne hcross hcover
  have hz : q (0 : Fin (2 * n)) = 0 :=
    finiteOddChord_splitPhysicalPoint_zero hn ru rv hne hcross hcover
  change (finiteOverlapChordGraph ru rv).Adj
    (q (⟨2 * n - 1, by omega⟩ : Fin (2 * n))) (q 0)
  rw [hl, hz]
  refine ⟨?_, Or.inl ?_⟩
  · intro h
    have hv := congrArg Fin.val h
    change m - 1 = 0 at hv
    omega
  · rw [finRotate_apply]
    apply Fin.ext
    simp only [Fin.val_add, Fin.val_one']
    have h1 : 1 % m = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    change ((m - 1) + 1) % m = 0
    have he : m - 1 + 1 = m := by omega
    rw [he, Nat.mod_self]

/-- Every directed boundary edge of the split cycle survives projection,
    apart from edges collapsed to one physical vertex. -/
theorem finiteOddChord_splitPhysicalPoint_next_adj_or_eq
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (hm : 2 ≤ m)
    (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    (hcover : ∀ t : Fin m, ∃ i : Fin n, t = ru i ∨ t = rv i)
    (s : Fin (2 * n)) :
    let q := finiteOddChord_splitPhysicalPoint hn ru rv hne hcross
    q s = q (s + 1) ∨
      (finiteOverlapChordGraph ru rv).Adj (q s) (q (s + 1)) := by
  classical
  dsimp only
  by_cases hs : s.val + 1 < 2 * n
  · let t : Fin (2 * n) := ⟨s.val + 1, hs⟩
    have hst : s + 1 = t := by
      apply Fin.ext
      simp only [Fin.val_add, Fin.val_one']
      have h1 : 1 % (2 * n) = 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1, Nat.mod_eq_of_lt hs]
    rw [hst]
    exact finiteOddChord_splitPhysicalPoint_boundary_adj_or_eq
      hn hm ru rv hne hcross hcover s t rfl
  · have hlast : s = (⟨2 * n - 1, by omega⟩ : Fin (2 * n)) := by
      apply Fin.ext
      change s.val = 2 * n - 1
      have h := s.isLt
      omega
    rw [hlast]
    have hnext :
        (⟨2 * n - 1, by omega⟩ : Fin (2 * n)) + 1 = 0 := by
      apply Fin.ext
      simp only [Fin.val_add, Fin.val_one']
      have h1 : 1 % (2 * n) = 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1]
      change ((2 * n - 1) + 1) % (2 * n) = 0
      have he : 2 * n - 1 + 1 = 2 * n := by omega
      rw [he, Nat.mod_self]
    rw [hnext]
    exact Or.inr (finiteOddChord_splitPhysicalPoint_wrap_adj
      hn hm ru rv hne hcross hcover)

/-- Connectivity of a physical two-point cell, including collapsed cells. -/
theorem finiteOddChord_twoPoint_connected
    {α : Type*} {H : SimpleGraph α} {a b : α}
    (hab : a = b ∨ H.Adj a b) :
    ∀ ⦃x y⦄, x ∈ ({a, b} : Set α) → y ∈ ({a, b} : Set α) →
      ∃ p : H.Walk x y, ∀ z ∈ p.support, z ∈ ({a, b} : Set α) := by
  classical
  intro x y hx hy
  by_cases hxy : x = y
  · subst y
    refine ⟨.nil, ?_⟩
    intro z hz
    have hz' : z = x := by simpa using hz
    exact hz' ▸ hx
  · have hadj : H.Adj x y := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hxy rfl).elim
      · rcases hab with he | h
        · exact (hxy he).elim
        · exact h
      · rcases hab with he | h
        · exact (hxy he.symm).elim
        · exact h.symm
      · exact (hxy rfl).elim
    refine ⟨hadj.toWalk, ?_⟩
    intro z hz
    have hz' : z = x ∨ z = y := by
      simpa [SimpleGraph.Adj.toWalk] using hz
    rcases hz' with rfl | rfl
    · exact hx
    · exact hy

/-- Starting position of a two-port cell in either parity phase. -/
def finiteOddChord_phaseStart (n : ℕ) [NeZero n]
    (phase : Bool) (i : Fin n) : Fin (2 * n) :=
  ⟨2 * i.val + (if phase then 1 else 0), by
    have hi := i.isLt
    cases phase <;> simp_all
    omega⟩

/-- The physical two-port fibers, with their phase kept explicit. -/
noncomputable def finiteOddChord_phaseFiber
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    (phase : Bool) (i : Fin n) : Set (Fin m) :=
  let q := finiteOddChord_splitPhysicalPoint hn ru rv hne hcross
  let s := finiteOddChord_phaseStart n phase i
  {q s, q (s + 1)}

/-- In either phase each cell is connected in the original graph. -/
theorem finiteOddChord_phaseFiber_connected
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (hm : 2 ≤ m) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    (hcover : ∀ t : Fin m, ∃ i : Fin n, t = ru i ∨ t = rv i)
    (phase : Bool) :
    ∀ i ⦃x y⦄,
      x ∈ finiteOddChord_phaseFiber hn ru rv hne hcross phase i →
      y ∈ finiteOddChord_phaseFiber hn ru rv hne hcross phase i →
      ∃ p : (finiteOverlapChordGraph ru rv).Walk x y,
        ∀ z ∈ p.support,
          z ∈ finiteOddChord_phaseFiber hn ru rv hne hcross phase i := by
  intro i x y hx hy
  let q := finiteOddChord_splitPhysicalPoint hn ru rv hne hcross
  let s := finiteOddChord_phaseStart n phase i
  have hab : q s = q (s + 1) ∨
      (finiteOverlapChordGraph ru rv).Adj (q s) (q (s + 1)) :=
    finiteOddChord_splitPhysicalPoint_next_adj_or_eq
      hn hm ru rv hne hcross hcover s
  change x ∈ ({q s, q (s + 1)} : Set (Fin m)) at hx
  change y ∈ ({q s, q (s + 1)} : Set (Fin m)) at hy
  change ∃ p : (finiteOverlapChordGraph ru rv).Walk x y,
    ∀ z ∈ p.support, z ∈ ({q s, q (s + 1)} : Set (Fin m))
  exact finiteOddChord_twoPoint_connected hab hx hy

end GraphFormalization.CycleBridge.Cycle

/-! The complementary (even) phase, disjointness from the odd cuts. -/
namespace GraphFormalization.CycleBridge.Cycle
open _root_.SimpleGraph GraphFormalization.TopologicalMinor

/-- Odd-position crossing cuts separate the even-phase physical cells. -/
theorem finiteOddChord_evenPhaseFiber_disjoint_of_odd_crossing_cuts
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    (hcuts : ∀ (k : ℕ) (hk : 2 * k + 2 < 2 * n),
      finRotate n
          (finiteOddChord_splitWord hn ru rv hne hcross
            ⟨2 * k + 1, by omega⟩) =
        finiteOddChord_splitWord hn ru rv hne hcross ⟨2 * k + 2, hk⟩ ∨
      finRotate n
          (finiteOddChord_splitWord hn ru rv hne hcross
            ⟨2 * k + 2, hk⟩) =
        finiteOddChord_splitWord hn ru rv hne hcross
          ⟨2 * k + 1, by omega⟩) :
    ∀ i j, i ≠ j →
      Disjoint (finiteOddChord_phaseFiber hn ru rv hne hcross false i)
        (finiteOddChord_phaseFiber hn ru rv hne hcross false j) := by
  classical
  let q := finiteOddChord_splitPhysicalPoint hn ru rv hne hcross
  have hmono := finiteOddChord_splitPhysicalPoint_monotone hn ru rv hne hcross
  have hforward (i j : Fin n) (hij : i < j) :
      Disjoint (finiteOddChord_phaseFiber hn ru rv hne hcross false i)
        (finiteOddChord_phaseFiber hn ru rv hne hcross false j) := by
    let s := finiteOddChord_phaseStart n false i
    let t := finiteOddChord_phaseStart n false j
    have hsi : s.val = 2 * i.val := rfl
    have htj : t.val = 2 * j.val := rfl
    have hk : 2 * i.val + 2 < 2 * n := by
      have hj := j.isLt
      have hij' : i.val < j.val := hij
      omega
    let a : Fin (2 * n) := ⟨2 * i.val + 1, by omega⟩
    let b : Fin (2 * n) := ⟨2 * i.val + 2, hk⟩
    have ha : s + 1 = a := by
      apply Fin.ext
      simp only [Fin.val_add, Fin.val_one']
      have h1 : 1 % (2 * n) = 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1]
      change ((2 * i.val + 0 + 1) % (2 * n)) = 2 * i.val + 1
      rw [Nat.mod_eq_of_lt (by have hi := i.isLt; omega)]
    have ht : t + 1 =
        (⟨2 * j.val + 1, by have hj := j.isLt; omega⟩ : Fin (2 * n)) := by
      apply Fin.ext
      simp only [Fin.val_add, Fin.val_one']
      have h1 : 1 % (2 * n) = 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1]
      change ((2 * j.val + 0 + 1) % (2 * n)) = 2 * j.val + 1
      rw [Nat.mod_eq_of_lt (by have hj := j.isLt; omega)]
    have hab : a < b := by
      change 2 * i.val + 1 < 2 * i.val + 2
      omega
    have hadj :
        finRotate n (finiteOddChord_splitWord hn ru rv hne hcross a) =
          finiteOddChord_splitWord hn ru rv hne hcross b ∨
        finRotate n (finiteOddChord_splitWord hn ru rv hne hcross b) =
          finiteOddChord_splitWord hn ru rv hne hcross a := hcuts i.val hk
    have hsep : q a < q b :=
      finiteOddChord_splitPhysicalPoint_lt_of_crossing_labels
        hn ru rv hne hcross a b hab hadj
    have hsa : q s ≤ q a := hmono (by
      change s.val ≤ 2 * i.val + 1
      omega)
    have hbt : q b ≤ q t := hmono (by
      change 2 * i.val + 2 ≤ t.val
      have hij' : i.val < j.val := hij
      omega)
    apply Set.disjoint_left.mpr
    intro x hx hy
    change x = q s ∨ x = q (s + 1) at hx
    change x = q t ∨ x = q (t + 1) at hy
    have hxle : x ≤ q a := by
      rcases hx with hx | hx
      · rw [hx]; exact hsa
      · rw [hx, ha]
    have hyge : q b ≤ x := by
      rcases hy with hy | hy
      · rw [hy]; exact hbt
      · rw [hy, ht]
        apply hmono
        change 2 * i.val + 2 ≤ 2 * j.val + 1
        have hij' : i.val < j.val := hij
        omega
    exact (not_lt_of_ge (le_trans hyge hxle)) hsep
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hforward i j hlt
  · exact (hforward j i hgt).symm

end GraphFormalization.CycleBridge.Cycle

/-!
## From the mate recurrence to square-cycle edges

The construction uses the normal-form recurrence and disjointness of the physical
cells.
-/
namespace GraphFormalization.CycleBridge.Cycle
open _root_.SimpleGraph GraphFormalization.TopologicalMinor


/-- A forward step in the chord index advances the split two-port cells
by exactly two positions, including the wraparound edge. -/
theorem finiteOddChord_phaseStart_step_one
    (n : ℕ) [NeZero n] (hn : 7 ≤ n) (phase : Bool)
    (i j : Fin n)
    (hij : i.val + 1 = j.val ∨ j.val + n = i.val + 1) :
    finiteOddChord_phaseStart n phase i + (2 : Fin (2 * n)) =
      finiteOddChord_phaseStart n phase j := by
  let shift : ℕ := if phase then 1 else 0
  have hshift : shift ≤ 1 := by
    cases phase <;> simp [shift]
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  have htwo : ((2 : Fin (2 * n))).val = 2 := by
    change 2 % (2 * n) = 2
    exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_add, htwo]
  change (2 * i.val + shift + 2) % (2 * n) =
    2 * j.val + shift
  rcases hij with h | h
  · have hlt : 2 * i.val + shift + 2 < 2 * n := by omega
    rw [Nat.mod_eq_of_lt hlt]
    omega
  · have heq : 2 * i.val + shift + 2 =
        2 * n + (2 * j.val + shift) := by omega
    have hlt : 2 * j.val + shift < 2 * n := by omega
    rw [heq, Nat.add_mod]
    simp [Nat.mod_eq_of_lt hlt]



/-- The forward two-step neighbour is four positions later in either
phase, with the same modular interpretation as the split matching. -/
theorem finiteOddChord_phaseStart_step_two
    (n : ℕ) [NeZero n] (hn : 7 ≤ n) (phase : Bool)
    (i j : Fin n)
    (hij : i.val + 2 = j.val ∨ j.val + n = i.val + 2) :
    finiteOddChord_phaseStart n phase i + (4 : Fin (2 * n)) =
      finiteOddChord_phaseStart n phase j := by
  let shift : ℕ := if phase then 1 else 0
  have hshift : shift ≤ 1 := by
    cases phase <;> simp [shift]
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  have hfour : ((4 : Fin (2 * n))).val = 4 := by
    change 4 % (2 * n) = 4
    exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_add, hfour]
  change (2 * i.val + shift + 4) % (2 * n) =
    2 * j.val + shift
  rcases hij with h | h
  · have hlt : 2 * i.val + shift + 4 < 2 * n := by omega
    rw [Nat.mod_eq_of_lt hlt]
    omega
  · have heq : 2 * i.val + shift + 4 =
        2 * n + (2 * j.val + shift) := by omega
    have hlt : 2 * j.val + shift < 2 * n := by omega
    rw [heq, Nat.add_mod]
    simp only [Nat.mod_self, zero_add, Nat.mod_mod]
    exact Nat.mod_eq_of_lt hlt





/-- The end port of a cell and the start port of its successor really
are two consecutive positions in the split cyclic word. -/
theorem finiteOddChord_phase_boundary_ports
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    (phase : Bool) (i j : Fin n)
    (hij : i.val + 1 = j.val ∨ j.val + n = i.val + 1) :
    ∃ a : Fin (2 * n),
      finiteOddChord_splitPhysicalPoint hn ru rv hne hcross a ∈
        finiteOddChord_phaseFiber hn ru rv hne hcross phase i ∧
      finiteOddChord_splitPhysicalPoint hn ru rv hne hcross (a + 1) ∈
        finiteOddChord_phaseFiber hn ru rv hne hcross phase j := by
  let q := finiteOddChord_splitPhysicalPoint hn ru rv hne hcross
  let s := finiteOddChord_phaseStart n phase i
  let t := finiteOddChord_phaseStart n phase j
  let a := s + 1
  have hstep : s + (2 : Fin (2 * n)) = t :=
    finiteOddChord_phaseStart_step_one n hn phase i j hij
  have h11 : (1 : Fin (2 * n)) + 1 = 2 := by
    apply Fin.ext
    have h1 : (1 : Fin (2 * n)).val = 1 := by
      change 1 % (2 * n) = 1
      exact Nat.mod_eq_of_lt (by omega)
    have h2 : (2 : Fin (2 * n)).val = 2 := by
      change 2 % (2 * n) = 2
      exact Nat.mod_eq_of_lt (by omega)
    simp only [Fin.val_add, h1, h2]
    have hlt : 2 < 2 * n := by omega
    simpa only [Nat.reduceAdd] using (Nat.mod_eq_of_lt hlt)
  have hat : a + 1 = t := by
    calc
      a + 1 = (s + 1) + 1 := rfl
      _ = s + (1 + 1 : Fin (2 * n)) := add_assoc s 1 1
      _ = s + 2 := congrArg (fun x : Fin (2 * n) => s + x) h11
      _ = t := hstep
  refine ⟨a, ?_, ?_⟩
  · change q a ∈ ({q s, q (s + 1)} : Set (Fin m))
    simp [a]
  · rw [hat]
    change q t ∈ ({q t, q (t + 1)} : Set (Fin m))
    simp



/-- A boundary step between disjoint physical cells is an actual edge,
not an edge lost by contracting two equal boundary positions. -/
theorem finiteOddChord_phase_boundary_edge
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (hm : 2 ≤ m) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    (hcover : ∀ t : Fin m, ∃ i : Fin n, t = ru i ∨ t = rv i)
    (phase : Bool)
    (hdisj : ∀ i j, i ≠ j →
      Disjoint (finiteOddChord_phaseFiber hn ru rv hne hcross phase i)
        (finiteOddChord_phaseFiber hn ru rv hne hcross phase j))
    (i j : Fin n) (hij : i ≠ j)
    (hstep : i.val + 1 = j.val ∨ j.val + n = i.val + 1) :
    ∃ x ∈ finiteOddChord_phaseFiber hn ru rv hne hcross phase i,
      ∃ y ∈ finiteOddChord_phaseFiber hn ru rv hne hcross phase j,
        (finiteOverlapChordGraph ru rv).Adj x y := by
  let q := finiteOddChord_splitPhysicalPoint hn ru rv hne hcross
  obtain ⟨a, ha, hb⟩ :=
    finiteOddChord_phase_boundary_ports hn ru rv hne hcross phase i j hstep
  have hp : q a = q (a + 1) ∨
      (finiteOverlapChordGraph ru rv).Adj (q a) (q (a + 1)) :=
    finiteOddChord_splitPhysicalPoint_next_adj_or_eq
      hn hm ru rv hne hcross hcover a
  rcases hp with he | he
  · have hb' : q a ∈
        finiteOddChord_phaseFiber hn ru rv hne hcross phase j := by
      rw [he]
      exact hb
    exact ((Set.disjoint_left.mp (hdisj i j hij)) ha hb').elim
  · exact ⟨q a, ha, q (a + 1), hb, he⟩

/-- A single global recurrence for the matching gives every forward
two-step edge of the square cycle in the original compressed graph. -/
theorem finiteOddChord_phase_twoStep_edge_of_mate_recurrence
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    (phase : Bool)
    (hmatch : ∀ i : Fin n,
      finiteOddChord_splitMate hn ru rv hne hcross
          (finiteOddChord_phaseStart n phase i + 1) =
        finiteOddChord_phaseStart n phase i + (4 : Fin (2 * n)))
    (i j : Fin n)
    (hstep : i.val + 2 = j.val ∨ j.val + n = i.val + 2) :
    ∃ x ∈ finiteOddChord_phaseFiber hn ru rv hne hcross phase i,
      ∃ y ∈ finiteOddChord_phaseFiber hn ru rv hne hcross phase j,
        (finiteOverlapChordGraph ru rv).Adj x y := by
  let q := finiteOddChord_splitPhysicalPoint hn ru rv hne hcross
  let s := finiteOddChord_phaseStart n phase i
  let t := finiteOddChord_phaseStart n phase j
  have hmate :
      finiteOddChord_splitMate hn ru rv hne hcross (s + 1) = t := by
    calc
      finiteOddChord_splitMate hn ru rv hne hcross (s + 1) =
          s + (4 : Fin (2 * n)) := hmatch i
      _ = t := finiteOddChord_phaseStart_step_two n hn phase i j hstep
  have ha : q (s + 1) ∈
      finiteOddChord_phaseFiber hn ru rv hne hcross phase i := by
    change q (s + 1) ∈ ({q s, q (s + 1)} : Set (Fin m))
    simp
  have hb : q t ∈
      finiteOddChord_phaseFiber hn ru rv hne hcross phase j := by
    change q t ∈ ({q t, q (t + 1)} : Set (Fin m))
    simp
  refine ⟨q (s + 1), ha, q t, hb, ?_⟩
  rw [← hmate]
  exact finiteOddChord_splitPhysicalPoint_mate_adj
    hn ru rv hne hcross (s + 1)

/-- Once the physical cells are disjoint and their split matching has the
standard two-step recurrence, the original graph contains a K3,3
subdivision. All required walks and edge witnesses are built here. -/
theorem finiteOddChord_phase_hasTopologicalMinor_K33_of_mate_recurrence
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (hodd : n % 2 = 1) (hm : 2 ≤ m)
    (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    (hcover : ∀ t : Fin m, ∃ i : Fin n, t = ru i ∨ t = rv i)
    (phase : Bool)
    (hdisj : ∀ i j, i ≠ j →
      Disjoint (finiteOddChord_phaseFiber hn ru rv hne hcross phase i)
        (finiteOddChord_phaseFiber hn ru rv hne hcross phase j))
    (hmatch : ∀ i : Fin n,
      finiteOddChord_splitMate hn ru rv hne hcross
          (finiteOddChord_phaseStart n phase i + 1) =
        finiteOddChord_phaseStart n phase i + (4 : Fin (2 * n))) :
    HasTopologicalMinor (finiteOverlapChordGraph ru rv) K33 := by
  let F := finiteOddChord_phaseFiber hn ru rv hne hcross phase
  have hconn : ∀ i ⦃x y⦄, x ∈ F i → y ∈ F i →
      ∃ p : (finiteOverlapChordGraph ru rv).Walk x y,
        ∀ z ∈ p.support, z ∈ F i :=
    finiteOddChord_phaseFiber_connected
      hn hm ru rv hne hcross hcover phase
  have hfirst (i j : Fin n) (hij : i ≠ j)
      (h : i.val + 1 = j.val ∨ j.val + n = i.val + 1) :
      ∃ x ∈ F i, ∃ y ∈ F j,
        (finiteOverlapChordGraph ru rv).Adj x y :=
    finiteOddChord_phase_boundary_edge
      hn hm ru rv hne hcross hcover phase hdisj i j hij h
  have hsecond (i j : Fin n)
      (h : i.val + 2 = j.val ∨ j.val + n = i.val + 2) :
      ∃ x ∈ F i, ∃ y ∈ F j,
        (finiteOverlapChordGraph ru rv).Adj x y :=
    finiteOddChord_phase_twoStep_edge_of_mate_recurrence
      hn ru rv hne hcross phase hmatch i j h
  have hedge : ∀ {i j}, (cycleSquareGraph n).Adj i j →
      ∃ x ∈ F i, ∃ y ∈ F j,
        (finiteOverlapChordGraph ru rv).Adj x y := by
    intro i j hij
    rcases hij.2 with h | h | h | h | h | h | h | h
    · exact hfirst i j hij.1 (Or.inl h)
    · exact hsecond i j (Or.inl h)
    · obtain ⟨x, hx, y, hy, hxy⟩ := hfirst j i hij.1.symm (Or.inl h)
      exact ⟨y, hy, x, hx, hxy.symm⟩
    · obtain ⟨x, hx, y, hy, hxy⟩ := hsecond j i (Or.inl h)
      exact ⟨y, hy, x, hx, hxy.symm⟩
    · obtain ⟨x, hx, y, hy, hxy⟩ := hfirst j i hij.1.symm (Or.inr h)
      exact ⟨y, hy, x, hx, hxy.symm⟩
    · obtain ⟨x, hx, y, hy, hxy⟩ := hsecond j i (Or.inr h)
      exact ⟨y, hy, x, hx, hxy.symm⟩
    · exact hfirst i j hij.1 (Or.inr h)
    · exact hsecond i j (Or.inr h)
  exact overlapChordGraph_K33_of_square_fibers
    hn hodd ru rv F hdisj hconn hedge


/-- The alternating cuts and the mate recurrence give a K₃,₃ subdivision in the
original graph for the even phase. -/
theorem finiteOddChord_evenPhase_hasTopologicalMinor_K33_of_cuts_and_mate
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (hodd : n % 2 = 1) (hm : 2 ≤ m)
    (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    (hcover : ∀ t : Fin m, ∃ i : Fin n, t = ru i ∨ t = rv i)
    (hcuts : ∀ (k : ℕ) (hk : 2 * k + 2 < 2 * n),
      finRotate n
          (finiteOddChord_splitWord hn ru rv hne hcross
            ⟨2 * k + 1, by omega⟩) =
        finiteOddChord_splitWord hn ru rv hne hcross ⟨2 * k + 2, hk⟩ ∨
      finRotate n
          (finiteOddChord_splitWord hn ru rv hne hcross
            ⟨2 * k + 2, hk⟩) =
        finiteOddChord_splitWord hn ru rv hne hcross
          ⟨2 * k + 1, by omega⟩)
    (hmatch : ∀ i : Fin n,
      finiteOddChord_splitMate hn ru rv hne hcross
          (finiteOddChord_phaseStart n false i + 1) =
        finiteOddChord_phaseStart n false i + (4 : Fin (2 * n))) :
    HasTopologicalMinor (finiteOverlapChordGraph ru rv) K33 := by
  have hdisj :=
    finiteOddChord_evenPhaseFiber_disjoint_of_odd_crossing_cuts
      hn ru rv hne hcross hcuts
  exact finiteOddChord_phase_hasTopologicalMinor_K33_of_mate_recurrence
    hn hodd hm ru rv hne hcross hcover false hdisj hmatch

end GraphFormalization.CycleBridge.Cycle

/-! Eliminate the independent crossing-cut hypothesis from the even phase. -/
namespace GraphFormalization.CycleBridge.Cycle

/-- A strict order criterion for interleaving two pairs of endpoints. -/
theorem finiteEndpointCross_order_iff {α : Type*} [LinearOrder α]
    (a b c d : α) :
    finiteEndpointCross a b c d ↔
      (min a b < min c d ∧ min c d < max a b ∧ max a b < max c d) ∨
      (min c d < min a b ∧ min a b < max c d ∧ max c d < max a b) := Iff.rfl

section
variable {n m : ℕ} [NeZero n] [NeZero m]
variable (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
variable (hne : ∀ i, ru i ≠ rv i)
variable (hcross : ∀ i j, i ≠ j →
  (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
    finRotate n i = j ∨ finRotate n j = i))

/-- The slot matching is an involution, not merely a permutation. -/
theorem finiteOddChord_splitMate_involutive :
    Function.Involutive (finiteOddChord_splitMate hn ru rv hne hcross) := by
  intro t
  exact (finiteOddChord_splitMate hn ru rv hne hcross).symm_apply_apply t

/-- Crossing of matched slots detects adjacency of their chord labels. -/
theorem finiteOddChord_splitMate_crossing_labels
    (s t : Fin (2 * n))
    (hc : finiteEndpointCross s
      (finiteOddChord_splitMate hn ru rv hne hcross s) t
      (finiteOddChord_splitMate hn ru rv hne hcross t)) :
    finRotate n (finiteOddChord_splitWord hn ru rv hne hcross s) =
        finiteOddChord_splitWord hn ru rv hne hcross t ∨
      finRotate n (finiteOddChord_splitWord hn ru rv hne hcross t) =
        finiteOddChord_splitWord hn ru rv hne hcross s := by
  let i := finiteOddChord_splitWord hn ru rv hne hcross s
  let j := finiteOddChord_splitWord hn ru rv hne hcross t
  have hs := finiteOddChord_splitWord_fiber hn ru rv hne hcross s
  have ht := finiteOddChord_splitWord_fiber hn ru rv hne hcross t
  change s = finiteOddChord_splitU hn ru rv hne hcross i ∨
    s = finiteOddChord_splitV hn ru rv hne hcross i at hs
  change t = finiteOddChord_splitU hn ru rv hne hcross j ∨
    t = finiteOddChord_splitV hn ru rv hne hcross j at ht
  have hc' : finiteEndpointCross
      (finiteOddChord_splitU hn ru rv hne hcross i)
      (finiteOddChord_splitV hn ru rv hne hcross i)
      (finiteOddChord_splitU hn ru rv hne hcross j)
      (finiteOddChord_splitV hn ru rv hne hcross j) := by
    rcases hs with hs | hs <;> rcases ht with ht | ht <;>
      simp only [hs, ht, finiteOddChord_splitMate_splitU,
        finiteOddChord_splitMate_splitV] at hc <;>
      simpa only [finiteEndpointCross_order_iff, min_comm, max_comm] using hc
  have hij : i ≠ j := by
    intro hij
    rw [hij] at hc'
    simp only [finiteEndpointCross_order_iff, lt_self_iff_false,
      false_and, false_or] at hc'
  exact (finiteOddChord_split_cross_iff_rotate hn ru rv hne hcross i j hij).mp hc'

/-- The forward mate recurrence forces every internal boundary of the
even phase to separate crossing chords. -/
theorem finiteOddChord_odd_crossing_cuts_of_even_mate
    (hmatch : ∀ i : Fin n,
      finiteOddChord_splitMate hn ru rv hne hcross
          (finiteOddChord_phaseStart n false i + 1) =
        finiteOddChord_phaseStart n false i + (4 : Fin (2 * n)))
    (k : ℕ) (hk : 2 * k + 2 < 2 * n) :
    finRotate n
        (finiteOddChord_splitWord hn ru rv hne hcross
          ⟨2 * k + 1, by omega⟩) =
      finiteOddChord_splitWord hn ru rv hne hcross ⟨2 * k + 2, hk⟩ ∨
    finRotate n
        (finiteOddChord_splitWord hn ru rv hne hcross ⟨2 * k + 2, hk⟩) =
      finiteOddChord_splitWord hn ru rv hne hcross
        ⟨2 * k + 1, by omega⟩ := by
  let M := finiteOddChord_splitMate hn ru rv hne hcross
  let a : Fin (2 * n) := ⟨2 * k + 1, by omega⟩
  let b : Fin (2 * n) := ⟨2 * k + 2, hk⟩
  have hrec (i : Fin n) :
      M ⟨2 * i.val + 1, by have hi := i.isLt; omega⟩ =
        ⟨(2 * i.val + 4) % (2 * n), Nat.mod_lt _ (by omega)⟩ := by
    have hs : finiteOddChord_phaseStart n false i + 1 =
        (⟨2 * i.val + 1, by have hi := i.isLt; omega⟩ : Fin (2 * n)) := by
      apply Fin.ext
      simp only [Fin.val_add, finiteOddChord_phaseStart, Bool.false_eq_true,
        ↓reduceIte, Nat.add_zero, Fin.val_one']
      have hi := i.isLt
      rw [Nat.mod_eq_of_lt (by omega : 1 < 2 * n),
        Nat.mod_eq_of_lt (by omega : 2 * i.val + 1 < 2 * n)]
    have ht : finiteOddChord_phaseStart n false i + (4 : Fin (2 * n)) =
        (⟨(2 * i.val + 4) % (2 * n), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n)) := by
      apply Fin.ext
      simp only [Fin.val_add, finiteOddChord_phaseStart, Bool.false_eq_true,
        ↓reduceIte, Nat.add_zero]
      change (2 * i.val + 4 % (2 * n)) % (2 * n) = _
      rw [Nat.mod_eq_of_lt (by omega : 4 < 2 * n)]
    exact hs ▸ ht ▸ hmatch i
  have ha : (M a).val = (2 * k + 4) % (2 * n) :=
    congrArg Fin.val (hrec ⟨k, by omega⟩)
  let p : Fin n := ⟨if k = 0 then n - 1 else k - 1, by split_ifs <;> omega⟩
  let d : Fin (2 * n) := ⟨2 * p.val + 1, by have hp := p.isLt; omega⟩
  have hdb : M d = b := by
    rw [show M d = _ from hrec p]
    apply Fin.ext
    change (2 * p.val + 4) % (2 * n) = 2 * k + 2
    dsimp only [p]
    split_ifs with hk0
    · subst k
      rw [show 2 * (n - 1) + 4 = 2 * n + 2 by omega,
        Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod,
        Nat.mod_eq_of_lt (by omega : 2 < 2 * n)]
    · rw [show 2 * (k - 1) + 4 = 2 * k + 2 by omega,
        Nat.mod_eq_of_lt hk]
  have hb : M b = d := by
    rw [← hdb]
    exact finiteOddChord_splitMate_involutive hn ru rv hne hcross d
  apply finiteOddChord_splitMate_crossing_labels hn ru rv hne hcross a b
  change finiteEndpointCross a (M a) b (M b)
  rw [hb]
  have hav : a.val = 2 * k + 1 := rfl
  have hbval : b.val = 2 * k + 2 := rfl
  have hdval : d.val = 2 * (if k = 0 then n - 1 else k - 1) + 1 := rfl
  have ha' : (M a).val = if k + 2 < n then 2 * k + 4 else 0 := by
    rw [ha]
    split_ifs with hkn
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [show 2 * k + 4 = 2 * n by omega, Nat.mod_self]
  by_cases hk0 : k = 0
  · have hkn : k + 2 < n := by omega
    simp only [if_pos hk0] at hdval
    simp only [if_pos hkn] at ha'
    have hab : a < b := by change a.val < b.val; omega
    have hbc : b < M a := by change b.val < (M a).val; omega
    have hcd : M a < d := by change (M a).val < d.val; omega
    rw [finiteEndpointCross_order_iff]
    rw [min_eq_left (hab.trans hbc).le, max_eq_right (hab.trans hbc).le,
      min_eq_left (hbc.trans hcd).le, max_eq_right (hbc.trans hcd).le]
    exact Or.inl ⟨hab, hbc, hcd⟩
  · simp only [if_neg hk0] at hdval
    by_cases hkn : k + 2 < n
    · simp only [if_pos hkn] at ha'
      have hda : d < a := by change d.val < a.val; omega
      have hab : a < b := by change a.val < b.val; omega
      have hbc : b < M a := by change b.val < (M a).val; omega
      rw [finiteEndpointCross_order_iff]
      rw [min_eq_left (hab.trans hbc).le, max_eq_right (hab.trans hbc).le,
        min_eq_right (hda.trans hab).le, max_eq_left (hda.trans hab).le]
      exact Or.inr ⟨hda, hab, hbc⟩
    · simp only [if_neg hkn] at ha'
      have hcd : M a < d := by change (M a).val < d.val; omega
      have hda : d < a := by change d.val < a.val; omega
      have hab : a < b := by change a.val < b.val; omega
      rw [finiteEndpointCross_order_iff]
      rw [min_eq_right (hcd.trans hda).le, max_eq_left (hcd.trans hda).le,
        min_eq_right (hda.trans hab).le, max_eq_left (hda.trans hab).le]
      exact Or.inl ⟨hcd, hda, hab⟩

/-- The even phase needs only its mate recurrence; crossing cuts and
physical disjointness follow from that recurrence. -/
theorem finiteOddChord_evenPhase_hasTopologicalMinor_K33_of_mate
    (hodd : n % 2 = 1)
    (hcover : ∀ t : Fin m, ∃ i : Fin n, t = ru i ∨ t = rv i)
    (hmatch : ∀ i : Fin n,
      finiteOddChord_splitMate hn ru rv hne hcross
          (finiteOddChord_phaseStart n false i + 1) =
        finiteOddChord_phaseStart n false i + (4 : Fin (2 * n))) :
    GraphFormalization.TopologicalMinor.HasTopologicalMinor
      (finiteOverlapChordGraph ru rv) GraphFormalization.K33 := by
  have hm : 2 ≤ m := by
    have hfour := finiteOddChord_boundary_card_ge_four hn ru rv hcross
    omega
  exact finiteOddChord_evenPhase_hasTopologicalMinor_K33_of_cuts_and_mate
    hn hodd hm ru rv hne hcross hcover
    (finiteOddChord_odd_crossing_cuts_of_even_mate hn ru rv hne hcross hmatch)
    hmatch

end
end GraphFormalization.CycleBridge.Cycle

/-! The two crossing neighbours force two distinct endpoints strictly
between the ends of each split chord. No phase normal form is assumed. -/
namespace GraphFormalization.CycleBridge.Cycle

/-- A chord strictly crossing the pair `(a,b)` has one endpoint strictly
inside its linearly ordered endpoints. -/
theorem finiteEndpointCross_has_inside {k : ℕ}
    (a b c d : Fin k) (hc : finiteEndpointCross a b c d) :
    (min a b < c ∧ c < max a b) ∨
      (min a b < d ∧ d < max a b) := by
  have h := (finiteEndpointCross_order_iff a b c d).mp hc
  rcases le_total c d with hcd | hdc
  · rw [min_eq_left hcd, max_eq_right hcd] at h
    rcases h with h | h
    · exact Or.inl ⟨h.1, h.2.1⟩
    · exact Or.inr ⟨h.2.1, h.2.2⟩
  · rw [min_eq_right hdc, max_eq_left hdc] at h
    rcases h with h | h
    · exact Or.inr ⟨h.1, h.2.1⟩
    · exact Or.inl ⟨h.2.1, h.2.2⟩

/-- The predecessor and successor of a chord give two distinct split endpoints
between its endpoints. -/
theorem finiteOddChord_split_two_inside
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    (i : Fin n) :
    let U := finiteOddChord_splitU hn ru rv hne hcross
    let V := finiteOddChord_splitV hn ru rv hne hcross
    ∃ x y : Fin (2 * n), x ≠ y ∧
      min (U i) (V i) < x ∧ x < max (U i) (V i) ∧
      min (U i) (V i) < y ∧ y < max (U i) (V i) := by
  classical
  dsimp only
  let U := finiteOddChord_splitU hn ru rv hne hcross
  let V := finiteOddChord_splitV hn ru rv hne hcross
  let w := finiteOddChord_splitWord hn ru rv hne hcross
  let p := finRotate n i
  let r := (finRotate n).symm i
  have hnear := finRotate_two_neighbours (by omega : 4 ≤ n) i
  have hip : i ≠ p := hnear.1.symm
  have hir : i ≠ r := hnear.2.1.symm
  have hpr : p ≠ r := hnear.2.2
  have hcp : finiteEndpointCross (U i) (V i) (U p) (V p) :=
    (finiteOddChord_split_cross_iff_rotate
      hn ru rv hne hcross i p hip).2 (Or.inl rfl)
  have hcr : finiteEndpointCross (U i) (V i) (U r) (V r) :=
    (finiteOddChord_split_cross_iff_rotate
      hn ru rv hne hcross i r hir).2
      (Or.inr ((finRotate n).apply_symm_apply i))
  obtain ⟨x, hx, hxl, hxu⟩ :
      ∃ x : Fin (2 * n), (x = U p ∨ x = V p) ∧
        min (U i) (V i) < x ∧ x < max (U i) (V i) := by
    rcases finiteEndpointCross_has_inside _ _ _ _ hcp with h | h
    · exact ⟨U p, Or.inl rfl, h.1, h.2⟩
    · exact ⟨V p, Or.inr rfl, h.1, h.2⟩
  obtain ⟨y, hy, hyl, hyu⟩ :
      ∃ y : Fin (2 * n), (y = U r ∨ y = V r) ∧
        min (U i) (V i) < y ∧ y < max (U i) (V i) := by
    rcases finiteEndpointCross_has_inside _ _ _ _ hcr with h | h
    · exact ⟨U r, Or.inl rfl, h.1, h.2⟩
    · exact ⟨V r, Or.inr rfl, h.1, h.2⟩
  have hwx : w x = p := by
    rcases hx with h | h
    · rw [h]; exact finiteOddChord_splitWord_splitU hn ru rv hne hcross p
    · rw [h]; exact finiteOddChord_splitWord_splitV hn ru rv hne hcross p
  have hwy : w y = r := by
    rcases hy with h | h
    · rw [h]; exact finiteOddChord_splitWord_splitU hn ru rv hne hcross r
    · rw [h]; exact finiteOddChord_splitWord_splitV hn ru rv hne hcross r
  have hxy : x ≠ y := by
    intro h
    apply hpr
    calc
      p = w x := hwx.symm
      _ = w y := congrArg w h
      _ = r := hwy
  exact ⟨x, y, hxy, hxl, hxu, hyl, hyu⟩

/-- No chord of the fully split diagram has its endpoints less than
three slots apart in the linear ordering. -/
theorem finiteOddChord_splitChord_gap_three
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    (i : Fin n) :
    let U := finiteOddChord_splitU hn ru rv hne hcross
    let V := finiteOddChord_splitV hn ru rv hne hcross
    (min (U i) (V i)).val + 3 ≤ (max (U i) (V i)).val := by
  dsimp only
  obtain ⟨x, y, hxy, hxl, hxu, hyl, hyu⟩ :=
    finiteOddChord_split_two_inside hn ru rv hne hcross i
  have hxyval : x.val ≠ y.val := by
    intro h
    exact hxy (Fin.ext h)
  have hx1 : (min (finiteOddChord_splitU hn ru rv hne hcross i)
    (finiteOddChord_splitV hn ru rv hne hcross i)).val < x.val := hxl
  have hx2 : x.val < (max (finiteOddChord_splitU hn ru rv hne hcross i)
    (finiteOddChord_splitV hn ru rv hne hcross i)).val := hxu
  have hy1 : (min (finiteOddChord_splitU hn ru rv hne hcross i)
    (finiteOddChord_splitV hn ru rv hne hcross i)).val < y.val := hyl
  have hy2 : y.val < (max (finiteOddChord_splitU hn ru rv hne hcross i)
    (finiteOddChord_splitV hn ru rv hne hcross i)).val := hyu
  omega

/-- A uniform phase-free lower bound for the distance between a slot
and its matching partner. It is the first half of the desired exact
circular distance-three classification. -/
theorem finiteOddChord_splitMate_gap_three
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    (t : Fin (2 * n)) :
    t.val + 3 ≤
        (finiteOddChord_splitMate hn ru rv hne hcross t).val ∨
      (finiteOddChord_splitMate hn ru rv hne hcross t).val + 3 ≤ t.val := by
  let U := finiteOddChord_splitU hn ru rv hne hcross
  let V := finiteOddChord_splitV hn ru rv hne hcross
  let M := finiteOddChord_splitMate hn ru rv hne hcross
  let w := finiteOddChord_splitWord hn ru rv hne hcross
  have hg := finiteOddChord_splitChord_gap_three hn ru rv hne hcross (w t)
  change (min (U (w t)) (V (w t))).val + 3 ≤
    (max (U (w t)) (V (w t))).val at hg
  rcases finiteOddChord_splitWord_fiber hn ru rv hne hcross t with ht | ht
  · have hm : M t = V (w t) :=
      (congrArg M ht).trans
        (finiteOddChord_splitMate_splitU hn ru rv hne hcross (w t))
    rcases le_total (U (w t)) (V (w t)) with huv | hvu
    · rw [min_eq_left huv, max_eq_right huv] at hg
      left
      calc
        t.val + 3 = (U (w t)).val + 3 := congrArg (fun z : Fin (2 * n) => z.val + 3) ht
        _ ≤ (V (w t)).val := hg
        _ = (M t).val := (congrArg Fin.val hm).symm
    · rw [min_eq_right hvu, max_eq_left hvu] at hg
      right
      calc
        (M t).val + 3 = (V (w t)).val + 3 := congrArg (fun z : Fin (2 * n) => z.val + 3) hm
        _ ≤ (U (w t)).val := hg
        _ = t.val := (congrArg Fin.val ht).symm
  · have hm : M t = U (w t) :=
      (congrArg M ht).trans
        (finiteOddChord_splitMate_splitV hn ru rv hne hcross (w t))
    rcases le_total (U (w t)) (V (w t)) with huv | hvu
    · rw [min_eq_left huv, max_eq_right huv] at hg
      right
      calc
        (M t).val + 3 = (U (w t)).val + 3 := congrArg (fun z : Fin (2 * n) => z.val + 3) hm
        _ ≤ (V (w t)).val := hg
        _ = t.val := (congrArg Fin.val ht).symm
    · rw [min_eq_right hvu, max_eq_left hvu] at hg
      left
      calc
        t.val + 3 = (V (w t)).val + 3 := congrArg (fun z : Fin (2 * n) => z.val + 3) ht
        _ ≤ (U (w t)).val := hg
        _ = (M t).val := (congrArg Fin.val hm).symm


/-- Strictly crossed chords also have an endpoint outside the closed
linear interval of the first chord. -/
theorem finiteEndpointCross_has_outside {k : ℕ}
    (a b c d : Fin k) (hc : finiteEndpointCross a b c d) :
    (c < min a b ∨ max a b < c) ∨
      (d < min a b ∨ max a b < d) := by
  have h := (finiteEndpointCross_order_iff a b c d).mp hc
  rcases le_total c d with hcd | hdc
  · rw [min_eq_left hcd, max_eq_right hcd] at h
    rcases h with h | h
    · exact Or.inr (Or.inr h.2.2)
    · exact Or.inl (Or.inl h.1)
  · rw [min_eq_right hdc, max_eq_left hdc] at h
    rcases h with h | h
    · exact Or.inl (Or.inr h.2.2)
    · exact Or.inr (Or.inl h.1)

/-- Each of the two distinct crossing neighbour chords contributes an
endpoint outside the closed linear interval of a split chord. -/
theorem finiteOddChord_split_two_outside
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    (i : Fin n) :
    let U := finiteOddChord_splitU hn ru rv hne hcross
    let V := finiteOddChord_splitV hn ru rv hne hcross
    ∃ x y : Fin (2 * n), x ≠ y ∧
      (x < min (U i) (V i) ∨ max (U i) (V i) < x) ∧
      (y < min (U i) (V i) ∨ max (U i) (V i) < y) := by
  classical
  dsimp only
  let U := finiteOddChord_splitU hn ru rv hne hcross
  let V := finiteOddChord_splitV hn ru rv hne hcross
  let w := finiteOddChord_splitWord hn ru rv hne hcross
  let p := finRotate n i
  let r := (finRotate n).symm i
  have hnear := finRotate_two_neighbours (by omega : 4 ≤ n) i
  have hip : i ≠ p := hnear.1.symm
  have hir : i ≠ r := hnear.2.1.symm
  have hpr : p ≠ r := hnear.2.2
  have hcp : finiteEndpointCross (U i) (V i) (U p) (V p) :=
    (finiteOddChord_split_cross_iff_rotate
      hn ru rv hne hcross i p hip).2 (Or.inl rfl)
  have hcr : finiteEndpointCross (U i) (V i) (U r) (V r) :=
    (finiteOddChord_split_cross_iff_rotate
      hn ru rv hne hcross i r hir).2
      (Or.inr ((finRotate n).apply_symm_apply i))
  obtain ⟨x, hx, hxo⟩ :
      ∃ x : Fin (2 * n), (x = U p ∨ x = V p) ∧
        (x < min (U i) (V i) ∨ max (U i) (V i) < x) := by
    rcases finiteEndpointCross_has_outside _ _ _ _ hcp with h | h
    · exact ⟨U p, Or.inl rfl, h⟩
    · exact ⟨V p, Or.inr rfl, h⟩
  obtain ⟨y, hy, hyo⟩ :
      ∃ y : Fin (2 * n), (y = U r ∨ y = V r) ∧
        (y < min (U i) (V i) ∨ max (U i) (V i) < y) := by
    rcases finiteEndpointCross_has_outside _ _ _ _ hcr with h | h
    · exact ⟨U r, Or.inl rfl, h⟩
    · exact ⟨V r, Or.inr rfl, h⟩
  have hwx : w x = p := by
    rcases hx with h | h
    · rw [h]; exact finiteOddChord_splitWord_splitU hn ru rv hne hcross p
    · rw [h]; exact finiteOddChord_splitWord_splitV hn ru rv hne hcross p
  have hwy : w y = r := by
    rcases hy with h | h
    · rw [h]; exact finiteOddChord_splitWord_splitU hn ru rv hne hcross r
    · rw [h]; exact finiteOddChord_splitWord_splitV hn ru rv hne hcross r
  have hxy : x ≠ y := by
    intro h
    apply hpr
    calc
      p = w x := hwx.symm
      _ = w y := congrArg w h
      _ = r := hwy
  exact ⟨x, y, hxy, hxo, hyo⟩

/-- The complementary cyclic gap also has at least three steps. In
particular, a matched pair cannot be adjacent even across the cut. -/
theorem finiteOddChord_splitChord_cyclic_gap_three
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    (i : Fin n) :
    let U := finiteOddChord_splitU hn ru rv hne hcross
    let V := finiteOddChord_splitV hn ru rv hne hcross
    (max (U i) (V i)).val + 3 ≤
      2 * n + (min (U i) (V i)).val := by
  dsimp only
  obtain ⟨x, y, hxy, hxo, hyo⟩ :=
    finiteOddChord_split_two_outside hn ru rv hne hcross i
  have hxyval : x.val ≠ y.val := by
    intro h
    exact hxy (Fin.ext h)
  have hxub := x.isLt
  have hyub := y.isLt
  have hl := (min (finiteOddChord_splitU hn ru rv hne hcross i)
    (finiteOddChord_splitV hn ru rv hne hcross i)).isLt
  have hu := (max (finiteOddChord_splitU hn ru rv hne hcross i)
    (finiteOddChord_splitV hn ru rv hne hcross i)).isLt
  rcases hxo with hx | hx <;> rcases hyo with hy | hy
  · have hx' : x.val < (min (finiteOddChord_splitU hn ru rv hne hcross i)
      (finiteOddChord_splitV hn ru rv hne hcross i)).val := hx
    have hy' : y.val < (min (finiteOddChord_splitU hn ru rv hne hcross i)
      (finiteOddChord_splitV hn ru rv hne hcross i)).val := hy
    omega
  · have hx' : x.val < (min (finiteOddChord_splitU hn ru rv hne hcross i)
      (finiteOddChord_splitV hn ru rv hne hcross i)).val := hx
    have hy' : (max (finiteOddChord_splitU hn ru rv hne hcross i)
      (finiteOddChord_splitV hn ru rv hne hcross i)).val < y.val := hy
    omega
  · have hx' : (max (finiteOddChord_splitU hn ru rv hne hcross i)
      (finiteOddChord_splitV hn ru rv hne hcross i)).val < x.val := hx
    have hy' : y.val < (min (finiteOddChord_splitU hn ru rv hne hcross i)
      (finiteOddChord_splitV hn ru rv hne hcross i)).val := hy
    omega
  · have hx' : (max (finiteOddChord_splitU hn ru rv hne hcross i)
      (finiteOddChord_splitV hn ru rv hne hcross i)).val < x.val := hx
    have hy' : (max (finiteOddChord_splitU hn ru rv hne hcross i)
      (finiteOddChord_splitV hn ru rv hne hcross i)).val < y.val := hy
    omega

/-- Both arcs between the two occurrences contain at least two
slots belonging to their two different crossing neighbours. -/
theorem finiteOddChord_splitChord_both_gaps_three
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    (i : Fin n) :
    let U := finiteOddChord_splitU hn ru rv hne hcross
    let V := finiteOddChord_splitV hn ru rv hne hcross
    (min (U i) (V i)).val + 3 ≤ (max (U i) (V i)).val ∧
      (max (U i) (V i)).val + 3 ≤
        2 * n + (min (U i) (V i)).val := ⟨finiteOddChord_splitChord_gap_three hn ru rv hne hcross i,
    finiteOddChord_splitChord_cyclic_gap_three hn ru rv hne hcross i⟩

end GraphFormalization.CycleBridge.Cycle

/-!
The two sides of a chord are the interior and exterior arcs cut out by its
endpoints.
-/
namespace GraphFormalization.CycleBridge.Cycle

/-- A chord with one endpoint strictly inside an interval and the other
strictly outside crosses the chord defining the interval. -/
private theorem finiteEndpointCross_of_inside_outside
    {k : ℕ} (a b c d : Fin k)
    (hc : min a b < c ∧ c < max a b)
    (hd : d < min a b ∨ max a b < d) :
    finiteEndpointCross a b c d := by
  rw [finiteEndpointCross_order_iff]
  rcases hd with hd | hd
  · have hdc : d ≤ c := by omega
    rw [min_eq_right hdc, max_eq_left hdc]
    exact Or.inr ⟨hd, hc.1, hc.2⟩
  · have hcd : c ≤ d := by omega
    rw [min_eq_left hcd, max_eq_right hcd]
    exact Or.inl ⟨hc.1, hc.2, hd⟩

/-- In a fully separated chord diagram, a chord not crossing `(a,b)`
cannot have precisely one endpoint in the open interval `(a,b)`. -/
theorem finiteEndpointCross_inside_iff_of_not_cross
    {k : ℕ} (a b c d : Fin k)
    (hca : c ≠ a) (hcb : c ≠ b)
    (hda : d ≠ a) (hdb : d ≠ b)
    (hn : ¬ finiteEndpointCross a b c d) :
    (min a b < c ∧ c < max a b) ↔
      (min a b < d ∧ d < max a b) := by
  have hbound (x : Fin k) (hxa : x ≠ a) (hxb : x ≠ b) :
      x ≠ min a b ∧ x ≠ max a b := by
    rcases le_total a b with hab | hba
    · simpa only [min_eq_left hab, max_eq_right hab] using
        (show x ≠ a ∧ x ≠ b from ⟨hxa, hxb⟩)
    · simpa only [min_eq_right hba, max_eq_left hba] using
        (show x ≠ b ∧ x ≠ a from ⟨hxb, hxa⟩)
  have himp (x y : Fin k) (hya : y ≠ a) (hyb : y ≠ b)
      (hnxy : ¬ finiteEndpointCross a b x y)
      (hx : min a b < x ∧ x < max a b) :
      min a b < y ∧ y < max a b := by
    by_contra hy
    have hybnd := hbound y hya hyb
    have hminmax : min a b ≤ max a b := min_le_max
    have hout : y < min a b ∨ max a b < y := by omega
    exact hnxy (finiteEndpointCross_of_inside_outside a b x y hx hout)
  constructor
  · exact himp c d hda hdb hn
  · intro hd
    have hn' : ¬ finiteEndpointCross a b d c := by
      intro h
      exact hn ((endpointCross_swap_right a b d c).mp h)
    exact himp d c hca hcb hn' hd

/-- Applied to the split diagram: every chord other than the distinguished
chord and its two neighbours lies wholly inside or wholly outside the
open interval between the distinguished chord's endpoints. -/
theorem finiteOddChord_split_nonNeighbour_interval_side
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    (i j : Fin n) (hij : i ≠ j)
    (hfar : ¬ (finRotate n i = j ∨ finRotate n j = i)) :
    let U := finiteOddChord_splitU hn ru rv hne hcross
    let V := finiteOddChord_splitV hn ru rv hne hcross
    let A := min (U i) (V i)
    let B := max (U i) (V i)
    (A < U j ∧ U j < B ∧ A < V j ∧ V j < B) ∨
      ((U j < A ∨ B < U j) ∧ (V j < A ∨ B < V j)) := by
  dsimp only
  let U := finiteOddChord_splitU hn ru rv hne hcross
  let V := finiteOddChord_splitV hn ru rv hne hcross
  let A := min (U i) (V i)
  let B := max (U i) (V i)
  have hUinj := finiteOddChord_splitU_injective hn ru rv hne hcross
  have hVinj := finiteOddChord_splitV_injective hn ru rv hne hcross
  have hca : U j ≠ U i := by
    intro h; exact hij (hUinj h.symm)
  have hcb : U j ≠ V i :=
    finiteOddChord_splitU_ne_splitV hn ru rv hne hcross j i
  have hda : V j ≠ U i :=
    (finiteOddChord_splitU_ne_splitV hn ru rv hne hcross i j).symm
  have hdb : V j ≠ V i := by
    intro h; exact hij (hVinj h.symm)
  have hnocross : ¬ finiteEndpointCross (U i) (V i) (U j) (V j) := by
    intro h
    exact hfar ((finiteOddChord_split_cross_iff_rotate
      hn ru rv hne hcross i j hij).mp h)
  have hiff : (A < U j ∧ U j < B) ↔ (A < V j ∧ V j < B) :=
    finiteEndpointCross_inside_iff_of_not_cross
      (U i) (V i) (U j) (V j) hca hcb hda hdb hnocross
  by_cases hc : A < U j ∧ U j < B
  · exact Or.inl ⟨hc.1, hc.2, (hiff.mp hc).1, (hiff.mp hc).2⟩
  · have hd : ¬ (A < V j ∧ V j < B) := by
      intro h; exact hc (hiff.mpr h)
    have h1 : U j ≠ A ∧ U j ≠ B := by
      rcases le_total (U i) (V i) with hh | hh
      · simpa only [A, B, min_eq_left hh, max_eq_right hh] using
          (show U j ≠ U i ∧ U j ≠ V i from ⟨hca, hcb⟩)
      · simpa only [A, B, min_eq_right hh, max_eq_left hh] using
          (show U j ≠ V i ∧ U j ≠ U i from ⟨hcb, hca⟩)
    have h2 : V j ≠ A ∧ V j ≠ B := by
      rcases le_total (U i) (V i) with hh | hh
      · simpa only [A, B, min_eq_left hh, max_eq_right hh] using
          (show V j ≠ U i ∧ V j ≠ V i from ⟨hda, hdb⟩)
      · simpa only [A, B, min_eq_right hh, max_eq_left hh] using
          (show V j ≠ V i ∧ V j ≠ U i from ⟨hdb, hda⟩)
    have hAB : A ≤ B := min_le_max
    right
    change (U j < A ∨ B < U j) ∧ (V j < A ∨ B < V j)
    constructor <;> omega

/-- Two chords whose endpoints lie on opposite circular arcs of a fixed
chord cannot cross each other.  The external arc may straddle the linear
cut: its two endpoints need not lie on the same *linear* side. -/
theorem finiteEndpointCross_not_cross_inside_outside
    {k : ℕ} (a b c d e f : Fin k)
    (hc : min a b < c ∧ c < max a b)
    (hd : min a b < d ∧ d < max a b)
    (he : e < min a b ∨ max a b < e)
    (hf : f < min a b ∨ max a b < f) :
    ¬ finiteEndpointCross c d e f := by
  intro hx
  rw [finiteEndpointCross_order_iff] at hx
  rcases le_total c d with hcd | hdc
  · rw [min_eq_left hcd, max_eq_right hcd] at hx
    rcases le_total e f with hef | hfe
    · rw [min_eq_left hef, max_eq_right hef] at hx
      rcases he with he | he <;> rcases hf with hf | hf <;>
        rcases hx with hx | hx <;> omega
    · rw [min_eq_right hfe, max_eq_left hfe] at hx
      rcases he with he | he <;> rcases hf with hf | hf <;>
        rcases hx with hx | hx <;> omega
  · rw [min_eq_right hdc, max_eq_left hdc] at hx
    rcases le_total e f with hef | hfe
    · rw [min_eq_left hef, max_eq_right hef] at hx
      rcases he with he | he <;> rcases hf with hf | hf <;>
        rcases hx with hx | hx <;> omega
    · rw [min_eq_right hfe, max_eq_left hfe] at hx
      rcases he with he | he <;> rcases hf with hf | hf <;>
        rcases hx with hx | hx <;> omega

/-- Consecutive crossing chords that both avoid the distinguished chord lie on the
same circular side of it. -/
theorem finiteOddChord_split_nonNeighbours_inside_iff_of_cross
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    (i j k : Fin n)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hfarj : ¬ (finRotate n i = j ∨ finRotate n j = i))
    (hfark : ¬ (finRotate n i = k ∨ finRotate n k = i))
    (hadj : finRotate n j = k ∨ finRotate n k = j) :
    let U := finiteOddChord_splitU hn ru rv hne hcross
    let V := finiteOddChord_splitV hn ru rv hne hcross
    let A := min (U i) (V i)
    let B := max (U i) (V i)
    (A < U j ∧ U j < B ∧ A < V j ∧ V j < B) ↔
      (A < U k ∧ U k < B ∧ A < V k ∧ V k < B) := by
  dsimp only
  let U := finiteOddChord_splitU hn ru rv hne hcross
  let V := finiteOddChord_splitV hn ru rv hne hcross
  let A := min (U i) (V i)
  let B := max (U i) (V i)
  have hj := finiteOddChord_split_nonNeighbour_interval_side
    hn ru rv hne hcross i j hij hfarj
  have hk := finiteOddChord_split_nonNeighbour_interval_side
    hn ru rv hne hcross i k hik hfark
  have hcrossjk : finiteEndpointCross (U j) (V j) (U k) (V k) :=
    (finiteOddChord_split_cross_iff_rotate
      hn ru rv hne hcross j k hjk).2 hadj
  have hcrosskj : finiteEndpointCross (U k) (V k) (U j) (V j) :=
    (finiteOddChord_split_cross_iff_rotate
      hn ru rv hne hcross k j hjk.symm).2
      (by
        rcases hadj with h | h
        · exact Or.inr h
        · exact Or.inl h)
  constructor
  · intro h
    rcases hk with hkin | hkout
    · exact hkin
    · exact (finiteEndpointCross_not_cross_inside_outside
        (U i) (V i) (U j) (V j) (U k) (V k)
        ⟨h.1, h.2.1⟩ ⟨h.2.2.1, h.2.2.2⟩
        hkout.1 hkout.2 hcrossjk).elim
  · intro h
    rcases hj with hjin | hjout
    · exact hjin
    · exact (finiteEndpointCross_not_cross_inside_outside
        (U i) (V i) (U k) (V k) (U j) (V j)
        ⟨h.1, h.2.1⟩ ⟨h.2.2.1, h.2.2.2⟩
        hjout.1 hjout.2 hcrosskj).elim

/-- For each chord, all its non-neighbors lie on the same side of the interval
between its two split occurrences. -/
theorem finiteOddChord_split_nonNeighbours_global_side
    {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
    (hne : ∀ i, ru i ≠ rv i)
    (hcross : ∀ i j, i ≠ j →
      (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
        finRotate n i = j ∨ finRotate n j = i))
    (i : Fin n) :
    let U := finiteOddChord_splitU hn ru rv hne hcross
    let V := finiteOddChord_splitV hn ru rv hne hcross
    let A := min (U i) (V i)
    let B := max (U i) (V i)
    (∀ j : Fin n,
      j ≠ i → j ≠ finRotate n i → j ≠ (finRotate n).symm i →
      A < U j ∧ U j < B ∧ A < V j ∧ V j < B) ∨
    (∀ j : Fin n,
      j ≠ i → j ≠ finRotate n i → j ≠ (finRotate n).symm i →
      (U j < A ∨ B < U j) ∧ (V j < A ∨ B < V j)) := by
  classical
  dsimp only
  let U := finiteOddChord_splitU hn ru rv hne hcross
  let V := finiteOddChord_splitV hn ru rv hne hcross
  let A := min (U i) (V i)
  let B := max (U i) (V i)
  let P (j : Fin n) : Prop :=
    A < U j ∧ U j < B ∧ A < V j ∧ V j < B
  have hpos : 0 < n := by omega
  let q : ℕ → Fin n := fun r =>
    i + ⟨r % n, Nat.mod_lt _ hpos⟩
  have hq0 : q 0 = i := by simp [q]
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
    rw [Nat.mod_eq_of_lt hr0, Nat.mod_eq_of_lt h1n,
      Nat.mod_eq_of_lt hr]
  have hqeq {r s : ℕ} (hr : r < n) (hs : s < n)
      (h : q r = q s) : r = s := by
    dsimp [q] at h
    have h' :
        (⟨r % n, Nat.mod_lt _ hpos⟩ : Fin n) =
          ⟨s % n, Nat.mod_lt _ hpos⟩ := add_left_cancel h
    have hv := congrArg (fun z : Fin n => z.val) h'
    change r % n = s % n at hv
    simpa only [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hs] using hv
  have hq1 : q 1 = finRotate n i := by
    have h := hqsucc 0 (by omega)
    rw [hq0] at h
    simpa using h.symm
  have hqpred : q (n - 1) = (finRotate n).symm i := by
    have hnlast : n - 1 < n := by omega
    have h1n : 1 < n := by omega
    have hlast :
        (⟨(n - 1) % n, Nat.mod_lt _ hpos⟩ : Fin n) +
            (1 : Fin n) = 0 := by
      apply Fin.ext
      simp only [Fin.val_add, Fin.val_one', Fin.val_zero]
      rw [Nat.mod_eq_of_lt hnlast, Nat.mod_eq_of_lt h1n]
      have he : n - 1 + 1 = n := by omega
      rw [he, Nat.mod_self]
    have hwrap : finRotate n (q (n - 1)) = i := by
      rw [finRotate_apply]
      dsimp [q]
      rw [add_assoc, hlast, add_zero]
    apply (finRotate n).injective
    simpa only [(finRotate n).apply_symm_apply] using hwrap
  have hnon (r : ℕ) (h2r : 2 ≤ r) (hrlast : r ≤ n - 2) :
      q r ≠ i ∧ q r ≠ finRotate n i ∧
        q r ≠ (finRotate n).symm i := by
    have hrn : r < n := by omega
    have h0n : 0 < n := by omega
    have h1n : 1 < n := by omega
    have hlastn : n - 1 < n := by omega
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have he : q r = q 0 := h.trans hq0.symm
      have hr0 := hqeq hrn h0n he
      omega
    · intro h
      have he : q r = q 1 := h.trans hq1.symm
      have hr1 := hqeq hrn h1n he
      omega
    · intro h
      have he : q r = q (n - 1) := h.trans hqpred.symm
      have hrp := hqeq hrn hlastn he
      omega
  have hfarq (r : ℕ) (h2r : 2 ≤ r) (hrlast : r ≤ n - 2) :
      ¬ (finRotate n i = q r ∨ finRotate n (q r) = i) := by
    obtain ⟨_, hs, hp⟩ := hnon r h2r hrlast
    rintro (h | h)
    · exact hs h.symm
    · apply hp
      apply (finRotate n).injective
      simpa only [(finRotate n).apply_symm_apply] using h
  have hside : ∀ r : ℕ, 2 ≤ r → r ≤ n - 2 →
      (P (q r) ↔ P (q 2)) := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro h2r hrlast
      by_cases hr2 : r = 2
      · subst r; rfl
      · have hr3 : 3 ≤ r := by omega
        let p : ℕ := r - 1
        have hp2 : 2 ≤ p := by dsimp [p]; omega
        have hplast : p ≤ n - 2 := by dsimp [p]; omega
        have hpr : p < r := by dsimp [p]; omega
        have hpn : p < n := by omega
        have hrn : r < n := by omega
        have hpne : q p ≠ q r := by
          intro he
          have hval := hqeq hpn hrn he
          dsimp [p] at hval
          omega
        have hp1 : p + 1 = r := by dsimp [p]; omega
        have hadj : finRotate n (q p) = q r := by
          have hs := hqsucc p (by omega)
          rw [hp1] at hs
          exact hs
        have hnp := hnon p hp2 hplast
        have hnr := hnon r h2r hrlast
        have hlocal :=
          finiteOddChord_split_nonNeighbours_inside_iff_of_cross
            hn ru rv hne hcross i (q p) (q r)
            hnp.1.symm hnr.1.symm hpne
            (hfarq p hp2 hplast) (hfarq r h2r hrlast)
            (Or.inl hadj)
        have hind := ih p hpr hp2 hplast
        change P (q p) ↔ P (q r) at hlocal
        exact hlocal.symm.trans hind
  have hside_of_nonneighbour (j : Fin n)
      (hji : j ≠ i) (hjs : j ≠ finRotate n i)
      (hjp : j ≠ (finRotate n).symm i) :
      P j ↔ P (q 2) := by
    let d : Fin n := j - i
    let r : ℕ := d.val
    have hrn : r < n := d.isLt
    have hoff : (⟨r % n, Nat.mod_lt _ hpos⟩ : Fin n) = d := by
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
    have h2r : 2 ≤ r := by omega
    have hrlast : r ≤ n - 2 := by omega
    have hs := hside r h2r hrlast
    simpa only [hqj] using hs
  have h2ne := hnon 2 (by omega) (by omega)
  have h2far := hfarq 2 (by omega) (by omega)
  have h2side := finiteOddChord_split_nonNeighbour_interval_side
    hn ru rv hne hcross i (q 2) h2ne.1.symm h2far
  rcases h2side with hinside | houtside
  · left
    intro j hji hjs hjp
    exact (hside_of_nonneighbour j hji hjs hjp).2 hinside
  · right
    have hbase : ¬ P (q 2) := by
      intro h
      change A < U (q 2) ∧ U (q 2) < B ∧ A < V (q 2) ∧ V (q 2) < B at h
      change (U (q 2) < A ∨ B < U (q 2)) ∧
        (V (q 2) < A ∨ B < V (q 2)) at houtside
      rcases houtside.1 with hout | hout <;> omega
    intro j hji hjs hjp
    have hjfar : ¬ (finRotate n i = j ∨ finRotate n j = i) := by
      rintro (h | h)
      · exact hjs h.symm
      · apply hjp
        apply (finRotate n).injective
        simpa only [(finRotate n).apply_symm_apply] using h
    rcases finiteOddChord_split_nonNeighbour_interval_side
        hn ru rv hne hcross i j hji.symm hjfar with hin | hout
    · exact (hbase ((hside_of_nonneighbour j hji hjs hjp).1 hin)).elim
    · exact hout

end GraphFormalization.CycleBridge.Cycle

/-! Exact circular distance three, without a phase hypothesis. -/
namespace GraphFormalization.CycleBridge.Cycle

section
variable {n m : ℕ} [NeZero n] [NeZero m]
variable (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
variable (hne : ∀ i, ru i ≠ rv i)
variable (hcross : ∀ i j, i ≠ j →
  (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
    finRotate n i = j ∨ finRotate n j = i))

/-- If a set of slots avoids the distinguished chord and its non-neighbours,
and contains at most one endpoint of each neighbour, it has at most two slots. -/
theorem finiteOddChord_split_slots_card_le_two
    (i : Fin n) (S : Finset (Fin (2 * n)))
    (hself : finiteOddChord_splitU hn ru rv hne hcross i ∉ S ∧
      finiteOddChord_splitV hn ru rv hne hcross i ∉ S)
    (hfar : ∀ j, j ≠ i → j ≠ finRotate n i → j ≠ (finRotate n).symm i →
      finiteOddChord_splitU hn ru rv hne hcross j ∉ S ∧
        finiteOddChord_splitV hn ru rv hne hcross j ∉ S)
    (hnear : ∀ j, (finRotate n i = j ∨ finRotate n j = i) →
      ¬ (finiteOddChord_splitU hn ru rv hne hcross j ∈ S ∧
        finiteOddChord_splitV hn ru rv hne hcross j ∈ S)) :
    S.card ≤ 2 := by
  classical
  let U := finiteOddChord_splitU hn ru rv hne hcross
  let V := finiteOddChord_splitV hn ru rv hne hcross
  let w := finiteOddChord_splitWord hn ru rv hne hcross
  let p := finRotate n i
  let r := (finRotate n).symm i
  change U i ∉ S ∧ V i ∉ S at hself
  change ∀ j, j ≠ i → j ≠ finRotate n i → j ≠ (finRotate n).symm i →
    U j ∉ S ∧ V j ∉ S at hfar
  change ∀ j, (finRotate n i = j ∨ finRotate n j = i) →
    ¬ (U j ∈ S ∧ V j ∈ S) at hnear
  have hf (t : Fin (2 * n)) : t = U (w t) ∨ t = V (w t) :=
    finiteOddChord_splitWord_fiber hn ru rv hne hcross t
  have hlabels (t : Fin (2 * n)) (ht : t ∈ S) : w t = p ∨ w t = r := by
    by_cases hp : w t = p
    · exact Or.inl hp
    by_cases hr : w t = r
    · exact Or.inr hr
    have hi : w t ≠ i := by
      intro hi
      rcases hf t with hu | hv
      · apply hself.1
        rw [← hi, ← hu]
        exact ht
      · apply hself.2
        rw [← hi, ← hv]
        exact ht
    have hj := hfar (w t) hi hp hr
    rcases hf t with hu | hv
    · exact (hj.1 (by rw [← hu]; exact ht)).elim
    · exact (hj.2 (by rw [← hv]; exact ht)).elim
  have hsep (j : Fin n) (hj : j = p ∨ j = r) : ¬ (U j ∈ S ∧ V j ∈ S) := by
    apply hnear j
    rcases hj with hj | hj
    · exact Or.inl hj.symm
    · right
      rw [hj]
      exact (finRotate n).apply_symm_apply i
  have hinj : (S : Set (Fin (2 * n))).InjOn w := by
    intro s hs t ht hst
    have hft : t = U (w s) ∨ t = V (w s) := by
      rw [hst]
      exact hf t
    rcases hf s with hsU | hsV <;> rcases hft with htU | htV
    · exact hsU.trans htU.symm
    · exact (hsep (w s) (hlabels s hs) ⟨hsU ▸ hs, htV ▸ ht⟩).elim
    · exact (hsep (w s) (hlabels s hs) ⟨htU ▸ ht, hsV ▸ hs⟩).elim
    · exact hsV.trans htV.symm
  have hcard : S.card ≤ ({p, r} : Finset (Fin n)).card :=
    Finset.card_le_card_of_injOn w (by
      intro t ht
      simpa only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
        using hlabels t ht) hinj
  have htwo : ({p, r} : Finset (Fin n)).card ≤ 2 := by
    by_cases h : p = r <;> simp [h]
  exact hcard.trans htwo

/-- For every split chord, one of the arcs between its endpoints has length three. -/
theorem finiteOddChord_splitChord_exact_circular_gap_three (i : Fin n) :
    let U := finiteOddChord_splitU hn ru rv hne hcross
    let V := finiteOddChord_splitV hn ru rv hne hcross
    (min (U i) (V i)).val + 3 = (max (U i) (V i)).val ∨
      (max (U i) (V i)).val + 3 = 2 * n + (min (U i) (V i)).val := by
  classical
  dsimp only
  let U := finiteOddChord_splitU hn ru rv hne hcross
  let V := finiteOddChord_splitV hn ru rv hne hcross
  let A := min (U i) (V i)
  let B := max (U i) (V i)
  have hAB : A ≤ B := min_le_max
  have hUa : A ≤ U i := min_le_left _ _
  have hUb : U i ≤ B := le_max_left _ _
  have hVa : A ≤ V i := min_le_right _ _
  have hVb : V i ≤ B := le_max_right _ _
  have hUends : U i = A ∨ U i = B := by
    rcases le_total (U i) (V i) with h | h
    · exact Or.inl (min_eq_left h).symm
    · exact Or.inr (max_eq_left h).symm
  have hVends : V i = A ∨ V i = B := by
    rcases le_total (U i) (V i) with h | h
    · exact Or.inr (max_eq_right h).symm
    · exact Or.inl (min_eq_right h).symm
  have hgap := finiteOddChord_splitChord_both_gaps_three hn ru rv hne hcross i
  change A.val + 3 ≤ B.val ∧ B.val + 3 ≤ 2 * n + A.val at hgap
  have hcrossj (j : Fin n) (hj : finRotate n i = j ∨ finRotate n j = i) :
      finiteEndpointCross (U i) (V i) (U j) (V j) := by
    have hneq : i ≠ j := by
      intro he
      subst j
      have hnot : finRotate n i ≠ i := by
        rw [finRotate_apply]
        intro h
        have hv := congrArg Fin.val h
        simp only [Fin.val_add, Fin.val_one'] at hv
        rw [Nat.mod_eq_of_lt (by omega : 1 < n)] at hv
        have hi := i.isLt
        by_cases hh : i.val + 1 < n
        · rw [Nat.mod_eq_of_lt hh] at hv
          omega
        · rw [show i.val + 1 = n by omega, Nat.mod_self] at hv
          omega
      exact hj.elim hnot hnot
    exact (finiteOddChord_split_cross_iff_rotate hn ru rv hne hcross i j hneq).2 hj
  rcases finiteOddChord_split_nonNeighbours_global_side hn ru rv hne hcross i with hin | hout
  · let S : Finset (Fin (2 * n)) := Finset.Iio A ∪ Finset.Ioi B
    have hmem (t : Fin (2 * n)) : t ∈ S ↔ t < A ∨ B < t := by simp [S]
    have hcard : S.card ≤ 2 := finiteOddChord_split_slots_card_le_two
        hn ru rv hne hcross i S (by
          change U i ∉ S ∧ V i ∉ S
          constructor <;> rw [hmem] <;> omega) (by
          intro j hji hjp hjr
          change U j ∉ S ∧ V j ∉ S
          have hh := hin j hji hjp hjr
          change A < U j ∧ U j < B ∧ A < V j ∧ V j < B at hh
          constructor <;> rw [hmem] <;> omega) (by
          intro j hj hboth
          have hc := finiteEndpointCross_has_inside _ _ _ _ (hcrossj j hj)
          change (A < U j ∧ U j < B) ∨ (A < V j ∧ V j < B) at hc
          have hu := (hmem (U j)).mp hboth.1
          have hv := (hmem (V j)).mp hboth.2
          rcases hc with hc | hc <;> omega)
    have hdis : Disjoint (Finset.Iio A) (Finset.Ioi B) := by
      apply Finset.disjoint_left.mpr
      intro t ht hu
      simp only [Finset.mem_Iio, Finset.mem_Ioi] at ht hu
      omega
    have hsize : S.card = A.val + (2 * n - 1 - B.val) := by
      dsimp only [S]
      rw [Finset.card_union_of_disjoint hdis, Fin.card_Iio, Fin.card_Ioi]
    right
    change B.val + 3 = 2 * n + A.val
    have hb := B.isLt
    omega
  · let S : Finset (Fin (2 * n)) := Finset.Ioo A B
    have hmem (t : Fin (2 * n)) : t ∈ S ↔ A < t ∧ t < B := by simp [S]
    have hcard : S.card ≤ 2 := finiteOddChord_split_slots_card_le_two
        hn ru rv hne hcross i S (by
          change U i ∉ S ∧ V i ∉ S
          constructor <;> rw [hmem] <;> omega) (by
          intro j hji hjp hjr
          change U j ∉ S ∧ V j ∉ S
          have hh := hout j hji hjp hjr
          change (U j < A ∨ B < U j) ∧ (V j < A ∨ B < V j) at hh
          constructor <;> rw [hmem] <;> omega) (by
          intro j hj hboth
          have hc := finiteEndpointCross_has_outside _ _ _ _ (hcrossj j hj)
          change (U j < A ∨ B < U j) ∨ (V j < A ∨ B < V j) at hc
          have hu := (hmem (U j)).mp hboth.1
          have hv := (hmem (V j)).mp hboth.2
          rcases hc with hc | hc <;> omega)
    have hsize : S.card = B.val - A.val - 1 := Fin.card_Ioo A B
    left
    change A.val + 3 = B.val
    omega

/-- Every slot is matched exactly three steps forwards or backwards,
including slots crossing the linear cut. -/
theorem finiteOddChord_splitMate_eq_add_three_or_add_three_eq
    (t : Fin (2 * n)) :
    finiteOddChord_splitMate hn ru rv hne hcross t = t + 3 ∨
      finiteOddChord_splitMate hn ru rv hne hcross t + 3 = t := by
  let U := finiteOddChord_splitU hn ru rv hne hcross
  let V := finiteOddChord_splitV hn ru rv hne hcross
  let M := finiteOddChord_splitMate hn ru rv hne hcross
  let i := finiteOddChord_splitWord hn ru rv hne hcross t
  have hi := finiteOddChord_splitChord_exact_circular_gap_three hn ru rv hne hcross i
  change (min (U i) (V i)).val + 3 = (max (U i) (V i)).val ∨
    (max (U i) (V i)).val + 3 = 2 * n + (min (U i) (V i)).val at hi
  have hg : (min t (M t)).val + 3 = (max t (M t)).val ∨
      (max t (M t)).val + 3 = 2 * n + (min t (M t)).val := by
    have hslot : t = U i ∨ t = V i :=
      finiteOddChord_splitWord_fiber hn ru rv hne hcross t
    rcases hslot with ht | ht
    · have hm : M t = V i := (congrArg M ht).trans
        (finiteOddChord_splitMate_splitU hn ru rv hne hcross i)
      rw [hm, ht]
      exact hi
    · have hm : M t = U i := (congrArg M ht).trans
        (finiteOddChord_splitMate_splitV hn ru rv hne hcross i)
      rw [hm, ht, min_comm (V i) (U i), max_comm (V i) (U i)]
      exact hi
  have hstep (a b : Fin (2 * n))
      (h : a.val + 3 = b.val ∨ a.val + 3 = 2 * n + b.val) : a + 3 = b := by
    apply Fin.ext
    change (a.val + 3 % (2 * n)) % (2 * n) = b.val
    rw [Nat.mod_eq_of_lt (by omega : 3 < 2 * n)]
    rcases h with h | h
    · rw [h, Nat.mod_eq_of_lt b.isLt]
    · rw [h, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod,
        Nat.mod_eq_of_lt b.isLt]
  rcases le_total t (M t) with ht | ht
  · rw [min_eq_left ht, max_eq_right ht] at hg
    rcases hg with hg | hg
    · exact Or.inl (hstep t (M t) (Or.inl hg)).symm
    · exact Or.inr (hstep (M t) t (Or.inr hg))
  · rw [min_eq_right ht, max_eq_left ht] at hg
    rcases hg with hg | hg
    · exact Or.inr (hstep (M t) t (Or.inl hg))
    · exact Or.inl (hstep t (M t) (Or.inr hg)).symm

end
end GraphFormalization.CycleBridge.Cycle

/-! Cyclic invariance and the triangle-free label obstruction. -/
namespace GraphFormalization.CycleBridge.Cycle

/-- Strict interleaving is invariant under every cyclic translation. -/
theorem finiteEndpointCross_add {n : ℕ} (k a b c d : Fin n) :
    finiteEndpointCross (k + a) (k + b) (k + c) (k + d) ↔
      finiteEndpointCross a b c d := by
  have hval (t : Fin n) : (k + t).val =
      if k.val + t.val < n then k.val + t.val else k.val + t.val - n := by
    rw [Fin.val_add]
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · have hk := k.isLt
      have ht := t.isLt
      rw [show k.val + t.val = n + (k.val + t.val - n) by omega,
        Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod,
        Nat.mod_eq_of_lt (by omega : k.val + t.val - n < n)]
      omega
  have hk := k.isLt
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hd := d.isLt
  simp only [finiteEndpointCross_order_iff, Fin.lt_def, Fin.coe_min, Fin.coe_max, hval]
  split_ifs <;> omega

/-- A cycle of length at least four has no triangle, stated in the
successor/predecessor interface used by the chord labels. -/
theorem finiteOddChord_no_label_triangle {n : ℕ} [NeZero n] (hn : 4 ≤ n)
    (i j k : Fin n)
    (hij : finRotate n i = j ∨ finRotate n j = i)
    (hjk : finRotate n j = k ∨ finRotate n k = j)
    (hki : finRotate n k = i ∨ finRotate n i = k) : False := by
  have step (a b : Fin n) (h : finRotate n a = b) :
      a.val + 1 = b.val ∨ a.val + 1 = n + b.val := by
    rw [finRotate_apply] at h
    have hv := congrArg Fin.val h
    simp only [Fin.val_add, Fin.val_one'] at hv
    rw [Nat.mod_eq_of_lt (by omega : 1 < n)] at hv
    have ha := a.isLt
    by_cases hh : a.val + 1 < n
    · rw [Nat.mod_eq_of_lt hh] at hv
      exact Or.inl hv
    · rw [show a.val + 1 = n by omega, Nat.mod_self] at hv
      right
      omega
  rcases hij with hij | hij <;> rcases hjk with hjk | hjk <;>
    rcases hki with hki | hki
  all_goals
    have h₁ := step _ _ hij
    have h₂ := step _ _ hjk
    have h₃ := step _ _ hki
    omega

end GraphFormalization.CycleBridge.Cycle

/-! ## Normal form of the matching phases -/
namespace GraphFormalization.CycleBridge.Cycle
section
variable {n m : ℕ} [NeZero n] [NeZero m]
variable (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
variable (hne : ∀ i, ru i ≠ rv i)
variable (hcross : ∀ i j, i ≠ j →
  (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
    finRotate n i = j ∨ finRotate n j = i))

/-- Two consecutive slots cannot both be matched three steps forwards:
the next slot would complete a forbidden triangle of crossing chords. -/
theorem finiteOddChord_splitMate_not_consecutive_forward
    (s : Fin (2 * n))
    (hs : finiteOddChord_splitMate hn ru rv hne hcross s = s + 3)
    (ht : finiteOddChord_splitMate hn ru rv hne hcross (s + 1) = (s + 1) + 3) :
    False := by
  let M := finiteOddChord_splitMate hn ru rv hne hcross
  let w := finiteOddChord_splitWord hn ru rv hne hcross
  have htri (a b c : Fin (2 * n))
      (hab : finiteEndpointCross a (M a) b (M b))
      (hbc : finiteEndpointCross b (M b) c (M c))
      (hca : finiteEndpointCross c (M c) a (M a)) : False :=
    finiteOddChord_no_label_triangle (by omega) (w a) (w b) (w c)
      (finiteOddChord_splitMate_crossing_labels hn ru rv hne hcross a b hab)
      (finiteOddChord_splitMate_crossing_labels hn ru rv hne hcross b c hbc)
      (finiteOddChord_splitMate_crossing_labels hn ru rv hne hcross c a hca)
  have h13 : (1 : Fin (2 * n)) + 3 = 4 := by
    apply Fin.ext
    simp (disch := omega) [Fin.val_add, Nat.mod_eq_of_lt]
  have h23 : (2 : Fin (2 * n)) + 3 = 5 := by
    apply Fin.ext
    simp (disch := omega) [Fin.val_add, Nat.mod_eq_of_lt]
  change M s = s + 3 at hs
  have h1 : M (s + 1) = s + 4 := by simpa only [add_assoc, h13] using ht
  have hc01 : finiteEndpointCross (0 : Fin (2 * n)) 3 1 4 := by
    simp (disch := omega) only [finiteEndpointCross_order_iff, Fin.lt_def,
      Fin.coe_min, Fin.coe_max, Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt]
    norm_num
  have hc01' : finiteEndpointCross s (M s) (s + 1) (M (s + 1)) := by
    rw [hs, h1]
    simpa only [add_zero] using (finiteEndpointCross_add s 0 3 1 4).2 hc01
  rcases finiteOddChord_splitMate_eq_add_three_or_add_three_eq
      hn ru rv hne hcross (s + 2) with h2 | h2
  · have h2' : M (s + 2) = s + 5 := by simpa only [add_assoc, h23] using h2
    have hc12 : finiteEndpointCross (1 : Fin (2 * n)) 4 2 5 := by
      simp (disch := omega) only [finiteEndpointCross_order_iff, Fin.lt_def,
        Fin.coe_min, Fin.coe_max, Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt]
      norm_num
    have hc20 : finiteEndpointCross (2 : Fin (2 * n)) 5 0 3 := by
      simp (disch := omega) only [finiteEndpointCross_order_iff, Fin.lt_def,
        Fin.coe_min, Fin.coe_max, Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt]
      norm_num
    apply htri s (s + 1) (s + 2) hc01'
    · rw [h1, h2']
      exact (finiteEndpointCross_add s 1 4 2 5).2 hc12
    · rw [h2', hs]
      simpa only [add_zero] using (finiteEndpointCross_add s 2 5 0 3).2 hc20
  · let L : Fin (2 * n) := ⟨2 * n - 1, by omega⟩
    have hL : L + 3 = (2 : Fin (2 * n)) := by
      apply Fin.ext
      change (2 * n - 1 + 3 % (2 * n)) % (2 * n) = 2 % (2 * n)
      rw [Nat.mod_eq_of_lt (by omega : 3 < 2 * n),
        show 2 * n - 1 + 3 = 2 * n + 2 by omega,
        Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]
    have h2' : M (s + 2) = s + L := by
      have hh : M (s + 2) + 3 = (s + L) + 3 := by
        rw [h2, add_assoc, hL]
      exact add_right_cancel hh
    have hc12 : finiteEndpointCross (1 : Fin (2 * n)) 4 2 L := by
      simp (disch := omega) only [finiteEndpointCross_order_iff, Fin.lt_def,
        Fin.coe_min, Fin.coe_max, Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt]
      simp only [show L.val = 2 * n - 1 from rfl]
      omega
    have hc20 : finiteEndpointCross (2 : Fin (2 * n)) L 0 3 := by
      simp (disch := omega) only [finiteEndpointCross_order_iff, Fin.lt_def,
        Fin.coe_min, Fin.coe_max, Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt]
      simp only [show L.val = 2 * n - 1 from rfl]
      omega
    apply htri s (s + 1) (s + 2) hc01'
    · rw [h1, h2']
      exact (finiteEndpointCross_add s 1 4 2 L).2 hc12
    · rw [h2', hs]
      simpa only [add_zero] using (finiteEndpointCross_add s 2 L 0 3).2 hc20

end
end GraphFormalization.CycleBridge.Cycle

/-! ## Recurrence for matched positions -/
namespace GraphFormalization.CycleBridge.Cycle
section
variable {n m : ℕ} [NeZero n] [NeZero m]
variable (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
variable (hne : ∀ i, ru i ≠ rv i)
variable (hcross : ∀ i j, i ≠ j →
  (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
    finRotate n i = j ∨ finRotate n j = i))

/-- Involutivity turns two consecutive backwards matches into two
consecutive forwards matches, which would form a crossing triangle. -/
theorem finiteOddChord_splitMate_not_consecutive_backward
    (s : Fin (2 * n))
    (hs : finiteOddChord_splitMate hn ru rv hne hcross s + 3 = s)
    (ht : finiteOddChord_splitMate hn ru rv hne hcross (s + 1) + 3 = s + 1) :
    False := by
  let M := finiteOddChord_splitMate hn ru rv hne hcross
  let a := M s
  change a + 3 = s at hs
  have he : (a + 1) + 3 = s + 1 := by rw [add_right_comm a 1 3, hs]
  have hb : M (s + 1) = a + 1 := add_right_cancel (ht.trans he.symm)
  have ha : M a = a + 3 :=
    (finiteOddChord_splitMate_involutive hn ru rv hne hcross s).trans hs.symm
  have hab : M (a + 1) = (a + 1) + 3 := by
    calc
      M (a + 1) = M (M (s + 1)) := congrArg M hb.symm
      _ = s + 1 := finiteOddChord_splitMate_involutive hn ru rv hne hcross (s + 1)
      _ = (a + 1) + 3 := he.symm
  exact finiteOddChord_splitMate_not_consecutive_forward hn ru rv hne hcross a ha hab

/-- The forward orientation repeats every two positions. -/
theorem finiteOddChord_splitMate_forward_add_two
    (s : Fin (2 * n))
    (hs : finiteOddChord_splitMate hn ru rv hne hcross s = s + 3) :
    finiteOddChord_splitMate hn ru rv hne hcross (s + 2) = (s + 2) + 3 := by
  have hb := (finiteOddChord_splitMate_eq_add_three_or_add_three_eq
    hn ru rv hne hcross (s + 1)).resolve_left
      (finiteOddChord_splitMate_not_consecutive_forward hn ru rv hne hcross s hs)
  have hf := (finiteOddChord_splitMate_eq_add_three_or_add_three_eq
    hn ru rv hne hcross ((s + 1) + 1)).resolve_right
      (finiteOddChord_splitMate_not_consecutive_backward hn ru rv hne hcross (s + 1) hb)
  have h11 : (1 : Fin (2 * n)) + 1 = 2 := by
    apply Fin.ext
    simp (disch := omega) [Fin.val_add, Nat.mod_eq_of_lt]
  simpa only [add_assoc, h11] using hf

open Fin.NatCast in
/-- A phase with the global mate recurrence always exists. The phase is
chosen by the orientation of the match at slot zero. -/
theorem finiteOddChord_exists_phase_mate_recurrence :
    ∃ phase : Bool, ∀ i : Fin n,
      finiteOddChord_splitMate hn ru rv hne hcross
          (finiteOddChord_phaseStart n phase i + 1) =
        finiteOddChord_phaseStart n phase i + (4 : Fin (2 * n)) := by
  let M := finiteOddChord_splitMate hn ru rv hne hcross
  have h13 : (1 : Fin (2 * n)) + 3 = 4 := by
    apply Fin.ext
    simp (disch := omega) [Fin.val_add, Nat.mod_eq_of_lt]
  have h11 : (1 : Fin (2 * n)) + 1 = 2 := by
    apply Fin.ext
    simp (disch := omega) [Fin.val_add, Nat.mod_eq_of_lt]
  have hseq (s : Fin (2 * n)) (hs : M s = s + 3) (k : ℕ) :
      M (s + ((2 * k : ℕ) : Fin (2 * n))) =
        (s + ((2 * k : ℕ) : Fin (2 * n))) + 3 := by
    induction k with
    | zero => simpa using hs
    | succ k ih =>
      have hstep := finiteOddChord_splitMate_forward_add_two hn ru rv hne hcross
        (s + ((2 * k : ℕ) : Fin (2 * n))) ih
      have he : 2 * (k + 1) = 2 * k + 2 := by omega
      simpa only [he, Nat.cast_add, Nat.cast_ofNat, add_assoc] using hstep
  have hstart0 (i : Fin n) : finiteOddChord_phaseStart n false i =
      ((2 * i.val : ℕ) : Fin (2 * n)) := by
    apply Fin.ext
    change 2 * i.val + 0 = (2 * i.val) % (2 * n)
    have hi := i.isLt
    rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
  have hstart1 (i : Fin n) : finiteOddChord_phaseStart n true i =
      ((2 * i.val : ℕ) : Fin (2 * n)) + 1 := by
    apply Fin.ext
    change 2 * i.val + 1 = ((2 * i.val) % (2 * n) + 1 % (2 * n)) % (2 * n)
    have hi := i.isLt
    rw [Nat.mod_eq_of_lt (by omega : 2 * i.val < 2 * n),
      Nat.mod_eq_of_lt (by omega : 1 < 2 * n),
      Nat.mod_eq_of_lt (by omega : 2 * i.val + 1 < 2 * n)]
  rcases finiteOddChord_splitMate_eq_add_three_or_add_three_eq
      hn ru rv hne hcross 0 with hf | hb
  · refine ⟨true, ?_⟩
    intro i
    have hh := hseq 0 hf (i.val + 1)
    have he : finiteOddChord_phaseStart n true i + 1 =
        (0 : Fin (2 * n)) + ((2 * (i.val + 1) : ℕ) : Fin (2 * n)) := by
      rw [hstart1, show 2 * (i.val + 1) = 2 * i.val + 2 by omega]
      simp only [Nat.cast_add, Nat.cast_ofNat, zero_add, add_assoc, h11]
    have hmate : M (finiteOddChord_phaseStart n true i + 1) =
        (finiteOddChord_phaseStart n true i + 1) + 3 := by
      rw [he]
      exact hh
    simpa only [add_assoc, h13] using hmate
  · have hf : M 1 = (1 : Fin (2 * n)) + 3 := by
      have hh := (finiteOddChord_splitMate_eq_add_three_or_add_three_eq
        hn ru rv hne hcross (0 + 1)).resolve_right
          (finiteOddChord_splitMate_not_consecutive_backward hn ru rv hne hcross 0 hb)
      simpa only [zero_add] using hh
    refine ⟨false, ?_⟩
    intro i
    have hh := hseq 1 hf i.val
    have he : finiteOddChord_phaseStart n false i + 1 =
        (1 : Fin (2 * n)) + ((2 * i.val : ℕ) : Fin (2 * n)) := by
      rw [hstart0, add_comm]
    have hmate : M (finiteOddChord_phaseStart n false i + 1) =
        (finiteOddChord_phaseStart n false i + 1) + 3 := by
      rw [he]
      exact hh
    simpa only [add_assoc, h13] using hmate

end
end GraphFormalization.CycleBridge.Cycle

/-! ## Realizing the odd phase -/
namespace GraphFormalization.CycleBridge.Cycle
open GraphFormalization.TopologicalMinor
section
variable {n m : ℕ} [NeZero n] [NeZero m]
variable (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
variable (hne : ∀ i, ru i ≠ rv i)
variable (hcross : ∀ i j, i ≠ j →
  (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
    finRotate n i = j ∨ finRotate n j = i))

/-- A forward-matched slot and its immediate successor have crossing labels. -/
theorem finiteOddChord_forward_slot_crosses_next
    (s : Fin (2 * n))
    (hs : finiteOddChord_splitMate hn ru rv hne hcross s = s + 3) :
    finRotate n (finiteOddChord_splitWord hn ru rv hne hcross s) =
        finiteOddChord_splitWord hn ru rv hne hcross (s + 1) ∨
      finRotate n (finiteOddChord_splitWord hn ru rv hne hcross (s + 1)) =
        finiteOddChord_splitWord hn ru rv hne hcross s := by
  let M := finiteOddChord_splitMate hn ru rv hne hcross
  let L : Fin (2 * n) := ⟨2 * n - 2, by omega⟩
  have hb : M (s + 1) + 3 = s + 1 :=
    (finiteOddChord_splitMate_eq_add_three_or_add_three_eq hn ru rv hne hcross
      (s + 1)).resolve_left
        (finiteOddChord_splitMate_not_consecutive_forward hn ru rv hne hcross s hs)
  have hL : L + 3 = (1 : Fin (2 * n)) := by
    apply Fin.ext
    change (2 * n - 2 + 3 % (2 * n)) % (2 * n) = 1 % (2 * n)
    rw [Nat.mod_eq_of_lt (by omega : 3 < 2 * n),
      show 2 * n - 2 + 3 = 2 * n + 1 by omega,
      Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]
  have h1 : M (s + 1) = s + L := by
    have hh : M (s + 1) + 3 = (s + L) + 3 := by rw [hb, add_assoc, hL]
    exact add_right_cancel hh
  have hc : finiteEndpointCross (0 : Fin (2 * n)) 3 1 L := by
    simp (disch := omega) only [finiteEndpointCross_order_iff, Fin.lt_def,
      Fin.coe_min, Fin.coe_max, Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt]
    simp only [show L.val = 2 * n - 2 from rfl]
    omega
  apply finiteOddChord_splitMate_crossing_labels hn ru rv hne hcross s (s + 1)
  change finiteEndpointCross s (M s) (s + 1) (M (s + 1))
  rw [hs, h1]
  simpa only [add_zero] using (finiteEndpointCross_add s 0 3 1 L).2 hc

/-- The odd phase's recurrence supplies every even-position crossing cut. -/
theorem finiteOddChord_even_crossing_cuts_of_odd_mate
    (hmatch : ∀ i : Fin n,
      finiteOddChord_splitMate hn ru rv hne hcross
          (finiteOddChord_phaseStart n true i + 1) =
        finiteOddChord_phaseStart n true i + (4 : Fin (2 * n)))
    (k : ℕ) (hk : 2 * k + 1 < 2 * n) :
    finRotate n
        (finiteOddChord_splitWord hn ru rv hne hcross ⟨2 * k, by omega⟩) =
      finiteOddChord_splitWord hn ru rv hne hcross ⟨2 * k + 1, hk⟩ ∨
    finRotate n
        (finiteOddChord_splitWord hn ru rv hne hcross ⟨2 * k + 1, hk⟩) =
      finiteOddChord_splitWord hn ru rv hne hcross ⟨2 * k, by omega⟩ := by
  let a : Fin (2 * n) := ⟨2 * k, by omega⟩
  let p : Fin n := ⟨if k = 0 then n - 1 else k - 1, by split_ifs <;> omega⟩
  have he : finiteOddChord_phaseStart n true p + 1 = a := by
    apply Fin.ext
    change (2 * p.val + 1 + 1 % (2 * n)) % (2 * n) = 2 * k
    rw [Nat.mod_eq_of_lt (by omega : 1 < 2 * n)]
    dsimp only [p]
    split_ifs with hk0
    · subst k
      rw [show 2 * (n - 1) + 1 + 1 = 2 * n by omega, Nat.mod_self]
    · rw [show 2 * (k - 1) + 1 + 1 = 2 * k by omega,
        Nat.mod_eq_of_lt (by omega : 2 * k < 2 * n)]
  have h13 : (1 : Fin (2 * n)) + 3 = 4 := by
    apply Fin.ext
    simp (disch := omega) [Fin.val_add, Nat.mod_eq_of_lt]
  have hh : finiteOddChord_splitMate hn ru rv hne hcross a = a + 3 := by
    rw [← he]
    simpa only [add_assoc, h13] using hmatch p
  have hnext : a + 1 = (⟨2 * k + 1, hk⟩ : Fin (2 * n)) := by
    apply Fin.ext
    change (2 * k + 1 % (2 * n)) % (2 * n) = 2 * k + 1
    rw [Nat.mod_eq_of_lt (by omega : 1 < 2 * n), Nat.mod_eq_of_lt hk]
  have hc := finiteOddChord_forward_slot_crosses_next hn ru rv hne hcross a hh
  simpa only [hnext] using hc

end

/-- Both ports of an odd-phase cell have that cell's odd-port index,
including the last cell whose second port is slot zero. -/
theorem finiteOddChord_oddPortIndex_phase_ports
    {n : ℕ} [NeZero n] (hn : 7 ≤ n) (i : Fin n) :
    finiteOddChord_oddPortIndex n (finiteOddChord_phaseStart n true i) = i ∧
      finiteOddChord_oddPortIndex n (finiteOddChord_phaseStart n true i + 1) = i := by
  let s := finiteOddChord_phaseStart n true i
  have hs : s.val = 2 * i.val + 1 := rfl
  have hi := i.isLt
  constructor
  · change finiteOddChord_oddPortIndex n s = i
    rw [finiteOddChord_oddPortIndex, dif_neg (by omega : s.val ≠ 0)]
    apply Fin.ext
    change (s.val - 1) / 2 = i.val
    omega
  · change finiteOddChord_oddPortIndex n (s + 1) = i
    have hv : (s + 1).val = (2 * i.val + 2) % (2 * n) := by
      rw [Fin.val_add, hs]
      change (2 * i.val + 1 + 1 % (2 * n)) % (2 * n) = _
      rw [Nat.mod_eq_of_lt (by omega : 1 < 2 * n)]
    by_cases hlast : i.val + 1 < n
    · have hval : (s + 1).val = 2 * i.val + 2 :=
        hv.trans (Nat.mod_eq_of_lt (by omega))
      rw [finiteOddChord_oddPortIndex, dif_neg (by omega : (s + 1).val ≠ 0)]
      apply Fin.ext
      change ((s + 1).val - 1) / 2 = i.val
      omega
    · have hval : (s + 1).val = 0 := by
        rw [hv, show 2 * i.val + 2 = 2 * n by omega, Nat.mod_self]
      rw [finiteOddChord_oddPortIndex, dif_pos hval]
      apply Fin.ext
      change n - 1 = i.val
      omega

section
variable {n m : ℕ} [NeZero n] [NeZero m]
variable (hn : 7 ≤ n) (ru rv : Fin n → Fin m)
variable (hne : ∀ i, ru i ≠ rv i)
variable (hcross : ∀ i j, i ≠ j →
  (finiteEndpointCross (ru i) (rv i) (ru j) (rv j) ↔
    finRotate n i = j ∨ finRotate n j = i))

/-- Each odd-phase cell lies in its odd-port fiber, including the cell crossing the
linear cut. -/
theorem finiteOddChord_oddPhaseFiber_subset_oddPortFiber (i : Fin n) :
    finiteOddChord_phaseFiber hn ru rv hne hcross true i ⊆
      finiteOddChord_oddPortFiber hn ru rv hne hcross i := by
  let q := finiteOddChord_splitPhysicalPoint hn ru rv hne hcross
  let s := finiteOddChord_phaseStart n true i
  have hidx := finiteOddChord_oddPortIndex_phase_ports hn i
  intro x hx
  change x = q s ∨ x = q (s + 1) at hx
  rcases hx with hx | hx
  · exact ⟨s, hidx.1, hx.symm⟩
  · exact ⟨s + 1, hidx.2, hx.symm⟩

/-- The odd phase also constructs a K33 in the original compressed graph
from its mate recurrence alone. -/
theorem finiteOddChord_oddPhase_hasTopologicalMinor_K33_of_mate
    (hodd : n % 2 = 1)
    (hcover : ∀ t : Fin m, ∃ i : Fin n, t = ru i ∨ t = rv i)
    (hmatch : ∀ i : Fin n,
      finiteOddChord_splitMate hn ru rv hne hcross
          (finiteOddChord_phaseStart n true i + 1) =
        finiteOddChord_phaseStart n true i + (4 : Fin (2 * n))) :
    HasTopologicalMinor (finiteOverlapChordGraph ru rv) GraphFormalization.K33 := by
  have hcuts := finiteOddChord_even_crossing_cuts_of_odd_mate hn ru rv hne hcross hmatch
  have hport := finiteOddChord_oddPortFiber_disjoint_of_even_crossing_cuts
    hn ru rv hne hcross hcuts
  have hdisj : ∀ i j, i ≠ j →
      Disjoint (finiteOddChord_phaseFiber hn ru rv hne hcross true i)
        (finiteOddChord_phaseFiber hn ru rv hne hcross true j) := by
    intro i j hij
    exact (hport i j hij).mono
      (finiteOddChord_oddPhaseFiber_subset_oddPortFiber hn ru rv hne hcross i)
      (finiteOddChord_oddPhaseFiber_subset_oddPortFiber hn ru rv hne hcross j)
  have hm : 2 ≤ m := by
    have hh := finiteOddChord_boundary_card_ge_four hn ru rv hcross
    omega
  exact finiteOddChord_phase_hasTopologicalMinor_K33_of_mate_recurrence
    hn hodd hm ru rv hne hcross hcover true hdisj hmatch

include hn hne hcross in
/-- The finite long odd-chord obstruction, allowing arbitrary shared
physical endpoints. No phase, cuts, or disjointness hypothesis remains. -/
theorem finiteOddChord_hasTopologicalMinor_K33
    (hodd : n % 2 = 1)
    (hcover : ∀ t : Fin m, ∃ i : Fin n, t = ru i ∨ t = rv i) :
    HasTopologicalMinor (finiteOverlapChordGraph ru rv) GraphFormalization.K33 := by
  obtain ⟨phase, hmatch⟩ := finiteOddChord_exists_phase_mate_recurrence hn ru rv hne hcross
  cases phase with
  | false =>
    exact finiteOddChord_evenPhase_hasTopologicalMinor_K33_of_mate
      hn ru rv hne hcross hodd hcover hmatch
  | true =>
    exact finiteOddChord_oddPhase_hasTopologicalMinor_K33_of_mate
      hn ru rv hne hcross hodd hcover hmatch

end
end GraphFormalization.CycleBridge.Cycle


/-! ## From odd conflict cycles to forbidden subdivisions -/
namespace GraphFormalization.CycleBridge.Cycle
universe u
open _root_.SimpleGraph GraphFormalization.TopologicalMinor
variable {V : Type u} {G : SimpleGraph V}

/-- Every chordless odd cycle of bridge conflicts gives an actual
Kuratowski subdivision in the host graph. -/
theorem odd_chordless_conflict_cycle_obstruction
    (C : Cycle G) (D : Cycle C.conflictGraph)
    (hD : D.walk.IsChordless) (hodd : D.walk.length % 2 = 1) :
    HasTopologicalMinor G GraphFormalization.K5 ∨ HasTopologicalMinor G GraphFormalization.K33 := by
  apply C.odd_chordless_conflict_cycle_obstruction_of_finite ?_ D hD hodd
  intro n m _ _ hn ho _ ru rv hne hcover hcross
  exact Or.inr (finiteOddChord_hasTopologicalMinor_K33 hn ru rv hne hcross ho hcover)

/-- A cycle admits a two-side assignment of its bridges or the host contains a
subdivision of K₅ or K₃,₃. -/
theorem sideAssignment_or_kuratowski (C : Cycle G) :
    Nonempty C.SideAssignment ∨
      HasTopologicalMinor G GraphFormalization.K5 ∨ HasTopologicalMinor G GraphFormalization.K33 := by
  apply C.sideAssignment_or_kuratowski_of_finite_obstruction
  intro n m _ _ hn ho _ ru rv hne hcover hcross
  exact Or.inr (finiteOddChord_hasTopologicalMinor_K33 hn ru rv hne hcross ho hcover)

/-- Every cycle of a graph without Kuratowski subdivisions admits a
consistent two-sided assignment of its bridges. -/
theorem sideAssignment_of_no_kuratowski (C : Cycle G)
    (h5 : ¬ HasTopologicalMinor G GraphFormalization.K5)
    (h33 : ¬ HasTopologicalMinor G GraphFormalization.K33) :
    Nonempty C.SideAssignment := by
  rcases C.sideAssignment_or_kuratowski with h | h | h
  · exact h
  · exact (h5 h).elim
  · exact (h33 h).elim

end GraphFormalization.CycleBridge.Cycle

end
