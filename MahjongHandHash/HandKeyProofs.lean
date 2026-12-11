module

public import MahjongHandHash.HandKey
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public meta import MahjongHandHash.HandKey

@[expose] public section

namespace MahjongDomain

theorem tileAll_nodup : Tile.all.Nodup := by
  decide

theorem TileCounts.total_eq_tileAll_sum (counts : TileCounts) :
    counts.total = (Tile.all.map counts).sum := by
  unfold TileCounts.total
  change Tile.all.toFinset.sum counts = _
  exact (List.sum_toFinset counts tileAll_nodup).symm

theorem tile37All_nodup : Tile37.all.Nodup := by
  decide

theorem Tile37Counts.total_eq_tile37All_sum (counts : Tile37Counts) :
    counts.total = (Tile37.all.map counts).sum := by
  unfold Tile37Counts.total
  change Tile37.all.toFinset.sum counts = _
  exact (List.sum_toFinset counts tile37All_nodup).symm

theorem Tile37Counts.normalized_total (counts : Tile37Counts) :
    counts.normalized.total = counts.total := by
  have hperm :
      Tile37.all.Perm (Tile.all.map Tile37.normal ++ Suit.all.map Tile37.akaFive) := by
    decide
  have htotal :
      counts.total = (Tile.all.map (fun tile => counts (.normal tile))).sum +
        (Suit.all.map (fun suit => counts (.akaFive suit))).sum := by
    rw [Tile37Counts.total_eq_tile37All_sum]
    have h := (hperm.map counts).sum_eq
    simpa [List.map_append, List.map_map, List.sum_append, Function.comp_def] using h
  have hnormalized (tile : Tile) :
      counts.normalized tile = counts (.normal tile) +
        ∑ suit : Suit, if tile = Tile.suited suit 4 then counts (.akaFive suit) else 0 := by
    cases tile with
    | honor rank => simp [Tile37Counts.normalized]
    | suited suit rank =>
        by_cases h : rank.val = 4
        · have hrank : rank = 4 := Fin.ext h
          subst rank
          simp [Tile37Counts.normalized]
        · have hrank : rank ≠ 4 := fun eq => h (congrArg Fin.val eq)
          simp [Tile37Counts.normalized, h, hrank]
  unfold TileCounts.total
  simp_rw [hnormalized, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp only [Fintype.sum_ite_eq']
  rw [htotal]
  change (Tile.all.toFinset.sum fun tile => counts (.normal tile)) +
    (Suit.all.toFinset.sum fun suit => counts (.akaFive suit)) = _
  rw [← List.sum_toFinset _ tileAll_nodup]
  have hsuit : Suit.all.Nodup := by decide
  rw [← List.sum_toFinset _ hsuit]

private theorem list_sum_if_eq
    {α : Type} [DecidableEq α] (values : List α) (target : α)
    (weight : α → Nat) (hnodup : values.Nodup) (hmem : target ∈ values) :
    (values.map fun value =>
      if value = target then weight value else 0).sum = weight target := by
  induction values with
  | nil => simp at hmem
  | cons first rest ih =>
      rcases List.nodup_cons.mp hnodup with ⟨hnot, hrest⟩
      by_cases heq : first = target
      · subst first
        have hrestZero :
            (rest.map fun value =>
              if value = target then weight value else 0).sum = 0 := by
          apply List.sum_eq_zero
          intro value hvalue
          obtain ⟨item, hitem, rfl⟩ := List.mem_map.mp hvalue
          have hitemNe : item ≠ target := by
            intro heq
            apply hnot
            simpa [heq] using hitem
          simp [hitemNe]
        simp [hrestZero]
      · have hmemRest : target ∈ rest := by
          rcases List.mem_cons.mp hmem with heq' | hmemRest
          · exact (heq heq'.symm).elim
          · exact hmemRest
        have hsumRest := ih hrest hmemRest
        simp [heq, hsumRest]

private theorem list_zip_self_eq_map
    {α : Type} (values : List α) :
    values.zip values = values.map fun value => (value, value) := by
  induction values with
  | nil => rfl
  | cons head tail ih => simp [ih]

theorem countsFromDigits_tileAll_map (counts : TileCounts) :
    countsFromDigits (Tile.all.map counts) = counts := by
  funext target
  unfold countsFromDigits
  rw [TileCounts.ofList_apply]
  rw [List.count_flatMap]
  have hzip :
      Tile.all.zip (Tile.all.map counts) =
        Tile.all.map fun tile => (tile, counts tile) := by
    rw [List.zip_map_right, list_zip_self_eq_map]
    rfl
  rw [hzip]
  change (Tile.all.map fun tile =>
    List.count target (List.replicate (counts tile) tile)).sum = counts target
  simp only [List.count_replicate]
  simp only [beq_iff_eq]
  rw [list_sum_if_eq Tile.all target counts tileAll_nodup (Tile.mem_all target)]

theorem countsFromDigits_map_tileAll
    (digits : List Nat) (hlength : digits.length = Tile.all.length) :
    Tile.all.map (countsFromDigits digits) = digits := by
  let counts : TileCounts := fun tile => digits.getD (Tile.all.idxOf tile) 0
  have hmap : Tile.all.map counts = digits := by
    apply List.ext_getElem
    · simpa using hlength.symm
    · intro index hleft hright
      have htile : index < Tile.all.length := by simpa using hleft
      rw [List.getElem_map]
      change digits.getD (Tile.all.idxOf Tile.all[index]) 0 = digits[index]
      rw [tileAll_nodup.idxOf_getElem index htile,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hright]
      rfl
  have hcounts := countsFromDigits_tileAll_map counts
  rw [hmap] at hcounts
  rw [hcounts, hmap]

def boundedVectorCountRow (previous : List Nat) (maxTotal : Nat) : List Nat :=
  (List.range (maxTotal + 1)).map fun total =>
    (List.range 5).foldl
      (fun count digit =>
        count + if digit ≤ total then previous.getD (total - digit) 0 else 0)
      0

def boundedVectorCountTable (varCount maxTotal : Nat) : List Nat :=
  (List.range varCount).foldl
    (fun previous _ => boundedVectorCountRow previous maxTotal)
    ((List.range (maxTotal + 1)).map fun total => if total = 0 then 1 else 0)

def boundedVectorCountDP (varCount total : Nat) : Nat :=
  (boundedVectorCountTable varCount total).getD total 0

def fixedCombinationCountRow (previous : List Nat) (maxCount : Nat) : List Nat :=
  (List.range (maxCount + 1)).map fun count =>
    (List.range (count + 1)).foldl
      (fun total multiplicity =>
        total + previous.getD (count - multiplicity) 0)
      0

def fixedCombinationCountTable (shapeCount maxCount : Nat) : List Nat :=
  (List.range shapeCount).foldl
    (fun previous _ => fixedCombinationCountRow previous maxCount)
    ((List.range (maxCount + 1)).map fun count => if count = 0 then 1 else 0)

def fixedCombinationCountDP (shapeCount count : Nat) : Nat :=
  (fixedCombinationCountTable shapeCount count).getD count 0

def fixedWaysBlockSum (first remaining : Nat) : Nat :=
  if first ≥ 403 then 0
  else fixedWays first remaining + fixedWaysBlockSum (first + 1) remaining
termination_by 403 - first
decreasing_by omega

def fixedWaysPrefixSum (first stop remaining : Nat) : Nat :=
  if first < stop then
    fixedWays first remaining + fixedWaysPrefixSum (first + 1) stop remaining
  else 0
termination_by stop - first
decreasing_by omega

theorem except_bind_ok_inv
    {ε α β : Type} {result : β} (action : Except ε α)
    (next : α → Except ε β)
    (h : action.bind next = .ok result) :
    ∃ value, action = .ok value ∧ next value = .ok result := by
  cases action with
  | error error => simp [Except.bind] at h
  | ok value => exact ⟨value, rfl, by simpa [Except.bind] using h⟩

theorem meldedHandEncodeNat_success_valid
    (input : HandSnapshot) (rank : Nat)
    (h : meldedHandEncodeNat input = .ok rank) :
    input.validForKey37 = .ok () := by
  change input.validForKey37.bind (fun _ => rankValidHandSnapshot input) =
    .ok rank at h
  obtain ⟨_, hvalid, _⟩ :=
    except_bind_ok_inv input.validForKey37
      (fun _ => rankValidHandSnapshot input) h
  exact hvalid

theorem validForKey37_success_meld_count
    (input : HandSnapshot)
    (h : input.validForKey37 = .ok ()) :
    input.fixedMeldCount ≤ 4 := by
  by_contra hcount
  have htooMany : input.fixedMeldCount > 4 := Nat.lt_of_not_ge hcount
  simp [HandSnapshot.validForKey37, htooMany] at h

theorem validForKey37_success_hand_total
    (input : HandSnapshot)
    (h : input.validForKey37 = .ok ()) :
    input.standing.total = 13 - 3 * input.fixedMeldCount ∨
      input.standing.total = 14 - 3 * input.fixedMeldCount := by
  have hcount := validForKey37_success_meld_count input h
  have hcountGuard : ¬input.fixedMeldCount > 4 := by omega
  by_contra htotal
  have hbad :
      input.standing.total ≠ 13 - 3 * input.fixedMeldCount ∧
      input.standing.total ≠ 14 - 3 * input.fixedMeldCount := by
    constructor
    · intro heq
      exact htotal (.inl heq)
    · intro heq
      exact htotal (.inr heq)
  simp [HandSnapshot.validForKey37, hcountGuard, hbad] at h

theorem validForKey37_success_meld_composition
    (input : HandSnapshot)
    (h : input.validForKey37 = .ok ()) :
    input.hasValidMeldCompositions = true := by
  have hcount := validForKey37_success_meld_count input h
  have hcountGuard : ¬input.fixedMeldCount > 4 := by omega
  have htotal := validForKey37_success_hand_total input h
  have htotalGuard :
      ¬(input.standing.total ≠ 13 - 3 * input.fixedMeldCount ∧
        input.standing.total ≠ 14 - 3 * input.fixedMeldCount) := by
    rcases htotal with heq | heq <;> simp [heq]
  by_contra hcomposition
  have hfalse : input.hasValidMeldCompositions = false := by
    cases hvalue : input.hasValidMeldCompositions <;> simp_all
  simp [HandSnapshot.validForKey37, hcountGuard, htotalGuard, hfalse] at h

theorem validForKey37_success_standing_capacity
    (input : HandSnapshot) (tile : Tile37)
    (h : input.validForKey37 = .ok ()) :
    input.standing tile ≤ tile.capacity := by
  have hcount := validForKey37_success_meld_count input h
  have hcountGuard : ¬input.fixedMeldCount > 4 := by omega
  have htotal := validForKey37_success_hand_total input h
  have htotalGuard :
      ¬(input.standing.total ≠ 13 - 3 * input.fixedMeldCount ∧
        input.standing.total ≠ 14 - 3 * input.fixedMeldCount) := by
    rcases htotal with heq | heq <;> simp [heq]
  have hcomposition := validForKey37_success_meld_composition input h
  unfold HandSnapshot.validForKey37 at h
  simp [hcountGuard, htotalGuard, hcomposition] at h
  by_contra hcapacity
  have htooMany : tile.capacity < input.standing tile := by omega
  have hfind :
      Tile37.all.find? (fun candidate =>
        decide (candidate.capacity < input.standing candidate)) = none := by
    cases hresult : Tile37.all.find? (fun candidate =>
      decide (candidate.capacity < input.standing candidate)) with
    | none => rfl
    | some candidate => simp [hresult] at h
  have hnotFound := (List.find?_eq_none.mp hfind) tile (Tile37.mem_all tile)
  have hpredicate : decide (tile.capacity < input.standing tile) = true :=
    decide_eq_true htooMany
  exact hnotFound hpredicate

theorem validForKey37_success_physical_capacity
    (input : HandSnapshot) (tile : Tile37)
    (h : input.validForKey37 = .ok ()) :
    input.occupiedCounts tile ≤ tile.capacity := by
  have hcount := validForKey37_success_meld_count input h
  have hcountGuard : ¬input.fixedMeldCount > 4 := by omega
  have htotal := validForKey37_success_hand_total input h
  have htotalGuard :
      ¬(input.standing.total ≠ 13 - 3 * input.fixedMeldCount ∧
        input.standing.total ≠ 14 - 3 * input.fixedMeldCount) := by
    rcases htotal with heq | heq <;> simp [heq]
  have hcomposition := validForKey37_success_meld_composition input h
  have hstanding : ∀ candidate,
      input.standing candidate ≤ candidate.capacity :=
    fun candidate => validForKey37_success_standing_capacity input candidate h
  have hstandingFind :
      Tile37.all.find? (fun candidate =>
        decide (candidate.capacity < input.standing candidate)) = none :=
    (List.find?_eq_none).mpr fun candidate hmem hbad => by
      have hbad' : candidate.capacity < input.standing candidate :=
        of_decide_eq_true hbad
      exact Nat.not_lt_of_ge (hstanding candidate) hbad'
  unfold HandSnapshot.validForKey37 at h
  simp [hcountGuard, htotalGuard, hcomposition, hstandingFind] at h
  by_contra hcapacity
  have htooMany : tile.capacity < input.occupiedCounts tile := by omega
  have hfind :
      Tile37.all.find? (fun candidate =>
        decide (candidate.capacity < input.occupiedCounts candidate)) = none := by
    cases hresult : Tile37.all.find? (fun candidate =>
      decide (candidate.capacity < input.occupiedCounts candidate)) with
    | none => rfl
    | some candidate => simp [hresult] at h
  have hnotFound := (List.find?_eq_none.mp hfind) tile (Tile37.mem_all tile)
  have hpredicate : decide (tile.capacity < input.occupiedCounts tile) = true :=
    decide_eq_true htooMany
  exact hnotFound hpredicate

theorem validForKey37_of_conditions
    (input : HandSnapshot)
    (hcount : input.fixedMeldCount ≤ 4)
    (htotal :
      input.standing.total = 13 - 3 * input.fixedMeldCount ∨
      input.standing.total = 14 - 3 * input.fixedMeldCount)
    (hcomposition : input.hasValidMeldCompositions = true)
    (hstanding : ∀ tile, input.standing tile ≤ tile.capacity)
    (hphysical : ∀ tile, input.occupiedCounts tile ≤ tile.capacity) :
    input.validForKey37 = .ok () := by
  have hcountGuard : ¬input.fixedMeldCount > 4 := by omega
  have htotalGuard :
      ¬(input.standing.total ≠ 13 - 3 * input.fixedMeldCount ∧
        input.standing.total ≠ 14 - 3 * input.fixedMeldCount) := by
    rcases htotal with heq | heq <;> simp [heq]
  have hstandingFind :
      Tile37.all.find? (fun tile =>
        decide (tile.capacity < input.standing tile)) = none :=
    (List.find?_eq_none).mpr fun tile _ hbad => by
      exact Nat.not_lt_of_ge (hstanding tile) (of_decide_eq_true hbad)
  have hphysicalFind :
      Tile37.all.find? (fun tile =>
        decide (tile.capacity < input.occupiedCounts tile)) = none :=
    (List.find?_eq_none).mpr fun tile _ hbad => by
      exact Nat.not_lt_of_ge (hphysical tile) (of_decide_eq_true hbad)
  simp [HandSnapshot.validForKey37, hcountGuard, htotalGuard, hcomposition,
    hstandingFind, hphysicalFind]
  rfl

theorem validForKey37_iff_conditions (input : HandSnapshot) :
    input.validForKey37 = .ok () ↔
      input.fixedMeldCount ≤ 4 ∧
      (input.standing.total = 13 - 3 * input.fixedMeldCount ∨
       input.standing.total = 14 - 3 * input.fixedMeldCount) ∧
      input.hasValidMeldCompositions = true ∧
      (∀ tile, input.standing tile ≤ tile.capacity) ∧
      (∀ tile, input.occupiedCounts tile ≤ tile.capacity) := by
  constructor
  · intro h
    exact ⟨ validForKey37_success_meld_count input h
          , validForKey37_success_hand_total input h
          , validForKey37_success_meld_composition input h
          , fun tile => validForKey37_success_standing_capacity input tile h
          , fun tile => validForKey37_success_physical_capacity input tile h ⟩
  · rintro ⟨hcount, htotal, hcomposition, hstanding, hphysical⟩
    exact validForKey37_of_conditions input hcount htotal hcomposition
      hstanding hphysical

theorem HandSnapshot.same_iff_equivalent (left right : HandSnapshot) :
    left.same right = true ↔ left.Equivalent right := by
  unfold HandSnapshot.same HandSnapshot.Equivalent
  constructor
  · intro h
    rcases Bool.and_eq_true_iff.mp h with ⟨hcounts, hmelds⟩
    constructor
    · funext tile
      have htile := List.all_eq_true.mp hcounts tile (Tile37.mem_all tile)
      exact beq_iff_eq.mp htile
    · exact of_decide_eq_true hmelds
  · rintro ⟨hcounts, hmelds⟩
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply List.all_eq_true.mpr
      intro tile _
      simp [hcounts]
    · exact decide_eq_true hmelds

theorem HandSnapshot.same_refl (input : HandSnapshot) :
    input.same input = true := by
  apply (HandSnapshot.same_iff_equivalent input input).mpr
  exact ⟨rfl, List.Perm.refl _⟩

theorem HandSnapshot.occupiedCounts_perm
    (left right : HandSnapshot) (hstanding : left.standing = right.standing)
    (h : left.fixedMelds.Perm right.fixedMelds) :
    left.occupiedCounts = right.occupiedCounts := by
  funext tile
  change left.standing tile +
      left.fixedMelds.foldl (fun count meld => count + meld.occupiedCounts tile) 0 =
    right.standing tile +
      right.fixedMelds.foldl (fun count meld => count + meld.occupiedCounts tile) 0
  rw [hstanding]
  let op : Nat → FixedMeld → Nat :=
    fun count meld => count + meld.occupiedCounts tile
  have hop : RightCommutative op := by
    constructor
    intro count first second
    dsimp [op]
    omega
  have hfold : left.fixedMelds.foldl op 0 = right.fixedMelds.foldl op 0 :=
    List.Perm.foldl_eq (rcomm := hop) h 0
  exact congrArg (fun count => right.standing tile + count) hfold

theorem HandSnapshot.validMeldCompositions_perm
    (left right : HandSnapshot) (h : left.fixedMelds.Perm right.fixedMelds) :
    left.hasValidMeldCompositions = right.hasValidMeldCompositions := by
  unfold HandSnapshot.hasValidMeldCompositions
  exact List.Perm.all_eq h

theorem HandSnapshot.validForKey37_perm
    (left right : HandSnapshot) (h : left.Equivalent right) :
    left.validForKey37 = right.validForKey37 := by
  obtain ⟨hstanding, hmelds⟩ := h
  have hcount : left.fixedMeldCount = right.fixedMeldCount :=
    List.Perm.length_eq hmelds
  have hoccupied := HandSnapshot.occupiedCounts_perm left right hstanding hmelds
  have hcompositions :=
    HandSnapshot.validMeldCompositions_perm left right hmelds
  unfold HandSnapshot.validForKey37
  simp_rw [hcount, hstanding, hcompositions, hoccupied]

theorem HandSnapshot.Equivalent.symm {left right : HandSnapshot}
    (h : left.Equivalent right) : right.Equivalent left := by
  exact ⟨h.1.symm, h.2.symm⟩

theorem HandSnapshot.Equivalent.trans {left middle right : HandSnapshot}
    (hleft : left.Equivalent middle) (hright : middle.Equivalent right) :
    left.Equivalent right := by
  exact ⟨hleft.1.trans hright.1, hleft.2.trans hright.2⟩

theorem HandSnapshotKey37.keyMax_le_fixedKeyLimit :
    HandSnapshotKey37.keyMax ≤ fixedKeyLimit.toNat := by
  native_decide

theorem validateDecodedHandSnapshot_success_valid
    (input output : HandSnapshot)
    (h : validateDecodedHandSnapshot input = .ok output) :
    output = input ∧ output.validForKey37 = .ok () := by
  unfold validateDecodedHandSnapshot at h
  cases hvalid : input.validForKey37 with
  | error error => simp [hvalid] at h
  | ok valid =>
      simp [hvalid] at h
      cases h
      exact ⟨rfl, hvalid⟩

theorem meldedHandDecodeUnchecked_success_valid
    (key : Int) (output : HandSnapshot)
    (h : meldedHandDecodeUnchecked key = .ok output) :
    output.validForKey37 = .ok () := by
  change (meldedHandDecodeBeforeValidation key).bind
    validateDecodedHandSnapshot = .ok output at h
  obtain ⟨input, _, hvalidated⟩ :=
    except_bind_ok_inv (meldedHandDecodeBeforeValidation key)
      validateDecodedHandSnapshot h
  exact (validateDecodedHandSnapshot_success_valid input output hvalidated).2

theorem meldedHandDecodeBeforeValidation_success_range
    (key : Int) (output : HandSnapshot)
    (h : meldedHandDecodeBeforeValidation key = .ok output) :
    0 ≤ key ∧ key.toNat < HandSnapshotKey37.keyMax := by
  by_cases hbad : key < 0 ∨ key.toNat ≥ meldKeyMax * 216
  · simp [meldedHandDecodeBeforeValidation, hbad] at h
  · constructor
    · omega
    · apply Nat.lt_of_not_ge
      intro hge
      exact hbad (.inr (by simpa [HandSnapshotKey37.keyMax] using hge))

theorem meldedHandDecodeBeforeValidation_rejects_out_of_range
    (key : Int) (hbad : key < 0 ∨ key.toNat ≥ meldKeyMax * 216) :
    meldedHandDecodeBeforeValidation key =
      .error (.keyOutOfRange key) := by
  simp [meldedHandDecodeBeforeValidation, hbad]

theorem meldedHandDecodeUnchecked_success_range
    (key : Int) (output : HandSnapshot)
    (h : meldedHandDecodeUnchecked key = .ok output) :
    0 ≤ key ∧ key.toNat < HandSnapshotKey37.keyMax := by
  change (meldedHandDecodeBeforeValidation key).bind
    validateDecodedHandSnapshot = .ok output at h
  obtain ⟨decoded, hdecoded, _⟩ :=
    except_bind_ok_inv (meldedHandDecodeBeforeValidation key)
      validateDecodedHandSnapshot h
  exact meldedHandDecodeBeforeValidation_success_range key decoded hdecoded

theorem meldedHandDecodeUnchecked_rejects_out_of_range
    (key : Int) (hbad : key < 0 ∨ key.toNat ≥ meldKeyMax * 216) :
    meldedHandDecodeUnchecked key = .error (.keyOutOfRange key) := by
  change (meldedHandDecodeBeforeValidation key).bind
    validateDecodedHandSnapshot = .error (.keyOutOfRange key)
  rw [meldedHandDecodeBeforeValidation_rejects_out_of_range key hbad]
  rfl

set_option maxRecDepth 16384 in
theorem encodeRankedHandSnapshot_success_facts
    (input : HandSnapshot) (rank : Nat) (key : HandSnapshotKey37)
    (h : encodeRankedHandSnapshot input rank = .ok key) :
    rank ≤ fixedKeyLimit.toNat ∧
      ∃ decoded,
        HandSnapshotKey37.decode ⟨Int.ofNat rank⟩ = .ok decoded ∧
        decoded.same input = true ∧ key.value = Int.ofNat rank := by
  unfold encodeRankedHandSnapshot at h
  by_cases hlimit : rank > fixedKeyLimit.toNat
  · simp [hlimit] at h
  · simp only [ite_eq_right hlimit] at h
    cases hdecode : HandSnapshotKey37.decode ⟨Int.ofNat rank⟩ with
    | error error =>
        rw [hdecode] at h
        contradiction
    | ok decoded =>
        rw [hdecode] at h
        change (if decoded.same input = true then
          (Except.ok ⟨Int.ofNat rank⟩ : Except HandSnapshotKey37Error HandSnapshotKey37)
          else .error (.roundTripFailure (Int.ofNat rank))) = .ok key at h
        by_cases hsame : decoded.same input = true
        · rw [ite_eq_left hsame] at h
          refine ⟨by omega, decoded, rfl, hsame, ?_⟩
          cases h
          rfl
        · rw [ite_eq_right hsame] at h
          cases h

theorem HandSnapshotKey37.encode_success_facts
    (input : HandSnapshot) (key : HandSnapshotKey37)
    (h : HandSnapshotKey37.encode input = .ok key) :
    ∃ rank decoded,
      meldedHandEncodeNat input = .ok rank ∧
      key.value = Int.ofNat rank ∧
      HandSnapshotKey37.decode ⟨Int.ofNat rank⟩ = .ok decoded ∧
      decoded.same input = true ∧ rank ≤ fixedKeyLimit.toNat := by
  change (meldedHandEncodeNat input).bind
    (encodeRankedHandSnapshot input) = .ok key at h
  obtain ⟨rank, hrank, hranked⟩ :=
    except_bind_ok_inv (meldedHandEncodeNat input)
      (encodeRankedHandSnapshot input) h
  obtain ⟨hlimit, decoded, hdecode, hsame, hkey⟩ :=
    encodeRankedHandSnapshot_success_facts input rank key hranked
  exact ⟨rank, decoded, hrank, hkey, hdecode, hsame, hlimit⟩

theorem HandSnapshotKey37.encode_success_decode
    (input : HandSnapshot) (key : HandSnapshotKey37)
    (h : HandSnapshotKey37.encode input = .ok key) :
    ∃ decoded,
      HandSnapshotKey37.decode key = .ok decoded ∧
      input.Equivalent decoded := by
  obtain ⟨rank, decoded, _, hkey, hdecode, hsame, _⟩ :=
    HandSnapshotKey37.encode_success_facts input key h
  have hkey_eq : key = ⟨Int.ofNat rank⟩ := by
    cases key
    exact congrArg HandSnapshotKey37.mk hkey
  refine ⟨decoded, ?_, ?_⟩
  · rw [hkey_eq]
    exact hdecode
  · rcases (HandSnapshot.same_iff_equivalent decoded input).mp hsame with
      ⟨hstanding, hmelds⟩
    exact ⟨hstanding.symm, hmelds.symm⟩

theorem HandSnapshotKey37.encode_success_valid
    (input : HandSnapshot) (key : HandSnapshotKey37)
    (h : HandSnapshotKey37.encode input = .ok key) :
    input.validForKey37 = .ok () := by
  obtain ⟨rank, _, hrank, _, _, _, _⟩ :=
    HandSnapshotKey37.encode_success_facts input key h
  exact meldedHandEncodeNat_success_valid input rank hrank

theorem HandSnapshotKey37.encode_injective_on_success
    (left right : HandSnapshot) (key : HandSnapshotKey37)
    (hleft : HandSnapshotKey37.encode left = .ok key)
    (hright : HandSnapshotKey37.encode right = .ok key) :
    left.Equivalent right := by
  obtain ⟨leftDecoded, hleftDecode, hleftEquivalent⟩ :=
    HandSnapshotKey37.encode_success_decode left key hleft
  obtain ⟨rightDecoded, hrightDecode, hrightEquivalent⟩ :=
    HandSnapshotKey37.encode_success_decode right key hright
  have hdecoded : leftDecoded = rightDecoded := by
    have hresults : Except.ok leftDecoded = Except.ok rightDecoded :=
      hleftDecode.symm.trans hrightDecode
    exact Except.ok.inj hresults
  rw [← hdecoded] at hrightEquivalent
  exact HandSnapshot.Equivalent.trans hleftEquivalent
    (HandSnapshot.Equivalent.symm hrightEquivalent)

theorem reencodeDecodedHandSnapshot_success_same
    (key : HandSnapshotKey37) (decoded output : HandSnapshot)
    (h : reencodeDecodedHandSnapshot key decoded = .ok output) :
    output = decoded := by
  unfold reencodeDecodedHandSnapshot at h
  cases hencoded : meldedHandEncodeNat decoded with
  | error error => simp [hencoded] at h
  | ok encoded =>
      by_cases hkey : encoded = key.value.toNat
      · simp [hencoded, hkey] at h
        cases h
        rfl
      · simp [hencoded, hkey] at h

theorem reencodeDecodedHandSnapshot_success_facts
    (key : HandSnapshotKey37) (decoded output : HandSnapshot)
    (h : reencodeDecodedHandSnapshot key decoded = .ok output) :
    output = decoded ∧
      meldedHandEncodeNat output = .ok key.value.toNat := by
  have hsame :=
    reencodeDecodedHandSnapshot_success_same key decoded output h
  constructor
  · exact hsame
  · rw [hsame]
    unfold reencodeDecodedHandSnapshot at h
    cases hencoded : meldedHandEncodeNat decoded with
    | error error => simp [hencoded] at h
    | ok encoded =>
        by_cases hkey : encoded = key.value.toNat
        · simp [hencoded, hkey] at h
          simp [hkey]
        · simp [hencoded, hkey] at h

theorem decodeHandSnapshotChecked_success_valid
    (key : HandSnapshotKey37) (output : HandSnapshot)
    (h : decodeHandSnapshotChecked key = .ok output) :
    output.validForKey37 = .ok () := by
  change (meldedHandDecodeUnchecked key.value).bind
    (reencodeDecodedHandSnapshot key) = .ok output at h
  obtain ⟨decoded, hdecoded, hcanonical⟩ :=
    except_bind_ok_inv (meldedHandDecodeUnchecked key.value)
      (reencodeDecodedHandSnapshot key) h
  rw [reencodeDecodedHandSnapshot_success_same key decoded output hcanonical]
  exact meldedHandDecodeUnchecked_success_valid key.value decoded hdecoded

theorem decodeHandSnapshotChecked_rejects_unchecked_error
    (key : HandSnapshotKey37) (error : HandSnapshotKey37Error)
    (h : meldedHandDecodeUnchecked key.value = .error error) :
    decodeHandSnapshotChecked key = .error error := by
  change (meldedHandDecodeUnchecked key.value).bind
    (reencodeDecodedHandSnapshot key) = .error error
  rw [h]
  rfl

theorem decodeHandSnapshotChecked_success_unchecked
    (key : HandSnapshotKey37) (output : HandSnapshot)
    (h : decodeHandSnapshotChecked key = .ok output) :
    ∃ decoded,
      meldedHandDecodeUnchecked key.value = .ok decoded ∧ output = decoded := by
  change (meldedHandDecodeUnchecked key.value).bind
    (reencodeDecodedHandSnapshot key) = .ok output at h
  obtain ⟨decoded, hdecoded, hcanonical⟩ :=
    except_bind_ok_inv (meldedHandDecodeUnchecked key.value)
      (reencodeDecodedHandSnapshot key) h
  exact ⟨decoded, hdecoded,
    reencodeDecodedHandSnapshot_success_same key decoded output hcanonical⟩

theorem HandSnapshotKey37.decode_success_valid
    (key : HandSnapshotKey37) (output : HandSnapshot)
    (h : HandSnapshotKey37.decode key = .ok output) :
    output.validForKey37 = .ok () := by
  unfold HandSnapshotKey37.decode at h
  split at h
  · contradiction
  · exact decodeHandSnapshotChecked_success_valid key output h

theorem HandSnapshotKey37.decode_success_unchecked
    (key : HandSnapshotKey37) (output : HandSnapshot)
    (h : HandSnapshotKey37.decode key = .ok output) :
    ∃ decoded,
      meldedHandDecodeUnchecked key.value = .ok decoded ∧ output = decoded := by
  unfold HandSnapshotKey37.decode at h
  split at h
  · contradiction
  · exact decodeHandSnapshotChecked_success_unchecked key output h

theorem decodeHandSnapshotChecked_success_reencodes
    (key : HandSnapshotKey37) (output : HandSnapshot)
    (h : decodeHandSnapshotChecked key = .ok output) :
    meldedHandEncodeNat output = .ok key.value.toNat := by
  change (meldedHandDecodeUnchecked key.value).bind
    (reencodeDecodedHandSnapshot key) = .ok output at h
  obtain ⟨decoded, _, hcanonical⟩ :=
    except_bind_ok_inv (meldedHandDecodeUnchecked key.value)
      (reencodeDecodedHandSnapshot key) h
  exact (reencodeDecodedHandSnapshot_success_facts key decoded output hcanonical).2

theorem HandSnapshotKey37.decode_success_reencodes
    (key : HandSnapshotKey37) (output : HandSnapshot)
    (h : HandSnapshotKey37.decode key = .ok output) :
    meldedHandEncodeNat output = .ok key.value.toNat := by
  unfold HandSnapshotKey37.decode at h
  split at h
  · contradiction
  · exact decodeHandSnapshotChecked_success_reencodes key output h

theorem decodeHandSnapshotChecked_success_range
    (key : HandSnapshotKey37) (output : HandSnapshot)
    (h : decodeHandSnapshotChecked key = .ok output) :
    0 ≤ key.value ∧ key.value.toNat < HandSnapshotKey37.keyMax := by
  obtain ⟨decoded, hdecoded, _⟩ :=
    decodeHandSnapshotChecked_success_unchecked key output h
  exact meldedHandDecodeUnchecked_success_range key.value decoded hdecoded

theorem HandSnapshotKey37.decode_success_range
    (key : HandSnapshotKey37) (output : HandSnapshot)
    (h : HandSnapshotKey37.decode key = .ok output) :
    0 ≤ key.value ∧ key.value.toNat < HandSnapshotKey37.keyMax := by
  unfold HandSnapshotKey37.decode at h
  split at h
  · contradiction
  · exact decodeHandSnapshotChecked_success_range key output h

theorem HandSnapshotKey37.decode_rejects_keyMax :
    HandSnapshotKey37.decode ⟨Int.ofNat HandSnapshotKey37.keyMax⟩ =
      .error (.keyOutOfRange (Int.ofNat HandSnapshotKey37.keyMax)) := by
  let key : Int := Int.ofNat HandSnapshotKey37.keyMax
  have hbad : key < 0 ∨ key.toNat ≥ meldKeyMax * 216 := by
    right
    change (↑HandSnapshotKey37.keyMax : Int).toNat ≥ meldKeyMax * 216
    rw [Int.toNat_natCast, HandSnapshotKey37.keyMax]
  have hunchecked :=
    meldedHandDecodeUnchecked_rejects_out_of_range key hbad
  have hchecked :=
    decodeHandSnapshotChecked_rejects_unchecked_error
      ⟨key⟩ (.keyOutOfRange key) hunchecked
  have hfixed : fixedKeyLimit = Int.ofNat fixedKeyLimit.toNat := by
    have hnonneg : 0 ≤ fixedKeyLimit := by decide
    exact (Int.toNat_of_nonneg hnonneg).symm
  have hlimit : Int.ofNat HandSnapshotKey37.keyMax ≤ fixedKeyLimit := by
    rw [hfixed]
    exact Int.ofNat_le.mpr HandSnapshotKey37.keyMax_le_fixedKeyLimit
  have hguard :
      ¬(Int.ofNat HandSnapshotKey37.keyMax < 0 ∨
        Int.ofNat HandSnapshotKey37.keyMax > fixedKeyLimit) := by
    simp only [not_or, not_lt]
    exact ⟨Int.natCast_nonneg _, hlimit⟩
  unfold HandSnapshotKey37.decode
  change (if key < 0 ∨ key > fixedKeyLimit then
    .error (.keyOutOfRange key)
    else decodeHandSnapshotChecked ⟨key⟩) =
    .error (.keyOutOfRange key)
  rw [ite_eq_right hguard]
  simpa [key] using hchecked

theorem HandSnapshotKey37.decode_rejects_negative
    (value : Int) (hnegative : value < 0) :
    HandSnapshotKey37.decode ⟨value⟩ =
      .error (.keyOutOfRange value) := by
  unfold HandSnapshotKey37.decode
  change (if value < 0 ∨ value > fixedKeyLimit then
    .error (.keyOutOfRange value)
    else decodeHandSnapshotChecked ⟨value⟩) =
    .error (.keyOutOfRange value)
  rw [ite_eq_left (Or.inl hnegative)]

theorem HandSnapshotKey37.decode_rejects_above_fixedKeyLimit
    (value : Int) (habove : value > fixedKeyLimit) :
    HandSnapshotKey37.decode ⟨value⟩ =
      .error (.keyOutOfRange value) := by
  unfold HandSnapshotKey37.decode
  change (if value < 0 ∨ value > fixedKeyLimit then
    .error (.keyOutOfRange value)
    else decodeHandSnapshotChecked ⟨value⟩) =
    .error (.keyOutOfRange value)
  rw [ite_eq_left (Or.inr habove)]

theorem HandSnapshotKey37.decode_success_encodes
    (key : HandSnapshotKey37) (output : HandSnapshot)
    (h : HandSnapshotKey37.decode key = .ok output) :
    HandSnapshotKey37.encode output = .ok key := by
  have hrange := HandSnapshotKey37.decode_success_range key output h
  have hcanonical := HandSnapshotKey37.decode_success_reencodes key output h
  have hvalue : key.value = Int.ofNat key.value.toNat :=
    (Int.toNat_of_nonneg hrange.1).symm
  have hkey : (⟨Int.ofNat key.value.toNat⟩ : HandSnapshotKey37) = key := by
    cases key with
    | mk value =>
        exact congrArg HandSnapshotKey37.mk hvalue.symm
  have hdecoded :
      HandSnapshotKey37.decode ⟨Int.ofNat key.value.toNat⟩ = .ok output := by
    rw [hkey]
    exact h
  have hrankBound : key.value.toNat ≤ fixedKeyLimit.toNat := by
    have hmax := HandSnapshotKey37.keyMax_le_fixedKeyLimit
    omega
  have hranked :
      encodeRankedHandSnapshot output key.value.toNat = .ok key := by
    unfold encodeRankedHandSnapshot
    have hlimit : ¬key.value.toNat > fixedKeyLimit.toNat := by omega
    rw [ite_eq_right hlimit]
    simp only [hdecoded, HandSnapshot.same_refl]
    exact congrArg Except.ok hkey
  change (meldedHandEncodeNat output).bind
    (encodeRankedHandSnapshot output) = .ok key
  rw [hcanonical]
  exact hranked

theorem HandSnapshotKey37.encode_success_key_range
    (input : HandSnapshot) (key : HandSnapshotKey37)
    (h : HandSnapshotKey37.encode input = .ok key) :
    0 ≤ key.value ∧ key.value < Int.ofNat HandSnapshotKey37.keyMax := by
  obtain ⟨rank, decoded, _, hkey, hdecode, _, _⟩ :=
    HandSnapshotKey37.encode_success_facts input key h
  have hrange := HandSnapshotKey37.decode_success_range
    ⟨Int.ofNat rank⟩ decoded hdecode
  rw [hkey]
  constructor
  · exact Int.natCast_nonneg _
  · exact Int.ofNat_lt.mpr (by simpa using hrange.2)

theorem fixedMeld_ofIndex_all_indices_roundtrip :
    (List.range 403).all (fun index =>
      (FixedMeld.ofIndex index).map FixedMeld.index == some index) = true := by
  native_decide

private def relativeCallerList : List RelativeCaller :=
  [.shimocha, .toimen, .kamicha]

private def fixedMeldShapeList : List FixedMeldShape :=
  ([Suit.man, .pin, .sou].flatMap fun suit =>
    (List.finRange 7).flatMap fun start =>
      (List.finRange 3).map fun offset =>
        FixedMeldShape.chi ⟨suit, start⟩ offset) ++
  (Tile.all.flatMap fun tile =>
    relativeCallerList.map (FixedMeldShape.pon tile)) ++
  (Tile.all.flatMap fun tile =>
    relativeCallerList.map (FixedMeldShape.daiminkan tile)) ++
  (Tile.all.flatMap fun tile =>
    relativeCallerList.map (FixedMeldShape.kakan tile)) ++
  (Tile.all.map FixedMeldShape.ankan)

private theorem fixedMeldShape_mem_list (shape : FixedMeldShape) :
    shape ∈ fixedMeldShapeList := by
  cases shape with
  | chi sequence offset =>
      cases sequence with
      | mk suit start =>
          cases suit <;> simp [fixedMeldShapeList, List.mem_finRange]
  | pon tile caller =>
      cases caller <;> simp [fixedMeldShapeList, relativeCallerList, Tile.mem_all]
  | daiminkan tile caller =>
      cases caller <;> simp [fixedMeldShapeList, relativeCallerList, Tile.mem_all]
  | kakan tile caller =>
      cases caller <;> simp [fixedMeldShapeList, relativeCallerList, Tile.mem_all]
  | ankan tile =>
      simp [fixedMeldShapeList, Tile.mem_all]

private instance : Fintype FixedMeldShape :=
  Fintype.ofList fixedMeldShapeList fixedMeldShape_mem_list

theorem FixedMeldShape.index_injective :
    Function.Injective FixedMeldShape.index := by
  native_decide

theorem fixedMeld_ofIndex_shape_roundtrip (shape : FixedMeldShape) :
    (FixedMeld.ofIndex shape.index).map FixedMeld.shape = some shape := by
  revert shape
  native_decide

theorem fixedMeld_ofIndex_ofShape_roundtrip (shape : FixedMeldShape) :
    FixedMeld.ofIndex shape.index = some (FixedMeld.ofShape shape) := by
  revert shape
  native_decide

theorem FixedMeldShape.index_lt_403 (shape : FixedMeldShape) :
    shape.index < 403 := by
  cases shape with
  | chi sequence calledOffset =>
      cases sequence with
      | mk suit start =>
          cases suit <;> simp [FixedMeldShape.index] <;> omega
  | pon tile caller =>
      cases caller <;> simp [FixedMeldShape.index, RelativeCaller.index] <;> omega
  | daiminkan tile caller =>
      cases caller <;> simp [FixedMeldShape.index, RelativeCaller.index] <;> omega
  | kakan tile caller =>
      cases caller <;> simp [FixedMeldShape.index, RelativeCaller.index] <;> omega
  | ankan tile =>
      cases tile <;> simp [FixedMeldShape.index, Tile.index] <;> omega

theorem meldKeyOffset_thirteen_fourteen_step (meldCount : Nat) :
    meldKeyOffset (meldCount + 1) false =
      meldKeyOffset meldCount false +
        countDigitsExactly Tile.all (13 - 3 * meldCount) * fixedComboCount meldCount +
        countDigitsExactly Tile.all (14 - 3 * meldCount) * fixedComboCount meldCount := by
  simp [meldKeyOffset, List.range_succ, List.foldl_append, Nat.add_assoc]

theorem meldKeyOffset_fourteen_starts_after_thirteen (meldCount : Nat) :
    meldKeyOffset meldCount true =
      meldKeyOffset meldCount false +
        countDigitsExactly Tile.all (13 - 3 * meldCount) * fixedComboCount meldCount := by
  simp [meldKeyOffset]

theorem meldKeyOffset_next_starts_after_fourteen (meldCount : Nat) :
    meldKeyOffset (meldCount + 1) false =
      meldKeyOffset meldCount true +
        countDigitsExactly Tile.all (14 - 3 * meldCount) * fixedComboCount meldCount := by
  rw [meldKeyOffset_thirteen_fourteen_step,
    meldKeyOffset_fourteen_starts_after_thirteen]

theorem meldKeyMax_eq_after_all_meld_counts :
    meldKeyMax = meldKeyOffset 5 false := by
  simp [meldKeyMax, meldKeyOffset]

theorem redLocation_lt_six
    (input : HandSnapshot) (melds : List FixedMeld) (suit : Suit)
    (hmelds : melds.length ≤ 4) :
    redLocation input melds suit < 6 := by
  unfold redLocation
  split
  · omega
  · split
    · rename_i index hindex
      have hindexBound := (List.findIdx?_eq_some_iff_findIdx_eq.mp hindex).1
      omega
    · omega

theorem redLocation_composition_lt_216
    (input : HandSnapshot) (melds : List FixedMeld)
    (hmelds : melds.length ≤ 4) :
    redLocation input melds .man +
      6 * redLocation input melds .pin +
      36 * redLocation input melds .sou < 216 := by
  have hman := redLocation_lt_six input melds .man hmelds
  have hpin := redLocation_lt_six input melds .pin hmelds
  have hsou := redLocation_lt_six input melds .sou hmelds
  omega

theorem redLocation_composition_injective
    (man₁ pin₁ sou₁ man₂ pin₂ sou₂ : Nat)
    (hman₁ : man₁ < 6) (hpin₁ : pin₁ < 6)
    (hman₂ : man₂ < 6) (hpin₂ : pin₂ < 6)
    (hpacked : man₁ + 6 * pin₁ + 36 * sou₁ =
      man₂ + 6 * pin₂ + 36 * sou₂) :
    man₁ = man₂ ∧ pin₁ = pin₂ ∧ sou₁ = sou₂ := by
  omega

theorem baseRed_injective
    (base₁ base₂ red₁ red₂ : Nat)
    (hred₁ : red₁ < 216) (hred₂ : red₂ < 216)
    (hpacked : base₁ * 216 + red₁ = base₂ * 216 + red₂) :
    base₁ = base₂ ∧ red₁ = red₂ := by
  omega

theorem applyRedLocation_hand_redLocation
    (input : HandSnapshot) (suit : Suit)
    (hnormal : input.standing (.normal (.suited suit ⟨4, by decide⟩)) > 0) :
    ∃ output,
      applyRedLocation input suit 1 = .ok output ∧
      redLocation output output.fixedMelds suit = 1 := by
  let normal := Tile37.normal (.suited suit ⟨4, by decide⟩)
  let output : HandSnapshot :=
    { input with standing := fun tile =>
        if tile == normal then input.standing tile - 1
        else if tile == .akaFive suit then 1
        else input.standing tile }
  refine ⟨output, ?_, ?_⟩
  · simp [applyRedLocation, output, normal]
    split
    · simp_all
    · rfl
  · simp [redLocation, output, normal]

theorem redLocation_hand_restore
    (input : HandSnapshot) (suit : Suit)
    (hred : input.standing (.akaFive suit) = 1) :
    let normal := Tile37.normal (.suited suit ⟨4, by decide⟩)
    let ordinary : HandSnapshot :=
      { input with standing := fun tile =>
          if tile == normal then input.standing normal + 1
          else if tile == .akaFive suit then 0
          else input.standing tile }
    redLocation input input.fixedMelds suit = 1 ∧
      applyRedLocation ordinary suit
        (redLocation input input.fixedMelds suit) = .ok input := by
  dsimp only
  have hlocation : redLocation input input.fixedMelds suit = 1 := by
    simp [redLocation, hred]
  refine ⟨hlocation, ?_⟩
  rw [hlocation]
  simp [applyRedLocation]
  congr 1
  congr 1
  funext tile
  by_cases hnormal : tile = .normal (.suited suit ⟨4, by decide⟩)
  · subst tile
    simp
  · by_cases haka : tile = .akaFive suit
    · subst tile
      simp [hred]
    · have hnormal' : tile ≠ .normal (.suited suit 4) := by
        simpa using hnormal
      simp [hnormal', haka]

private theorem findIdx_set_first
    {α : Type} (p : α → Bool) (items : List α) (index : Nat) (item : α)
    (hindex : index < items.length) (hitem : p item = true)
    (hbefore : ∀ i < index, ∀ value, items[i]? = some value → p value = false) :
    (items.set index item).findIdx? p = some index := by
  induction items generalizing index with
  | nil => simp at hindex
  | cons head tail ih =>
      cases index with
      | zero => simp [List.findIdx?_cons, hitem]
      | succ index =>
          have hhead : p head = false := hbefore 0 (by omega) head (by simp)
          have htailBefore :
              ∀ i < index, ∀ value, tail[i]? = some value → p value = false := by
            intro i hi value hget
            exact hbefore (i + 1) (by omega) value (by simpa using hget)
          have htail := ih index (by simpa using hindex) htailBefore
          simp [List.findIdx?_cons, hhead, htail]

theorem applyRedLocation_meld_redLocation
    (input : HandSnapshot) (suit : Suit) (index : Nat) (meld : FixedMeld)
    (hget : input.fixedMelds[index]? = some meld)
    (hnormal : meld.tiles.count (.normal (.suited suit ⟨4, by decide⟩)) > 0)
    (hnoStandingRed : input.standing (.akaFive suit) = 0)
    (hbefore : ∀ i < index, ∀ earlier, input.fixedMelds[i]? = some earlier →
      earlier.tiles.count (.akaFive suit) = 0) :
    ∃ output,
      applyRedLocation input suit (index + 2) = .ok output ∧
      redLocation output output.fixedMelds suit = index + 2 := by
  let normal := Tile37.normal (.suited suit ⟨4, by decide⟩)
  let redMeld : FixedMeld :=
    { meld with tiles := .cons (.akaFive suit) (meld.tiles.erase normal) }
  let output : HandSnapshot :=
    { input with fixedMelds := input.fixedMelds.set index redMeld }
  have hnormalMem : normal ∈ meld.tiles := Multiset.count_pos.mp hnormal
  have hnormalMem' : Tile37.normal (.suited suit 4) ∈ meld.tiles := by
    simpa [normal] using hnormalMem
  have hindex : index < input.fixedMelds.length :=
    (List.getElem?_eq_some_iff.mp hget).choose
  have hred : redMeld.tiles.count (.akaFive suit) > 0 := by
    simp [redMeld]
  have hfirst :
      (input.fixedMelds.set index redMeld).findIdx?
        (fun m => m.tiles.count (.akaFive suit) > 0) = some index := by
    apply findIdx_set_first _ _ _ _ hindex
    · simpa using hred
    · intro i hi value hvalue
      simp [hbefore i hi value hvalue]
  refine ⟨output, ?_, ?_⟩
  · simp [applyRedLocation, hget, hnormalMem', output, redMeld, normal]
    rfl
  · simp [redLocation, output, hnoStandingRed, hfirst]

private theorem list_set_getElem?_self
    {α : Type} (items : List α) (index : Nat) (item : α)
    (hget : items[index]? = some item) :
    items.set index item = items := by
  induction items generalizing index with
  | nil => simp at hget
  | cons head tail ih =>
      cases index with
      | zero =>
          have heq : head = item := by simpa using hget
          subst item
          rfl
      | succ index =>
          simp only [List.getElem?_cons_succ] at hget
          simp [ih index hget]

theorem applyRedLocation_meld_restore
    (input : HandSnapshot) (suit : Suit) (index : Nat) (meld : FixedMeld)
    (hget : input.fixedMelds[index]? = some meld)
    (hred : meld.tiles.count (.akaFive suit) > 0) :
    let normal := Tile37.normal (.suited suit ⟨4, by decide⟩)
    let ordinaryMeld : FixedMeld :=
      { meld with tiles := .cons normal (meld.tiles.erase (.akaFive suit)) }
    let ordinary : HandSnapshot :=
      { input with fixedMelds := input.fixedMelds.set index ordinaryMeld }
    applyRedLocation ordinary suit (index + 2) = .ok input := by
  dsimp only
  have hindex : index < input.fixedMelds.length :=
    (List.getElem?_eq_some_iff.mp hget).choose
  have hredMem : Tile37.akaFive suit ∈ meld.tiles := Multiset.count_pos.mp hred
  have hrestore := Multiset.cons_erase hredMem
  have hset := list_set_getElem?_self input.fixedMelds index meld hget
  simp [applyRedLocation, hindex, Multiset.erase_cons_head,
    hrestore, List.set_set, hset]
  rfl

theorem replaceNormalWithRed_preserves_normalized
    (tiles : Multiset Tile37) (suit : Suit)
    (hnormal : Tile37.normal (.suited suit ⟨4, by decide⟩) ∈ tiles) :
    (Multiset.cons (.akaFive suit)
      (tiles.erase (.normal (.suited suit ⟨4, by decide⟩)))).map
        Tile37.normalized = tiles.map Tile37.normalized := by
  have hrestore := Multiset.cons_erase hnormal
  calc
    _ = (Multiset.cons (.normal (.suited suit ⟨4, by decide⟩))
      (tiles.erase (.normal (.suited suit ⟨4, by decide⟩)))).map
        Tile37.normalized := by simp [Tile37.normalized]
    _ = tiles.map Tile37.normalized := by rw [hrestore]

theorem replaceRedWithNormal_preserves_normalized
    (tiles : Multiset Tile37) (suit : Suit)
    (hred : Tile37.akaFive suit ∈ tiles) :
    (Multiset.cons (.normal (.suited suit ⟨4, by decide⟩))
      (tiles.erase (.akaFive suit))).map Tile37.normalized =
        tiles.map Tile37.normalized := by
  have hrestore := Multiset.cons_erase hred
  calc
    _ = (Multiset.cons (.akaFive suit) (tiles.erase (.akaFive suit))).map
      Tile37.normalized := by simp [Tile37.normalized]
    _ = tiles.map Tile37.normalized := by rw [hrestore]

theorem redLocation_meld_restore
    (input : HandSnapshot) (suit : Suit) (index : Nat) (meld : FixedMeld)
    (hget : input.fixedMelds[index]? = some meld)
    (hred : meld.tiles.count (.akaFive suit) > 0)
    (hnoStandingRed : input.standing (.akaFive suit) = 0)
    (hbefore : ∀ i < index, ∀ earlier, input.fixedMelds[i]? = some earlier →
      earlier.tiles.count (.akaFive suit) = 0) :
    let normal := Tile37.normal (.suited suit ⟨4, by decide⟩)
    let ordinaryMeld : FixedMeld :=
      { meld with tiles := .cons normal (meld.tiles.erase (.akaFive suit)) }
    let ordinary : HandSnapshot :=
      { input with fixedMelds := input.fixedMelds.set index ordinaryMeld }
    redLocation input input.fixedMelds suit = index + 2 ∧
      applyRedLocation ordinary suit (redLocation input input.fixedMelds suit) =
        .ok input ∧
      ordinaryMeld.tiles.map Tile37.normalized =
        meld.tiles.map Tile37.normalized := by
  dsimp only
  have hindex : index < input.fixedMelds.length :=
    (List.getElem?_eq_some_iff.mp hget).choose
  have hfirst :
      input.fixedMelds.findIdx?
        (fun m => m.tiles.count (.akaFive suit) > 0) = some index := by
    rw [← list_set_getElem?_self input.fixedMelds index meld hget]
    apply findIdx_set_first _ _ _ _ hindex
    · simpa using hred
    · intro i hi value hvalue
      simp [hbefore i hi value hvalue]
  have hlocation : redLocation input input.fixedMelds suit = index + 2 := by
    simp [redLocation, hnoStandingRed, hfirst]
  refine ⟨hlocation, ?_, ?_⟩
  · rw [hlocation]
    exact applyRedLocation_meld_restore input suit index meld hget hred
  · exact replaceRedWithNormal_preserves_normalized meld.tiles suit
      (Multiset.count_pos.mp hred)

theorem applyRedLocation_single_meld_redLocation
    (input : HandSnapshot) (meld : FixedMeld) (suit : Suit)
    (hnormal :
      meld.tiles.count
        (.normal (.suited suit ⟨4, by decide⟩)) > 0)
    (hnoRed : meld.tiles.count (.akaFive suit) = 0)
    (hnoStandingRed : input.standing (.akaFive suit) = 0) :
    ∃ output,
      applyRedLocation { input with fixedMelds := [meld] } suit 2 =
        .ok output ∧
      redLocation output output.fixedMelds suit = 2 := by
  let base : HandSnapshot := { input with fixedMelds := [meld] }
  let normal := Tile37.normal (.suited suit ⟨4, by decide⟩)
  let redMeld : FixedMeld :=
    { meld with tiles := .cons (.akaFive suit) (meld.tiles.erase normal) }
  let output : HandSnapshot := { base with fixedMelds := [redMeld] }
  have hnormalMem :
      Tile37.normal (.suited suit ⟨4, by decide⟩) ∈ meld.tiles :=
    Multiset.count_pos.mp hnormal
  have hnormalMem' :
      Tile37.normal (.suited suit 4) ∈ meld.tiles := by
    simpa using hnormalMem
  refine ⟨output, ?_, ?_⟩
  · simp [applyRedLocation, base, redMeld, output, normal, hnormalMem']
    rfl
  · simp [redLocation, base, redMeld, output, normal, hnoStandingRed,
      hnoRed]

theorem applyRedLocation_zero_identity (input : HandSnapshot) (suit : Suit) :
    applyRedLocation input suit 0 = .ok input := by
  rfl

theorem applyRedLocation_preserves_other_red
    (input output : HandSnapshot) (suit other : Suit) (location : Nat)
    (hother : other ≠ suit)
    (happly : applyRedLocation input suit location = .ok output) :
    output.standing (.akaFive other) = input.standing (.akaFive other) ∧
      output.fixedMelds.map (fun meld => meld.tiles.count (.akaFive other)) =
        input.fixedMelds.map (fun meld => meld.tiles.count (.akaFive other)) := by
  by_cases hzero : location = 0
  · subst location
    simp [applyRedLocation] at happly
    change Except.ok _ = Except.ok output at happly
    cases happly
    exact ⟨rfl, rfl⟩
  by_cases hone : location = 1
  · subst location
    by_cases hcount : input.standing (.normal (.suited suit 4)) = 0
    · simp [applyRedLocation, hcount] at happly
    · simp [applyRedLocation, hcount] at happly
      change Except.ok _ = Except.ok output at happly
      cases happly
      simp [hother]
  · cases hget : input.fixedMelds[location - 2]? with
    | none => simp [applyRedLocation, hzero, hone, hget] at happly
    | some meld =>
        by_cases hcount : meld.tiles.count (.normal (.suited suit 4)) = 0
        · simp [applyRedLocation, hzero, hone, hget, hcount] at happly
        · simp [applyRedLocation, hzero, hone, hget, hcount] at happly
          change Except.ok _ = Except.ok output at happly
          cases happly
          simp [List.map_set, Multiset.count_erase_of_ne, hother]
          apply list_set_getElem?_self
          simpa using congrArg
            (Option.map (fun m : FixedMeld => m.tiles.count (.akaFive other))) hget

theorem applyRedLocation_preserves_other_redLocation
    (input output : HandSnapshot) (suit other : Suit) (location : Nat)
    (hother : other ≠ suit)
    (happly : applyRedLocation input suit location = .ok output) :
    redLocation output output.fixedMelds other =
      redLocation input input.fixedMelds other := by
  obtain ⟨hstanding, hmelds⟩ :=
    applyRedLocation_preserves_other_red input output suit other location hother happly
  have hfind :
      output.fixedMelds.findIdx? (fun meld => meld.tiles.count (.akaFive other) > 0) =
        input.fixedMelds.findIdx? (fun meld => meld.tiles.count (.akaFive other) > 0) := by
    change output.fixedMelds.findIdx?
        ((fun count : Nat => decide (count > 0)) ∘
          (fun meld : FixedMeld => meld.tiles.count (.akaFive other))) =
      input.fixedMelds.findIdx?
        ((fun count : Nat => decide (count > 0)) ∘
          (fun meld : FixedMeld => meld.tiles.count (.akaFive other)))
    rw [← List.findIdx?_map, ← List.findIdx?_map, hmelds]
  simp [redLocation, hstanding, hfind]

theorem redLocation_zero_of_absent
    (input : HandSnapshot) (suit : Suit)
    (hstanding : input.standing (.akaFive suit) = 0)
    (hmelds : ∀ meld ∈ input.fixedMelds,
      meld.tiles.count (.akaFive suit) = 0) :
    redLocation input input.fixedMelds suit = 0 ∧
      applyRedLocation input suit (redLocation input input.fixedMelds suit) =
        .ok input := by
  have hfind :
      input.fixedMelds.findIdx?
        (fun meld => meld.tiles.count (.akaFive suit) > 0) = none := by
    apply List.findIdx?_eq_none_iff.mpr
    intro meld hmem
    simp [hmelds meld hmem]
  have hlocation : redLocation input input.fixedMelds suit = 0 := by
    simp [redLocation, hstanding, hfind]
  exact ⟨hlocation, by rw [hlocation]; exact applyRedLocation_zero_identity input suit⟩

theorem meldKeySegments_positive :
    (List.range 5).all (fun meldCount =>
      countDigitsExactly Tile.all (13 - 3 * meldCount) > 0 &&
      countDigitsExactly Tile.all (14 - 3 * meldCount) > 0 &&
      fixedComboCount meldCount > 0) = true := by
  native_decide

theorem countDigitsExactly_matches_boundedVectorDP :
    (List.range 35).all (fun varCount =>
      (List.range 15).all (fun total =>
        countDigitsExactly (List.replicate varCount (.honor 0)) total ==
          boundedVectorCountDP varCount total)) = true := by
  native_decide

theorem countDigitsExactly_decomposition_finite :
    (List.range 34).all (fun varCount =>
      (List.range 15).all (fun total =>
        countDigitsExactly (List.replicate (varCount + 1) (.honor 0)) total ==
          (List.range 5).foldl
            (fun sum digit => sum + if digit ≤ total then
              countDigitsExactly (List.replicate varCount (.honor 0))
                (total - digit)
              else 0)
            0)) = true := by
  native_decide

theorem countDigitsExactly_cons_decomposition
    (tiles : List Tile) (total : Nat)
    (hlen : tiles.length < 34) (htotal : total < 15) :
    countDigitsExactly (.honor 0 :: tiles) total =
      (List.range 5).foldl
        (fun sum digit => sum + if digit ≤ total then
          countDigitsExactly tiles (total - digit) else 0)
        0 := by
  have hrows := (List.all_eq_true.mp countDigitsExactly_decomposition_finite)
    tiles.length (List.mem_range.mpr hlen)
  have hentry := (List.all_eq_true.mp hrows) total
    (List.mem_range.mpr htotal)
  have hentry' := of_decide_eq_true hentry
  simpa [countDigitsExactly] using hentry'

theorem chooseVectorDigitBlock_success
    (blocks : List Nat) (rank : Nat) (hrank : rank < blocks.sum) :
    ∃ digit residual,
      chooseVectorDigitBlock blocks rank = (digit, residual) ∧
      digit < blocks.length ∧ residual < blocks.getD digit 0 ∧
      rank = (blocks.take digit).sum + residual := by
  induction blocks generalizing rank with
  | nil => simp at hrank
  | cons block rest ih =>
      have hsum : (block :: rest).sum = block + rest.sum := by simp
      by_cases hbefore : rank < block
      · refine ⟨0, rank, ?_, by simp, ?_, ?_⟩
        · simp [chooseVectorDigitBlock, hbefore]
        · simpa using hbefore
        · simp
      · have htail : rank - block < rest.sum := by omega
        obtain ⟨digit, residual, hchoose, hdigit, hresidual, hrankDecomp⟩ :=
          ih (rank - block) htail
        refine ⟨digit + 1, residual, ?_, ?_, ?_, ?_⟩
        · simp [chooseVectorDigitBlock, hbefore, hchoose]
        · simpa using Nat.succ_lt_succ hdigit
        · simpa using hresidual
        · have htake : (block :: rest).take (digit + 1) =
            block :: rest.take digit := by simp
          rw [htake, List.sum_cons]
          omega

theorem vectorDigitBlocks_sum
    (count total : Nat) (hcount : count < 34) (htotal : total < 15) :
    (vectorDigitBlocks count total).sum =
      countDigitsExactly (List.replicate (count + 1) (.honor 0)) total := by
  unfold vectorDigitBlocks
  rw [List.sum_eq_foldl, List.foldl_map]
  have hdecomposition := countDigitsExactly_cons_decomposition
    (List.replicate count (.honor 0)) total (by simpa using hcount) htotal
  simpa [List.replicate_succ] using hdecomposition.symm

theorem vectorDigitBlocks_rank_select
    (count total rank : Nat) (hcount : count < 34) (htotal : total < 15)
    (hrank :
      rank < countDigitsExactly (List.replicate (count + 1) (.honor 0)) total) :
    ∃ digit residual,
      chooseVectorDigitBlock (vectorDigitBlocks count total) rank =
        (digit, residual) ∧ digit < 5 ∧
      residual < (vectorDigitBlocks count total).getD digit 0 := by
  have hsum := vectorDigitBlocks_sum count total hcount htotal
  obtain ⟨digit, residual, hchoose, hdigit, hresidual, _⟩ :=
    chooseVectorDigitBlock_success (vectorDigitBlocks count total) rank
      (by rw [hsum]; exact hrank)
  refine ⟨digit, residual, hchoose, ?_, hresidual⟩
  simpa [vectorDigitBlocks] using hdigit

theorem vectorDigitBlocks_getD
    (count total digit : Nat) (hdigit : digit < 5) :
    (vectorDigitBlocks count total).getD digit 0 =
      if digit ≤ total then
        countDigitsExactly (List.replicate count (.honor 0)) (total - digit)
      else 0 := by
  simp [vectorDigitBlocks, hdigit]

theorem vectorDigitBlocks_rank_select_exact
    (count total rank : Nat) (hcount : count < 34) (htotal : total < 15)
    (hrank :
      rank < countDigitsExactly (List.replicate (count + 1) (.honor 0)) total) :
    ∃ digit residual,
      chooseVectorDigitBlock (vectorDigitBlocks count total) rank =
        (digit, residual) ∧ digit < 5 ∧ digit ≤ total ∧
      residual < countDigitsExactly (List.replicate count (.honor 0))
        (total - digit) ∧
      rank = (List.take digit (vectorDigitBlocks count total)).sum + residual := by
  have hsum := vectorDigitBlocks_sum count total hcount htotal
  obtain ⟨digit, residual, hchoose, hdigit, hresidual, hrankDecomp⟩ :=
    chooseVectorDigitBlock_success (vectorDigitBlocks count total) rank
      (by rw [hsum]; exact hrank)
  have hlength : (vectorDigitBlocks count total).length = 5 := by
    simp [vectorDigitBlocks]
  have hdigitFive : digit < 5 := by rw [← hlength]; exact hdigit
  have hblock := vectorDigitBlocks_getD count total digit hdigitFive
  have hdigitLe : digit ≤ total := by
    by_contra hnot
    simp [hnot] at hblock
    simp [hblock] at hresidual
  refine ⟨digit, residual, hchoose, ?_, hdigitLe, ?_, ?_⟩
  · exact hdigitFive
  ·
    rw [hblock] at hresidual
    simpa [hdigitLe] using hresidual
  · exact hrankDecomp

theorem vectorRankDigits_prefix_sum
    (count total digit : Nat) (hdigit : digit ≤ 5) :
    (List.range digit).foldl
        (fun sum earlier => sum + if earlier ≤ total then
          countDigitsExactly (List.replicate count (.honor 0))
            (total - earlier) else 0)
        0 =
      (List.take digit (vectorDigitBlocks count total)).sum := by
  induction digit with
  | zero => simp
  | succ digit ih =>
      have hdigitlt : digit < 5 := by omega
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [List.take_add_one]
      simp only [List.sum_append]
      rw [ih (by omega)]
      simp [vectorDigitBlocks, hdigitlt]

theorem chooseVectorDigitBlock_at_rank
    (blocks : List Nat) (digit residual rank : Nat)
    (hdigit : digit < blocks.length)
    (hresidual : residual < blocks.getD digit 0)
    (hrank : rank = (List.take digit blocks).sum + residual) :
    chooseVectorDigitBlock blocks rank = (digit, residual) := by
  induction blocks generalizing digit residual rank with
  | nil => simp at hdigit
  | cons block rest ih =>
      cases digit with
      | zero =>
          have hresidual' : residual < block := by simpa using hresidual
          simp [chooseVectorDigitBlock, hresidual', hrank]
      | succ digit =>
          have hdigit' : digit < rest.length := by simpa using hdigit
          have hresidual' : residual < rest.getD digit 0 := by
            simpa using hresidual
          have htake : (List.take (digit + 1) (block :: rest)).sum =
              block + (List.take digit rest).sum := by simp
          have hrec : rank - block = (List.take digit rest).sum + residual := by
            omega
          simp only [chooseVectorDigitBlock]
          have hnot : ¬rank < block := by omega
          simp only [ite_eq_right (by omega : ¬rank < block)]
          rw [ih digit residual (rank - block) hdigit' hresidual' hrec]

theorem list_sum_take_add_getD_le
    (values : List Nat) (index : Nat) (hindex : index < values.length) :
    (List.take index values).sum + values.getD index 0 ≤ values.sum := by
  induction values generalizing index with
  | nil => simp at hindex
  | cons head tail ih =>
      cases index with
      | zero => simp
      | succ index =>
          have hindex' : index < tail.length := by simpa using hindex
          have htail := ih index hindex'
          have htake :
              List.take (index + 1) (head :: tail) =
                head :: List.take index tail := by simp
          rw [htake]
          simp only [List.sum_cons, List.getD_cons_succ]
          omega

theorem vectorDigitsUnrankCount_roundtrip
    (count : Nat) (digits : List Nat) (total : Nat)
    (hcount : count ≤ 34) (htotal : total < 15)
    (hlen : digits.length = count) (hsum : digits.sum = total)
    (hdigits : ∀ digit ∈ digits, digit < 5) :
    vectorRankDigits digits total <
        countDigitsExactly (List.replicate count (.honor 0)) total ∧
      vectorDigitsUnrankCount count total (vectorRankDigits digits total) =
        (digits, 0) := by
  induction count generalizing digits total with
  | zero =>
      have hdigitsNil : digits = [] := by
        cases digits <;> simp_all
      subst digits
      have htotalZero : total = 0 := by simpa using hsum.symm
      subst total
      simp [vectorRankDigits, vectorDigitsUnrankCount, countDigitsExactly]
  | succ count ih =>
      cases digits with
      | nil => simp at hlen
      | cons digit tail =>
          have hlenTail : tail.length = count := by simpa using hlen
          have hsum' : digit + tail.sum = total := by simpa using hsum
          have hdigit : digit < 5 := hdigits digit (by simp)
          have htailDigits : ∀ value ∈ tail, value < 5 := by
            intro value hmem
            exact hdigits value (by simp [hmem])
          have htail := ih tail (total - digit) (by omega) (by omega)
            hlenTail (by omega) htailDigits
          have hprefix := vectorRankDigits_prefix_sum count total digit (by omega)
          have hblock := vectorDigitBlocks_getD count total digit (by omega)
          have hrankFormula :
              vectorRankDigits (digit :: tail) total =
                (List.take digit (vectorDigitBlocks count total)).sum +
                  vectorRankDigits tail (total - digit) := by
            simp only [vectorRankDigits]
            rw [hlenTail]
            rw [hprefix]
          have hblocksBound :=
            list_sum_take_add_getD_le (vectorDigitBlocks count total) digit
              (by simp [vectorDigitBlocks, hdigit])
          have hdigitLe : digit ≤ total := by omega
          have hblockEq :
              (vectorDigitBlocks count total).getD digit 0 =
                countDigitsExactly (List.replicate count (.honor 0))
                  (total - digit) := by
            simpa [hdigitLe] using hblock
          have hrankBound :
              vectorRankDigits (digit :: tail) total <
                countDigitsExactly (List.replicate (count + 1) (.honor 0))
                  total := by
            rw [hblockEq] at hblocksBound
            have hprefixStrict :
                (List.take digit (vectorDigitBlocks count total)).sum +
                  vectorRankDigits tail (total - digit) <
                    (vectorDigitBlocks count total).sum :=
              Nat.lt_of_lt_of_le
                (Nat.add_lt_add_left htail.1
                  (List.take digit (vectorDigitBlocks count total)).sum)
                hblocksBound
            rw [← vectorDigitBlocks_sum count total (by omega) (by omega)]
            rw [hrankFormula]
            exact hprefixStrict
          have hresidualBound :
              vectorRankDigits tail (total - digit) <
                (vectorDigitBlocks count total).getD digit 0 := by
            rw [hblockEq]
            exact htail.1
          have hchoose := chooseVectorDigitBlock_at_rank
            (vectorDigitBlocks count total) digit
            (vectorRankDigits tail (total - digit))
            (vectorRankDigits (digit :: tail) total)
            (by simp [vectorDigitBlocks, hdigit])
            hresidualBound
            hrankFormula
          have htailRoundtrip :
              vectorDigitsUnrankCount count (total - digit)
                  (vectorRankDigits tail (total - digit)) = (tail, 0) :=
            htail.2
          have hwholeRoundtrip :
              vectorDigitsUnrankCount (count + 1) total
                  (vectorRankDigits (digit :: tail) total) =
                (digit :: tail, 0) := by
            have hdigitnot : ¬5 ≤ digit := by omega
            simp [vectorDigitsUnrankCount, hchoose, hdigitnot, htailRoundtrip]
          exact ⟨hrankBound, hwholeRoundtrip⟩

theorem vectorDigitsUnrankCount_first_digit
    (count total rank : Nat) (hcount : count < 34) (htotal : total < 15)
    (hrank :
      rank < countDigitsExactly (List.replicate (count + 1) (.honor 0)) total) :
    ∃ digit residual,
      (vectorDigitsUnrankCount (count + 1) total rank).1.head? = some digit ∧
      digit ≤ total ∧
      residual < countDigitsExactly (List.replicate count (.honor 0))
        (total - digit) := by
  obtain ⟨digit, residual, hchoose, hdigit, hdigitLe, hresidual, _⟩ :=
    vectorDigitBlocks_rank_select_exact count total rank hcount htotal hrank
  refine ⟨digit, residual, ?_, hdigitLe, hresidual⟩
  simp [vectorDigitsUnrankCount, hchoose, hdigit]

theorem vectorDigitsUnrankCount_valid
    (count total rank : Nat) (hcount : count ≤ 34) (htotal : total < 15)
    (hrank :
      rank < countDigitsExactly (List.replicate count (.honor 0)) total) :
    (vectorDigitsUnrankCount count total rank).1.length = count ∧
    (vectorDigitsUnrankCount count total rank).1.sum = total ∧
    (∀ digit ∈ (vectorDigitsUnrankCount count total rank).1, digit < 5) ∧
    (vectorDigitsUnrankCount count total rank).2 = 0 := by
  induction count generalizing total rank with
  | zero =>
      by_cases hzero : total = 0
      · subst total
        have hrankZero : rank = 0 := by
          simpa [countDigitsExactly] using hrank
        subst rank
        simp [vectorDigitsUnrankCount]
      · simp [countDigitsExactly, hzero] at hrank
  | succ count ih =>
      obtain ⟨digit, residual, hchoose, hdigit, hdigitLe, hresidual, _⟩ :=
        vectorDigitBlocks_rank_select_exact count total rank (by omega)
          htotal hrank
      have htail := ih (total - digit) residual (by omega) (by omega)
        hresidual
      have hdigitnot : ¬5 ≤ digit := by omega
      have hdecomposition :
          vectorDigitsUnrankCount (count + 1) total rank =
            (digit :: (vectorDigitsUnrankCount count (total - digit) residual).1,
              (vectorDigitsUnrankCount count (total - digit) residual).2) := by
        simp [vectorDigitsUnrankCount, hchoose, hdigitnot]
      rcases htail with ⟨hlength, hsum, hdigits, hfinal⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hdecomposition]
        simp [hlength]
      · rw [hdecomposition]
        simp [hsum]
        omega
      · rw [hdecomposition]
        simp only [List.mem_cons]
        intro value hmem
        rcases hmem with heq | hmem
        · subst value
          exact hdigit
        · exact hdigits value hmem
      · rw [hdecomposition]
        exact hfinal

theorem vectorDigitsUnrankCount_rank
    (count total rank : Nat) (hcount : count ≤ 34) (htotal : total < 15)
    (hrank :
      rank < countDigitsExactly (List.replicate count (.honor 0)) total) :
    rank = vectorRankDigits
      (vectorDigitsUnrankCount count total rank).1 total := by
  induction count generalizing total rank with
  | zero =>
      by_cases hzero : total = 0
      · subst total
        have hrankZero : rank = 0 := by
          simpa [countDigitsExactly] using hrank
        subst rank
        rfl
      · have : rank < 0 := by
          simp [countDigitsExactly, hzero] at hrank
        omega
  | succ count ih =>
      obtain ⟨digit, residual, hchoose, hdigit, hdigitLe,
        hresidual, hrankDecomp⟩ :=
        vectorDigitBlocks_rank_select_exact count total rank (by omega)
          htotal hrank
      have htail := ih (total - digit) residual (by omega) (by omega)
        hresidual
      have htailValid := vectorDigitsUnrankCount_valid count (total - digit)
        residual (by omega) (by omega) hresidual
      have htailLength :
          (vectorDigitsUnrankCount count (total - digit) residual).1.length =
            count := htailValid.1
      have hdigitnot : ¬5 ≤ digit := by omega
      have hdecomposition :
          vectorDigitsUnrankCount (count + 1) total rank =
            (digit :: (vectorDigitsUnrankCount count (total - digit) residual).1,
              (vectorDigitsUnrankCount count (total - digit) residual).2) := by
        simp [vectorDigitsUnrankCount, hchoose, hdigitnot]
      have hprefix := vectorRankDigits_prefix_sum count total digit (by omega)
      rw [hdecomposition]
      simp only [vectorRankDigits]
      rw [htailLength]
      rw [hprefix, ← htail]
      exact hrankDecomp

def BoundedDigitVector (count total : Nat) :=
  {digits : Fin count → Fin 5 // (List.ofFn fun i => (digits i).val).sum = total}

instance (count total : Nat) : Fintype (BoundedDigitVector count total) :=
  inferInstanceAs (Fintype
    {digits : Fin count → Fin 5 // (List.ofFn fun i => (digits i).val).sum = total})

theorem countDigitsExactly_eq_boundedDigitVector_card
    (count total : Nat) (hcount : count ≤ 34) (htotal : total < 15) :
    countDigitsExactly (List.replicate count (.honor 0)) total =
      Fintype.card (BoundedDigitVector count total) := by
  let rankVector (vector : BoundedDigitVector count total) :
      Fin (countDigitsExactly (List.replicate count (.honor 0)) total) :=
    ⟨vectorRankDigits (List.ofFn fun i => (vector.val i).val) total,
      (vectorDigitsUnrankCount_roundtrip count
        (List.ofFn fun i => (vector.val i).val) total hcount htotal
        (by simp) vector.property
        (by
          intro digit hmem
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hmem
          exact (vector.val i).isLt)).1⟩
  have hinjective : Function.Injective rankVector := by
    intro left right heq
    have hleft := vectorDigitsUnrankCount_roundtrip count
      (List.ofFn fun i => (left.val i).val) total hcount htotal
      (by simp) left.property
      (by
        intro digit hmem
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hmem
        exact (left.val i).isLt)
    have hright := vectorDigitsUnrankCount_roundtrip count
      (List.ofFn fun i => (right.val i).val) total hcount htotal
      (by simp) right.property
      (by
        intro digit hmem
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hmem
        exact (right.val i).isLt)
    have hranks : vectorRankDigits (List.ofFn fun i => (left.val i).val) total =
        vectorRankDigits (List.ofFn fun i => (right.val i).val) total :=
      congrArg Fin.val heq
    have hunrank := congrArg (vectorDigitsUnrankCount count total) hranks
    rw [hleft.2, hright.2] at hunrank
    have hlists :
        List.ofFn (fun i => (left.val i).val) =
          List.ofFn (fun i => (right.val i).val) :=
      congrArg Prod.fst hunrank
    have hvalues := List.ofFn_inj.mp hlists
    apply Subtype.ext
    funext i
    apply Fin.ext
    exact congrFun hvalues i
  have hsurjective : Function.Surjective rankVector := by
    intro rank
    let digits := (vectorDigitsUnrankCount count total rank.val).1
    have hvalid := vectorDigitsUnrankCount_valid count total rank.val
      hcount htotal rank.isLt
    have hlength : digits.length = count := hvalid.1
    have hdigit (i : Fin count) : digits[i.val]'(by omega) < 5 :=
      hvalid.2.2.1 _ (List.getElem_mem (by omega))
    let vector : Fin count → Fin 5 :=
      fun i => ⟨digits[i.val]'(by omega), hdigit i⟩
    have hlist : List.ofFn (fun i => (vector i).val) = digits := by
      apply List.ext_getElem
      · simp [hlength]
      · intro i hleft hright
        simp only [List.getElem_ofFn]
        rfl
    have hsum : (List.ofFn fun i => (vector i).val).sum = total := by
      rw [hlist]
      exact hvalid.2.1
    refine ⟨⟨vector, hsum⟩, ?_⟩
    apply Fin.ext
    change vectorRankDigits (List.ofFn fun i => (vector i).val) total = rank.val
    rw [hlist]
    exact (vectorDigitsUnrankCount_rank count total rank.val
      hcount htotal rank.isLt).symm
  have hcard := Fintype.card_congr (Equiv.ofBijective rankVector ⟨hinjective, hsurjective⟩)
  simpa using hcard.symm

theorem vectorRank_unrank_tileCounts
    (counts : TileCounts) (total : Nat) (htotal : total < 15)
    (hsum : (Tile.all.map counts).sum = total)
    (hcounts : ∀ tile ∈ Tile.all, counts tile < 5) :
    vectorDigitsUnrank total (vectorRank counts total) =
      Tile.all.map counts := by
  have hdigits := vectorDigitsUnrankCount_roundtrip 34 (Tile.all.map counts)
    total (by omega) htotal (by simp [Tile.all_length]) hsum
    (by
      intro digit hmem
      obtain ⟨tile, htile, rfl⟩ := List.mem_map.mp hmem
      exact hcounts tile htile)
  unfold vectorDigitsUnrank vectorRank
  rw [Tile.all_length]
  exact congrArg Prod.fst hdigits.2

theorem countsFromDigits_unrank_valid
    (total rank : Nat) (htotal : total < 15)
    (hrank : rank < countDigitsExactly Tile.all total) :
    let counts := countsFromDigits (vectorDigitsUnrank total rank)
    counts.total = total ∧
      (∀ tile, counts tile < 5) ∧
      vectorRank counts total = rank := by
  let digits := vectorDigitsUnrank total rank
  have hrank' :
      rank < countDigitsExactly (List.replicate 34 (.honor 0)) total := by
    simpa [countDigitsExactly, Tile.all_length] using hrank
  have hvalid := vectorDigitsUnrankCount_valid 34 total rank (by omega) htotal hrank'
  have hlength : digits.length = Tile.all.length := by
    simpa [digits, vectorDigitsUnrank, Tile.all_length] using hvalid.1
  have hsum : digits.sum = total := by
    simpa [digits, vectorDigitsUnrank, Tile.all_length] using hvalid.2.1
  have hdigits : ∀ digit ∈ digits, digit < 5 := by
    simpa [digits, vectorDigitsUnrank, Tile.all_length] using hvalid.2.2.1
  have hmap := countsFromDigits_map_tileAll digits hlength
  have hrankDigits := vectorDigitsUnrankCount_rank 34 total rank (by omega) htotal hrank'
  change (countsFromDigits digits).total = total ∧
    (∀ tile, countsFromDigits digits tile < 5) ∧
    vectorRank (countsFromDigits digits) total = rank
  refine ⟨?_, ?_, ?_⟩
  · rw [TileCounts.total_eq_tileAll_sum, hmap, hsum]
  · intro tile
    have hmem : countsFromDigits digits tile ∈
        Tile.all.map (countsFromDigits digits) :=
      List.mem_map.mpr ⟨tile, Tile.mem_all tile, rfl⟩
    rw [hmap] at hmem
    exact hdigits _ hmem
  · change vectorRankDigits (Tile.all.map (countsFromDigits digits)) total = rank
    rw [hmap]
    simpa [digits, vectorDigitsUnrank, Tile.all_length] using hrankDigits.symm

theorem countsFromDigits_tileCounts_rank_roundtrip
    (counts : TileCounts) (htotal : counts.total < 15)
    (hcounts : ∀ tile, counts tile < 5) :
    countsFromDigits
      (vectorDigitsUnrank counts.total (vectorRank counts counts.total)) =
        counts := by
  rw [vectorRank_unrank_tileCounts counts counts.total htotal
    (TileCounts.total_eq_tileAll_sum counts)
    (fun tile _ => hcounts tile)]
  exact countsFromDigits_tileAll_map counts

theorem validForKey37_meldedHandEncodeNat_success
    (input : HandSnapshot) (hvalid : input.validForKey37 = .ok ()) :
    ∃ rank, meldedHandEncodeNat input = .ok rank := by
  simp [meldedHandEncodeNat, rankValidHandSnapshot, hvalid]

theorem validForKey37_normalizedStanding_rank_roundtrip
    (input : HandSnapshot) (hvalid : input.validForKey37 = .ok ()) :
    vectorRank input.normalizedStanding input.standing.total <
        countDigitsExactly Tile.all input.standing.total ∧
      countsFromDigits
        (vectorDigitsUnrank input.standing.total
          (vectorRank input.normalizedStanding input.standing.total)) =
            input.normalizedStanding := by
  have htotal : input.standing.total < 15 := by
    have h := validForKey37_success_hand_total input hvalid
    rcases h with h | h <;> omega
  have hnormalizedTotal : input.normalizedStanding.total = input.standing.total :=
    Tile37Counts.normalized_total input.standing
  have hcounts : ∀ tile, input.normalizedStanding tile < 5 := by
    intro tile
    have hcapacity := Tile37Counts.normalized_le_four input.standing
      (fun identity => validForKey37_success_standing_capacity input identity hvalid) tile
    change input.normalizedStanding tile ≤ 4 at hcapacity
    omega
  have hsum : (Tile.all.map input.normalizedStanding).sum = input.standing.total := by
    rw [← TileCounts.total_eq_tileAll_sum, hnormalizedTotal]
  have hrank := vectorDigitsUnrankCount_roundtrip 34
    (Tile.all.map input.normalizedStanding) input.standing.total
    (by omega) htotal (by simp [Tile.all_length]) hsum
    (by
      intro digit hmem
      obtain ⟨tile, _, rfl⟩ := List.mem_map.mp hmem
      exact hcounts tile)
  constructor
  · simpa [vectorRank, countDigitsExactly, Tile.all_length] using hrank.1
  · rw [← hnormalizedTotal]
    exact countsFromDigits_tileCounts_rank_roundtrip input.normalizedStanding
      (by rw [hnormalizedTotal]; exact htotal) hcounts

theorem fixedWays_matches_boundedCombinationDP :
    (List.range 404).all (fun first =>
      (List.range 5).all (fun remaining =>
        fixedWays first remaining ==
          fixedCombinationCountDP (403 - first) remaining)) = true := by
  native_decide

theorem fixedWays_decomposition_finite :
    (List.range 404).all (fun first =>
      (List.range 4).all (fun remaining =>
        fixedWays first (remaining + 1) ==
          (List.range (403 - first)).foldl
            (fun sum offset =>
              sum + fixedWays (first + offset) remaining)
            0)) = true := by
  native_decide

theorem fixedWays_succ_decomposition
    (first remaining : Nat)
    (hfirst : first < 404) (hremaining : remaining < 4) :
    fixedWays first (remaining + 1) =
      (List.range (403 - first)).foldl
        (fun sum offset => sum + fixedWays (first + offset) remaining)
        0 := by
  have hrows := (List.all_eq_true.mp fixedWays_decomposition_finite) first
    (List.mem_range.mpr hfirst)
  have hentry := (List.all_eq_true.mp hrows) remaining
    (List.mem_range.mpr hremaining)
  exact of_decide_eq_true hentry

theorem fixedWays_block_sum_decomposition_finite :
    (List.range 404).all (fun first =>
      (List.range 4).all (fun remaining =>
        fixedWays first (remaining + 1) ==
          fixedWaysBlockSum first remaining)) = true := by
  native_decide

theorem fixedWays_block_sum_decomposition
    (first remaining : Nat)
    (hfirst : first < 404) (hremaining : remaining < 4) :
    fixedWays first (remaining + 1) =
      fixedWaysBlockSum first remaining := by
  have hrows :=
    (List.all_eq_true.mp fixedWays_block_sum_decomposition_finite) first
      (List.mem_range.mpr hfirst)
  have hentry := (List.all_eq_true.mp hrows) remaining
    (List.mem_range.mpr hremaining)
  exact of_decide_eq_true hentry

theorem fixedWays_block_sum_step
    (first remaining : Nat) (hfirst : first < 403) :
    fixedWaysBlockSum first remaining =
      fixedWays first remaining + fixedWaysBlockSum (first + 1) remaining := by
  rw [fixedWaysBlockSum.eq_1]
  simp [Nat.not_le_of_gt hfirst]

theorem fixedWays_prefix_sum_step
    (first stop remaining : Nat) (hfirst : first < stop) :
    fixedWaysPrefixSum first stop remaining =
      fixedWays first remaining +
        fixedWaysPrefixSum (first + 1) stop remaining := by
  rw [fixedWaysPrefixSum.eq_1, ite_eq_left (by omega)]

private theorem foldl_add_init {α : Type} (value : α → Nat)
    (items : List α) (initial : Nat) :
    items.foldl (fun sum item => sum + value item) initial =
      initial + items.foldl (fun sum item => sum + value item) 0 := by
  induction items generalizing initial with
  | nil => rfl
  | cons item items ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (initial + value item), ih (value item)]
      omega

private theorem range_fold_split (value : Nat → Nat) (first count : Nat) :
    (List.range (count + 1)).foldl
        (fun sum offset => sum + value (first + offset)) 0 =
      value first + (List.range count).foldl
        (fun sum offset => sum + value (first + 1 + offset)) 0 := by
  rw [List.range_succ_eq_map]
  simp only [List.foldl_cons, List.foldl_map, Nat.zero_add, Nat.add_zero]
  have hfold : ∀ items : List Nat, ∀ initial,
      items.foldl (fun sum offset =>
        sum + value (first + offset.succ)) initial =
      items.foldl (fun sum offset =>
        sum + value (first + 1 + offset)) initial := by
    intro items initial
    induction items generalizing initial with
    | nil => rfl
    | cons offset items ih =>
        simp only [List.foldl_cons]
        have hterm :
            value (first + offset.succ) =
              value (first + 1 + offset) := by
          congr 1
          change first + (offset + 1) = first + 1 + offset
          omega
        rw [hterm, ih]
  rw [foldl_add_init (fun offset => value (first + offset.succ))
    (List.range count) (value first)]
  rw [hfold]

theorem fixedWaysPrefixSum_eq_rankFold
    (first stop remaining : Nat) (hfirst : first ≤ stop) :
    fixedWaysPrefixSum first stop remaining =
      (List.range (stop - first)).foldl
        (fun sum offset => sum + fixedWays (first + offset) remaining) 0 := by
  generalize hdistance : stop - first = distance
  revert first stop hfirst
  induction distance using Nat.strong_induction_on with
  | h distance ih =>
      intro first stop hfirst hdistance
      cases distance with
      | zero =>
          have hstop : stop = first := by omega
          subst stop
          simp [fixedWaysPrefixSum]
      | succ count =>
          have hfirstlt : first < stop := by omega
          have htail : stop - (first + 1) = count := by omega
          rw [fixedWaysPrefixSum.eq_1, ite_eq_left (by omega)]
          have hrec := ih count (by omega) (first + 1) stop (by omega) htail
          rw [hrec]
          exact (range_fold_split (fun index => fixedWays index remaining)
            first count).symm

theorem fixedWaysBlockSum_split
    (first stop remaining : Nat)
    (horder : first ≤ stop) (hstop : stop < 403) :
    fixedWaysBlockSum first remaining =
      fixedWaysPrefixSum first stop remaining +
        fixedWaysBlockSum stop remaining := by
  generalize hdistance : stop - first = distance
  induction distance using Nat.strong_induction_on generalizing first with
  | h distance ih =>
      cases distance with
      | zero =>
          have hstopEq : stop = first := by omega
          subst stop
          simp [fixedWaysPrefixSum]
      | succ count =>
          have hfirstlt : first < stop := by omega
          have hfirstBound : first < 403 := by omega
          have hnextOrder : first + 1 ≤ stop := by omega
          have hnextDistance : stop - (first + 1) < count + 1 := by omega
          have hnextDistanceEq : stop - (first + 1) = count := by omega
          have hblock := fixedWays_block_sum_step first remaining hfirstBound
          have hprefix :=
            fixedWays_prefix_sum_step first stop remaining hfirstlt
          have hrec := ih count (by omega) (first + 1)
            hnextOrder hnextDistanceEq
          rw [hblock, hprefix, hrec]
          omega

theorem fixedComboRankFrom_head_decomposition
    (minimum remaining head : Nat) (indices : List Nat)
    (hminimum : minimum ≤ head) (hhead : head < 403) :
    fixedComboRankFrom minimum (remaining + 1) (head :: indices) =
      fixedWaysPrefixSum minimum head remaining +
        fixedComboRankFrom head remaining indices := by
  change (if head ≤ minimum then 0 else
      (List.range (head - minimum)).foldl
        (fun sum offset =>
          sum + fixedWays (minimum + offset) remaining) 0) +
      fixedComboRankFrom head remaining indices =
    fixedWaysPrefixSum minimum head remaining +
      fixedComboRankFrom head remaining indices
  by_cases heq : head = minimum
  · subst head
    simp [fixedWaysPrefixSum]
  · have hlt : minimum < head := by omega
    rw [ite_eq_right (by omega)]
    rw [fixedWaysPrefixSum_eq_rankFold minimum head remaining (by omega)]

theorem fixedComboRankFrom_sorted_bound
    (minimum : Nat) (indices : List Nat)
    (hlen : indices.length ≤ 4)
    (hsorted : List.Pairwise (· ≤ ·) indices)
    (hrange : ∀ index ∈ indices, index < 403)
    (hminimum : ∀ index ∈ indices, minimum ≤ index) :
    fixedComboRankFrom minimum indices.length indices <
      fixedWays minimum indices.length := by
  induction indices generalizing minimum with
  | nil =>
      simp [fixedComboRankFrom, fixedWays]
  | cons head tail ih =>
      have hheadRange : head < 403 :=
        hrange head (by simp)
      have hheadMinimum : minimum ≤ head :=
        hminimum head (by simp)
      rcases List.pairwise_cons.mp hsorted with ⟨hheadTail, htailSorted⟩
      have hlen' : tail.length + 1 ≤ 4 := by simpa using hlen
      have htailLength : tail.length ≤ 4 := by omega
      have htailRange : ∀ index ∈ tail, index < 403 := by
        intro index hmem
        exact hrange index (by simp [hmem])
      have htailMinimum : ∀ index ∈ tail, head ≤ index := hheadTail
      have htailRank := ih head htailLength htailSorted htailRange htailMinimum
      have hdecomposition := fixedComboRankFrom_head_decomposition
        minimum tail.length head tail hheadMinimum hheadRange
      have htotal := fixedWays_block_sum_decomposition
        minimum tail.length (by omega) (by omega)
      have hsplit := fixedWaysBlockSum_split
        minimum head tail.length hheadMinimum hheadRange
      have hstep := fixedWays_block_sum_step head tail.length hheadRange
      change fixedComboRankFrom minimum (tail.length + 1) (head :: tail) <
        fixedWays minimum (tail.length + 1)
      rw [hdecomposition, htotal, hsplit, hstep]
      omega

theorem fixedComboChoose_exact
    (tailCount first selected residual : Nat)
    (hfirst : first < 403) (hselected : selected < 403)
    (horder : first ≤ selected)
    (hresidual : residual < fixedWays selected tailCount) :
    fixedComboUnrank.go.choose (tailCount + 1) first
      (fixedWaysPrefixSum first selected tailCount + residual) =
        some (selected, residual) := by
  generalize hdistance : selected - first = distance
  induction distance using Nat.strong_induction_on generalizing first with
  | h distance ih =>
      cases distance with
      | zero =>
          have hselectedEq : selected = first := by omega
          rw [hselectedEq]
          have hresidualFirst :
              residual < fixedWays first tailCount := by
            simpa [hselectedEq] using hresidual
          have hchoose :
              fixedComboUnrank.go.choose (tailCount + 1) first residual =
                some (first, residual) := by
            rw [fixedComboUnrank.go.choose.eq_1]
            simp [Nat.not_le_of_gt hfirst, hresidualFirst]
          simpa [fixedWaysPrefixSum] using hchoose
      | succ count =>
          have hfirstlt : first < selected := by omega
          have hnextFirst : first + 1 < 403 := by omega
          have hnextOrder : first + 1 ≤ selected := by omega
          have hnextDistance : selected - (first + 1) < count + 1 := by omega
          have hnextDistanceEq : selected - (first + 1) = count := by omega
          have hprefix := fixedWays_prefix_sum_step
            first selected tailCount hfirstlt
          have hrankEq :
              fixedWaysPrefixSum first selected tailCount + residual =
                fixedWays first tailCount +
                  (fixedWaysPrefixSum (first + 1) selected tailCount + residual) := by
            rw [hprefix]
            omega
          have hnotBlock :
              ¬fixedWaysPrefixSum first selected tailCount + residual <
                fixedWays first tailCount := by
            rw [hrankEq]
            omega
          have hchooseStep :
              fixedComboUnrank.go.choose (tailCount + 1) first
                  (fixedWaysPrefixSum first selected tailCount + residual) =
                fixedComboUnrank.go.choose (tailCount + 1) (first + 1)
                  (fixedWaysPrefixSum (first + 1) selected tailCount + residual) := by
            rw [fixedComboUnrank.go.choose.eq_1]
            simp only [Nat.succ_sub_one]
            rw [ite_eq_right (by omega), ite_eq_right hnotBlock]
            congr 1
            omega
          exact hchooseStep.trans
            (ih count (by omega) (first + 1) hnextFirst hnextOrder
              hnextDistanceEq)

theorem fixedComboUnrank_go_sorted_roundtrip
    (minimum : Nat) (indices : List Nat)
    (hminimum : minimum < 403)
    (hlen : indices.length ≤ 4)
    (hsorted : List.Pairwise (· ≤ ·) indices)
    (hrange : ∀ index ∈ indices, index < 403)
    (hminimumAll : ∀ index ∈ indices, minimum ≤ index) :
    fixedComboUnrank.go minimum indices.length
      (fixedComboRankFrom minimum indices.length indices) = some indices := by
  induction indices generalizing minimum with
  | nil =>
      rw [fixedComboUnrank.go.eq_1]
      simp [fixedComboRankFrom]
  | cons head tail ih =>
      have hheadRange : head < 403 :=
        hrange head (by simp)
      have hheadMinimum : minimum ≤ head :=
        hminimumAll head (by simp)
      rcases List.pairwise_cons.mp hsorted with ⟨hheadTail, htailSorted⟩
      have hlen' : tail.length + 1 ≤ 4 := by simpa using hlen
      have htailLength : tail.length ≤ 4 := by omega
      have htailRange : ∀ index ∈ tail, index < 403 := by
        intro index hmem
        exact hrange index (by simp [hmem])
      have htailMinimum : ∀ index ∈ tail, head ≤ index := hheadTail
      have htailRankBound := fixedComboRankFrom_sorted_bound
        head tail htailLength htailSorted htailRange htailMinimum
      have htailRoundtrip := ih head hheadRange htailLength
        htailSorted htailRange htailMinimum
      have hdecomposition := fixedComboRankFrom_head_decomposition
        minimum tail.length head tail hheadMinimum hheadRange
      have hchoose := fixedComboChoose_exact
        tail.length minimum head (fixedComboRankFrom head tail.length tail)
        hminimum hheadRange hheadMinimum htailRankBound
      change fixedComboUnrank.go minimum (tail.length + 1)
        (fixedComboRankFrom minimum (tail.length + 1) (head :: tail)) =
          some (head :: tail)
      rw [fixedComboUnrank.go.eq_1]
      rw [ite_eq_right (by omega)]
      rw [hdecomposition, hchoose]
      simp only [Nat.succ_sub_one]
      rw [htailRoundtrip]
      rfl

theorem fixedComboUnrank_sorted_roundtrip
    (indices : List Nat)
    (hlen : indices.length ≤ 4)
    (hsorted : List.Pairwise (· ≤ ·) indices)
    (hrange : ∀ index ∈ indices, index < 403) :
    fixedComboUnrank indices.length (fixedComboRank indices) = some indices := by
  change fixedComboUnrank.go 0 indices.length
    (fixedComboRankFrom 0 indices.length indices) = some indices
  exact fixedComboUnrank_go_sorted_roundtrip 0 indices (by omega)
    hlen hsorted hrange (by simp)

theorem fixedComboChoose_success
    (tailCount start rank : Nat)
    (htailCount : tailCount < 4)
    (hstart : start < 403)
    (hrank : rank < fixedWays start (tailCount + 1)) :
    ∃ selected residual,
      fixedComboUnrank.go.choose (tailCount + 1) start rank =
        some (selected, residual) ∧
      start ≤ selected ∧ selected < 403 ∧
      rank = fixedWaysPrefixSum start selected tailCount + residual ∧
      residual < fixedWays selected tailCount := by
  generalize hdistance : 403 - start = distance
  induction distance using Nat.strong_induction_on generalizing start rank with
  | h distance ih =>
      by_cases hblock : rank < fixedWays start tailCount
      · have hchoose :
            fixedComboUnrank.go.choose (tailCount + 1) start rank =
              some (start, rank) := by
          rw [fixedComboUnrank.go.choose.eq_1]
          simp [Nat.not_le_of_gt hstart, hblock]
        refine ⟨start, rank, hchoose, Nat.le_refl _, hstart, ?_, hblock⟩
        simp [fixedWaysPrefixSum]
      · have htotal :=
          fixedWays_block_sum_decomposition start tailCount
            (by omega) htailCount
        rw [fixedWays_block_sum_step start tailCount hstart] at htotal
        have hsum : rank <
            fixedWays start tailCount + fixedWaysBlockSum (start + 1) tailCount := by
          rw [← htotal]
          exact hrank
        have hnextBlock :
            rank - fixedWays start tailCount <
              fixedWaysBlockSum (start + 1) tailCount := by
          apply (Nat.sub_lt_iff_lt_add (Nat.le_of_not_gt hblock)).2
          simpa [Nat.add_comm] using hsum
        have hnextStart : start + 1 < 403 := by
          by_contra hbad
          have hlast : start + 1 = 403 := by omega
          have hnextImpossible :
              ¬rank - fixedWays start tailCount <
                fixedWaysBlockSum 403 tailCount := by
            simp [fixedWaysBlockSum]
          exact hnextImpossible (by simpa [hlast] using hnextBlock)
        have hnextTotal := fixedWays_block_sum_decomposition
          (start + 1) tailCount (by omega) htailCount
        have hnextRank :
            rank - fixedWays start tailCount <
              fixedWays (start + 1) (tailCount + 1) := by
          rw [hnextTotal]
          exact hnextBlock
        have hnextDistance : 403 - (start + 1) < distance := by
          omega
        have hnextDistanceEq : 403 - (start + 1) = distance - 1 := by
          omega
        have hnextDistance' : distance - 1 < distance := by
          omega
        obtain ⟨selected, residual, hchild, hselectedLower,
            hselectedUpper, hchildRank, hresidualBound⟩ :=
          ih (distance - 1) hnextDistance' (start + 1)
            (rank - fixedWays start tailCount) hnextStart hnextRank
            hnextDistanceEq
        have hchoose :
            fixedComboUnrank.go.choose (tailCount + 1) start rank =
              some (selected, residual) := by
          rw [fixedComboUnrank.go.choose.eq_1]
          simp [Nat.not_le_of_gt hstart, hblock, hchild]
        have hprefixBound : start < selected := by omega
        have hprefix := fixedWays_prefix_sum_step
          start selected tailCount hprefixBound
        have hrankEq :
            rank = fixedWaysPrefixSum start selected tailCount + residual := by
          calc
            rank = fixedWays start tailCount +
                (rank - fixedWays start tailCount) := by omega
            _ = fixedWays start tailCount +
                (fixedWaysPrefixSum (start + 1) selected tailCount + residual) :=
              by rw [hchildRank]
            _ = fixedWaysPrefixSum start selected tailCount + residual := by
              rw [hprefix]
              omega
        exact ⟨selected, residual, hchoose, by omega, hselectedUpper,
          hrankEq, hresidualBound⟩

theorem fixedComboUnrank_go_complete
    (minimum remaining rank : Nat)
    (hminimum : minimum < 403) (hremaining : remaining ≤ 4)
    (hrank : rank < fixedWays minimum remaining) :
    ∃ indices, fixedComboUnrank.go minimum remaining rank = some indices := by
  induction remaining generalizing minimum rank with
  | zero =>
      have hrankZero : rank = 0 := by
        simpa [fixedWays] using hrank
      subst rank
      refine ⟨[], ?_⟩
      rw [fixedComboUnrank.go.eq_1]
      simp
  | succ remaining ih =>
      obtain ⟨selected, residual, hchoose, hminimumSelected,
        hselected, _, hresidual⟩ :=
        fixedComboChoose_success remaining minimum rank (by omega)
          hminimum hrank
      obtain ⟨tail, htail⟩ :=
        ih selected residual hselected (by omega) hresidual
      refine ⟨selected :: tail, ?_⟩
      rw [fixedComboUnrank.go.eq_1]
      have hremainingNonzero : remaining + 1 ≠ 0 := by omega
      rw [ite_eq_right hremainingNonzero, hchoose]
      simp only [Nat.succ_sub_one]
      rw [htail]
      rfl

theorem fixedComboUnrank_complete
    (meldCount rank : Nat)
    (hmeldCount : meldCount ≤ 4)
    (hrank : rank < fixedComboCount meldCount) :
    ∃ indices, fixedComboUnrank meldCount rank = some indices := by
  change ∃ indices, fixedComboUnrank.go 0 meldCount rank = some indices
  exact fixedComboUnrank_go_complete 0 meldCount rank (by omega)
    hmeldCount (by simpa [fixedComboCount] using hrank)

private theorem insertFixedMeld_index_ge
    (meld : FixedMeld) (melds : List FixedMeld) (lower : Nat)
    (hmeld : lower ≤ meld.index)
    (hmelds : ∀ item ∈ melds, lower ≤ item.index) :
    ∀ item ∈ insertFixedMeld meld melds, lower ≤ item.index := by
  induction melds with
  | nil =>
      simp [insertFixedMeld, hmeld]
  | cons first rest ih =>
      have hfirst := hmelds first (by simp)
      have hrest : ∀ item ∈ rest, lower ≤ item.index := by
        intro item hitem
        exact hmelds item (by simp [hitem])
      by_cases hinsert :
          (decide (meld.index < first.index) ||
            (meld.index == first.index &&
              decide (meld.redMask ≤ first.redMask))) = true
      · simp only [insertFixedMeld, ite_eq_left hinsert, List.mem_cons]
        intro item hitem
        rcases hitem with rfl | hitem
        · exact hmeld
        · rcases hitem with heq | hitem
          · subst item
            exact hfirst
          · exact hrest item hitem
      · simp only [insertFixedMeld, ite_eq_right hinsert, List.mem_cons]
        intro item hitem
        rcases hitem with rfl | hitem
        · exact hfirst
        · exact ih hrest item hitem

theorem sortFixedMelds_index_pairwise
    (melds : List FixedMeld) :
    List.Pairwise (fun first second => first.index ≤ second.index)
      (sortFixedMelds melds) := by
  have hinsert :
      ∀ meld sorted,
        List.Pairwise (fun first second => first.index ≤ second.index) sorted →
        List.Pairwise (fun first second => first.index ≤ second.index)
          (insertFixedMeld meld sorted) := by
    intro meld sorted hsorted
    induction sorted with
    | nil => simp [insertFixedMeld]
    | cons first rest ih =>
        rcases List.pairwise_cons.mp hsorted with ⟨hfirstRest, hrest⟩
        by_cases hbefore :
            (decide (meld.index < first.index) ||
              (meld.index == first.index &&
                decide (meld.redMask ≤ first.redMask))) = true
        · have hbeforeCases :
              meld.index < first.index ∨
                (meld.index = first.index ∧ meld.redMask ≤ first.redMask) := by
            simpa [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] using hbefore
          simp only [insertFixedMeld, ite_eq_left hbefore]
          apply List.pairwise_cons.mpr
          constructor
          · intro item hitem
            rcases List.mem_cons.mp hitem with heq | hmem
            · subst item
              rcases hbeforeCases with hlt | ⟨heqIndex, _⟩
              · exact Nat.le_of_lt hlt
              · omega
            · have hmf : meld.index ≤ first.index := by
                rcases hbeforeCases with hlt | ⟨heqIndex, _⟩
                · exact Nat.le_of_lt hlt
                · omega
              exact hmf.trans (hfirstRest item hmem)
          · exact hsorted
        · have hafter : first.index ≤ meld.index := by
            by_contra hnot
            have hlt : meld.index < first.index := by omega
            apply hbefore
            simp [hlt]
          simp only [insertFixedMeld, ite_eq_right hbefore]
          apply List.pairwise_cons.mpr
          constructor
          · intro item hitem
            exact insertFixedMeld_index_ge meld rest first.index hafter
              hfirstRest
              item hitem
          · exact ih hrest
  have hsort :
      ∀ (pending sorted : List FixedMeld),
        List.Pairwise (fun first second => first.index ≤ second.index) sorted →
        List.Pairwise (fun first second =>
          first.index ≤ second.index)
          (pending.foldl
            (fun result meld => insertFixedMeld meld result) sorted) := by
    intro pending
    induction pending with
    | nil =>
        intro sorted hsorted
        exact hsorted
    | cons meld rest ih =>
        intro sorted hsorted
        simp only [List.foldl_cons]
        exact ih (insertFixedMeld meld sorted)
          (hinsert meld sorted hsorted)
  change List.Pairwise (fun first second =>
    first.index ≤ second.index)
    (melds.foldl (fun result meld => insertFixedMeld meld result) [])
  exact hsort melds [] (by simp)

private theorem insertFixedMeld_length
    (meld : FixedMeld) (melds : List FixedMeld) :
    (insertFixedMeld meld melds).length = melds.length + 1 := by
  induction melds with
  | nil => rfl
  | cons first rest ih =>
      unfold insertFixedMeld
      split
      · simp
      · simp [ih]

theorem sortFixedMelds_length (melds : List FixedMeld) :
    (sortFixedMelds melds).length = melds.length := by
  have hfold :
      ∀ pending sorted : List FixedMeld,
        (pending.foldl
          (fun result meld => insertFixedMeld meld result) sorted).length =
          sorted.length + pending.length := by
    intro pending
    induction pending with
    | nil =>
        intro sorted
        simp
    | cons meld rest ih =>
        intro sorted
        simp only [List.foldl_cons]
        rw [ih (insertFixedMeld meld sorted), insertFixedMeld_length]
        simp only [List.length_cons]
        omega
  unfold sortFixedMelds
  rw [hfold]
  simp

private theorem insertFixedMeld_perm (meld : FixedMeld) (melds : List FixedMeld) :
    (insertFixedMeld meld melds).Perm (meld :: melds) := by
  induction melds with
  | nil => exact List.Perm.refl _
  | cons first rest ih =>
      unfold insertFixedMeld
      split
      · exact List.Perm.refl _
      · exact (ih.cons first).trans (List.Perm.swap meld first rest)

theorem sortFixedMelds_perm (melds : List FixedMeld) :
    (sortFixedMelds melds).Perm melds := by
  have hfold :
      ∀ pending sorted : List FixedMeld,
        (pending.foldl
          (fun result meld => insertFixedMeld meld result) sorted).Perm
          (pending ++ sorted) := by
    intro pending
    induction pending with
    | nil =>
        intro sorted
        exact List.Perm.refl _
    | cons meld rest ih =>
        intro sorted
        simp only [List.foldl_cons, List.cons_append]
        exact (ih (insertFixedMeld meld sorted)).trans
          (((insertFixedMeld_perm meld sorted).append_left rest).trans
            List.perm_middle)
  unfold sortFixedMelds
  simpa using hfold melds []

private def fixedMeldSortKey (meld : FixedMeld) : Nat × Nat :=
  (meld.index, meld.redMask)

private def fixedMeldSortKeyLE (left right : Nat × Nat) : Prop :=
  left.1 < right.1 ∨ (left.1 = right.1 ∧ left.2 ≤ right.2)

private theorem fixedMeldSortKeyLE_trans {first second third : Nat × Nat}
    (hfirst : fixedMeldSortKeyLE first second)
    (hsecond : fixedMeldSortKeyLE second third) :
    fixedMeldSortKeyLE first third := by
  simp only [fixedMeldSortKeyLE] at *
  omega

private theorem sortFixedMelds_keys_pairwise (melds : List FixedMeld) :
    List.Pairwise fixedMeldSortKeyLE
      ((sortFixedMelds melds).map fixedMeldSortKey) := by
  have hinsert :
      ∀ meld sorted,
        List.Pairwise (fun left right =>
          fixedMeldSortKeyLE (fixedMeldSortKey left) (fixedMeldSortKey right)) sorted →
        List.Pairwise (fun left right =>
          fixedMeldSortKeyLE (fixedMeldSortKey left) (fixedMeldSortKey right))
          (insertFixedMeld meld sorted) := by
    intro meld sorted hsorted
    induction sorted with
    | nil => simp [insertFixedMeld]
    | cons first rest ih =>
        rcases List.pairwise_cons.mp hsorted with ⟨hfirstRest, hrest⟩
        by_cases hbefore :
            (decide (meld.index < first.index) ||
              (meld.index == first.index &&
                decide (meld.redMask ≤ first.redMask))) = true
        · have hle : fixedMeldSortKeyLE (fixedMeldSortKey meld)
              (fixedMeldSortKey first) := by
            simpa [fixedMeldSortKeyLE, fixedMeldSortKey,
              Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] using hbefore
          simp only [insertFixedMeld, ite_eq_left hbefore]
          apply List.pairwise_cons.mpr
          refine ⟨?_, hsorted⟩
          intro item hitem
          rcases List.mem_cons.mp hitem with rfl | hitem
          · exact hle
          · exact fixedMeldSortKeyLE_trans hle (hfirstRest item hitem)
        · have hle : fixedMeldSortKeyLE (fixedMeldSortKey first)
              (fixedMeldSortKey meld) := by
            simp only [fixedMeldSortKeyLE, fixedMeldSortKey,
              Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, not_or,
              not_and, decide_eq_true_eq] at hbefore ⊢
            omega
          simp only [insertFixedMeld, ite_eq_right hbefore]
          apply List.pairwise_cons.mpr
          refine ⟨?_, ih hrest⟩
          intro item hitem
          have hmem : item ∈ meld :: rest :=
            (insertFixedMeld_perm meld rest).mem_iff.mp hitem
          rcases List.mem_cons.mp hmem with rfl | hmem
          · exact hle
          · exact hfirstRest item hmem
  have hsort :
      ∀ (pending sorted : List FixedMeld),
        List.Pairwise (fun left right =>
          fixedMeldSortKeyLE (fixedMeldSortKey left) (fixedMeldSortKey right)) sorted →
        List.Pairwise (fun left right =>
          fixedMeldSortKeyLE (fixedMeldSortKey left) (fixedMeldSortKey right))
          (pending.foldl (fun result meld => insertFixedMeld meld result) sorted) := by
    intro pending
    induction pending with
    | nil => intro sorted hsorted; exact hsorted
    | cons meld rest ih =>
        intro sorted hsorted
        simp only [List.foldl_cons]
        exact ih (insertFixedMeld meld sorted) (hinsert meld sorted hsorted)
  rw [List.pairwise_map]
  exact hsort melds [] (by simp)

private theorem sortFixedMelds_keys_eq_of_perm
    (left right : List FixedMeld) (hperm : left.Perm right) :
    (sortFixedMelds left).map fixedMeldSortKey =
      (sortFixedMelds right).map fixedMeldSortKey := by
  apply List.Perm.eq_of_pairwise (le := fixedMeldSortKeyLE)
  · intro a b _ _ hab hba
    simp only [fixedMeldSortKeyLE] at hab hba
    apply Prod.ext <;> omega
  · exact sortFixedMelds_keys_pairwise left
  · exact sortFixedMelds_keys_pairwise right
  · exact ((sortFixedMelds_perm left).trans
      (hperm.trans (sortFixedMelds_perm right).symm)).map fixedMeldSortKey

private def redMaskHas (mask : Nat) : Suit → Bool
  | .man => mask % 2 == 1
  | .pin => mask / 2 % 2 == 1
  | .sou => mask / 4 % 2 == 1

private theorem fixedMeld_redMaskHas (meld : FixedMeld) (suit : Suit) :
    redMaskHas meld.redMask suit = decide (meld.tiles.count (.akaFive suit) > 0) := by
  cases suit <;>
    by_cases hman : meld.tiles.count (.akaFive .man) > 0 <;>
    by_cases hpin : meld.tiles.count (.akaFive .pin) > 0 <;>
    by_cases hsou : meld.tiles.count (.akaFive .sou) > 0 <;>
    simp [redMaskHas, FixedMeld.redMask, hman, hpin, hsou]

theorem redLocation_sorted_perm
    (left right : HandSnapshot) (suit : Suit)
    (hstanding : left.standing = right.standing)
    (hperm : left.fixedMelds.Perm right.fixedMelds) :
    redLocation left (sortFixedMelds left.fixedMelds) suit =
      redLocation right (sortFixedMelds right.fixedMelds) suit := by
  have hkeys := sortFixedMelds_keys_eq_of_perm left.fixedMelds right.fixedMelds hperm
  have hpredicate :
      (fun meld : FixedMeld => decide (meld.tiles.count (.akaFive suit) > 0)) =
        (fun meld => redMaskHas meld.redMask suit) := by
    funext meld
    exact (fixedMeld_redMaskHas meld suit).symm
  have hfind :
      (sortFixedMelds left.fixedMelds).findIdx?
          (fun meld => meld.tiles.count (.akaFive suit) > 0) =
        (sortFixedMelds right.fixedMelds).findIdx?
          (fun meld => meld.tiles.count (.akaFive suit) > 0) := by
    rw [hpredicate]
    change (sortFixedMelds left.fixedMelds).findIdx?
        ((fun key : Nat × Nat => redMaskHas key.2 suit) ∘ fixedMeldSortKey) =
      (sortFixedMelds right.fixedMelds).findIdx?
        ((fun key : Nat × Nat => redMaskHas key.2 suit) ∘ fixedMeldSortKey)
    rw [← List.findIdx?_map, ← List.findIdx?_map, hkeys]
  simp [redLocation, hstanding, hfind]

theorem rankValidHandSnapshot_perm
    (left right : HandSnapshot) (hequivalent : left.Equivalent right) :
    rankValidHandSnapshot left = rankValidHandSnapshot right := by
  obtain ⟨hstanding, hperm⟩ := hequivalent
  have hcount : left.fixedMeldCount = right.fixedMeldCount :=
    List.Perm.length_eq hperm
  have hnormalized : left.normalizedStanding = right.normalizedStanding := by
    exact congrArg Tile37Counts.normalized hstanding
  have hkeys := sortFixedMelds_keys_eq_of_perm left.fixedMelds right.fixedMelds hperm
  have hindices :
      (sortFixedMelds left.fixedMelds).map FixedMeld.index =
        (sortFixedMelds right.fixedMelds).map FixedMeld.index := by
    have h := congrArg (List.map Prod.fst) hkeys
    simpa [List.map_map, fixedMeldSortKey, Function.comp_def] using h
  have hman := redLocation_sorted_perm left right .man hstanding hperm
  have hpin := redLocation_sorted_perm left right .pin hstanding hperm
  have hsou := redLocation_sorted_perm left right .sou hstanding hperm
  simp only [rankValidHandSnapshot, hcount, hstanding, hnormalized, hindices,
    hman, hpin, hsou]

theorem meldedHandEncodeNat_perm
    (left right : HandSnapshot) (hequivalent : left.Equivalent right) :
    meldedHandEncodeNat left = meldedHandEncodeNat right := by
  unfold meldedHandEncodeNat
  rw [HandSnapshot.validForKey37_perm left right hequivalent,
    rankValidHandSnapshot_perm left right hequivalent]

theorem HandSnapshotKey37.encode_perm
    (left right : HandSnapshot) (hequivalent : left.Equivalent right) :
    HandSnapshotKey37.encode left = HandSnapshotKey37.encode right := by
  have hsame (candidate : HandSnapshot) : candidate.same left = candidate.same right := by
    apply Bool.eq_iff_iff.mpr
    rw [HandSnapshot.same_iff_equivalent, HandSnapshot.same_iff_equivalent]
    constructor
    · intro h
      exact h.trans hequivalent
    · intro h
      exact h.trans hequivalent.symm
  have hranked (rank : Nat) :
      encodeRankedHandSnapshot left rank = encodeRankedHandSnapshot right rank := by
    unfold encodeRankedHandSnapshot
    split
    · rfl
    · cases hdecode : HandSnapshotKey37.decode ⟨Int.ofNat rank⟩ with
      | error error => rfl
      | ok decoded => simp only [hsame decoded]
  change (meldedHandEncodeNat left).bind (encodeRankedHandSnapshot left) =
    (meldedHandEncodeNat right).bind (encodeRankedHandSnapshot right)
  rw [meldedHandEncodeNat_perm left right hequivalent, funext hranked]

private theorem normalize_ordinary_multiset (tiles : Multiset Tile37)
    (hnored : ∀ suit, Tile37.akaFive suit ∉ tiles) :
    (tiles.map Tile37.normalized).map Tile37.normal = tiles := by
  induction tiles using Multiset.induction_on with
  | empty => simp
  | @cons tile rest ih =>
      have hrest : ∀ suit, Tile37.akaFive suit ∉ rest := by
        intro suit hmem
        exact hnored suit (Multiset.mem_cons_of_mem hmem)
      cases tile with
      | normal tile =>
          simp [Tile37.normalized, ih hrest]
      | akaFive suit =>
          exact (hnored suit (by simp)).elim

theorem FixedMeld.ofShape_eq_of_no_red
    (meld : FixedMeld) (hcomposition : meld.hasValidComposition = true)
    (hnored : ∀ suit, Tile37.akaFive suit ∉ meld.tiles) :
    FixedMeld.ofShape meld.shape = meld := by
  have htiles : meld.tiles.map Tile37.normalized = meld.shape.occupiedTiles := by
    exact of_decide_eq_true hcomposition
  cases meld with
  | mk shape tiles =>
      simp only [FixedMeld.ofShape]
      congr 1
      rw [← htiles]
      exact normalize_ordinary_multiset tiles hnored

theorem Tile37Counts.fromNormalized_eq_of_no_red
    (counts : Tile37Counts) (hnored : ∀ suit, counts (.akaFive suit) = 0) :
    Tile37Counts.fromNormalized counts.normalized = counts := by
  funext identity
  cases identity with
  | akaFive suit => simp [Tile37Counts.fromNormalized, hnored]
  | normal tile =>
      cases tile with
      | honor rank => simp [Tile37Counts.fromNormalized, Tile37Counts.normalized]
      | suited suit rank =>
          simp [Tile37Counts.fromNormalized, Tile37Counts.normalized, hnored suit]

theorem fixedComboRank_sorted_fixedMelds_bound
    (melds : List FixedMeld) (hcount : melds.length ≤ 4) :
    fixedComboRank ((sortFixedMelds melds).map FixedMeld.index) <
      fixedComboCount melds.length := by
  let sorted := sortFixedMelds melds
  have hpair := sortFixedMelds_index_pairwise melds
  have hsorted : List.Pairwise (· ≤ ·) (sorted.map FixedMeld.index) := by
    simpa [sorted, List.pairwise_map] using hpair
  have hrange : ∀ index ∈ sorted.map FixedMeld.index, index < 403 := by
    intro index hmem
    obtain ⟨meld, hmem, rfl⟩ := List.mem_map.mp hmem
    exact FixedMeldShape.index_lt_403 meld.shape
  have hminimum : ∀ index ∈ sorted.map FixedMeld.index, 0 ≤ index := by
    intro index _
    omega
  have hsortedLength : (sorted.map FixedMeld.index).length = melds.length := by
    simp [sorted, sortFixedMelds_length]
  have hsortedBound : (sorted.map FixedMeld.index).length ≤ 4 := by
    rw [hsortedLength]
    exact hcount
  change fixedComboRank (sorted.map FixedMeld.index) <
    fixedComboCount melds.length
  unfold fixedComboRank fixedComboCount
  rw [hsortedLength]
  simpa [hsortedLength] using
    fixedComboRankFrom_sorted_bound 0 (sorted.map FixedMeld.index)
      hsortedBound hsorted hrange hminimum

theorem fixedComboUnrank_sorted_fixedMelds_roundtrip
    (melds : List FixedMeld) (hcount : melds.length ≤ 4) :
    fixedComboUnrank melds.length
      (fixedComboRank ((sortFixedMelds melds).map FixedMeld.index)) =
        some ((sortFixedMelds melds).map FixedMeld.index) := by
  let indices := (sortFixedMelds melds).map FixedMeld.index
  have hlen : indices.length = melds.length := by
    simp [indices, sortFixedMelds_length]
  have hsorted : List.Pairwise (· ≤ ·) indices := by
    simpa [indices, List.pairwise_map] using sortFixedMelds_index_pairwise melds
  have hrange : ∀ index ∈ indices, index < 403 := by
    intro index hmem
    obtain ⟨meld, _, rfl⟩ := List.mem_map.mp hmem
    exact FixedMeldShape.index_lt_403 meld.shape
  have hround := fixedComboUnrank_sorted_roundtrip indices
    (by rw [hlen]; exact hcount) hsorted hrange
  simpa [indices, hlen] using hround

theorem meldedHandDecodeBase_decodeSegment_ranked_valid
    (input : HandSnapshot) (key : Int)
    (hvalid : input.validForKey37 = .ok ()) :
    let sorted := sortFixedMelds input.fixedMelds
    let handCount := countDigitsExactly Tile.all input.standing.total
    let fixedRank := fixedComboRank (sorted.map FixedMeld.index)
    let handRank := vectorRank input.normalizedStanding input.standing.total
    meldedHandDecodeBase.decodeSegment key input.fixedMeldCount input.standing.total
      handCount (fixedComboCount input.fixedMeldCount)
      (fixedRank * handCount + handRank) =
        .ok { standing := Tile37Counts.fromNormalized input.normalizedStanding,
              fixedMelds := sorted.map (fun meld => FixedMeld.ofShape meld.shape) } := by
  dsimp only
  let sorted := sortFixedMelds input.fixedMelds
  let handCount := countDigitsExactly Tile.all input.standing.total
  let fixedRank := fixedComboRank (sorted.map FixedMeld.index)
  let handRank := vectorRank input.normalizedStanding input.standing.total
  have hrank := validForKey37_normalizedStanding_rank_roundtrip input hvalid
  have hhand : handRank < handCount := hrank.1
  have hcount : input.fixedMelds.length ≤ 4 :=
    validForKey37_success_meld_count input hvalid
  have hfixed : fixedRank < fixedComboCount input.fixedMeldCount := by
    simpa [fixedRank, sorted, HandSnapshot.fixedMeldCount] using
      fixedComboRank_sorted_fixedMelds_bound input.fixedMelds hcount
  have hunrank :
      fixedComboUnrank input.fixedMeldCount fixedRank =
        some (sorted.map FixedMeld.index) := by
    simpa [fixedRank, sorted, HandSnapshot.fixedMeldCount] using
      fixedComboUnrank_sorted_fixedMelds_roundtrip input.fixedMelds hcount
  have hdiv : (fixedRank * handCount + handRank) / handCount = fixedRank := by
    rw [Nat.mul_comm fixedRank handCount, Nat.mul_add_div (by omega)]
    simp [Nat.div_eq_of_lt hhand]
  have hmod : (fixedRank * handCount + handRank) % handCount = handRank := by
    rw [Nat.mul_comm fixedRank handCount, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt hhand
  have hmelds :
      (sorted.map FixedMeld.index).map FixedMeld.ofIndex =
        (sorted.map (fun meld => FixedMeld.ofShape meld.shape)).map some := by
    simp [List.map_map, FixedMeld.index, fixedMeld_ofIndex_ofShape_roundtrip]
  change meldedHandDecodeBase.decodeSegment key input.fixedMeldCount
    input.standing.total handCount (fixedComboCount input.fixedMeldCount)
    (fixedRank * handCount + handRank) = _
  simp [meldedHandDecodeBase.decodeSegment, hdiv, hmod, Nat.not_le_of_gt hfixed,
    hunrank, hmelds, hrank.2, handRank, FixedMeld.index,
    fixedMeld_ofIndex_ofShape_roundtrip, Function.comp_def, sorted]
  rfl

theorem meldKeyOffset_mono : Monotone (fun count => meldKeyOffset count false) := by
  apply monotone_nat_of_le_succ
  intro count
  rw [meldKeyOffset_thirteen_fourteen_step]
  omega

theorem meldedHandDecodeBase_find_segment
    (key : Int) (target rank : Nat) (base14 : Bool)
    (htarget : target < 5)
    (hrank : rank <
      countDigitsExactly Tile.all (if base14 then 14 - 3 * target else 13 - 3 * target) *
        fixedComboCount target) :
    meldedHandDecodeBase.find key (meldKeyOffset target base14 + rank) 0 0 =
      meldedHandDecodeBase.decodeSegment key target
        (if base14 then 14 - 3 * target else 13 - 3 * target)
        (countDigitsExactly Tile.all (if base14 then 14 - 3 * target else 13 - 3 * target))
        (fixedComboCount target) rank := by
  have hstart : meldKeyOffset target false ≤ meldKeyOffset target base14 := by
    cases base14
    · rfl
    · rw [meldKeyOffset_fourteen_starts_after_thirteen]
      omega
  have hsearch :
      ∀ distance start, start + distance = target →
        meldedHandDecodeBase.find key (meldKeyOffset target base14 + rank)
          start (meldKeyOffset start false) =
        meldedHandDecodeBase.decodeSegment key target
          (if base14 then 14 - 3 * target else 13 - 3 * target)
          (countDigitsExactly Tile.all
            (if base14 then 14 - 3 * target else 13 - 3 * target))
          (fixedComboCount target) rank := by
    intro distance
    induction distance with
    | zero =>
        intro start heq
        have : start = target := by omega
        subst start
        rw [meldedHandDecodeBase.find.eq_1]
        cases base14 with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hrank ⊢
            have hbelow :
                meldKeyOffset target false + rank <
                  meldKeyOffset target false +
                    countDigitsExactly Tile.all (13 - 3 * target) *
                      fixedComboCount target := by omega
            simp only [Nat.not_le_of_gt htarget, hbelow, ↓reduceIte, Nat.add_sub_cancel_left]
        | true =>
            simp only [↓reduceIte] at hrank ⊢
            rw [meldKeyOffset_fourteen_starts_after_thirteen]
            have hnot :
                ¬(meldKeyOffset target false +
                    countDigitsExactly Tile.all (13 - 3 * target) *
                      fixedComboCount target + rank <
                  meldKeyOffset target false +
                    countDigitsExactly Tile.all (13 - 3 * target) *
                      fixedComboCount target) := by omega
            have hbelow :
                meldKeyOffset target false +
                    countDigitsExactly Tile.all (13 - 3 * target) *
                      fixedComboCount target + rank <
                  meldKeyOffset target false +
                    countDigitsExactly Tile.all (13 - 3 * target) *
                      fixedComboCount target +
                    countDigitsExactly Tile.all (14 - 3 * target) *
                      fixedComboCount target := by omega
            simp only [Nat.not_le_of_gt htarget, hnot, hbelow, ↓reduceIte]
            congr 1
            omega
    | succ distance ih =>
        intro start heq
        have hnext : start + 1 ≤ target := by omega
        have hnextOffset := meldKeyOffset_mono hnext
        change meldKeyOffset (start + 1) false ≤ meldKeyOffset target false at hnextOffset
        have hstep := meldKeyOffset_thirteen_fourteen_step start
        have hskip :
            meldKeyOffset start false +
                countDigitsExactly Tile.all (13 - 3 * start) * fixedComboCount start +
                countDigitsExactly Tile.all (14 - 3 * start) * fixedComboCount start ≤
              meldKeyOffset target base14 + rank := by omega
        rw [meldedHandDecodeBase.find.eq_1]
        have hstartLt : start < 5 := by omega
        have hnot13 :
            ¬(meldKeyOffset target base14 + rank <
              meldKeyOffset start false +
                countDigitsExactly Tile.all (13 - 3 * start) * fixedComboCount start) := by omega
        have hnot14 :
            ¬(meldKeyOffset target base14 + rank <
              meldKeyOffset start false +
                countDigitsExactly Tile.all (13 - 3 * start) * fixedComboCount start +
                countDigitsExactly Tile.all (14 - 3 * start) * fixedComboCount start) := by omega
        simp only [Nat.not_le_of_gt hstartLt, hnot13, hnot14, ↓reduceIte]
        rw [← hstep]
        exact ih (start + 1) (by omega)
  simpa [meldKeyOffset] using hsearch target 0 (by omega)

theorem meldedHandDecodeBase_segment
    (target rank : Nat) (base14 : Bool)
    (htarget : target < 5)
    (hrank : rank <
      countDigitsExactly Tile.all (if base14 then 14 - 3 * target else 13 - 3 * target) *
        fixedComboCount target) :
    meldedHandDecodeBase (Int.ofNat (meldKeyOffset target base14 + rank)) =
      meldedHandDecodeBase.decodeSegment
        (Int.ofNat (meldKeyOffset target base14 + rank)) target
        (if base14 then 14 - 3 * target else 13 - 3 * target)
        (countDigitsExactly Tile.all (if base14 then 14 - 3 * target else 13 - 3 * target))
        (fixedComboCount target) rank := by
  have hnext := meldKeyOffset_mono (show target + 1 ≤ 5 by omega)
  change meldKeyOffset (target + 1) false ≤ meldKeyOffset 5 false at hnext
  have hstep := meldKeyOffset_thirteen_fourteen_step target
  have hlimit : meldKeyOffset target base14 + rank < meldKeyMax := by
    rw [meldKeyMax_eq_after_all_meld_counts]
    cases base14 with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hrank
        omega
    | true =>
        simp only [↓reduceIte] at hrank
        rw [meldKeyOffset_fourteen_starts_after_thirteen]
        omega
  simp only [meldedHandDecodeBase, ↓reduceIte,
    Int.ofNat_eq_natCast, Int.toNat_natCast, Nat.not_le_of_gt hlimit]
  exact meldedHandDecodeBase_find_segment _ target rank base14 htarget hrank

theorem meldedHandDecodeBase_ranked_valid
    (input : HandSnapshot) (hvalid : input.validForKey37 = .ok ()) :
    let sorted := sortFixedMelds input.fixedMelds
    let handCount := countDigitsExactly Tile.all input.standing.total
    let fixedRank := fixedComboRank (sorted.map FixedMeld.index)
    let handRank := vectorRank input.normalizedStanding input.standing.total
    let base14 := decide (input.standing.total = 14 - 3 * input.fixedMeldCount)
    meldedHandDecodeBase (Int.ofNat
      (meldKeyOffset input.fixedMeldCount base14 + fixedRank * handCount + handRank)) =
        .ok { standing := Tile37Counts.fromNormalized input.normalizedStanding,
              fixedMelds := sorted.map (fun meld => FixedMeld.ofShape meld.shape) } := by
  dsimp only
  let sorted := sortFixedMelds input.fixedMelds
  let handCount := countDigitsExactly Tile.all input.standing.total
  let fixedRank := fixedComboRank (sorted.map FixedMeld.index)
  let handRank := vectorRank input.normalizedStanding input.standing.total
  let base14 := decide (input.standing.total = 14 - 3 * input.fixedMeldCount)
  have hcount : input.fixedMeldCount ≤ 4 :=
    validForKey37_success_meld_count input hvalid
  have htotal := validForKey37_success_hand_total input hvalid
  have hhand : handRank < handCount :=
    (validForKey37_normalizedStanding_rank_roundtrip input hvalid).1
  have hfixed : fixedRank < fixedComboCount input.fixedMeldCount := by
    simpa [fixedRank, sorted, HandSnapshot.fixedMeldCount] using
      fixedComboRank_sorted_fixedMelds_bound input.fixedMelds
        (by simpa [HandSnapshot.fixedMeldCount] using hcount)
  have hrank :
      fixedRank * handCount + handRank <
        handCount * fixedComboCount input.fixedMeldCount := by
    calc
      _ < fixedRank * handCount + handCount := Nat.add_lt_add_left hhand _
      _ = (fixedRank + 1) * handCount := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ fixedComboCount input.fixedMeldCount * handCount :=
        Nat.mul_le_mul_right handCount (by omega)
      _ = _ := Nat.mul_comm _ _
  have htotalSelect :
      (if base14 then 14 - 3 * input.fixedMeldCount else
        13 - 3 * input.fixedMeldCount) = input.standing.total := by
    by_cases h : input.standing.total = 14 - 3 * input.fixedMeldCount
    · simp [base14, h]
    · simp [base14, h]
      rcases htotal with h13 | h14
      · exact h13.symm
      · exact (h h14).elim
  have hdecode := meldedHandDecodeBase_segment input.fixedMeldCount
    (fixedRank * handCount + handRank) base14 (by omega)
    (by simpa [htotalSelect, handCount] using hrank)
  rw [htotalSelect] at hdecode
  have hsegment := meldedHandDecodeBase_decodeSegment_ranked_valid input
    (Int.ofNat (meldKeyOffset input.fixedMeldCount base14 +
      (fixedRank * handCount + handRank))) hvalid
  change meldedHandDecodeBase (Int.ofNat
    (meldKeyOffset input.fixedMeldCount base14 + fixedRank * handCount + handRank)) = _
  rw [Nat.add_assoc, hdecode]
  exact hsegment

theorem meldedHandDecodeBase_success_lt_max
    (base : Nat) (output : HandSnapshot)
    (hdecode : meldedHandDecodeBase (Int.ofNat base) = .ok output) :
    base < meldKeyMax := by
  by_contra hbound
  have htooLarge : meldKeyMax ≤ base := Nat.le_of_not_gt hbound
  simp [meldedHandDecodeBase, htooLarge] at hdecode

theorem meldedHandDecodeBeforeValidation_parts
    (base man pin sou : Nat) (ordinary afterMan afterPin output : HandSnapshot)
    (hbase : base < meldKeyMax)
    (hman : man < 6) (hpin : pin < 6) (hsou : sou < 6)
    (hdecode : meldedHandDecodeBase (Int.ofNat base) = .ok ordinary)
    (happlyMan : applyRedLocation ordinary .man man = .ok afterMan)
    (happlyPin : applyRedLocation afterMan .pin pin = .ok afterPin)
    (happlySou : applyRedLocation afterPin .sou sou = .ok output) :
    meldedHandDecodeBeforeValidation (Int.ofNat (base * 216 + (man + 6 * pin + 36 * sou))) =
      .ok output := by
  let red := man + 6 * pin + 36 * sou
  have hred : red < 216 := by dsimp [red]; omega
  have hlimit : base * 216 + red < meldKeyMax * 216 := by omega
  have hdiv : (base * 216 + red) / 216 = base := by omega
  have hmod : (base * 216 + red) % 216 = red := by omega
  have hmanDigit : red % 6 = man := by dsimp [red]; omega
  have hpinDigit : red / 6 % 6 = pin := by dsimp [red]; omega
  have hsouDigit : red / 36 = sou := by dsimp [red]; omega
  change meldedHandDecodeBeforeValidation (Int.ofNat (base * 216 + red)) = _
  have hguard : ¬(Int.ofNat (base * 216 + red) < 0 ∨
      (Int.ofNat (base * 216 + red)).toNat ≥ meldKeyMax * 216) := by
    simp only [Int.ofNat_eq_natCast, Int.toNat_natCast]
    exact not_or.mpr ⟨not_lt_of_ge (Int.natCast_nonneg _), Nat.not_le_of_gt hlimit⟩
  unfold meldedHandDecodeBeforeValidation
  rw [ite_eq_right hguard]
  simp only [Int.ofNat_eq_natCast, Int.toNat_natCast, hdiv, hmod,
    hmanDigit, hpinDigit, hsouDigit]
  change (meldedHandDecodeBase (Int.ofNat base)).bind (fun first =>
    (applyRedLocation first .man man).bind (fun second =>
      (applyRedLocation second .pin pin).bind (fun third =>
        applyRedLocation third .sou sou))) = .ok output
  simp only [hdecode, Except.bind, happlyMan, happlyPin, happlySou]

theorem HandSnapshotKey37.encode_of_unchecked_roundtrip
    (input decoded : HandSnapshot) (rank : Nat)
    (hraw : meldedHandEncodeNat input = .ok rank)
    (hdecode : meldedHandDecodeBeforeValidation (Int.ofNat rank) = .ok decoded)
    (hequivalent : decoded.Equivalent input) :
    HandSnapshotKey37.encode input = .ok ⟨Int.ofNat rank⟩ := by
  have hvalid := meldedHandEncodeNat_success_valid input rank hraw
  have hreencode : meldedHandEncodeNat decoded = .ok rank := by
    rw [meldedHandEncodeNat_perm decoded input hequivalent]
    exact hraw
  have hdecodedValid : decoded.validForKey37 = .ok () := by
    rw [HandSnapshot.validForKey37_perm decoded input hequivalent]
    exact hvalid
  have hunchecked :
      meldedHandDecodeUnchecked (Int.ofNat rank) = .ok decoded := by
    change (meldedHandDecodeBeforeValidation (Int.ofNat rank)).bind
      validateDecodedHandSnapshot = .ok decoded
    rw [hdecode]
    change validateDecodedHandSnapshot decoded = .ok decoded
    simp [validateDecodedHandSnapshot, hdecodedValid]
  have hrange := meldedHandDecodeUnchecked_success_range _ decoded hunchecked
  have hlimit : rank ≤ fixedKeyLimit.toNat := by
    have hlt : rank < HandSnapshotKey37.keyMax := by
      simpa using hrange.2
    exact Nat.le_trans (Nat.le_of_lt hlt) HandSnapshotKey37.keyMax_le_fixedKeyLimit
  have hlimitInt : Int.ofNat rank ≤ fixedKeyLimit := by
    have hcast : Int.ofNat rank ≤ Int.ofNat fixedKeyLimit.toNat :=
      Int.ofNat_le.mpr hlimit
    have hnonnegative : 0 ≤ fixedKeyLimit := by decide
    simpa [Int.toNat_of_nonneg hnonnegative] using hcast
  have hcheck :
      reencodeDecodedHandSnapshot ⟨Int.ofNat rank⟩ decoded = .ok decoded := by
    simp [reencodeDecodedHandSnapshot, hreencode]
    rfl
  have hchecked :
      decodeHandSnapshotChecked ⟨Int.ofNat rank⟩ = .ok decoded := by
    change (meldedHandDecodeUnchecked (Int.ofNat rank)).bind
      (reencodeDecodedHandSnapshot ⟨Int.ofNat rank⟩) = .ok decoded
    rw [hunchecked]
    exact hcheck
  have hpublicDecode :
      HandSnapshotKey37.decode ⟨Int.ofNat rank⟩ = .ok decoded := by
    have hguard : ¬(Int.ofNat rank < 0 ∨ Int.ofNat rank > fixedKeyLimit) :=
      not_or.mpr ⟨not_lt_of_ge (Int.natCast_nonneg _), not_lt_of_ge hlimitInt⟩
    simp only [HandSnapshotKey37.decode, hguard, ↓reduceIte]
    exact hchecked
  have hsame : HandSnapshot.same decoded input = true :=
    (HandSnapshot.same_iff_equivalent decoded input).mpr hequivalent
  change (meldedHandEncodeNat input).bind
    (encodeRankedHandSnapshot input) = _
  rw [hraw]
  change encodeRankedHandSnapshot input rank = _
  unfold encodeRankedHandSnapshot
  rw [ite_eq_right (Nat.not_lt_of_ge hlimit), hpublicDecode]
  simp only [hsame, ↓reduceIte]
  rfl

theorem HandSnapshotKey37.encode_of_red_restoration
    (input : HandSnapshot) (hvalid : input.validForKey37 = .ok ())
    (hrestore :
      let sorted := sortFixedMelds input.fixedMelds
      let ordinary : HandSnapshot :=
        { standing := Tile37Counts.fromNormalized input.normalizedStanding,
          fixedMelds := sorted.map (fun meld => FixedMeld.ofShape meld.shape) }
      ∃ afterMan afterPin decoded,
        applyRedLocation ordinary .man (redLocation input sorted .man) = .ok afterMan ∧
        applyRedLocation afterMan .pin (redLocation input sorted .pin) = .ok afterPin ∧
        applyRedLocation afterPin .sou (redLocation input sorted .sou) = .ok decoded ∧
        decoded.Equivalent input) :
    ∃ key, HandSnapshotKey37.encode input = .ok key := by
  let sorted := sortFixedMelds input.fixedMelds
  let ordinary : HandSnapshot :=
    { standing := Tile37Counts.fromNormalized input.normalizedStanding,
      fixedMelds := sorted.map (fun meld => FixedMeld.ofShape meld.shape) }
  let base :=
    meldKeyOffset input.fixedMeldCount
        (decide (input.standing.total = 14 - 3 * input.fixedMeldCount)) +
      fixedComboRank (sorted.map FixedMeld.index) *
        countDigitsExactly Tile.all input.standing.total +
      vectorRank input.normalizedStanding input.standing.total
  let man := redLocation input sorted .man
  let pin := redLocation input sorted .pin
  let sou := redLocation input sorted .sou
  let rank := base * 216 + (man + 6 * pin + 36 * sou)
  have hbaseDecode : meldedHandDecodeBase (Int.ofNat base) = .ok ordinary := by
    exact meldedHandDecodeBase_ranked_valid input hvalid
  have hbase : base < meldKeyMax :=
    meldedHandDecodeBase_success_lt_max base ordinary hbaseDecode
  have hsorted : sorted.length ≤ 4 := by
    rw [sortFixedMelds_length]
    exact validForKey37_success_meld_count input hvalid
  have hraw : meldedHandEncodeNat input = .ok rank := by
    change (input.validForKey37).bind (fun _ => rankValidHandSnapshot input) = _
    rw [hvalid]
    rfl
  obtain ⟨afterMan, afterPin, decoded, happlyMan, happlyPin, happlySou, hequiv⟩ :=
    hrestore
  have hdecode : meldedHandDecodeBeforeValidation (Int.ofNat rank) = .ok decoded :=
    meldedHandDecodeBeforeValidation_parts base man pin sou ordinary afterMan afterPin decoded
      hbase (redLocation_lt_six input sorted .man hsorted)
      (redLocation_lt_six input sorted .pin hsorted)
      (redLocation_lt_six input sorted .sou hsorted)
      hbaseDecode happlyMan happlyPin happlySou
  exact ⟨⟨Int.ofNat rank⟩,
    HandSnapshotKey37.encode_of_unchecked_roundtrip input decoded rank hraw hdecode hequiv⟩

private def partiallyRestoredStanding
    (counts : Tile37Counts) (restored : Suit → Bool) : Tile37Counts
  | .normal (.suited suit rank) =>
      if restored suit then counts (.normal (.suited suit rank))
      else counts.normalized (.suited suit rank)
  | .normal (.honor rank) => counts (.normal (.honor rank))
  | .akaFive suit => if restored suit then counts (.akaFive suit) else 0

private def partiallyRestoredTile (restored : Suit → Bool) : Tile37 → Tile37
  | .normal tile => .normal tile
  | .akaFive suit =>
      if restored suit then .akaFive suit else .normal (.suited suit 4)

private def partiallyRestoredMeld (restored : Suit → Bool) (meld : FixedMeld) : FixedMeld :=
  { meld with tiles := meld.tiles.map (partiallyRestoredTile restored) }

private theorem partiallyRestoredTiles_no_red_change
    (tiles : Multiset Tile37) (restored : Suit → Bool) (suit : Suit)
    (hnored : Tile37.akaFive suit ∉ tiles) :
    tiles.map (partiallyRestoredTile
        (fun other => if other = suit then true else restored other)) =
      tiles.map (partiallyRestoredTile restored) := by
  apply Multiset.map_congr rfl
  intro tile hmem
  cases tile with
  | normal tile => rfl
  | akaFive other =>
      have hother : other ≠ suit := by
        intro heq
        subst other
        exact hnored hmem
      simp [partiallyRestoredTile, hother]

private theorem partiallyRestoredTiles_one_red
    (tiles : Multiset Tile37) (restored : Suit → Bool) (suit : Suit)
    (hrestored : restored suit = false)
    (hred : tiles.count (.akaFive suit) = 1) :
    Multiset.cons (.akaFive suit)
        ((tiles.map (partiallyRestoredTile restored)).erase
          (.normal (.suited suit 4))) =
      tiles.map (partiallyRestoredTile
        (fun other => if other = suit then true else restored other)) := by
  have hmem : Tile37.akaFive suit ∈ tiles := Multiset.count_pos.mp (by omega)
  have hsplit := Multiset.cons_erase hmem
  have hnored : Tile37.akaFive suit ∉ tiles.erase (.akaFive suit) := by
    apply Multiset.count_eq_zero.mp
    rw [Multiset.count_erase_self, hred]
  have hother :=
    partiallyRestoredTiles_no_red_change (tiles.erase (.akaFive suit))
      restored suit hnored
  calc
    _ = Multiset.cons (.akaFive suit)
          ((tiles.erase (.akaFive suit)).map (partiallyRestoredTile restored)) := by
        rw [← hsplit]
        simp [partiallyRestoredTile, hrestored, Multiset.erase_cons_head]
    _ = Multiset.cons (.akaFive suit)
          ((tiles.erase (.akaFive suit)).map
            (partiallyRestoredTile
              (fun other => if other = suit then true else restored other))) := by
        rw [hother]
    _ = _ := by
        rw [← hsplit]
        simp [partiallyRestoredTile]

private theorem applyRedLocation_partialMeld
    (standing : Tile37Counts) (melds : List FixedMeld) (restored : Suit → Bool)
    (suit : Suit) (index : Nat) (meld : FixedMeld)
    (hrestored : restored suit = false)
    (hget : melds[index]? = some meld)
    (hred : meld.tiles.count (.akaFive suit) = 1) :
    applyRedLocation
        { standing := standing, fixedMelds := melds.map (partiallyRestoredMeld restored) }
        suit (index + 2) =
      .ok { standing := standing,
            fixedMelds := (melds.map (partiallyRestoredMeld restored)).set index
              (partiallyRestoredMeld
                (fun other => if other = suit then true else restored other) meld) } := by
  have hget' :
      (melds.map (partiallyRestoredMeld restored))[index]? =
        some (partiallyRestoredMeld restored meld) := by
    rw [List.getElem?_map, hget]
    rfl
  have hmem : Tile37.akaFive suit ∈ meld.tiles := Multiset.count_pos.mp (by omega)
  have hnormal :
      ¬∀ tile ∈ meld.tiles, partiallyRestoredTile restored tile ≠
        Tile37.normal (.suited suit 4) := by
    intro h
    exact h (.akaFive suit) hmem (by simp [partiallyRestoredTile, hrestored])
  have hreplace := partiallyRestoredTiles_one_red meld.tiles restored suit hrestored hred
  simp [applyRedLocation, hget', hnormal, partiallyRestoredMeld, hreplace]
  rfl

private theorem partiallyRestoredMelds_set
    (melds : List FixedMeld) (restored : Suit → Bool) (suit : Suit)
    (index : Nat) (meld : FixedMeld) (hget : melds[index]? = some meld)
    (hothers : ∀ otherIndex other, otherIndex ≠ index →
      melds[otherIndex]? = some other → Tile37.akaFive suit ∉ other.tiles) :
    (melds.map (partiallyRestoredMeld restored)).set index
        (partiallyRestoredMeld
          (fun other => if other = suit then true else restored other) meld) =
      melds.map (partiallyRestoredMeld
        (fun other => if other = suit then true else restored other)) := by
  have hindex : index < melds.length := (List.getElem?_eq_some_iff.mp hget).choose
  apply List.ext_getElem?
  intro otherIndex
  rw [List.getElem?_set, List.getElem?_map]
  by_cases heq : index = otherIndex
  · subst otherIndex
    have hitem : melds[index] = meld := by
      rw [List.getElem?_eq_getElem hindex] at hget
      exact Option.some.inj hget
    simp [hindex, hitem]
  · simp only [heq, ↓reduceIte, List.getElem?_map]
    cases hother : melds[otherIndex]? with
    | none => rfl
    | some other =>
        have hnored := hothers otherIndex other (Ne.symm heq) hother
        have htiles := partiallyRestoredTiles_no_red_change other.tiles restored suit hnored
        simp only [Option.map_some]
        congr 1
        cases other with
        | mk shape tiles =>
            change ({ shape := shape, tiles := tiles.map (partiallyRestoredTile restored) } : FixedMeld) =
              { shape := shape, tiles := tiles.map (partiallyRestoredTile
                  (fun other => if other = suit then true else restored other)) }
            congr 1
            exact htiles.symm

private theorem applyRedLocation_partialMelds
    (standing : Tile37Counts) (melds : List FixedMeld) (restored : Suit → Bool)
    (suit : Suit) (index : Nat) (meld : FixedMeld)
    (hrestored : restored suit = false)
    (hget : melds[index]? = some meld)
    (hred : meld.tiles.count (.akaFive suit) = 1)
    (hothers : ∀ otherIndex other, otherIndex ≠ index →
      melds[otherIndex]? = some other → Tile37.akaFive suit ∉ other.tiles) :
    applyRedLocation
        { standing := standing, fixedMelds := melds.map (partiallyRestoredMeld restored) }
        suit (index + 2) =
      .ok { standing := standing,
            fixedMelds := melds.map (partiallyRestoredMeld
              (fun other => if other = suit then true else restored other)) } := by
  rw [← partiallyRestoredMelds_set melds restored suit index meld hget hothers]
  exact applyRedLocation_partialMeld standing melds restored suit index meld
    hrestored hget hred

theorem validForKey37_red_occupancy_bound
    (input : HandSnapshot) (suit : Suit) (hvalid : input.validForKey37 = .ok ()) :
    input.standing (.akaFive suit) +
      (input.fixedMelds.map (fun meld => meld.tiles.count (.akaFive suit))).sum ≤ 1 := by
  have h := validForKey37_success_physical_capacity input (.akaFive suit) hvalid
  simpa [HandSnapshot.occupiedCounts, FixedMeld.occupiedCounts,
    FixedMeld.occupiedTiles, Tile37Counts.ofMultiset, Tile37.capacity,
    List.sum_eq_foldl, List.foldl_map] using h

private theorem list_getD_two_le_sum
    (values : List Nat) (first second : Nat)
    (hfirst : first < values.length) (hsecond : second < values.length)
    (hne : first ≠ second) :
    values.getD first 0 + values.getD second 0 ≤ values.sum := by
  induction values generalizing first second with
  | nil => simp at hfirst
  | cons head tail ih =>
      cases first with
      | zero =>
          cases second with
          | zero => exact (hne rfl).elim
          | succ second =>
              have hsecond' : second < tail.length := by simpa using hsecond
              have hsingle := list_sum_take_add_getD_le tail second hsecond'
              simp only [List.getD_cons_zero, List.getD_cons_succ, List.sum_cons]
              omega
      | succ first =>
          cases second with
          | zero =>
              have hfirst' : first < tail.length := by simpa using hfirst
              have hsingle := list_sum_take_add_getD_le tail first hfirst'
              simp only [List.getD_cons_zero, List.getD_cons_succ, List.sum_cons]
              omega
          | succ second =>
              have hfirst' : first < tail.length := by simpa using hfirst
              have hsecond' : second < tail.length := by simpa using hsecond
              have htail := ih first second hfirst' hsecond' (by omega)
              simp only [List.getD_cons_succ, List.sum_cons]
              omega

theorem validForKey37_unique_red_meld
    (input : HandSnapshot) (suit : Suit) (hvalid : input.validForKey37 = .ok ())
    (index : Nat) (meld : FixedMeld)
    (hget : input.fixedMelds[index]? = some meld)
    (hred : meld.tiles.count (.akaFive suit) > 0) :
    input.standing (.akaFive suit) = 0 ∧
      meld.tiles.count (.akaFive suit) = 1 ∧
      ∀ otherIndex other, otherIndex ≠ index →
        input.fixedMelds[otherIndex]? = some other →
          Tile37.akaFive suit ∉ other.tiles := by
  let counts := input.fixedMelds.map (fun m => m.tiles.count (.akaFive suit))
  have hbound := validForKey37_red_occupancy_bound input suit hvalid
  change input.standing (.akaFive suit) + counts.sum ≤ 1 at hbound
  have hgetCount : counts.getD index 0 = meld.tiles.count (.akaFive suit) := by
    simp [counts, List.getD_eq_getElem?_getD, List.getElem?_map, hget]
  have hindex : index < counts.length := by
    simpa [counts] using (List.getElem?_eq_some_iff.mp hget).choose
  have hsum := list_sum_take_add_getD_le counts index hindex
  have hstanding : input.standing (.akaFive suit) = 0 := by omega
  have hredOne : meld.tiles.count (.akaFive suit) = 1 := by omega
  refine ⟨hstanding, hredOne, ?_⟩
  intro otherIndex other hne hother
  have hotherIndex : otherIndex < counts.length := by
    simpa [counts] using (List.getElem?_eq_some_iff.mp hother).choose
  have hotherCount :
      counts.getD otherIndex 0 = other.tiles.count (.akaFive suit) := by
    simp [counts, List.getD_eq_getElem?_getD, List.getElem?_map, hother]
  have htwo := list_getD_two_le_sum counts index otherIndex hindex hotherIndex
    (Ne.symm hne)
  apply Multiset.count_eq_zero.mp
  omega

private theorem partiallyRestoredStanding_none (counts : Tile37Counts) :
    partiallyRestoredStanding counts (fun _ => false) =
      Tile37Counts.fromNormalized counts.normalized := by
  funext tile
  cases tile with
  | akaFive suit => rfl
  | normal tile =>
      cases tile with
      | suited suit rank => rfl
      | honor rank => simp [partiallyRestoredStanding, Tile37Counts.fromNormalized,
          Tile37Counts.normalized]

private theorem partiallyRestoredStanding_all (counts : Tile37Counts) :
    partiallyRestoredStanding counts (fun _ => true) = counts := by
  funext tile
  cases tile with
  | akaFive suit => rfl
  | normal tile => cases tile <;> rfl

private theorem partiallyRestoredStanding_other
    (counts : Tile37Counts) (restored : Suit → Bool) (suit : Suit)
    (hrestored : restored suit = false) (tile : Tile37)
    (hnormal : tile ≠ .normal (.suited suit 4))
    (hred : tile ≠ .akaFive suit) :
    partiallyRestoredStanding counts
        (fun other => if other = suit then true else restored other) tile =
      partiallyRestoredStanding counts restored tile := by
  cases tile with
  | akaFive other =>
      have hother : other ≠ suit := by
        intro heq
        subst other
        exact hred rfl
      simp [partiallyRestoredStanding, hother]
  | normal tile =>
      cases tile with
      | honor rank => rfl
      | suited other rank =>
          by_cases hother : other = suit
          · subst other
            have hrank : rank.val ≠ 4 := by
              intro heq
              have : rank = 4 := Fin.ext heq
              subst rank
              exact hnormal rfl
            simp [partiallyRestoredStanding, hrestored,
              Tile37Counts.normalized, hrank]
          · simp [partiallyRestoredStanding, hother]

private theorem applyRedLocation_partialStanding
    (counts : Tile37Counts) (melds : List FixedMeld) (restored : Suit → Bool)
    (suit : Suit) (hrestored : restored suit = false)
    (hcapacity : counts (.akaFive suit) ≤ 1) :
    applyRedLocation
        { standing := partiallyRestoredStanding counts restored, fixedMelds := melds }
        suit (if counts (.akaFive suit) > 0 then 1 else 0) =
      .ok { standing := partiallyRestoredStanding counts
              (fun other => if other = suit then true else restored other),
            fixedMelds := melds } := by
  let normal := Tile37.normal (.suited suit 4)
  let red := Tile37.akaFive suit
  let next : Suit → Bool := fun other => if other = suit then true else restored other
  let prior := partiallyRestoredStanding counts restored
  let after := partiallyRestoredStanding counts next
  change counts red ≤ 1 at hcapacity
  have hnormal : prior normal = counts normal + counts red := by
    simp [prior, normal, red, partiallyRestoredStanding, hrestored,
      Tile37Counts.normalized]
  have hpriorRed : prior red = 0 := by
    simp [prior, red, partiallyRestoredStanding, hrestored]
  have hafterNormal : after normal = counts normal := by
    simp [after, next, normal, partiallyRestoredStanding]
  have hafterRed : after red = counts red := by
    simp [after, next, red, partiallyRestoredStanding]
  have hother (tile : Tile37) (hn : tile ≠ normal) (hr : tile ≠ red) :
      after tile = prior tile :=
    partiallyRestoredStanding_other counts restored suit hrestored tile hn hr
  by_cases hzero : counts red = 0
  · have hsame : after = prior := by
      funext tile
      by_cases hn : tile = normal
      · subst tile
        rw [hafterNormal, hnormal, hzero, Nat.add_zero]
      · by_cases hr : tile = red
        · subst tile
          rw [hafterRed, hpriorRed, hzero]
        · exact hother tile hn hr
    change applyRedLocation { standing := prior, fixedMelds := melds } suit
      (if counts red > 0 then 1 else 0) = .ok { standing := after, fixedMelds := melds }
    rw [hzero]
    simp only [Nat.lt_irrefl, ↓reduceIte, applyRedLocation_zero_identity, hsame]
  · have hone : counts red = 1 := by omega
    have hpositive : prior normal ≠ 0 := by
      rw [hnormal, hone]
      omega
    let updated : Tile37Counts := fun tile =>
      if tile == normal then prior tile - 1
      else if tile == red then 1
      else prior tile
    have hupdate : updated = after := by
      funext tile
      by_cases hn : tile = normal
      · subst tile
        simp only [updated, beq_self_eq_true, ↓reduceIte, hnormal, hafterNormal, hone]
        omega
      · by_cases hr : tile = red
        · subst tile
          simp [updated, normal, red, hafterRed, hone]
        · simp [updated, hn, hr, hother tile hn hr]
    have happly :
        applyRedLocation { standing := prior, fixedMelds := melds } suit 1 =
          .ok { standing := updated, fixedMelds := melds } := by
      simp [applyRedLocation, hpositive, updated, normal, red]
      rfl
    change applyRedLocation { standing := prior, fixedMelds := melds } suit
      (if counts red > 0 then 1 else 0) = .ok { standing := after, fixedMelds := melds }
    rw [ite_eq_left (by omega), happly, hupdate]

private theorem partiallyRestoredStanding_no_red_change
    (counts : Tile37Counts) (restored : Suit → Bool) (suit : Suit)
    (hrestored : restored suit = false) (hzero : counts (.akaFive suit) = 0) :
    partiallyRestoredStanding counts
        (fun other => if other = suit then true else restored other) =
      partiallyRestoredStanding counts restored := by
  have h := applyRedLocation_partialStanding counts [] restored suit hrestored (by omega)
  simp only [hzero, Nat.lt_irrefl, ↓reduceIte, applyRedLocation_zero_identity] at h
  have hsnapshot : ({ standing := partiallyRestoredStanding counts restored,
                      fixedMelds := [] } : HandSnapshot) =
      { standing := partiallyRestoredStanding counts
          (fun other => if other = suit then true else restored other),
        fixedMelds := [] } := Except.ok.inj h
  exact (congrArg HandSnapshot.standing hsnapshot).symm

private theorem partiallyRestoredMelds_no_red_change
    (melds : List FixedMeld) (restored : Suit → Bool) (suit : Suit)
    (hnored : ∀ meld ∈ melds, Tile37.akaFive suit ∉ meld.tiles) :
    melds.map (partiallyRestoredMeld
        (fun other => if other = suit then true else restored other)) =
      melds.map (partiallyRestoredMeld restored) := by
  apply List.map_congr_left
  intro meld hmem
  have htiles := partiallyRestoredTiles_no_red_change meld.tiles restored suit
    (hnored meld hmem)
  cases meld with
  | mk shape tiles =>
      change ({ shape := shape, tiles := tiles.map (partiallyRestoredTile
        (fun other => if other = suit then true else restored other)) } : FixedMeld) =
        { shape := shape, tiles := tiles.map (partiallyRestoredTile restored) }
      congr 1

private theorem applyRedLocation_partialSnapshot
    (input : HandSnapshot) (hvalid : input.validForKey37 = .ok ())
    (restored : Suit → Bool) (suit : Suit) (hrestored : restored suit = false) :
    applyRedLocation
        { standing := partiallyRestoredStanding input.standing restored,
          fixedMelds := input.fixedMelds.map (partiallyRestoredMeld restored) }
        suit (redLocation input input.fixedMelds suit) =
      .ok { standing := partiallyRestoredStanding input.standing
              (fun other => if other = suit then true else restored other),
            fixedMelds := input.fixedMelds.map (partiallyRestoredMeld
              (fun other => if other = suit then true else restored other)) } := by
  let melds := input.fixedMelds
  let prior := melds.map (partiallyRestoredMeld restored)
  have hcapacity : input.standing (.akaFive suit) ≤ 1 := by
    have h := validForKey37_success_standing_capacity input (.akaFive suit) hvalid
    simpa [Tile37.capacity] using h
  by_cases hstanding : input.standing (.akaFive suit) > 0
  · have hbound := validForKey37_red_occupancy_bound input suit hvalid
    change input.standing (.akaFive suit) +
      (melds.map (fun meld => meld.tiles.count (.akaFive suit))).sum ≤ 1 at hbound
    have hsum : (melds.map (fun meld => meld.tiles.count (.akaFive suit))).sum = 0 := by
      omega
    have hnored : ∀ meld ∈ melds, Tile37.akaFive suit ∉ meld.tiles := by
      intro meld hmem
      apply Multiset.count_eq_zero.mp
      apply (List.sum_eq_zero_iff.mp hsum)
      exact List.mem_map.mpr ⟨meld, hmem, rfl⟩
    have hmelds := partiallyRestoredMelds_no_red_change melds restored suit hnored
    have hstep := applyRedLocation_partialStanding input.standing prior restored
      suit hrestored hcapacity
    simp only [redLocation, hstanding, ↓reduceIte]
    rw [hmelds]
    simpa only [hstanding, ↓reduceIte] using hstep
  · have hzero : input.standing (.akaFive suit) = 0 := by omega
    have hstand := partiallyRestoredStanding_no_red_change input.standing restored suit
      hrestored hzero
    cases hfind : melds.findIdx?
        (fun meld => meld.tiles.count (.akaFive suit) > 0) with
    | none =>
        have hnored : ∀ meld ∈ melds, Tile37.akaFive suit ∉ meld.tiles := by
          intro meld hmem
          have h := List.findIdx?_eq_none_iff.mp hfind meld hmem
          apply Multiset.count_eq_zero.mp
          simp only [decide_eq_false_iff_not] at h
          omega
        have hmelds := partiallyRestoredMelds_no_red_change melds restored suit hnored
        change input.fixedMelds.findIdx?
          (fun meld => meld.tiles.count (.akaFive suit) > 0) = none at hfind
        change input.fixedMelds.map (partiallyRestoredMeld
          (fun other => if other = suit then true else restored other)) =
            input.fixedMelds.map (partiallyRestoredMeld restored) at hmelds
        simp only [redLocation, hzero, Nat.lt_irrefl, ↓reduceIte, hfind,
          applyRedLocation_zero_identity, hstand, hmelds]
    | some index =>
        obtain ⟨hindex, hred, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hfind
        let meld := melds[index]
        have hget : melds[index]? = some meld := by
          exact List.getElem?_eq_getElem hindex
        have hred' : meld.tiles.count (.akaFive suit) > 0 := of_decide_eq_true hred
        obtain ⟨_, hone, hothers⟩ :=
          validForKey37_unique_red_meld input suit hvalid index meld hget hred'
        have hstep := applyRedLocation_partialMelds
          (partiallyRestoredStanding input.standing restored) melds restored
          suit index meld hrestored hget hone hothers
        change input.fixedMelds.findIdx?
          (fun meld => meld.tiles.count (.akaFive suit) > 0) = some index at hfind
        simp only [redLocation, hzero, Nat.lt_irrefl, ↓reduceIte, hfind, hstand]
        exact hstep

private theorem partiallyRestoredMeld_none
    (meld : FixedMeld) (hcomposition : meld.hasValidComposition = true) :
    partiallyRestoredMeld (fun _ => false) meld = FixedMeld.ofShape meld.shape := by
  have htiles : meld.tiles.map Tile37.normalized = meld.shape.occupiedTiles :=
    of_decide_eq_true hcomposition
  cases meld with
  | mk shape tiles =>
      change ({ shape := shape, tiles := tiles.map (partiallyRestoredTile (fun _ => false)) } :
        FixedMeld) = { shape := shape, tiles := shape.occupiedTiles.map Tile37.normal }
      congr 1
      rw [← htiles, Multiset.map_map]
      apply Multiset.map_congr rfl
      intro tile _
      cases tile <;> rfl

private theorem partiallyRestoredMeld_all (meld : FixedMeld) :
    partiallyRestoredMeld (fun _ => true) meld = meld := by
  cases meld with
  | mk shape tiles =>
      change ({ shape := shape, tiles := tiles.map (partiallyRestoredTile (fun _ => true)) } :
        FixedMeld) = { shape := shape, tiles := tiles }
      congr 1
      calc
        _ = tiles.map id := by
          apply Multiset.map_congr rfl
          intro tile _
          cases tile <;> rfl
        _ = tiles := Multiset.map_id tiles

theorem HandSnapshotKey37.red_restoration
    (input : HandSnapshot) (hvalid : input.validForKey37 = .ok ()) :
    let sorted := sortFixedMelds input.fixedMelds
    let ordinary : HandSnapshot :=
      { standing := Tile37Counts.fromNormalized input.normalizedStanding,
        fixedMelds := sorted.map (fun meld => FixedMeld.ofShape meld.shape) }
    ∃ afterMan afterPin decoded,
      applyRedLocation ordinary .man (redLocation input sorted .man) = .ok afterMan ∧
      applyRedLocation afterMan .pin (redLocation input sorted .pin) = .ok afterPin ∧
      applyRedLocation afterPin .sou (redLocation input sorted .sou) = .ok decoded ∧
      decoded.Equivalent input := by
  let sorted := sortFixedMelds input.fixedMelds
  let sortedInput : HandSnapshot := { input with fixedMelds := sorted }
  let first : Suit → Bool := fun other => if other = .man then true else false
  let second : Suit → Bool := fun other => if other = .pin then true else first other
  let afterMan : HandSnapshot :=
    { standing := partiallyRestoredStanding input.standing first,
      fixedMelds := sorted.map (partiallyRestoredMeld first) }
  let afterPin : HandSnapshot :=
    { standing := partiallyRestoredStanding input.standing second,
      fixedMelds := sorted.map (partiallyRestoredMeld second) }
  have hperm : sorted.Perm input.fixedMelds := sortFixedMelds_perm input.fixedMelds
  have hequivalent : sortedInput.Equivalent input := ⟨rfl, hperm⟩
  have hsortedValid : sortedInput.validForKey37 = .ok () := by
    rw [HandSnapshot.validForKey37_perm sortedInput input hequivalent]
    exact hvalid
  have hbaseMelds :
      sorted.map (partiallyRestoredMeld (fun _ => false)) =
        sorted.map (fun meld => FixedMeld.ofShape meld.shape) := by
    apply List.map_congr_left
    intro meld hmem
    apply partiallyRestoredMeld_none
    exact List.all_eq_true.mp
      (validForKey37_success_meld_composition sortedInput hsortedValid) meld hmem
  have hman := applyRedLocation_partialSnapshot sortedInput hsortedValid
    (fun _ => false) .man rfl
  have hpin := applyRedLocation_partialSnapshot sortedInput hsortedValid first .pin rfl
  have hsou := applyRedLocation_partialSnapshot sortedInput hsortedValid second .sou rfl
  have hmask :
      (fun other => if other = .sou then true else second other) = (fun _ => true) := by
    funext suit
    cases suit <;> rfl
  have hfinalStanding :
      partiallyRestoredStanding input.standing
          (fun other => if other = .sou then true else second other) = input.standing := by
    rw [hmask, partiallyRestoredStanding_all]
  have hfinalMelds :
      sorted.map (partiallyRestoredMeld
          (fun other => if other = .sou then true else second other)) = sorted := by
    rw [hmask]
    have h := List.map_congr_left
      (l := sorted) (f := partiallyRestoredMeld (fun _ => true)) (g := id)
      (fun meld _ => partiallyRestoredMeld_all meld)
    simpa using h
  change ∃ a b decoded,
    applyRedLocation
        { standing := Tile37Counts.fromNormalized input.normalizedStanding,
          fixedMelds := sorted.map (fun meld => FixedMeld.ofShape meld.shape) }
        .man (redLocation input sorted .man) = .ok a ∧
      applyRedLocation a .pin (redLocation input sorted .pin) = .ok b ∧
      applyRedLocation b .sou (redLocation input sorted .sou) = .ok decoded ∧
      decoded.Equivalent input
  refine ⟨afterMan, afterPin, sortedInput, ?_, ?_, ?_, hequivalent⟩
  · simpa only [sortedInput, afterMan, first, partiallyRestoredStanding_none,
      HandSnapshot.normalizedStanding, hbaseMelds, redLocation] using hman
  · simpa only [sortedInput, afterMan, afterPin, second, redLocation] using hpin
  · simpa only [sortedInput, afterPin, hfinalStanding, hfinalMelds, redLocation] using hsou

theorem HandSnapshotKey37.encode_valid
    (input : HandSnapshot) (hvalid : input.validForKey37 = .ok ()) :
    ∃ key, HandSnapshotKey37.encode input = .ok key :=
  HandSnapshotKey37.encode_of_red_restoration input hvalid
    (HandSnapshotKey37.red_restoration input hvalid)

theorem HandSnapshotKey37.encodeDirect_eq_encode (input : HandSnapshot) :
    HandSnapshotKey37.encodeDirect input = HandSnapshotKey37.encode input := by
  cases hraw : meldedHandEncodeNat input with
  | error error =>
      unfold HandSnapshotKey37.encodeDirect HandSnapshotKey37.encode
      rw [hraw]
      rfl
  | ok rank =>
      have hvalid := meldedHandEncodeNat_success_valid input rank hraw
      obtain ⟨key, hkey⟩ := HandSnapshotKey37.encode_valid input hvalid
      obtain ⟨rank', _, hraw', hvalue, _, _, hbound⟩ :=
        HandSnapshotKey37.encode_success_facts input key hkey
      have hranks : rank' = rank := by
        rw [hraw] at hraw'
        exact (Except.ok.inj hraw').symm
      subst rank'
      have hkeyEq : key = ⟨Int.ofNat rank⟩ := by
        cases key
        simpa using hvalue
      subst key
      have hlimit : ¬rank > fixedKeyLimit.toNat := Nat.not_lt_of_ge hbound
      unfold HandSnapshotKey37.encodeDirect
      rw [hraw]
      change (if rank > fixedKeyLimit.toNat then
        .error (.keyOutOfRange (Int.ofNat rank)) else .ok ⟨Int.ofNat rank⟩ :
          Except HandSnapshotKey37Error HandSnapshotKey37) = _
      rw [ite_eq_right hlimit]
      exact hkey.symm

theorem HandSnapshotKey37.valid_encode_decode
    (input : HandSnapshot) (hvalid : input.validForKey37 = .ok ()) :
    ∃ key decoded,
      HandSnapshotKey37.encode input = .ok key ∧
      HandSnapshotKey37.decode key = .ok decoded ∧
      input.Equivalent decoded := by
  obtain ⟨key, hencode⟩ := HandSnapshotKey37.encode_valid input hvalid
  obtain ⟨decoded, hdecode, hequivalent⟩ :=
    HandSnapshotKey37.encode_success_decode input key hencode
  exact ⟨key, decoded, hencode, hdecode, hequivalent⟩

def HandSnapshotKey37.IsInRange (key : HandSnapshotKey37) : Prop :=
  0 ≤ key.value ∧ key.value.toNat < HandSnapshotKey37.keyMax

def HandSnapshotKey37.IsCanonical (key : HandSnapshotKey37) : Prop :=
  ∃ input, input.validForKey37 = .ok () ∧
    HandSnapshotKey37.encode input = .ok key

theorem HandSnapshotKey37.encode_success_iff_valid (input : HandSnapshot) :
    (∃ key, HandSnapshotKey37.encode input = .ok key) ↔
      input.validForKey37 = .ok () := by
  constructor
  · rintro ⟨key, hencode⟩
    exact HandSnapshotKey37.encode_success_valid input key hencode
  · intro hvalid
    exact HandSnapshotKey37.encode_valid input hvalid

theorem HandSnapshotKey37.isCanonical_iff_encode_success
    (key : HandSnapshotKey37) :
    key.IsCanonical ↔ ∃ input, HandSnapshotKey37.encode input = .ok key := by
  constructor
  · rintro ⟨input, _, hencode⟩
    exact ⟨input, hencode⟩
  · rintro ⟨input, hencode⟩
    exact ⟨input, HandSnapshotKey37.encode_success_valid input key hencode, hencode⟩

theorem HandSnapshotKey37.isCanonical_iff_decode_success
    (key : HandSnapshotKey37) :
    key.IsCanonical ↔ ∃ output, HandSnapshotKey37.decode key = .ok output := by
  constructor
  · rintro ⟨input, _, hencode⟩
    obtain ⟨output, hdecode, _⟩ :=
      HandSnapshotKey37.encode_success_decode input key hencode
    exact ⟨output, hdecode⟩
  · rintro ⟨output, hdecode⟩
    exact ⟨output, HandSnapshotKey37.decode_success_valid key output hdecode,
      HandSnapshotKey37.decode_success_encodes key output hdecode⟩

theorem HandSnapshotKey37.decode_success_inRange
    (key : HandSnapshotKey37) (output : HandSnapshot)
    (h : HandSnapshotKey37.decode key = .ok output) :
    key.IsInRange := by
  simpa [HandSnapshotKey37.IsInRange] using
    HandSnapshotKey37.decode_success_range key output h

theorem HandSnapshotKey37.isCanonical_inRange
    (key : HandSnapshotKey37) (h : key.IsCanonical) :
    key.IsInRange := by
  have hcanonical := HandSnapshotKey37.isCanonical_iff_decode_success key
  obtain ⟨output, hdecode⟩ := hcanonical.mp h
  exact HandSnapshotKey37.decode_success_inRange key output hdecode

private theorem sortedFixedMelds_ofShape_no_red
    (input : HandSnapshot) (hvalid : input.validForKey37 = .ok ())
    (hmelds : ∀ meld ∈ input.fixedMelds,
      ∀ suit, Tile37.akaFive suit ∉ meld.tiles) :
    (sortFixedMelds input.fixedMelds).map (fun meld => FixedMeld.ofShape meld.shape) =
      sortFixedMelds input.fixedMelds := by
  let sorted := sortFixedMelds input.fixedMelds
  have hperm : sorted.Perm input.fixedMelds := sortFixedMelds_perm input.fixedMelds
  have h := List.map_congr_left
    (l := sorted) (f := fun meld => FixedMeld.ofShape meld.shape)
    (g := id) (fun meld hmem =>
      FixedMeld.ofShape_eq_of_no_red meld
        (List.all_eq_true.mp (validForKey37_success_meld_composition input hvalid)
          meld (hperm.mem_iff.mp hmem))
        (hmelds meld (hperm.mem_iff.mp hmem)))
  simpa using h

theorem HandSnapshotKey37.encode_valid_no_red_melds
    (input : HandSnapshot) (hvalid : input.validForKey37 = .ok ())
    (hmelds : ∀ meld ∈ input.fixedMelds,
      ∀ suit, Tile37.akaFive suit ∉ meld.tiles) :
    ∃ key, HandSnapshotKey37.encode input = .ok key := by
  let sorted := sortFixedMelds input.fixedMelds
  let sortedInput : HandSnapshot := { input with fixedMelds := sorted }
  let first : Suit → Bool := fun other => if other = .man then true else false
  let second : Suit → Bool := fun other => if other = .pin then true else first other
  let afterMan : HandSnapshot :=
    { standing := partiallyRestoredStanding input.standing first, fixedMelds := sorted }
  let afterPin : HandSnapshot :=
    { standing := partiallyRestoredStanding input.standing second, fixedMelds := sorted }
  have hperm : sorted.Perm input.fixedMelds := sortFixedMelds_perm input.fixedMelds
  have hord : sorted.map (fun meld => FixedMeld.ofShape meld.shape) = sorted :=
    sortedFixedMelds_ofShape_no_red input hvalid hmelds
  have hfind (suit : Suit) :
      sorted.findIdx? (fun meld => meld.tiles.count (.akaFive suit) > 0) = none := by
    apply List.findIdx?_eq_none_iff.mpr
    intro meld hmem
    have hzero := Multiset.count_eq_zero_of_notMem
      (hmelds meld (hperm.mem_iff.mp hmem) suit)
    simp [hzero]
  have hlocation (suit : Suit) :
      redLocation input sorted suit = if input.standing (.akaFive suit) > 0 then 1 else 0 := by
    simp [redLocation, hfind suit]
  have hcapacity (suit : Suit) : input.standing (.akaFive suit) ≤ 1 := by
    have h := validForKey37_success_standing_capacity input (.akaFive suit) hvalid
    simpa [Tile37.capacity] using h
  have hman := applyRedLocation_partialStanding input.standing sorted
    (fun _ => false) .man rfl (hcapacity .man)
  have hpin := applyRedLocation_partialStanding input.standing sorted first
    .pin rfl (hcapacity .pin)
  have hsou := applyRedLocation_partialStanding input.standing sorted second
    .sou rfl (hcapacity .sou)
  have hfinal :
      partiallyRestoredStanding input.standing
          (fun other => if other = .sou then true else second other) = input.standing := by
    have hmask :
        (fun other => if other = .sou then true else second other) = (fun _ => true) := by
      funext suit
      cases suit <;> rfl
    rw [hmask, partiallyRestoredStanding_all]
  apply HandSnapshotKey37.encode_of_red_restoration input hvalid
  change ∃ a b decoded,
    applyRedLocation
        { standing := Tile37Counts.fromNormalized input.normalizedStanding,
          fixedMelds := sorted.map (fun meld => FixedMeld.ofShape meld.shape) }
        .man (redLocation input sorted .man) = .ok a ∧
      applyRedLocation a .pin (redLocation input sorted .pin) = .ok b ∧
      applyRedLocation b .sou (redLocation input sorted .sou) = .ok decoded ∧
      decoded.Equivalent input
  refine ⟨afterMan, afterPin, sortedInput, ?_, ?_, ?_, ⟨rfl, hperm⟩⟩
  · rw [hord, hlocation]
    simpa only [afterMan, first, partiallyRestoredStanding_none,
      HandSnapshot.normalizedStanding] using hman
  · rw [hlocation]
    simpa only [afterMan, afterPin, second] using hpin
  · rw [hlocation]
    simpa only [afterPin, sortedInput, hfinal] using hsou

theorem HandSnapshotKey37.encode_valid_no_red
    (input : HandSnapshot) (hvalid : input.validForKey37 = .ok ())
    (hstanding : ∀ suit, input.standing (.akaFive suit) = 0)
    (hmelds : ∀ meld ∈ input.fixedMelds,
      ∀ suit, Tile37.akaFive suit ∉ meld.tiles) :
    ∃ key, HandSnapshotKey37.encode input = .ok key := by
  let sorted := sortFixedMelds input.fixedMelds
  let sortedInput : HandSnapshot := { input with fixedMelds := sorted }
  have hperm : sorted.Perm input.fixedMelds := sortFixedMelds_perm input.fixedMelds
  have hnored : ∀ meld ∈ sorted, ∀ suit, Tile37.akaFive suit ∉ meld.tiles := by
    intro meld hmem
    exact hmelds meld (hperm.mem_iff.mp hmem)
  have hord : sorted.map (fun meld => FixedMeld.ofShape meld.shape) = sorted :=
    sortedFixedMelds_ofShape_no_red input hvalid hmelds
  have hcounts :
      Tile37Counts.fromNormalized input.normalizedStanding = input.standing :=
    Tile37Counts.fromNormalized_eq_of_no_red input.standing hstanding
  have hzero : ∀ suit, redLocation input sorted suit = 0 := by
    intro suit
    have h := redLocation_zero_of_absent sortedInput suit (hstanding suit)
      (fun meld hmem => Multiset.count_eq_zero_of_notMem (hnored meld hmem suit))
    exact h.1
  apply HandSnapshotKey37.encode_of_red_restoration input hvalid
  change ∃ afterMan afterPin decoded,
    applyRedLocation
        { standing := Tile37Counts.fromNormalized input.normalizedStanding,
          fixedMelds := sorted.map (fun meld => FixedMeld.ofShape meld.shape) }
        .man (redLocation input sorted .man) = .ok afterMan ∧
      applyRedLocation afterMan .pin (redLocation input sorted .pin) = .ok afterPin ∧
      applyRedLocation afterPin .sou (redLocation input sorted .sou) = .ok decoded ∧
      decoded.Equivalent input
  refine ⟨sortedInput, sortedInput, sortedInput, ?_, ?_, ?_, ?_⟩
  · rw [hcounts, hord, hzero]
    rfl
  · rw [hzero]
    rfl
  · rw [hzero]
    rfl
  · exact ⟨rfl, hperm⟩

theorem fixedComboUnrank_go_rank_facts
    (minimum remaining rank : Nat) (output : List Nat)
    (hminimum : minimum < 403) (hremaining : remaining ≤ 4)
    (hrank : rank < fixedWays minimum remaining)
    (hdecode : fixedComboUnrank.go minimum remaining rank = some output) :
    output.length = remaining ∧
      fixedComboRankFrom minimum remaining output = rank := by
  induction remaining generalizing minimum rank output with
  | zero =>
      rw [fixedComboUnrank.go.eq_1] at hdecode
      have hrankZero : rank = 0 := by
        simpa [fixedWays] using hrank
      subst rank
      simp at hdecode
      cases hdecode
      simp [fixedComboRankFrom]
  | succ remaining ih =>
      rw [fixedComboUnrank.go.eq_1] at hdecode
      have hremainingNonzero : remaining + 1 ≠ 0 := by omega
      rw [ite_eq_right hremainingNonzero] at hdecode
      have hchooseFacts := fixedComboChoose_success remaining minimum rank
        (by omega) hminimum hrank
      obtain ⟨selected, residual, hchoose, hminimumSelected,
        hselected, hrankDecomposition, hresidual⟩ := hchooseFacts
      rw [hchoose] at hdecode
      simp only [Nat.succ_sub_one] at hdecode
      cases hgo : fixedComboUnrank.go selected remaining residual with
      | none =>
          simp [hgo] at hdecode
      | some rest =>
          simp [hgo] at hdecode
          have houtput : output = selected :: rest := hdecode.symm
          subst output
          have hrest := ih selected residual rest hselected
            (by omega) hresidual hgo
          obtain ⟨hrestLength, hrestRank⟩ := hrest
          constructor
          · simp [hrestLength]
          · rw [fixedComboRankFrom_head_decomposition
              minimum remaining selected rest hminimumSelected hselected]
            rw [hrestRank]
            omega

theorem fixedComboUnrank_rank_success
    (meldCount rank : Nat) (indices : List Nat)
    (hmeldCount : meldCount ≤ 4)
    (hrank : rank < fixedComboCount meldCount)
    (hdecode : fixedComboUnrank meldCount rank = some indices) :
    fixedComboRank indices = rank := by
  change fixedComboUnrank.go 0 meldCount rank = some indices at hdecode
  have hfacts := fixedComboUnrank_go_rank_facts 0 meldCount rank indices
    (by omega) hmeldCount (by simpa [fixedComboCount] using hrank) hdecode
  obtain ⟨hlen, hrank⟩ := hfacts
  rw [fixedComboRank, hlen]
  exact hrank

theorem fixedComboUnrank_go_output_valid
    (minimum remaining rank : Nat) (output : List Nat)
    (hminimum : minimum < 403) (hremaining : remaining ≤ 4)
    (hrank : rank < fixedWays minimum remaining)
    (hdecode : fixedComboUnrank.go minimum remaining rank = some output) :
    output.length = remaining ∧
      List.Pairwise (· ≤ ·) output ∧
      ∀ index ∈ output, minimum ≤ index ∧ index < 403 := by
  induction remaining generalizing minimum rank output with
  | zero =>
      rw [fixedComboUnrank.go.eq_1] at hdecode
      have hrankZero : rank = 0 := by simpa [fixedWays] using hrank
      subst rank
      simp at hdecode
      subst output
      simp
  | succ remaining ih =>
      rw [fixedComboUnrank.go.eq_1] at hdecode
      have hnonzero : remaining + 1 ≠ 0 := by omega
      rw [ite_eq_right hnonzero] at hdecode
      obtain ⟨selected, residual, hchoose, hminimumSelected,
        hselected, _, hresidual⟩ :=
        fixedComboChoose_success remaining minimum rank (by omega) hminimum hrank
      rw [hchoose] at hdecode
      simp only [Nat.succ_sub_one] at hdecode
      cases htail : fixedComboUnrank.go selected remaining residual with
      | none => simp [htail] at hdecode
      | some rest =>
          simp [htail] at hdecode
          have hout : output = selected :: rest := hdecode.symm
          subst output
          obtain ⟨hlen, hsorted, hrange⟩ :=
            ih selected residual rest hselected (by omega) hresidual htail
          refine ⟨by simp [hlen], ?_, ?_⟩
          · apply List.pairwise_cons.mpr
            exact ⟨fun index hmem => (hrange index hmem).1, hsorted⟩
          · intro index hmem
            rcases List.mem_cons.mp hmem with rfl | hmem
            · exact ⟨hminimumSelected, hselected⟩
            · obtain ⟨hlower, hupper⟩ := hrange index hmem
              exact ⟨hminimumSelected.trans hlower, hupper⟩

theorem fixedComboUnrank_output_valid
    (meldCount rank : Nat) (indices : List Nat)
    (hmeldCount : meldCount ≤ 4) (hrank : rank < fixedComboCount meldCount)
    (hdecode : fixedComboUnrank meldCount rank = some indices) :
    indices.length = meldCount ∧
      List.Pairwise (· ≤ ·) indices ∧
      ∀ index ∈ indices, index < 403 := by
  change fixedComboUnrank.go 0 meldCount rank = some indices at hdecode
  have h := fixedComboUnrank_go_output_valid 0 meldCount rank indices
    (by omega) hmeldCount (by simpa [fixedComboCount] using hrank) hdecode
  exact ⟨h.1, h.2.1, fun index hmem => (h.2.2 index hmem).2⟩

def SortedFixedMeldVector (count : Nat) :=
  {indices : Fin count → Fin 403 //
    List.Pairwise (· ≤ ·) (List.ofFn fun i => (indices i).val)}

instance (count : Nat) : Fintype (SortedFixedMeldVector count) :=
  inferInstanceAs (Fintype {indices : Fin count → Fin 403 //
    List.Pairwise (· ≤ ·) (List.ofFn fun i => (indices i).val)})

theorem fixedComboCount_eq_sortedFixedMeldVector_card
    (count : Nat) (hcount : count ≤ 4) :
    fixedComboCount count = Fintype.card (SortedFixedMeldVector count) := by
  have hrange (vector : SortedFixedMeldVector count) :
      ∀ index ∈ List.ofFn (fun i => (vector.val i).val), index < 403 := by
    intro index hmem
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hmem
    exact (vector.val i).isLt
  have hbound (vector : SortedFixedMeldVector count) :
      fixedComboRank (List.ofFn fun i => (vector.val i).val) <
        fixedComboCount count := by
    have h := fixedComboRankFrom_sorted_bound 0
      (List.ofFn fun i => (vector.val i).val)
      (by simpa using hcount) vector.property (hrange vector) (by simp)
    simpa [fixedComboRank, fixedComboCount] using h
  let rankVector (vector : SortedFixedMeldVector count) : Fin (fixedComboCount count) :=
    ⟨fixedComboRank (List.ofFn fun i => (vector.val i).val), hbound vector⟩
  have hinjective : Function.Injective rankVector := by
    intro left right heq
    have hleft := fixedComboUnrank_sorted_roundtrip
      (List.ofFn fun i => (left.val i).val) (by simpa using hcount)
      left.property (hrange left)
    have hright := fixedComboUnrank_sorted_roundtrip
      (List.ofFn fun i => (right.val i).val) (by simpa using hcount)
      right.property (hrange right)
    simp only [List.length_ofFn] at hleft hright
    have hranks : fixedComboRank (List.ofFn fun i => (left.val i).val) =
        fixedComboRank (List.ofFn fun i => (right.val i).val) :=
      congrArg Fin.val heq
    have hunrank := congrArg (fixedComboUnrank count) hranks
    rw [hleft, hright] at hunrank
    have hlists :
        List.ofFn (fun i => (left.val i).val) =
          List.ofFn (fun i => (right.val i).val) :=
      Option.some.inj hunrank
    have hvalues := List.ofFn_inj.mp hlists
    apply Subtype.ext
    funext i
    apply Fin.ext
    exact congrFun hvalues i
  have hsurjective : Function.Surjective rankVector := by
    intro rank
    obtain ⟨indices, hunrank⟩ :=
      fixedComboUnrank_complete count rank.val hcount rank.isLt
    obtain ⟨hlength, hsorted, hrangeIndices⟩ :=
      fixedComboUnrank_output_valid count rank.val indices hcount rank.isLt hunrank
    have hindex (i : Fin count) : indices[i.val]'(by omega) < 403 :=
      hrangeIndices _ (List.getElem_mem (by omega))
    let vector : Fin count → Fin 403 :=
      fun i => ⟨indices[i.val]'(by omega), hindex i⟩
    have hlist : List.ofFn (fun i => (vector i).val) = indices := by
      apply List.ext_getElem
      · simp [hlength]
      · intro i hleft hright
        simp only [List.getElem_ofFn]
        rfl
    have hpair : List.Pairwise (· ≤ ·) (List.ofFn fun i => (vector i).val) := by
      rw [hlist]
      exact hsorted
    refine ⟨⟨vector, hpair⟩, ?_⟩
    apply Fin.ext
    change fixedComboRank (List.ofFn fun i => (vector i).val) = rank.val
    rw [hlist]
    exact fixedComboUnrank_rank_success count rank.val indices hcount rank.isLt hunrank
  have hcard := Fintype.card_congr (Equiv.ofBijective rankVector ⟨hinjective, hsurjective⟩)
  simpa using hcard.symm

theorem fixedMeld_ofIndex_exists
    (index : Nat) (hindex : index < 403) :
    ∃ meld, FixedMeld.ofIndex index = some meld ∧ meld.index = index := by
  have h := List.all_eq_true.mp fixedMeld_ofIndex_all_indices_roundtrip
    index (List.mem_range.mpr hindex)
  have hround : (FixedMeld.ofIndex index).map FixedMeld.index = some index :=
    beq_iff_eq.mp h
  cases hdecode : FixedMeld.ofIndex index with
  | none => simp [hdecode] at hround
  | some meld =>
      refine ⟨meld, rfl, ?_⟩
      simpa [hdecode] using hround

theorem meldedHandDecodeBase_segment_complete
    (meldCount segmentRank : Nat) (base14 : Bool)
    (hmeldCount : meldCount < 5)
    (hrank : segmentRank <
      countDigitsExactly Tile.all
        (if base14 then 14 - 3 * meldCount else 13 - 3 * meldCount) *
          fixedComboCount meldCount) :
    let total := if base14 then 14 - 3 * meldCount else 13 - 3 * meldCount
    let handCount := countDigitsExactly Tile.all total
    let fixedRank := segmentRank / handCount
    let handRank := segmentRank % handCount
    ∃ indices,
      fixedComboUnrank meldCount fixedRank = some indices ∧
      indices.length = meldCount ∧
      List.Pairwise (· ≤ ·) indices ∧
      (∀ index ∈ indices, index < 403) ∧
      meldedHandDecodeBase (Int.ofNat (meldKeyOffset meldCount base14 + segmentRank)) =
        .ok { standing := Tile37Counts.fromNormalized
                (countsFromDigits (vectorDigitsUnrank total handRank)),
              fixedMelds := (indices.map FixedMeld.ofIndex).filterMap id } := by
  let total := if base14 then 14 - 3 * meldCount else 13 - 3 * meldCount
  let handCount := countDigitsExactly Tile.all total
  let fixedRank := segmentRank / handCount
  let handRank := segmentRank % handCount
  have hfixed : fixedRank < fixedComboCount meldCount := by
    apply Nat.div_lt_of_lt_mul
    simpa [handCount, total, Nat.mul_comm] using hrank
  obtain ⟨indices, hunrank⟩ :=
    fixedComboUnrank_complete meldCount fixedRank (by omega) hfixed
  obtain ⟨hlength, hsorted, hrange⟩ :=
    fixedComboUnrank_output_valid meldCount fixedRank indices (by omega) hfixed hunrank
  have hany : (indices.map FixedMeld.ofIndex).any Option.isNone = false := by
    apply List.any_eq_false.mpr
    intro option hmem
    obtain ⟨index, hindex, rfl⟩ := List.mem_map.mp hmem
    obtain ⟨meld, hdecode, _⟩ := fixedMeld_ofIndex_exists index (hrange index hindex)
    simp [hdecode]
  refine ⟨indices, hunrank, hlength, hsorted, hrange, ?_⟩
  rw [meldedHandDecodeBase_segment meldCount segmentRank base14 hmeldCount hrank]
  change meldedHandDecodeBase.decodeSegment _ meldCount total handCount
    (fixedComboCount meldCount) segmentRank = _
  change segmentRank / handCount < fixedComboCount meldCount at hfixed
  change fixedComboUnrank meldCount (segmentRank / handCount) = some indices at hunrank
  simp only [meldedHandDecodeBase.decodeSegment, Nat.not_le_of_gt hfixed,
    ↓reduceIte, hunrank, hany, Bool.false_eq_true]
  rfl

private theorem meldKeyOffset_exists_segment
    (limit key : Nat) (hkey : key < meldKeyOffset limit false) :
    ∃ meldCount base14 segmentRank,
      meldCount < limit ∧
      segmentRank <
        countDigitsExactly Tile.all
          (if base14 then 14 - 3 * meldCount else 13 - 3 * meldCount) *
            fixedComboCount meldCount ∧
      key = meldKeyOffset meldCount base14 + segmentRank := by
  induction limit with
  | zero =>
      simp [meldKeyOffset] at hkey
  | succ limit ih =>
      have hnext := meldKeyOffset_next_starts_after_fourteen limit
      have hmiddle := meldKeyOffset_fourteen_starts_after_thirteen limit
      by_cases hprevious : key < meldKeyOffset limit false
      · obtain ⟨meldCount, base14, segmentRank, hcount, hrank, heq⟩ :=
          ih hprevious
        exact ⟨meldCount, base14, segmentRank, by omega, hrank, heq⟩
      · by_cases hfirst : key < meldKeyOffset limit true
        · refine ⟨limit, false, key - meldKeyOffset limit false, by omega, ?_, ?_⟩
          · simp only [Bool.false_eq_true, ↓reduceIte]
            omega
          · omega
        · refine ⟨limit, true, key - meldKeyOffset limit true, by omega, ?_, ?_⟩
          · simp only [↓reduceIte]
            omega
          · omega

theorem meldedHandDecodeBase_complete
    (key : Nat) (hkey : key < meldKeyMax) :
    ∃ output, meldedHandDecodeBase (Int.ofNat key) = .ok output := by
  have hkey' : key < meldKeyOffset 5 false := by
    simpa [meldKeyMax_eq_after_all_meld_counts] using hkey
  obtain ⟨meldCount, base14, segmentRank, hcount, hrank, heq⟩ :=
    meldKeyOffset_exists_segment 5 key hkey'
  obtain ⟨indices, _, _, _, _, hdecode⟩ :=
    meldedHandDecodeBase_segment_complete meldCount segmentRank base14 hcount hrank
  rw [heq]
  exact ⟨_, hdecode⟩

theorem fixedComboRank_singleton (index : Nat) :
    fixedComboRank [index] = index := by
  simp [fixedComboRank, fixedComboRankFrom, fixedWays]
  omega

theorem keyMax_is_expected_value :
    HandSnapshotKey37.keyMax = 4418217390040200 := by
  native_decide

end MahjongDomain
