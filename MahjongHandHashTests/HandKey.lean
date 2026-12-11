module

import MahjongHandHash
meta import MahjongHandHash
import Mathlib.Util.AssertNoSorry

open MahjongDomain

assert_no_sorry HandSnapshotKey37.encode
assert_no_sorry HandSnapshotKey37.decode
assert_no_sorry HandSnapshot.same_iff_equivalent
assert_no_sorry HandSnapshot.validForKey37_perm
assert_no_sorry HandSnapshotKey37.encode_perm
assert_no_sorry rankValidHandSnapshot_perm
assert_no_sorry meldedHandEncodeNat_perm
assert_no_sorry redLocation_sorted_perm
assert_no_sorry validForKey37_iff_conditions
assert_no_sorry HandSnapshotKey37.keyMax_le_fixedKeyLimit
assert_no_sorry fixedMeld_ofIndex_all_indices_roundtrip
assert_no_sorry FixedMeldShape.index_lt_403
assert_no_sorry FixedMeldShape.index_injective
assert_no_sorry fixedMeld_ofIndex_shape_roundtrip
assert_no_sorry fixedMeld_ofIndex_ofShape_roundtrip
assert_no_sorry FixedMeld.ofShape_eq_of_no_red
assert_no_sorry Tile37Counts.fromNormalized_eq_of_no_red
assert_no_sorry keyMax_is_expected_value
assert_no_sorry countDigitsExactly_matches_boundedVectorDP
assert_no_sorry countDigitsExactly_eq_boundedDigitVector_card
assert_no_sorry countDigitsExactly_decomposition_finite
assert_no_sorry countDigitsExactly_cons_decomposition
assert_no_sorry chooseVectorDigitBlock_success
assert_no_sorry vectorDigitBlocks_sum
assert_no_sorry vectorDigitBlocks_rank_select
assert_no_sorry vectorDigitBlocks_getD
assert_no_sorry vectorDigitBlocks_rank_select_exact
assert_no_sorry vectorRankDigits_prefix_sum
assert_no_sorry chooseVectorDigitBlock_at_rank
assert_no_sorry list_sum_take_add_getD_le
assert_no_sorry vectorDigitsUnrankCount_roundtrip
assert_no_sorry vectorDigitsUnrankCount_first_digit
assert_no_sorry vectorDigitsUnrankCount_valid
assert_no_sorry vectorDigitsUnrankCount_rank
assert_no_sorry vectorRank_unrank_tileCounts
assert_no_sorry tileAll_nodup
assert_no_sorry TileCounts.total_eq_tileAll_sum
assert_no_sorry tile37All_nodup
assert_no_sorry Tile37Counts.total_eq_tile37All_sum
assert_no_sorry Tile37Counts.normalized_total
assert_no_sorry countsFromDigits_tileAll_map
assert_no_sorry countsFromDigits_map_tileAll
assert_no_sorry countsFromDigits_unrank_valid
assert_no_sorry countsFromDigits_tileCounts_rank_roundtrip
assert_no_sorry validForKey37_meldedHandEncodeNat_success
assert_no_sorry validForKey37_normalizedStanding_rank_roundtrip
assert_no_sorry vectorRank_unrank_tileCounts
assert_no_sorry fixedWays_matches_boundedCombinationDP
assert_no_sorry fixedWays_decomposition_finite
assert_no_sorry fixedWays_succ_decomposition
assert_no_sorry fixedWays_block_sum_decomposition_finite
assert_no_sorry fixedWays_block_sum_decomposition
assert_no_sorry fixedWays_block_sum_step
assert_no_sorry fixedWays_prefix_sum_step
assert_no_sorry fixedComboChoose_success
assert_no_sorry fixedComboChoose_exact
assert_no_sorry fixedComboRankFrom_head_decomposition
assert_no_sorry fixedComboRankFrom_sorted_bound
assert_no_sorry sortFixedMelds_index_pairwise
assert_no_sorry sortFixedMelds_length
assert_no_sorry sortFixedMelds_perm
assert_no_sorry fixedComboRank_sorted_fixedMelds_bound
assert_no_sorry fixedComboUnrank_sorted_fixedMelds_roundtrip
assert_no_sorry meldKeyOffset_mono
assert_no_sorry meldedHandDecodeBase_find_segment
assert_no_sorry meldedHandDecodeBase_segment
assert_no_sorry meldedHandDecodeBase_decodeSegment_ranked_valid
assert_no_sorry meldedHandDecodeBase_ranked_valid
assert_no_sorry meldedHandDecodeBase_success_lt_max
assert_no_sorry meldedHandDecodeBeforeValidation_parts
assert_no_sorry HandSnapshotKey37.encode_of_unchecked_roundtrip
assert_no_sorry HandSnapshotKey37.encode_of_red_restoration
assert_no_sorry HandSnapshotKey37.red_restoration
assert_no_sorry HandSnapshotKey37.encode_valid
assert_no_sorry HandSnapshotKey37.encodeDirect_eq_encode
assert_no_sorry HandSnapshotKey37.valid_encode_decode
assert_no_sorry HandSnapshotKey37.encode_valid_no_red
assert_no_sorry HandSnapshotKey37.encode_valid_no_red_melds
assert_no_sorry validForKey37_red_occupancy_bound
assert_no_sorry validForKey37_unique_red_meld
assert_no_sorry fixedComboUnrank_go_complete
assert_no_sorry fixedComboUnrank_complete
assert_no_sorry fixedComboUnrank_go_rank_facts
assert_no_sorry fixedComboUnrank_rank_success
assert_no_sorry fixedComboUnrank_go_output_valid
assert_no_sorry fixedComboUnrank_output_valid
assert_no_sorry fixedComboCount_eq_sortedFixedMeldVector_card
assert_no_sorry fixedMeld_ofIndex_exists
assert_no_sorry meldedHandDecodeBase_segment_complete
assert_no_sorry meldedHandDecodeBase_complete
assert_no_sorry fixedComboUnrank_go_sorted_roundtrip
assert_no_sorry fixedComboUnrank_sorted_roundtrip
assert_no_sorry fixedComboRank_singleton
assert_no_sorry HandSnapshotKey37.encode_success_valid
assert_no_sorry HandSnapshotKey37.encode_success_decode
assert_no_sorry HandSnapshotKey37.encode_injective_on_success
assert_no_sorry HandSnapshotKey37.encode_success_key_range
assert_no_sorry HandSnapshotKey37.IsInRange
assert_no_sorry HandSnapshotKey37.IsCanonical
assert_no_sorry HandSnapshotKey37.encode_success_iff_valid
assert_no_sorry HandSnapshotKey37.isCanonical_iff_encode_success
assert_no_sorry HandSnapshotKey37.isCanonical_iff_decode_success
assert_no_sorry HandSnapshotKey37.decode_success_inRange
assert_no_sorry HandSnapshotKey37.isCanonical_inRange
assert_no_sorry HandSnapshotKey37.decode_success_valid
assert_no_sorry HandSnapshotKey37.decode_success_reencodes
assert_no_sorry HandSnapshotKey37.decode_success_encodes
assert_no_sorry HandSnapshotKey37.decode_success_range
assert_no_sorry HandSnapshotKey37.encode_success_key_range
assert_no_sorry HandSnapshotKey37.decode_rejects_keyMax
assert_no_sorry HandSnapshotKey37.decode_rejects_negative
assert_no_sorry HandSnapshotKey37.decode_rejects_above_fixedKeyLimit
assert_no_sorry meldKeyOffset_thirteen_fourteen_step
assert_no_sorry meldKeyOffset_fourteen_starts_after_thirteen
assert_no_sorry meldKeyMax_eq_after_all_meld_counts
assert_no_sorry redLocation_lt_six
assert_no_sorry redLocation_composition_lt_216
assert_no_sorry redLocation_composition_injective
assert_no_sorry baseRed_injective
assert_no_sorry applyRedLocation_hand_redLocation
assert_no_sorry redLocation_hand_restore
assert_no_sorry applyRedLocation_meld_redLocation
assert_no_sorry applyRedLocation_meld_restore
assert_no_sorry redLocation_meld_restore
assert_no_sorry replaceNormalWithRed_preserves_normalized
assert_no_sorry replaceRedWithNormal_preserves_normalized
assert_no_sorry applyRedLocation_single_meld_redLocation
assert_no_sorry applyRedLocation_zero_identity
assert_no_sorry applyRedLocation_preserves_other_red
assert_no_sorry applyRedLocation_preserves_other_redLocation
assert_no_sorry redLocation_zero_of_absent
assert_no_sorry meldKeySegments_positive
assert_no_sorry meldKeyOffset_next_starts_after_fourteen

def roundTrips (input : HandSnapshot) : Bool :=
  match HandSnapshotKey37.encode input with
  | .error _ => false
  | .ok key =>
      match HandSnapshotKey37.decode key with
      | .error _ => false
      | .ok decoded =>
          input.same decoded &&
            match HandSnapshotKey37.encode decoded with
            | .ok encoded => encoded == key
            | .error _ => false

def chi123 (offset : Fin 3) : FixedMeld :=
  .chi ⟨.man, ⟨0, by decide⟩⟩ offset

def redChi : FixedMeld :=
  .chiWithTiles ⟨.man, ⟨2, by decide⟩⟩ 2
    (Multiset.ofList [.normal (.suited .man 2), .normal (.suited .man 3), .akaFive .man])

def normalChi : FixedMeld :=
  .chi ⟨.man, ⟨2, by decide⟩⟩ 2

def standing (n : Nat) : Tile37Counts :=
  Tile37Counts.ofNormalizedList ((Tile.all.drop 9).take n)

def checkedEncode (input : HandSnapshot) : Except HandSnapshotKey37Error HandSnapshotKey37 := do
  let rank ← meldedHandEncodeNat input
  encodeRankedHandSnapshot input rank

example :
    ([{ standing := standing 13, fixedMelds := [] },
      { standing := standing 10, fixedMelds := [redChi] },
      { standing := standing 12, fixedMelds := [] },
      { standing := standing 1, fixedMelds := List.replicate 5 (.ankan (.honor 0)) }].all
        fun input => HandSnapshotKey37.encode input == checkedEncode input) = true := by
  native_decide

example : HandSnapshotKey37.keyMax ≤ fixedKeyLimit.toNat := by native_decide

example :
    (roundTrips { standing := standing 13, fixedMelds := [] } &&
     roundTrips { standing := standing 14, fixedMelds := [] } &&
     roundTrips { standing := standing 10, fixedMelds := [redChi] } &&
     roundTrips { standing := standing 7, fixedMelds := [normalChi, redChi] } &&
     roundTrips { standing := standing 1, fixedMelds :=
       [.ankan (.honor 0), .ankan (.honor 1), .ankan (.honor 2), .ankan (.honor 3)] } &&
     roundTrips { standing := standing 2, fixedMelds :=
       [.ankan (.honor 0), .ankan (.honor 1), .ankan (.honor 2), .ankan (.honor 3)] }) = true := by
  native_decide

example :
    (let a : HandSnapshot := { standing := standing 7, fixedMelds := [redChi, normalChi] }
     let b : HandSnapshot := { a with fixedMelds := a.fixedMelds.reverse }
     match HandSnapshotKey37.encode a, HandSnapshotKey37.encode b with
     | .ok x, .ok y => x == y && roundTrips a && roundTrips b
     | _, _ => false) = true := by
  native_decide

example :
    (let a : HandSnapshot :=
        { standing := Tile37Counts.ofList
            (.akaFive .man :: ((Tile.all.drop 9).take 12).map Tile37.normal), fixedMelds := [] }
     let b : HandSnapshot :=
        { standing := Tile37Counts.ofList
            (.normal (.suited .man 4) :: ((Tile.all.drop 9).take 12).map Tile37.normal), fixedMelds := [] }
     match HandSnapshotKey37.encode a, HandSnapshotKey37.encode b with
     | .ok x, .ok y => x != y && roundTrips a && roundTrips b
     | _, _ => false) = true := by
  native_decide

example :
    (let input : HandSnapshot :=
      { standing := Tile37Counts.ofList
          ([.akaFive .man] ++ List.replicate 3 (.normal (.suited .man 4)) ++
            ((Tile.all.drop 9).take 10).map Tile37.normal),
        fixedMelds := [] }
     roundTrips input) = true := by
  native_decide

example :
    (let input : HandSnapshot :=
      { standing := Tile37Counts.ofList
          (List.replicate 4 (.normal (.suited .man 4)) ++
            ((Tile.all.drop 9).take 9).map Tile37.normal),
        fixedMelds := [] }
     match HandSnapshotKey37.encode input with
     | .error (.invalidHandCount (.normal (.suited .man 4)) 4) => true
     | _ => false) = true := by
  native_decide

example :
    (let input : HandSnapshot :=
      { standing := standing 1
        fixedMelds := List.replicate 5 (.ankan (.honor 0)) }
     match HandSnapshotKey37.encode input with
     | .error (.invalidMeldCount 5) => true
     | _ => false) = true := by
  native_decide

example :
    (let melds : List FixedMeld :=
      [ chi123 0, chi123 2, .pon (.honor 0) .shimocha, .pon (.honor 0) .kamicha
      , .daiminkan (.honor 0) .toimen, .kakan (.honor 0) .toimen, .ankan (.honor 0) ]
     match melds.mapM (fun meld => HandSnapshotKey37.encode
        { standing := Tile37Counts.ofNormalizedList ((Tile.all.drop 9).take 10)
          fixedMelds := [meld] }) with
     | .ok keys => keys.eraseDups.length == melds.length
     | .error _ => false) = true := by
  native_decide

example :
    ((List.range 403).all fun index =>
      match FixedMeld.ofIndex index with
      | none => false
      | some meld =>
        let tiles := Tile.all.filter fun tile =>
          meld.occupiedCounts (.normal tile) == 0 &&
          tile != .suited .man 4 && tile != .suited .pin 4 && tile != .suited .sou 4
        let input : HandSnapshot :=
          { standing := Tile37Counts.ofNormalizedList (tiles.take 10), fixedMelds := [meld] }
        match HandSnapshotKey37.encode input with
        | .ok _ => roundTrips input
        | .error (.invalidPhysicalCapacity _ _) => true
        | .error _ => false) = true := by
  native_decide

example :
    ([Suit.man, Suit.pin, Suit.sou].all fun suit =>
      (List.range 403).all fun index =>
        match FixedMeld.ofIndex index with
        | none => false
        | some meld =>
          let normal := Tile37.normal (.suited suit 4)
          if meld.tiles.count normal == 0 then true
          else
            let redMeld : FixedMeld :=
              { meld with tiles := .cons (.akaFive suit) (meld.tiles.erase normal) }
            let tiles := Tile.all.filter fun tile =>
              redMeld.occupiedCounts (.normal tile) == 0 &&
              tile != .suited .man 4 && tile != .suited .pin 4 && tile != .suited .sou 4
            let input : HandSnapshot :=
              { standing := Tile37Counts.ofNormalizedList (tiles.take 10)
                fixedMelds := [redMeld] }
            roundTrips input) = true := by
  native_decide

example :
    (let input : HandSnapshot :=
      { standing := Tile37Counts.ofList
          ([.akaFive .pin, .akaFive .sou] ++
            ((Tile.all.drop 27).take 5).map Tile37.normal),
        fixedMelds := [redChi, chi123 0] }
     roundTrips input) = true := by
  native_decide

example :
    (let redPon := FixedMeld.ponWithTiles (.suited .pin 4) .toimen
        (Multiset.ofList [.akaFive .pin, .normal (.suited .pin 4), .normal (.suited .pin 4)])
     let input : HandSnapshot :=
       { standing := Tile37Counts.ofList
           ([.akaFive .sou] ++ ((Tile.all.drop 27).take 6).map Tile37.normal),
         fixedMelds := [redPon, redChi] }
     let reversed : HandSnapshot := { input with fixedMelds := input.fixedMelds.reverse }
     match HandSnapshotKey37.encode input, HandSnapshotKey37.encode reversed with
     | .ok first, .ok second => first == second && roundTrips input && roundTrips reversed
     | _, _ => false) = true := by
  native_decide

example :
    (let a : HandSnapshot :=
      { standing := Tile37Counts.ofList
          ([.akaFive .man] ++ ((Tile.all.drop 9).take 9).map Tile37.normal),
        fixedMelds := [normalChi] }
     let b : HandSnapshot :=
      { standing := Tile37Counts.ofList
          ([.normal (.suited .man 4)] ++ ((Tile.all.drop 9).take 9).map Tile37.normal),
        fixedMelds := [redChi] }
     match HandSnapshotKey37.encode a, HandSnapshotKey37.encode b with
     | .ok x, .ok y => x != y && roundTrips a && roundTrips b
     | _, _ => false) = true := by
  native_decide

example :
    (match HandSnapshotKey37.encode
      { standing := standing 12, fixedMelds := [] } with
    | .error (.invalidHandTotal 12) => true
    | _ => false) = true ∧
    (match HandSnapshotKey37.decode ⟨-1⟩ with
    | .error (.keyOutOfRange (-1)) => true
    | _ => false) = true ∧
    (match HandSnapshotKey37.decode ⟨Int.ofNat HandSnapshotKey37.keyMax⟩ with
    | .error (.keyOutOfRange _) => true
    | _ => false) = true := by
  native_decide

example :
    (let input : HandSnapshot :=
      { standing := Tile37Counts.ofList
          ([.akaFive .man] ++ ((Tile.all.drop 9).take 9).map Tile37.normal),
        fixedMelds := [redChi] }
     match HandSnapshotKey37.encode input with
     | .error (.invalidPhysicalCapacity (.akaFive .man) 2) => true
     | _ => false) = true := by
  native_decide

example :
    (let bad := FixedMeld.withTiles (.ankan (.honor 0)) (Multiset.ofList [.akaFive .man])
     match HandSnapshotKey37.encode { standing := standing 10, fixedMelds := [bad] } with
     | .error .invalidMeldComposition => true
     | _ => false) = true := by
  native_decide

example :
    (match HandSnapshotKey37.decode ⟨19285627902410⟩ with
    | .error (.invalidRedLocation .man 2) => true
    | _ => false) = true := by
  native_decide

/-- info: Except.ok 19285627902408 -/
#guard_msgs in
#eval (HandSnapshotKey37.encode
  { standing := Tile37Counts.ofNormalizedList (Tile.all.take 13), fixedMelds := [] }).map
    HandSnapshotKey37.value

/-- info: Except.ok 3838404991249 -/
#guard_msgs in
#eval (HandSnapshotKey37.encode
  { standing := Tile37Counts.ofList
      (.akaFive .man :: ((Tile.all.drop 9).take 12).map Tile37.normal),
    fixedMelds := [] }).map HandSnapshotKey37.value

/-- info: Except.ok 95117678369282 -/
#guard_msgs in
#eval (HandSnapshotKey37.encode { standing := standing 10, fixedMelds := [redChi] }).map
  HandSnapshotKey37.value

example :
    (let a : HandSnapshot :=
        { standing := Tile37Counts.ofList
            ([.akaFive .man, .akaFive .man] ++ ((Tile.all.drop 9).take 11).map Tile37.normal),
          fixedMelds := [] }
     match HandSnapshotKey37.encode a with
     | .error (.invalidHandCount (.akaFive .man) 2) => true
     | _ => false) = true := by
  native_decide
