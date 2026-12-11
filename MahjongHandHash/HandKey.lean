module

public import MahjongDomain.Tile
public import MahjongDomain.Hand
public import MahjongDomain.Parts
public import MahjongDomain.HandSnapshot
public meta import MahjongDomain.Tile

@[expose] public section

namespace MahjongDomain

structure HandSnapshotKey37 where
  value : Int
  deriving DecidableEq, Repr, BEq

abbrev fixedKeyLimit : Int := 9223372036854775807

inductive HandSnapshotKey37Error
  | invalidHandTotal (handTotal : Nat)
  | invalidMeldCount (meldCount : Nat)
  | invalidHandCount (tile : Tile37) (count : Nat)
  | invalidPhysicalCapacity (tile : Tile37) (count : Nat)
  | invalidMeldComposition
  | invalidRedLocation (suit : Suit) (location : Nat)
  | keyOutOfRange (key : Int)
  | roundTripFailure (key : Int)
  deriving DecidableEq, Repr

namespace RelativeCaller

def index : RelativeCaller -> Nat
  | .shimocha => 0
  | .toimen => 1
  | .kamicha => 2

def ofIndex (value : Nat) : Option RelativeCaller :=
  match value with
  | 0 => some .shimocha
  | 1 => some .toimen
  | 2 => some .kamicha
  | _ => none

end RelativeCaller

def countDigitsExactly (tiles : List Tile) (remaining : Nat) : Nat :=
  let variableCount := tiles.length
  if variableCount = 0 then
    if remaining = 0 then 1 else 0
  else
    let signedCount : Int :=
      (List.range 5).foldl
        (fun total j =>
          let shifted := j * 5
          if shifted ≤ remaining then
            let term : Int :=
              Int.ofNat (Nat.choose variableCount j *
                Nat.choose (remaining - shifted + variableCount - 1) (variableCount - 1))
            if j % 2 = 0 then total + term else total - term
          else total)
        0
    signedCount.natAbs

def vectorRankDigits (digits : List Nat) (total : Nat) : Nat :=
  match digits with
  | [] => 0
  | digit :: rest =>
      (List.range digit).foldl
        (fun rank earlier =>
          rank + if earlier ≤ total
            then countDigitsExactly (List.replicate rest.length (.honor 0))
              (total - earlier)
            else 0)
        0
        + vectorRankDigits rest (total - digit)

def vectorRank (counts : TileCounts) (total : Nat) : Nat :=
  vectorRankDigits (Tile.all.map counts) total

def countDigitsExactlyFast (variableCount remaining : Nat) : Nat :=
  if variableCount = 0 then
    if remaining = 0 then 1 else 0
  else
    let term0 :=
      Nat.choose variableCount 0 *
        Nat.choose (remaining + variableCount - 1) (variableCount - 1)
    let term1 :=
      if 5 ≤ remaining then
        Nat.choose variableCount 1 *
          Nat.choose (remaining - 5 + variableCount - 1) (variableCount - 1)
      else 0
    let term2 :=
      if 10 ≤ remaining then
        Nat.choose variableCount 2 *
          Nat.choose (remaining - 10 + variableCount - 1) (variableCount - 1)
      else 0
    let term3 :=
      if 15 ≤ remaining then
        Nat.choose variableCount 3 *
          Nat.choose (remaining - 15 + variableCount - 1) (variableCount - 1)
      else 0
    let term4 :=
      if 20 ≤ remaining then
        Nat.choose variableCount 4 *
          Nat.choose (remaining - 20 + variableCount - 1) (variableCount - 1)
      else 0
    let signed : Int :=
      Int.ofNat term0 - Int.ofNat term1 + Int.ofNat term2 -
        Int.ofNat term3 + Int.ofNat term4
    signed.natAbs

def standingCountTable : Array Nat :=
  Id.run do
    let mut table := #[]
    for remaining in [:15] do
      for variableCount in [:35] do
        table := table.push (countDigitsExactlyFast variableCount remaining)
    pure table

def standingCountFast (variableCount remaining : Nat) : Nat :=
  if remaining ≥ 15 || variableCount ≥ 35 then
    countDigitsExactlyFast variableCount remaining
  else
    standingCountTable[remaining * 35 + variableCount]!

def vectorRankFast (counts : TileCounts) (total : Nat) : Nat :=
  let rec rankRemaining (tiles : List Tile) (remaining rank : Nat) : Nat :=
    match tiles with
    | [] => rank
    | tile :: rest =>
        let digit := counts tile
        let earlierRank :=
          (List.range digit).foldl
            (fun total earlier =>
              total + if earlier ≤ remaining then
                standingCountFast rest.length (remaining - earlier)
              else 0)
            0
        rankRemaining rest (remaining - digit) (rank + earlierRank)
  rankRemaining Tile.all total 0

def vectorDigitBlocks (count remaining : Nat) : List Nat :=
  (List.range 5).map fun digit =>
    if digit ≤ remaining then
      countDigitsExactly (List.replicate count (.honor 0)) (remaining - digit)
    else 0

def chooseVectorDigitBlock : List Nat → Nat → Nat × Nat
  | [], rank => (0, rank)
  | block :: rest, rank =>
      if rank < block then (0, rank)
      else
        let (digit, residual) := chooseVectorDigitBlock rest (rank - block)
        (digit + 1, residual)

def vectorDigitsUnrankCount (count remaining rank : Nat) : List Nat × Nat :=
  match count with
  | 0 => ([], rank)
  | count + 1 =>
      let (selected, restRank) :=
        chooseVectorDigitBlock (vectorDigitBlocks count remaining) rank
      let digit := if selected ≥ 5 then 0 else selected
      let (suffix, finalRank) :=
        vectorDigitsUnrankCount count (remaining - digit) restRank
      (digit :: suffix, finalRank)

def vectorDigitsUnrank (remaining rank : Nat) : List Nat :=
  (vectorDigitsUnrankCount Tile.all.length remaining rank).1

def countsFromDigits (digits : List Nat) : TileCounts :=
  TileCounts.ofList
    ((Tile.all.zip digits).flatMap fun pair =>
      List.replicate pair.2 pair.1)

def binom (n k : Nat) : Nat :=
  Nat.choose n k

def fixedWays (first remaining : Nat) : Nat :=
  if remaining = 0 then 1
  else if first ≥ 403 then 0
  else binom (403 - first + remaining - 1) remaining

def fixedWaysFast (first remaining : Nat) : Nat :=
  if remaining = 0 then 1
  else if first ≥ 403 then 0
  else Nat.choose (403 - first + remaining - 1) remaining

def fixedWaysTable : Array Nat :=
  Id.run do
    let mut table := #[]
    for remaining in [:5] do
      for first in [:403] do
        table := table.push (fixedWaysFast first remaining)
    pure table

def fixedWaysCached (first remaining : Nat) : Nat :=
  if remaining ≥ 5 || first ≥ 403 then
    fixedWaysFast first remaining
  else
    fixedWaysTable[remaining * 403 + first]!

def fixedComboCount (meldCount : Nat) : Nat :=
  fixedWays 0 meldCount

def fixedComboCountFast (meldCount : Nat) : Nat :=
  fixedWaysCached 0 meldCount

def FixedMeldShape.index : FixedMeldShape -> Nat
  | .chi sequence offset =>
      let suitIndex :=
        match sequence.suit with
        | .man => 0
        | .pin => 1
        | .sou => 2
      suitIndex * 21 + sequence.start.val * 3 + offset.val
  | .pon tile caller => 63 + tile.index.val * 3 + caller.index
  | .daiminkan tile caller => 165 + tile.index.val * 3 + caller.index
  | .kakan tile caller => 267 + tile.index.val * 3 + caller.index
  | .ankan tile => 369 + tile.index.val

def FixedMeld.index (meld : FixedMeld) : Nat :=
  meld.shape.index

def FixedMeld.redMask (meld : FixedMeld) : Nat :=
  (if meld.tiles.count (.akaFive .man) > 0 then 1 else 0) +
  (if meld.tiles.count (.akaFive .pin) > 0 then 2 else 0) +
  (if meld.tiles.count (.akaFive .sou) > 0 then 4 else 0)

def tileFromIndex (value : Nat) : Option Tile :=
  Tile.all[value]?

def FixedMeld.ofIndex (value : Nat) : Option FixedMeld :=
  if value < 63 then
    let suitIndex := value / 21
    let remainder := value % 21
    let suit : Suit :=
      match suitIndex with
      | 0 => .man
      | 1 => .pin
      | _ => .sou
    let startValue := remainder / 3
    let offsetValue := remainder % 3
    if hstart : startValue < 7 then
      if hoffset : offsetValue < 3 then
        some (.chi ⟨suit, ⟨startValue, hstart⟩⟩ ⟨offsetValue, hoffset⟩)
      else none
    else none
  else if value < 165 then
    let offset := value - 63
    match tileFromIndex (offset / 3) with
    | none => none
    | some tile =>
        match RelativeCaller.ofIndex (offset % 3) with
        | none => none
        | some caller => some (.pon tile caller)
  else if value < 267 then
    let offset := value - 165
    match tileFromIndex (offset / 3) with
    | none => none
    | some tile =>
        match RelativeCaller.ofIndex (offset % 3) with
        | none => none
        | some caller => some (.daiminkan tile caller)
  else if value < 369 then
    let offset := value - 267
    match tileFromIndex (offset / 3) with
    | none => none
    | some tile =>
        match RelativeCaller.ofIndex (offset % 3) with
        | none => none
        | some caller => some (.kakan tile caller)
  else if value < 403 then
    (tileFromIndex (value - 369)).map .ankan
  else
    none

def insertFixedMeld (meld : FixedMeld) : List FixedMeld -> List FixedMeld
  | [] => [meld]
  | first :: rest =>
      if meld.index < first.index ||
          (meld.index == first.index && meld.redMask ≤ first.redMask) then meld :: first :: rest
      else first :: insertFixedMeld meld rest

def sortFixedMelds (melds : List FixedMeld) : List FixedMeld :=
  melds.foldl (fun result meld => insertFixedMeld meld result) []

def fixedComboRankFrom (minimum remaining : Nat) :
    List Nat -> Nat
  | [] => 0
  | head :: rest =>
      (if head ≤ minimum then 0
       else
        (List.range (head - minimum)).foldl
          (fun total offset =>
            total + fixedWays (minimum + offset) (remaining - 1))
          0)
      + fixedComboRankFrom head (remaining - 1) rest

def fixedComboRank (indices : List Nat) : Nat :=
  fixedComboRankFrom 0 indices.length indices

def fixedComboRankFast (indices : List Nat) : Nat :=
  let rec rankFrom (minimum remaining : Nat) (values : List Nat) : Nat :=
    match values with
    | [] => 0
    | head :: rest =>
        let skip :=
          if minimum < head then
            (List.range (head - minimum)).foldl
              (fun total offset =>
                total + fixedWaysCached (minimum + offset) (remaining - 1))
              0
          else 0
        skip + rankFrom head (remaining - 1) rest
  rankFrom 0 indices.length indices

def fixedComboUnrank (meldCount rank : Nat) : Option (List Nat) :=
  let rec go (minimum remaining rank : Nat) : Option (List Nat) :=
    if remaining = 0 then
      if rank = 0 then some [] else none
    else
      let rec choose (head rank : Nat) : Option (Nat × Nat) :=
        if head ≥ 403 then none
        else
          let block := fixedWays head (remaining - 1)
          if rank < block then some (head, rank)
          else choose (head + 1) (rank - block)
      match choose minimum rank with
      | none => none
      | some (head, restRank) =>
          (go head (remaining - 1) restRank).map (fun rest => head :: rest)
  go 0 meldCount rank

def HandSnapshot.fixedMeldCount (input : HandSnapshot) : Nat :=
  input.fixedMelds.length

def HandSnapshot.validForKey37 (input : HandSnapshot) : Except HandSnapshotKey37Error Unit := do
  let meldCount := input.fixedMeldCount
  if meldCount > 4 then
    .error (.invalidMeldCount meldCount)
  else
    let handTotal := input.standing.total
    let expected13 : Nat := 13 - 3 * meldCount
    let expected14 : Nat := 14 - 3 * meldCount
    if handTotal ≠ expected13 ∧ handTotal ≠ expected14 then
      .error (.invalidHandTotal handTotal)
    else
      if !input.hasValidMeldCompositions then
        .error .invalidMeldComposition
      else
        match Tile37.all.find? (fun tile =>
          tile.capacity < input.standing tile) with
        | some tile => .error (.invalidHandCount tile (input.standing tile))
        | none =>
          match Tile37.all.find? (fun tile =>
            tile.capacity < input.occupiedCounts tile) with
          | some tile =>
            .error (.invalidPhysicalCapacity tile (input.occupiedCounts tile))
          | none => pure ()

def meldKeyOffset (meldCount : Nat) (base14 : Bool) : Nat :=
  let previous :=
    (List.range meldCount).foldl
      (fun offset m =>
      let h13 := 13 - 3 * m
      let h14 := 14 - 3 * m
      offset + countDigitsExactly Tile.all h13 * fixedComboCount m +
        countDigitsExactly Tile.all h14 * fixedComboCount m)
      0
  if base14 then
    previous + countDigitsExactly Tile.all (13 - 3 * meldCount) * fixedComboCount meldCount
  else previous

def meldKeyOffsetFast (meldCount : Nat) (base14 : Bool) : Nat :=
  let previous :=
    (List.range meldCount).foldl
      (fun offset m =>
        let h13 := 13 - 3 * m
        let h14 := 14 - 3 * m
        offset +
          standingCountFast Tile.all.length h13 * fixedComboCountFast m +
          standingCountFast Tile.all.length h14 * fixedComboCountFast m)
      0
  if base14 then
    previous +
      standingCountFast Tile.all.length (13 - 3 * meldCount) *
        fixedComboCountFast meldCount
  else previous

def meldKeyMax : Nat :=
  (List.range 5).foldl
    (fun total m =>
      let f := fixedComboCount m
      total + countDigitsExactly Tile.all (13 - 3 * m) * f +
        countDigitsExactly Tile.all (14 - 3 * m) * f)
    0

def redLocation (input : HandSnapshot) (melds : List FixedMeld) (suit : Suit) : Nat :=
  if input.standing (.akaFive suit) > 0 then 1
  else match melds.findIdx? (fun meld => meld.tiles.count (.akaFive suit) > 0) with
    | some index => index + 2
    | none => 0

def rankValidHandSnapshot (input : HandSnapshot) :
    Except HandSnapshotKey37Error Nat := do
  let meldCount := input.fixedMeldCount
  let handTotal := input.standing.total
  let base14 := handTotal = 14 - 3 * meldCount
  let handRank := vectorRank input.normalizedStanding handTotal
  let sorted := sortFixedMelds input.fixedMelds
  let fixedRank := fixedComboRank (sorted.map FixedMeld.index)
  let handCount := countDigitsExactly Tile.all handTotal
  let base :=
    meldKeyOffset meldCount base14 +
      fixedRank * handCount + handRank
  let red := redLocation input sorted .man + 6 * redLocation input sorted .pin +
    36 * redLocation input sorted .sou
  pure (base * 216 + red)

def rankValidHandSnapshotFast (input : HandSnapshot) :
    Except HandSnapshotKey37Error Nat := do
  let meldCount := input.fixedMeldCount
  let handTotal := input.standing.total
  let base14 := handTotal = 14 - 3 * meldCount
  let handRank := vectorRankFast input.normalizedStanding handTotal
  let sorted := sortFixedMelds input.fixedMelds
  let fixedRank := fixedComboRankFast (sorted.map FixedMeld.index)
  let handCount := standingCountFast Tile.all.length handTotal
  let base :=
    meldKeyOffsetFast meldCount base14 +
      fixedRank * handCount + handRank
  let red := redLocation input sorted .man + 6 * redLocation input sorted .pin +
    36 * redLocation input sorted .sou
  pure (base * 216 + red)

def meldedHandEncodeNat (input : HandSnapshot) :
    Except HandSnapshotKey37Error Nat := do
  _ ← input.validForKey37
  rankValidHandSnapshot input

def meldedHandDecodeBase (key : Int) :
    Except HandSnapshotKey37Error HandSnapshot :=
  if key < 0 then
    .error (.keyOutOfRange key)
  else
    let keyNat := key.toNat
    if keyNat ≥ meldKeyMax then
      .error (.keyOutOfRange key)
    else
      let rec find (m : Nat) (offset : Nat) :
          Except HandSnapshotKey37Error HandSnapshot :=
        if m ≥ 5 then
          .error (.keyOutOfRange key)
        else
          let f := fixedComboCount m
          let h13 := 13 - 3 * m
          let c13 := countDigitsExactly Tile.all h13
          let seg13 := c13 * f
          if keyNat < offset + seg13 then
            decodeSegment m h13 c13 f (keyNat - offset)
          else
            let h14 := 14 - 3 * m
            let c14 := countDigitsExactly Tile.all h14
            let seg14 := c14 * f
            if keyNat < offset + seg13 + seg14 then
              decodeSegment m h14 c14 f (keyNat - offset - seg13)
            else
              find (m + 1) (offset + seg13 + seg14)
      find 0 0
where
  decodeSegment (meldCount handTotal handCount fixedCount segmentRank : Nat) :
      Except HandSnapshotKey37Error HandSnapshot := do
    let fixedRank := segmentRank / handCount
    let handRank := segmentRank % handCount
    if fixedRank ≥ fixedCount then
      .error (.keyOutOfRange key)
    else
      let digits := vectorDigitsUnrank handTotal handRank
      let hand := countsFromDigits digits
      match fixedComboUnrank meldCount fixedRank with
      | none => .error (.keyOutOfRange key)
      | some indices =>
          let meldOptions := indices.map FixedMeld.ofIndex
          if meldOptions.any Option.isNone then
            .error (.keyOutOfRange key)
          else
            let melds := meldOptions.filterMap id
            let input : HandSnapshot :=
              { standing := Tile37Counts.fromNormalized hand, fixedMelds := melds }
            pure input

def applyRedLocation (input : HandSnapshot) (suit : Suit) (location : Nat) :
    Except HandSnapshotKey37Error HandSnapshot := do
  if location == 0 then pure input
  else
    let normal := Tile37.normal (.suited suit ⟨4, by decide⟩)
    if location == 1 then
      if input.standing normal == 0 then .error (.invalidRedLocation suit location)
      else
        pure { input with standing := fun tile =>
          if tile == normal then input.standing tile - 1
          else if tile == .akaFive suit then 1
          else input.standing tile }
    else
      let index := location - 2
      match input.fixedMelds[index]? with
      | none => .error (.invalidRedLocation suit location)
      | some meld =>
        if meld.tiles.count normal == 0 then .error (.invalidRedLocation suit location)
        else
          let redMeld := { meld with tiles := .cons (.akaFive suit) (meld.tiles.erase normal) }
          pure { input with fixedMelds := input.fixedMelds.set index redMeld }

def validateDecodedHandSnapshot (input : HandSnapshot) :
    Except HandSnapshotKey37Error HandSnapshot := do
  _ ← input.validForKey37
  pure input

def meldedHandDecodeBeforeValidation (key : Int) :
    Except HandSnapshotKey37Error HandSnapshot := do
  if key < 0 ∨ key.toNat ≥ meldKeyMax * 216 then
    .error (.keyOutOfRange key)
  else
    let input ← meldedHandDecodeBase (Int.ofNat (key.toNat / 216))
    let red := key.toNat % 216
    let input ← applyRedLocation input .man (red % 6)
    let input ← applyRedLocation input .pin (red / 6 % 6)
    let input ← applyRedLocation input .sou (red / 36)
    pure input

def meldedHandDecodeUnchecked (key : Int) :
    Except HandSnapshotKey37Error HandSnapshot := do
  let input ← meldedHandDecodeBeforeValidation key
  validateDecodedHandSnapshot input

def reencodeDecodedHandSnapshot (key : HandSnapshotKey37) (decoded : HandSnapshot) :
    Except HandSnapshotKey37Error HandSnapshot :=
  match meldedHandEncodeNat decoded with
  | .error _ => .error (.roundTripFailure key.value)
  | .ok encoded =>
      if encoded = key.value.toNat then pure decoded
      else .error (.roundTripFailure key.value)

def decodeHandSnapshotChecked (key : HandSnapshotKey37) :
    Except HandSnapshotKey37Error HandSnapshot := do
  let decoded ← meldedHandDecodeUnchecked key.value
  reencodeDecodedHandSnapshot key decoded

def HandSnapshotKey37.decode (key : HandSnapshotKey37) :
    Except HandSnapshotKey37Error HandSnapshot := do
  if key.value < 0 ∨ key.value > fixedKeyLimit then
    .error (.keyOutOfRange key.value)
  else
    decodeHandSnapshotChecked key

def encodeRankedHandSnapshot (input : HandSnapshot) (rank : Nat) :
    Except HandSnapshotKey37Error HandSnapshotKey37 :=
  if rank > fixedKeyLimit.toNat then
    .error (.keyOutOfRange (Int.ofNat rank))
  else
    match HandSnapshotKey37.decode ⟨Int.ofNat rank⟩ with
    | .error _ => .error (.roundTripFailure (Int.ofNat rank))
    | .ok decoded =>
        if HandSnapshot.same decoded input then
          pure ⟨Int.ofNat rank⟩
        else
          .error (.roundTripFailure (Int.ofNat rank))

def HandSnapshotKey37.encodeDirect (input : HandSnapshot) :
    Except HandSnapshotKey37Error HandSnapshotKey37 := do
  let rank ← meldedHandEncodeNat input
  if rank > fixedKeyLimit.toNat then
    .error (.keyOutOfRange (Int.ofNat rank))
  else
    pure ⟨Int.ofNat rank⟩

-- The runtime implementation is proved equivalent to the checked specification.
@[implemented_by HandSnapshotKey37.encodeDirect]
def HandSnapshotKey37.encode (input : HandSnapshot) :
    Except HandSnapshotKey37Error HandSnapshotKey37 := do
  let rank ← meldedHandEncodeNat input
  encodeRankedHandSnapshot input rank

namespace HandSnapshotKey37

def storageVersion : Nat := 1

def keyMax : Nat := meldKeyMax * 216

end HandSnapshotKey37

end MahjongDomain
