import Lean
import MahjongHandHash

open Lean MahjongDomain

def getTile37 (code : Nat) : Except String Tile37 := do
  if h : code < 37 then
    pure (Tile37.ofIndex ⟨code, h⟩)
  else
    throw "tile37 code is outside 0..36"

def callerFromTenhouDirection (direction : Nat) : Except String RelativeCaller :=
  match direction with
  | 1 => .ok .shimocha
  | 2 => .ok .toimen
  | 3 => .ok .kamicha
  | _ => .error "open meld has an invalid relative caller"

def firstNormalizedTile (tiles : List Tile37) : Except String Tile := do
  match tiles with
  | [] => throw "fixed meld has no tiles"
  | tile :: _ => pure tile.normalized

def indexOfTile37 (tiles : List Tile37) (target : Tile37) : Option Nat :=
  let rec search (remaining : List Tile37) (index : Nat) : Option Nat :=
    match remaining with
    | [] => none
    | tile :: rest => if tile == target then some index else search rest (index + 1)
  search tiles 0

def makeFixedMeld (json : Json) : Except String (Option FixedMeld) := do
  let kind ← json.getObjValAs? String "call_kind"
  if kind == "nuki" then
    return none

  let direction ← json.getObjValAs? Nat "relative_from"
  let tileCodes ← json.getObjValAs? (Array Nat) "tile37_codes"
  let tiles ← tileCodes.toList.mapM getTile37
  let baseTile ← firstNormalizedTile tiles
  match kind with
  | "chi" => do
      if tiles.length != 3 then throw "chi has an invalid tile count"
      let calledCode ← json.getObjValAs? (Option Nat) "called_tile37_code"
      let some calledCode := calledCode
        | throw "chi is missing its called tile"
      let calledTile ← getTile37 calledCode
      let some calledOffset := indexOfTile37 tiles calledTile
        | throw "chi called tile is not in its composition"
      if h : calledOffset < 3 then
        match baseTile with
        | .suited suit rank =>
            if hstart : rank.val < 7 then
              let sequence : Shuntsu := ⟨suit, ⟨rank.val, hstart⟩⟩
              let offset : Fin 3 := ⟨calledOffset, h⟩
              pure (some (FixedMeld.withTiles
                (.chi sequence offset) (Multiset.ofList tiles)))
            else
              throw "chi starts outside a numbered suit sequence"
        | .honor _ => throw "chi contains an honor tile"
      else
        throw "chi called tile position is outside its composition"
  | "pon" | "open_kan" | "added_kan" => do
      let expectedCount := if kind == "pon" then 3 else 4
      if tiles.length != expectedCount then throw "triplet meld has an invalid tile count"
      let caller ← callerFromTenhouDirection direction
      let shape :=
        if kind == "pon" then
          FixedMeldShape.pon baseTile caller
        else if kind == "open_kan" then
          FixedMeldShape.daiminkan baseTile caller
        else
          FixedMeldShape.kakan baseTile caller
      pure (some (FixedMeld.withTiles shape (Multiset.ofList tiles)))
  | "closed_kan" => do
      if direction != 0 || tiles.length != 4 then throw "closed kan has invalid call details"
      pure (some (FixedMeld.withTiles (.ankan baseTile) (Multiset.ofList tiles)))
  | _ => throw "unsupported fixed meld kind"

def parseSnapshot (json : Json) : Except String HandSnapshot := do
  let standingCodes ← json.getObjValAs? (Array Nat) "standing_tile37_codes"
  let standingTiles ← standingCodes.toList.mapM getTile37
  let meldJson ← json.getObjValAs? (Array Json) "fixed_melds"
  let fixedMelds ← (meldJson.toList.mapM makeFixedMeld).map fun melds =>
    melds.filterMap id
  pure {
    standing := Tile37Counts.ofList standingTiles
    fixedMelds
  }

def median (values : Array Float) : Float :=
  let sorted := values.qsort (· ≤ ·)
  let middle := sorted.size / 2
  if sorted.size % 2 == 0 then
    (sorted[middle - 1]! + sorted[middle]!) / 2
  else
    sorted[middle]!

def benchmarkEncode
    (snapshots : Array HandSnapshot)
    (repeatCount : Nat)
    (direct : Bool) : IO (Array Float) := do
  for snapshot in snapshots do
    let result :=
      if direct then HandSnapshotKey37.encodeDirect snapshot
      else HandSnapshotKey37.encode snapshot
    match result with
    | .ok _ => pure ()
    | .error error => throw (IO.userError s!"invalid benchmark snapshot: {reprStr error}")
  let mut timings := #[]
  for _ in [:repeatCount] do
    let start ← IO.monoNanosNow
    for snapshot in snapshots do
      let result :=
        if direct then HandSnapshotKey37.encodeDirect snapshot
        else HandSnapshotKey37.encode snapshot
      match result with
      | .ok _ => pure ()
      | .error error => throw (IO.userError s!"invalid benchmark snapshot: {reprStr error}")
    let elapsed ← IO.monoNanosNow
    timings := timings.push ((elapsed - start).toFloat / snapshots.size.toFloat)
  pure timings

def benchmarkComponent
    (snapshots : Array HandSnapshot)
    (repeatCount : Nat)
    (run : HandSnapshot → Except HandSnapshotKey37Error Nat)
    : IO (Array Float) := do
  for snapshot in snapshots do
    match run snapshot with
    | .ok _ => pure ()
    | .error error => throw (IO.userError s!"invalid benchmark snapshot: {reprStr error}")
  let mut timings := #[]
  for _ in [:repeatCount] do
    let start ← IO.monoNanosNow
    for snapshot in snapshots do
      match run snapshot with
      | .ok _ => pure ()
      | .error error => throw (IO.userError s!"invalid benchmark snapshot: {reprStr error}")
    let elapsed ← IO.monoNanosNow
    timings := timings.push ((elapsed - start).toFloat / snapshots.size.toFloat)
  pure timings

def benchmarkComponentUnit
    (snapshots : Array HandSnapshot)
    (repeatCount : Nat)
    (run : HandSnapshot → Nat)
    : IO (Array Float) := do
  let mut timings := #[]
  for _ in [:repeatCount] do
    let start ← IO.monoNanosNow
    for snapshot in snapshots do
      let _ := run snapshot
    let elapsed ← IO.monoNanosNow
    timings := timings.push ((elapsed - start).toFloat / snapshots.size.toFloat)
  pure timings

def main (_ : List String) : IO UInt32 := do
  let repeatCount := 100
  let stdin ← IO.getStdin
  let inputText ← stdin.readToEnd
  let input ← match Json.parse inputText with
    | .ok value => pure value
    | .error error => throw (IO.userError s!"invalid benchmark JSON: {error}")
  let snapshotJson ← match input.getObjValAs? (Array Json) "snapshots" with
    | .ok value => pure value
    | .error error => throw (IO.userError s!"benchmark snapshots omitted: {error}")
  let mut snapshots := #[]
  for json in snapshotJson do
    match parseSnapshot json with
    | .ok snapshot => snapshots := snapshots.push snapshot
    | .error error => throw (IO.userError s!"invalid snapshot: {error}")
  if snapshots.isEmpty then
    throw (IO.userError "benchmark has no snapshots")

  for snapshot in snapshots do
    match rankValidHandSnapshot snapshot, rankValidHandSnapshotFast snapshot with
    | .ok oldRank, .ok fastRank =>
        if oldRank != fastRank then
          throw (IO.userError s!"fast rank differs from checked rank: {oldRank} != {fastRank}")
    | .error _, .error _ => pure ()
    | _, _ => throw (IO.userError "fast rank and checked rank have different success statuses")

  let directTimings ← benchmarkEncode snapshots repeatCount true
  let encodeTimings ← benchmarkEncode snapshots repeatCount false
  let validityTimings ← benchmarkComponentUnit snapshots repeatCount fun snapshot =>
    match snapshot.validForKey37 with
    | .ok _ => 0
    | .error _ => 1
  let standingRankTimings ← benchmarkComponentUnit snapshots repeatCount fun snapshot =>
    vectorRank snapshot.normalizedStanding snapshot.standing.total
  let sortedMeldTimings ← benchmarkComponentUnit snapshots repeatCount fun snapshot =>
    (sortFixedMelds snapshot.fixedMelds).length
  let fixedRankTimings ← benchmarkComponentUnit snapshots repeatCount fun snapshot =>
    let sorted := sortFixedMelds snapshot.fixedMelds
    fixedComboRank (sorted.map FixedMeld.index)
  let redLocationTimings ← benchmarkComponentUnit snapshots repeatCount fun snapshot =>
    let sorted := sortFixedMelds snapshot.fixedMelds
    redLocation snapshot sorted .man +
      6 * redLocation snapshot sorted .pin +
      36 * redLocation snapshot sorted .sou
  let rankTimings ← benchmarkComponent snapshots repeatCount rankValidHandSnapshot
  let encodeNatTimings ← benchmarkComponent snapshots repeatCount meldedHandEncodeNat
  let rankFastTimings ← benchmarkComponent snapshots repeatCount rankValidHandSnapshotFast

  let directMedian := median directTimings
  let encodeMedian := median encodeTimings
  let directMean := directTimings.foldl (· + ·) 0 / directTimings.size.toFloat
  let encodeMean := encodeTimings.foldl (· + ·) 0 / encodeTimings.size.toFloat
  let directMin := directTimings.foldl min (directTimings[0]!)
  let encodeMin := encodeTimings.foldl min (encodeTimings[0]!)
  let validityMedian := median validityTimings
  let standingRankMedian := median standingRankTimings
  let sortedMeldMedian := median sortedMeldTimings
  let fixedRankMedian := median fixedRankTimings
  let redLocationMedian := median redLocationTimings
  let rankMedian := median rankTimings
  let encodeNatMedian := median encodeNatTimings
  let rankFastMedian := median rankFastTimings

  IO.println s!"snapshots={snapshots.size} repetitions={repeatCount}"
  IO.println s!"encodeDirect ns/snapshot mean={directMean / 1.0} median={directMedian / 1.0} min={directMin / 1.0}"
  IO.println s!"encode ns/snapshot mean={encodeMean / 1.0} median={encodeMedian / 1.0} min={encodeMin / 1.0}"
  IO.println s!"validity ns/snapshot median={validityMedian / 1.0}"
  IO.println s!"standing rank ns/snapshot median={standingRankMedian / 1.0}"
  IO.println s!"sorted meld ns/snapshot median={sortedMeldMedian / 1.0}"
  IO.println s!"fixed rank ns/snapshot median={fixedRankMedian / 1.0}"
  IO.println s!"red location ns/snapshot median={redLocationMedian / 1.0}"
  IO.println s!"rankValidHandSnapshot ns/snapshot median={rankMedian / 1.0}"
  IO.println s!"meldedHandEncodeNat ns/snapshot median={encodeNatMedian / 1.0}"
  IO.println s!"rankValidHandSnapshotFast ns/snapshot median={rankFastMedian / 1.0}"
  pure 0
