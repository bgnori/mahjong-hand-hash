# Mahjong hand hash

`HandSnapshotKey37` is the reversible key for a shared
`MahjongDomain.HandSnapshot`. Import `MahjongHandHash` or
`MahjongHandHash.HandKey`; declarations are in `MahjongDomain`.
The former `TileCountsKey` and `MeldAwareHandKey` implementations and APIs
have been removed. Their values are not compatible with this key.

The domain is four-player 13- or 14-tile-equivalent hands with at most four
fixed melds. Standing tiles include the draw; a kan occupies four physical
tiles. Red and normal fives, meld type, called tile and caller are retained.
Meld order is ignored, but multiplicity is retained. The encoder validates
meld composition and the Core 37-kind physical-copy capacities, including
one red and three normal fives per suit. Invalid inputs return an error.

The key is a non-negative signed INT64. Values below `keyMax` can include
holes; decode rejects invalid or noncanonical combinations. Compiled encoding
uses `encodeDirect` without a runtime decode; decoding still checks its
inverse. `encodeDirect_eq_encode` proves the direct encoder equivalent to
the checked logical specification. The full-domain validity, inverse,
injectivity, and range properties are formally proved.

The numbering is fixed as storage version 1, exposed as
`HandSnapshotKey37.storageVersion`. The version is metadata for the stored key
space; it is not embedded in each key value. Persist the version with the
dataset metadata, and do not change version 1's numbering. A numbering change
requires a new version and migration of all references. Regression tests pin
representative golden values for ordinary hands, red tiles, and fixed melds.

The required theorem and release checklist is documented in
[HandSnapshotKey37 proof obligations](docs/hand-snapshot-key37-proof-obligations.md)
(Japanese).

## Numbering (experimental)

The 34-kind part ranks standing counts lexicographically in `Tile.all` order
for their total and ranks sorted meld shape indices as combinations with
repetition. Segments are ordered by meld count 0 through 4, with 13-equivalent
before 14-equivalent for each count. A segment's value is its offset plus
`meldRank * standingCount + standingRank`. Shape indices are chi 0–62
(suit, sequence start, called offset), pon 63–164, daiminkan 165–266, kakan
267–368 (each by `Tile.index` and caller shimocha, toimen, kamicha), and
ankan 369–402 (`Tile.index`).

Melds are sorted by shape index, then by their red-mask (man=1, pin=2,
sou=4). For each suit, the red location digit is 0 for absent, 1 for
standing, or 2 through 5 for the corresponding zero-based sorted meld
position plus 2. The key is `base * 216 + man + 6 * pin + 36 * sou`.
`keyMax` is 4,418,217,390,040,200 (exclusive). The regression tests pin
representative numbers; they do not prove all valid inputs encode.

See the [glossary](docs/GLOSSARY.md) for identity and scope. The Lean
regression job builds `MahjongHandHash` and `MahjongHandHashTests`; a sibling
checkout of `mahjong-domain-core` is required.

## Encode benchmark

Build and run the 100-snapshot benchmark:

```sh
lake build hand-key-encode-benchmark
python3 benchmarks/benchmark_hand_key.py ../data/tenhou-2025-01.zip \
  --count 100 --repeat-matches 100
```

The script selects unique replay snapshots from up to 100 archive matches,
then runs each snapshot 100 times in the Lean executable. It reports mean,
median, and minimum nanoseconds per snapshot for both `encodeDirect` and
`encode`. This measures the encode call itself plus loop overhead, not
process startup or JSON/CLI transfer.
