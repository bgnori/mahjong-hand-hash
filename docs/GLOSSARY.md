# Mahjong Hand Hash Glossary / 牌姿キー用語集

Shared tile and hand terminology is defined by the
[Mahjong Domain Core glossary](https://github.com/bgnori/mahjong-domain-core/blob/main/docs/GLOSSARY.md).

| Name / 名称 | Definition / 定義 |
|---|---|
| `HandSnapshotKey37` | A reversible key for a shared `HandSnapshot`, retaining red tiles and fixed-meld details, but ignoring meld order. / 赤牌と固定面子の詳細を保持し、面子の順序を区別しない共有牌姿の復元可能なキー。 |

The key is not a game-tree node identifier. `TileCountsKey` and
`MeldAwareHandKey` were abandoned and their numbers are not compatible.
The experimental encoding and validation status are described in the
[README](../README.md).
