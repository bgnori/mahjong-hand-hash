module

public import MahjongHandHash.HandKey
public meta import MahjongHandHash.HandKey

@[expose] public section

namespace MahjongDomain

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

theorem HandSnapshotKey37.keyMax_le_fixedKeyLimit :
    HandSnapshotKey37.keyMax ≤ fixedKeyLimit.toNat := by
  native_decide

theorem fixedMeld_ofIndex_all_indices_roundtrip :
    (List.range 403).all (fun index =>
      (FixedMeld.ofIndex index).map FixedMeld.index == some index) = true := by
  native_decide

theorem keyMax_is_expected_value :
    HandSnapshotKey37.keyMax = 4418217390040200 := by
  native_decide

end MahjongDomain
