import Combined
import TailAll
import Printed
import ExtraLinks
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

namespace LinkedCounts
open PrintedLucas

theorem complete_prefix {r : ℕ} (h : r ≤ 7685729) : mkLink r ↔ r ∈ mkPrinted :=
  ⟨FullRange.upper r (Nat.zero_le _) (by omega), printed_link r⟩

theorem exact_seven {r : ℕ} (hr : r < 10^7) : mkLink r ↔ r ∈ mkPrinted ++ extraValues := by
  constructor
  · intro h
    by_cases hb : r ≤ 7685729
    · exact List.mem_append_left _ ((complete_prefix hb).mp h)
    · have h' := TailRange.upper r (by omega) hr h
      exact List.mem_append_right _ h'
  · intro h
    rcases List.mem_append.mp h with h|h
    · exact printed_link _ h
    · exact extra_link _ h

theorem count_seven : mkCount 7 = 36 := by
  classical
  let L := mkPrinted ++ extraValues
  let S := L.toFinset
  have hlarge : L.all (fun n => decide (n < 10^7)) = true := by decide +kernel
  have hm (r : ℕ) : r < 10^7 ∧ mkLink r ↔ r ∈ S := by
    constructor
    · intro h
      exact List.mem_toFinset.mpr ((exact_seven h.1).mp h.2)
    · intro h
      have m : r ∈ L := List.mem_toFinset.mp h
      have k : r < 10^7 := of_decide_eq_true ((List.all_eq_true.mp hlarge) r m)
      exact ⟨k,(exact_seven k).mpr m⟩
  unfold mkCount
  rw [Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl ℕ) hm), Nat.card_eq_fintype_card, Fintype.card_coe]
  decide +kernel

end LinkedCounts
#print axioms LinkedCounts.complete_prefix
#print axioms LinkedCounts.count_seven
