import Upper100000
import Printed
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

namespace Linked

theorem initial_three : ∀ r : ℕ, r < 100000 → (mkLink r ↔ r ∈ [4021,6829,9151]) := by
  intro r hr
  constructor
  · intro h
    have m := upper r (Nat.zero_le _) hr h
    have ok : mkPrinted.all (fun v => decide (v < 100000 → v ∈ [4021,6829,9151])) = true := by
      decide +kernel
    exact of_decide_eq_true ((List.all_eq_true.mp ok) r m) hr
  · intro m
    exact PrintedLucas.printed_link r (by simp only [List.mem_cons,List.not_mem_nil,or_false] at m
                                          rcases m with rfl|rfl|rfl <;> decide +kernel)

theorem count_from {k : ℕ} (h : 10000 ≤ 10^k) (h' : 10^k ≤ 100000) : mkCount k = 3 := by
  classical
  let S : Finset ℕ := {4021,6829,9151}
  have hm (r : ℕ) : r < 10^k ∧ mkLink r ↔ r ∈ S := by
    constructor
    · intro hr
      have m := (initial_three r (lt_of_lt_of_le hr.1 h')).mp hr.2
      simpa [S] using m
    · intro m
      have mem : r ∈ [4021,6829,9151] := by simpa [S] using m
      have hlt : r < 10^k := by simp at mem; omega
      exact ⟨hlt,(initial_three r (lt_of_lt_of_le hlt h')).mpr mem⟩
  unfold mkCount
  rw [Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl ℕ) hm), Nat.card_eq_fintype_card, Fintype.card_coe]
  decide +kernel

theorem first_counts : mkCount 4 = 3 ∧ mkCount 5 = 3 :=
  ⟨count_from (by decide) (by decide),count_from (by decide) (by decide)⟩

end Linked
#print axioms Linked.first_counts
