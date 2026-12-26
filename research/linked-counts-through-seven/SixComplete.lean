import Combined
import Printed
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

namespace FirstMillion

theorem initial_seven : ∀ r : ℕ, r < 1000000 → (mkLink r ↔ r ∈ [4021, 6829, 9151, 104851, 376759, 474319, 659231]) := by
  intro r hr
  constructor
  · intro h
    have m := FullRange.upper r (Nat.zero_le _) (by omega) h
    have ok : mkPrinted.all (fun v => decide (v < 1000000 → v ∈ [4021, 6829, 9151, 104851, 376759, 474319, 659231])) = true := by
      decide +kernel
    exact of_decide_eq_true ((List.all_eq_true.mp ok) r m) hr
  · intro m
    exact PrintedLucas.printed_link r (by simp only [List.mem_cons,List.not_mem_nil,or_false] at m
                                          rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel)

theorem count_from {k : ℕ} (h : 1000000 ≤ 10^k) (h' : 10^k ≤ 1000000) : mkCount k = 7 := by
  classical
  let S : Finset ℕ := {4021,6829,9151,104851,376759,474319,659231}
  have hm (r : ℕ) : r < 10^k ∧ mkLink r ↔ r ∈ S := by
    constructor
    · intro hr
      have m := (initial_seven r (lt_of_lt_of_le hr.1 h')).mp hr.2
      simpa [S] using m
    · intro m
      have mem : r ∈ [4021, 6829, 9151, 104851, 376759, 474319, 659231] := by simpa [S] using m
      have hlt : r < 10^k := by simp at mem; omega
      exact ⟨hlt,(initial_seven r (lt_of_lt_of_le hlt h')).mpr mem⟩
  unfold mkCount
  rw [Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl ℕ) hm), Nat.card_eq_fintype_card, Fintype.card_coe]
  decide +kernel

theorem sixth : mkCount 6 = 7 := count_from (by decide) (by decide)

end FirstMillion
#print axioms FirstMillion.sixth
