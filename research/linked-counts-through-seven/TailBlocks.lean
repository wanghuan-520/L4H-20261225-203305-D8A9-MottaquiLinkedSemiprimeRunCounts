import Reject
import Fermat
namespace TailRange
open Linked

def extra : List ℕ := [8362231, 8652151, 8900821, 9336331, 9685639, 9692099]


def test (r tag : ℕ) : Bool :=
  if tag == 0 then decide (r ≤ 5 ∨ r ∈ extra)
  else if tag < 5 then fermatBroken r tag else broken r (tag%5) (tag/5)

def scan (r : ℕ) : List ℕ → Bool
  | [] => true
  | t::ts => test r t && scan (r+270) ts

theorem covers {r : ℕ} {ts : List ℕ} (h : scan r ts = true)
    (i : ℕ) (hi : i < ts.length) (hl : mkLink (r+270*i)) :
    r+270*i ∈ extra := by
  induction ts generalizing r i with
  | nil => simp at hi
  | cons t ts ih =>
    rw [scan, Bool.and_eq_true] at h
    have ht := h.1
    cases i with
    | zero =>
      simp only [Nat.mul_zero,Nat.add_zero] at hl ⊢
      unfold test at ht
      split at ht
      · exact (of_decide_eq_true ht).resolve_left (fun z => Link.small z hl)
      · split at ht
        · exact (fermatExclude ht hl).elim
        · exact (exclude ht hl).elim
    | succ i =>
      rw [show r + 270 * (i + 1) = r + 270 + 270*i by omega] at hl ⊢
      exact ih h.2 i (by simpa using hi) hl

def band (a b : ℕ) : Prop :=
  ∀ i : ℕ, a ≤ i → i < b → mkLink i → i ∈ extra

theorem combine {a b c : ℕ} (l : band a b) (r : band b c) : band a c := by
  intro i hi hj h
  by_cases w : i < b
  · exact l i hi w h
  · exact r i (by omega) hj h

end TailRange
