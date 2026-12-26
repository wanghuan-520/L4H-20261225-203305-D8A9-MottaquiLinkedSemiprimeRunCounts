import LucasBasic
import Link
import Mathlib.FieldTheory.Finite.Basic

namespace PrintedLucas

theorem fermat_two {n : ℕ} (hp : n.Prime) (h : 2 < n) :
    2 ^ (n - 1) % n = 1 := by
  have hc : Nat.Coprime 2 n := Nat.prime_two.coprime_iff_not_dvd.mpr (by
    intro hd
    have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd
    omega)
  have he := Nat.ModEq.pow_card_sub_one_eq_one hp hc
  exact Eq.trans he (Nat.mod_eq_of_lt (by omega : 1 < n))

theorem fermat96 {n : ℕ} (hp : n.Prime) (h : 2 < n) (hb : n < 2^96) :
    mpow 2 n 96 (n-1) = 1 := by
  have hlt : mpow 2 n 96 (n-1) < n := by
    rw [mpow]
    exact Nat.mod_lt _ (by omega)
  have he := congrArg ZMod.val (mpow_cast 2 n 96 (n-1) (by omega))
  rw [← Nat.cast_pow, ZMod.val_natCast, ZMod.val_natCast,
    Nat.mod_eq_of_lt hlt, fermat_two hp h] at he
  exact he

def fermatFails (n : ℕ) : Bool :=
  decide (2 < n ∧ n < 2^96 ∧ mpow 2 n 96 (n-1) ≠ 1)

theorem fermat_not_prime {n : ℕ} (h : fermatFails n = true) : ¬n.Prime := by
  obtain ⟨hn,hb,hbad⟩ := of_decide_eq_true h
  exact fun hp => hbad (fermat96 hp hn hb)

end PrintedLucas

namespace Linked

def fermatBroken (r i : ℕ) : Bool :=
  let s := (r^2+2)/3
  let n := match i with
    | 0 => r
    | 1 => (r^2+1)/2
    | 2 => s
    | 3 => (s^2+1)/2
    | _ => (s^2+2)/3
  PrintedLucas.fermatFails n

theorem fermatExclude {r i : ℕ} (h : fermatBroken r i = true) : ¬ mkLink r := by
  intro hl
  have hr : 5 < r := by by_contra! z; exact Link.small z hl
  obtain ⟨a,b,c,d,e⟩ := (Link.link_iff hr).mp hl
  unfold fermatBroken at h
  split at h
  · exact PrintedLucas.fermat_not_prime h a
  · exact PrintedLucas.fermat_not_prime h b
  · exact PrintedLucas.fermat_not_prime h c
  · exact PrintedLucas.fermat_not_prime h d
  · exact PrintedLucas.fermat_not_prime h e

end Linked

#print axioms Linked.fermatExclude
