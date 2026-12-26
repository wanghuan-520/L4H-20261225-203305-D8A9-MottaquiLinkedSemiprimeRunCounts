import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum

namespace PrintedLucas

def mpow (a n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, e =>
    let t := mpow a n k (e/2)
    (t ^ 2 * a ^ (e%2)) % n

theorem mpow_cast (a n k e : ℕ) (he : e < 2^k) :
    (mpow a n k e : ZMod n) = (a : ZMod n) ^ e := by
  induction k generalizing e with
  | zero =>
    have hz : e = 0 := by simpa using he
    simp [mpow,hz]
  | succ k ih =>
    have h : e / 2 < 2^k := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
      simpa only [pow_succ] using he
    rw [mpow, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, ih _ h, Nat.cast_pow,
      ← pow_mul, ← pow_add, show (e / 2)*2 + e%2 = e by omega]

theorem lucas {n a : ℕ} {fs : List ℕ} (hn : 1 < n)
    (hfs : fs.prod = n-1) (hp : ∀ q ∈ fs, Nat.Prime q)
    (hk : n < 2^96) (ha : mpow a n 96 (n-1) = 1)
    (hd : ∀ q ∈ fs, mpow a n 96 ((n-1)/q) ≠ 1) : n.Prime := by
  apply lucas_primality n (a : ZMod n)
  · rw [← mpow_cast a n 96 (n-1) (by omega),ha,Nat.cast_one]
  intro q hq hdiv
  have hm : q ∈ fs := by
    rw [← hfs] at hdiv
    clear hd hfs
    induction fs with
    | nil => exact False.elim (hq.not_dvd_one hdiv)
    | cons p ps ih =>
      rw [List.prod_cons] at hdiv
      rcases hq.dvd_mul.mp hdiv with h|h
      · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq
          (hp p (by simp))).mp h))
      · exact List.mem_cons.mpr (.inr (ih (fun t ht => hp t (List.mem_cons.mpr (.inr ht))) h))
  have hlt : (n-1) / q < 2^96 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  rw [← mpow_cast a n 96 _ hlt]
  intro eq
  apply hd q hm
  have hv := congrArg ZMod.val eq
  rw [ZMod.val_natCast, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hn] at hv
  have hm' : mpow a n 96 ((n-1)/q) < n := by
    rw [mpow]
    exact Nat.mod_lt _ (by omega)
  rwa [Nat.mod_eq_of_lt hm'] at hv

end PrintedLucas
