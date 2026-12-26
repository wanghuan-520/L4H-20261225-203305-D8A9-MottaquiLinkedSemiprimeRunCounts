import Target
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Link

theorem square_iff (t : ℕ) : mkSemiprime (t ^ 2) ↔ t.Prime := by
  constructor
  · rintro ⟨p,q,hp,hq,he⟩
    have hp' := hp.dvd_of_dvd_pow (show p ∣ t^2 from he.symm ▸ dvd_mul_right p q)
    have hq' := hq.dvd_of_dvd_pow (show q ∣ t^2 from he.symm ▸ dvd_mul_left q p)
    have ht : 0 < t := by
      by_contra! hh
      have hz : t = 0 := by omega
      have := Nat.mul_pos hp.pos hq.pos
      simp only [hz, Nat.zero_pow (by decide : 0 < 2)] at he
      omega
    have hpt := Nat.le_of_dvd ht hp'
    have hqt := Nat.le_of_dvd ht hq'
    have hep : t = p := by
      by_contra h
      have hl : p*q < t*t := Nat.mul_lt_mul_of_lt_of_le (by omega) hqt ht
      rw [pow_two] at he
      omega
    exact hep.symm ▸ hp
  · intro ht
    exact ⟨t,t,ht,ht,pow_two t⟩

theorem quotient_iff {n p : ℕ} (hp : p.Prime) (hd : p ∣ n) :
    mkSemiprime n ↔ (n / p).Prime := by
  constructor
  · rintro ⟨a,b,ha,hb,rfl⟩
    rcases hp.dvd_mul.mp hd with h | h
    · have he := (Nat.prime_dvd_prime_iff_eq hp ha).mp h
      subst a
      rwa [Nat.mul_div_cancel_left b hp.pos]
    · have he := (Nat.prime_dvd_prime_iff_eq hp hb).mp h
      subst b
      rwa [Nat.mul_div_cancel _ hp.pos]
  · intro h
    exact ⟨p,n/p,hp,h,(Nat.mul_div_cancel' hd).symm⟩

theorem divisibility {t : ℕ} (ht : 5 < t) (hp : t.Prime) :
    2 ∣ t^2+1 ∧ 3 ∣ t^2+2 := by
  have h2 : ¬ 2 ∣ t := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h
    omega
  have h3 : ¬ 3 ∣ t := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h
    omega
  rw [Nat.dvd_iff_mod_eq_zero] at h2 h3
  constructor
  · rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, show t%2 = 1 by omega]
  · rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod]
    rcases (show t%3 = 1 ∨ t%3 = 2 by omega) with h|h <;> rw [h]

theorem run_iff {t : ℕ} (ht : 5 < t) :
    mkRun t ↔ t.Prime ∧ ((t^2+1)/2).Prime ∧ ((t^2+2)/3).Prime := by
  unfold mkRun
  rw [square_iff]
  refine and_congr_right fun hp => ?_
  obtain ⟨h2,h3⟩ := divisibility ht hp
  rw [quotient_iff Nat.prime_two h2, quotient_iff Nat.prime_three h3]

theorem square_mod_eq {t m r : ℕ} (h : t % m = r) :
    (t ^ 2) % m = (r ^ 2) % m := by
  rw [Nat.pow_mod, h]

theorem no_five_roots {t : ℕ} (h : 5 < t)
    (hp : t.Prime) (hq : ((t ^ 2 + 1) / 2).Prime) : t % 5 = 1 ∨ t % 5 = 4 := by
  have hm : t % 5 < 5 := Nat.mod_lt _ (by decide)
  have h0 : t % 5 ≠ 0 := by
    intro H
    have hh := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp).mp
      (Nat.dvd_of_mod_eq_zero H)
    omega
  have h2 := (divisibility h hp).1
  have hbad : t % 5 = 2 ∨ t % 5 = 3 → False := by
    intro hx
    have hs : (t ^ 2) % 5 = 4 := by
      rcases hx with hx|hx
      · rw [square_mod_eq hx]; decide
      · rw [square_mod_eq hx]; decide
    have hd : 5 ∣ t ^ 2 + 1 := by
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hs]
    have he : 2 * ((t ^ 2 + 1) / 2) = t ^ 2 + 1 := Nat.mul_div_cancel' h2
    rw [← he] at hd
    have hh := (Nat.Prime.dvd_mul (by decide : Nat.Prime 5)).mp hd
    have h5 : 5 ∣ (t ^ 2 + 1) / 2 := hh.resolve_left (by decide)
    have hv := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hq).mp h5
    have ht : 25 < t ^ 2 := by
      rw [pow_two]
      nlinarith
    omega
  have hn2 : t % 5 ≠ 2 := fun z => hbad (.inl z)
  have hn3 : t % 5 ≠ 3 := fun z => hbad (.inr z)
  omega

theorem no_nine_roots {t : ℕ} (h : 5 < t)
    (hp : t.Prime) (hq : ((t ^ 2 + 2) / 3).Prime) : t % 9 ≠ 4 ∧ t % 9 ≠ 5 := by
  have h3 := (divisibility h hp).2
  have hbad : t % 9 = 4 ∨ t % 9 = 5 → False := by
    intro hx
    have hs : (t ^ 2) % 9 = 7 := by
      rcases hx with hx|hx
      · rw [square_mod_eq hx]; decide
      · rw [square_mod_eq hx]; decide
    have he : 3 * ((t ^ 2 + 2) / 3) = t ^ 2 + 2 := Nat.mul_div_cancel' h3
    have hm : (t ^ 2 + 2) % 9 = 0 := by
      rw [Nat.add_mod, hs]
    have hco := Nat.dvd_of_mod_eq_zero hm
    rw [← he] at hco
    have hd : 3 ∣ (t ^ 2 + 2) / 3 := by
      obtain ⟨c,hc⟩ := hco
      exact ⟨c, by omega⟩
    have hv := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd
    have ht : 25 < t ^ 2 := by
      rw [pow_two]
      nlinarith
    omega
  exact ⟨fun a => hbad (.inl a), fun a => hbad (.inr a)⟩

theorem link_iff {r : ℕ} (hr : 5 < r) :
    mkLink r ↔ r.Prime ∧ ((r^2+1)/2).Prime ∧ ((r^2+2)/3).Prime ∧
      ((((r^2+2)/3)^2+1)/2).Prime ∧ ((((r^2+2)/3)^2+2)/3).Prime := by
  have hr2 : 25 < r^2 := by nlinarith
  have hs : 5 < (r^2+2)/3 := by omega
  constructor
  · rintro ⟨hp,h, s, he, hs'⟩
    have eq : s = (r^2+2)/3 := by omega
    subst s
    obtain ⟨_,h1,h2⟩ := (run_iff hr).mp h
    obtain ⟨_,h3,h4⟩ := (run_iff hs).mp hs'
    exact ⟨hp,h1,h2,h3,h4⟩
  · rintro ⟨hp,h1,h2,h3,h4⟩
    exact ⟨hp,(run_iff hr).mpr ⟨hp,h1,h2⟩,_,Nat.mul_div_cancel' (divisibility hr hp).2,
      (run_iff hs).mpr ⟨h2,h3,h4⟩⟩

theorem small {r : ℕ} (hr : r ≤ 5) : ¬ mkLink r := by
  rintro ⟨hp, h, _⟩
  have t : r = 2 ∨ r = 3 ∨ r = 5 := by
    have := hp.two_le
    have hh : ¬ Nat.Prime 4 := by decide
    by_cases e : r = 4
    · subst r; contradiction
    omega
  rcases t with rfl|rfl|rfl
  · have := (quotient_iff (by decide : Nat.Prime 5) (by decide : 5 ∣ 2^2+1)).mp h.2.1
    exact (by decide : ¬ Nat.Prime 1) this
  · have := (quotient_iff (by decide : Nat.Prime 11) (by decide : 11 ∣ 3^2+2)).mp h.2.2
    exact (by decide : ¬ Nat.Prime 1) this
  · have := (quotient_iff Nat.prime_three (by decide : 3 ∣ 5^2+2)).mp h.2.2
    exact (by decide : ¬ Nat.Prime 9) this

theorem residue {r : ℕ} (h : mkLink r) :
    r % 270 ∈ [1,29,61,71,79,91,101,109,161,169,179,191,199,209,241,269] := by
  have hr : 5 < r := by by_contra! he; exact small he h
  obtain ⟨hp,h1,h2,_,h4⟩ := (link_iff hr).mp h
  have hs : 5 < (r^2+2)/3 := by have : 25 < r^2 := by nlinarith
                                omega
  have h5 := no_five_roots hr hp h1
  have h9 := no_nine_roots hs h2 h4
  have hz : (r^2+2)/3 % 3 ≠ 0 := by
    intro hzero
    have hd := Nat.dvd_of_mod_eq_zero hzero
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h2).mp hd
    omega
  have hodd : r % 2 = 1 := by
    have hn : ¬ 2 ∣ r := fun d => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp d
      omega
    rw [Nat.dvd_iff_mod_eq_zero] at hn
    omega
  let v := r % 270
  have hv : v < 270 := Nat.mod_lt _ (by decide)
  have he : (r^2+2)/3 % 9 = (v^2+2)/3 % 9 := by
    have e : (r^2+2)%27 = (v^2+2)%27 := by
      rw [Nat.add_mod, Nat.add_mod (v^2), Nat.pow_mod, Nat.pow_mod v,
        show v%27 = r%27 from Nat.mod_mod_of_dvd _ (by decide)]
    omega
  have hzv : (v^2+2)/3 % 3 ≠ 0 := by omega
  rw [he] at h9
  have hh : v % 2 = 1 := by unfold v; rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 270)]; exact hodd
  have hf : v % 5 = 1 ∨ v % 5 = 4 := by unfold v; rw [Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 270)]; exact h5
  have ht : (v^2+2)%3 = 0 := by
    have he : (r^2+2)%3 = 0 := Nat.mod_eq_zero_of_dvd (divisibility hr hp).2
    rw [Nat.add_mod,Nat.pow_mod] at he ⊢
    rw [show v%3 = r%3 from Nat.mod_mod_of_dvd _ (by decide)]
    exact he
  have test : ∀ j : Fin 270, j.val % 2 = 1 → (j.val % 5 = 1 ∨ j.val % 5 = 4) →
      (j.val^2+2)%3 = 0 → (j.val^2+2)/3 % 3 ≠ 0 → (j.val^2+2)/3 % 9 ≠ 4 ∧ (j.val^2+2)/3 % 9 ≠ 5 →
      j.val ∈ [1,29,61,71,79,91,101,109,161,169,179,191,199,209,241,269] := by
    decide +kernel
  exact test ⟨v,hv⟩ hh hf ht hzv h9
end Link
#print axioms Link.residue
