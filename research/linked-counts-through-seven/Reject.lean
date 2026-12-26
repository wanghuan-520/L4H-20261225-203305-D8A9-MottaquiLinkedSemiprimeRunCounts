import Link
namespace Linked
def broken (r : ℕ) (i : ℕ) (d : ℕ) : Bool :=
  let a := (r^2+1)/2
  let s := (r^2+2)/3
  let m := match i with
    | 0 => r
    | 1 => a
    | 2 => s
    | 3 => (s^2+1)/2
    | _ => (s^2+2)/3
  decide (1 < d ∧ d < m ∧ m % d = 0)

theorem exclude {r i d : ℕ} (h : broken r i d = true) : ¬ mkLink r := by
  intro hlink
  have hr : 5 < r := by by_contra! z;exact Link.small z hlink
  obtain ⟨a,b,c,e,f⟩ := (Link.link_iff hr).mp hlink
  have elim {v : ℕ} (hv : Nat.Prime v) (bad : decide (1 < d ∧ d < v ∧ v % d = 0) = true) : False := by
    obtain ⟨hd,hl,hz⟩ := of_decide_eq_true bad
    rcases (Nat.dvd_prime hv).mp (Nat.dvd_of_mod_eq_zero hz) with h1|h1 <;> omega
  unfold broken at h
  split at h
  · exact elim a h
  · exact elim b h
  · exact elim c h
  · exact elim e h
  · exact elim f h

def tags : List ℕ := [1,29,61,71,79,91,101,109,161,169,179,191,199,209,241,269]

def exclusions (j : ℕ) (data : List (ℕ × ℕ)) : Bool :=
  match data with
  | [] => true
  | (i,d) :: t =>
    let r := j + tags[j % 16]! - j % 16
    (broken r i d || decide (r ∈ mkPrinted)) && exclusions (j + 1) t

end Linked
