import LucasBasic

namespace PrintedLucas

private theorem empty : ∀ q ∈ ([] : List ℕ), Nat.Prime q := by simp

private theorem extend {q : ℕ} {fs : List ℕ} (h : q.Prime)
    (hs : ∀ z ∈ fs, Nat.Prime z) : ∀ z ∈ q :: fs, Nat.Prime z := by
  intro z hz
  rcases List.mem_cons.mp hz with rfl | hm
  · exact h
  · exact hs _ hm

theorem p2 : Nat.Prime 2 := Nat.prime_two
theorem p3 : Nat.Prime 3 :=
  lucas (a := 2) (fs := [2]) (by decide) (by decide) (extend p2 empty)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p5 : Nat.Prime 5 :=
  lucas (a := 2) (fs := [2, 2]) (by decide) (by decide) (extend p2 (extend p2 empty))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p7 : Nat.Prime 7 :=
  lucas (a := 3) (fs := [2, 3]) (by decide) (by decide) (extend p2 (extend p3 empty))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p11 : Nat.Prime 11 :=
  lucas (a := 2) (fs := [2, 5]) (by decide) (by decide) (extend p2 (extend p5 empty))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p13 : Nat.Prime 13 :=
  lucas (a := 2) (fs := [2, 2, 3]) (by decide) (by decide) (extend p2 (extend p2 (extend p3 empty)))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p17 : Nat.Prime 17 :=
  lucas (a := 3) (fs := [2, 2, 2, 2]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 empty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p19 : Nat.Prime 19 :=
  lucas (a := 2) (fs := [2, 3, 3]) (by decide) (by decide) (extend p2 (extend p3 (extend p3 empty)))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p23 : Nat.Prime 23 :=
  lucas (a := 5) (fs := [2, 11]) (by decide) (by decide) (extend p2 (extend p11 empty))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p29 : Nat.Prime 29 :=
  lucas (a := 2) (fs := [2, 2, 7]) (by decide) (by decide) (extend p2 (extend p2 (extend p7 empty)))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p31 : Nat.Prime 31 :=
  lucas (a := 3) (fs := [2, 3, 5]) (by decide) (by decide) (extend p2 (extend p3 (extend p5 empty)))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p37 : Nat.Prime 37 :=
  lucas (a := 2) (fs := [2, 2, 3, 3]) (by decide) (by decide) (extend p2 (extend p2 (extend p3 (extend p3 empty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p41 : Nat.Prime 41 :=
  lucas (a := 6) (fs := [2, 2, 2, 5]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p5 empty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p43 : Nat.Prime 43 :=
  lucas (a := 3) (fs := [2, 3, 7]) (by decide) (by decide) (extend p2 (extend p3 (extend p7 empty)))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p47 : Nat.Prime 47 :=
  lucas (a := 5) (fs := [2, 23]) (by decide) (by decide) (extend p2 (extend p23 empty))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p53 : Nat.Prime 53 :=
  lucas (a := 2) (fs := [2, 2, 13]) (by decide) (by decide) (extend p2 (extend p2 (extend p13 empty)))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p59 : Nat.Prime 59 :=
  lucas (a := 2) (fs := [2, 29]) (by decide) (by decide) (extend p2 (extend p29 empty))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p61 : Nat.Prime 61 :=
  lucas (a := 2) (fs := [2, 2, 3, 5]) (by decide) (by decide) (extend p2 (extend p2 (extend p3 (extend p5 empty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p67 : Nat.Prime 67 :=
  lucas (a := 2) (fs := [2, 3, 11]) (by decide) (by decide) (extend p2 (extend p3 (extend p11 empty)))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p71 : Nat.Prime 71 :=
  lucas (a := 7) (fs := [2, 5, 7]) (by decide) (by decide) (extend p2 (extend p5 (extend p7 empty)))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p73 : Nat.Prime 73 :=
  lucas (a := 5) (fs := [2, 2, 2, 3, 3]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p3 (extend p3 empty)))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p79 : Nat.Prime 79 :=
  lucas (a := 3) (fs := [2, 3, 13]) (by decide) (by decide) (extend p2 (extend p3 (extend p13 empty)))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p83 : Nat.Prime 83 :=
  lucas (a := 2) (fs := [2, 41]) (by decide) (by decide) (extend p2 (extend p41 empty))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p89 : Nat.Prime 89 :=
  lucas (a := 3) (fs := [2, 2, 2, 11]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p11 empty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p97 : Nat.Prime 97 :=
  lucas (a := 5) (fs := [2, 2, 2, 2, 2, 3]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p3 empty))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p101 : Nat.Prime 101 :=
  lucas (a := 2) (fs := [2, 2, 5, 5]) (by decide) (by decide) (extend p2 (extend p2 (extend p5 (extend p5 empty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p103 : Nat.Prime 103 :=
  lucas (a := 5) (fs := [2, 3, 17]) (by decide) (by decide) (extend p2 (extend p3 (extend p17 empty)))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p107 : Nat.Prime 107 :=
  lucas (a := 2) (fs := [2, 53]) (by decide) (by decide) (extend p2 (extend p53 empty))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p109 : Nat.Prime 109 :=
  lucas (a := 6) (fs := [2, 2, 3, 3, 3]) (by decide) (by decide) (extend p2 (extend p2 (extend p3 (extend p3 (extend p3 empty)))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p113 : Nat.Prime 113 :=
  lucas (a := 3) (fs := [2, 2, 2, 2, 7]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p7 empty)))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p127 : Nat.Prime 127 :=
  lucas (a := 3) (fs := [2, 3, 3, 7]) (by decide) (by decide) (extend p2 (extend p3 (extend p3 (extend p7 empty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p131 : Nat.Prime 131 :=
  lucas (a := 2) (fs := [2, 5, 13]) (by decide) (by decide) (extend p2 (extend p5 (extend p13 empty)))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p137 : Nat.Prime 137 :=
  lucas (a := 3) (fs := [2, 2, 2, 17]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p17 empty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p139 : Nat.Prime 139 :=
  lucas (a := 2) (fs := [2, 3, 23]) (by decide) (by decide) (extend p2 (extend p3 (extend p23 empty)))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p149 : Nat.Prime 149 :=
  lucas (a := 2) (fs := [2, 2, 37]) (by decide) (by decide) (extend p2 (extend p2 (extend p37 empty)))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p151 : Nat.Prime 151 :=
  lucas (a := 6) (fs := [2, 3, 5, 5]) (by decide) (by decide) (extend p2 (extend p3 (extend p5 (extend p5 empty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p157 : Nat.Prime 157 :=
  lucas (a := 5) (fs := [2, 2, 3, 13]) (by decide) (by decide) (extend p2 (extend p2 (extend p3 (extend p13 empty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p163 : Nat.Prime 163 :=
  lucas (a := 2) (fs := [2, 3, 3, 3, 3]) (by decide) (by decide) (extend p2 (extend p3 (extend p3 (extend p3 (extend p3 empty)))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p167 : Nat.Prime 167 :=
  lucas (a := 5) (fs := [2, 83]) (by decide) (by decide) (extend p2 (extend p83 empty))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p173 : Nat.Prime 173 :=
  lucas (a := 2) (fs := [2, 2, 43]) (by decide) (by decide) (extend p2 (extend p2 (extend p43 empty)))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p179 : Nat.Prime 179 :=
  lucas (a := 2) (fs := [2, 89]) (by decide) (by decide) (extend p2 (extend p89 empty))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p181 : Nat.Prime 181 :=
  lucas (a := 2) (fs := [2, 2, 3, 3, 5]) (by decide) (by decide) (extend p2 (extend p2 (extend p3 (extend p3 (extend p5 empty)))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p191 : Nat.Prime 191 :=
  lucas (a := 19) (fs := [2, 5, 19]) (by decide) (by decide) (extend p2 (extend p5 (extend p19 empty)))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p197 : Nat.Prime 197 :=
  lucas (a := 2) (fs := [2, 2, 7, 7]) (by decide) (by decide) (extend p2 (extend p2 (extend p7 (extend p7 empty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p199 : Nat.Prime 199 :=
  lucas (a := 3) (fs := [2, 3, 3, 11]) (by decide) (by decide) (extend p2 (extend p3 (extend p3 (extend p11 empty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p211 : Nat.Prime 211 :=
  lucas (a := 2) (fs := [2, 3, 5, 7]) (by decide) (by decide) (extend p2 (extend p3 (extend p5 (extend p7 empty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p223 : Nat.Prime 223 :=
  lucas (a := 3) (fs := [2, 3, 37]) (by decide) (by decide) (extend p2 (extend p3 (extend p37 empty)))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p233 : Nat.Prime 233 :=
  lucas (a := 3) (fs := [2, 2, 2, 29]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p29 empty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p251 : Nat.Prime 251 :=
  lucas (a := 6) (fs := [2, 5, 5, 5]) (by decide) (by decide) (extend p2 (extend p5 (extend p5 (extend p5 empty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p257 : Nat.Prime 257 :=
  lucas (a := 3) (fs := [2, 2, 2, 2, 2, 2, 2, 2]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 empty))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p263 : Nat.Prime 263 :=
  lucas (a := 5) (fs := [2, 131]) (by decide) (by decide) (extend p2 (extend p131 empty))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p269 : Nat.Prime 269 :=
  lucas (a := 2) (fs := [2, 2, 67]) (by decide) (by decide) (extend p2 (extend p2 (extend p67 empty)))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p277 : Nat.Prime 277 :=
  lucas (a := 5) (fs := [2, 2, 3, 23]) (by decide) (by decide) (extend p2 (extend p2 (extend p3 (extend p23 empty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p281 : Nat.Prime 281 :=
  lucas (a := 3) (fs := [2, 2, 2, 5, 7]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p5 (extend p7 empty)))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p283 : Nat.Prime 283 :=
  lucas (a := 3) (fs := [2, 3, 47]) (by decide) (by decide) (extend p2 (extend p3 (extend p47 empty)))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p293 : Nat.Prime 293 :=
  lucas (a := 2) (fs := [2, 2, 73]) (by decide) (by decide) (extend p2 (extend p2 (extend p73 empty)))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p307 : Nat.Prime 307 :=
  lucas (a := 5) (fs := [2, 3, 3, 17]) (by decide) (by decide) (extend p2 (extend p3 (extend p3 (extend p17 empty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p311 : Nat.Prime 311 :=
  lucas (a := 17) (fs := [2, 5, 31]) (by decide) (by decide) (extend p2 (extend p5 (extend p31 empty)))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p317 : Nat.Prime 317 :=
  lucas (a := 2) (fs := [2, 2, 79]) (by decide) (by decide) (extend p2 (extend p2 (extend p79 empty)))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p337 : Nat.Prime 337 :=
  lucas (a := 10) (fs := [2, 2, 2, 2, 3, 7]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p3 (extend p7 empty))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p347 : Nat.Prime 347 :=
  lucas (a := 2) (fs := [2, 173]) (by decide) (by decide) (extend p2 (extend p173 empty))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p349 : Nat.Prime 349 :=
  lucas (a := 2) (fs := [2, 2, 3, 29]) (by decide) (by decide) (extend p2 (extend p2 (extend p3 (extend p29 empty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p359 : Nat.Prime 359 :=
  lucas (a := 7) (fs := [2, 179]) (by decide) (by decide) (extend p2 (extend p179 empty))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p367 : Nat.Prime 367 :=
  lucas (a := 6) (fs := [2, 3, 61]) (by decide) (by decide) (extend p2 (extend p3 (extend p61 empty)))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p379 : Nat.Prime 379 :=
  lucas (a := 2) (fs := [2, 3, 3, 3, 7]) (by decide) (by decide) (extend p2 (extend p3 (extend p3 (extend p3 (extend p7 empty)))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p389 : Nat.Prime 389 :=
  lucas (a := 2) (fs := [2, 2, 97]) (by decide) (by decide) (extend p2 (extend p2 (extend p97 empty)))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p397 : Nat.Prime 397 :=
  lucas (a := 5) (fs := [2, 2, 3, 3, 11]) (by decide) (by decide) (extend p2 (extend p2 (extend p3 (extend p3 (extend p11 empty)))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p401 : Nat.Prime 401 :=
  lucas (a := 3) (fs := [2, 2, 2, 2, 5, 5]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p5 (extend p5 empty))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p433 : Nat.Prime 433 :=
  lucas (a := 5) (fs := [2, 2, 2, 2, 3, 3, 3]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p3 (extend p3 (extend p3 empty)))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p443 : Nat.Prime 443 :=
  lucas (a := 2) (fs := [2, 13, 17]) (by decide) (by decide) (extend p2 (extend p13 (extend p17 empty)))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p449 : Nat.Prime 449 :=
  lucas (a := 3) (fs := [2, 2, 2, 2, 2, 2, 7]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p7 empty)))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p461 : Nat.Prime 461 :=
  lucas (a := 2) (fs := [2, 2, 5, 23]) (by decide) (by decide) (extend p2 (extend p2 (extend p5 (extend p23 empty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p463 : Nat.Prime 463 :=
  lucas (a := 3) (fs := [2, 3, 7, 11]) (by decide) (by decide) (extend p2 (extend p3 (extend p7 (extend p11 empty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p487 : Nat.Prime 487 :=
  lucas (a := 3) (fs := [2, 3, 3, 3, 3, 3]) (by decide) (by decide) (extend p2 (extend p3 (extend p3 (extend p3 (extend p3 (extend p3 empty))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p491 : Nat.Prime 491 :=
  lucas (a := 2) (fs := [2, 5, 7, 7]) (by decide) (by decide) (extend p2 (extend p5 (extend p7 (extend p7 empty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p557 : Nat.Prime 557 :=
  lucas (a := 2) (fs := [2, 2, 139]) (by decide) (by decide) (extend p2 (extend p2 (extend p139 empty)))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p569 : Nat.Prime 569 :=
  lucas (a := 3) (fs := [2, 2, 2, 71]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p71 empty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p571 : Nat.Prime 571 :=
  lucas (a := 3) (fs := [2, 3, 5, 19]) (by decide) (by decide) (extend p2 (extend p3 (extend p5 (extend p19 empty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p577 : Nat.Prime 577 :=
  lucas (a := 5) (fs := [2, 2, 2, 2, 2, 2, 3, 3]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p3 (extend p3 empty))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p593 : Nat.Prime 593 :=
  lucas (a := 3) (fs := [2, 2, 2, 2, 37]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p37 empty)))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p599 : Nat.Prime 599 :=
  lucas (a := 7) (fs := [2, 13, 23]) (by decide) (by decide) (extend p2 (extend p13 (extend p23 empty)))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p613 : Nat.Prime 613 :=
  lucas (a := 2) (fs := [2, 2, 3, 3, 17]) (by decide) (by decide) (extend p2 (extend p2 (extend p3 (extend p3 (extend p17 empty)))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p647 : Nat.Prime 647 :=
  lucas (a := 5) (fs := [2, 17, 19]) (by decide) (by decide) (extend p2 (extend p17 (extend p19 empty)))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p653 : Nat.Prime 653 :=
  lucas (a := 2) (fs := [2, 2, 163]) (by decide) (by decide) (extend p2 (extend p2 (extend p163 empty)))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p661 : Nat.Prime 661 :=
  lucas (a := 2) (fs := [2, 2, 3, 5, 11]) (by decide) (by decide) (extend p2 (extend p2 (extend p3 (extend p5 (extend p11 empty)))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p683 : Nat.Prime 683 :=
  lucas (a := 5) (fs := [2, 11, 31]) (by decide) (by decide) (extend p2 (extend p11 (extend p31 empty)))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p719 : Nat.Prime 719 :=
  lucas (a := 11) (fs := [2, 359]) (by decide) (by decide) (extend p2 (extend p359 empty))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p727 : Nat.Prime 727 :=
  lucas (a := 5) (fs := [2, 3, 11, 11]) (by decide) (by decide) (extend p2 (extend p3 (extend p11 (extend p11 empty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p739 : Nat.Prime 739 :=
  lucas (a := 3) (fs := [2, 3, 3, 41]) (by decide) (by decide) (extend p2 (extend p3 (extend p3 (extend p41 empty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p743 : Nat.Prime 743 :=
  lucas (a := 5) (fs := [2, 7, 53]) (by decide) (by decide) (extend p2 (extend p7 (extend p53 empty)))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p761 : Nat.Prime 761 :=
  lucas (a := 6) (fs := [2, 2, 2, 5, 19]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p5 (extend p19 empty)))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p769 : Nat.Prime 769 :=
  lucas (a := 11) (fs := [2, 2, 2, 2, 2, 2, 2, 2, 3]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p3 empty)))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p821 : Nat.Prime 821 :=
  lucas (a := 2) (fs := [2, 2, 5, 41]) (by decide) (by decide) (extend p2 (extend p2 (extend p5 (extend p41 empty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p827 : Nat.Prime 827 :=
  lucas (a := 2) (fs := [2, 7, 59]) (by decide) (by decide) (extend p2 (extend p7 (extend p59 empty)))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p947 : Nat.Prime 947 :=
  lucas (a := 2) (fs := [2, 11, 43]) (by decide) (by decide) (extend p2 (extend p11 (extend p43 empty)))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p1013 : Nat.Prime 1013 :=
  lucas (a := 3) (fs := [2, 2, 11, 23]) (by decide) (by decide) (extend p2 (extend p2 (extend p11 (extend p23 empty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p1063 : Nat.Prime 1063 :=
  lucas (a := 3) (fs := [2, 3, 3, 59]) (by decide) (by decide) (extend p2 (extend p3 (extend p3 (extend p59 empty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p1117 : Nat.Prime 1117 :=
  lucas (a := 2) (fs := [2, 2, 3, 3, 31]) (by decide) (by decide) (extend p2 (extend p2 (extend p3 (extend p3 (extend p31 empty)))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p1187 : Nat.Prime 1187 :=
  lucas (a := 2) (fs := [2, 593]) (by decide) (by decide) (extend p2 (extend p593 empty))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p1409 : Nat.Prime 1409 :=
  lucas (a := 3) (fs := [2, 2, 2, 2, 2, 2, 2, 11]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p11 empty))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p1423 : Nat.Prime 1423 :=
  lucas (a := 3) (fs := [2, 3, 3, 79]) (by decide) (by decide) (extend p2 (extend p3 (extend p3 (extend p79 empty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p1439 : Nat.Prime 1439 :=
  lucas (a := 7) (fs := [2, 719]) (by decide) (by decide) (extend p2 (extend p719 empty))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p1523 : Nat.Prime 1523 :=
  lucas (a := 2) (fs := [2, 761]) (by decide) (by decide) (extend p2 (extend p761 empty))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p1559 : Nat.Prime 1559 :=
  lucas (a := 19) (fs := [2, 19, 41]) (by decide) (by decide) (extend p2 (extend p19 (extend p41 empty)))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p1583 : Nat.Prime 1583 :=
  lucas (a := 5) (fs := [2, 7, 113]) (by decide) (by decide) (extend p2 (extend p7 (extend p113 empty)))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p1709 : Nat.Prime 1709 :=
  lucas (a := 3) (fs := [2, 2, 7, 61]) (by decide) (by decide) (extend p2 (extend p2 (extend p7 (extend p61 empty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p1721 : Nat.Prime 1721 :=
  lucas (a := 3) (fs := [2, 2, 2, 5, 43]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p5 (extend p43 empty)))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p1811 : Nat.Prime 1811 :=
  lucas (a := 6) (fs := [2, 5, 181]) (by decide) (by decide) (extend p2 (extend p5 (extend p181 empty)))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p1933 : Nat.Prime 1933 :=
  lucas (a := 5) (fs := [2, 2, 3, 7, 23]) (by decide) (by decide) (extend p2 (extend p2 (extend p3 (extend p7 (extend p23 empty)))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p2011 : Nat.Prime 2011 :=
  lucas (a := 3) (fs := [2, 3, 5, 67]) (by decide) (by decide) (extend p2 (extend p3 (extend p5 (extend p67 empty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p2027 : Nat.Prime 2027 :=
  lucas (a := 2) (fs := [2, 1013]) (by decide) (by decide) (extend p2 (extend p1013 empty))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p2069 : Nat.Prime 2069 :=
  lucas (a := 2) (fs := [2, 2, 11, 47]) (by decide) (by decide) (extend p2 (extend p2 (extend p11 (extend p47 empty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p2203 : Nat.Prime 2203 :=
  lucas (a := 5) (fs := [2, 3, 367]) (by decide) (by decide) (extend p2 (extend p3 (extend p367 empty)))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p2243 : Nat.Prime 2243 :=
  lucas (a := 2) (fs := [2, 19, 59]) (by decide) (by decide) (extend p2 (extend p19 (extend p59 empty)))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p2251 : Nat.Prime 2251 :=
  lucas (a := 7) (fs := [2, 3, 3, 5, 5, 5]) (by decide) (by decide) (extend p2 (extend p3 (extend p3 (extend p5 (extend p5 (extend p5 empty))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p2267 : Nat.Prime 2267 :=
  lucas (a := 2) (fs := [2, 11, 103]) (by decide) (by decide) (extend p2 (extend p11 (extend p103 empty)))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p2287 : Nat.Prime 2287 :=
  lucas (a := 19) (fs := [2, 3, 3, 127]) (by decide) (by decide) (extend p2 (extend p3 (extend p3 (extend p127 empty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p2339 : Nat.Prime 2339 :=
  lucas (a := 2) (fs := [2, 7, 167]) (by decide) (by decide) (extend p2 (extend p7 (extend p167 empty)))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p2381 : Nat.Prime 2381 :=
  lucas (a := 3) (fs := [2, 2, 5, 7, 17]) (by decide) (by decide) (extend p2 (extend p2 (extend p5 (extend p7 (extend p17 empty)))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p2383 : Nat.Prime 2383 :=
  lucas (a := 5) (fs := [2, 3, 397]) (by decide) (by decide) (extend p2 (extend p3 (extend p397 empty)))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p2521 : Nat.Prime 2521 :=
  lucas (a := 17) (fs := [2, 2, 2, 3, 3, 5, 7]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p3 (extend p3 (extend p5 (extend p7 empty)))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p2909 : Nat.Prime 2909 :=
  lucas (a := 2) (fs := [2, 2, 727]) (by decide) (by decide) (extend p2 (extend p2 (extend p727 empty)))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p3119 : Nat.Prime 3119 :=
  lucas (a := 7) (fs := [2, 1559]) (by decide) (by decide) (extend p2 (extend p1559 empty))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p3469 : Nat.Prime 3469 :=
  lucas (a := 2) (fs := [2, 2, 3, 17, 17]) (by decide) (by decide) (extend p2 (extend p2 (extend p3 (extend p17 (extend p17 empty)))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p3623 : Nat.Prime 3623 :=
  lucas (a := 5) (fs := [2, 1811]) (by decide) (by decide) (extend p2 (extend p1811 empty))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p3673 : Nat.Prime 3673 :=
  lucas (a := 5) (fs := [2, 2, 2, 3, 3, 3, 17]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p3 (extend p3 (extend p3 (extend p17 empty)))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p3821 : Nat.Prime 3821 :=
  lucas (a := 3) (fs := [2, 2, 5, 191]) (by decide) (by decide) (extend p2 (extend p2 (extend p5 (extend p191 empty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p3923 : Nat.Prime 3923 :=
  lucas (a := 2) (fs := [2, 37, 53]) (by decide) (by decide) (extend p2 (extend p37 (extend p53 empty)))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p4021 : Nat.Prime 4021 :=
  lucas (a := 2) (fs := [2, 2, 3, 5, 67]) (by decide) (by decide) (extend p2 (extend p2 (extend p3 (extend p5 (extend p67 empty)))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p4651 : Nat.Prime 4651 :=
  lucas (a := 3) (fs := [2, 3, 5, 5, 31]) (by decide) (by decide) (extend p2 (extend p3 (extend p5 (extend p5 (extend p31 empty)))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p4751 : Nat.Prime 4751 :=
  lucas (a := 19) (fs := [2, 5, 5, 5, 19]) (by decide) (by decide) (extend p2 (extend p5 (extend p5 (extend p5 (extend p19 empty)))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p5059 : Nat.Prime 5059 :=
  lucas (a := 2) (fs := [2, 3, 3, 281]) (by decide) (by decide) (extend p2 (extend p3 (extend p3 (extend p281 empty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p5167 : Nat.Prime 5167 :=
  lucas (a := 6) (fs := [2, 3, 3, 7, 41]) (by decide) (by decide) (extend p2 (extend p3 (extend p3 (extend p7 (extend p41 empty)))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p5521 : Nat.Prime 5521 :=
  lucas (a := 11) (fs := [2, 2, 2, 2, 3, 5, 23]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p3 (extend p5 (extend p23 empty)))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p5683 : Nat.Prime 5683 :=
  lucas (a := 2) (fs := [2, 3, 947]) (by decide) (by decide) (extend p2 (extend p3 (extend p947 empty)))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p5849 : Nat.Prime 5849 :=
  lucas (a := 3) (fs := [2, 2, 2, 17, 43]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p17 (extend p43 empty)))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p6067 : Nat.Prime 6067 :=
  lucas (a := 2) (fs := [2, 3, 3, 337]) (by decide) (by decide) (extend p2 (extend p3 (extend p3 (extend p337 empty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p6569 : Nat.Prime 6569 :=
  lucas (a := 3) (fs := [2, 2, 2, 821]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p821 empty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p6823 : Nat.Prime 6823 :=
  lucas (a := 3) (fs := [2, 3, 3, 379]) (by decide) (by decide) (extend p2 (extend p3 (extend p3 (extend p379 empty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p6829 : Nat.Prime 6829 :=
  lucas (a := 2) (fs := [2, 2, 3, 569]) (by decide) (by decide) (extend p2 (extend p2 (extend p3 (extend p569 empty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p6977 : Nat.Prime 6977 :=
  lucas (a := 3) (fs := [2, 2, 2, 2, 2, 2, 109]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p109 empty)))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p7643 : Nat.Prime 7643 :=
  lucas (a := 2) (fs := [2, 3821]) (by decide) (by decide) (extend p2 (extend p3821 empty))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p7723 : Nat.Prime 7723 :=
  lucas (a := 3) (fs := [2, 3, 3, 3, 11, 13]) (by decide) (by decide) (extend p2 (extend p3 (extend p3 (extend p3 (extend p11 (extend p13 empty))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p8863 : Nat.Prime 8863 :=
  lucas (a := 3) (fs := [2, 3, 7, 211]) (by decide) (by decide) (extend p2 (extend p3 (extend p7 (extend p211 empty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p9151 : Nat.Prime 9151 :=
  lucas (a := 3) (fs := [2, 3, 5, 5, 61]) (by decide) (by decide) (extend p2 (extend p3 (extend p5 (extend p5 (extend p61 empty)))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p9349 : Nat.Prime 9349 :=
  lucas (a := 2) (fs := [2, 2, 3, 19, 41]) (by decide) (by decide) (extend p2 (extend p2 (extend p3 (extend p19 (extend p41 empty)))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p9419 : Nat.Prime 9419 :=
  lucas (a := 2) (fs := [2, 17, 277]) (by decide) (by decide) (extend p2 (extend p17 (extend p277 empty)))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p9923 : Nat.Prime 9923 :=
  lucas (a := 2) (fs := [2, 11, 11, 41]) (by decide) (by decide) (extend p2 (extend p11 (extend p11 (extend p41 empty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p11117 : Nat.Prime 11117 :=
  lucas (a := 3) (fs := [2, 2, 7, 397]) (by decide) (by decide) (extend p2 (extend p2 (extend p7 (extend p397 empty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p11171 : Nat.Prime 11171 :=
  lucas (a := 2) (fs := [2, 5, 1117]) (by decide) (by decide) (extend p2 (extend p5 (extend p1117 empty)))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p11311 : Nat.Prime 11311 :=
  lucas (a := 3) (fs := [2, 3, 5, 13, 29]) (by decide) (by decide) (extend p2 (extend p3 (extend p5 (extend p13 (extend p29 empty)))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p11699 : Nat.Prime 11699 :=
  lucas (a := 2) (fs := [2, 5849]) (by decide) (by decide) (extend p2 (extend p5849 empty))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p12641 : Nat.Prime 12641 :=
  lucas (a := 3) (fs := [2, 2, 2, 2, 2, 5, 79]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p5 (extend p79 empty)))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p12743 : Nat.Prime 12743 :=
  lucas (a := 5) (fs := [2, 23, 277]) (by decide) (by decide) (extend p2 (extend p23 (extend p277 empty)))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p16339 : Nat.Prime 16339 :=
  lucas (a := 2) (fs := [2, 3, 7, 389]) (by decide) (by decide) (extend p2 (extend p3 (extend p7 (extend p389 empty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p18217 : Nat.Prime 18217 :=
  lucas (a := 7) (fs := [2, 2, 2, 3, 3, 11, 23]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p3 (extend p3 (extend p11 (extend p23 empty)))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p20693 : Nat.Prime 20693 :=
  lucas (a := 2) (fs := [2, 2, 7, 739]) (by decide) (by decide) (extend p2 (extend p2 (extend p7 (extend p739 empty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p26501 : Nat.Prime 26501 :=
  lucas (a := 2) (fs := [2, 2, 5, 5, 5, 53]) (by decide) (by decide) (extend p2 (extend p2 (extend p5 (extend p5 (extend p5 (extend p53 empty))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p26737 : Nat.Prime 26737 :=
  lucas (a := 10) (fs := [2, 2, 2, 2, 3, 557]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p3 (extend p557 empty))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p27431 : Nat.Prime 27431 :=
  lucas (a := 17) (fs := [2, 5, 13, 211]) (by decide) (by decide) (extend p2 (extend p5 (extend p13 (extend p211 empty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p27653 : Nat.Prime 27653 :=
  lucas (a := 2) (fs := [2, 2, 31, 223]) (by decide) (by decide) (extend p2 (extend p2 (extend p31 (extend p223 empty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p31159 : Nat.Prime 31159 :=
  lucas (a := 3) (fs := [2, 3, 3, 3, 577]) (by decide) (by decide) (extend p2 (extend p3 (extend p3 (extend p3 (extend p577 empty)))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p46049 : Nat.Prime 46049 :=
  lucas (a := 3) (fs := [2, 2, 2, 2, 2, 1439]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p1439 empty))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p50723 : Nat.Prime 50723 :=
  lucas (a := 2) (fs := [2, 7, 3623]) (by decide) (by decide) (extend p2 (extend p7 (extend p3623 empty)))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p55813 : Nat.Prime 55813 :=
  lucas (a := 2) (fs := [2, 2, 3, 4651]) (by decide) (by decide) (extend p2 (extend p2 (extend p3 (extend p4651 empty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p57601 : Nat.Prime 57601 :=
  lucas (a := 7) (fs := [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 5]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p3 (extend p3 (extend p5 (extend p5 empty))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p77983 : Nat.Prime 77983 :=
  lucas (a := 3) (fs := [2, 3, 41, 317]) (by decide) (by decide) (extend p2 (extend p3 (extend p41 (extend p317 empty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p88903 : Nat.Prime 88903 :=
  lucas (a := 3) (fs := [2, 3, 3, 11, 449]) (by decide) (by decide) (extend p2 (extend p3 (extend p3 (extend p11 (extend p449 empty)))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p88937 : Nat.Prime 88937 :=
  lucas (a := 3) (fs := [2, 2, 2, 11117]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p11117 empty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p104851 : Nat.Prime 104851 :=
  lucas (a := 13) (fs := [2, 3, 3, 5, 5, 233]) (by decide) (by decide) (extend p2 (extend p3 (extend p3 (extend p5 (extend p5 (extend p233 empty))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p117053 : Nat.Prime 117053 :=
  lucas (a := 2) (fs := [2, 2, 13, 2251]) (by decide) (by decide) (extend p2 (extend p2 (extend p13 (extend p2251 empty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p128321 : Nat.Prime 128321 :=
  lucas (a := 3) (fs := [2, 2, 2, 2, 2, 2, 5, 401]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p5 (extend p401 empty))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p136463 : Nat.Prime 136463 :=
  lucas (a := 5) (fs := [2, 31, 31, 71]) (by decide) (by decide) (extend p2 (extend p31 (extend p31 (extend p71 empty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p137771 : Nat.Prime 137771 :=
  lucas (a := 10) (fs := [2, 5, 23, 599]) (by decide) (by decide) (extend p2 (extend p5 (extend p23 (extend p599 empty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p147401 : Nat.Prime 147401 :=
  lucas (a := 3) (fs := [2, 2, 2, 5, 5, 11, 67]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p5 (extend p5 (extend p11 (extend p67 empty)))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p149563 : Nat.Prime 149563 :=
  lucas (a := 3) (fs := [2, 3, 3, 7, 1187]) (by decide) (by decide) (extend p2 (extend p3 (extend p3 (extend p7 (extend p1187 empty)))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p155171 : Nat.Prime 155171 :=
  lucas (a := 2) (fs := [2, 5, 59, 263]) (by decide) (by decide) (extend p2 (extend p5 (extend p59 (extend p263 empty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p160423 : Nat.Prime 160423 :=
  lucas (a := 6) (fs := [2, 3, 26737]) (by decide) (by decide) (extend p2 (extend p3 (extend p26737 empty)))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p186191 : Nat.Prime 186191 :=
  lucas (a := 13) (fs := [2, 5, 43, 433]) (by decide) (by decide) (extend p2 (extend p5 (extend p43 (extend p433 empty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p261593 : Nat.Prime 261593 :=
  lucas (a := 3) (fs := [2, 2, 2, 19, 1721]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p19 (extend p1721 empty)))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p269069 : Nat.Prime 269069 :=
  lucas (a := 2) (fs := [2, 2, 137, 491]) (by decide) (by decide) (extend p2 (extend p2 (extend p137 (extend p491 empty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p275543 : Nat.Prime 275543 :=
  lucas (a := 5) (fs := [2, 137771]) (by decide) (by decide) (extend p2 (extend p137771 empty))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p294803 : Nat.Prime 294803 :=
  lucas (a := 2) (fs := [2, 147401]) (by decide) (by decide) (extend p2 (extend p147401 empty))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p310397 : Nat.Prime 310397 :=
  lucas (a := 2) (fs := [2, 2, 73, 1063]) (by decide) (by decide) (extend p2 (extend p2 (extend p73 (extend p1063 empty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p370121 : Nat.Prime 370121 :=
  lucas (a := 3) (fs := [2, 2, 2, 5, 19, 487]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p5 (extend p19 (extend p487 empty))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p376759 : Nat.Prime 376759 :=
  lucas (a := 3) (fs := [2, 3, 3, 3, 6977]) (by decide) (by decide) (extend p2 (extend p3 (extend p3 (extend p3 (extend p6977 empty)))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p474319 : Nat.Prime 474319 :=
  lucas (a := 3) (fs := [2, 3, 3, 13, 2027]) (by decide) (by decide) (extend p2 (extend p3 (extend p3 (extend p13 (extend p2027 empty)))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p659231 : Nat.Prime 659231 :=
  lucas (a := 11) (fs := [2, 5, 11, 13, 461]) (by decide) (by decide) (extend p2 (extend p5 (extend p11 (extend p13 (extend p461 empty)))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p749429 : Nat.Prime 749429 :=
  lucas (a := 2) (fs := [2, 2, 17, 103, 107]) (by decide) (by decide) (extend p2 (extend p2 (extend p17 (extend p103 (extend p107 empty)))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p1193131 : Nat.Prime 1193131 :=
  lucas (a := 3) (fs := [2, 3, 3, 3, 3, 3, 5, 491]) (by decide) (by decide) (extend p2 (extend p3 (extend p3 (extend p3 (extend p3 (extend p3 (extend p5 (extend p491 empty))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p1375243 : Nat.Prime 1375243 :=
  lucas (a := 2) (fs := [2, 3, 11, 67, 311]) (by decide) (by decide) (extend p2 (extend p3 (extend p11 (extend p67 (extend p311 empty)))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p1473569 : Nat.Prime 1473569 :=
  lucas (a := 3) (fs := [2, 2, 2, 2, 2, 46049]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p46049 empty))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p1495631 : Nat.Prime 1495631 :=
  lucas (a := 7) (fs := [2, 5, 149563]) (by decide) (by decide) (extend p2 (extend p5 (extend p149563 empty)))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p1664123 : Nat.Prime 1664123 :=
  lucas (a := 2) (fs := [2, 89, 9349]) (by decide) (by decide) (extend p2 (extend p89 (extend p9349 empty)))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p1862381 : Nat.Prime 1862381 :=
  lucas (a := 2) (fs := [2, 2, 5, 13, 13, 19, 29]) (by decide) (by decide) (extend p2 (extend p2 (extend p5 (extend p13 (extend p13 (extend p19 (extend p29 empty)))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p2468789 : Nat.Prime 2468789 :=
  lucas (a := 2) (fs := [2, 2, 7, 37, 2383]) (by decide) (by decide) (extend p2 (extend p2 (extend p7 (extend p37 (extend p2383 empty)))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p2825759 : Nat.Prime 2825759 :=
  lucas (a := 31) (fs := [2, 13, 251, 433]) (by decide) (by decide) (extend p2 (extend p13 (extend p251 (extend p433 empty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p2841851 : Nat.Prime 2841851 :=
  lucas (a := 2) (fs := [2, 5, 5, 11, 5167]) (by decide) (by decide) (extend p2 (extend p5 (extend p5 (extend p11 (extend p5167 empty)))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p2932271 : Nat.Prime 2932271 :=
  lucas (a := 11) (fs := [2, 5, 11, 19, 23, 61]) (by decide) (by decide) (extend p2 (extend p5 (extend p11 (extend p19 (extend p23 (extend p61 empty))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p3043379 : Nat.Prime 3043379 :=
  lucas (a := 2) (fs := [2, 13, 117053]) (by decide) (by decide) (extend p2 (extend p13 (extend p117053 empty)))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p3228829 : Nat.Prime 3228829 :=
  lucas (a := 2) (fs := [2, 2, 3, 269069]) (by decide) (by decide) (extend p2 (extend p2 (extend p3 (extend p269069 empty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p3791069 : Nat.Prime 3791069 :=
  lucas (a := 2) (fs := [2, 2, 17, 197, 283]) (by decide) (by decide) (extend p2 (extend p2 (extend p17 (extend p197 (extend p283 empty)))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p4021561 : Nat.Prime 4021561 :=
  lucas (a := 19) (fs := [2, 2, 2, 3, 3, 5, 11171]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p3 (extend p3 (extend p5 (extend p11171 empty)))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p4738031 : Nat.Prime 4738031 :=
  lucas (a := 7) (fs := [2, 5, 11, 19, 2267]) (by decide) (by decide) (extend p2 (extend p5 (extend p11 (extend p19 (extend p2267 empty)))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p4802599 : Nat.Prime 4802599 :=
  lucas (a := 3) (fs := [2, 3, 3, 3, 88937]) (by decide) (by decide) (extend p2 (extend p3 (extend p3 (extend p3 (extend p88937 empty)))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p4982209 : Nat.Prime 4982209 :=
  lucas (a := 13) (fs := [2, 2, 2, 2, 2, 2, 3, 7, 11, 337]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p3 (extend p7 (extend p11 (extend p337 empty))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p5389481 : Nat.Prime 5389481 :=
  lucas (a := 7) (fs := [2, 2, 2, 5, 67, 2011]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p5 (extend p67 (extend p2011 empty))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p5916179 : Nat.Prime 5916179 :=
  lucas (a := 2) (fs := [2, 53, 55813]) (by decide) (by decide) (extend p2 (extend p53 (extend p55813 empty)))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p5975441 : Nat.Prime 5975441 :=
  lucas (a := 6) (fs := [2, 2, 2, 2, 5, 113, 661]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p5 (extend p113 (extend p661 empty)))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p6206839 : Nat.Prime 6206839 :=
  lucas (a := 6) (fs := [2, 3, 11, 157, 599]) (by decide) (by decide) (extend p2 (extend p3 (extend p11 (extend p157 (extend p599 empty)))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p6360191 : Nat.Prime 6360191 :=
  lucas (a := 13) (fs := [2, 5, 23, 27653]) (by decide) (by decide) (extend p2 (extend p5 (extend p23 (extend p27653 empty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p6549901 : Nat.Prime 6549901 :=
  lucas (a := 2) (fs := [2, 2, 3, 5, 5, 7, 3119]) (by decide) (by decide) (extend p2 (extend p2 (extend p3 (extend p5 (extend p5 (extend p7 (extend p3119 empty)))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p6613031 : Nat.Prime 6613031 :=
  lucas (a := 17) (fs := [2, 5, 109, 6067]) (by decide) (by decide) (extend p2 (extend p5 (extend p109 (extend p6067 empty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p6851791 : Nat.Prime 6851791 :=
  lucas (a := 6) (fs := [2, 3, 3, 3, 3, 5, 11, 769]) (by decide) (by decide) (extend p2 (extend p3 (extend p3 (extend p3 (extend p3 (extend p5 (extend p11 (extend p769 empty))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p7075259 : Nat.Prime 7075259 :=
  lucas (a := 2) (fs := [2, 19, 186191]) (by decide) (by decide) (extend p2 (extend p19 (extend p186191 empty)))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p7105159 : Nat.Prime 7105159 :=
  lucas (a := 15) (fs := [2, 3, 3, 3, 3, 61, 719]) (by decide) (by decide) (extend p2 (extend p3 (extend p3 (extend p3 (extend p3 (extend p61 (extend p719 empty)))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p7158787 : Nat.Prime 7158787 :=
  lucas (a := 2) (fs := [2, 3, 1193131]) (by decide) (by decide) (extend p2 (extend p3 (extend p1193131 empty)))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p7310899 : Nat.Prime 7310899 :=
  lucas (a := 2) (fs := [2, 3, 3, 3, 3, 3, 7, 7, 307]) (by decide) (by decide) (extend p2 (extend p3 (extend p3 (extend p3 (extend p3 (extend p3 (extend p7 (extend p7 (extend p307 empty)))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p7685729 : Nat.Prime 7685729 :=
  lucas (a := 3) (fs := [2, 2, 2, 2, 2, 19, 12641]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p19 (extend p12641 empty)))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p8084221 : Nat.Prime 8084221 :=
  lucas (a := 7) (fs := [2, 2, 3, 5, 67, 2011]) (by decide) (by decide) (extend p2 (extend p2 (extend p3 (extend p5 (extend p67 (extend p2011 empty))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p9562561 : Nat.Prime 9562561 :=
  lucas (a := 11) (fs := [2, 2, 2, 2, 2, 2, 3, 5, 7, 1423]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p3 (extend p5 (extend p7 (extend p1423 empty))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p10714061 : Nat.Prime 10714061 :=
  lucas (a := 2) (fs := [2, 2, 5, 7, 103, 743]) (by decide) (by decide) (extend p2 (extend p2 (extend p5 (extend p7 (extend p103 (extend p743 empty))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p15545081 : Nat.Prime 15545081 :=
  lucas (a := 6) (fs := [2, 2, 2, 5, 569, 683]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p5 (extend p569 (extend p683 empty))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p15748181 : Nat.Prime 15748181 :=
  lucas (a := 10) (fs := [2, 2, 5, 7, 197, 571]) (by decide) (by decide) (extend p2 (extend p2 (extend p5 (extend p7 (extend p197 (extend p571 empty))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p20047721 : Nat.Prime 20047721 :=
  lucas (a := 13) (fs := [2, 2, 2, 5, 7, 11, 23, 283]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p5 (extend p7 (extend p11 (extend p23 (extend p283 empty))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p23317621 : Nat.Prime 23317621 :=
  lucas (a := 2) (fs := [2, 2, 3, 5, 569, 683]) (by decide) (by decide) (extend p2 (extend p2 (extend p3 (extend p5 (extend p569 (extend p683 empty))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p27913601 : Nat.Prime 27913601 :=
  lucas (a := 3) (fs := [2, 2, 2, 2, 2, 2, 2, 5, 5, 11, 13, 61]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p5 (extend p5 (extend p11 (extend p13 (extend p61 empty))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p41870401 : Nat.Prime 41870401 :=
  lucas (a := 7) (fs := [2, 2, 2, 2, 2, 2, 3, 5, 5, 11, 13, 61]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p3 (extend p5 (extend p5 (extend p11 (extend p13 (extend p61 empty))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p61701361 : Nat.Prime 61701361 :=
  lucas (a := 17) (fs := [2, 2, 2, 2, 3, 5, 7, 19, 1933]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p3 (extend p5 (extend p7 (extend p19 (extend p1933 empty)))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p129487049 : Nat.Prime 129487049 :=
  lucas (a := 3) (fs := [2, 2, 2, 281, 57601]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p281 (extend p57601 empty)))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p413097589 : Nat.Prime 413097589 :=
  lucas (a := 2) (fs := [2, 2, 3, 3, 433, 26501]) (by decide) (by decide) (extend p2 (extend p2 (extend p3 (extend p3 (extend p433 (extend p26501 empty))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p437287927 : Nat.Prime 437287927 :=
  lucas (a := 3) (fs := [2, 3, 19, 29, 349, 379]) (by decide) (by decide) (extend p2 (extend p3 (extend p19 (extend p29 (extend p349 (extend p379 empty))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p1066639729 : Nat.Prime 1066639729 :=
  lucas (a := 19) (fs := [2, 2, 2, 2, 3, 7, 11, 131, 2203]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p3 (extend p7 (extend p11 (extend p131 (extend p2203 empty)))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p1469772989 : Nat.Prime 1469772989 :=
  lucas (a := 2) (fs := [2, 2, 71, 1409, 3673]) (by decide) (by decide) (extend p2 (extend p2 (extend p71 (extend p1409 (extend p3673 empty)))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p3664577401 : Nat.Prime 3664577401 :=
  lucas (a := 23) (fs := [2, 2, 2, 3, 5, 5, 11, 233, 2383]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p3 (extend p5 (extend p5 (extend p11 (extend p233 (extend p2383 empty)))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p5496866101 : Nat.Prime 5496866101 :=
  lucas (a := 7) (fs := [2, 2, 3, 3, 5, 5, 11, 233, 2383]) (by decide) (by decide) (extend p2 (extend p2 (extend p3 (extend p3 (extend p5 (extend p5 (extend p11 (extend p233 (extend p2383 empty)))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p5524544147 : Nat.Prime 5524544147 :=
  lucas (a := 2) (fs := [2, 11, 53, 4738031]) (by decide) (by decide) (extend p2 (extend p11 (extend p53 (extend p4738031 empty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p5917756847 : Nat.Prime 5917756847 :=
  lucas (a := 5) (fs := [2, 11311, 261593]) (by decide) (by decide) (extend p2 (extend p11311 (extend p261593 empty)))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p10771713863 : Nat.Prime 10771713863 :=
  lucas (a := 7) (fs := [2, 7, 13, 5059, 11699]) (by decide) (by decide) (extend p2 (extend p7 (extend p13 (extend p5059 (extend p11699 empty)))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p12815984821 : Nat.Prime 12815984821 :=
  lucas (a := 10) (fs := [2, 2, 3, 5, 17, 769, 16339]) (by decide) (by decide) (extend p2 (extend p2 (extend p3 (extend p5 (extend p17 (extend p769 (extend p16339 empty)))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p23876767241 : Nat.Prime 23876767241 :=
  lucas (a := 3) (fs := [2, 2, 2, 5, 17, 19, 79, 149, 157]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p5 (extend p17 (extend p19 (extend p79 (extend p149 (extend p157 empty)))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p27527484041 : Nat.Prime 27527484041 :=
  lucas (a := 3) (fs := [2, 2, 2, 5, 7, 4751, 20693]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p5 (extend p7 (extend p4751 (extend p20693 empty)))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p41093106427 : Nat.Prime 41093106427 :=
  lucas (a := 2) (fs := [2, 3, 3, 37, 61701361]) (by decide) (by decide) (extend p2 (extend p3 (extend p3 (extend p37 (extend p61701361 empty)))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p47315781361 : Nat.Prime 47315781361 :=
  lucas (a := 11) (fs := [2, 2, 2, 2, 3, 3, 5, 6977, 9419]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p3 (extend p3 (extend p5 (extend p6977 (extend p9419 empty)))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p70973672041 : Nat.Prime 70973672041 :=
  lucas (a := 7) (fs := [2, 2, 2, 3, 3, 3, 5, 6977, 9419]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p3 (extend p3 (extend p3 (extend p5 (extend p6977 (extend p9419 empty)))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p72430918561 : Nat.Prime 72430918561 :=
  lucas (a := 23) (fs := [2, 2, 2, 2, 2, 3, 3, 5, 7, 11, 13, 109, 461]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p3 (extend p3 (extend p5 (extend p7 (extend p11 (extend p13 (extend p109 (extend p461 empty)))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p74992837921 : Nat.Prime 74992837921 :=
  lucas (a := 38) (fs := [2, 2, 2, 2, 2, 3, 5, 7, 7, 11, 11, 13, 2027]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p3 (extend p5 (extend p7 (extend p7 (extend p11 (extend p11 (extend p13 (extend p2027 empty)))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p112489256881 : Nat.Prime 112489256881 :=
  lucas (a := 34) (fs := [2, 2, 2, 2, 3, 3, 5, 7, 7, 11, 11, 13, 2027]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p3 (extend p3 (extend p5 (extend p7 (extend p7 (extend p11 (extend p11 (extend p13 (extend p2027 empty)))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p144861837121 : Nat.Prime 144861837121 :=
  lucas (a := 43) (fs := [2, 2, 2, 2, 2, 2, 3, 3, 5, 7, 11, 13, 109, 461]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p3 (extend p3 (extend p5 (extend p7 (extend p11 (extend p13 (extend p109 (extend p461 empty))))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p190841625641 : Nat.Prime 190841625641 :=
  lucas (a := 3) (fs := [2, 2, 2, 5, 47, 61, 1664123]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p5 (extend p47 (extend p61 (extend p1664123 empty)))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p217292755681 : Nat.Prime 217292755681 :=
  lucas (a := 53) (fs := [2, 2, 2, 2, 2, 3, 3, 3, 5, 7, 11, 13, 109, 461]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p3 (extend p3 (extend p3 (extend p5 (extend p7 (extend p11 (extend p13 (extend p109 (extend p461 empty))))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p287697068489 : Nat.Prime 287697068489 :=
  lucas (a := 3) (fs := [2, 2, 2, 199, 613, 294803]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p199 (extend p613 (extend p294803 empty))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p723801865921 : Nat.Prime 723801865921 :=
  lucas (a := 11) (fs := [2, 2, 2, 2, 2, 2, 3, 5, 7, 2339, 46049]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p3 (extend p5 (extend p7 (extend p2339 (extend p46049 empty)))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p745637362721 : Nat.Prime 745637362721 :=
  lucas (a := 3) (fs := [2, 2, 2, 2, 2, 5, 31159, 149563]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p5 (extend p31159 (extend p149563 empty))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p1085702798881 : Nat.Prime 1085702798881 :=
  lucas (a := 17) (fs := [2, 2, 2, 2, 2, 3, 3, 5, 7, 2339, 46049]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p3 (extend p3 (extend p5 (extend p7 (extend p2339 (extend p46049 empty)))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p1118456044081 : Nat.Prime 1118456044081 :=
  lucas (a := 11) (fs := [2, 2, 2, 2, 3, 5, 31159, 149563]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p3 (extend p5 (extend p31159 (extend p149563 empty))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p1156154329721 : Nat.Prime 1156154329721 :=
  lucas (a := 3) (fs := [2, 2, 2, 5, 13, 13, 19, 29, 310397]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p5 (extend p13 (extend p13 (extend p19 (extend p29 (extend p310397 empty)))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p1734231494581 : Nat.Prime 1734231494581 :=
  lucas (a := 7) (fs := [2, 2, 3, 5, 13, 13, 19, 29, 310397]) (by decide) (by decide) (extend p2 (extend p2 (extend p3 (extend p5 (extend p13 (extend p13 (extend p19 (extend p29 (extend p310397 empty)))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p2031639708841 : Nat.Prime 2031639708841 :=
  lucas (a := 11) (fs := [2, 2, 2, 3, 5, 7, 37, 2383, 27431]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p3 (extend p5 (extend p7 (extend p37 (extend p2383 (extend p27431 empty)))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p2383400172767 : Nat.Prime 2383400172767 :=
  lucas (a := 5) (fs := [2, 29, 41093106427]) (by decide) (by decide) (extend p2 (extend p29 (extend p41093106427 empty)))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p2395367360461 : Nat.Prime 2395367360461 :=
  lucas (a := 2) (fs := [2, 2, 3, 3, 5, 17, 19, 197, 283, 739]) (by decide) (by decide) (extend p2 (extend p2 (extend p3 (extend p3 (extend p5 (extend p17 (extend p19 (extend p197 (extend p283 (extend p739 empty))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p2661637975361 : Nat.Prime 2661637975361 :=
  lucas (a := 3) (fs := [2, 2, 2, 2, 2, 2, 5, 7, 13, 29, 29, 251, 433]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p5 (extend p7 (extend p13 (extend p29 (extend p29 (extend p251 (extend p433 empty)))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p2692039035401 : Nat.Prime 2692039035401 :=
  lucas (a := 6) (fs := [2, 2, 2, 5, 5, 11, 13, 5167, 18217]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p5 (extend p5 (extend p11 (extend p13 (extend p5167 (extend p18217 empty)))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p2866071072481 : Nat.Prime 2866071072481 :=
  lucas (a := 13) (fs := [2, 2, 2, 2, 2, 3, 5, 7, 11, 19, 23, 61, 2909]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p3 (extend p5 (extend p7 (extend p11 (extend p19 (extend p23 (extend p61 (extend p2909 empty)))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p3047459563261 : Nat.Prime 3047459563261 :=
  lucas (a := 6) (fs := [2, 2, 3, 3, 5, 7, 37, 2383, 27431]) (by decide) (by decide) (extend p2 (extend p2 (extend p3 (extend p3 (extend p5 (extend p7 (extend p37 (extend p2383 (extend p27431 empty)))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p3087385245881 : Nat.Prime 3087385245881 :=
  lucas (a := 3) (fs := [2, 2, 2, 5, 13, 50723, 117053]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p5 (extend p13 (extend p50723 (extend p117053 empty)))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p3475112237081 : Nat.Prime 3475112237081 :=
  lucas (a := 3) (fs := [2, 2, 2, 5, 11, 149, 197, 269069]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p5 (extend p11 (extend p149 (extend p197 (extend p269069 empty))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p3992456963041 : Nat.Prime 3992456963041 :=
  lucas (a := 17) (fs := [2, 2, 2, 2, 2, 3, 5, 7, 13, 29, 29, 251, 433]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p3 (extend p5 (extend p7 (extend p13 (extend p29 (extend p29 (extend p251 (extend p433 empty)))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p4038058553101 : Nat.Prime 4038058553101 :=
  lucas (a := 2) (fs := [2, 2, 3, 5, 5, 11, 13, 5167, 18217]) (by decide) (by decide) (extend p2 (extend p2 (extend p3 (extend p5 (extend p5 (extend p11 (extend p13 (extend p5167 (extend p18217 empty)))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p4299106608721 : Nat.Prime 4299106608721 :=
  lucas (a := 31) (fs := [2, 2, 2, 2, 3, 3, 5, 7, 11, 19, 23, 61, 2909]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p3 (extend p3 (extend p5 (extend p7 (extend p11 (extend p19 (extend p23 (extend p61 (extend p2909 empty)))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p4631077868821 : Nat.Prime 4631077868821 :=
  lucas (a := 7) (fs := [2, 2, 3, 5, 13, 50723, 117053]) (by decide) (by decide) (extend p2 (extend p2 (extend p3 (extend p5 (extend p13 (extend p50723 (extend p117053 empty)))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p4790734720921 : Nat.Prime 4790734720921 :=
  lucas (a := 26) (fs := [2, 2, 2, 3, 3, 5, 17, 19, 197, 283, 739]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p3 (extend p3 (extend p5 (extend p17 (extend p19 (extend p197 (extend p283 (extend p739 empty)))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p5212668355621 : Nat.Prime 5212668355621 :=
  lucas (a := 2) (fs := [2, 2, 3, 5, 11, 149, 197, 269069]) (by decide) (by decide) (extend p2 (extend p2 (extend p3 (extend p5 (extend p11 (extend p149 (extend p197 (extend p269069 empty))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p7186102081381 : Nat.Prime 7186102081381 :=
  lucas (a := 6) (fs := [2, 2, 3, 3, 3, 5, 17, 19, 197, 283, 739]) (by decide) (by decide) (extend p2 (extend p2 (extend p3 (extend p3 (extend p3 (extend p5 (extend p17 (extend p19 (extend p197 (extend p283 (extend p739 empty)))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p7688319051601 : Nat.Prime 7688319051601 :=
  lucas (a := 7) (fs := [2, 2, 2, 2, 3, 3, 5, 5, 11, 37, 59, 88937]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p3 (extend p3 (extend p5 (extend p5 (extend p11 (extend p37 (extend p59 (extend p88937 empty))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p8274135506561 : Nat.Prime 8274135506561 :=
  lucas (a := 19) (fs := [2, 2, 2, 2, 2, 2, 2, 5, 7, 11, 127, 337, 3923]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p5 (extend p7 (extend p11 (extend p127 (extend p337 (extend p3923 empty)))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p9682168483121 : Nat.Prime 9682168483121 :=
  lucas (a := 3) (fs := [2, 2, 2, 2, 5, 7, 67, 2011, 128321]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p5 (extend p7 (extend p67 (extend p2011 (extend p128321 empty)))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p11532478577401 : Nat.Prime 11532478577401 :=
  lucas (a := 21) (fs := [2, 2, 2, 3, 3, 3, 5, 5, 11, 37, 59, 88937]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p3 (extend p3 (extend p3 (extend p5 (extend p5 (extend p11 (extend p37 (extend p59 (extend p88937 empty))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p11667057986681 : Nat.Prime 11667057986681 :=
  lucas (a := 6) (fs := [2, 2, 2, 5, 53, 151, 653, 55813]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p5 (extend p53 (extend p151 (extend p653 (extend p55813 empty))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p11901965048161 : Nat.Prime 11901965048161 :=
  lucas (a := 7) (fs := [2, 2, 2, 2, 2, 3, 5, 11, 103, 113, 293, 661]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p3 (extend p5 (extend p11 (extend p103 (extend p113 (extend p293 (extend p661 empty))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p12411203259841 : Nat.Prime 12411203259841 :=
  lucas (a := 19) (fs := [2, 2, 2, 2, 2, 2, 3, 5, 7, 11, 127, 337, 3923]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p3 (extend p5 (extend p7 (extend p11 (extend p127 (extend p337 (extend p3923 empty)))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p12841616790641 : Nat.Prime 12841616790641 :=
  lucas (a := 6) (fs := [2, 2, 2, 2, 5, 11, 157, 599, 155171]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p5 (extend p11 (extend p157 (extend p599 (extend p155171 empty)))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p13484009852161 : Nat.Prime 13484009852161 :=
  lucas (a := 22) (fs := [2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 23, 5521, 27653]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p3 (extend p5 (extend p23 (extend p5521 (extend p27653 empty)))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p14300401036601 : Nat.Prime 14300401036601 :=
  lucas (a := 3) (fs := [2, 2, 2, 5, 5, 7, 257, 3119, 12743]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p5 (extend p5 (extend p7 (extend p257 (extend p3119 (extend p12743 empty)))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p14523252724681 : Nat.Prime 14523252724681 :=
  lucas (a := 19) (fs := [2, 2, 2, 3, 5, 7, 67, 2011, 128321]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p3 (extend p5 (extend p7 (extend p67 (extend p2011 (extend p128321 empty)))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p14577393002321 : Nat.Prime 14577393002321 :=
  lucas (a := 3) (fs := [2, 2, 2, 2, 5, 109, 6067, 275543]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p5 (extend p109 (extend p6067 (extend p275543 empty))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p15649013302561 : Nat.Prime 15649013302561 :=
  lucas (a := 17) (fs := [2, 2, 2, 2, 2, 3, 3, 3, 5, 11, 23, 43, 433, 769]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p3 (extend p3 (extend p3 (extend p5 (extend p11 (extend p23 (extend p43 (extend p433 (extend p769 empty))))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p16686429972361 : Nat.Prime 16686429972361 :=
  lucas (a := 13) (fs := [2, 2, 2, 3, 5, 19, 23, 1709, 186191]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p3 (extend p5 (extend p19 (extend p23 (extend p1709 (extend p186191 empty)))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p16827761471761 : Nat.Prime 16827761471761 :=
  lucas (a := 26) (fs := [2, 2, 2, 2, 3, 3, 3, 5, 23, 61, 719, 7723]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p3 (extend p3 (extend p3 (extend p5 (extend p23 (extend p61 (extend p719 (extend p7723 empty))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p17500586980021 : Nat.Prime 17500586980021 :=
  lucas (a := 2) (fs := [2, 2, 3, 5, 53, 151, 653, 55813]) (by decide) (by decide) (extend p2 (extend p2 (extend p3 (extend p5 (extend p53 (extend p151 (extend p653 (extend p55813 empty))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p17816414729401 : Nat.Prime 17816414729401 :=
  lucas (a := 11) (fs := [2, 2, 2, 3, 3, 3, 3, 5, 5, 7, 7, 29, 307, 2521]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p3 (extend p3 (extend p3 (extend p3 (extend p5 (extend p5 (extend p7 (extend p7 (extend p29 (extend p307 (extend p2521 empty))))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p17852947572241 : Nat.Prime 17852947572241 :=
  lucas (a := 7) (fs := [2, 2, 2, 2, 3, 3, 5, 11, 103, 113, 293, 661]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p3 (extend p3 (extend p5 (extend p11 (extend p103 (extend p113 (extend p293 (extend p661 empty))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p19262425185961 : Nat.Prime 19262425185961 :=
  lucas (a := 7) (fs := [2, 2, 2, 3, 5, 11, 157, 599, 155171]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p3 (extend p5 (extend p11 (extend p157 (extend p599 (extend p155171 empty)))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p19690143420481 : Nat.Prime 19690143420481 :=
  lucas (a := 22) (fs := [2, 2, 2, 2, 2, 2, 3, 5, 13, 19, 6569, 12641]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p3 (extend p5 (extend p13 (extend p19 (extend p6569 (extend p12641 empty))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p20226014778241 : Nat.Prime 20226014778241 :=
  lucas (a := 14) (fs := [2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 23, 5521, 27653]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p3 (extend p3 (extend p5 (extend p23 (extend p5521 (extend p27653 empty)))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p21450601554901 : Nat.Prime 21450601554901 :=
  lucas (a := 2) (fs := [2, 2, 3, 5, 5, 7, 257, 3119, 12743]) (by decide) (by decide) (extend p2 (extend p2 (extend p3 (extend p5 (extend p5 (extend p7 (extend p257 (extend p3119 (extend p12743 empty)))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p21866089503481 : Nat.Prime 21866089503481 :=
  lucas (a := 7) (fs := [2, 2, 2, 3, 5, 109, 6067, 275543]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p3 (extend p5 (extend p109 (extend p6067 (extend p275543 empty))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p23473519953841 : Nat.Prime 23473519953841 :=
  lucas (a := 7) (fs := [2, 2, 2, 2, 3, 3, 3, 3, 5, 11, 23, 43, 433, 769]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p3 (extend p3 (extend p3 (extend p3 (extend p5 (extend p11 (extend p23 (extend p43 (extend p433 (extend p769 empty))))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p25029644958541 : Nat.Prime 25029644958541 :=
  lucas (a := 6) (fs := [2, 2, 3, 3, 5, 19, 23, 1709, 186191]) (by decide) (by decide) (extend p2 (extend p2 (extend p3 (extend p3 (extend p5 (extend p19 (extend p23 (extend p1709 (extend p186191 empty)))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p25241642207641 : Nat.Prime 25241642207641 :=
  lucas (a := 14) (fs := [2, 2, 2, 3, 3, 3, 3, 5, 23, 61, 719, 7723]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p3 (extend p3 (extend p3 (extend p3 (extend p5 (extend p23 (extend p61 (extend p719 (extend p7723 empty))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p26724622094101 : Nat.Prime 26724622094101 :=
  lucas (a := 6) (fs := [2, 2, 3, 3, 3, 3, 3, 5, 5, 7, 7, 29, 307, 2521]) (by decide) (by decide) (extend p2 (extend p2 (extend p3 (extend p3 (extend p3 (extend p3 (extend p3 (extend p5 (extend p5 (extend p7 (extend p7 (extend p29 (extend p307 (extend p2521 empty))))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p29535215130721 : Nat.Prime 29535215130721 :=
  lucas (a := 14) (fs := [2, 2, 2, 2, 2, 3, 3, 5, 13, 19, 6569, 12641]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p3 (extend p3 (extend p5 (extend p13 (extend p19 (extend p6569 (extend p12641 empty))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p80549847765521 : Nat.Prime 80549847765521 :=
  lucas (a := 3) (fs := [2, 2, 2, 2, 5, 7, 569, 683, 370121]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p5 (extend p7 (extend p569 (extend p683 (extend p370121 empty)))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p120824771648281 : Nat.Prime 120824771648281 :=
  lucas (a := 11) (fs := [2, 2, 2, 3, 5, 7, 569, 683, 370121]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p3 (extend p5 (extend p7 (extend p569 (extend p683 (extend p370121 empty)))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p259723040262401 : Nat.Prime 259723040262401 :=
  lucas (a := 3) (fs := [2, 2, 2, 2, 2, 2, 2, 2, 5, 5, 11, 13, 29, 61, 160423]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p5 (extend p5 (extend p11 (extend p13 (extend p29 (extend p61 (extend p160423 empty)))))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p389584560393601 : Nat.Prime 389584560393601 :=
  lucas (a := 14) (fs := [2, 2, 2, 2, 2, 2, 2, 3, 5, 5, 11, 13, 29, 61, 160423]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p3 (extend p5 (extend p5 (extend p11 (extend p13 (extend p29 (extend p61 (extend p160423 empty)))))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p4476375842639971601 : Nat.Prime 4476375842639971601 :=
  lucas (a := 3) (fs := [2, 2, 2, 2, 5, 5, 11, 29, 233, 463, 2383, 136463]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p5 (extend p5 (extend p11 (extend p29 (extend p233 (extend p463 (extend p2383 (extend p136463 empty))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p6714563763959957401 : Nat.Prime 6714563763959957401 :=
  lucas (a := 14) (fs := [2, 2, 2, 3, 5, 5, 11, 29, 233, 463, 2383, 136463]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p3 (extend p5 (extend p5 (extend p11 (extend p29 (extend p233 (extend p463 (extend p2383 (extend p136463 empty))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p746261055267318337441 : Nat.Prime 746261055267318337441 :=
  lucas (a := 11) (fs := [2, 2, 2, 2, 2, 3, 5, 269, 6977, 8863, 9419, 9923]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p3 (extend p5 (extend p269 (extend p6977 (extend p8863 (extend p9419 (extend p9923 empty))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p1119391582900977506161 : Nat.Prime 1119391582900977506161 :=
  lucas (a := 11) (fs := [2, 2, 2, 2, 3, 3, 5, 269, 6977, 8863, 9419, 9923]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p3 (extend p3 (extend p5 (extend p269 (extend p6977 (extend p8863 (extend p9419 (extend p9923 empty))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p1874641913148458534081 : Nat.Prime 1874641913148458534081 :=
  lucas (a := 3) (fs := [2, 2, 2, 2, 2, 2, 5, 7, 7, 11, 11, 13, 2027, 2381, 15748181]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p5 (extend p7 (extend p7 (extend p11 (extend p11 (extend p13 (extend p2027 (extend p2381 (extend p15748181 empty)))))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p2811962869722687801121 : Nat.Prime 2811962869722687801121 :=
  lucas (a := 19) (fs := [2, 2, 2, 2, 2, 3, 5, 7, 7, 11, 11, 13, 2027, 2381, 15748181]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p3 (extend p5 (extend p7 (extend p7 (extend p11 (extend p11 (extend p13 (extend p2027 (extend p2381 (extend p15748181 empty)))))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p6994983951357044522881 : Nat.Prime 6994983951357044522881 :=
  lucas (a := 17) (fs := [2, 2, 2, 2, 2, 2, 2, 3, 5, 7, 11, 13, 109, 461, 72430918561]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p3 (extend p5 (extend p7 (extend p11 (extend p13 (extend p109 (extend p461 (extend p72430918561 empty)))))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p10492475927035566784321 : Nat.Prime 10492475927035566784321 :=
  lucas (a := 17) (fs := [2, 2, 2, 2, 2, 2, 3, 3, 5, 7, 11, 13, 109, 461, 72430918561]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p3 (extend p3 (extend p5 (extend p7 (extend p11 (extend p13 (extend p109 (extend p461 (extend p72430918561 empty)))))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p174629713703573753726081 : Nat.Prime 174629713703573753726081 :=
  lucas (a := 11) (fs := [2, 2, 2, 2, 2, 2, 2, 5, 7, 2069, 2243, 2339, 46049, 77983]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p5 (extend p7 (extend p2069 (extend p2243 (extend p2339 (extend p46049 (extend p77983 empty))))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p185325025561842706841281 : Nat.Prime 185325025561842706841281 :=
  lucas (a := 17) (fs := [2, 2, 2, 2, 2, 2, 3, 5, 7, 31159, 149563, 5917756847]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p3 (extend p5 (extend p7 (extend p31159 (extend p149563 (extend p5917756847 empty))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p261944570555360630589121 : Nat.Prime 261944570555360630589121 :=
  lucas (a := 19) (fs := [2, 2, 2, 2, 2, 2, 3, 5, 7, 2069, 2243, 2339, 46049, 77983]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p3 (extend p5 (extend p7 (extend p2069 (extend p2243 (extend p2339 (extend p46049 (extend p77983 empty))))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p277987538342764060261921 : Nat.Prime 277987538342764060261921 :=
  lucas (a := 11) (fs := [2, 2, 2, 2, 2, 3, 3, 5, 7, 31159, 149563, 5917756847]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p3 (extend p3 (extend p5 (extend p7 (extend p31159 (extend p149563 (extend p5917756847 empty))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p445564278044204927979281 : Nat.Prime 445564278044204927979281 :=
  lucas (a := 3) (fs := [2, 2, 2, 2, 5, 7, 13, 13, 19, 29, 310397, 27527484041]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p5 (extend p7 (extend p13 (extend p13 (extend p19 (extend p29 (extend p310397 (extend p27527484041 empty))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p668346417066307391968921 : Nat.Prime 668346417066307391968921 :=
  lucas (a := 11) (fs := [2, 2, 2, 3, 5, 7, 13, 13, 19, 29, 310397, 27527484041]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p3 (extend p5 (extend p7 (extend p13 (extend p13 (extend p19 (extend p29 (extend p310397 (extend p27527484041 empty))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p1375853302179847751187761 : Nat.Prime 1375853302179847751187761 :=
  lucas (a := 3) (fs := [2, 2, 2, 2, 5, 7, 23, 37, 101, 2383, 27431, 437287927]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p5 (extend p7 (extend p23 (extend p37 (extend p101 (extend p2383 (extend p27431 (extend p437287927 empty))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p2063779953269771626781641 : Nat.Prime 2063779953269771626781641 :=
  lucas (a := 22) (fs := [2, 2, 2, 3, 5, 7, 23, 37, 101, 2383, 27431, 437287927]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p3 (extend p5 (extend p7 (extend p23 (extend p37 (extend p101 (extend p2383 (extend p27431 (extend p437287927 empty))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p2361438903961267747693441 : Nat.Prime 2361438903961267747693441 :=
  lucas (a := 44) (fs := [2, 2, 2, 2, 2, 2, 2, 3, 5, 7, 13, 29, 29, 83, 251, 433, 443, 4021561]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p3 (extend p5 (extend p7 (extend p13 (extend p29 (extend p29 (extend p83 (extend p251 (extend p433 (extend p443 (extend p4021561 empty))))))))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p2415691389374248843743601 : Nat.Prime 2415691389374248843743601 :=
  lucas (a := 19) (fs := [2, 2, 2, 2, 3, 5, 5, 11, 13, 181, 347, 349, 5167, 6823, 18217]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p3 (extend p5 (extend p5 (extend p11 (extend p13 (extend p181 (extend p347 (extend p349 (extend p5167 (extend p6823 (extend p18217 empty)))))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p2738121130837463185165121 : Nat.Prime 2738121130837463185165121 :=
  lucas (a := 21) (fs := [2, 2, 2, 2, 2, 2, 5, 7, 11, 19, 23, 61, 2909, 3469, 413097589]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p5 (extend p7 (extend p11 (extend p19 (extend p23 (extend p61 (extend p2909 (extend p3469 (extend p413097589 empty)))))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p3177315885494560942488721 : Nat.Prime 3177315885494560942488721 :=
  lucas (a := 17) (fs := [2, 2, 2, 2, 3, 5, 7, 13, 2287, 50723, 117053, 10714061]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p3 (extend p5 (extend p7 (extend p13 (extend p2287 (extend p50723 (extend p117053 (extend p10714061 empty))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p3542158355941901621540161 : Nat.Prime 3542158355941901621540161 :=
  lucas (a := 33) (fs := [2, 2, 2, 2, 2, 2, 3, 3, 5, 7, 13, 29, 29, 83, 251, 433, 443, 4021561]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p3 (extend p3 (extend p5 (extend p7 (extend p13 (extend p29 (extend p29 (extend p83 (extend p251 (extend p433 (extend p443 (extend p4021561 empty))))))))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p3623537084061373265615401 : Nat.Prime 3623537084061373265615401 :=
  lucas (a := 19) (fs := [2, 2, 2, 3, 3, 5, 5, 11, 13, 181, 347, 349, 5167, 6823, 18217]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p3 (extend p3 (extend p5 (extend p5 (extend p11 (extend p13 (extend p181 (extend p347 (extend p349 (extend p5167 (extend p6823 (extend p18217 empty)))))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p4025468353436704117133521 : Nat.Prime 4025468353436704117133521 :=
  lucas (a := 13) (fs := [2, 2, 2, 2, 3, 5, 11, 149, 181, 197, 269069, 1066639729]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p3 (extend p5 (extend p11 (extend p149 (extend p181 (extend p197 (extend p269069 (extend p1066639729 empty))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p4107181696256194777747681 : Nat.Prime 4107181696256194777747681 :=
  lucas (a := 53) (fs := [2, 2, 2, 2, 2, 3, 5, 7, 11, 19, 23, 61, 2909, 3469, 413097589]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p3 (extend p5 (extend p7 (extend p11 (extend p19 (extend p23 (extend p61 (extend p2909 (extend p3469 (extend p413097589 empty)))))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p4765973828241841413733081 : Nat.Prime 4765973828241841413733081 :=
  lucas (a := 19) (fs := [2, 2, 2, 3, 3, 5, 7, 13, 2287, 50723, 117053, 10714061]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p3 (extend p3 (extend p5 (extend p7 (extend p13 (extend p2287 (extend p50723 (extend p117053 (extend p10714061 empty))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p6038202530155056175700281 : Nat.Prime 6038202530155056175700281 :=
  lucas (a := 7) (fs := [2, 2, 2, 3, 3, 5, 11, 149, 181, 197, 269069, 1066639729]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p3 (extend p3 (extend p5 (extend p11 (extend p149 (extend p181 (extend p197 (extend p269069 (extend p1066639729 empty))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p7650379722079337251696081 : Nat.Prime 7650379722079337251696081 :=
  lucas (a := 37) (fs := [2, 2, 2, 2, 3, 5, 17, 19, 197, 283, 739, 2395367360461]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p3 (extend p5 (extend p17 (extend p19 (extend p197 (extend p283 (extend p739 (extend p2395367360461 empty))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p11475569583119005877544121 : Nat.Prime 11475569583119005877544121 :=
  lucas (a := 7) (fs := [2, 2, 2, 3, 3, 5, 17, 19, 197, 283, 739, 2395367360461]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p3 (extend p3 (extend p5 (extend p17 (extend p19 (extend p197 (extend p283 (extend p739 (extend p2395367360461 empty))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p19703416613070300033554401 : Nat.Prime 19703416613070300033554401 :=
  lucas (a := 19) (fs := [2, 2, 2, 2, 2, 3, 5, 5, 7, 11, 23, 37, 59, 88937, 23876767241]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p3 (extend p5 (extend p5 (extend p7 (extend p11 (extend p23 (extend p37 (extend p59 (extend p88937 (extend p23876767241 empty)))))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p22820439460311152024682241 : Nat.Prime 22820439460311152024682241 :=
  lucas (a := 13) (fs := [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 7, 11, 127, 337, 3923, 7643, 20047721]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p3 (extend p3 (extend p5 (extend p7 (extend p11 (extend p127 (extend p337 (extend p3923 (extend p7643 (extend p20047721 empty))))))))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p29555124919605450050331601 : Nat.Prime 29555124919605450050331601 :=
  lucas (a := 57) (fs := [2, 2, 2, 2, 3, 3, 5, 5, 7, 11, 23, 37, 59, 88937, 23876767241]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p3 (extend p3 (extend p5 (extend p5 (extend p7 (extend p11 (extend p23 (extend p37 (extend p59 (extend p88937 (extend p23876767241 empty)))))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p34230659190466728037023361 : Nat.Prime 34230659190466728037023361 :=
  lucas (a := 43) (fs := [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 5, 7, 11, 127, 337, 3923, 7643, 20047721]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p3 (extend p3 (extend p3 (extend p5 (extend p7 (extend p11 (extend p127 (extend p337 (extend p3923 (extend p7643 (extend p20047721 empty))))))))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p45373414021525636391131921 : Nat.Prime 45373414021525636391131921 :=
  lucas (a := 23) (fs := [2, 2, 2, 2, 3, 3, 3, 5, 7, 7, 53, 151, 653, 55813, 1469772989]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p3 (extend p3 (extend p3 (extend p5 (extend p7 (extend p7 (extend p53 (extend p151 (extend p653 (extend p55813 (extend p1469772989 empty)))))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p47218924002548691683160641 : Nat.Prime 47218924002548691683160641 :=
  lucas (a := 6) (fs := [2, 2, 2, 2, 2, 2, 5, 7, 11, 103, 113, 293, 661, 88903, 9562561]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p5 (extend p7 (extend p11 (extend p103 (extend p113 (extend p293 (extend p661 (extend p88903 (extend p9562561 empty)))))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p54969040599224285608396961 : Nat.Prime 54969040599224285608396961 :=
  lucas (a := 6) (fs := [2, 2, 2, 2, 2, 5, 11, 157, 167, 599, 155171, 12815984821]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p5 (extend p11 (extend p157 (extend p167 (extend p599 (extend p155171 (extend p12815984821 empty))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p60606173897724971025456641 : Nat.Prime 60606173897724971025456641 :=
  lucas (a := 3) (fs := [2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 23, 1583, 5521, 5683, 27653, 749429]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p5 (extend p23 (extend p1583 (extend p5521 (extend p5683 (extend p27653 (extend p749429 empty))))))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p68060121032288454586697881 : Nat.Prime 68060121032288454586697881 :=
  lucas (a := 11) (fs := [2, 2, 2, 3, 3, 3, 3, 5, 7, 7, 53, 151, 653, 55813, 1469772989]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p3 (extend p3 (extend p3 (extend p3 (extend p5 (extend p7 (extend p7 (extend p53 (extend p151 (extend p653 (extend p55813 (extend p1469772989 empty)))))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p68167156602539651780544401 : Nat.Prime 68167156602539651780544401 :=
  lucas (a := 3) (fs := [2, 2, 2, 2, 5, 5, 7, 257, 3119, 12743, 2383400172767]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p5 (extend p5 (extend p7 (extend p257 (extend p3119 (extend p12743 (extend p2383400172767 empty)))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p70828386003823037524740961 : Nat.Prime 70828386003823037524740961 :=
  lucas (a := 37) (fs := [2, 2, 2, 2, 2, 3, 5, 7, 11, 103, 113, 293, 661, 88903, 9562561]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p3 (extend p5 (extend p7 (extend p11 (extend p103 (extend p113 (extend p293 (extend p661 (extend p88903 (extend p9562561 empty)))))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p70833462248039086103795681 : Nat.Prime 70833462248039086103795681 :=
  lucas (a := 3) (fs := [2, 2, 2, 2, 2, 5, 29, 109, 647, 6067, 275543, 129487049]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p5 (extend p29 (extend p109 (extend p647 (extend p6067 (extend p275543 (extend p129487049 empty))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p81630539114577045376386241 : Nat.Prime 81630539114577045376386241 :=
  lucas (a := 13) (fs := [2, 2, 2, 2, 2, 2, 3, 3, 5, 11, 23, 41, 43, 433, 769, 190841625641]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p3 (extend p3 (extend p5 (extend p11 (extend p23 (extend p41 (extend p43 (extend p433 (extend p769 (extend p190841625641 empty))))))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p82453560898836428412595441 : Nat.Prime 82453560898836428412595441 :=
  lucas (a := 17) (fs := [2, 2, 2, 2, 3, 5, 11, 157, 167, 599, 155171, 12815984821]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p3 (extend p5 (extend p11 (extend p157 (extend p167 (extend p599 (extend p155171 (extend p12815984821 empty))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p90909260846587456538184961 : Nat.Prime 90909260846587456538184961 :=
  lucas (a := 11) (fs := [2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 23, 1583, 5521, 5683, 27653, 749429]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p3 (extend p5 (extend p23 (extend p1583 (extend p5521 (extend p5683 (extend p27653 (extend p749429 empty))))))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p92812315074169174407971441 : Nat.Prime 92812315074169174407971441 :=
  lucas (a := 3) (fs := [2, 2, 2, 2, 5, 19, 23, 29, 1709, 186191, 287697068489]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p5 (extend p19 (extend p23 (extend p29 (extend p1709 (extend p186191 (extend p287697068489 empty)))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p94391185383494645600147041 : Nat.Prime 94391185383494645600147041 :=
  lucas (a := 22) (fs := [2, 2, 2, 2, 2, 3, 3, 5, 23, 61, 719, 1523, 7723, 5524544147]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p3 (extend p3 (extend p5 (extend p23 (extend p61 (extend p719 (extend p1523 (extend p7723 (extend p5524544147 empty))))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p102250734903809477670816601 : Nat.Prime 102250734903809477670816601 :=
  lucas (a := 13) (fs := [2, 2, 2, 3, 5, 5, 7, 257, 3119, 12743, 2383400172767]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p3 (extend p5 (extend p5 (extend p7 (extend p257 (extend p3119 (extend p12743 (extend p2383400172767 empty)))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p105808211270005636017939601 : Nat.Prime 105808211270005636017939601 :=
  lucas (a := 13) (fs := [2, 2, 2, 2, 3, 3, 3, 5, 5, 7, 7, 29, 307, 827, 2521, 10771713863]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p3 (extend p3 (extend p3 (extend p5 (extend p5 (extend p7 (extend p7 (extend p29 (extend p307 (extend p827 (extend p2521 (extend p10771713863 empty))))))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p106250193372058629155693521 : Nat.Prime 106250193372058629155693521 :=
  lucas (a := 7) (fs := [2, 2, 2, 2, 3, 5, 29, 109, 647, 6067, 275543, 129487049]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p3 (extend p5 (extend p29 (extend p109 (extend p647 (extend p6067 (extend p275543 (extend p129487049 empty))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p122445808671865568064579361 : Nat.Prime 122445808671865568064579361 :=
  lucas (a := 14) (fs := [2, 2, 2, 2, 2, 3, 3, 3, 5, 11, 23, 41, 43, 433, 769, 190841625641]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p3 (extend p3 (extend p3 (extend p5 (extend p11 (extend p23 (extend p41 (extend p43 (extend p433 (extend p769 (extend p190841625641 empty))))))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p129233915973037071456757121 : Nat.Prime 129233915973037071456757121 :=
  lucas (a := 6) (fs := [2, 2, 2, 2, 2, 2, 2, 5, 13, 19, 6569, 12641, 1375243, 7158787]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p5 (extend p13 (extend p19 (extend p6569 (extend p12641 (extend p1375243 (extend p7158787 empty))))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p139218472611253761611957161 : Nat.Prime 139218472611253761611957161 :=
  lucas (a := 7) (fs := [2, 2, 2, 3, 5, 19, 23, 29, 1709, 186191, 287697068489]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p3 (extend p5 (extend p19 (extend p23 (extend p29 (extend p1709 (extend p186191 (extend p287697068489 empty)))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p141586778075241968400220561 : Nat.Prime 141586778075241968400220561 :=
  lucas (a := 7) (fs := [2, 2, 2, 2, 3, 3, 3, 5, 23, 61, 719, 1523, 7723, 5524544147]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p3 (extend p3 (extend p3 (extend p5 (extend p23 (extend p61 (extend p719 (extend p1523 (extend p7723 (extend p5524544147 empty))))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p158712316905008454026909401 : Nat.Prime 158712316905008454026909401 :=
  lucas (a := 17) (fs := [2, 2, 2, 3, 3, 3, 3, 5, 5, 7, 7, 29, 307, 827, 2521, 10771713863]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p3 (extend p3 (extend p3 (extend p3 (extend p5 (extend p5 (extend p7 (extend p7 (extend p29 (extend p307 (extend p827 (extend p2521 (extend p10771713863 empty))))))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p193850873959555607185135681 : Nat.Prime 193850873959555607185135681 :=
  lucas (a := 7) (fs := [2, 2, 2, 2, 2, 2, 3, 5, 13, 19, 6569, 12641, 1375243, 7158787]) (by decide) (by decide) (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p2 (extend p3 (extend p5 (extend p13 (extend p19 (extend p6569 (extend p12641 (extend p1375243 (extend p7158787 empty))))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

end PrintedLucas
