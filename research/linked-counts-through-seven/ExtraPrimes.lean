import Primes

namespace PrintedLucas

private theorem extraEmpty : ∀ q ∈ ([] : List ℕ), Nat.Prime q := by simp

private theorem extraExtend {q : ℕ} {fs : List ℕ} (h : q.Prime)
    (hs : ∀ z ∈ fs, Nat.Prime z) : ∀ z ∈ q :: fs, Nat.Prime z := by
  intro z hz
  rcases List.mem_cons.mp hz with rfl | hm
  · exact h
  · exact hs _ hm

theorem p229 : Nat.Prime 229 :=
  lucas (a := 6) (fs := [2, 2, 3, 19]) (by decide) (by decide) (extraExtend p2 (extraExtend p2 (extraExtend p3 (extraExtend p19 extraEmpty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p373 : Nat.Prime 373 :=
  lucas (a := 2) (fs := [2, 2, 3, 31]) (by decide) (by decide) (extraExtend p2 (extraExtend p2 (extraExtend p3 (extraExtend p31 extraEmpty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p409 : Nat.Prime 409 :=
  lucas (a := 21) (fs := [2, 2, 2, 3, 17]) (by decide) (by decide) (extraExtend p2 (extraExtend p2 (extraExtend p2 (extraExtend p3 (extraExtend p17 extraEmpty)))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p641 : Nat.Prime 641 :=
  lucas (a := 3) (fs := [2, 2, 2, 2, 2, 2, 2, 5]) (by decide) (by decide) (extraExtend p2 (extraExtend p2 (extraExtend p2 (extraExtend p2 (extraExtend p2 (extraExtend p2 (extraExtend p2 (extraExtend p5 extraEmpty))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p1031 : Nat.Prime 1031 :=
  lucas (a := 14) (fs := [2, 5, 103]) (by decide) (by decide) (extraExtend p2 (extraExtend p5 (extraExtend p103 extraEmpty)))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p1049 : Nat.Prime 1049 :=
  lucas (a := 3) (fs := [2, 2, 2, 131]) (by decide) (by decide) (extraExtend p2 (extraExtend p2 (extraExtend p2 (extraExtend p131 extraEmpty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p1451 : Nat.Prime 1451 :=
  lucas (a := 2) (fs := [2, 5, 5, 29]) (by decide) (by decide) (extraExtend p2 (extraExtend p5 (extraExtend p5 (extraExtend p29 extraEmpty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p1489 : Nat.Prime 1489 :=
  lucas (a := 14) (fs := [2, 2, 2, 2, 3, 31]) (by decide) (by decide) (extraExtend p2 (extraExtend p2 (extraExtend p2 (extraExtend p2 (extraExtend p3 (extraExtend p31 extraEmpty))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p1621 : Nat.Prime 1621 :=
  lucas (a := 2) (fs := [2, 2, 3, 3, 3, 3, 5]) (by decide) (by decide) (extraExtend p2 (extraExtend p2 (extraExtend p3 (extraExtend p3 (extraExtend p3 (extraExtend p3 (extraExtend p5 extraEmpty)))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p1861 : Nat.Prime 1861 :=
  lucas (a := 2) (fs := [2, 2, 3, 5, 31]) (by decide) (by decide) (extraExtend p2 (extraExtend p2 (extraExtend p3 (extraExtend p5 (extraExtend p31 extraEmpty)))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p2087 : Nat.Prime 2087 :=
  lucas (a := 5) (fs := [2, 7, 149]) (by decide) (by decide) (extraExtend p2 (extraExtend p7 (extraExtend p149 extraEmpty)))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p2273 : Nat.Prime 2273 :=
  lucas (a := 3) (fs := [2, 2, 2, 2, 2, 71]) (by decide) (by decide) (extraExtend p2 (extraExtend p2 (extraExtend p2 (extraExtend p2 (extraExtend p2 (extraExtend p71 extraEmpty))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p2851 : Nat.Prime 2851 :=
  lucas (a := 2) (fs := [2, 3, 5, 5, 19]) (by decide) (by decide) (extraExtend p2 (extraExtend p3 (extraExtend p5 (extraExtend p5 (extraExtend p19 extraEmpty)))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p2903 : Nat.Prime 2903 :=
  lucas (a := 5) (fs := [2, 1451]) (by decide) (by decide) (extraExtend p2 (extraExtend p1451 extraEmpty))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p3529 : Nat.Prime 3529 :=
  lucas (a := 17) (fs := [2, 2, 2, 3, 3, 7, 7]) (by decide) (by decide) (extraExtend p2 (extraExtend p2 (extraExtend p2 (extraExtend p3 (extraExtend p3 (extraExtend p7 (extraExtend p7 extraEmpty)))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p4877 : Nat.Prime 4877 :=
  lucas (a := 2) (fs := [2, 2, 23, 53]) (by decide) (by decide) (extraExtend p2 (extraExtend p2 (extraExtend p23 (extraExtend p53 extraEmpty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p12689 : Nat.Prime 12689 :=
  lucas (a := 3) (fs := [2, 2, 2, 2, 13, 61]) (by decide) (by decide) (extraExtend p2 (extraExtend p2 (extraExtend p2 (extraExtend p2 (extraExtend p13 (extraExtend p61 extraEmpty))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p14543 : Nat.Prime 14543 :=
  lucas (a := 5) (fs := [2, 11, 661]) (by decide) (by decide) (extraExtend p2 (extraExtend p11 (extraExtend p661 extraEmpty)))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p26111 : Nat.Prime 26111 :=
  lucas (a := 7) (fs := [2, 5, 7, 373]) (by decide) (by decide) (extraExtend p2 (extraExtend p5 (extraExtend p7 (extraExtend p373 extraEmpty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p52627 : Nat.Prime 52627 :=
  lucas (a := 3) (fs := [2, 3, 7, 7, 179]) (by decide) (by decide) (extraExtend p2 (extraExtend p3 (extraExtend p7 (extraExtend p7 (extraExtend p179 extraEmpty)))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p55127 : Nat.Prime 55127 :=
  lucas (a := 5) (fs := [2, 43, 641]) (by decide) (by decide) (extraExtend p2 (extraExtend p43 (extraExtend p641 extraEmpty)))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p61487 : Nat.Prime 61487 :=
  lucas (a := 5) (fs := [2, 71, 433]) (by decide) (by decide) (extraExtend p2 (extraExtend p71 (extraExtend p433 extraEmpty)))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p179483 : Nat.Prime 179483 :=
  lucas (a := 2) (fs := [2, 43, 2087]) (by decide) (by decide) (extraExtend p2 (extraExtend p43 (extraExtend p2087 extraEmpty)))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p278741 : Nat.Prime 278741 :=
  lucas (a := 10) (fs := [2, 2, 5, 7, 11, 181]) (by decide) (by decide) (extraExtend p2 (extraExtend p2 (extraExtend p5 (extraExtend p7 (extraExtend p11 (extraExtend p181 extraEmpty))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p346147 : Nat.Prime 346147 :=
  lucas (a := 3) (fs := [2, 3, 31, 1861]) (by decide) (by decide) (extraExtend p2 (extraExtend p3 (extraExtend p31 (extraExtend p1861 extraEmpty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p372773 : Nat.Prime 372773 :=
  lucas (a := 2) (fs := [2, 2, 41, 2273]) (by decide) (by decide) (extraExtend p2 (extraExtend p2 (extraExtend p41 (extraExtend p2273 extraEmpty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p435131 : Nat.Prime 435131 :=
  lucas (a := 2) (fs := [2, 5, 53, 821]) (by decide) (by decide) (extraExtend p2 (extraExtend p5 (extraExtend p53 (extraExtend p821 extraEmpty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p939997 : Nat.Prime 939997 :=
  lucas (a := 2) (fs := [2, 2, 3, 3, 26111]) (by decide) (by decide) (extraExtend p2 (extraExtend p2 (extraExtend p3 (extraExtend p3 (extraExtend p26111 extraEmpty)))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p5639983 : Nat.Prime 5639983 :=
  lucas (a := 3) (fs := [2, 3, 939997]) (by decide) (by decide) (extraExtend p2 (extraExtend p3 (extraExtend p939997 extraEmpty)))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p8362231 : Nat.Prime 8362231 :=
  lucas (a := 6) (fs := [2, 3, 5, 278741]) (by decide) (by decide) (extraExtend p2 (extraExtend p3 (extraExtend p5 (extraExtend p278741 extraEmpty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p8652151 : Nat.Prime 8652151 :=
  lucas (a := 6) (fs := [2, 3, 3, 3, 5, 5, 13, 17, 29]) (by decide) (by decide) (extraExtend p2 (extraExtend p3 (extraExtend p3 (extraExtend p3 (extraExtend p5 (extraExtend p5 (extraExtend p13 (extraExtend p17 (extraExtend p29 extraEmpty)))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p8900821 : Nat.Prime 8900821 :=
  lucas (a := 6) (fs := [2, 2, 3, 3, 3, 5, 53, 311]) (by decide) (by decide) (extraExtend p2 (extraExtend p2 (extraExtend p3 (extraExtend p3 (extraExtend p3 (extraExtend p5 (extraExtend p53 (extraExtend p311 extraEmpty))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p9336331 : Nat.Prime 9336331 :=
  lucas (a := 2) (fs := [2, 3, 3, 3, 5, 151, 229]) (by decide) (by decide) (extraExtend p2 (extraExtend p3 (extraExtend p3 (extraExtend p3 (extraExtend p5 (extraExtend p151 (extraExtend p229 extraEmpty)))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p9685639 : Nat.Prime 9685639 :=
  lucas (a := 3) (fs := [2, 3, 3, 37, 14543]) (by decide) (by decide) (extraExtend p2 (extraExtend p3 (extraExtend p3 (extraExtend p37 (extraExtend p14543 extraEmpty)))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p9692099 : Nat.Prime 9692099 :=
  lucas (a := 2) (fs := [2, 13, 372773]) (by decide) (by decide) (extraExtend p2 (extraExtend p13 (extraExtend p372773 extraEmpty)))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p4511995567 : Nat.Prime 4511995567 :=
  lucas (a := 3) (fs := [2, 3, 13, 29, 409, 4877]) (by decide) (by decide) (extraExtend p2 (extraExtend p3 (extraExtend p13 (extraExtend p29 (extraExtend p409 (extraExtend p4877 extraEmpty))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p8145652321 : Nat.Prime 8145652321 :=
  lucas (a := 31) (fs := [2, 2, 2, 2, 2, 3, 3, 5, 13, 435131]) (by decide) (by decide) (extraExtend p2 (extraExtend p2 (extraExtend p2 (extraExtend p2 (extraExtend p2 (extraExtend p3 (extraExtend p3 (extraExtend p5 (extraExtend p13 (extraExtend p435131 extraEmpty))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p372765012007 : Nat.Prime 372765012007 :=
  lucas (a := 19) (fs := [2, 3, 179483, 346147]) (by decide) (by decide) (extraExtend p2 (extraExtend p3 (extraExtend p179483 (extraExtend p346147 extraEmpty))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p1782374212543 : Nat.Prime 1782374212543 :=
  lucas (a := 5) (fs := [2, 3, 7, 11, 47, 1489, 55127]) (by decide) (by decide) (extraExtend p2 (extraExtend p3 (extraExtend p7 (extraExtend p11 (extraExtend p47 (extraExtend p1489 (extraExtend p55127 extraEmpty)))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p2236590072043 : Nat.Prime 2236590072043 :=
  lucas (a := 2) (fs := [2, 3, 372765012007]) (by decide) (by decide) (extraExtend p2 (extraExtend p3 (extraExtend p372765012007 extraEmpty)))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p23308969099121 : Nat.Prime 23308969099121 :=
  lucas (a := 6) (fs := [2, 2, 2, 2, 5, 17, 61487, 278741]) (by decide) (by decide) (extraExtend p2 (extraExtend p2 (extraExtend p2 (extraExtend p2 (extraExtend p5 (extraExtend p17 (extraExtend p61487 (extraExtend p278741 extraEmpty))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p24953238975601 : Nat.Prime 24953238975601 :=
  lucas (a := 7) (fs := [2, 2, 2, 2, 3, 3, 5, 5, 13, 17, 29, 1031, 1049]) (by decide) (by decide) (extraExtend p2 (extraExtend p2 (extraExtend p2 (extraExtend p2 (extraExtend p3 (extraExtend p3 (extraExtend p5 (extraExtend p5 (extraExtend p13 (extraExtend p17 (extraExtend p29 (extraExtend p1031 (extraExtend p1049 extraEmpty)))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p26408204824681 : Nat.Prime 26408204824681 :=
  lucas (a := 31) (fs := [2, 2, 2, 3, 3, 5, 7, 53, 223, 311, 2851]) (by decide) (by decide) (extraExtend p2 (extraExtend p2 (extraExtend p2 (extraExtend p3 (extraExtend p3 (extraExtend p5 (extraExtend p7 (extraExtend p53 (extraExtend p223 (extraExtend p311 (extraExtend p2851 extraEmpty)))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p29055692180521 : Nat.Prime 29055692180521 :=
  lucas (a := 7) (fs := [2, 2, 2, 3, 3, 5, 17, 31, 43, 103, 151, 229]) (by decide) (by decide) (extraExtend p2 (extraExtend p2 (extraExtend p2 (extraExtend p3 (extraExtend p3 (extraExtend p5 (extraExtend p17 (extraExtend p31 (extraExtend p43 (extraExtend p103 (extraExtend p151 (extraExtend p229 extraEmpty))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p31270534279441 : Nat.Prime 31270534279441 :=
  lucas (a := 22) (fs := [2, 2, 2, 2, 3, 5, 31, 37, 73, 107, 14543]) (by decide) (by decide) (extraExtend p2 (extraExtend p2 (extraExtend p2 (extraExtend p2 (extraExtend p3 (extraExtend p5 (extraExtend p31 (extraExtend p37 (extraExtend p73 (extraExtend p107 (extraExtend p14543 extraEmpty)))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p31312261008601 : Nat.Prime 31312261008601 :=
  lucas (a := 7) (fs := [2, 2, 2, 3, 5, 5, 11, 11, 13, 89, 372773]) (by decide) (by decide) (extraExtend p2 (extraExtend p2 (extraExtend p2 (extraExtend p3 (extraExtend p5 (extraExtend p5 (extraExtend p11 (extraExtend p11 (extraExtend p13 (extraExtend p89 (extraExtend p372773 extraEmpty)))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p34963453648681 : Nat.Prime 34963453648681 :=
  lucas (a := 11) (fs := [2, 2, 2, 3, 5, 17, 61487, 278741]) (by decide) (by decide) (extraExtend p2 (extraExtend p2 (extraExtend p2 (extraExtend p3 (extraExtend p5 (extraExtend p17 (extraExtend p61487 (extraExtend p278741 extraEmpty))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p37429858463401 : Nat.Prime 37429858463401 :=
  lucas (a := 11) (fs := [2, 2, 2, 3, 3, 3, 5, 5, 13, 17, 29, 1031, 1049]) (by decide) (by decide) (extraExtend p2 (extraExtend p2 (extraExtend p2 (extraExtend p3 (extraExtend p3 (extraExtend p3 (extraExtend p5 (extraExtend p5 (extraExtend p13 (extraExtend p17 (extraExtend p29 (extraExtend p1031 (extraExtend p1049 extraEmpty)))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p39612307237021 : Nat.Prime 39612307237021 :=
  lucas (a := 2) (fs := [2, 2, 3, 3, 3, 5, 7, 53, 223, 311, 2851]) (by decide) (by decide) (extraExtend p2 (extraExtend p2 (extraExtend p3 (extraExtend p3 (extraExtend p3 (extraExtend p5 (extraExtend p7 (extraExtend p53 (extraExtend p223 (extraExtend p311 (extraExtend p2851 extraEmpty)))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p43583538270781 : Nat.Prime 43583538270781 :=
  lucas (a := 34) (fs := [2, 2, 3, 3, 3, 5, 17, 31, 43, 103, 151, 229]) (by decide) (by decide) (extraExtend p2 (extraExtend p2 (extraExtend p3 (extraExtend p3 (extraExtend p3 (extraExtend p5 (extraExtend p17 (extraExtend p31 (extraExtend p43 (extraExtend p103 (extraExtend p151 (extraExtend p229 extraEmpty))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p46905801419161 : Nat.Prime 46905801419161 :=
  lucas (a := 7) (fs := [2, 2, 2, 3, 3, 5, 31, 37, 73, 107, 14543]) (by decide) (by decide) (extraExtend p2 (extraExtend p2 (extraExtend p2 (extraExtend p3 (extraExtend p3 (extraExtend p5 (extraExtend p31 (extraExtend p37 (extraExtend p73 (extraExtend p107 (extraExtend p14543 extraEmpty)))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p46968391512901 : Nat.Prime 46968391512901 :=
  lucas (a := 2) (fs := [2, 2, 3, 3, 5, 5, 11, 11, 13, 89, 372773]) (by decide) (by decide) (extraExtend p2 (extraExtend p2 (extraExtend p3 (extraExtend p3 (extraExtend p5 (extraExtend p5 (extraExtend p11 (extraExtend p11 (extraExtend p13 (extraExtend p89 (extraExtend p372773 extraEmpty)))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p181102680154592547440990881 : Nat.Prime 181102680154592547440990881 :=
  lucas (a := 13) (fs := [2, 2, 2, 2, 2, 3, 5, 7, 17, 41, 61487, 278741, 4511995567]) (by decide) (by decide) (extraExtend p2 (extraExtend p2 (extraExtend p2 (extraExtend p2 (extraExtend p2 (extraExtend p3 (extraExtend p5 (extraExtend p7 (extraExtend p17 (extraExtend p41 (extraExtend p61487 (extraExtend p278741 (extraExtend p4511995567 extraEmpty)))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p207554711791150947957770401 : Nat.Prime 207554711791150947957770401 :=
  lucas (a := 31) (fs := [2, 2, 2, 2, 2, 3, 5, 5, 7, 13, 17, 29, 1031, 1049, 1782374212543]) (by decide) (by decide) (extraExtend p2 (extraExtend p2 (extraExtend p2 (extraExtend p2 (extraExtend p2 (extraExtend p3 (extraExtend p5 (extraExtend p5 (extraExtend p7 (extraExtend p13 (extraExtend p17 (extraExtend p29 (extraExtend p1031 (extraExtend p1049 (extraExtend p1782374212543 extraEmpty)))))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p232464427354101615315583921 : Nat.Prime 232464427354101615315583921 :=
  lucas (a := 22) (fs := [2, 2, 2, 2, 3, 5, 7, 53, 223, 311, 1621, 2851, 8145652321]) (by decide) (by decide) (extraExtend p2 (extraExtend p2 (extraExtend p2 (extraExtend p2 (extraExtend p3 (extraExtend p5 (extraExtend p7 (extraExtend p53 (extraExtend p223 (extraExtend p311 (extraExtend p1621 (extraExtend p2851 (extraExtend p8145652321 extraEmpty)))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p271654020231888821161486321 : Nat.Prime 271654020231888821161486321 :=
  lucas (a := 37) (fs := [2, 2, 2, 2, 3, 3, 5, 7, 17, 41, 61487, 278741, 4511995567]) (by decide) (by decide) (extraExtend p2 (extraExtend p2 (extraExtend p2 (extraExtend p2 (extraExtend p3 (extraExtend p3 (extraExtend p5 (extraExtend p7 (extraExtend p17 (extraExtend p41 (extraExtend p61487 (extraExtend p278741 (extraExtend p4511995567 extraEmpty)))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p281411082696396394550610481 : Nat.Prime 281411082696396394550610481 :=
  lucas (a := 41) (fs := [2, 2, 2, 2, 3, 5, 7, 17, 29, 31, 43, 103, 151, 229, 12689, 5639983]) (by decide) (by decide) (extraExtend p2 (extraExtend p2 (extraExtend p2 (extraExtend p2 (extraExtend p3 (extraExtend p5 (extraExtend p7 (extraExtend p17 (extraExtend p29 (extraExtend p31 (extraExtend p43 (extraExtend p103 (extraExtend p151 (extraExtend p229 (extraExtend p12689 (extraExtend p5639983 extraEmpty))))))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p311332067686726421936655601 : Nat.Prime 311332067686726421936655601 :=
  lucas (a := 38) (fs := [2, 2, 2, 2, 3, 3, 5, 5, 7, 13, 17, 29, 1031, 1049, 1782374212543]) (by decide) (by decide) (extraExtend p2 (extraExtend p2 (extraExtend p2 (extraExtend p2 (extraExtend p3 (extraExtend p3 (extraExtend p5 (extraExtend p5 (extraExtend p7 (extraExtend p13 (extraExtend p17 (extraExtend p29 (extraExtend p1031 (extraExtend p1049 (extraExtend p1782374212543 extraEmpty)))))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p325948771373898220358424161 : Nat.Prime 325948771373898220358424161 :=
  lucas (a := 3) (fs := [2, 2, 2, 2, 2, 5, 29, 31, 37, 73, 107, 2903, 3529, 14543, 52627]) (by decide) (by decide) (extraExtend p2 (extraExtend p2 (extraExtend p2 (extraExtend p2 (extraExtend p2 (extraExtend p5 (extraExtend p29 (extraExtend p31 (extraExtend p37 (extraExtend p73 (extraExtend p107 (extraExtend p2903 (extraExtend p3529 (extraExtend p14543 (extraExtend p52627 extraEmpty)))))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p326819229823584837931992401 : Nat.Prime 326819229823584837931992401 :=
  lucas (a := 3) (fs := [2, 2, 2, 2, 5, 5, 7, 11, 11, 13, 89, 372773, 2236590072043]) (by decide) (by decide) (extraExtend p2 (extraExtend p2 (extraExtend p2 (extraExtend p2 (extraExtend p5 (extraExtend p5 (extraExtend p7 (extraExtend p11 (extraExtend p11 (extraExtend p13 (extraExtend p89 (extraExtend p372773 (extraExtend p2236590072043 extraEmpty)))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p348696641031152422973375881 : Nat.Prime 348696641031152422973375881 :=
  lucas (a := 13) (fs := [2, 2, 2, 3, 3, 5, 7, 53, 223, 311, 1621, 2851, 8145652321]) (by decide) (by decide) (extraExtend p2 (extraExtend p2 (extraExtend p2 (extraExtend p3 (extraExtend p3 (extraExtend p5 (extraExtend p7 (extraExtend p53 (extraExtend p223 (extraExtend p311 (extraExtend p1621 (extraExtend p2851 (extraExtend p8145652321 extraEmpty)))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p422116624044594591825915721 : Nat.Prime 422116624044594591825915721 :=
  lucas (a := 11) (fs := [2, 2, 2, 3, 3, 5, 7, 17, 29, 31, 43, 103, 151, 229, 12689, 5639983]) (by decide) (by decide) (extraExtend p2 (extraExtend p2 (extraExtend p2 (extraExtend p3 (extraExtend p3 (extraExtend p5 (extraExtend p7 (extraExtend p17 (extraExtend p29 (extraExtend p31 (extraExtend p43 (extraExtend p103 (extraExtend p151 (extraExtend p229 (extraExtend p12689 (extraExtend p5639983 extraEmpty))))))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p488923157060847330537636241 : Nat.Prime 488923157060847330537636241 :=
  lucas (a := 7) (fs := [2, 2, 2, 2, 3, 5, 29, 31, 37, 73, 107, 2903, 3529, 14543, 52627]) (by decide) (by decide) (extraExtend p2 (extraExtend p2 (extraExtend p2 (extraExtend p2 (extraExtend p3 (extraExtend p5 (extraExtend p29 (extraExtend p31 (extraExtend p37 (extraExtend p73 (extraExtend p107 (extraExtend p2903 (extraExtend p3529 (extraExtend p14543 (extraExtend p52627 extraEmpty)))))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem p490228844735377256897988601 : Nat.Prime 490228844735377256897988601 :=
  lucas (a := 19) (fs := [2, 2, 2, 3, 5, 5, 7, 11, 11, 13, 89, 372773, 2236590072043]) (by decide) (by decide) (extraExtend p2 (extraExtend p2 (extraExtend p2 (extraExtend p3 (extraExtend p5 (extraExtend p5 (extraExtend p7 (extraExtend p11 (extraExtend p11 (extraExtend p13 (extraExtend p89 (extraExtend p372773 (extraExtend p2236590072043 extraEmpty)))))))))))))
    (by decide) (by decide +kernel) (by decide +kernel)

end PrintedLucas
