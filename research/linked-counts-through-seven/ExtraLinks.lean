import ExtraPrimes
import Link

namespace PrintedLucas

def extraValues : List ℕ := [8362231, 8652151, 8900821, 9336331, 9685639, 9692099]

theorem link8362231 : mkLink 8362231 :=
  (Link.link_iff (by decide : 5 < 8362231)).mpr ⟨p8362231, p34963453648681, p23308969099121, p271654020231888821161486321, p181102680154592547440990881⟩

theorem link8652151 : mkLink 8652151 :=
  (Link.link_iff (by decide : 5 < 8652151)).mpr ⟨p8652151, p37429858463401, p24953238975601, p311332067686726421936655601, p207554711791150947957770401⟩

theorem link8900821 : mkLink 8900821 :=
  (Link.link_iff (by decide : 5 < 8900821)).mpr ⟨p8900821, p39612307237021, p26408204824681, p348696641031152422973375881, p232464427354101615315583921⟩

theorem link9336331 : mkLink 9336331 :=
  (Link.link_iff (by decide : 5 < 9336331)).mpr ⟨p9336331, p43583538270781, p29055692180521, p422116624044594591825915721, p281411082696396394550610481⟩

theorem link9685639 : mkLink 9685639 :=
  (Link.link_iff (by decide : 5 < 9685639)).mpr ⟨p9685639, p46905801419161, p31270534279441, p488923157060847330537636241, p325948771373898220358424161⟩

theorem link9692099 : mkLink 9692099 :=
  (Link.link_iff (by decide : 5 < 9692099)).mpr ⟨p9692099, p46968391512901, p31312261008601, p490228844735377256897988601, p326819229823584837931992401⟩

theorem extra_link : ∀ r ∈ extraValues, mkLink r := by
  intro r hr
  simp only [extraValues, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl
  · exact link8362231
  · exact link8652151
  · exact link8900821
  · exact link9336331
  · exact link9685639
  · exact link9692099

end PrintedLucas
#print axioms PrintedLucas.extra_link
