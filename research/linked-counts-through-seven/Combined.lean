import Lane1
import Lane29
import Lane61
import Lane71
import Lane79
import Lane91
import Lane101
import Lane109
import Lane161
import Lane169
import Lane179
import Lane191
import Lane199
import Lane209
import Lane241
import Lane269
namespace FullRange
theorem upper : band 0 7685730 := by
  intro i _ hi h
  have hr := Link.residue h
  have eq : i = i%270 + 270*(i/270) := (Nat.mod_add_div i 270).symm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z
  · rw [z] at eq
    have hit := row1 (i/270) (by omega) (eq ▸ h)
    rwa [← eq] at hit
  · rw [z] at eq
    have hit := row29 (i/270) (by omega) (eq ▸ h)
    rwa [← eq] at hit
  · rw [z] at eq
    have hit := row61 (i/270) (by omega) (eq ▸ h)
    rwa [← eq] at hit
  · rw [z] at eq
    have hit := row71 (i/270) (by omega) (eq ▸ h)
    rwa [← eq] at hit
  · rw [z] at eq
    have hit := row79 (i/270) (by omega) (eq ▸ h)
    rwa [← eq] at hit
  · rw [z] at eq
    have hit := row91 (i/270) (by omega) (eq ▸ h)
    rwa [← eq] at hit
  · rw [z] at eq
    have hit := row101 (i/270) (by omega) (eq ▸ h)
    rwa [← eq] at hit
  · rw [z] at eq
    have hit := row109 (i/270) (by omega) (eq ▸ h)
    rwa [← eq] at hit
  · rw [z] at eq
    have hit := row161 (i/270) (by omega) (eq ▸ h)
    rwa [← eq] at hit
  · rw [z] at eq
    have hit := row169 (i/270) (by omega) (eq ▸ h)
    rwa [← eq] at hit
  · rw [z] at eq
    have hit := row179 (i/270) (by omega) (eq ▸ h)
    rwa [← eq] at hit
  · rw [z] at eq
    have hit := row191 (i/270) (by omega) (eq ▸ h)
    rwa [← eq] at hit
  · rw [z] at eq
    have hit := row199 (i/270) (by omega) (eq ▸ h)
    rwa [← eq] at hit
  · rw [z] at eq
    have hit := row209 (i/270) (by omega) (eq ▸ h)
    rwa [← eq] at hit
  · rw [z] at eq
    have hit := row241 (i/270) (by omega) (eq ▸ h)
    rwa [← eq] at hit
  · rw [z] at eq
    have hit := row269 (i/270) (by omega) (eq ▸ h)
    rwa [← eq] at hit
end FullRange
#print axioms FullRange.upper
