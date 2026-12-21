import OMAStatements.S_mo_244041

open OMA.S_mo_244041

namespace OMA_Helpers

lemma weak (k : ℤ) : weakData k = ({(0,0)},1) := by
  unfold weakData
  congr 1
  ext ⟨a,b⟩
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · intro h
    have ha := h 0 (by decide)
    have hb := h 3 (by decide)
    simp [pair, ray] at ha hb
    exact ⟨ha,hb⟩
  · rintro ⟨rfl,rfl⟩ i _
    simp [pair]

lemma intersection (k : ℤ) (J : Fin 4 → ℤ) :
    intersects k J ↔ J = ![1,-k,1,0] := by
  constructor
  · rintro ⟨h0,h2,h3,h⟩
    have h1 := h (0,1)
    simp [Fin.sum_univ_four, pair, ray, h2, h3] at h1
    funext i
    fin_cases i
    · exact h0
    · change J 1 = -k
      linarith
    · exact h2
    · exact h3
  · rintro rfl
    refine ⟨rfl,rfl,rfl,fun m => ?_⟩
    simp [Fin.sum_univ_four, pair, ray]
    ring

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_244041.main := by
  constructor
  · intro k
    refine ⟨?_, ?_, weak k, intersection k, ?_⟩
    · intro i
      fin_cases i
      · change (1 : ℤ) * 1 - 0 * 0 = 1
        norm_num
      · change (0 : ℤ) * k - 1 * (-1) = 1
        ring
      · change (-1 : ℤ) * (-1) - k * 0 = 1
        ring
      · change (0 : ℤ) * 0 - (-1) * 1 = 1
        norm_num
    · intro x y
      have r0 : ray k 0 = (1,0) := rfl
      have r1 : ray k 1 = (0,1) := rfl
      have r2 : ray k 2 = (-1,k) := rfl
      have r3 : ray k 3 = (0,-1) := rfl
      have s1 : (1 : Fin 4) + 1 = 2 := rfl
      have s2 : (2 : Fin 4) + 1 = 3 := rfl
      have s3 : (3 : Fin 4) + 1 = 0 := rfl
      rcases le_total 0 x with hx | hx
      · rcases le_total 0 y with hy | hy
        · refine ⟨0,x,y,hx,hy,?_,?_⟩ <;> norm_num [ray]
        · refine ⟨3,-y,x,by linarith,hx,?_,?_⟩ <;> norm_num [s3,r3,r0]
      · rcases le_total 0 (y + x * k) with hy | hy
        · refine ⟨1,y + x * k,-x,hy,by linarith,?_,?_⟩ <;> norm_num [s1,r1,r2]
        · refine ⟨2,-x,-(y + x * k),by linarith,by linarith,?_,?_⟩ <;>
            norm_num [s2,r2,r3]
    · intro J h hk n m
      rw [(intersection k J).mp h]
      change -k ≠ ∑ i, (m i : ℤ)
      exact ne_of_lt (lt_of_lt_of_le (neg_neg_of_pos hk) (by positivity))
  · rintro ⟨rule,h⟩
    have h1 := h 1 (by decide) _ ((intersection 1 _).mpr rfl)
    have h2 := h 2 (by decide) _ ((intersection 2 _).mpr rfl)
    norm_num [weak] at h1 h2
    omega
