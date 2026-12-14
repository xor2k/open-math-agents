import OMAStatements.S_mo_41511

open OMA.S_mo_41511

namespace Counterexample

private lemma square : Ideal.span ({(2 : R)} : Set R) = primeAboveTwo ^ 2 := by
  let t : R := ⟨1, 1⟩
  have ha : (2 : R) ∈ primeAboveTwo := Ideal.subset_span (by simp)
  have hb : t ∈ primeAboveTwo := Ideal.subset_span (by simp [t])
  rw [pow_two]
  apply le_antisymm
  · rw [Ideal.span_singleton_le_iff_mem]
    have e : (2 : R) = 2 * t - t * t - 2 * 2 := by decide
    rw [e]
    exact sub_mem (sub_mem (Ideal.mul_mem_mul ha hb) (Ideal.mul_mem_mul hb hb))
      (Ideal.mul_mem_mul ha ha)
  · unfold primeAboveTwo
    rw [Ideal.span_mul_span]
    apply Ideal.span_le.mpr
    rintro _ ⟨a, ha', b, hb', rfl⟩
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at ha' hb'
    apply Ideal.mem_span_singleton.mpr
    rcases ha' with rfl | rfl
    · exact dvd_mul_right _ _
    rcases hb' with rfl | rfl
    · exact dvd_mul_left _ _
    · exact ⟨(⟨-2, 1⟩ : R), by decide⟩

private lemma residue (a : ℤ) : a * a % 4 = 0 ∨ a * a % 4 = 1 := by
  rcases Int.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · left
    rw [show (k + k) * (k + k) = 4 * (k*k) by ring]
    omega
  · right
    rw [show (2*k+1) * (2*k+1) = 4 * (k*k+k) + 1 by ring]
    omega

private lemma small (z : R) (h : z.norm ≤ 2) : z.re * z.re = z.norm := by
  rw [Zsqrtd.norm_def] at *
  have : z.im = 0 := by
    by_contra hn
    nlinarith [sq_nonneg z.re, sq_pos_of_ne_zero hn]
  simp [this]

private lemma nonprincipal : ¬ primeAboveTwo.IsPrincipal := by
  rintro ⟨a, ha⟩
  have h := square
  rw [show primeAboveTwo = Ideal.span {a} from ha, Ideal.span_singleton_pow] at h
  have hd {x y : R} (d : x ∣ y) : x.norm ∣ y.norm := by
    obtain ⟨z, rfl⟩ := d
    exact ⟨z.norm, Zsqrtd.norm_mul _ _⟩
  have hn : (2 : R).norm = (a ^ 2).norm := by
    apply Int.dvd_antisymm (Zsqrtd.norm_nonneg (by decide) _)
      (Zsqrtd.norm_nonneg (by decide) _)
    · exact hd (Ideal.span_singleton_le_span_singleton.mp h.ge)
    · exact hd (Ideal.span_singleton_le_span_singleton.mp h.le)
  rw [pow_two, Zsqrtd.norm_mul] at hn
  have ht : (2 : R).norm = 4 := by decide
  rw [ht] at hn
  have he : a.norm = 2 := by
    nlinarith [Zsqrtd.norm_nonneg (by decide : (-5 : ℤ) ≤ 0) a]
  have hs := small a he.le
  have := residue a.re
  omega

end Counterexample

open Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_41511.main) := by
  intro h
  obtain ⟨u, x, y, e⟩ := h nonprincipal 2 square
  have hn := (Zsqrtd.norm_eq_one_iff' (by decide : (-5 : ℤ) ≤ 0) _).mpr u.isUnit
  have hs := small (u : R) (by omega)
  have hu : (u : R).re = 1 ∨ (u : R).re = -1 := by
    apply eq_or_eq_neg_of_sq_eq_sq
    nlinarith
  have hr := congrArg Zsqrtd.re e
  norm_num [pow_two, Zsqrtd.re_mul] at hr
  have ha := residue x.re
  have hb := residue x.im
  ring_nf at hr
  simp only [← sq] at ha hb
  omega
