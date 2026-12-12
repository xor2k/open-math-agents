import OMAStatements.S_mo_161453

namespace OMA.S_mo_161453_Proof

open OMA.S_mo_161453

private lemma energy_eq (y : V) : 2 * energy y = y.1 ^ 2 + y.2 ^ 2 := by
  unfold energy dot
  ring

private lemma energy_pos (y : V) (hy : y ≠ 0) : 0 < 2 * energy y := by
  rw [energy_eq]
  by_cases h₁ : y.1 = 0
  · have h₂ : y.2 ≠ 0 := fun h₂ => hy (Prod.ext h₁ h₂)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h₂)
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h₁) (sq_nonneg _)

private lemma det_eq (y : V) (u v : ℝ) : detG y u v = u * radial y u v := by
  unfold detG radial energy
  ring

private lemma G_H (y : V) (u v : ℝ) (h : detG y u v ≠ 0) (a : V) :
    G y u v (H y u v a) = a := by
  apply Prod.ext <;> simp only [G, H, dot] <;> field_simp [h] <;> unfold detG dot <;> ring

private lemma H_G (y : V) (u v : ℝ) (h : detG y u v ≠ 0) (a : V) :
    H y u v (G y u v a) = a := by
  apply Prod.ext <;> simp only [G, H, dot] <;> field_simp [h] <;> unfold detG dot <;> ring

private lemma G_sym (y : V) (u v : ℝ) (a b : V) :
    dot (G y u v a) b = dot (G y u v b) a := by
  unfold G dot
  ring

private lemma H_sym (y : V) (u v : ℝ) (a b : V) :
    dot (H y u v a) b = dot (H y u v b) a := by
  unfold H dot
  ring

private lemma dot_swap (a b : V) : dot a b = dot b a := by
  unfold dot
  ring

private lemma dot_neg_left (a b : V) : dot (-a) b = -dot a b := by
  simp [dot]
  ring

private lemma dot_neg_neg (a b : V) : dot (-a) (-b) = dot a b := by
  simp [dot]

private lemma G_neg (y : V) (u v : ℝ) (a : V) :
    G y u v (-a) = -G y u v a := by
  apply Prod.ext <;> simp [G, dot] <;> ring

private lemma dot_G_pos (y : V) (u v : ℝ) (hu : 0 < u) (hr : 0 < radial y u v)
    (a : V) (ha : a ≠ 0) : 0 < dot (G y u v a) a := by
  have ha' : 0 < a.1 ^ 2 + a.2 ^ 2 := energy_eq a ▸ energy_pos a ha
  have hform : dot (G y u v a) a =
      u * (a.1 ^ 2 + a.2 ^ 2) + v * (dot y a) ^ 2 := by
    unfold G dot
    ring
  rw [hform]
  by_cases hv : 0 ≤ v
  · exact add_pos_of_pos_of_nonneg (mul_pos hu ha') (mul_nonneg hv (sq_nonneg _))
  · have hc : (dot y a) ^ 2 ≤ (y.1 ^ 2 + y.2 ^ 2) * (a.1 ^ 2 + a.2 ^ 2) := by
      unfold dot
      nlinarith [sq_nonneg (y.1 * a.2 - y.2 * a.1)]
    have hm := mul_le_mul_of_nonpos_left hc (le_of_lt (lt_of_not_ge hv))
    have hr' : 0 < u + (y.1 ^ 2 + y.2 ^ 2) * v := by
      simpa only [radial, energy_eq] using hr
    nlinarith only [hm, mul_pos hr' ha']

private lemma dot_H_pos (y : V) (u v : ℝ) (hu : 0 < u) (hr : 0 < radial y u v)
    (a : V) (ha : a ≠ 0) : 0 < dot (H y u v a) a := by
  have hdet : detG y u v ≠ 0 := by
    rw [det_eq]
    exact (mul_pos hu hr).ne'
  have hb : H y u v a ≠ 0 := by
    intro h
    apply ha
    rw [← G_H y u v hdet a, h]
    simp [G, dot]
  have h := dot_G_pos y u v hu hr _ hb
  rwa [G_H y u v hdet a, dot_swap a] at h

private lemma coord1 (y a : V) :
    HasDerivAt (fun s : ℝ => (y + s • a).1) a.1 0 := by
  simpa [smul_eq_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const a.1).const_add y.1

private lemma coord2 (y a : V) :
    HasDerivAt (fun s : ℝ => (y + s • a).2) a.2 0 := by
  simpa [smul_eq_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const a.2).const_add y.2

private lemma energy_deriv (y a : V) :
    HasDerivAt (fun s : ℝ => energy (y + s • a)) (dot y a) 0 := by
  have h₁ := coord1 y a
  have h₂ := coord2 y a
  have h := ((h₁.mul h₁).add (h₂.mul h₂)).div_const 2
  have he : (a.1 * y.1 + y.1 * a.1 + (a.2 * y.2 + y.2 * a.2)) / 2 = dot y a := by
    unfold dot
    ring
  simpa only [energy, dot, zero_smul, add_zero, Pi.add_apply, Pi.mul_apply, show
    (a.1 * y.1 + y.1 * a.1 + (a.2 * y.2 + y.2 * a.2)) / 2 =
      y.1 * a.1 + y.2 * a.2 from he] using h

private lemma profile_deriv (f : ℝ → ℝ) (y a : V) (d : ℝ)
    (hf : HasDerivAt f d (energy y)) :
    HasDerivAt (fun s : ℝ => f (energy (y + s • a))) (d * dot y a) 0 := by
  have hf' : HasDerivAt f d (energy (y + (0 : ℝ) • a)) := by
    simpa only [zero_smul, add_zero] using hf
  exact hf'.comp 0 (energy_deriv y a)

private lemma along_column (f g : ℝ → ℝ) (y a b : V) (d e : ℝ)
    (hf : HasDerivAt f d (energy y)) (hg : HasDerivAt g e (energy y)) :
    along (column f g b) y a =
      ((d * dot y a) * b.1 +
          ((e * dot y a * dot y b + g (energy y) * dot a b) * y.1 +
            g (energy y) * dot y b * a.1),
       (d * dot y a) * b.2 +
          ((e * dot y a * dot y b + g (energy y) * dot a b) * y.2 +
            g (energy y) * dot y b * a.2)) := by
  have hf₀ := profile_deriv f y a d hf
  have hg₀ := profile_deriv g y a e hg
  have h₁ := coord1 y a
  have h₂ := coord2 y a
  have hb : HasDerivAt (fun s : ℝ => dot (y + s • a) b) (dot a b) 0 :=
    (h₁.mul_const b.1).add (h₂.mul_const b.2)
  have hc₁ := (hf₀.mul_const b.1).add ((hg₀.mul hb).mul h₁)
  have hc₂ := (hf₀.mul_const b.2).add ((hg₀.mul hb).mul h₂)
  unfold along
  simpa only [column, G, zero_smul, add_zero, Pi.add_apply, Pi.mul_apply] using (hc₁.prodMk hc₂).deriv

private lemma bracket_eq (f g : ℝ → ℝ) (y : V) (d e : ℝ)
    (hf : HasDerivAt f d (energy y)) (hg : HasDerivAt g e (energy y)) :
    bracket f g y =
      (-y.2 * (d * f (energy y) + g (energy y) * (2 * energy y * d - f (energy y))),
        y.1 * (d * f (energy y) + g (energy y) * (2 * energy y * d - f (energy y)))) := by
  unfold bracket
  rw [along_column f g y (column f g (1, 0) y) (0, 1) d e hf hg,
    along_column f g y (column f g (0, 1) y) (1, 0) d e hf hg]
  apply Prod.ext <;> simp [column, G, energy_eq, dot] <;> ring

private lemma pair_zero (y : V) (s : ℝ) :
    (-y.2 * s, y.1 * s) = (0 : V) ↔ y = 0 ∨ s = 0 := by
  constructor
  · intro h
    by_cases hs : s = 0
    · exact Or.inr hs
    · have h₁ : y.1 * s = 0 := congrArg Prod.snd h
      have h₂ : -y.2 * s = 0 := congrArg Prod.fst h
      exact Or.inl (Prod.ext ((mul_eq_zero.mp h₁).resolve_right hs)
        (neg_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_right hs)))
  · rintro (rfl | rfl) <;> apply Prod.ext <;> simp

private lemma chart_deriv (f : ℝ → ℝ) (y a : V) (d : ℝ)
    (hf : HasDerivAt f d (energy y)) (hu : f (energy y) ≠ 0)
    (hn : 2 * energy y * d - f (energy y) ≠ 0)
    (hdet : detG y (f (energy y)) (prescription (energy y) (f (energy y)) d) ≠ 0) :
    HasDerivAt (fun s : ℝ => imag f (y + s • a))
      (H y (f (energy y)) (prescription (energy y) (f (energy y)) d) a) 0 := by
  let u := f (energy y)
  let v := prescription (energy y) u d
  let b : V := ((a.1 * u - y.1 * (d * dot y a)) / u ^ 2,
    (a.2 * u - y.2 * (d * dot y a)) / u ^ 2)
  have hGb : G y u v b = a := by
    have hn' : 2 * energy y * d - u ≠ 0 := hn
    have hu' : u ≠ 0 := hu
    apply Prod.ext <;> simp only [G, b, v, prescription, dot] <;>
      generalize hk : 2 * energy y * d - u = k at hn' ⊢ <;>
      field_simp [hn', hu'] <;> rw [← hk, energy_eq] <;> ring
  have hb : H y u v a = b := by
    rw [← hGb, H_G y u v hdet b]
  change HasDerivAt _ (H y u v a) 0
  rw [hb]
  have h := profile_deriv f y a d hf
  have hf₀ : f (energy (y + (0 : ℝ) • a)) ≠ 0 := by
    simpa only [zero_smul, add_zero] using hu
  simpa only [imag, b, u, zero_smul, add_zero, Pi.div_apply] using
    (((coord1 y a).div h hf₀).prodMk ((coord2 y a).div h hf₀))

end OMA.S_mo_161453_Proof

open OMA.S_mo_161453 OMA.S_mo_161453_Proof in
theorem OMA.solution : type_of% @OMA.S_mo_161453.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y u v hu hr
    have hdet : 0 < detG y u v := by
      rw [det_eq]
      exact mul_pos hu hr
    refine ⟨hdet, fun a => ⟨G_H y u v hdet.ne' a, H_G y u v hdet.ne' a⟩, ?_, ?_⟩
    · intro a ha
      unfold metric
      by_cases h₁ : a.1 = 0
      · have h₂ : a.2 ≠ 0 := fun h₂ => ha (Prod.ext h₁ h₂)
        simpa [h₁, G, dot] using dot_H_pos y u v hu hr a.2 h₂
      · have h₂ : 0 ≤ dot (H y u v a.2) a.2 := by
          by_cases h : a.2 = 0
          · simp [h, H, dot]
          · exact (dot_H_pos y u v hu hr a.2 h).le
        exact add_pos_of_pos_of_nonneg (dot_G_pos y u v hu hr a.1 h₁) h₂
    · intro a b
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [metric, G_sym y u v a.1 b.1, H_sym y u v a.2 b.2]
      · change (-H y u v (G y u v a.1), G y u v (-H y u v a.2)) = (-a.1, -a.2)
        rw [H_G y u v hdet.ne', G_neg, G_H y u v hdet.ne']
      · simp only [metric, J, G_neg, G_H y u v hdet.ne', H_G y u v hdet.ne', dot_neg_neg]
        rw [dot_swap a.2, dot_swap a.1, H_sym y u v b.2 a.2, G_sym y u v b.1 a.1,
          add_comm]
      · simp only [metric, J, G_neg, G_H y u v hdet.ne', H_G y u v hdet.ne', dot_neg_left]
        rw [sub_eq_add_neg, add_comm]
  · intro f g y d e hf hg hu
    rw [bracket_eq f g y d e hf hg, pair_zero]
    apply or_congr Iff.rfl
    set u := f (energy y)
    set v := g (energy y)
    set k := 2 * energy y * d - u
    change d * u + v * k = 0 ↔ k ≠ 0 ∧ v = -u * d / k
    constructor
    · intro h
      have hk : k ≠ 0 := by
        intro hk
        have hd : d = 0 := by
          have hdu : d * u = 0 := by simpa [hk] using h
          exact (mul_eq_zero.mp hdu).resolve_right hu.ne'
        dsimp [k] at hk
        simp [hd, hu.ne'] at hk
      refine ⟨hk, (eq_div_iff hk).2 ?_⟩
      linear_combination h
    · rintro ⟨hk, hv⟩
      have h := (eq_div_iff hk).1 hv
      linear_combination h
  · intro f y d v hf hu hn hv
    subst v
    set u := f (energy y)
    let v := prescription (energy y) u d
    have hn' : u - 2 * energy y * d ≠ 0 := by
      intro h
      apply hn
      linarith
    have hr : radial y u v = u ^ 2 / (u - 2 * energy y * d) := by
      dsimp [v, radial, prescription]
      field_simp [hn, hn']; ring
    have hdet : detG y u v ≠ 0 := by
      rw [det_eq, hr]
      exact mul_ne_zero hu.ne' (div_ne_zero (pow_ne_zero _ hu.ne') hn')
    change (0 < radial y u v ↔ _) ∧ _ ∧ Function.Bijective (tangent y u v) ∧ _
    refine ⟨?_, fun a => chart_deriv f y a d hf hu.ne' hn hdet, ?_, ?_⟩
    · rw [hr, div_pos_iff_of_pos_left (sq_pos_of_pos hu), sub_pos]
    · apply Function.bijective_iff_has_inverse.mpr
      refine ⟨fun a : W => (a.1, G y u v a.2), ?_, ?_⟩
      · intro a
        exact Prod.ext rfl (G_H y u v hdet a.2)
      · intro a
        exact Prod.ext rfl (H_G y u v hdet a.2)
    · intro a
      exact Prod.ext rfl (H_G y u v hdet a.1)
  · intro y
    refine ⟨?_, energy_eq y, ?_, ?_⟩
    · simpa using (hasDerivAt_id (energy y)).const_mul 2
    · rintro rfl
      simp [energy_eq]
    · intro hy
      have hp := energy_pos y hy
      have hn : 2 * energy y * 2 - 2 * energy y ≠ 0 := by linarith
      refine ⟨hn, ?_, ?_, ?_⟩
      · exact (div_eq_iff hn).2 (by ring)
      · unfold radial
        linarith
      · unfold radial
        ring
  · intro y
    refine ⟨hasDerivAt_const (energy y) (1 : ℝ), ?_, ?_, ?_, ?_⟩
    · simp [prescription]
    · simp [radial]
    · funext a
      apply Prod.ext <;> simp [J, standard, G, H, detG]
    · intro a b
      simp [metric, G, H, detG, dot]
