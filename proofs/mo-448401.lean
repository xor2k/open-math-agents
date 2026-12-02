import OMAStatements.S_mo_448401

private theorem coordinate_zpow {G : Type} [Group G] (f : G → ℤ)
    (hf : ∀ g h, f (g * h) = f g + f h) (g : G) (n : ℤ) :
    f (g ^ n) = f g * n := by
  have hzero : f 1 = 0 := by
    have := hf 1 1
    rw [one_mul] at this
    omega
  let F : G →* Multiplicative ℤ :=
    { toFun := fun g => Multiplicative.ofAdd (f g)
      map_one' := hzero
      map_mul' := hf }
  exact (congrArg Multiplicative.toAdd (map_zpow F g n)).trans
    (Int.toAdd_zpow (F g) n)

theorem OMA.solution : type_of% @OMA.S_mo_448401.main := by
  intro G _ e hmul
  rintro ⟨H₁, H₂, ⟨r₁, hmem₁, hfix₁⟩, ⟨r₂, hmem₂, hfix₂⟩, h₁, h₁₂, h₂⟩
  let a (g : G) := (e g).1
  let b (g : G) := (e g).2.1
  let c (g : G) := (e g).2.2
  have ha (g h : G) : a (g * h) = a g + a h := congrArg Prod.fst (hmul g h)
  have hb (g h : G) : b (g * h) = b g + b h :=
    congrArg (fun p : ℤ × ℤ × ℤ => p.2.1) (hmul g h)
  have hone : e (1 : G) = (0, 0, 0) := by
    have h := hmul (1 : G) (e.symm (0, 0, 0))
    simpa using h.symm
  let z : Multiplicative ℤ →* G :=
    { toFun := fun t => e.symm (0, 0, t.toAdd)
      map_one' := e.injective (by simpa using hone.symm)
      map_mul' := fun t u => e.injective (by
        change e (e.symm (0, 0, (t * u).toAdd)) =
          e (e.symm (0, 0, t.toAdd) * e.symm (0, 0, u.toAdd))
        simp [hmul]) }
  let Z (t : ℤ) := z (Multiplicative.ofAdd t)
  have hz (t : ℤ) : e (Z t) = (0, 0, t) := e.apply_symm_apply _
  have hz_inj : Function.Injective Z := by
    intro t u h
    have he := congrArg e h
    rw [hz, hz] at he
    exact congrArg (fun p : ℤ × ℤ × ℤ => p.2.2) he
  have hz_zero : Z 0 = 1 := z.map_one
  have hz_pow (t n : ℤ) : Z (t * n) = (Z t) ^ n := by
    rw [← map_zpow]
    exact congrArg z (Int.toAdd_zpow (Multiplicative.ofAdd t) n).symm
  have factor (g h : G) (hA : a g = a h) (hB : b g = b h) :
      g = Z (c g - c h) * h := by
    apply e.injective
    rw [hmul, hz]
    change (a g, b g, c g) = (0 + a h, 0 + b h, c g - c h + c h + 0 * b h)
    simp [hA, hB]
  let det (g h : G) := a g * b h - a h * b g
  have swap (g h : G) : g * h = Z (det g h) * (h * g) := by
    apply e.injective
    rw [hmul g h, hmul (Z _) (h * g), hz, hmul h g]
    change (a g + a h, b g + b h, c g + c h + a g * b h) =
      (0 + (a h + a g), 0 + (b h + b g), det g h + (c h + c g + a h * b g) +
        0 * (b h + b g))
    simp only [zero_add, zero_mul, add_zero, Prod.mk.injEq, det]
    exact ⟨add_comm _ _, add_comm _ _, by ring⟩
  have map_det (r : G →* G) (g h : G) :
      r (Z (det g h)) = Z (det (r g) (r h)) := by
    apply mul_right_cancel (b := r h * r g)
    calc
      r (Z (det g h)) * (r h * r g) = r (Z (det g h) * (h * g)) := by simp
      _ = r (g * h) := congrArg r (swap g h).symm
      _ = r g * r h := map_mul _ _ _
      _ = Z (det (r g) (r h)) * (r h * r g) := swap _ _
  let x := e.symm (1, 0, 0)
  let y := e.symm (0, 1, 0)
  have hxy : det x y = 1 := by simp [det, x, y, a, b]
  let d := det (r₂ x) (r₂ y)
  have map_center (t : ℤ) : r₂ (Z t) = Z (d * t) := by
    have hgen : r₂ (Z 1) = Z d := by simpa only [hxy] using map_det r₂ x y
    calc
      r₂ (Z t) = r₂ ((Z 1) ^ t) := by rw [← hz_pow, one_mul]
      _ = (Z d) ^ t := by rw [map_zpow, hgen]
      _ = Z (d * t) := (hz_pow d t).symm
  -- A proper retraction has a nonidentity kernel element.
  obtain ⟨g, -, hg⟩ := Set.exists_of_ssubset h₂
  let k := g * (r₂ g)⁻¹
  have hk : r₂ k = 1 := by simp [k, hfix₂ _ (hmem₂ _)]
  have hk_ne : k ≠ 1 := by
    intro h
    have : g = r₂ g := mul_inv_eq_one.mp h
    exact hg (this ▸ hmem₂ g)
  -- If the central generator survives, the kernel commutes with both horizontal generators.
  have hd : d = 0 := by
    by_contra hd_ne
    have hdet (w : G) : det k w = 0 := by
      have h := map_det r₂ k w
      rw [hk, map_center] at h
      have hdw : det 1 (r₂ w) = 0 := by simp [det, a, b, hone]
      rw [hdw] at h
      exact (mul_eq_zero.mp (hz_inj h)).resolve_left hd_ne
    have hA : a k = a (1 : G) := by
      simpa [det, a, b, hone, y] using hdet y
    have hB : b k = b (1 : G) := by
      simpa [det, a, b, hone, x] using hdet x
    have h := factor k 1 hA hB
    rw [mul_one] at h
    have hzero : d * (c k - c 1) = 0 := by
      rw [h, map_center] at hk
      exact hz_inj (hk.trans hz_zero.symm)
    exact hk_ne (by rw [h, (mul_eq_zero.mp hzero).resolve_left hd_ne, hz_zero])
  have hkill (t : ℤ) : r₂ (Z t) = 1 := by rw [map_center, hd, zero_mul, hz_zero]
  have proj_inj {g h : G} (hg : g ∈ H₂) (hh : h ∈ H₂)
      (hA : a g = a h) (hB : b g = b h) : g = h := by
    have hgh := congrArg r₂ (factor g h hA hB)
    simpa only [map_mul, hkill, one_mul, hfix₂ _ hg, hfix₂ _ hh] using hgh
  have det_zero {g h : G} (hg : g ∈ H₂) (hh : h ∈ H₂) : det g h = 0 := by
    have h := map_det r₂ g h
    rw [hfix₂ g hg, hfix₂ _ hh, hkill] at h
    exact hz_inj (h.symm.trans hz_zero.symm)
  obtain ⟨u, hu, hu_ne⟩ := Set.exists_of_ssubset h₁
  have hu₂ := h₁₂.le hu
  have hu_nonzero : a u ≠ 0 ∨ b u ≠ 0 := by
    by_contra! h
    exact hu_ne (Subgroup.mem_bot.mpr (proj_inj hu₂ H₂.one_mem
      (by simpa [a, hone] using h.1) (by simpa [b, hone] using h.2)))
  apply h₁₂.not_ge
  intro v hv
  let w := v * (r₁ v)⁻¹
  have hw : w ∈ H₂ := H₂.mul_mem hv (H₂.inv_mem (h₁₂.le (hmem₁ v)))
  have hrw : r₁ w = 1 := by simp [w, hfix₁ _ (hmem₁ _)]
  have hdet : a u * b w = a w * b u := sub_eq_zero.mp (det_zero hu₂ hw)
  -- Proportional horizontal coordinates give equal powers in the retract.
  have w_eq_one (p q : ℤ) (hq : q ≠ 0)
      (hA : a u * p = a w * q) (hB : b u * p = b w * q) : w = 1 := by
    have hpow : u ^ p = w ^ q := proj_inj (H₂.zpow_mem hu₂ p) (H₂.zpow_mem hw q)
      (by simpa only [coordinate_zpow a ha] using hA)
      (by simpa only [coordinate_zpow b hb] using hB)
    have hu_pow : u ^ p = 1 := by
      simpa only [map_zpow, hfix₁ u hu, hrw, one_zpow] using congrArg r₁ hpow
    have hw_pow : w ^ q = 1 := hpow.symm.trans hu_pow
    have hA₀ : a w * q = 0 := by
      simpa [coordinate_zpow a ha, a, hone] using congrArg a hw_pow
    have hB₀ : b w * q = 0 := by
      simpa [coordinate_zpow b hb, b, hone] using congrArg b hw_pow
    exact proj_inj hw H₂.one_mem
      (by simpa [a, hone] using (mul_eq_zero.mp hA₀).resolve_right hq)
      (by simpa [b, hone] using (mul_eq_zero.mp hB₀).resolve_right hq)
  have hw_one : w = 1 := by
    rcases hu_nonzero with hA | hB
    · apply w_eq_one (a w) (a u) hA (mul_comm _ _)
      calc
        b u * a w = a w * b u := mul_comm _ _
        _ = a u * b w := hdet.symm
        _ = b w * a u := mul_comm _ _
    · exact w_eq_one (b w) (b u) hB hdet (mul_comm _ _)
  have : v = r₁ v := mul_inv_eq_one.mp hw_one
  exact this ▸ hmem₁ v
