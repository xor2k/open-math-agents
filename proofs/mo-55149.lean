import OMAStatements.S_mo_55149

open OMA.S_mo_55149

namespace Mo55149

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

lemma mul_unit (x : A L) : mulA x (e1 L) = x := by
  rcases x with ⟨⟨a, b⟩, l⟩
  simp [mulA, e1]

lemma unit_mul (x : A L) : mulA (e1 L) x = x := by
  rcases x with ⟨⟨a, b⟩, l⟩
  simp [mulA, e1]

lemma fix_e1 (φ : AlgAut L) : φ.toLinEquiv (e1 L) = e1 L := by
  obtain ⟨x, hx⟩ := φ.toLinEquiv.surjective (e1 L)
  calc
    φ.toLinEquiv (e1 L) = mulA (e1 L) (φ.toLinEquiv (e1 L)) :=
      (unit_mul _).symm
    _ = φ.toLinEquiv (mulA x (e1 L)) := by rw [φ.map_mul', hx]
    _ = e1 L := by rw [mul_unit, hx]

lemma square_zero_coords (x : A L) (h : mulA x x = 0) : x = inl x.2 := by
  rcases x with ⟨⟨a, b⟩, l⟩
  have ha : a * a = 0 := congrArg (fun z : A L => z.1.1) h
  have ha0 : a = 0 := (mul_eq_zero.mp ha).elim id id
  subst a
  have hb : b * b = 0 := by
    simpa [mulA] using congrArg (fun z : A L => z.1.2) h
  have hb0 : b = 0 := (mul_eq_zero.mp hb).elim id id
  subst b
  rfl

lemma inl_square_zero (l : L) : mulA (inl l) (inl l) = 0 := by
  simp [mulA, inl]

lemma map_inl (φ : AlgAut L) (l : L) :
    φ.toLinEquiv (inl l) = inl (φ.toLinEquiv (inl l)).2 := by
  apply square_zero_coords
  rw [← φ.map_mul', inl_square_zero, map_zero]

lemma fix_e2 [Nontrivial L] (φ : AlgAut L) :
    φ.toLinEquiv (e2 L) = e2 L := by
  obtain ⟨l, hl⟩ := exists_ne (0 : L)
  have hne : (φ.toLinEquiv (inl l)).2 ≠ 0 := by
    intro hz
    have hh := map_inl φ l
    rw [hz] at hh
    have hzero : φ.toLinEquiv (inl l) = φ.toLinEquiv 0 := by
      rw [map_zero]
      exact hh
    exact hl (congrArg Prod.snd (φ.toLinEquiv.injective hzero))
  generalize he : φ.toLinEquiv (e2 L) = y
  rcases y with ⟨⟨a, b⟩, m⟩
  have hid : mulA ((a, b), m) ((a, b), m) = ((a, b), m) := by
    rw [← he, ← φ.map_mul']
    congr 1
    norm_num [mulA, e2]
  have haa : a * a = a := congrArg (fun z : A L => z.1.1) hid
  have ha01 : a * (a - 1) = 0 := by nlinarith
  have hmm : a • m + a • m = m := by
    simpa [mulA] using congrArg (fun z : A L => z.2) hid
  have hm : m = 0 := by
    rcases mul_eq_zero.mp ha01 with ha | ha
    · simpa [ha] using hmm.symm
    · have ha1 : a = 1 := sub_eq_zero.mp ha
      apply add_left_cancel (a := m)
      simpa [ha1] using hmm
  subst m
  have hmul : mulA (φ.toLinEquiv (e2 L)) (φ.toLinEquiv (inl l)) = 0 := by
    rw [← φ.map_mul']
    simp [mulA, e2, inl]
  have ha_mul : a • (φ.toLinEquiv (inl l)).2 = 0 := by
    rw [he, map_inl φ l] at hmul
    simpa [mulA, inl] using congrArg (fun z : A L => z.2) hmul
  have ha : a = 0 := (smul_eq_zero.mp ha_mul).resolve_right hne
  subst a
  have hb : b * b = b := by
    simpa [mulA] using congrArg (fun z : A L => z.1.2) hid
  have hb0 : b * (b - 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hb0 with hz | ho
  · subst b
    have hz : φ.toLinEquiv (e2 L) = φ.toLinEquiv 0 := by
      rw [map_zero]
      exact he
    have hh := congrArg (fun z : A L => z.1.2) (φ.toLinEquiv.injective hz)
    norm_num [e2] at hh
  · have hb1 : b = 1 := sub_eq_zero.mp ho
    subst b
    rfl

lemma symm_map_inl (φ : AlgAut L) (l : L) :
    φ.toLinEquiv.symm (inl l) = inl (φ.toLinEquiv.symm (inl l)).2 := by
  apply square_zero_coords
  apply φ.toLinEquiv.injective
  rw [φ.map_mul', LinearEquiv.apply_symm_apply, inl_square_zero, map_zero]

lemma mul_inl (l m : L) : mulA (inl l) (inl m) = inl ⁅l, m⁆ := by
  simp [mulA, inl]

def restrictLie (φ : AlgAut L) : L ≃ₗ⁅ℝ⁆ L where
  toFun l := (φ.toLinEquiv (inl l)).2
  invFun l := (φ.toLinEquiv.symm (inl l)).2
  left_inv l := by
    change (φ.toLinEquiv.symm (inl (φ.toLinEquiv (inl l)).2)).2 = l
    rw [← map_inl φ l, LinearEquiv.symm_apply_apply]
    rfl
  right_inv l := by
    change (φ.toLinEquiv (inl (φ.toLinEquiv.symm (inl l)).2)).2 = l
    rw [← symm_map_inl φ l, LinearEquiv.apply_symm_apply]
    rfl
  map_add' l m := by
    have h : inl (l + m) = inl l + inl m := by simp [inl, Prod.mk_add_mk]
    rw [h, map_add]
    rfl
  map_smul' a l := by
    have h : inl (a • l) = a • inl l := by simp [inl, Prod.smul_mk]
    rw [h, map_smul]
    rfl
  map_lie' := by
    intro l m
    have h := φ.map_mul' (inl l) (inl m)
    nth_rw 1 [mul_inl] at h
    rw [map_inl φ l, map_inl φ m, mul_inl] at h
    exact congrArg Prod.snd h

lemma map_restrictLie (φ : AlgAut L) (l : L) :
    φ.toLinEquiv (inl l) = inl (restrictLie φ l) :=
  map_inl φ l

def extendLie (ψ : L ≃ₗ⁅ℝ⁆ L) : AlgAut L where
  toLinEquiv := (LinearEquiv.refl ℝ (ℝ × ℝ)).prodCongr ψ.toLinearEquiv
  map_mul' := by
    rintro ⟨⟨a, b⟩, l⟩ ⟨⟨c, d⟩, m⟩
    change
      ((a * c, a * d + b * c + b * d), ψ (a • m + c • l + ⁅l, m⁆)) =
      ((a * c, a * d + b * c + b * d), a • ψ m + c • ψ l + ⁅ψ l, ψ m⁆)
    rw [map_add, map_add, map_smul, map_smul]
    rw [ψ.map_lie]

lemma extend_inl (ψ : L ≃ₗ⁅ℝ⁆ L) (l : L) :
    (extendLie ψ).toLinEquiv (inl l) = inl (ψ l) :=
  rfl

lemma restrict_extend (ψ : L ≃ₗ⁅ℝ⁆ L) : restrictLie (extendLie ψ) = ψ := by
  ext l
  rfl

lemma coords (a b : ℝ) (l : L) :
    ((a, b), l) = a • e1 L + b • e2 L + inl l := by
  simp [e1, e2, inl, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]

lemma algAut_ext (φ ψ : AlgAut L)
    (h1 : φ.toLinEquiv (e1 L) = ψ.toLinEquiv (e1 L))
    (h2 : φ.toLinEquiv (e2 L) = ψ.toLinEquiv (e2 L))
    (hL : ∀ l, φ.toLinEquiv (inl l) = ψ.toLinEquiv (inl l)) :
    φ = ψ := by
  have h : φ.toLinEquiv = ψ.toLinEquiv := by
    apply LinearEquiv.ext
    intro x
    rcases x with ⟨⟨a, b⟩, l⟩
    rw [coords a b l]
    simp only [map_add, map_smul, h1, h2, hL]
  cases φ
  cases ψ
  cases h
  rfl

lemma extend_restrict [Nontrivial L] (φ : AlgAut L) :
    extendLie (restrictLie φ) = φ := by
  apply algAut_ext
  · rw [fix_e1, fix_e1]
  · rw [fix_e2, fix_e2]
  · intro l
    rw [extend_inl, map_restrictLie φ l]

def autEquiv [Nontrivial L] : AlgAut L ≃ (L ≃ₗ⁅ℝ⁆ L) where
  toFun := restrictLie
  invFun := extendLie
  left_inv := extend_restrict
  right_inv := restrict_extend

end Mo55149

theorem OMA.solution : type_of% @OMA.S_mo_55149.main := by
  intro L _ _ _
  let e : AlgAut L ≃ (L ≃ₗ⁅ℝ⁆ L) := Mo55149.autEquiv
  refine ⟨e, ?_, ?_, ?_⟩
  · intro φ ψ
    ext l
    change Mo55149.restrictLie (AlgAut.comp φ ψ) l =
      Mo55149.restrictLie ψ (Mo55149.restrictLie φ l)
    have h := Mo55149.map_restrictLie (AlgAut.comp φ ψ) l
    change ψ.toLinEquiv (φ.toLinEquiv (inl l)) = _ at h
    rw [Mo55149.map_restrictLie φ l, Mo55149.map_restrictLie ψ] at h
    exact (congrArg Prod.snd h).symm
  · intro φ
    exact ⟨Mo55149.fix_e1 φ, Mo55149.fix_e2 φ⟩
  · intro ψ
    refine ⟨e.symm ψ, ⟨e.apply_symm_apply ψ, ?_⟩, ?_⟩
    · exact Mo55149.extend_inl ψ
    · intro φ h
      exact e.injective (h.1.trans (e.apply_symm_apply ψ).symm)
