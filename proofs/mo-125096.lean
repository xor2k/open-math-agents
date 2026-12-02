import OMAStatements.S_mo_125096
import Mathlib


namespace OMA.S_mo_125096.Aux

/-- the inverse map -/
noncomputable def gmap (d : ℕ) (s κ : ℝ) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun v := fun j => (v j - κ * ∑ i, v i) / (1 - s)
  map_add' v w := by
    funext j; simp only [Pi.add_apply, Finset.sum_add_distrib]; ring
  map_smul' a v := by
    funext j; simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply]; ring

noncomputable def fmap (d : ℕ) (s : ℝ) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun c := fun j => s * ∑ i, c i + (1 - s) * c j
  map_add' v w := by
    funext j; simp only [Pi.add_apply, Finset.sum_add_distrib]; ring
  map_smul' a v := by
    funext j; simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply]; ring

theorem sum_g (d : ℕ) (s κ : ℝ) (hs : s ≠ 1) (v : Fin d → ℝ) :
    ∑ j, gmap d s κ v j = ((∑ i, v i) - d * κ * ∑ i, v i) / (1 - s) := by
  have : (1 - s) ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
  simp only [gmap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← Finset.sum_div, Finset.sum_sub_distrib]
  simp [Finset.sum_const]
  ring

theorem sum_f (d : ℕ) (s : ℝ) (c : Fin d → ℝ) :
    ∑ j, fmap d s c j = (s * d + (1 - s)) * ∑ i, c i := by
  simp only [fmap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp [Finset.sum_const]
  ring

theorem gf (d : ℕ) (s κ : ℝ) (hs : s ≠ 1) (hκ : κ * (s * d + (1 - s)) = s) (c : Fin d → ℝ) :
    gmap d s κ (fmap d s c) = c := by
  have h1 : (1 - s) ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
  funext j
  have e1 : gmap d s κ (fmap d s c) j = (fmap d s c j - κ * ∑ i, fmap d s c i) / (1 - s) := rfl
  rw [e1, sum_f]
  have e2 : fmap d s c j = s * ∑ i, c i + (1 - s) * c j := rfl
  rw [e2]
  field_simp
  linear_combination (-(∑ i, c i)) * hκ

theorem fg (d : ℕ) (s κ : ℝ) (hs : s ≠ 1) (hκ : κ * (s * d + (1 - s)) = s) (v : Fin d → ℝ) :
    fmap d s (gmap d s κ v) = v := by
  have h1 : (1 - s) ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
  funext j
  have e2 : fmap d s (gmap d s κ v) j = s * ∑ i, gmap d s κ v i + (1 - s) * gmap d s κ v j := rfl
  rw [e2, sum_g d s κ hs]
  have e1 : gmap d s κ v j = (v j - κ * ∑ i, v i) / (1 - s) := rfl
  rw [e1]
  field_simp
  linear_combination (-(∑ i, v i)) * hκ

noncomputable def eqv (d : ℕ) (s κ : ℝ) (hs : s ≠ 1) (hκ : κ * (s * d + (1 - s)) = s) :
    (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
  LinearEquiv.ofLinearMap (gmap d s κ) (fmap d s)
    (LinearMap.ext fun c => gf d s κ hs hκ c) (LinearMap.ext fun v => fg d s κ hs hκ v)


theorem bound (d : ℕ) (s κ : ℝ) (hd : 2 ≤ d) (hs0 : 0 < s) (hs1 : s < 1) (hκ0 : 0 ≤ κ)
    (hκ : κ * (s * d + (1 - s)) = s) (h3 : 3 * d * κ ≤ 1) (v : Fin d → ℝ)
    (hv : ∀ j, 0 ≤ v j ∧ v j ≤ 1) :
    ∑ j, |gmap d s κ v j| ≤ d * (1 - d * κ) / (1 - s) := by
  have h1 : (0:ℝ) < 1 - s := by linarith
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  set V := ∑ i, v i with hV
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun i _ => (hv i).1
  have hVd : V ≤ d := by
    have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => (hv i).2)
    simpa [hV] using this
  set u := κ * V with hu
  have hu0 : 0 ≤ u := mul_nonneg hκ0 hV0
  have hu1 : u ≤ 1 := by nlinarith
  have term : ∀ j, |gmap d s κ v j| ≤ (v j - u + 2 * u * (1 - v j)) / (1 - s) := by
    intro j
    have e1 : gmap d s κ v j = (v j - u) / (1 - s) := rfl
    rw [e1, abs_div, abs_of_pos h1]
    apply div_le_div_of_nonneg_right _ h1.le
    obtain ⟨a, b⟩ := hv j
    rcases le_total u (v j) with h | h
    · rw [abs_of_nonneg (by linarith)]; nlinarith
    · rw [abs_of_nonpos (by linarith)]; nlinarith
  calc ∑ j, |gmap d s κ v j| ≤ ∑ j, (v j - u + 2 * u * (1 - v j)) / (1 - s) :=
        Finset.sum_le_sum fun j _ => term j
    _ = (V - d * u + 2 * u * (d - V)) / (1 - s) := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        simp [← Finset.mul_sum, Finset.sum_sub_distrib, hV, Finset.sum_const]
    _ ≤ d * (1 - d * κ) / (1 - s) := by
        apply div_le_div_of_nonneg_right _ h1.le
        have hk : (0:ℝ) ≤ d - V := by linarith
        have key : 0 ≤ (d - V) * (1 - d * κ - 2 * κ * V) := by
          apply mul_nonneg hk
          nlinarith
        rw [hu]
        nlinarith

end OMA.S_mo_125096.Aux

theorem OMA.solution : type_of% @OMA.S_mo_125096.main := by
  intro d hd
  constructor
  · intro h2
    open OMA.S_mo_125096.Aux in
    have hd' : (2:ℝ) ≤ d := by exact_mod_cast h2
    have hdpos : (0:ℝ) < d := by linarith
    set s : ℝ := 1 / (3 * d) with hs
    have hs0 : 0 < s := by positivity
    have hs1 : s < 1 := by rw [hs, div_lt_one (by positivity)]; linarith
    set t : ℝ := s * d + (1 - s) with ht
    have ht1 : 1 ≤ t := by nlinarith
    have htpos : 0 < t := by linarith
    set κ : ℝ := s / t with hκdef
    have hκ0 : 0 ≤ κ := by positivity
    have hκ : κ * (s * d + (1 - s)) = s := by
      rw [← ht, hκdef]; field_simp
    have hκs : κ ≤ s := by
      rw [hκdef, div_le_iff₀ htpos]; nlinarith
    have h3 : 3 * d * κ ≤ 1 := by
      have : 3 * (d:ℝ) * s = 1 := by rw [hs]; field_simp
      nlinarith
    have hs1' : s ≠ 1 := hs1.ne
    let e := eqv d s κ hs1' hκ
    refine ⟨Module.Basis.ofEquivFun e, d * (1 - d * κ) / (1 - s), ?_, ?_, ?_⟩
    · have h1 : (0:ℝ) < 1 - s := by linarith
      rw [div_lt_iff₀ h1]
      have : s < d * κ := by
        have : κ * t = s := hκ
        nlinarith
      nlinarith
    · intro i j
      rw [Module.Basis.coe_ofEquivFun]
      show 0 ≤ e.symm (Pi.single i 1) j ∧ e.symm (Pi.single i 1) j ≤ 1
      have : e.symm (Pi.single i 1) j = s * ∑ k, (Pi.single i 1 : Fin d → ℝ) k + (1 - s) * (Pi.single i 1 : Fin d → ℝ) j := rfl
      rw [this]
      simp only [Finset.sum_pi_single', Finset.mem_univ, if_true]
      by_cases hij : j = i
      · subst hij; simp
      · simp [hij]; constructor <;> nlinarith
    · intro v hv
      have := bound d s κ h2 hs0 hs1 hκ0 hκ h3 v hv
      have e2 : ∀ i, (Module.Basis.ofEquivFun e).repr v i = gmap d s κ v i := fun i => rfl
      simpa [e2] using this
  · rintro ⟨b, w, hw, hb, hbd⟩
    by_contra hlt
    have hd1 : d = 1 := by omega
    subst hd1
    have hv : ∀ j : Fin 1, 0 ≤ (fun _ => (1:ℝ)) j ∧ (fun _ => (1:ℝ)) j ≤ 1 := fun j => ⟨by simp, by simp⟩
    have h1 := hbd _ hv
    have h2 := congrFun (b.sum_repr (fun _ : Fin 1 => (1:ℝ))) 0
    simp [Fin.sum_univ_one] at h1 h2
    have h3 := hb 0 0
    have : 1 ≤ |b.repr (fun _ => (1:ℝ)) 0| := by
      have h5 := congrArg abs h2
      rw [abs_mul, abs_of_nonneg h3.1, abs_one] at h5
      nlinarith [abs_nonneg (b.repr (fun _ => (1:ℝ)) 0)]
    simp at hw
    linarith
