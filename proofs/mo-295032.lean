import OMAStatements.S_mo_295032

open OMA.S_mo_295032
open Set

namespace OMA.Mo295032

noncomputable def period : ℂ := 2 * (Real.pi : ℂ) * Complex.I

noncomputable def action (t : ℂ) (y : ℂ × ℂ) : ℂ × ℂ :=
  (Complex.exp t * y.1, Complex.exp ((Real.sqrt 2 : ℂ) * t) * y.2)

def domain : Set (ℂ × ℂ) :=
  ({0} : Set ℂ)ᶜ ×ˢ ({0} : Set ℂ)ᶜ

lemma open_domain : IsOpen domain :=
  isClosed_singleton.isOpen_compl.prod isClosed_singleton.isOpen_compl

lemma holomorphic_action : IsHolAction domain action := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y hy
    simp [action]
  · intro s t y hy
    simp [action, Complex.exp_add, mul_add, mul_assoc]
  · rintro t y ⟨hy₁, hy₂⟩
    exact ⟨mul_ne_zero (Complex.exp_ne_zero _) hy₁, mul_ne_zero (Complex.exp_ne_zero _) hy₂⟩
  · apply Differentiable.differentiableOn
    unfold action
    fun_prop

lemma dense_parameters :
    Dense (range fun p : ℤ × ℤ => (p.1 : ℝ) + (p.2 : ℝ) * Real.sqrt 2) := by
  let q : ℝ → AddCircle (1 : ℝ) := fun x => x
  have hd : DenseRange (fun n : ℤ => n • q (Real.sqrt 2)) := by
    change DenseRange (fun n : ℤ => n • ((Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ)))
    rw [AddCircle.denseRange_zsmul_coe_iff]
    simpa using irrational_sqrt_two
  have hp : Dense (q ⁻¹' range (fun n : ℤ => n • q (Real.sqrt 2))) :=
    QuotientAddGroup.dense_preimage_mk.mpr hd
  apply hp.mono
  rintro r ⟨b, hb⟩
  have he : q ((b : ℝ) * Real.sqrt 2) = q r := by
    simpa [q, zsmul_eq_mul] using hb
  have hm : r - (b : ℝ) * Real.sqrt 2 ∈ AddSubgroup.zmultiples (1 : ℝ) :=
    QuotientAddGroup.eq_iff_sub_mem.mp he.symm
  obtain ⟨a, ha⟩ := hm
  refine ⟨(a, b), ?_⟩
  change (a : ℝ) + (b : ℝ) * Real.sqrt 2 = r
  simp [zsmul_eq_mul] at ha
  linarith

lemma limit_point (y : ℂ × ℂ) : (y.1, -y.2) ∈ closure (orbit action y) := by
  let f : ℝ → ℂ × ℂ := fun r => (y.1, Complex.exp ((r : ℂ) * period) * y.2)
  have hc : Continuous f := by fun_prop
  have hs : f '' (range fun p : ℤ × ℤ => (p.1 : ℝ) + (p.2 : ℝ) * Real.sqrt 2)
      ⊆ orbit action y := by
    rintro _ ⟨_, ⟨⟨a, b⟩, rfl⟩, rfl⟩
    have hexp (n : ℤ) : Complex.exp ((n : ℂ) * period) = 1 :=
      Complex.exp_eq_one_iff.mpr ⟨n, rfl⟩
    refine ⟨(b : ℂ) * period, ?_⟩
    have he : (((a : ℝ) + (b : ℝ) * Real.sqrt 2 : ℝ) : ℂ) * period =
        (a : ℂ) * period + (Real.sqrt 2 : ℂ) * ((b : ℂ) * period) := by
      push_cast
      ring
    change action ((b : ℂ) * period) y =
      (y.1, Complex.exp ((((a : ℝ) + (b : ℝ) * Real.sqrt 2 : ℝ) : ℂ) * period) * y.2)
    rw [he, Complex.exp_add, hexp, one_mul]
    simp [action, hexp]
  have hhalf : f (1 / 2) = (y.1, -y.2) := by
    have h : ((↑(1 / 2 : ℝ) : ℂ) * period) = (Real.pi : ℂ) * Complex.I := by
      push_cast
      unfold period
      ring
    change (y.1, Complex.exp (↑(1 / 2 : ℝ) * period) * y.2) = (y.1, -y.2)
    rw [h, Complex.exp_pi_mul_I, neg_one_mul]
  have hsub : (range fun p : ℤ × ℤ => (p.1 : ℝ) + (p.2 : ℝ) * Real.sqrt 2)
      ⊆ f ⁻¹' closure (orbit action y) := by
    intro r hr
    exact subset_closure (hs ⟨r, hr, rfl⟩)
  rw [← hhalf]
  exact closure_minimal hsub (isClosed_closure.preimage hc) (dense_parameters (1 / 2))

lemma outside_orbit (y : ℂ × ℂ) (hy : y ∈ domain) : (y.1, -y.2) ∉ orbit action y := by
  obtain ⟨hy₁, hy₂⟩ := hy
  intro h
  obtain ⟨t, ht⟩ := h
  have h₁ : Complex.exp t = 1 := by
    apply mul_right_cancel₀ hy₁
    simpa [action] using congrArg Prod.fst ht
  have h₂ : Complex.exp ((Real.sqrt 2 : ℂ) * t) = -1 := by
    apply mul_right_cancel₀ hy₂
    simpa [action] using congrArg Prod.snd ht
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h₁
  change t = (m : ℂ) * period at hm
  have hm₀ : m ≠ 0 := by
    intro hz
    norm_num [hm, hz] at h₂
  have h₃ : Complex.exp (((Real.sqrt 2 : ℂ) * t) + ((Real.sqrt 2 : ℂ) * t)) = 1 := by
    rw [Complex.exp_add, h₂]
    norm_num
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h₃
  change (Real.sqrt 2 : ℂ) * t + (Real.sqrt 2 : ℂ) * t = (k : ℂ) * period at hk
  have hp : period ≠ 0 := by
    unfold period
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have he : (2 : ℂ) * (Real.sqrt 2 : ℂ) * (m : ℂ) = (k : ℂ) := by
    apply mul_right_cancel₀ hp
    rw [hm] at hk
    linear_combination hk
  have hr : 2 * Real.sqrt 2 * (m : ℝ) = (k : ℝ) := by
    exact_mod_cast he
  apply irrational_sqrt_two
  refine ⟨(k : ℚ) / (2 * (m : ℚ)), ?_⟩
  push_cast
  apply (div_eq_iff (mul_ne_zero (by norm_num) (by exact_mod_cast hm₀))).2
  linear_combination -hr

end OMA.Mo295032

open OMA.Mo295032 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_295032.main) := by
  intro h
  obtain ⟨y, hy, _, hc⟩ := h domain open_domain action holomorphic_action (1, 1) (by
    simp [domain])
  exact outside_orbit y hy (hc ⟨limit_point y, by
    obtain ⟨hy₁, hy₂⟩ := hy
    exact ⟨hy₁, neg_ne_zero.mpr hy₂⟩⟩)
