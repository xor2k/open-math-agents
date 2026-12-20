import OMAStatements.S_mo_120435

open OMA.S_mo_120435
open scoped Matrix

namespace OMA_Helpers

lemma normD {n : ℕ} (u : ℝ → Fin n → ℝ) (v : Fin n → ℝ) (t : ℝ)
    (h : ∀ i, HasDerivAt (fun s => u s i) (v i) t) :
    HasDerivAt (fun s => normSquared (u s)) (2 * (u t ⬝ᵥ v)) t := by
  unfold normSquared dotProduct
  rw [Finset.mul_sum]
  exact HasDerivAt.fun_sum (fun i _ => by simpa [mul_assoc, Pi.pow_def] using! (h i).pow 2)

lemma decay (f d : ℝ → ℝ) (r : ℝ) (hd : ∀ t, 0 ≤ t → HasDerivAt f (d t) t)
    (hle : ∀ t, 0 ≤ t → d t + r * f t ≤ 0) (t : ℝ) (ht : 0 ≤ t) :
    f t ≤ f 0 * Real.exp (-r*t) := by
  have H (x : ℝ) (hx : 0 ≤ x) := (hd x hx).fun_mul
    (((hasDerivAt_id' x).const_mul r).exp)
  have ha : AntitoneOn (fun x => f x * Real.exp (r*x)) (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact fun x hx => (H x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (H x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : 0 ≤ x := interior_subset hx
      rw [(H x hx').deriv]
      linarith only [mul_nonpos_of_nonpos_of_nonneg (hle x hx') (Real.exp_pos (r*x)).le]
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  simpa using ha (show (0 : ℝ) ∈ Set.Ici 0 from by simp) (show t ∈ Set.Ici 0 from ht) ht

lemma cross {a b c r z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hr : 0 < r)
    (hz : z^2 ≤ c * (a*b)) :
    2*r*z ≤ Real.sqrt (r*c) * (a+r*b) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow (Real.sqrt _), Real.sq_sqrt (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left hz (sq_nonneg (2*r)),
    mul_nonneg (mul_nonneg hr.le hc) (sq_nonneg (a-r*b))]

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_120435.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m n s p r A D B u f v g h t
    obtain ⟨hf, hg, hu, hv⟩ := h
    unfold diffusion coupling
    constructor
    · convert normD u (p • (-(A *ᵥ u t) + r • (B *ᵥ v t)) + f t) t (hu t) using 1
      rw [dotProduct_add, hf, dotProduct_smul, dotProduct_add, dotProduct_neg, dotProduct_smul]
      simp [mul_assoc]
    · convert normD v (-(D *ᵥ v t) + s.sign • (Bᵀ *ᵥ u t) + g t) t (hv t) using 1
      rw [dotProduct_add, hg, dotProduct_add, dotProduct_neg, dotProduct_smul,
        Matrix.mulVec_transpose, Matrix.dotProduct_mulVec (u t) B, dotProduct_comm (v t) (u t ᵥ* B)]
      simp
  · intro s p r l k c b hp hr hl hk hc hs rate
    have hm : 0 < margin s r c := by
      cases s
      · exact one_pos
      · change r*c < 1 at hs
        change 0 < 1 - Real.sqrt (r*c)
        nlinarith [Real.sq_sqrt (mul_nonneg hr.le hc)]
    have hmin : 0 < min (p*l) k := by positivity
    have hrate : 0 < rate := by unfold rate; positivity
    let d := fun t => -b.kineticLoss t + r*b.transport t +
      r*(-b.thermalLoss t + s.sign*b.transport t)
    have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt b.energy (d t) t := by
      convert! ((b.kinetic_balance t ht).div_const (2*p)).add
        (((b.thermal_balance t ht).const_mul r).div_const 2) using 1
      unfold d
      field_simp
    have hle (t : ℝ) (ht : 0 ≤ t) : d t + rate * b.energy t ≤ 0 := by
      have hu := b.kinetic_nonneg t ht
      have hv := b.thermal_nonneg t ht
      have ha := b.kinetic_coercive t ht
      have hb := b.thermal_coercive t ht
      have H : d t ≤ -margin s r c * (b.kineticLoss t + r*b.thermalLoss t) := by
        have hz := cross ((mul_nonneg hl.le hu).trans ha) ((mul_nonneg hk.le hv).trans hb)
          hc hr (b.transport_loss_bound t ht)
        unfold d
        cases s <;> simp only [Heating.sign, margin] <;> linarith only [hz]
      have h₁ : min (p*l) k * (b.kinetic t / p) ≤ b.kineticLoss t := by
        apply le_trans _ ha
        calc
          _ ≤ p*l * (b.kinetic t / p) := mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
          _ = _ := by field_simp
      have h₂ := (mul_le_mul_of_nonneg_right (min_le_right (p*l) k) hv).trans hb
      unfold rate EnergyBalance.energy
      rw [show b.kinetic t / (2*p) = b.kinetic t / p / 2 by ring]
      linarith only [H, mul_le_mul_of_nonneg_left h₁ hm.le,
        mul_le_mul_of_nonneg_left h₂ (mul_nonneg hm.le hr.le)]
    have he := decay b.energy d rate hd hle
    have hn (t : ℝ) (ht : 0 ≤ t) :
        |b.nu t - 1| ≤ 2 * Real.sqrt (p/r) * b.energy t := by
      have hu := b.kinetic_nonneg t ht
      have hv := b.thermal_nonneg t ht
      unfold EnergyBalance.nu EnergyBalance.energy
      rw [add_sub_cancel_left, abs_mul, show |s.sign| = 1 by cases s <;> simp [Heating.sign], one_mul]
      apply le_of_sq_le_sq _ (by positivity)
      rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      apply (b.transport_energy_bound t ht).trans
      field_simp
      nlinarith [sq_nonneg (b.kinetic t - p*r*b.thermal t)]
    refine ⟨hrate, he, ?_, ?_⟩
    · intro t ht
      rw [mul_assoc]
      exact (hn t ht).trans (mul_le_mul_of_nonneg_left (he t ht) (by positivity))
    · intro t ht h₁ h₂
      have dz : d t = 0 := (hd t ht).unique
        (by simpa using! ((h₁.div_const (2*p)).add ((h₂.const_mul r).div_const 2) :
          HasDerivAt b.energy (0 / (2*p) + r*0/2) t))
      have ez : b.energy t ≤ 0 := by
        have := hle t ht
        rw [dz, zero_add] at this
        exact nonpos_of_mul_nonpos_right this hrate
      have nz := (hn t ht).trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) ez)
      have hu := b.kinetic_nonneg t ht
      have hv := b.thermal_nonneg t ht
      unfold EnergyBalance.energy at ez
      field_simp at ez
      refine ⟨by nlinarith [mul_nonneg (mul_pos hp hr).le hv], ?_, sub_eq_zero.mp (abs_nonpos_iff.mp nz)⟩
      exact le_antisymm (nonpos_of_mul_nonpos_right (by linarith) (mul_pos hp hr)) hv
  · intro h k a b x y hh hk ha hb
    let q := (x-y)/(h/k+a+b)
    have hd : 0 < h/k+a+b := by positivity
    have eq (z : ℝ) : z = k/h * (x-a*z-(y+b*z)) ↔ z = q := by
      unfold q
      rw [eq_div_iff hd.ne']
      field_simp
      constructor <;> intro H <;> linarith
    refine ⟨x-a*q, y+b*q, q, ⟨rfl, rfl, (eq q).mpr rfl⟩, ?_⟩
    rintro _ _ z ⟨rfl, rfl, hz⟩
    exact (eq z).mp hz
  · intro h k x y hh hk hxy
    have hn := sub_ne_zero.mpr hxy.ne
    refine ⟨x, y, k/h*(x-y), (x+y)/2, y, k/(2*h)*(x-y), ?_, ?_, ?_⟩
    · simp [ContactModel]
    · simp only [ContactModel, zero_mul, add_zero, true_and]
      constructor <;> field_simp <;> ring
    · rw [mul_div_cancel_right₀ _ hn, mul_div_cancel_right₀ _ hn]
      exact ⟨rfl, rfl, by field_simp; linarith⟩
  · intro p hp
    unfold cylinderThreshold heightRayleigh
    have h : Real.pi ^ 2 ≤ (3.15 : ℝ) ^ 2 :=
      pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 2
    apply lt_of_le_of_lt (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right h (by positivity)) 2)
    norm_num
    linarith
