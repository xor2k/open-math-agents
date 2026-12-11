import OMAStatements.S_mo_411941

namespace OMA.Rolling
open OMA.S_mo_411941

private theorem contact (q : ℝ) (p : V) (hp : p 0 ^ 2 + p 2 ^ 2 ≤ 1) :
    0 ≤ pose q p 2 ∧
      (pose q p 2 = 0 → p 0 = Real.sin q ∧ p 2 = -Real.cos q) := by
  change 0 ≤ 1 - Real.sin q * p 0 + Real.cos q * p 2 ∧
    (1 - Real.sin q * p 0 + Real.cos q * p 2 = 0 → _)
  have htrig := Real.sin_sq_add_cos_sq q
  have hx := sq_nonneg (p 0 - Real.sin q)
  have hz := sq_nonneg (p 2 + Real.cos q)
  constructor
  · nlinarith only [hp, htrig, hx, hz]
  · intro h
    have hx0 : (p 0 - Real.sin q)^2 = 0 := by
      nlinarith only [hp, htrig, hx, hz, h]
    have hz0 : (p 2 + Real.cos q)^2 = 0 := by
      nlinarith only [hp, htrig, hx, hz, h]
    rw [sq, mul_eq_zero] at hx0 hz0
    exact ⟨sub_eq_zero.mp (hx0.elim id id), eq_neg_of_add_eq_zero_left (hz0.elim id id)⟩

private theorem rim_pose (q : ℝ) : pose q (rim q) = ![q,0,0] := by
  funext i
  fin_cases i
  · change q + Real.cos q * Real.sin q + Real.sin q * (-Real.cos q) = q
    ring
  · rfl
  · change 1 - Real.sin q * Real.sin q + Real.cos q * (-Real.cos q) = 0
    nlinarith only [Real.sin_sq_add_cos_sq q]

private theorem contact_velocity {θ : ℝ → ℝ} {w t : ℝ} (hθ : HasDerivAt θ w t)
    (i : Fin 3) : HasDerivAt (fun s => pose (θ s) (rim (θ t)) i) 0 t := by
  have hs : HasDerivAt (fun s => Real.sin (θ s)) (Real.cos (θ t) * w) t :=
    (Real.hasDerivAt_sin (θ t)).comp t hθ
  have hc : HasDerivAt (fun s => Real.cos (θ s)) (-Real.sin (θ t) * w) t :=
    (Real.hasDerivAt_cos (θ t)).comp t hθ
  fin_cases i
  · change HasDerivAt (fun s => θ s + Real.cos (θ s) * Real.sin (θ t) +
      Real.sin (θ s) * (-Real.cos (θ t))) 0 t
    have he : w + (-Real.sin (θ t) * w) * Real.sin (θ t) +
        (Real.cos (θ t) * w) * (-Real.cos (θ t)) = 0 := by
      have hh : w * (Real.sin (θ t)^2 + Real.cos (θ t)^2) = w * 1 :=
        congrArg (fun x : ℝ => w * x) (Real.sin_sq_add_cos_sq (θ t))
      linarith only [hh]
    rw [← he]
    exact
      (hθ.add (hc.mul_const (Real.sin (θ t)))).add (hs.mul_const (-Real.cos (θ t)))
  · exact hasDerivAt_const t (0 : ℝ)
  · change HasDerivAt (fun s => 1 - Real.sin (θ s) * Real.sin (θ t) +
      Real.cos (θ s) * (-Real.cos (θ t))) 0 t
    have he : 0 - (Real.cos (θ t) * w) * Real.sin (θ t) +
        (-Real.sin (θ t) * w) * (-Real.cos (θ t)) = 0 := by ring
    rw [← he]
    exact
      ((hasDerivAt_const t (1 : ℝ)).sub (hs.mul_const (Real.sin (θ t)))).add
        (hc.mul_const (-Real.cos (θ t)))

private theorem torque {ω : ℝ → ℝ} (θ : ℝ → ℝ) {a J N t : ℝ}
    (hω : HasDerivAt ω a t) (i : Fin 3) :
    HasDerivAt (fun s => ω s * rot (θ s) ![0,J,0] i)
      ((crossProduct ![0,0,-1] ![-(J * a),0,N]) i) t := by
  fin_cases i
  · change HasDerivAt
      (fun s => ω s * (Real.cos (θ s) * 0 + Real.sin (θ s) * 0))
      (0 * N - (-1) * 0) t
    simpa using (hasDerivAt_const t (0 : ℝ))
  · change HasDerivAt (fun s => ω s * J) ((-1) * (-(J * a)) - 0 * N) t
    simpa [mul_comm] using hω.mul_const J
  · change HasDerivAt
      (fun s => ω s * (-Real.sin (θ s) * 0 + Real.cos (θ s) * 0))
      (0 * 0 - 0 * (-(J * a))) t
    simpa using (hasDerivAt_const t (0 : ℝ))

end OMA.Rolling

open OMA.S_mo_411941 in
theorem OMA.solution : type_of% @OMA.S_mo_411941.main := by
  intro K _ _ _ _ hK hside _ hm J hJ hI g n hg _
  let M := mass K
  let a := M * g / (M + J)
  have hden : 0 < M + J := add_pos hm hJ
  have ha : 0 < a := div_pos (mul_pos hm hg) hden
  have hbalance : M * a = M * g - J * a := by
    have hmul : a * (M + J) = M * g :=
      (div_mul_cancel₀ _ (ne_of_gt hden))
    linarith only [hmul]
  let θ : ℝ → ℝ := fun t => (a / 2) * t ^ 2
  let ω : ℝ → ℝ := fun t => a * t
  have hθ (t : ℝ) : HasDerivAt θ (ω t) t := by
    have hd := ((hasDerivAt_id t).pow 2).const_mul (a / 2)
    change HasDerivAt θ (a / 2 * (2 * t ^ 1 * 1)) t at hd
    have he : a / 2 * (2 * t ^ 1 * 1) = ω t := by dsimp [ω]; ring
    rwa [he] at hd
  have hω (t : ℝ) : HasDerivAt ω a t := by
    simpa [ω] using (hasDerivAt_id t).const_mul a
  refine ⟨θ, ω, a, J * a, by simp [θ], by simp [ω], ha, hbalance,
    fun t => ⟨hθ t, hω t⟩, ?_⟩
  intro t
  refine ⟨?_, ?_, OMA.Rolling.rim_pose _, ?_, OMA.Rolling.contact_velocity (hθ t)⟩
  · rw [hI]
    exact OMA.Rolling.torque θ (hω t)
  · intro p hp
    exact (OMA.Rolling.contact (θ t) p (hK p hp)).1
  · intro p hp hz
    obtain ⟨hx, hz'⟩ := (OMA.Rolling.contact (θ t) p (hK p hp)).2 hz
    have hy := hside p hp (by rw [hx, hz', neg_sq]; exact Real.sin_sq_add_cos_sq _)
    funext i
    fin_cases i
    · exact hx
    · exact hy
    · exact hz'
