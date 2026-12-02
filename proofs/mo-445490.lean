import OMAStatements.S_mo_445490

open Filter Set
open scoped Topology

open OMA.S_mo_445490

private noncomputable def ratio (s δ x : ℂ) : ℂ := (x - s) / (x - δ)

private theorem hasDerivAt_sub_point (s x : ℂ) :
    HasDerivAt (fun x => x - s) 1 x :=
  (hasDerivAt_id x).sub_const s

private theorem hasDerivAt_ratio (s δ x : ℂ) (hx : x - δ ≠ 0) :
    HasDerivAt (ratio s δ) ((s - δ) / (x - δ)^2) x := by
  convert (hasDerivAt_sub_point s x).div (hasDerivAt_sub_point δ x) hx using 1 <;> try rfl
  congr 1
  ring

private theorem hasDerivAt_ratio_cpow (s δ e x : ℂ)
    (hx : ratio s δ x ∈ Complex.slitPlane) :
    HasDerivAt (fun x => ratio s δ x ^ e)
      (ratio s δ x ^ e * (e / (x - s) - e / (x - δ))) x := by
  have hn := Complex.slitPlane_ne_zero hx
  obtain ⟨hs, hd⟩ := div_ne_zero_iff.mp hn
  convert (hasDerivAt_ratio s δ x hd).cpow_const (c := e) hx using 1
  rw [Complex.cpow_sub _ _ hn, Complex.cpow_one]
  rw [ratio]
  field_simp [hs, hd]
  ring

private theorem hasDerivAt_div_sub (r s x : ℂ) (hx : x - s ≠ 0) :
    HasDerivAt (fun x => r / (x - s)) (-r / (x - s)^2) x := by
  convert (hasDerivAt_const x r).div (hasDerivAt_sub_point s x) hx using 1 <;> try rfl
  simp only [zero_mul, mul_one, zero_sub]

private theorem deriv_pPoly (α β γ δ x : ℂ) :
    deriv (pPoly α β γ δ) x =
      (x - β) * (x - γ) * (x - δ) + (x - α) * (x - γ) * (x - δ)
        + (x - α) * (x - β) * (x - δ) + (x - α) * (x - β) * (x - γ) := by
  have h := (((hasDerivAt_sub_point α x).mul (hasDerivAt_sub_point β x)).mul
    (hasDerivAt_sub_point γ x)).mul (hasDerivAt_sub_point δ x)
  change HasDerivAt (pPoly α β γ δ) _ x at h
  rw [h.deriv]
  simp only [Pi.mul_apply]
  ring

-- If G' = G L, the product and chain rules reduce the transformation to two coefficient identities.
private theorem transform_operator (t dt G L : ℂ → ℂ) (d₂t dL P Q R S : ℂ)
    (y : ℂ → ℂ) (z : ℂ)
    (ht : ∀ᶠ x in 𝓝 z, HasDerivAt t (dt x) x)
    (hdt : HasDerivAt dt d₂t z)
    (hG : ∀ᶠ x in 𝓝 z, HasDerivAt G (G x * L x) x)
    (hL : HasDerivAt L dL z)
    (hy : ∀ᶠ x in 𝓝 z, DifferentiableAt ℂ y (t x))
    (hdy : DifferentiableAt ℂ (deriv y) (t z))
    (h₁ : d₂t + (2 * L z + P) * dt z = dt z ^ 2 * R)
    (h₀ : dL + L z ^ 2 + P * L z + Q = dt z ^ 2 * S) :
    let w := fun x => G x * y (t x)
    deriv (deriv w) z + P * deriv w z + Q * w z =
      G z * dt z ^ 2 * (deriv (deriv y) (t z) + R * deriv y (t z) + S * y (t z)) := by
  intro w
  have hdw : deriv w =ᶠ[𝓝 z] fun x => G x * L x * y (t x) + G x * (deriv y (t x) * dt x) := by
    filter_upwards [ht, hG, hy] with x htx hGx hyx
    exact (hGx.mul (hyx.hasDerivAt.comp x htx)).deriv
  have hGz := hG.self_of_nhds
  have hyz := hy.self_of_nhds.hasDerivAt.comp z ht.self_of_nhds
  have hdyz := hdy.hasDerivAt.comp z ht.self_of_nhds
  have hddw := ((hGz.mul hL).mul hyz).add (hGz.mul (hdyz.mul hdt))
  change HasDerivAt (fun x => G x * L x * y (t x) + G x * (deriv y (t x) * dt x)) _ z at hddw
  have hddw := hddw.congr_of_eventuallyEq hdw
  rw [hddw.deriv, hdw.eq_of_nhds]
  change _ + _ + Q * (G z * y (t z)) = _
  simp only [Pi.mul_apply, Function.comp_apply]
  linear_combination G z * deriv y (t z) * h₁ + G z * y (t z) * h₀

private def qNumerator (B C D E a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℂ) : ℂ :=
  (a₁ + b₁) * (a₂ + b₂ - 1) * B^2
    + D * (a₁ * a₂ * E + B * (-a₁ * a₂ - a₁ * b₂ + a₁ - a₂ * b₁ + b₁))
    - B * C * (a₁ * a₂ + a₁ * b₂ - a₁ + a₂ * b₁ + b₁ * b₂ - b₁ + c₁ * c₂ - d₁ * d₂)
    + D * C * (-a₁ * a₂ - a₁ * c₂ + a₁ - a₂ * c₁ + c₁) + c₁ * c₂ * C^2

private theorem scaled_q (α β γ δ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℂ)
    (hβα : β - α ≠ 0) (hγδ : γ - δ ≠ 0) :
    (β - α) * (γ - δ) * qPost α β γ δ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ =
      qNumerator (β - δ) (γ - δ) (β - α) (γ - α) a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ := by
  have hαβ : α - β ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hβα))
  unfold qPost qNumerator
  field_simp [hαβ, hγδ]
  ring

-- The offsets x, u, v, w are z minus the four singular points.
-- Multiplying by their product leaves at most a simple pole at w = 0.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem scaled_potential (x u v w a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℂ)
    (hx : x ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (h : a₁ + a₂ + b₁ + b₂ + c₁ + c₂ + d₁ + d₂ = 2) :
    let s := a₁ + b₁ + c₁
    let L := a₁ / x + b₁ / u + c₁ / v - s / w
    let dL := -a₁ / x^2 - b₁ / u^2 - c₁ / v^2 + s / w^2
    let P := (1 - a₁ - a₂) / x + (1 - b₁ - b₂) / u +
      (1 - c₁ - c₂) / v + (1 - d₁ - d₂) / w
    let N := a₁ * a₂ * ((u - x) * (v - x) * (w - x)) / x +
      b₁ * b₂ * ((x - u) * (v - u) * (w - u)) / u +
      c₁ * c₂ * ((x - v) * (u - v) * (w - v)) / v +
      d₁ * d₂ * ((x - w) * (u - w) * (v - w)) / w
    x * u * v * w * (dL + L^2 + P * L) + N =
      (s + d₁) * (s + d₂) * (w - u) * (w - v) * x / w -
        qNumerator (w - u) (w - v) (x - u) (x - v) a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ := by
  dsimp only [qNumerator]
  field_simp [hx, hu, hv, hw]
  rw [show d₂ = 2 - (a₁ + a₂ + b₁ + b₂ + c₁ + c₂ + d₁) by linear_combination h]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_445490.main := by
  intro α β γ δ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ hαβ _ hαδ _ hβδ hγδ hexp y U hU hy heun z
    hsα hsβ hsγ htU
  have hβα : β - α ≠ 0 := sub_ne_zero.mpr hαβ.symm
  have hαδ' : α - δ ≠ 0 := sub_ne_zero.mpr hαδ
  have hβδ' : β - δ ≠ 0 := sub_ne_zero.mpr hβδ
  have hγδ' : γ - δ ≠ 0 := sub_ne_zero.mpr hγδ
  have ⟨hzα, hzδ⟩ := div_ne_zero_iff.mp (Complex.slitPlane_ne_zero hsα)
  have hzβ := (div_ne_zero_iff.mp (Complex.slitPlane_ne_zero hsβ)).1
  have hzγ := (div_ne_zero_iff.mp (Complex.slitPlane_ne_zero hsγ)).1
  let k := (β - δ) / (β - α)
  let t (x : ℂ) := (x - α) / (β - α) * (β - δ) / (x - δ)
  let dt (x : ℂ) := k * (α - δ) / (x - δ)^2
  let G (x : ℂ) := ratio α δ x ^ a₁ * ratio β δ x ^ b₁ * ratio γ δ x ^ c₁
  let s := a₁ + b₁ + c₁
  let L (x : ℂ) := a₁ / (x - α) + b₁ / (x - β) + c₁ / (x - γ) - s / (x - δ)
  let dL := -a₁ / (z - α)^2 - b₁ / (z - β)^2 - c₁ / (z - γ)^2 + s / (z - δ)^2
  have hk : k ≠ 0 := div_ne_zero hβδ' hβα
  have hfactor (x : ℂ) : t x = k * ratio α δ x := by
    dsimp [t, k, ratio]
    simp only [div_eq_mul_inv]
    ring
  have ht (x : ℂ) (hx : x - δ ≠ 0) : HasDerivAt t (dt x) x := by
    rw [show t = fun x => k * ratio α δ x from funext hfactor]
    simpa only [dt, mul_div_assoc] using (hasDerivAt_ratio α δ x hx).const_mul k
  have hdt : HasDerivAt dt (-2 * dt z / (z - δ)) z := by
    convert (hasDerivAt_const z (k * (α - δ))).div
      ((hasDerivAt_sub_point δ z).fun_pow 2) (pow_ne_zero 2 hzδ) using 1 <;> try rfl
    dsimp only [dt]
    field_simp [hzδ]
    ring
  have hnear (p : ℂ) (hp : ratio p δ z ∈ Complex.slitPlane) :
      ∀ᶠ x in 𝓝 z, ratio p δ x ∈ Complex.slitPlane :=
    (hasDerivAt_ratio p δ z hzδ).continuousAt
      (Complex.isOpen_slitPlane.mem_nhds hp)
  have ht_near : ∀ᶠ x in 𝓝 z, HasDerivAt t (dt x) x :=
    (hnear α hsα).mono fun x hx => ht x (div_ne_zero_iff.mp (Complex.slitPlane_ne_zero hx)).2
  have hG : ∀ᶠ x in 𝓝 z, HasDerivAt G (G x * L x) x := by
    filter_upwards [hnear α hsα, hnear β hsβ, hnear γ hsγ] with x ha hb hc
    have h := ((hasDerivAt_ratio_cpow α δ a₁ x ha).mul
      (hasDerivAt_ratio_cpow β δ b₁ x hb)).mul (hasDerivAt_ratio_cpow γ δ c₁ x hc)
    convert h using 1 <;> try rfl
    simp only [G, L, s, Pi.mul_apply, div_eq_mul_inv]
    ring
  have hL : HasDerivAt L dL z := by
    convert ((((hasDerivAt_div_sub a₁ α z hzα).add (hasDerivAt_div_sub b₁ β z hzβ)).add
      (hasDerivAt_div_sub c₁ γ z hzγ)).sub (hasDerivAt_div_sub s δ z hzδ)) using 1 <;> try rfl
    dsimp [dL]
    simp only [div_eq_mul_inv]
    ring
  have hy_near : ∀ᶠ x in 𝓝 z, DifferentiableAt ℂ y (t x) :=
    ((ht z hzδ).continuousAt.eventually_mem (hU.mem_nhds htU)).mono fun _ hx =>
      (hy _ hx).differentiableAt (hU.mem_nhds hx)
  have hdy : DifferentiableAt ℂ (deriv y) (t z) :=
    (hy.deriv hU _ htU).differentiableAt (hU.mem_nhds htU)
  let P := (1 - a₁ - a₂) / (z - α) + (1 - b₁ - b₂) / (z - β) +
    (1 - c₁ - c₂) / (z - γ) + (1 - d₁ - d₂) / (z - δ)
  let N := a₁ * a₂ * deriv (pPoly α β γ δ) α / (z - α) +
    b₁ * b₂ * deriv (pPoly α β γ δ) β / (z - β) +
    c₁ * c₂ * deriv (pPoly α β γ δ) γ / (z - γ) +
    d₁ * d₂ * deriv (pPoly α β γ δ) δ / (z - δ)
  let Q := N / pPoly α β γ δ z
  let A := t γ
  let q := qPost α β γ δ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂
  let ε := (s + d₁) + (s + d₂) - (1 + a₁ - a₂) - (1 + b₁ - b₂) + 1
  let R := (1 + a₁ - a₂) / t z + (1 + b₁ - b₂) / (t z - 1) + ε / (t z - A)
  let S := ((s + d₁) * (s + d₂) * t z - q) / (t z * (t z - 1) * (t z - A))
  have ht0 : t z = k * (z - α) / (z - δ) := by
    rw [hfactor, ratio, mul_div_assoc]
  have ht1 : t z - 1 = ((α - δ) / (β - α)) * (z - β) / (z - δ) := by
    dsimp only [t]
    field_simp [hβα, hzδ]
    ring
  have htA : t z - A = k * (α - δ) * (z - γ) / ((γ - δ) * (z - δ)) := by
    change t z - t γ = _
    rw [ht0, hfactor γ, ratio]
    field_simp [hγδ', hzδ]
    ring
  have hlog0 : dt z / t z = 1 / (z - α) - 1 / (z - δ) := by
    rw [ht0]
    dsimp only [dt]
    field_simp [hzα, hzδ, hk]
    ring
  have hlog1 : dt z / (t z - 1) = 1 / (z - β) - 1 / (z - δ) := by
    rw [ht1]
    dsimp only [dt, k]
    field_simp [hzδ, hβα, hzβ, hαδ']
    ring
  have hlogA : dt z / (t z - A) = 1 / (z - γ) - 1 / (z - δ) := by
    rw [htA]
    dsimp only [dt]
    field_simp [hzδ, hγδ', hzγ, hk, hαδ']
    ring
  have hε : ε = 1 + c₁ - c₂ := by
    dsimp only [ε, s]
    linear_combination hexp
  have hR : dt z * R = 2 * L z + P - 2 / (z - δ) := by
    calc
      dt z * R = (1 + a₁ - a₂) * (dt z / t z) +
          (1 + b₁ - b₂) * (dt z / (t z - 1)) + ε * (dt z / (t z - A)) := by
        dsimp only [R]
        simp only [div_eq_mul_inv]
        ring
      _ = _ := by
        rw [hlog0, hlog1, hlogA, hε]
        dsimp only [L, P, s]
        simp only [div_eq_mul_inv]
        linear_combination (z - δ)⁻¹ * hexp
  have h₁ : -2 * dt z / (z - δ) + (2 * L z + P) * dt z = dt z ^ 2 * R := by
    simp only [div_eq_mul_inv] at hR ⊢
    linear_combination -dt z * hR
  have hp : pPoly α β γ δ z ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hzα hzβ) hzγ) hzδ
  have hscale : pPoly α β γ δ z *
      (dt z ^ 2 / (t z * (t z - 1) * (t z - A))) = (β - α) * (γ - δ) := by
    rw [htA, ht1, ht0]
    dsimp only [pPoly, dt]
    field_simp [hzα, hzβ, hzγ, hzδ, hβα, hαδ', hγδ', hk]
  have h₀ : dL + L z ^ 2 + P * L z + Q = dt z ^ 2 * S := by
    apply mul_left_cancel₀ hp
    calc
      _ = pPoly α β γ δ z * (dL + L z ^ 2 + P * L z) + N := by
        rw [mul_add, show Q = N / pPoly α β γ δ z from rfl, mul_div_cancel₀ N hp]
      _ = (s + d₁) * (s + d₂) * (β - δ) * (γ - δ) * (z - α) / (z - δ) -
          (β - α) * (γ - δ) * q := by
        rw [show q = qPost α β γ δ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ from rfl,
          scaled_q α β γ δ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ hβα hγδ']
        have hpot := scaled_potential (z - α) (z - β) (z - γ) (z - δ)
          a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ hzα hzβ hzγ hzδ hexp
        simpa only [s, P, L, dL, N, pPoly, deriv_pPoly, sub_sub_sub_cancel_left,
          sub_self, zero_mul, mul_zero, zero_add, add_zero] using hpot
      _ = (β - α) * (γ - δ) * ((s + d₁) * (s + d₂) * t z - q) := by
        rw [ht0]
        dsimp only [k]
        field_simp [hβα, hzδ]
      _ = pPoly α β γ δ z * (dt z ^ 2 * S) := by
        rw [← hscale]
        dsimp only [S]
        simp only [div_eq_mul_inv]
        ring
  let w (x : ℂ) := G x * y (t x)
  change deriv (deriv w) z + P * deriv w z + N * w z / pPoly α β γ δ z = 0
  rw [mul_div_right_comm N, ← show Q = N / pPoly α β γ δ z from rfl]
  rw [transform_operator t dt G L _ dL P Q R S y z ht_near hdt hG hL hy_near hdy h₁ h₀]
  have h := heun (t z) htU
  change deriv (deriv y) (t z) + R * deriv y (t z) + S * y (t z) = 0 at h
  rw [h, mul_zero]
