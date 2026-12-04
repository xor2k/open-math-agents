import OMAStatements.S_mo_431022

open OMA.S_mo_431022
open Matrix
open scoped ComplexOrder

private lemma periodic_posSemidef_idempotent {n : ℕ}
    (a : Matrix (Fin n) (Fin n) ℂ) (ha : a.PosSemidef)
    {m : ℕ} (hm : 1 ≤ m) (hpow : a ^ (2 * m) = a ^ m) :
    a * a = a := by
  let d : Fin n → ℂ := fun i => (ha.isHermitian.eigenvalues i : ℂ)
  let f := (Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ)
    ha.isHermitian.eigenvectorUnitary).toRingEquiv
  have ha' : a = f (diagonal d) := ha.isHermitian.spectral_theorem
  have hd : diagonal d ^ (2 * m) = diagonal d ^ m := by
    apply f.injective
    rw [map_pow, map_pow, ← ha']
    exact hpow
  rw [ha', ← map_mul]
  apply congrArg f
  rw [← pow_two, diagonal_pow]
  apply congrArg diagonal
  funext i
  have hdi : d i ^ (2 * m) = d i ^ m := by
    rw [diagonal_pow, diagonal_pow] at hd
    exact congrFun (diagonal_injective hd) i
  let r := ha.isHermitian.eigenvalues i
  have hr : r ^ (2 * m) = r ^ m := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_pow] using hdi
  have hr' : r ^ 2 = r := by
    apply (pow_left_inj₀ (sq_nonneg r) (ha.eigenvalues_nonneg i) (by omega : m ≠ 0)).mp
    rwa [← pow_mul]
  change ((r : ℂ) ^ 2) = (r : ℂ)
  rw [← Complex.ofReal_pow, hr']

private lemma mul_gram_eq_self {n : ℕ} (x : Matrix (Fin n) (Fin n) ℂ)
    (h : (xᴴ * x) * (xᴴ * x) = xᴴ * x) : x * (xᴴ * x) = x := by
  let a := xᴴ * x
  have ha : a * a = a := h
  have hs : aᴴ = a := by simp [a, conjTranspose_mul]
  have hz : (x * a - x)ᴴ * (x * a - x) = 0 := by
    rw [conjTranspose_sub, conjTranspose_mul, hs]
    calc
      _ = a * a * a - a * a - a * a + a := by
        dsimp [a]
        noncomm_ring
      _ = 0 := by
        rw [ha, ha]
        abel
  exact sub_eq_zero.mp (conjTranspose_mul_self_eq_zero.mp hz)

theorem OMA.solution : type_of% @OMA.S_mo_431022.main := by
  intro n S hmul hstar hperiod x hx y hy
  have hgram (z : Matrix (Fin n) (Fin n) ℂ) (hz : zᴴ * z ∈ S) :
      (zᴴ * z) * (zᴴ * z) = zᴴ * z := by
    obtain ⟨m, hm, hp⟩ := hperiod _ hz
    exact periodic_posSemidef_idempotent _ (posSemidef_conjTranspose_mul_self z) hm hp
  have hpart (z : Matrix (Fin n) (Fin n) ℂ) (hz : z ∈ S) : z * zᴴ * z = z := by
    rw [mul_assoc]
    exact mul_gram_eq_self z (hgram z (hmul _ (hstar _ hz) _ hz))
  refine ⟨hpart x hx, ?_⟩
  let p := x * xᴴ
  let q := y * yᴴ
  change p * q = q * p
  have hpS : p ∈ S := hmul _ hx _ (hstar _ hx)
  have hqS : q ∈ S := hmul _ hy _ (hstar _ hy)
  have hp : p * p = p := by
    dsimp [p]
    rw [← mul_assoc, hpart x hx]
  have hq : q * q = q := by
    dsimp [q]
    rw [← mul_assoc, hpart y hy]
  have hps : pᴴ = p := by simp [p, conjTranspose_mul]
  have hqs : qᴴ = q := by simp [q, conjTranspose_mul]
  let c := p * q * p
  have hprod : (p * q) * (q * p) = c := by
    calc
      _ = p * (q * q) * p := by noncomm_ring
      _ = c := by rw [hq]
  have hcGram : (q * p)ᴴ * (q * p) = c := by
    simpa only [conjTranspose_mul, hps, hqs] using hprod
  have hc : c * c = c := by
    rw [← hcGram]
    have hzS : q * p ∈ S := hmul _ hqS _ hpS
    exact hgram _ (hmul _ (hstar _ hzS) _ hzS)
  have hcs : cᴴ = c := by simp [c, conjTranspose_mul, hps, hqs, mul_assoc]
  have hqc : (p * q) * c = c * c := by
    calc
      _ = p * q * (p * p) * q * p := by
        rw [hp]
        dsimp [c]
        noncomm_ring
      _ = _ := by
        dsimp [c]
        noncomm_ring
  have hcq : c * (q * p) = c * c := by
    simpa only [conjTranspose_mul, hps, hqs, hcs] using congrArg conjTranspose hqc
  have hz : (q * p - c)ᴴ * (q * p - c) = 0 := by
    rw [conjTranspose_sub, conjTranspose_mul, hps, hqs, hcs,
      sub_mul, mul_sub, mul_sub, hqc, hcq, hc]
    simp only [hprod, sub_self]
  have hqp : q * p = c := sub_eq_zero.mp (conjTranspose_mul_self_eq_zero.mp hz)
  have hpq : p * q = c := by
    simpa only [conjTranspose_mul, hps, hqs, hcs] using congrArg conjTranspose hqp
  exact hpq.trans hqp.symm
