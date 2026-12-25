import OMAStatements.S_mo_27717
import Mathlib

open OMA.S_mo_27717

namespace OMAMo27717Proof

private lemma hecke_part (R : Type) [CommRing R] (q : Rˣ) :
    ∃ ρ : B3 →* Matrix.GeneralLinearGroup (Fin 2) R,
      (∀ i : Fin 2, (ρ (PresentedGroup.of i)).val = heckeGen q i) ∧
      (∀ i : Fin 2, (heckeGen q i - (q : R) • 1) * (heckeGen q i + ((q⁻¹ : Rˣ) : R) • 1) = 0) ∧
      (∀ w : B3, (ρ w).val.det = (((-1 : Rˣ) ^ (expSum3 w).toAdd : Rˣ) : R)) ∧
      (ρ ((PresentedGroup.of (0 : Fin 2) * PresentedGroup.of (1 : Fin 2)) ^ 3)).val = 1 := by
  have hqq : (q : R) * ((q⁻¹ : Rˣ) : R) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hqq' : ((q⁻¹ : Rˣ) : R) * (q : R) = 1 := by rw [mul_comm, hqq]
  let mk2 (a b c d : R) : Matrix (Fin 2) (Fin 2) R :=
    Matrix.of fun r s => match r, s with | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d
  have hm : ∀ (a b c d e f g h : R),
      mk2 a b c d * mk2 e f g h =
      mk2 (a * e + b * g) (a * f + b * h) (c * e + d * g) (c * f + d * h) := by
    intro a b c d e f g h; refine Matrix.ext fun r s => ?_
    rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases r <;> fin_cases s <;> rfl
  have h0 : heckeGen q 0 = mk2 (q : R) (-((q⁻¹ : Rˣ) : R)) 0 (-((q⁻¹ : Rˣ) : R)) := by
    ext r s; fin_cases r <;> fin_cases s <;> rfl
  have h1 : heckeGen q 1 = mk2 (-((q⁻¹ : Rˣ) : R)) 0 (-(q : R)) (q : R) := by
    ext r s; fin_cases r <;> fin_cases s <;> rfl
  let inv : Fin 2 → Matrix (Fin 2) (Fin 2) R := fun i =>
    if i = 0 then mk2 ((q⁻¹ : Rˣ) : R) (-((q⁻¹ : Rˣ) : R)) 0 (-(q : R))
    else mk2 (-(q : R)) 0 (-(q : R)) ((q⁻¹ : Rˣ) : R)
  have hi0 : inv 0 = mk2 ((q⁻¹ : Rˣ) : R) (-((q⁻¹ : Rˣ) : R)) 0 (-(q : R)) := by
    ext r s; fin_cases r <;> fin_cases s <;> rfl
  have hi1 : inv 1 = mk2 (-(q : R)) 0 (-(q : R)) ((q⁻¹ : Rˣ) : R) := by
    ext r s; fin_cases r <;> fin_cases s <;> rfl
  have hprod01 : heckeGen q 0 * heckeGen q 1 = mk2 0 (-1) 1 (-1) := by
    rw [h0, h1, hm]
    refine Matrix.ext fun a b => ?_
    fin_cases a <;> fin_cases b <;>
      (dsimp only [mk2, Matrix.of_apply];
       simp only [mul_zero, zero_mul, zero_add, neg_mul, mul_neg, neg_neg, neg_zero,
         hqq, hqq', neg_add_cancel])
  have hp3_01 : (mk2 0 (-1 : R) 1 (-1)) ^ 3 = (1 : Matrix (Fin 2) (Fin 2) R) := by
    rw [show (3 : ℕ) = 2 + 1 by omega, pow_add, pow_two, pow_one, hm, hm]
    refine Matrix.ext fun a b => ?_
    fin_cases a <;> fin_cases b <;> (dsimp only [mk2, Matrix.of_apply]; simp [Matrix.one_apply])
  let gen : Fin 2 → Matrix.GeneralLinearGroup (Fin 2) R := fun i =>
    { val := heckeGen q i
      inv := inv i
      val_inv := by
        fin_cases i
        · change heckeGen q 0 * inv 0 = 1; rw [h0, hi0, hm]
          refine Matrix.ext fun r s => ?_
          fin_cases r <;> fin_cases s <;>
            (dsimp only [mk2, Matrix.of_apply]; simp [Matrix.one_apply, hqq, hqq']; try ring)
        · change heckeGen q 1 * inv 1 = 1; rw [h1, hi1, hm]
          refine Matrix.ext fun r s => ?_
          fin_cases r <;> fin_cases s <;>
            (dsimp only [mk2, Matrix.of_apply]; simp [Matrix.one_apply, hqq, hqq']; try ring)
      inv_val := by
        fin_cases i
        · change inv 0 * heckeGen q 0 = 1; rw [hi0, h0, hm]
          refine Matrix.ext fun r s => ?_
          fin_cases r <;> fin_cases s <;>
            (dsimp only [mk2, Matrix.of_apply]; simp [Matrix.one_apply, hqq, hqq']; try ring)
        · change inv 1 * heckeGen q 1 = 1; rw [hi1, h1, hm]
          refine Matrix.ext fun r s => ?_
          fin_cases r <;> fin_cases s <;>
            (dsimp only [mk2, Matrix.of_apply]; simp [Matrix.one_apply, hqq, hqq']; try ring) }
  let ρ : B3 →* Matrix.GeneralLinearGroup (Fin 2) R :=
    PresentedGroup.toGroup (f := gen) fun r hr => by
      simp only [braidRels3, Set.mem_singleton_iff] at hr
      subst hr
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      apply mul_inv_eq_one.mpr; apply Units.ext
      rw [Units.val_mul, Units.val_mul, Units.val_mul, Units.val_mul]
      change heckeGen q 0 * heckeGen q 1 * heckeGen q 0 = heckeGen q 1 * heckeGen q 0 * heckeGen q 1
      rw [h0, h1, hm, hm, hm, hm]
      refine Matrix.ext fun a b => ?_
      fin_cases a <;> fin_cases b <;>
        (dsimp only [mk2, Matrix.of_apply];
         first | ring | linear_combination -(((q : R) - ((q⁻¹ : Rˣ) : R)) * hqq) |
           linear_combination ((q : R) - ((q⁻¹ : Rˣ) : R)) * hqq |
           linear_combination ((q⁻¹ : Rˣ) : R) * hqq |
           linear_combination -((q⁻¹ : Rˣ) : R) * hqq |
           linear_combination (q : R) * hqq |
           linear_combination -(q : R) * hqq)
  refine ⟨ρ, fun i => by simp [ρ, gen], ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · change (heckeGen q 0 - (q : R) • 1) * (heckeGen q 0 + ((q⁻¹ : Rˣ) : R) • 1) = 0
      rw [h0]
      have hL : mk2 (q : R) (-((q⁻¹ : Rˣ) : R)) 0 (-((q⁻¹ : Rˣ) : R)) - (q : R) • 1 =
          mk2 0 (-((q⁻¹ : Rˣ) : R)) 0 (-((q : R) + ((q⁻¹ : Rˣ) : R))) := by
        refine Matrix.ext fun a b => ?_; fin_cases a <;> fin_cases b <;>
          (dsimp only [mk2, Matrix.of_apply]; simp [Matrix.one_apply]; try ring)
      have hR : mk2 (q : R) (-((q⁻¹ : Rˣ) : R)) 0 (-((q⁻¹ : Rˣ) : R)) + ((q⁻¹ : Rˣ) : R) • 1 =
          mk2 ((q : R) + ((q⁻¹ : Rˣ) : R)) (-((q⁻¹ : Rˣ) : R)) 0 0 := by
        refine Matrix.ext fun a b => ?_; fin_cases a <;> fin_cases b <;>
          (dsimp only [mk2, Matrix.of_apply]; simp [Matrix.one_apply]; try ring)
      rw [hL, hR, hm]
      refine Matrix.ext fun a b => ?_; fin_cases a <;> fin_cases b <;> (dsimp only [mk2, Matrix.of_apply]; simp)
    · change (heckeGen q 1 - (q : R) • 1) * (heckeGen q 1 + ((q⁻¹ : Rˣ) : R) • 1) = 0
      rw [h1]
      have hL : mk2 (-((q⁻¹ : Rˣ) : R)) 0 (-(q : R)) (q : R) - (q : R) • 1 =
          mk2 (-((q : R) + ((q⁻¹ : Rˣ) : R))) 0 (-(q : R)) 0 := by
        refine Matrix.ext fun a b => ?_; fin_cases a <;> fin_cases b <;>
          (dsimp only [mk2, Matrix.of_apply]; simp [Matrix.one_apply]; try ring)
      have hR : mk2 (-((q⁻¹ : Rˣ) : R)) 0 (-(q : R)) (q : R) + ((q⁻¹ : Rˣ) : R) • 1 =
          mk2 0 0 (-(q : R)) ((q : R) + ((q⁻¹ : Rˣ) : R)) := by
        refine Matrix.ext fun a b => ?_; fin_cases a <;> fin_cases b <;>
          (dsimp only [mk2, Matrix.of_apply]; simp [Matrix.one_apply]; try ring)
      rw [hL, hR, hm]
      refine Matrix.ext fun a b => ?_; fin_cases a <;> fin_cases b <;> (dsimp only [mk2, Matrix.of_apply]; simp)
  · let detHom : B3 →* Rˣ := (Matrix.GeneralLinearGroup.det (n := Fin 2) (R := R)).comp ρ
    let rhsHom : B3 →* Rˣ :=
      { toFun := fun w => (-1 : Rˣ) ^ (expSum3 w).toAdd
        map_one' := by simp [map_one]
        map_mul' := fun x y => by simp [map_mul, zpow_add] }
    have hhom : ∀ w : B3, detHom w = rhsHom w := by
      let S : Subgroup B3 :=
        { carrier := {w | detHom w = rhsHom w}
          one_mem' := by simp [map_one]
          mul_mem' := fun {x y} hx hy => by change detHom (x * y) = rhsHom (x * y); rw [map_mul, map_mul, hx, hy]
          inv_mem' := fun {x} hx => by change detHom x⁻¹ = rhsHom x⁻¹; rw [map_inv, map_inv, hx] }
      have hle : Subgroup.closure (Set.range (PresentedGroup.of : Fin 2 → B3)) ≤ S :=
        (Subgroup.closure_le S).mpr <| by
          rintro _ ⟨i, rfl⟩; apply Units.ext
          change (ρ (PresentedGroup.of i)).val.det = (((-1 : Rˣ) ^ (expSum3 (PresentedGroup.of i)).toAdd : Rˣ) : R)
          fin_cases i
          · simp only [ρ, PresentedGroup.toGroup.of, gen, expSum3,
              Fin.isValue, Fin.zero_eta, toAdd_ofAdd, zpow_one, Units.val_neg, Units.val_one]
            rw [h0, Matrix.det_fin_two]; dsimp only [mk2, Matrix.of_apply]; linear_combination -hqq
          · simp only [ρ, PresentedGroup.toGroup.of, gen, expSum3,
              Fin.isValue, Fin.mk_one, toAdd_ofAdd, zpow_one, Units.val_neg, Units.val_one]
            rw [h1, Matrix.det_fin_two]; dsimp only [mk2, Matrix.of_apply]; linear_combination -hqq'
      rw [PresentedGroup.closure_range_of] at hle
      exact fun w => hle trivial
    intro w
    exact congr_arg Units.val (hhom w)
  · simp only [map_pow, map_mul, ρ, PresentedGroup.toGroup.of, Units.val_pow_eq_pow_val,
      Units.val_mul, gen]
    exact (congrArg (· ^ 3) hprod01).trans hp3_01

private lemma soN_part (N : ℕ) (hN : 3 ≤ N) (hodd : Odd N) :
    let q := soNRoot N
    (q : ℂ) ^ (2 * N) = -1 ∧
    (q : ℂ) ^ (4 * N) = 1 ∧
    (∀ L : Submodule ℂ (Fin 2 → ℂ),
      (∀ i : Fin 2, ∀ v ∈ L, (heckeGen q i).mulVec v ∈ L) → L = ⊥ ∨ L = ⊤) := by
  intro q
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq2N : (q : ℂ) ^ (2 * N) = -1 := by
    change (Complex.exp (↑Real.pi * Complex.I / (2 * (N : ℂ)))) ^ (2 * N) = -1
    rw [← Complex.exp_nat_mul]
    have harg : ((2 * N : ℕ) : ℂ) * (↑Real.pi * Complex.I / (2 * (N : ℂ))) = ↑Real.pi * Complex.I := by
      push_cast; field_simp
    rw [harg, Complex.exp_pi_mul_I]
  have hq4N : (q : ℂ) ^ (4 * N) = 1 := by
    rw [show 4 * N = 2 * N + 2 * N by omega, pow_add, hq2N]; norm_num
  refine ⟨hq2N, hq4N, ?_⟩
  have hqq : (q : ℂ) * ((q⁻¹ : ℂˣ) : ℂ) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hqne0 : (q : ℂ) ≠ 0 := q.ne_zero
  have hqi_ne0 : ((q⁻¹ : ℂˣ) : ℂ) ≠ 0 := q⁻¹.ne_zero
  have hq2_ne_neg1 : (q : ℂ) ^ 2 ≠ -1 := by
    intro h
    change (Complex.exp (↑Real.pi * Complex.I / (2 * (N : ℂ)))) ^ 2 = -1 at h
    rw [← Complex.exp_nat_mul] at h
    have harg : ((2 : ℕ) : ℂ) * (↑Real.pi * Complex.I / (2 * (N : ℂ))) =
        ↑(Real.pi / (N : ℝ)) * Complex.I := by
      push_cast; field_simp
    rw [harg, Complex.exp_mul_I] at h
    have him := congr_arg Complex.im h
    simp only [Complex.add_im, Complex.mul_im, Complex.cos_ofReal_im, Complex.sin_ofReal_re,
      Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add, Complex.neg_im,
      Complex.one_im, neg_zero] at him
    have hpos : 0 < Real.sin (Real.pi / (N : ℝ)) :=
      Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (Nat.cast_pos.mpr (by omega)))
        (div_lt_self Real.pi_pos (by exact_mod_cast (show 1 < N by omega)))
    linarith
  have hq6_ne1 : (q : ℂ) ^ 6 ≠ 1 := by
    intro h
    change (Complex.exp (↑Real.pi * Complex.I / (2 * (N : ℂ)))) ^ 6 = 1 at h
    rw [← Complex.exp_nat_mul] at h
    have harg : ((6 : ℕ) : ℂ) * (↑Real.pi * Complex.I / (2 * (N : ℂ))) =
        ↑(3 * Real.pi / (N : ℝ)) * Complex.I := by
      push_cast; field_simp; ring
    rw [harg, Complex.exp_mul_I] at h
    have hre := congr_arg Complex.re h
    simp only [Complex.add_re, Complex.mul_re, Complex.cos_ofReal_re, Complex.sin_ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, Complex.one_re] at hre
    have hpos_arg : 0 < 3 * Real.pi / (N : ℝ) :=
      div_pos (mul_pos (by norm_num) Real.pi_pos) (Nat.cast_pos.mpr (by omega))
    have hle_pi : 3 * Real.pi / (N : ℝ) ≤ Real.pi := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega))]
      have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      nlinarith [Real.pi_pos]
    have hlt1 : Real.cos (3 * Real.pi / (N : ℝ)) < 1 := by
      have : Real.cos (3 * Real.pi / (N : ℝ)) < Real.cos 0 :=
        Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨le_rfl, Real.pi_pos.le⟩)
          (Set.mem_Icc.mpr ⟨hpos_arg.le, hle_pi⟩) hpos_arg
      rwa [Real.cos_zero] at this
    linarith
  have hcyc_ne0 : (q : ℂ) ^ 4 + (q : ℂ) ^ 2 + 1 ≠ 0 := by
    intro h
    apply hq6_ne1
    linear_combination ((q : ℂ) ^ 2 - 1) * h
  intro L hL
  by_cases hbot : L = ⊥
  · exact Or.inl hbot
  · right
    have hne : ∃ v ∈ L, v ≠ 0 := by
      by_contra h; push Not at h; apply hbot; ext v; simp only [Submodule.mem_bot]
      exact ⟨fun hv => h v hv, fun hv => hv ▸ L.zero_mem⟩
    obtain ⟨v, hvL, hvne⟩ := hne
    have hT0v : (heckeGen q 0).mulVec v ∈ L := hL 0 v hvL
    have hT1v : (heckeGen q 1).mulVec v ∈ L := hL 1 v hvL
    have hspan_top : ∀ u w : Fin 2 → ℂ, u ∈ L → w ∈ L → u 0 * w 1 - u 1 * w 0 ≠ 0 → L = ⊤ := by
      intro u w hu hw hdet
      rw [eq_top_iff]; intro x _
      let α : ℂ := (x 0 * w 1 - x 1 * w 0) / (u 0 * w 1 - u 1 * w 0)
      let β : ℂ := (u 0 * x 1 - u 1 * x 0) / (u 0 * w 1 - u 1 * w 0)
      have hx : x = α • u + β • w := by
        have hdet' : w 1 * u 0 - w 0 * u 1 ≠ 0 := by
          intro h; exact hdet (by linear_combination h)
        funext i; fin_cases i
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, α, β]
          field_simp [hdet, hdet']; ring
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.mk_one, α, β]
          field_simp [hdet, hdet']; ring
      rw [hx]; exact L.add_mem (L.smul_mem α hu) (L.smul_mem β hw)
    by_cases hv1 : v 1 = 0
    · have hv0 : v 0 ≠ 0 := fun h0 => hvne (funext fun i => by fin_cases i <;> assumption)
      have hdet : v 0 * ((heckeGen q 1).mulVec v 1) - v 1 * ((heckeGen q 1).mulVec v 0) ≠ 0 := by
        simp [heckeGen, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv1, hv0, hqne0]
      exact hspan_top v _ hvL hT1v hdet
    · -- Form v0 := T0 v + q⁻¹ v = (q + q⁻¹) v0 * e0 - q⁻¹ v1 * e0 ∈ L
      let u : Fin 2 → ℂ := (heckeGen q 0).mulVec v + ((q⁻¹ : ℂˣ) : ℂ) • v
      have huL : u ∈ L := L.add_mem hT0v (L.smul_mem _ hvL)
      have hu1 : u 1 = 0 := by
        simp [u, heckeGen, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      by_cases hu0 : u 0 = 0
      · -- u = 0 means (q + q⁻¹) v0 - q⁻¹ v1 = 0, so (q² + 1) v0 = v1
        have hrel : ((q : ℂ) ^ 2 + 1) * v 0 = v 1 := by
          have h0eq : (q : ℂ) * v 0 + -((q⁻¹ : ℂˣ) : ℂ) * v 1 + ((q⁻¹ : ℂˣ) : ℂ) * v 0 = 0 := by
            simpa [u, heckeGen, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hu0
          have hm := congr_arg ((q : ℂ) * ·) h0eq
          simp only [mul_zero] at hm
          linear_combination hm - (v 0 - v 1) * hqq
        have hv0 : v 0 ≠ 0 := fun h0 => hv1 (by rw [← hrel, h0, mul_zero])
        have hdet : v 0 * ((heckeGen q 1).mulVec v 1) - v 1 * ((heckeGen q 1).mulVec v 0) ≠ 0 := by
          have hd : v 0 * ((heckeGen q 1).mulVec v 1) - v 1 * ((heckeGen q 1).mulVec v 0) =
              (((q⁻¹ : ℂˣ) : ℂ) * ((q : ℂ) ^ 4 + (q : ℂ) ^ 2 + 1)) * (v 0) ^ 2 := by
            have h10 : (heckeGen q 1).mulVec v 0 = -((q⁻¹ : ℂˣ) : ℂ) * v 0 := by
              simp [heckeGen, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
            have h11 : (heckeGen q 1).mulVec v 1 = -(q : ℂ) * v 0 + (q : ℂ) * v 1 := by
              simp [heckeGen, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
            rw [h10, h11, ← hrel]
            linear_combination -(q : ℂ) ^ 3 * (v 0) ^ 2 * hqq
          rw [hd]
          exact mul_ne_zero (mul_ne_zero hqi_ne0 hcyc_ne0) (pow_ne_zero 2 hv0)
        exact hspan_top v _ hvL hT1v hdet
      · have hT1u : (heckeGen q 1).mulVec u ∈ L := hL 1 u huL
        have hdet : u 0 * ((heckeGen q 1).mulVec u 1) - u 1 * ((heckeGen q 1).mulVec u 0) ≠ 0 := by
          simp [heckeGen, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hu1, hu0, hqne0]
        exact hspan_top u _ huL hT1u hdet

private lemma so3_order :
    let q := soNRoot 3
    ∀ i : Fin 2, heckeGen q i ^ 6 = -1 ∧ heckeGen q i ^ 12 = 1 := by
  intro q i
  have hqq : (q : ℂ) * ((q⁻¹ : ℂˣ) : ℂ) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hq3 : (q : ℂ) ^ 3 = Complex.I := by
    change (Complex.exp (↑Real.pi * Complex.I / (2 * (3 : ℂ)))) ^ 3 = Complex.I
    rw [← Complex.exp_nat_mul]
    have harg : ((3 : ℕ) : ℂ) * (↑Real.pi * Complex.I / (2 * (3 : ℂ))) = ↑(Real.pi / 2) * Complex.I := by
      push_cast; field_simp
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hq6 : (q : ℂ) ^ 6 = -1 := by
    rw [show 6 = 3 + 3 by omega, pow_add, hq3]; simp
  have hqi3 : ((q⁻¹ : ℂˣ) : ℂ) ^ 3 = -Complex.I := by
    have hmul : (q : ℂ) ^ 3 * ((q⁻¹ : ℂˣ) : ℂ) ^ 3 = 1 := by
      rw [← mul_pow, hqq, one_pow]
    rw [hq3] at hmul
    linear_combination -Complex.I * hmul + ((q⁻¹ : ℂˣ) : ℂ) ^ 3 * (by simp [Complex.I_sq] : Complex.I ^ 2 + 1 = 0)
  have hq2_add : (q : ℂ) ^ 2 + ((q⁻¹ : ℂˣ) : ℂ) ^ 2 = 1 := by
    have hfac : ((q : ℂ) ^ 2 + 1) * ((q : ℂ) ^ 4 - (q : ℂ) ^ 2 + 1) = 0 := by
      linear_combination hq6
    have hne : (q : ℂ) ^ 2 + 1 ≠ 0 := by
      intro h
      have h1 : (q : ℂ) ^ 3 = -(q : ℂ) := by linear_combination (q : ℂ) * h
      rw [hq3] at h1
      have h2 : (q : ℂ) = -Complex.I := by linear_combination h1
      have hre : (q : ℂ).re = Real.cos (Real.pi / 6) := by
        change (Complex.exp (↑Real.pi * Complex.I / (2 * (3 : ℂ)))).re = Real.cos (Real.pi / 6)
        rw [show (↑Real.pi * Complex.I / (2 * (3 : ℂ))) = ↑(Real.pi / 6) * Complex.I by push_cast; ring,
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp
      rw [h2, Real.cos_pi_div_six] at hre
      simp at hre
      have hpos : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
      linarith
    have hcyc : (q : ℂ) ^ 4 - (q : ℂ) ^ 2 + 1 = 0 := (mul_eq_zero.mp hfac).resolve_left hne
    linear_combination ((q⁻¹ : ℂˣ) : ℂ) ^ 2 * hcyc -
      (((q : ℂ) ^ 2 - 1) * ((q : ℂ) * ((q⁻¹ : ℂˣ) : ℂ) + 1)) * hqq
  have hpow3 : heckeGen q i ^ 3 = Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    let mk2 (a b c d : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun r s => match r, s with | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d
    have hm : ∀ (a b c d e f g h : ℂ),
        mk2 a b c d * mk2 e f g h =
        mk2 (a * e + b * g) (a * f + b * h) (c * e + d * g) (c * f + d * h) := by
      intro a b c d e f g h; refine Matrix.ext fun r s => ?_
      rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases r <;> fin_cases s <;> rfl
    have h0 : heckeGen q 0 = mk2 (q : ℂ) (-((q⁻¹ : ℂˣ) : ℂ)) 0 (-((q⁻¹ : ℂˣ) : ℂ)) := by
      ext r s; fin_cases r <;> fin_cases s <;> rfl
    have h1 : heckeGen q 1 = mk2 (-((q⁻¹ : ℂˣ) : ℂ)) 0 (-(q : ℂ)) (q : ℂ) := by
      ext r s; fin_cases r <;> fin_cases s <;> rfl
    have hqi_sub : (q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ) = Complex.I := by
      change Complex.exp (↑Real.pi * Complex.I / (2 * (3 : ℂ))) -
        (Complex.exp (↑Real.pi * Complex.I / (2 * (3 : ℂ))))⁻¹ = Complex.I
      rw [← Complex.exp_neg]
      have ha : (↑Real.pi * Complex.I / (2 * (3 : ℂ))) = ↑(Real.pi / 6) * Complex.I := by
        push_cast; ring
      rw [ha, show -(↑(Real.pi / 6) * Complex.I) = ↑(-(Real.pi / 6)) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      have hsin : Real.sin (Real.pi / 6) = 1 / 2 := Real.sin_pi_div_six
      push_cast [hsin]; ring
    have hq2qi : (q : ℂ) ^ 2 * ((q⁻¹ : ℂˣ) : ℂ) = (q : ℂ) := by
      calc (q : ℂ) ^ 2 * ((q⁻¹ : ℂˣ) : ℂ) = (q : ℂ) * ((q : ℂ) * ((q⁻¹ : ℂˣ) : ℂ)) := by ring
        _ = (q : ℂ) := by rw [hqq, mul_one]
    have hqqi2 : (q : ℂ) * ((q⁻¹ : ℂˣ) : ℂ) ^ 2 = ((q⁻¹ : ℂˣ) : ℂ) := by
      calc (q : ℂ) * ((q⁻¹ : ℂˣ) : ℂ) ^ 2 = ((q : ℂ) * ((q⁻¹ : ℂˣ) : ℂ)) * ((q⁻¹ : ℂˣ) : ℂ) := by ring
        _ = ((q⁻¹ : ℂˣ) : ℂ) := by rw [hqq, one_mul]
    fin_cases i
    · change heckeGen q 0 ^ 3 = Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)
      rw [show (3 : ℕ) = 2 + 1 by omega, pow_add, pow_two, pow_one, h0, hm, hm]
      refine Matrix.ext fun a b => ?_
      fin_cases a <;> fin_cases b <;>
        (dsimp only [mk2, Matrix.of_apply];
         simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.mk.injEq,
          Nat.reduceEqDiff, ite_true, ite_false, mul_one, mul_zero])
      · rw [← hq3]; ring
      · rw [show ((q : ℂ) * (q : ℂ) + 0) * -((q⁻¹ : ℂˣ) : ℂ) +
            ((q : ℂ) * -((q⁻¹ : ℂˣ) : ℂ) + -((q⁻¹ : ℂˣ) : ℂ) * -((q⁻¹ : ℂˣ) : ℂ)) * -((q⁻¹ : ℂˣ) : ℂ) =
            (q : ℂ) * ((q⁻¹ : ℂˣ) : ℂ) ^ 2 - (q : ℂ) ^ 2 * ((q⁻¹ : ℂˣ) : ℂ) - ((q⁻¹ : ℂˣ) : ℂ) ^ 3 by ring,
          hq2qi, hqqi2, hqi3]
        linear_combination -hqi_sub
      · ring
      · rw [show (0 * (q : ℂ) + 0) * -((q⁻¹ : ℂˣ) : ℂ) +
            (0 * -((q⁻¹ : ℂˣ) : ℂ) + -((q⁻¹ : ℂˣ) : ℂ) * -((q⁻¹ : ℂˣ) : ℂ)) * -((q⁻¹ : ℂˣ) : ℂ) =
            -(((q⁻¹ : ℂˣ) : ℂ) ^ 3) by ring, hqi3]; ring
    · change heckeGen q 1 ^ 3 = Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)
      rw [show (3 : ℕ) = 2 + 1 by omega, pow_add, pow_two, pow_one, h1, hm, hm]
      refine Matrix.ext fun a b => ?_
      fin_cases a <;> fin_cases b <;>
        (dsimp only [mk2, Matrix.of_apply];
         simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.mk.injEq,
          Nat.reduceEqDiff, ite_true, ite_false, mul_one, mul_zero])
      · rw [show (-((q⁻¹ : ℂˣ) : ℂ) * -((q⁻¹ : ℂˣ) : ℂ) + 0 * -(q : ℂ)) * -((q⁻¹ : ℂˣ) : ℂ) +
            (0 + 0 * (q : ℂ)) * -(q : ℂ) = -(((q⁻¹ : ℂˣ) : ℂ) ^ 3) by ring, hqi3]; ring
      · ring
      · rw [show (-(q : ℂ) * -((q⁻¹ : ℂˣ) : ℂ) + (q : ℂ) * -(q : ℂ)) * -((q⁻¹ : ℂˣ) : ℂ) +
            (0 + (q : ℂ) * (q : ℂ)) * -(q : ℂ) =
            (q : ℂ) ^ 2 * ((q⁻¹ : ℂˣ) : ℂ) - (q : ℂ) * ((q⁻¹ : ℂˣ) : ℂ) ^ 2 - (q : ℂ) ^ 3 by ring,
          hq2qi, hqqi2, hq3]
        linear_combination hqi_sub
      · rw [← hq3]; ring
  have hpow6 : heckeGen q i ^ 6 = -1 := by
    rw [show 6 = 3 + 3 by omega, pow_add, hpow3, smul_mul_smul_comm, mul_one,
      Complex.I_mul_I, neg_one_smul]
  have hpow12 : heckeGen q i ^ 12 = 1 := by
    rw [show 12 = 6 + 6 by omega, pow_add, hpow6]; simp
  exact ⟨hpow6, hpow12⟩

end OMAMo27717Proof

theorem OMA.solution : type_of% @OMA.S_mo_27717.main :=
  ⟨OMAMo27717Proof.hecke_part, OMAMo27717Proof.soN_part, OMAMo27717Proof.so3_order⟩
