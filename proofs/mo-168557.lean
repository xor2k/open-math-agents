import OMAStatements.S_mo_168557
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Tactic

open scoped Matrix.Norms.L2Operator

namespace OMA.S_mo_168557

private noncomputable def phase (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

private theorem phase_chord_mono {s t : ℝ} (hst : |s| ≤ |t|) (ht : |t| ≤ Real.pi) :
    ‖phase s - 1‖ ≤ ‖phase t - 1‖ := by
  have hn (r : ℝ) : ‖phase r - 1‖ ^ 2 = 2 * (1 - Real.cos |r|) := by
    rw [phase, Complex.norm_sub_one_sq_eq_of_norm_eq_one (Complex.norm_exp_ofReal_mul_I r),
      Complex.exp_ofReal_mul_I_re, Real.cos_abs]
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg s) ht hst
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [hn, hn]
  linarith

/-- The arithmetic mean of the arguments relative to `ω` produces a root of unity. -/
private theorem root_of_product {ι : Type*} [Fintype ι] [Nonempty ι]
    (values : ι → ℂ) (ω : ℂ) (hω : ‖ω‖ = 1) (hvalues : ∀ i, ‖values i‖ = 1)
    (hprod : ∏ i, values i = 1) :
    ∃ z : ℂ, z ^ Fintype.card ι = 1 ∧ ∃ i, ‖z - ω‖ ≤ ‖values i - ω‖ := by
  classical
  have hω₀ : ω ≠ 0 := by
    intro h
    simp [h] at hω
  let θ (i : ι) := Complex.arg (values i / ω)
  have hphase (i : ι) : phase (θ i) = values i / ω := by
    have hn : ‖values i / ω‖ = 1 := by rw [norm_div, hvalues i, hω, div_one]
    simpa only [phase, θ, hn, Complex.ofReal_one, one_mul] using
      Complex.norm_mul_exp_arg_mul_I (values i / ω)
  let a : ℝ := (∑ i, θ i) / Fintype.card ι
  have hm : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  refine ⟨phase a * ω, ?_, ?_⟩
  · have hs : (Fintype.card ι : ℂ) * ((a : ℂ) * Complex.I) =
        ∑ i, (θ i : ℂ) * Complex.I := by
      rw [← Finset.sum_mul, ← Complex.ofReal_sum, ← mul_assoc]
      congr 1
      have he : (Fintype.card ι : ℝ) * a = ∑ i, θ i := by
        dsimp [a]
        rw [mul_comm, div_mul_cancel₀ _ hm.ne']
      exact_mod_cast he
    calc
      (phase a * ω) ^ Fintype.card ι = (∏ i, phase (θ i)) * ∏ _i : ι, ω := by
        rw [mul_pow, Finset.prod_const, Finset.card_univ, phase, ← Complex.exp_nat_mul, hs,
          Complex.exp_sum]
        rfl
      _ = ∏ i, values i := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => by rw [hphase i, div_mul_cancel₀ _ hω₀]
      _ = 1 := hprod
  · obtain ⟨i, hi⟩ := Finite.exists_max (fun j => |θ j|)
    have ha : |a| ≤ |θ i| := by
      rw [show |a| = |∑ j, θ j| / (Fintype.card ι : ℝ) by simp [a, abs_div, abs_of_pos hm],
        div_le_iff₀ hm]
      calc
        |∑ j, θ j| ≤ ∑ j, |θ j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : ι, |θ i| := Finset.sum_le_sum fun j _ => hi j
        _ = _ := by simp [mul_comm]
    refine ⟨i, ?_⟩
    have hd (w : ℂ) : ‖w * ω - ω‖ = ‖w - 1‖ := by
      calc
        ‖w * ω - ω‖ = ‖(w - 1) * ω‖ := by rw [sub_mul, one_mul]
        _ = _ := by rw [norm_mul, hω, mul_one]
    calc
      ‖phase a * ω - ω‖ = ‖phase a - 1‖ := hd _
      _ ≤ ‖phase (θ i) - 1‖ := phase_chord_mono ha (Complex.abs_arg_le_pi _)
      _ = ‖values i - ω‖ := by rw [← hd, hphase, div_mul_cancel₀ _ hω₀]

private abbrev Mat (n : ℕ) := Matrix (MagneticIndex n) (MagneticIndex n) ℂ

private theorem defect_lower_bound (n : ℕ) (ω : ℂ) (hω : ‖ω‖ = 1)
    (U V : Matrix.unitaryGroup (MagneticIndex n) ℂ) :
    ∃ z : ℂ, z ^ (n + 1) = 1 ∧ ‖z - ω‖ ≤ weylDefect ω U V := by
  let P := V * U
  let C := (U * V) * P⁻¹
  have hCP : (C : Mat n) * (P : Mat n) = (U : Mat n) * (V : Mat n) := by
    change ((C * P : Matrix.unitaryGroup (MagneticIndex n) ℂ) : Mat n) = ↑(U * V)
    simp [C, mul_assoc]
  have hdet : (C : Mat n).det = 1 := by
    have h := congrArg Matrix.det hCP
    rw [Matrix.det_mul, Matrix.det_mul] at h
    apply mul_right_cancel₀ (Matrix.UnitaryGroup.det_isUnit P).ne_zero
    rw [h, one_mul]
    change _ = Matrix.det ((V : Mat n) * (U : Mat n))
    rw [Matrix.det_mul, mul_comm]
  have hnorm : ‖(C : Mat n) - ω • (1 : Mat n)‖ = weylDefect ω U V := by
    calc
      ‖(C : Mat n) - ω • (1 : Mat n)‖ =
          ‖((C : Mat n) - ω • (1 : Mat n)) * (P : Mat n)‖ :=
        (CStarRing.norm_mul_coe_unitary _ P).symm
      _ = weylDefect ω U V := by
        rw [sub_mul, smul_mul_assoc, one_mul, hCP]
        rfl
  have hdist {w : ℂ} (hw : w ∈ spectrum ℂ (C : Mat n)) :
      ‖w - ω‖ ≤ weylDefect ω U V := by
    rw [← hnorm]
    apply spectrum.norm_le_norm_of_mem
    have h := (spectrum.add_mem_iff (a := (C : Mat n)) (r := w - ω) (s := ω)).mp
      (by simpa using hw)
    simpa only [Algebra.algebraMap_eq_smul_one, sub_eq_add_neg, add_comm] using h
  let L := (C : Mat n).charpoly.roots.toList
  have hL : L.length = n + 1 := by
    change (C : Mat n).charpoly.roots.toList.length = _
    rw [Multiset.length_toList, ← (IsAlgClosed.splits _).natDegree_eq_card_roots,
      Matrix.charpoly_natDegree_eq_dim, ZMod.card]
  have : Nonempty (Fin L.length) := ⟨⟨0, by omega⟩⟩
  have hspec (i : Fin L.length) : L.get i ∈ spectrum ℂ (C : Mat n) := by
    apply Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
    apply Polynomial.isRoot_of_mem_roots
    rw [← Multiset.mem_toList]
    exact List.get_mem L i
  have hprod : ∏ i : Fin L.length, L.get i = 1 := by
    rw [← List.prod_ofFn, List.ofFn_get, ← Multiset.prod_coe]
    change (↑(C : Mat n).charpoly.roots.toList : Multiset ℂ).prod = 1
    rw [Multiset.coe_toList, ← Matrix.det_eq_prod_roots_charpoly, hdet]
  obtain ⟨z, hz, i, hi⟩ := root_of_product L.get ω hω
    (fun i => spectrum.norm_eq_one_of_unitary C.prop (hspec i)) hprod
  rw [Fintype.card_fin, hL] at hz
  exact ⟨z, hz, hi.trans (hdist (hspec i))⟩

private theorem defect_attained (n : ℕ) (ω z : ℂ) (hz : z ^ (n + 1) = 1) :
    ∃ U V : Matrix.unitaryGroup (MagneticIndex n) ℂ, weylDefect ω U V = ‖z - ω‖ := by
  have hzn : ‖z‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg z) zero_le_one (Nat.succ_ne_zero n)).mp
    rw [← norm_pow, hz, norm_one, one_pow]
  let d (i : MagneticIndex n) := z ^ i.val
  have hd (i : MagneticIndex n) : d (i + 1) = z * d i := by
    have hcast : i + 1 = ((i.val + 1 : ℕ) : MagneticIndex n) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
    change z ^ (i + 1).val = z * z ^ i.val
    rw [hcast, ZMod.val_natCast, ← pow_eq_pow_mod (i.val + 1) hz, pow_succ']
  let U : Matrix.unitaryGroup (MagneticIndex n) ℂ := ⟨Matrix.diagonal d, by
    apply Matrix.mem_unitaryGroup_iff.mpr
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one]
    congr 1
    funext i
    change d i * (starRingEnd ℂ) (d i) = 1
    have hi : ‖d i‖ = 1 := by simp [d, norm_pow, hzn]
    rw [Complex.mul_conj, ← Complex.sq_norm, hi]
    norm_num⟩
  let σ : Equiv.Perm (MagneticIndex n) := Equiv.addRight 1
  let τ : Equiv.Perm (MagneticIndex n) := σ.symm
  let V : Matrix.unitaryGroup (MagneticIndex n) ℂ := ⟨τ.permMatrix ℂ, by
    apply Matrix.mem_unitaryGroup_iff.mpr
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul]
    simp⟩
  have hUV : (U : Mat n) * (V : Mat n) = z • ((V : Mat n) * (U : Mat n)) := by
    ext i j
    change (Matrix.diagonal d * (V : Mat n)) i j = (z • ((V : Mat n) * Matrix.diagonal d)) i j
    rw [Matrix.diagonal_mul, Matrix.smul_apply, Matrix.mul_diagonal]
    change d i * (τ.permMatrix ℂ) i j = z * ((τ.permMatrix ℂ) i j * d j)
    simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Option.mem_some, τ]
    split_ifs with h
    · have hji : j + 1 = i := (Equiv.eq_symm_apply σ).mp h.symm
      rw [← hji, hd]
      simp
    · simp
  refine ⟨U, V, ?_⟩
  unfold weylDefect
  rw [hUV, ← sub_smul, norm_smul]
  change ‖z - ω‖ * ‖((V * U : Matrix.unitaryGroup (MagneticIndex n) ℂ) : Mat n)‖ = _
  rw [CStarRing.norm_coe_unitary, mul_one]

end OMA.S_mo_168557

theorem OMA.solution : type_of% @OMA.S_mo_168557.main :=
  ⟨OMA.S_mo_168557.defect_lower_bound, OMA.S_mo_168557.defect_attained⟩
