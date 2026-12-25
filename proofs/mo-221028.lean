import OMAStatements.S_mo_221028
import Mathlib

open Matrix CategoryTheory OMA.S_mo_221028

namespace Aux221028

lemma proj_apply {n : ℕ} (a : Fin n → ℂ) (i j : Fin n) : proj a i j = a i * star (a j) := rfl

lemma proj_mul {n : ℕ} (a : Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ) : M * proj a = vecMulVec (M *ᵥ a) (star a) := by
  rw [proj, mul_vecMulVec]

lemma proj_mulVec {n : ℕ} (a b : Fin n → ℂ) : proj a *ᵥ b = (star a ⬝ᵥ b) • a := by
  rw [proj, vecMulVec_mulVec]; ext; simp [mul_comm]

/-- the 2 x 2 submatrix on the coordinates u2, v1 -/
noncomputable def sub (q : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 2) (Fin 2) ℂ := q.submatrix ![1, 2] ![1, 2]

lemma e_mulVec (a : Fin 4 → ℂ) : e *ᵥ a = ![a 2, a 3, 0, 0] := by
  ext i; fin_cases i <;> simp [e, mulVec, dotProduct, Fin.sum_univ_four]

lemma star_unit {n : ℕ} {a : Fin n → ℂ} (h : a ⬝ᵥ star a = 1) : star a ⬝ᵥ a = 1 := by rw [dotProduct_comm]; exact h

lemma unit_basis : (![1, 0] : Fin 2 → ℂ) ⬝ᵥ star ![1, 0] = 1 := by simp [dotProduct, Fin.sum_univ_two]

lemma col_unit {a0 a1 b0 b1 : ℂ} (h1 : a0 * star a0 + a1 * star a1 = 1) (h2 : b0 * star b0 + b1 * star b1 = 1)
    (h3 : a0 * star b0 + a1 * star b1 = 0) : a1 * star a1 + b1 * star b1 = 1 := by
  have h3' : b0 * star a0 + b1 * star a1 = 0 := by
    have := congrArg star h3
    simpa [mul_comm] using this
  have hU : !![a0, a1; b0, b1] * !![star a0, star b0; star a1, star b1] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> first | exact h1 | exact h2 | exact h3 | exact h3'
  have hU' := mul_eq_one_comm.1 hU
  have := congrFun (congrFun hU' 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at this
  rw [Complex.star_def]
  linear_combination this

lemma sub_mem {x : Matrix (Fin 4) (Fin 4) ℂ × Matrix (Fin 4) (Fin 4) ℂ} (hx : x ∈ Springer) : sub x.2 ∈ P1 := by
  obtain ⟨⟨a, b, ha, hb, hab, hom, rfl⟩, h1, h2⟩ := hx
  have hab' : star a ⬝ᵥ b = 0 := by
    have := congrArg star hab
    simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star, star_zero] at this ⊢
    exact this
  have ea : e *ᵥ a = (star a ⬝ᵥ e *ᵥ a) • a := by
    have := congrArg (fun M => M *ᵥ a) h1
    simp only [← mulVec_mulVec, proj_mulVec, star_unit ha, one_smul] at this
    exact this.symm
  have eb : e *ᵥ b = (star a ⬝ᵥ e *ᵥ b) • a + (star b ⬝ᵥ e *ᵥ b) • b := by
    have := congrArg (fun M => M *ᵥ b) h2
    simp only [← mulVec_mulVec, add_mulVec, proj_mulVec, star_unit hb, one_smul, hab', zero_smul, zero_add] at this
    exact this.symm
  generalize star a ⬝ᵥ e *ᵥ a = l at ea
  generalize star a ⬝ᵥ e *ᵥ b = m at eb
  generalize star b ⬝ᵥ e *ᵥ b = k at eb
  rw [e_mulVec] at ea eb
  have ea0 := congrFun ea 0
  have ea1 := congrFun ea 1
  have ea2 := congrFun ea 2
  have ea3 := congrFun ea 3
  have eb0 := congrFun eb 0
  have eb1 := congrFun eb 1
  have eb2 := congrFun eb 2
  have eb3 := congrFun eb 3
  simp only [Matrix.cons_val, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at ea0 ea1 ea2 ea3 eb0 eb1 eb2 eb3
  have ha23 : a 2 = 0 ∧ a 3 = 0 := by
    by_cases hl : l = 0
    · simp [ea0, ea1, hl]
    · exact ⟨(mul_eq_zero.1 ea2.symm).resolve_left hl, (mul_eq_zero.1 ea3.symm).resolve_left hl⟩
  obtain ⟨a2, a3⟩ := ha23
  simp only [dotProduct, Fin.sum_univ_four, Pi.star_apply, a2, a3, zero_mul, add_zero] at ha hb hab
  have hom' : a 0 * b 3 + a 1 * b 2 = 0 := by
    simpa [om, dotProduct, mulVec, Fin.sum_univ_four, a2, a3] using hom
  have mat : ∀ c : Fin 2 → ℂ, c ⬝ᵥ star c = 1 → a 1 * star (a 1) + b 1 * star (b 1) = c 0 * star (c 0) →
      b 1 * star (b 2) = c 0 * star (c 1) → b 2 * star (b 1) = c 1 * star (c 0) → b 2 * star (b 2) = c 1 * star (c 1) →
      sub (proj a + proj b) ∈ P1 := by
    intro c hc h00 h01 h10 h11
    refine ⟨c, hc, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sub, proj_apply, a2] <;> assumption
  have caseA : b 2 = 0 → b 3 = 0 → sub (proj a + proj b) ∈ P1 := by
    intro b2 b3
    simp only [b2, b3, zero_mul, add_zero] at hb
    refine mat ![1, 0] unit_basis ?_ ?_ ?_ ?_ <;> simp [b2]
    exact col_unit ha hb hab
  by_cases hk : k = 0
  · simp only [hk, zero_mul, add_zero] at eb0 eb1
    by_cases hm : m = 0
    · exact caseA (by rw [eb0, hm, zero_mul]) (by rw [eb1, hm, zero_mul])
    have h01 : a 0 * a 1 = 0 := by
      rw [eb0, eb1] at hom'
      have : (2 * m) * (a 0 * a 1) = 0 := by linear_combination hom'
      exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero two_ne_zero hm)
    rcases mul_eq_zero.1 h01 with h | h
    · have b2 : b 2 = 0 := by rw [eb0, h, mul_zero]
      have a1 : a 1 ≠ 0 := by rintro h'; simp [h, h'] at ha
      have b1 : b 1 = 0 := by
        rw [h, zero_mul, zero_add] at hab
        exact star_eq_zero.1 ((mul_eq_zero.1 hab).resolve_left a1)
      rw [h, zero_mul, zero_add] at ha
      refine mat ![1, 0] unit_basis ?_ ?_ ?_ ?_ <;> simp [b2, b1]
      exact ha
    · have b3 : b 3 = 0 := by rw [eb1, h, mul_zero]
      have a0 : a 0 ≠ 0 := by rintro h'; simp [h, h'] at ha
      have b0 : b 0 = 0 := by
        rw [h, zero_mul, add_zero] at hab
        exact star_eq_zero.1 ((mul_eq_zero.1 hab).resolve_left a0)
      simp only [b0, b3, zero_mul, zero_add, add_zero] at hb
      refine mat ![b 1, b 2] ?_ ?_ ?_ ?_ ?_ <;> simp [h, dotProduct, Fin.sum_univ_two]
      exact hb
  · exact caseA ((mul_eq_zero.1 (by linear_combination k * 0 + (-1 : ℂ) * eb2 - m * a2 : k * b 2 = 0)).resolve_left hk)
      ((mul_eq_zero.1 (by linear_combination k * 0 + (-1 : ℂ) * eb3 - m * a3 : k * b 3 = 0)).resolve_left hk)

/-- 4 x 4 matrix from the unit vector (1 + z)/2, (1 - z)/2 rotation, z on the unit circle: the path in Sp_4 -/
noncomputable def g (z : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![(1 + z) / 2, (1 - z) / 2, 0, 0; (1 - z) / 2, (1 + z) / 2, 0, 0;
    0, 0, (1 + star z) / 2, (1 - star z) / 2; 0, 0, (1 - star z) / 2, (1 + star z) / 2]

lemma g_unitary {z : ℂ} (hz : z * star z = 1) : (g z)ᴴ * g z = 1 := by
  have hz' : (starRingEnd ℂ) z * z = 1 := by rw [mul_comm]; exact hz
  have h2 : (starRingEnd ℂ) 2 = 2 := map_ofNat _ 2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [g, Matrix.mul_apply, Fin.sum_univ_four, h2] <;>
    first | linear_combination (1 / 2 : ℂ) * hz' | linear_combination (-1 / 2 : ℂ) * hz'

lemma g_sympl {z : ℂ} (hz : z * star z = 1) : (g z)ᵀ * om * g z = om := by
  have hz'' : z * (starRingEnd ℂ) z = 1 := hz
  ext i j
  fin_cases i <;> fin_cases j <;> simp [g, om, Matrix.mul_apply, Fin.sum_univ_four] <;>
    first | linear_combination (1 / 2 : ℂ) * hz'' | linear_combination (-1 / 2 : ℂ) * hz'' | ring

lemma proj_conj {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (a : Fin n → ℂ) : M * proj a * Mᴴ = proj (M *ᵥ a) := by
  rw [proj, proj, mul_vecMulVec, vecMulVec_mul, star_mulVec]

lemma flag_move {M : Matrix (Fin 4) (Fin 4) ℂ} (h1 : Mᴴ * M = 1) (h2 : Mᵀ * om * M = om)
    {x : Matrix (Fin 4) (Fin 4) ℂ × Matrix (Fin 4) (Fin 4) ℂ} (hx : x ∈ FlagVar) : (M * x.1 * Mᴴ, M * x.2 * Mᴴ) ∈ FlagVar := by
  obtain ⟨a, b, ha, hb, hab, hom, rfl⟩ := hx
  have hu : ∀ c d : Fin 4 → ℂ, (M *ᵥ c) ⬝ᵥ star (M *ᵥ d) = c ⬝ᵥ star d := by
    intro c d
    rw [star_mulVec, dotProduct_comm, ← dotProduct_mulVec, mulVec_mulVec, h1, one_mulVec, dotProduct_comm]
  refine ⟨M *ᵥ a, M *ᵥ b, by rw [hu, ha], by rw [hu, hb], by rw [hu, hab], ?_, ?_⟩
  · have : (M *ᵥ a) ⬝ᵥ om *ᵥ (M *ᵥ b) = a ⬝ᵥ (Mᵀ * om * M) *ᵥ b := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, ← vecMul_transpose, ← dotProduct_mulVec]
    rw [this, h2, hom]
  · ext1
    · exact proj_conj _ _
    · simp only [mul_add, add_mul, proj_conj]

def b1 (c : Fin 2 → ℂ) : Fin 4 → ℂ := ![0, c 0, c 1, 0]
def b2 (c : Fin 2 → ℂ) : Fin 4 → ℂ := ![c 0, 0, 0, c 1]

/-- embeddings of 2 x 2 matrices on the coordinates u2, v1 and u1, v2 -/
def m1 (r : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ := !![1, 0, 0, 0; 0, r 0 0, r 0 1, 0; 0, r 1 0, r 1 1, 0; 0, 0, 0, 0]
def m2 (r : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ := !![r 0 0, 0, 0, r 0 1; 0, 1, 0, 0; 0, 0, 0, 0; r 1 0, 0, 0, r 1 1]
def l1 : Matrix (Fin 4) (Fin 4) ℂ := !![1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
def l2 : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

lemma mem1 {r : Matrix (Fin 2) (Fin 2) ℂ} (hr : r ∈ P1) : (l1, m1 r) ∈ Springer := by
  obtain ⟨c, hc, rfl⟩ := hr
  simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply] at hc
  refine ⟨⟨![1, 0, 0, 0], b1 c, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp [dotProduct, Fin.sum_univ_four]
  · simpa [dotProduct, Fin.sum_univ_four, b1] using hc
  · simp [dotProduct, Fin.sum_univ_four, b1]
  · simp [dotProduct, mulVec, Fin.sum_univ_four, b1, om]
  · ext1 <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [l1, m1, proj_apply, b1]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [l1, e, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [m1, e, Matrix.mul_apply, Fin.sum_univ_four]

lemma mem2 {r : Matrix (Fin 2) (Fin 2) ℂ} (hr : r ∈ P1) : (l2, m2 r) ∈ Springer := by
  obtain ⟨c, hc, rfl⟩ := hr
  simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply] at hc
  refine ⟨⟨![0, 1, 0, 0], b2 c, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp [dotProduct, Fin.sum_univ_four]
  · simpa [dotProduct, Fin.sum_univ_four, b2] using hc
  · simp [dotProduct, Fin.sum_univ_four, b2]
  · simp [dotProduct, mulVec, Fin.sum_univ_four, b2, om]
  · ext1 <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [l2, m2, proj_apply, b2]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [l2, e, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [m2, e, Matrix.mul_apply, Fin.sum_univ_four]

lemma cont_m1 : Continuous m1 := by
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [m1] <;> fun_prop

lemma cont_m2 : Continuous m2 := by
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [m2] <;> fun_prop

lemma cont_g : Continuous g := by
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [g] <;> fun_prop

def i1 : C(P1, Springer) := ⟨fun r => ⟨(l1, m1 r.1), mem1 r.2⟩,
  Continuous.subtype_mk (continuous_const.prodMk (cont_m1.comp continuous_subtype_val)) _⟩
def i2 : C(P1, Springer) := ⟨fun r => ⟨(l2, m2 r.1), mem2 r.2⟩,
  Continuous.subtype_mk (continuous_const.prodMk (cont_m2.comp continuous_subtype_val)) _⟩

noncomputable def phi : C(Springer, P1) := ⟨fun x => ⟨sub x.1.2, sub_mem x.2⟩,
  Continuous.subtype_mk (Continuous.matrix_submatrix (continuous_snd.comp continuous_subtype_val) _ _) _⟩

lemma phi_i1 : phi.comp i1 = ContinuousMap.id P1 := by
  ext r i j
  fin_cases i <;> fin_cases j <;> simp [phi, i1, sub, m1]

noncomputable def base : P1 := ⟨proj ![1, 0], ![1, 0], unit_basis, rfl⟩

lemma phi_i2 : phi.comp i2 = ContinuousMap.const P1 base := by
  ext r i j
  fin_cases i <;> fin_cases j <;> simp [phi, i2, sub, m2, base, proj_apply]

lemma g_one : g 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [g] <;> norm_num

noncomputable def zt (t : ℝ) : ℂ := Complex.exp (((Real.pi * t : ℝ) : ℂ) * Complex.I)

lemma zt_unit (t : ℝ) : zt t * star (zt t) = 1 := by
  have h : ‖zt t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have := Complex.mul_conj (zt t)
  rw [Complex.normSq_eq_norm_sq, h] at this
  simpa using this

lemma move_end (r : Matrix (Fin 2) (Fin 2) ℂ) : (g (-1) * l1 * (g (-1))ᴴ, g (-1) * m1 r * (g (-1))ᴴ) = (l2, m2 r) := by
  have h2 : (starRingEnd ℂ) 2 = 2 := map_ofNat _ 2
  have hg : g (-1) = !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [g] <;> norm_num
  rw [hg]
  ext1 <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [l1, l2, m1, m2, Matrix.mul_apply, Fin.sum_univ_four]

lemma Hmem (t : ℝ) {r : Matrix (Fin 2) (Fin 2) ℂ} (hr : r ∈ P1) :
    (g (zt t) * l1 * (g (zt t))ᴴ, g (zt t) * m1 r * (g (zt t))ᴴ) ∈ FlagVar := by
  have := flag_move (M := g (zt t)) (g_unitary (zt_unit t)) (g_sympl (zt_unit t)) (x := (l1, m1 r)) (mem1 hr).1
  exact this

noncomputable def Hfun (x : unitInterval × P1) : FlagVar :=
  ⟨(g (zt x.1) * l1 * (g (zt x.1))ᴴ, g (zt x.1) * m1 x.2.1 * (g (zt x.1))ᴴ),
    Hmem x.1 x.2.2⟩

lemma Hcont : Continuous Hfun := by
  have hz : Continuous fun x : unitInterval × P1 => g (zt x.1) := by
    refine cont_g.comp ?_
    unfold zt; fun_prop
  have h1 : Continuous fun x : unitInterval × P1 => g (zt x.1) * l1 * (g (zt x.1))ᴴ :=
    (hz.matrix_mul continuous_const).matrix_mul hz.matrix_conjTranspose
  have h2 : Continuous fun x : unitInterval × P1 => g (zt x.1) * m1 x.2.1 * (g (zt x.1))ᴴ :=
    (hz.matrix_mul (cont_m1.comp (continuous_subtype_val.comp continuous_snd))).matrix_mul hz.matrix_conjTranspose
  exact Continuous.subtype_mk (h1.prodMk h2) _

lemma Hzero (r : P1) : Hfun (0, r) = incl.hom (i1 r) := by
  apply Subtype.ext
  have h : zt ((0 : unitInterval) : ℝ) = 1 := by simp [zt]
  have h' : (g (zt ((0 : unitInterval) : ℝ)) * l1 * (g (zt ((0 : unitInterval) : ℝ)))ᴴ,
      g (zt ((0 : unitInterval) : ℝ)) * m1 r.1 * (g (zt ((0 : unitInterval) : ℝ)))ᴴ) = (l1, m1 r.1) := by
    rw [h, g_one, conjTranspose_one, one_mul, one_mul, mul_one, mul_one]
  exact h'

lemma Hone (r : P1) : Hfun (1, r) = incl.hom (i2 r) := by
  apply Subtype.ext
  have h : zt ((1 : unitInterval) : ℝ) = -1 := by simp [zt, Complex.exp_pi_mul_I]
  have h' : (g (zt ((1 : unitInterval) : ℝ)) * l1 * (g (zt ((1 : unitInterval) : ℝ)))ᴴ,
      g (zt ((1 : unitInterval) : ℝ)) * m1 r.1 * (g (zt ((1 : unitInterval) : ℝ)))ᴴ) = (l2, m2 r.1) := by
    rw [h]; exact move_end r.1
  exact h'

lemma homot : ContinuousMap.Homotopic (incl.hom.comp i1) (incl.hom.comp i2) :=
  ⟨⟨⟨Hfun, Hcont⟩, Hzero, Hone⟩⟩

lemma rank_e : e.rank = 2 := by
  let A : Matrix (Fin 4) (Fin 2) ℂ := !![1, 0; 0, 1; 0, 0; 0, 0]
  let B : Matrix (Fin 2) (Fin 4) ℂ := !![0, 0, 1, 0; 0, 0, 0, 1]
  have h1 : e = A * B := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [e, A, B, Matrix.mul_apply, Fin.sum_univ_two]
  have h2 : (1 : Matrix (Fin 2) (Fin 2) ℂ) = Aᵀ * e * Bᵀ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [e, A, B, Matrix.mul_apply, Fin.sum_univ_four]
  apply le_antisymm
  · rw [h1]
    exact (rank_mul_le_left A B).trans (by simpa using A.rank_le_width)
  · have h3 : (1 : Matrix (Fin 2) (Fin 2) ℂ).rank = 2 := by simp [rank_one]
    rw [← h3, h2]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

end Aux221028

open CategoryTheory Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_221028.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [e, om, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [e, Matrix.mul_apply, Fin.sum_univ_four]
  · exact Aux221028.rank_e
  · intro F hF hne hs
    apply hne
    intro x
    obtain ⟨b, hb⟩ := hs (F.map (TopCat.ofHom Aux221028.phi).op x)
    have h1 : TopCat.ofHom Aux221028.i1 ≫ TopCat.ofHom Aux221028.phi = 𝟙 (TopCat.of P1) := by
      rw [← TopCat.ofHom_comp, Aux221028.phi_i1]; rfl
    have h2 : TopCat.ofHom Aux221028.i2 ≫ TopCat.ofHom Aux221028.phi =
        TopCat.ofHom (ContinuousMap.const P1 PUnit.unit) ≫ TopCat.ofHom (ContinuousMap.const PUnit.{1} Aux221028.base) := by
      rw [← TopCat.ofHom_comp, Aux221028.phi_i2]; rfl
    have h3 : F.map (TopCat.ofHom Aux221028.i1 ≫ incl).op = F.map (TopCat.ofHom Aux221028.i2 ≫ incl).op :=
      hF _ _ _ _ Aux221028.homot
    have e1 := congrArg (fun m => (F.map m.op) x) h1
    have e2 := congrArg (fun m => (F.map m.op) x) h2
    have e3 := congrArg (fun m => m b) h3
    simp only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, op_id, Functor.map_id] at e1 e2 e3
    rw [hb, e1, e2] at e3
    have e4 : (F.map (𝟙 (Opposite.op (TopCat.of P1)))) x = x :=
      congrArg (fun m : F.obj (Opposite.op (TopCat.of P1)) ⟶ F.obj (Opposite.op (TopCat.of P1)) => m x)
        (F.map_id (Opposite.op (TopCat.of P1)))
    first | exact ⟨_, e3.symm⟩ | exact ⟨_, (e4.symm.trans e3).symm⟩ | exact ⟨_, e3.symm.trans e4⟩
