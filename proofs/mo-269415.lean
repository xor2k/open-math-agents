import OMAStatements.S_mo_269415
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_269415

lemma val_mul_inv (g : SL2) : g.1 * (g⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel g)
lemma val_inv_mul (g : SL2) : (g⁻¹).1 * g.1 = 1 := congrArg Subtype.val (inv_mul_cancel g)

lemma scalar_of_eigen (N : Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ v : Fin 2 → ℂ, v ≠ 0 → ∃ c : ℂ, N.mulVec v = c • v) : ∃ c : ℂ, N = c • 1 := by
  obtain ⟨a, ha⟩ := h ![1, 0] (fun h => by simpa using congrFun h 0)
  obtain ⟨b, hb⟩ := h ![0, 1] (fun h => by simpa using congrFun h 1)
  obtain ⟨c, hc⟩ := h ![1, 1] (fun h => by simpa using congrFun h 0)
  have a0 := congrFun ha 0
  have a1 := congrFun ha 1
  have b0 := congrFun hb 0
  have b1 := congrFun hb 1
  have c0 := congrFun hc 0
  have c1 := congrFun hc 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at a0 a1 b0 b1 c0 c1
  refine ⟨c, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [a1, b0]
  · simpa [b0] using c0
  · simpa [a1] using c1

lemma lift_scalar (g : SL2) (M : GL2) (h : LiftsOnP1 g M) : ∃ c : ℂˣ, M.1 = (c : ℂ) • g.1 := by
  obtain ⟨c, hc⟩ := scalar_of_eigen ((g⁻¹).1 * M.1) (fun v hv => by
    obtain ⟨c, hc⟩ := h v hv
    refine ⟨c, ?_⟩
    rw [← Matrix.mulVec_mulVec, hc, Matrix.mulVec_smul, Matrix.mulVec_mulVec, val_inv_mul,
      Matrix.one_mulVec])
  have hM : M.1 = c • g.1 := by
    calc M.1 = g.1 * ((g⁻¹).1 * M.1) := by rw [← mul_assoc, val_mul_inv, one_mul]
      _ = c • g.1 := by rw [hc, Matrix.mul_smul, mul_one]
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hM
    exact M.ne_zero hM
  exact ⟨Units.mk0 c hc0, hM⟩

lemma smul_inj (g : SL2) {a b : ℂˣ} (h : (a : ℂ) • g.1 = (b : ℂ) • g.1) : a = b := by
  have h2 := congrArg (fun X => (X * (g⁻¹).1) 0 0) h
  simp only [Matrix.smul_mul, val_mul_inv] at h2
  exact Units.ext (by simpa using h2)

lemma comm_neg : ∃ s t : SL2, s * t * s⁻¹ * t⁻¹ = (-1 : SL2) := by
  have h : ∃ s t : SL2, s * t = -1 * (t * s) := by
    refine ⟨⟨(!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ), by simp [Matrix.det_fin_two]⟩,
      ⟨(!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ),
        by simp [Matrix.det_fin_two]⟩, ?_⟩
    apply Subtype.ext
    change (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) * !![Complex.I, 0; 0, -Complex.I] =
      -1 * (!![Complex.I, 0; 0, -Complex.I] * !![0, 1; -1, 0])
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  obtain ⟨s, t, h⟩ := h
  refine ⟨s, t, ?_⟩
  rw [h]
  simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]

lemma part2 (φ : SL2 →* GL2) (h : ∀ g : SL2, LiftsOnP1 g (φ g)) :
    (∃ lam : SL2 →* ℂˣ, ∀ g : SL2, (φ g).1 = (lam g : ℂ) • g.1) ∧
      (φ (-1)).1 = -(1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  choose l hl using fun g => lift_scalar g (φ g) (h g)
  have hlam : ∃ lam : SL2 →* ℂˣ, ∀ g : SL2, (φ g).1 = (lam g : ℂ) • g.1 := by
    refine ⟨MonoidHom.mk' l (fun a b => ?_), hl⟩
    apply smul_inj (a * b)
    rw [← hl, map_mul]
    change (φ a).1 * (φ b).1 = ((l a * l b : ℂˣ) : ℂ) • (a.1 * b.1)
    rw [hl, hl, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.val_mul]
  refine ⟨hlam, ?_⟩
  obtain ⟨lam, hlam⟩ := hlam
  obtain ⟨s, t, hst⟩ := comm_neg
  have h1 : lam (-1) = 1 := by
    rw [← hst]
    simp only [map_mul, map_inv]
    rw [mul_comm (lam s) (lam t)]
    simp
  rw [hlam, h1, Units.val_one, one_smul]
  rfl

def conjL (g : SL2) : sl2Space →ₗ[ℂ] sl2Space where
  toFun M := ⟨g.1 * M.1 * (g⁻¹).1, by
    have hM : Matrix.trace M.1 = 0 := M.2
    change Matrix.trace (g.1 * M.1 * (g⁻¹).1) = 0
    rw [Matrix.trace_mul_comm, ← mul_assoc, val_inv_mul, one_mul, hM]⟩
  map_add' x y := Subtype.ext (by simp only [Submodule.coe_add, mul_add, add_mul])
  map_smul' c x := Subtype.ext (by
    simp only [Submodule.coe_smul, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply])

lemma conjL_mul (a b : SL2) (M : sl2Space) : conjL (a * b) M = conjL a (conjL b M) := by
  apply Subtype.ext
  change (a * b).1 * M.1 * ((a * b)⁻¹).1 = a.1 * (b.1 * M.1 * (b⁻¹).1) * (a⁻¹).1
  rw [mul_inv_rev]
  change (a.1 * b.1) * M.1 * ((b⁻¹).1 * (a⁻¹).1) = _
  simp only [mul_assoc]

lemma conjL_one (M : sl2Space) : conjL 1 M = M := by
  apply Subtype.ext
  change (1 : SL2).1 * M.1 * ((1 : SL2)⁻¹).1 = M.1
  rw [inv_one]
  change 1 * M.1 * 1 = M.1
  simp

def conjE (g : SL2) : sl2Space ≃ₗ[ℂ] sl2Space :=
  LinearEquiv.ofLinear (conjL g) (conjL g⁻¹)
    (LinearMap.ext fun M => by
      change conjL g (conjL g⁻¹ M) = M
      rw [← conjL_mul, mul_inv_cancel, conjL_one])
    (LinearMap.ext fun M => by
      change conjL g⁻¹ (conjL g M) = M
      rw [← conjL_mul, inv_mul_cancel, conjL_one])

def conjHom : SL2 →* (sl2Space ≃ₗ[ℂ] sl2Space) :=
  MonoidHom.mk' conjE (fun a b => LinearEquiv.ext fun M => conjL_mul a b M)

lemma conjHom_val (g : SL2) (M : sl2Space) : (conjHom g M).1 = g.1 * M.1 * (g⁻¹).1 := rfl

lemma ker_conj (g : SL2) : conjHom g = 1 ↔ g ∈ centerSL2 := by
  constructor
  · intro h
    have key : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, M.trace = 0 → g.1 * M = M * g.1 := fun M hM => by
      have h1 : g.1 * M * (g⁻¹).1 = M := by
        have h2 := conjHom_val g ⟨M, hM⟩
        rw [h] at h2
        exact h2.symm
      calc g.1 * M = g.1 * M * (g⁻¹).1 * g.1 := by rw [mul_assoc _ _ g.1, val_inv_mul, mul_one]
        _ = _ := by rw [h1]
    have e1 := key !![0, 1; 0, 0] (by simp [Matrix.trace_fin_two])
    have e2 := key !![0, 0; 1, 0] (by simp [Matrix.trace_fin_two])
    have a1 := congrFun (congrFun e1 1) 1
    have a2 := congrFun (congrFun e1 0) 1
    have a3 := congrFun (congrFun e2 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at a1 a2 a3
    have hd := g.2
    rw [Matrix.det_fin_two] at hd
    change g.1 = 1 ∨ g.1 = -1
    have h10 : g.1 1 0 = 0 := by first | exact a1 | exact a1.symm
    have h01 : g.1 0 1 = 0 := by first | exact a3 | exact a3.symm
    have h11 : g.1 1 1 = g.1 0 0 := by first | exact a2 | exact a2.symm
    rw [h10, h11, h01] at hd
    have : (g.1 0 0 - 1) * (g.1 0 0 + 1) = 0 := by linear_combination hd
    rcases mul_eq_zero.mp this with h | h
    · left
      have h00 : g.1 0 0 = 1 := by linear_combination h
      ext i j
      fin_cases i <;> fin_cases j
      · exact h00
      · exact h01
      · exact h10
      · exact h11.trans h00
    · right
      have h00 : g.1 0 0 = -1 := by linear_combination h
      ext i j
      fin_cases i <;> fin_cases j
      · simpa using h00
      · simpa using h01
      · simpa using h10
      · simpa using h11.trans h00
  · intro h
    apply LinearEquiv.ext
    intro M
    apply Subtype.ext
    rw [conjHom_val]
    have hi := val_mul_inv g
    change _ = M.1
    rcases (show g.1 = 1 ∨ g.1 = -1 from h) with h | h
    · rw [h, one_mul] at hi
      rw [h, hi, one_mul, mul_one]
    · rw [h, neg_mul, one_mul] at hi
      rw [h, neg_mul, one_mul, neg_mul, ← mul_neg, hi, mul_one]

end OMA_Helpers

open OMA.S_mo_269415 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_269415.main := by
  refine ⟨comm_neg, part2, ?_, ?_⟩
  · rintro ⟨ψ, hψ⟩
    have h := (part2 (ψ.comp (QuotientGroup.mk' centerSL2)) hψ).2
    have h1 : QuotientGroup.mk' centerSL2 (-1) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Or.inr rfl)
    rw [MonoidHom.comp_apply, h1, map_one] at h
    have h2 := congrFun (congrFun h 0) 0
    norm_num at h2
  · refine ⟨QuotientGroup.lift centerSL2 conjHom (fun g hg => (ker_conj g).mpr hg), ?_,
      fun g M => conjHom_val g M⟩
    rw [injective_iff_map_eq_one]
    intro x
    induction x using QuotientGroup.induction_on with
    | H g =>
      intro h
      exact (QuotientGroup.eq_one_iff _).mpr ((ker_conj g).mp h)
