import OMAStatements.S_mo_407293
import Mathlib.Tactic

namespace OMA.S_mo_407293_Helper

open OMA.S_mo_407293

private noncomputable def rootTwo : ℂ := (Real.sqrt 2 : ℝ)

private lemma rootTwo_sq : rootTwo * rootTwo = 2 := by
  rw [rootTwo, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

private lemma clifford_eq {M : Type*} [AddCommGroup M] [Module ℂ M]
    (v : Fin 4 → ℝ) (x : TwistedSpinor4 M) :
    cliffordOp v x =
      wedgeOp ((v 0 : ℂ) + Complex.I * (v 1 : ℂ), (v 2 : ℂ) + Complex.I * (v 3 : ℂ)) x -
      contractOp ((v 0 : ℂ) + Complex.I * (v 1 : ℂ), (v 2 : ℂ) + Complex.I * (v 3 : ℂ)) x := by
  ext <;>
    (simp [cliffordOp, pi01, wedgeOp, contractOp, Prod.smul_def, smul_add, smul_sub,
      smul_smul]; try module)

private lemma wedge_adjoint (α : ℂ × ℂ) (ω η : Spinor4) :
    hermInner (wedgeOp α ω) η = hermInner ω (contractOp α η) := by
  simp only [hermInner, wedgeOp, contractOp, smul_eq_mul, map_mul, map_sub, map_zero]
  ring

private lemma clifford_anticomm (u v : Fin 4 → ℝ) (ω : Spinor4) :
    cliffordOp u (cliffordOp v ω) + cliffordOp v (cliffordOp u ω) =
      ((-2 * euclidInner u v : ℝ) : ℂ) • ω := by
  ext <;>
    simp [clifford_eq, wedgeOp, contractOp, euclidInner, smul_eq_mul,
      Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_neg] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

private lemma clifford_skew (v : Fin 4 → ℝ) (ω η : Spinor4) :
    hermInner (cliffordOp v ω) η = -hermInner ω (cliffordOp v η) := by
  simp [clifford_eq, hermInner, wedgeOp, contractOp, smul_eq_mul]
  ring

private lemma clifford_even_to_odd (v : Fin 4 → ℝ) (ω : Spinor4) (h : ω.2.1 = (0, 0)) :
    (cliffordOp v ω).1 = 0 ∧ (cliffordOp v ω).2.2 = 0 := by
  have ⟨h₁, h₂⟩ := Prod.mk.inj h
  simp [cliffordOp, wedgeOp, contractOp, h₁, h₂]

private lemma clifford_odd_to_even (v : Fin 4 → ℝ) (ω : Spinor4)
    (h : ω.1 = 0 ∧ ω.2.2 = 0) : (cliffordOp v ω).2.1 = (0, 0) := by
  ext <;> simp [cliffordOp, wedgeOp, contractOp, h.1, h.2]

section Twisted

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

private lemma dirac_eq (d : Fin 4 → TwistedSpinor4 M) :
    diracJet d = rootTwo • (delbarJet d + delbarAdjJet d) := by
  ext <;>
    simp [diracJet, clifford_eq, stdBasis, delbarJet, delbarAdjJet, antiHolDeriv,
      holDeriv, barTheta, rootTwo, wedgeOp, contractOp, Prod.smul_def, smul_add,
      smul_sub, smul_smul] <;> module

private def tensorLeft (t : M) : Spinor4 →ₗ[ℂ] TwistedSpinor4 M where
  toFun s := pureTensor s t
  map_add' s x := by ext <;> simp [pureTensor, add_smul]
  map_smul' c s := by ext <;> simp [pureTensor, Prod.smul_def, smul_eq_mul, mul_smul]

private def tensorRight (s : Spinor4) : M →ₗ[ℂ] TwistedSpinor4 M where
  toFun t := pureTensor s t
  map_add' t u := by ext <;> simp [pureTensor, smul_add]
  map_smul' c t := by
    ext <;> simp [pureTensor, Prod.smul_def, smul_smul, mul_comm c]

private lemma wedge_tensor (α : ℂ × ℂ) (s : Spinor4) (t : M) :
    wedgeOp α (pureTensor s t) = pureTensor (wedgeOp α s) t := by
  ext <;> simp [wedgeOp, pureTensor, smul_eq_mul, mul_smul, sub_smul]

private lemma contract_tensor (α : ℂ × ℂ) (s : Spinor4) (t : M) :
    contractOp α (pureTensor s t) = pureTensor (contractOp α s) t := by
  ext <;> simp [contractOp, pureTensor, smul_eq_mul, mul_smul, add_smul]

private lemma clifford_add (v : Fin 4 → ℝ) (x y : TwistedSpinor4 M) :
    cliffordOp v (x + y) = cliffordOp v x + cliffordOp v y := by
  ext <;> simp [clifford_eq, wedgeOp, contractOp, smul_add] <;> abel

private lemma clifford_tensor (v : Fin 4 → ℝ) (s : Spinor4) (t : M) :
    cliffordOp v (pureTensor s t) = pureTensor (cliffordOp v s) t := by
  simp only [clifford_eq, wedge_tensor, contract_tensor]
  exact ((tensorLeft t).map_sub _ _).symm

private lemma coupled_split (s : Spinor4) (ds : Fin 4 → Spinor4) (t : M) (dt : Fin 4 → M) :
    diracJet (coupledJet s ds t dt) = pureTensor (diracJet ds) t + couplingRemainder s dt := by
  change _ = tensorLeft t (diracJet ds) + _
  simp only [diracJet, coupledJet, couplingRemainder, clifford_add, clifford_tensor, map_add]
  change _ = pureTensor _ _ + pureTensor _ _ + pureTensor _ _ + pureTensor _ _ + _
  abel

private lemma anti_tensor (s : Spinor4) (dt : Fin 4 → M) (a : Fin 2) :
    antiHolDeriv (fun j => pureTensor s (dt j)) a = pureTensor s (antiHolDeriv dt a) := by
  change antiHolDeriv (fun j => tensorRight s (dt j)) a = tensorRight s (antiHolDeriv dt a)
  by_cases h : a = 0 <;> simp [antiHolDeriv, h, map_smul]

private lemma hol_tensor (s : Spinor4) (dt : Fin 4 → M) (a : Fin 2) :
    holDeriv (fun j => pureTensor s (dt j)) a = pureTensor s (holDeriv dt a) := by
  change holDeriv (fun j => tensorRight s (dt j)) a = tensorRight s (holDeriv dt a)
  by_cases h : a = 0 <;> simp [holDeriv, h, map_smul]

private lemma remainder_eq (s : Spinor4) (dt : Fin 4 → M) :
    couplingRemainder s dt =
      rootTwo • (pureTensor (wedgeOp (barTheta 0) s) (antiHolDeriv dt 0) +
        pureTensor (wedgeOp (barTheta 1) s) (antiHolDeriv dt 1) -
        pureTensor (contractOp (barTheta 0) s) (holDeriv dt 0) -
        pureTensor (contractOp (barTheta 1) s) (holDeriv dt 1)) := by
  have h : couplingRemainder s dt = diracJet (fun j => pureTensor s (dt j)) := by
    simp only [couplingRemainder, diracJet, clifford_tensor]
  rw [h, dirac_eq]
  simp only [delbarJet, delbarAdjJet, anti_tensor, hol_tensor, wedge_tensor, contract_tensor]
  congr 1
  abel

private def wedgeMap (a : Fin 2) : TwistedSpinor4 M →ₗ[ℂ] TwistedSpinor4 M where
  toFun := wedgeOp (barTheta a)
  map_add' x y := by ext <;> (simp [wedgeOp, smul_add]; try abel)
  map_smul' c x := by
    ext <;> simp [wedgeOp, Prod.smul_def, smul_sub, smul_smul, mul_comm c]

private def contractMap (a : Fin 2) : TwistedSpinor4 M →ₗ[ℂ] TwistedSpinor4 M where
  toFun := contractOp (barTheta a)
  map_add' x y := by ext <;> (simp [contractOp, smul_add]; try abel)
  map_smul' c x := by
    ext <;> simp [contractOp, Prod.smul_def, smul_add, smul_smul, mul_comm c]

private noncomputable def antiMap
    (nab : Fin 4 → TwistedSpinor4 M →ₗ[ℂ] TwistedSpinor4 M) (a : Fin 2) :
    TwistedSpinor4 M →ₗ[ℂ] TwistedSpinor4 M :=
  if a = 0 then rootTwo⁻¹ • (nab 0 + Complex.I • nab 1)
  else rootTwo⁻¹ • (nab 2 + Complex.I • nab 3)

private noncomputable def holMap
    (nab : Fin 4 → TwistedSpinor4 M →ₗ[ℂ] TwistedSpinor4 M) (a : Fin 2) :
    TwistedSpinor4 M →ₗ[ℂ] TwistedSpinor4 M :=
  if a = 0 then rootTwo⁻¹ • (nab 0 - Complex.I • nab 1)
  else rootTwo⁻¹ • (nab 2 - Complex.I • nab 3)

private lemma anti_apply (nab : Fin 4 → TwistedSpinor4 M →ₗ[ℂ] TwistedSpinor4 M)
    (a : Fin 2) (x : TwistedSpinor4 M) :
    antiMap nab a x = antiHolDeriv (fun j => nab j x) a := by
  by_cases h : a = 0 <;> simp [antiMap, antiHolDeriv, h, rootTwo]

private lemma hol_apply (nab : Fin 4 → TwistedSpinor4 M →ₗ[ℂ] TwistedSpinor4 M)
    (a : Fin 2) (x : TwistedSpinor4 M) :
    holMap nab a x = holDeriv (fun j => nab j x) a := by
  by_cases h : a = 0 <;> simp [holMap, holDeriv, h, rootTwo]

private lemma anti_comm (nab : Fin 4 → TwistedSpinor4 M →ₗ[ℂ] TwistedSpinor4 M)
    (P : TwistedSpinor4 M →ₗ[ℂ] TwistedSpinor4 M)
    (h : ∀ j x, nab j (P x) = P (nab j x)) (a : Fin 2) (x : TwistedSpinor4 M) :
    antiMap nab a (P x) = P (antiMap nab a x) := by
  by_cases ha : a = 0 <;> simp [antiMap, ha, h]

private lemma hol_comm (nab : Fin 4 → TwistedSpinor4 M →ₗ[ℂ] TwistedSpinor4 M)
    (P : TwistedSpinor4 M →ₗ[ℂ] TwistedSpinor4 M)
    (h : ∀ j x, nab j (P x) = P (nab j x)) (a : Fin 2) (x : TwistedSpinor4 M) :
    holMap nab a (P x) = P (holMap nab a x) := by
  by_cases ha : a = 0 <;> simp [holMap, ha, h]

private lemma square_sum_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    (P Q A B : V →ₗ[ℂ] V)
    (hP : ∀ x, P (P x) = 0) (hQ : ∀ x, Q (Q x) = 0)
    (hPQ : ∀ x, Q (P x) = -P (Q x))
    (hAP : ∀ x, A (P x) = P (A x)) (hAQ : ∀ x, A (Q x) = Q (A x))
    (hBP : ∀ x, B (P x) = P (B x)) (hBQ : ∀ x, B (Q x) = Q (B x))
    (hAB : ∀ x, A (B x) = B (A x)) (x : V) :
    (P.comp A + Q.comp B) ((P.comp A + Q.comp B) x) = 0 := by
  simp [hAP, hAQ, hBP, hBQ, hP, hQ, hAB, hPQ]

end Twisted

end OMA.S_mo_407293_Helper

open OMA.S_mo_407293 OMA.S_mo_407293_Helper in
theorem OMA.solution : type_of% @OMA.S_mo_407293.main := by
  refine ⟨⟨wedge_adjoint, clifford_anticomm, clifford_skew,
    clifford_even_to_odd, clifford_odd_to_even⟩, ?_, ?_, ?_⟩
  · intro M _ _ s ds t dt
    have hz (x : M) : pureTensor (0 : Spinor4) x = 0 := map_zero (tensorLeft x)
    refine ⟨coupled_split s ds t dt, remainder_eq s dt, ?_, ?_, dirac_eq _⟩
    · intro h h₂
      have ⟨h₀, h₁⟩ := Prod.mk.inj h
      have hc (a : Fin 2) : contractOp (barTheta a) s = 0 := by
        ext <;> simp [contractOp, h₀, h₁, h₂]
      simpa only [hc, hz, sub_zero, rootTwo] using remainder_eq s dt
    · intro h₀ h
      have ⟨h₁, h₂⟩ := Prod.mk.inj h
      rw [remainder_eq, ← smul_neg]
      have hw (a : Fin 2) : wedgeOp (barTheta a) s = 0 := by
        ext <;> simp [wedgeOp, h₀, h₁, h₂]
      simp only [hw, hz, zero_add]
      congr 1
      abel
  · intro M _ _ nab
    dsimp only
    refine ⟨fun x => dirac_eq (fun j => nab j x), ?_⟩
    intro hcomm hanti hhol x
    let B := (wedgeMap 0).comp (antiMap nab 0) + (wedgeMap 1).comp (antiMap nab 1)
    let C := (contractMap 0).comp (holMap nab 0) + (contractMap 1).comp (holMap nab 1)
    have hB (y : TwistedSpinor4 M) : delbarOp (fun j z => nab j z) y = B y := by
      simp [B, delbarOp, delbarJet, anti_apply, wedgeMap]
    have hC (y : TwistedSpinor4 M) : delbarAdjOp (fun j z => nab j z) y = (-C) y := by
      simp [C, delbarAdjOp, delbarAdjJet, hol_apply, contractMap]
    have hD (y : TwistedSpinor4 M) :
        diracOp (fun j z => nab j z) y = rootTwo • (B y + (-C) y) := by
      rw [← hB, ← hC]
      exact dirac_eq _
    have hw (a : Fin 2) := anti_comm nab (wedgeMap a) (fun j y => (hcomm j a y).1)
    have hc (a : Fin 2) := hol_comm nab (contractMap a) (fun j y => (hcomm j a y).2)
    have hb : B (B x) = 0 := by
      exact square_sum_zero (wedgeMap 0) (wedgeMap 1) (antiMap nab 0) (antiMap nab 1)
        (by intro y; ext <;> simp [wedgeMap, wedgeOp, barTheta])
        (by intro y; ext <;> simp [wedgeMap, wedgeOp, barTheta])
        (by intro y; ext <;> simp [wedgeMap, wedgeOp, barTheta])
        (hw 0 0) (hw 1 0) (hw 0 1) (hw 1 1) (by simpa only [anti_apply] using hanti) x
    have hc' : C (C x) = 0 := by
      exact square_sum_zero (contractMap 0) (contractMap 1) (holMap nab 0) (holMap nab 1)
        (by intro y; ext <;> simp [contractMap, contractOp, barTheta])
        (by intro y; ext <;> simp [contractMap, contractOp, barTheta])
        (by intro y; ext <;> simp [contractMap, contractOp, barTheta])
        (hc 0 0) (hc 1 0) (hc 0 1) (hc 1 1) (by simpa only [hol_apply] using hhol) x
    have hd : (-C) ((-C) x) = 0 := by simpa using hc'
    simp only [hB, hC, hD]
    refine ⟨hb, hd, ?_⟩
    simp only [LinearMap.map_smul, map_add, hb, hd, zero_add, add_zero,
      ← smul_add, smul_smul, rootTwo_sq]
  · intro αK α α0
    constructor <;> intro h j <;> have hj := h j <;> linear_combination -hj
