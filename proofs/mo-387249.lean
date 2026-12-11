import OMAStatements.S_mo_387249
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic

namespace OMA.Sol_mo_387249

open OMA.S_mo_387249

private lemma mv_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    mulVecC A 0 = 0 := by
  funext i
  simp [mulVecC]

private lemma mv_neg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℂ) :
    mulVecC A (-u) = -mulVecC A u := by
  funext i
  simp [mulVecC, Finset.sum_neg_distrib]

private lemma mv_add {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℂ) :
    mulVecC A (u + v) = mulVecC A u + mulVecC A v := by
  funext i
  simp [mulVecC, mul_add, Finset.sum_add_distrib]

private lemma mv_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (z : ℂ) (u : Fin n → ℂ) :
    mulVecC A (z • u) = z • mulVecC A u := by
  funext i
  simp only [mulVecC, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

private lemma mv_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℂ) :
    mulVecC (A * B) u = mulVecC A (mulVecC B u) := by
  funext i
  simp only [mulVecC, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

private lemma mv_conj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℂ) :
    mulVecC A (conjVec u) = conjVec (mulVecC A u) := by
  funext i
  simp [mulVecC, conjVec, map_sum, map_mul, Complex.conj_ofReal]

private lemma conj_smul {n : ℕ} (z : ℂ) (u : Fin n → ℂ) :
    conjVec (z • u) = (starRingEnd ℂ z) • conjVec u := by
  funext i
  simp [conjVec]

private lemma conj_neg {n : ℕ} (u : Fin n → ℂ) :
    conjVec (-u) = -conjVec u := by
  funext i
  simp [conjVec]

private lemma flip {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    {z : ℂ} {u v : Fin n → ℂ} (h : nlsOp A B (u, v) = (z • u, z • v)) :
    nlsOp A B (u, -v) = ((-z) • u, (-z) • (-v)) := by
  have h₀ : mulVecC A v = z • u := congrArg Prod.fst h
  have h₁ : -mulVecC B u = z • v := congrArg Prod.snd h
  change (mulVecC A (-v), -mulVecC B u) = _
  rw [mv_neg, h₀, h₁, neg_smul, neg_smul_neg]

private lemma conjugate {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    {z : ℂ} {u v : Fin n → ℂ} (h : nlsOp A B (u, v) = (z • u, z • v)) :
    nlsOp A B (conjVec u, conjVec v) =
      ((starRingEnd ℂ z) • conjVec u, (starRingEnd ℂ z) • conjVec v) := by
  have h₀ : mulVecC A v = z • u := congrArg Prod.fst h
  have h₁ : -mulVecC B u = z • v := congrArg Prod.snd h
  change (mulVecC A (conjVec v), -mulVecC B (conjVec u)) = _
  rw [mv_conj, mv_conj, ← conj_neg, h₀, h₁, conj_smul, conj_smul]

private lemma ip_conj {n : ℕ} (u v : Fin n → ℂ) :
    starRingEnd ℂ (innerC u v) = innerC v u := by
  simp [innerC, map_sum, map_mul, mul_comm]

private lemma ip_smul {n : ℕ} (u v : Fin n → ℂ) (z : ℂ) :
    innerC u (z • v) = z * innerC u v := by
  simp only [innerC, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma ip_smul_left {n : ℕ} (u v : Fin n → ℂ) (z : ℂ) :
    innerC (z • u) v = starRingEnd ℂ z * innerC u v := by
  simp only [innerC, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma ip_zero {n : ℕ} (v : Fin n → ℂ) : innerC 0 v = 0 := by
  simp [innerC]

private lemma ip_add_left {n : ℕ} (u w v : Fin n → ℂ) :
    innerC (u + w) v = innerC u v + innerC w v := by
  simp [innerC, add_mul, Finset.sum_add_distrib]

private lemma ip_add_right {n : ℕ} (u v w : Fin n → ℂ) :
    innerC u (v + w) = innerC u v + innerC u w := by
  simp [innerC, mul_add, Finset.sum_add_distrib]

private lemma ip_adj {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsRealSymm A) (u v : Fin n → ℂ) :
    innerC u (mulVecC A v) = innerC (mulVecC A u) v := by
  simp only [innerC, mulVecC, map_sum, map_mul, Complex.conj_ofReal,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [hA i j]
  ring

private lemma ip_real {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsRealSymm A) (v : Fin n → ℂ) :
    starRingEnd ℂ (innerC v (mulVecC A v)) = innerC v (mulVecC A v) := by
  rw [ip_conj, ← ip_adj hA]

private lemma conj_mul_self (z : ℂ) :
    starRingEnd ℂ z * z = (Complex.normSq z : ℂ) := by
  rw [mul_comm, Complex.mul_conj]

private lemma ip_self_zero {n : ℕ} {v : Fin n → ℂ} (h : (innerC v v).re = 0) : v = 0 := by
  simp only [innerC, Complex.re_sum, conj_mul_self, Complex.ofReal_re] at h
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Complex.normSq_nonneg (v i))] at h
  funext i
  exact Complex.normSq_eq_zero.mp (h i (Finset.mem_univ i))

private lemma psd_kernel {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsRealSymm A) (hP : IsPosSemiDef A) {v : Fin n → ℂ}
    (hv : (innerC v (mulVecC A v)).re = 0) : mulVecC A v = 0 := by
  let w := mulVecC A v
  let s := (innerC w w).re
  let q := (innerC w (mulVecC A w)).re
  have hquad (t : ℝ) : 0 ≤ q * (t * t) + (2 * s) * t + 0 := by
    have hexp : innerC (v + (t : ℂ) • w) (mulVecC A (v + (t : ℂ) • w)) =
        innerC v w + ((2 * t : ℝ) : ℂ) * innerC w w +
          ((t * t : ℝ) : ℂ) * innerC w (mulVecC A w) := by
      rw [mv_add, mv_smul, ip_add_left, ip_add_right, ip_add_right,
        ip_smul, ip_smul_left, ip_smul_left, ip_smul, Complex.conj_ofReal]
      rw [ip_adj hA v w]
      change innerC v w + (t : ℂ) * innerC w w +
        ((t : ℂ) * innerC w w + (t : ℂ) * ((t : ℂ) * innerC w (mulVecC A w))) = _
      push_cast
      ring
    have ht := hP (v + (t : ℂ) • w)
    rw [hexp] at ht
    simp only [Complex.add_re, Complex.re_ofReal_mul] at ht
    change (innerC v w).re = 0 at hv
    rw [hv] at ht
    change 0 ≤ 0 + (2 * t) * s + (t * t) * q at ht
    linarith
  have hd := discrim_le_zero hquad
  have hs : s = 0 := by
    unfold discrim at hd
    nlinarith
  exact ip_self_zero hs

private lemma orthogonal {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsRealSymm A) {z : ℂ} (hz : z ≠ 0) {u v : Fin n → ℂ}
    (h : mulVecC A v = z • u) (w : Fin n → ℂ) (hw : mulVecC A w = 0) :
    innerC w u = 0 := by
  have hm : z * innerC w u = 0 := by
    rw [← ip_smul, ← h, ip_adj hA, hw, ip_zero]
  exact (mul_eq_zero.mp hm).resolve_left hz

private lemma mode_energy {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsRealSymm A) (hB : IsRealSymm B) {z : ℂ} {u v : Fin n → ℂ}
    (h₀ : mulVecC A v = z • u) (h₁ : mulVecC B u = (-z) • v) :
    (((2 * z.re : ℝ) : ℂ) * hamEnergy A B u v = 0) ∧
    (innerC v (mulVecC A v) * innerC u (mulVecC B u) =
      -(z ^ 2) * (Complex.normSq (innerC u v) : ℂ)) := by
  have hv : innerC v (mulVecC A v) = z * starRingEnd ℂ (innerC u v) := by
    rw [h₀, ip_smul, ip_conj]
  have hu : innerC u (mulVecC B u) = -z * innerC u v := by
    rw [h₁, ip_smul]
  have hv' : innerC v (mulVecC A v) = starRingEnd ℂ z * innerC u v := by
    simpa [ip_real hA, map_mul] using congrArg (starRingEnd ℂ) hv
  have hu' : innerC u (mulVecC B u) = -(starRingEnd ℂ z) * starRingEnd ℂ (innerC u v) := by
    simpa [ip_real hB, map_mul, map_neg] using congrArg (starRingEnd ℂ) hu
  constructor
  · have hleft : z * innerC u (mulVecC B u) +
        starRingEnd ℂ z * innerC v (mulVecC A v) = 0 := by
      rw [hu', hv]
      ring
    have hright : starRingEnd ℂ z * innerC u (mulVecC B u) +
        z * innerC v (mulVecC A v) = 0 := by
      rw [hu, hv']
      ring
    rw [← Complex.add_conj, hamEnergy]
    linear_combination hleft + hright
  · rw [hv, hu, ← Complex.mul_conj]
    ring

private lemma zero_energy {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    {z : ℂ} {u v : Fin n → ℂ} (hz : z.re ≠ 0)
    (h : (((2 * z.re : ℝ) : ℂ) * hamEnergy A B u v = 0)) :
    (innerC u (mulVecC B u)).re + (innerC v (mulVecC A v)).re = 0 := by
  have hn : (((2 * z.re : ℝ) : ℂ)) ≠ 0 := by simp [hz]
  simpa [hamEnergy, Complex.add_re] using congrArg Complex.re ((mul_eq_zero.mp h).resolve_left hn)

private lemma mode_left_ne {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    {z : ℂ} {u v : Fin n → ℂ} (hz : z ≠ 0) (h₁ : mulVecC B u = (-z) • v)
    (hne : (u, v) ≠ (0, 0)) : u ≠ 0 := by
  intro hu
  have hv : (-z) • v = 0 := by rw [← h₁, hu, mv_zero]
  exact hne (Prod.ext hu ((smul_eq_zero.mp hv).resolve_left (neg_ne_zero.mpr hz)))

private lemma stable {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsRealSymm A) (hB : IsRealSymm B) {z : ℂ} {u v : Fin n → ℂ}
    (h₀ : mulVecC A v = z • u) (h₁ : mulVecC B u = (-z) • v)
    (hP : IsPosSemiDef A) (hD : IsPosDefOnOrthKer A B) (hne : (u, v) ≠ (0, 0)) :
    z.re = 0 := by
  by_contra hre
  have hz : z ≠ 0 := fun h => hre (by simp [h])
  have hp := hD u (mode_left_ne hz h₁ hne) (orthogonal hA hz h₀)
  have he := zero_energy hre (mode_energy hA hB h₀ h₁).1
  linarith [hP v]

private lemma mv2₀ (a b c d : ℝ) (u : Fin 2 → ℂ) :
    mulVecC (mat2R a b c d) u 0 = (a : ℂ) * u 0 + (b : ℂ) * u 1 := by
  simp [mulVecC, Fin.sum_univ_two]
  rfl

private lemma mv2₁ (a b c d : ℝ) (u : Fin 2 → ℂ) :
    mulVecC (mat2R a b c d) u 1 = (c : ℂ) * u 0 + (d : ℂ) * u 1 := by
  simp [mulVecC, Fin.sum_univ_two]
  rfl

private lemma ip2 (u v : Fin 2 → ℂ) :
    innerC u v = starRingEnd ℂ (u 0) * v 0 + starRingEnd ℂ (u 1) * v 1 := by
  simp [innerC, Fin.sum_univ_two]

private lemma diag_energy (a b c : ℝ) (u : Fin 2 → ℂ)
    (h : starRingEnd ℂ (u 0) * mulVecC (mat2R a b b c) u 0 = 0)
    (h' : (b : ℂ) * u 0 = 0) :
    (innerC u (mulVecC (mat2R a b b c) u)).re = c * Complex.normSq (u 1) := by
  rw [ip2, h, zero_add, mv2₁, h', zero_add]
  calc
    (starRingEnd ℂ (u 1) * ((c : ℂ) * u 1)).re =
        ((c : ℂ) * (starRingEnd ℂ (u 1) * u 1)).re := by rw [mul_left_comm]
    _ = _ := by rw [conj_mul_self, Complex.re_ofReal_mul, Complex.ofReal_re]

private lemma mv_diag₀ (α : ℝ) (u : Fin 2 → ℂ) :
    mulVecC (mat2R 0 0 0 α) u 0 = 0 := by
  simp [mv2₀]

private lemma mv_diag₁ (α : ℝ) (u : Fin 2 → ℂ) :
    mulVecC (mat2R 0 0 0 α) u 1 = (α : ℂ) * u 1 := by
  simp [mv2₁]

private lemma kernel_basis (α : ℝ) :
    mulVecC (mat2R 0 0 0 α) (![1, 0] : Fin 2 → ℂ) = 0 := by
  apply funext
  exact Fin.forall_fin_two.mpr ⟨by simp [mv_diag₀], by simp [mv_diag₁]⟩

end OMA.Sol_mo_387249

open OMA.S_mo_387249 OMA.Sol_mo_387249 in
theorem OMA.solution : type_of% @OMA.S_mo_387249.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n A B μ u v
    have hs : nlsOp A B (nlsOp A B (u, v)) =
        (-mulVecC (A * B) u, -mulVecC (B * A) v) := by
      simp only [nlsOp, mv_mul, mv_neg]
    refine ⟨hs, ?_⟩
    intro h
    have h₀ : mulVecC A v = μ • u := congrArg Prod.fst h
    have h₁ : -mulVecC B u = μ • v := congrArg Prod.snd h
    have hs' : nlsOp A B (nlsOp A B (u, v)) = ((μ ^ 2) • u, (μ ^ 2) • v) := by
      rw [h]
      change (mulVecC A (μ • v), -mulVecC B (μ • u)) = _
      rw [mv_smul, mv_smul, ← smul_neg, h₀, h₁, smul_smul, smul_smul, pow_two]
    refine ⟨flip h, conjugate h, flip (conjugate h), ?_, ?_⟩
    · have he : -mulVecC (A * B) u = (μ ^ 2) • u :=
        congrArg Prod.fst (hs.symm.trans hs')
      simpa only [neg_neg, neg_smul] using congrArg Neg.neg he
    · have he : -mulVecC (B * A) v = (μ ^ 2) • v :=
        congrArg Prod.snd (hs.symm.trans hs')
      simpa only [neg_neg, neg_smul] using congrArg Neg.neg he
  · intro n A B hA _
    refine ⟨?_, ?_, ?_⟩
    · intro u v
      simp [nlsOp, and_comm]
    · intro φ ψ hφ hψ
      simp [nlsOp, mv_zero, hψ, hφ]
    · intro φ ψ hφ hn ⟨w₁, w₂, hw⟩
      have hw₂ : mulVecC A w₂ = ψ := congrArg Prod.fst hw
      apply hn
      rw [← hw₂, ip_adj hA, hφ, ip_zero]
  · intro n A B hA hB μ u v h
    have h₀ : mulVecC A v = μ • u := congrArg Prod.fst h
    have hn : -mulVecC B u = μ • v := congrArg Prod.snd h
    have h₁ : mulVecC B u = (-μ) • v := by
      simpa only [neg_neg, neg_smul] using congrArg Neg.neg hn
    obtain ⟨he, hp⟩ := mode_energy hA hB h₀ h₁
    refine ⟨he, hp, fun hz => ⟨orthogonal hA hz h₀, orthogonal hB (neg_ne_zero.mpr hz) h₁⟩,
      stable hA hB h₀ h₁, ?_⟩
    intro hP hre hne
    have hz : μ ≠ 0 := fun hμ => hre (by simp [hμ])
    have he' := zero_energy hre he
    have hv : 0 < (innerC v (mulVecC A v)).re := by
      refine lt_of_le_of_ne (hP v) fun hzero => ?_
      have hs : μ • u = 0 := h₀.symm.trans (psd_kernel hA hP hzero.symm)
      exact mode_left_ne hz h₁ hne ((smul_eq_zero.mp hs).resolve_left hz)
    linarith
  · intro α a b c hα A B
    have hA : IsRealSymm A := by
      intro i j
      fin_cases i <;> fin_cases j <;> rfl
    have hB : IsRealSymm B := by
      intro i j
      fin_cases i <;> fin_cases j <;> rfl
    have hP : IsPosSemiDef A := by
      intro u
      rw [diag_energy 0 0 α u (by simp [mv_diag₀]) (by simp)]
      exact mul_nonneg hα.le (Complex.normSq_nonneg _)
    refine ⟨hA, hB, hP, ?_, ?_, ?_⟩
    · intro hc
      have hD : IsPosDefOnOrthKer A B := by
        intro u hu ho
        have hu₀ : u 0 = 0 := by
          simpa [ip2] using ho (![1, 0]) (kernel_basis α)
        have hu₁ : u 1 ≠ 0 := by
          intro h
          exact hu (funext (Fin.forall_fin_two.mpr ⟨hu₀, h⟩))
        rw [diag_energy a b c u (by simp [hu₀]) (by simp [hu₀])]
        exact mul_pos hc (Complex.normSq_pos.mpr hu₁)
      refine ⟨hD, fun μ u v h hne => ?_⟩
      have h₀ : mulVecC A v = μ • u := congrArg Prod.fst h
      have hn : -mulVecC B u = μ • v := congrArg Prod.snd h
      have h₁ : mulVecC B u = (-μ) • v := by
        simpa only [neg_neg, neg_smul] using congrArg Neg.neg hn
      refine ⟨stable hA hB h₀ h₁ hP hD hne, ?_⟩
      by_cases hz : μ = 0
      · exact Or.inl (by simp [hz])
      · right
        change mulVecC (mat2R 0 0 0 α) v = μ • u at h₀
        change mulVecC (mat2R a b b c) u = (-μ) • v at h₁
        have e₀ : (0 : ℂ) = μ * u 0 := by
          simpa [mv_diag₀] using congrFun h₀ 0
        have e₁ : (α : ℂ) * v 1 = μ * u 1 := by
          simpa [mv_diag₁] using congrFun h₀ 1
        have hu₀ : u 0 = 0 := (mul_eq_zero.mp e₀.symm).resolve_left hz
        have hu₁ : u 1 ≠ 0 := by
          intro h'
          exact mode_left_ne hz h₁ hne (funext (Fin.forall_fin_two.mpr ⟨hu₀, h'⟩))
        have e₂ : (c : ℂ) * u 1 = (-μ) * v 1 := by
          simpa [mv2₁, hu₀] using congrFun h₁ 1
        have hm : (μ ^ 2 + ((α * c : ℝ) : ℂ)) * u 1 = 0 := by
          push_cast
          linear_combination -μ * e₁ + (α : ℂ) * e₂
        have he := (mul_eq_zero.mp hm).resolve_right hu₁
        linear_combination he
    · intro r hr hr₂
      let u : Fin 2 → ℂ := ![0, (r : ℂ)]
      let v : Fin 2 → ℂ := ![-(b : ℂ), -(c : ℂ)]
      refine ⟨u, v, ?_, Prod.ext ?_ ?_⟩
      · intro h
        have he : (r : ℂ) = 0 := congrFun (congrArg Prod.fst h) 1
        exact (Complex.ofReal_ne_zero.mpr hr.ne') he
      · change mulVecC (mat2R 0 0 0 α) v = (r : ℂ) • u
        apply funext
        refine Fin.forall_fin_two.mpr ⟨by simp [mv_diag₀, u], ?_⟩
        have he : (r : ℂ) ^ 2 = (α : ℂ) * -(c : ℂ) := by exact_mod_cast hr₂
        simpa [mv_diag₁, u, v, pow_two] using he.symm
      · change -mulVecC (mat2R a b b c) u = (r : ℂ) • v
        apply funext
        refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
        · simp [mv2₀, u, v, mul_comm]
        · simp [mv2₁, u, v, mul_comm]
    · intro hd φ ψ
      have hφ : φ = (![1, 0] : Fin 2 → ℂ) := by
        apply funext
        exact Fin.forall_fin_two.mpr ⟨by simp [φ], by norm_num [φ]⟩
      have hψ₀ : ψ 0 = ((-c / (a * c - b ^ 2) : ℝ) : ℂ) := by simp [ψ]
      have hψ₁ : ψ 1 = ((b / (a * c - b ^ 2) : ℝ) : ℂ) := by norm_num [ψ]
      have hv : innerC φ ψ = ψ 0 := by
        rw [hφ, ip2]
        simp
      have hip : (innerC φ ψ).re = -c / (a * c - b ^ 2) := by
        rw [hv, hψ₀, Complex.ofReal_re]
      refine ⟨hφ.symm ▸ kernel_basis α, ?_, hip, ?_⟩
      · change mulVecC (mat2R a b b c) ψ = -φ
        apply funext
        refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
        · have hv : a * (-c / (a * c - b ^ 2)) + b * (b / (a * c - b ^ 2)) = -1 := by
            field_simp [hd.ne]
            <;> ring
          simpa [mv2₀, hψ₀, hψ₁, hφ, Complex.ofReal_add, Complex.ofReal_mul] using
            congrArg Complex.ofReal hv
        · have hv : b * (-c / (a * c - b ^ 2)) + c * (b / (a * c - b ^ 2)) = 0 := by
            field_simp [hd.ne]
            <;> ring
          simpa [mv2₁, hψ₀, hψ₁, hφ, Complex.ofReal_add, Complex.ofReal_mul] using
            congrArg Complex.ofReal hv
      · rw [hip]
        constructor
        · intro h
          have hm := mul_neg_of_pos_of_neg h hd
          rw [div_mul_cancel₀ _ hd.ne] at hm
          linarith
        · intro hc
          exact div_pos_of_neg_of_neg (neg_neg_of_pos hc) hd
