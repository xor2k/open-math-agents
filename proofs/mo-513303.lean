import OMAStatements.S_mo_513303

namespace OMA.MoProof

open scoped Classical ArithmeticFunction
open OMA.S_mo_513303

variable {G : Type} [Group G] [Fintype G]

private lemma upper_sum {α : Type} [PartialOrder α] [OrderTop α] [Fintype α]
    (w : α → ℂ) : ∃ a : α → ℂ, ∀ K, (∑ H, if K ≤ H then a H else 0) = w K := by
  let : LocallyFiniteOrder α := Fintype.toLocallyFiniteOrder
  let T : (α → ℂ) →ₗ[ℂ] (α → ℂ) :=
    { toFun := fun f K => ∑ H ∈ Finset.Ici K, f H
      map_add' := by intros; ext1; simp [Finset.sum_add_distrib]
      map_smul' := by intros; ext1; simp [Finset.mul_sum] }
  have hi : Function.Injective T := by
    intro f g h
    funext x
    rw [IncidenceAlgebra.moebius_inversion_top f (T f) (fun _ => rfl) x,
      IncidenceAlgebra.moebius_inversion_top g (T g) (fun _ => rfl) x, h]
  obtain ⟨a, rfl⟩ := LinearMap.injective_iff_surjective.mp hi w
  refine ⟨a, fun K => ?_⟩
  rw [← Finset.sum_filter]
  change _ = ∑ H ∈ Finset.Ici K, a H
  congr 1
  ext
  simp

omit [Fintype G] in
private lemma power_le {g h : G} (n : ℕ) (e : Subgroup.zpowers g ≤ Subgroup.zpowers h) :
    Subgroup.zpowers (g ^ n) ≤ Subgroup.zpowers (h ^ n) := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (Subgroup.zpowers_le.mp e)
  apply Subgroup.zpowers_le.mpr
  apply Subgroup.mem_zpowers_iff.mpr
  exact ⟨k, by rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]⟩

private lemma coefficients (C : Set (Subgroup G))
    (hc : ∀ (x : G) (H : Subgroup G), H.map (MulAut.conj x).toMonoidHom ∈ C ↔ H ∈ C)
    (n : ℕ) :
    ∃ c : Subgroup G → ℂ, ∀ g, (∑ H, c H * permCharacter H g) = splittingWeight C (g ^ n) := by
  let w : Subgroup G → ℂ := fun K =>
    if ∃ h : G, Subgroup.zpowers h = K ∧ Subgroup.zpowers (h ^ n) ∈ C then 1 else 0
  have hw (g : G) : w (Subgroup.zpowers g) = splittingWeight C (g ^ n) := by
    have e : (∃ h : G, Subgroup.zpowers h = Subgroup.zpowers g ∧
        Subgroup.zpowers (h ^ n) ∈ C) ↔ Subgroup.zpowers (g ^ n) ∈ C := by
      refine ⟨fun ⟨h, he, hm⟩ => ?_, fun h => ⟨g, rfl, h⟩⟩
      rwa [le_antisymm (power_le n he.ge) (power_le n he.le)]
    simp only [w, e, splittingWeight]
  obtain ⟨a, ha⟩ := upper_sum w
  refine ⟨fun H => a H * (Nat.card H : ℂ) / (Nat.card G : ℂ), fun g => ?_⟩
  have he (H : Subgroup G) :
      a H * (Nat.card H : ℂ) / (Nat.card G : ℂ) * permCharacter H g =
        (∑ x : G, if Subgroup.zpowers (x⁻¹ * g * x) ≤ H then a H else 0) / (Nat.card G : ℂ) := by
    have hH : (Nat.card H : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
    unfold permCharacter
    rw [tsum_fintype]
    simp only [Subgroup.zpowers_le]
    rw [show (∑ x : G, if x⁻¹ * g * x ∈ H then a H else 0) =
      a H * ∑ x : G, if x⁻¹ * g * x ∈ H then (1 : ℂ) else 0 by
        simp only [Finset.mul_sum, mul_ite, mul_one, mul_zero]]
    field_simp
  simp_rw [he]
  rw [← Finset.sum_div, Finset.sum_comm]
  have hx (x : G) : w (Subgroup.zpowers (x⁻¹ * g * x)) = splittingWeight C (g ^ n) := by
    rw [hw]
    have hh := hc x⁻¹ (Subgroup.zpowers (g ^ n))
    rw [MonoidHom.map_zpowers, map_pow] at hh
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv] at hh
    simp only [splittingWeight, hh]
  simp_rw [ha, hx]
  have hG : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  field_simp

open ArithmeticFunction

private lemma inversion (A : ℕ → ℂ)
    (hs : Summable (fun q : ℕ × ℕ => (moebius (q.1 + 1) : ℂ) * A ((q.1 + 1) * (q.2 + 1)))) :
    (∑' i : ℕ, ∑' j : ℕ, (moebius (i + 1) : ℂ) * A ((i + 1) * (j + 1))) = A 1 := by
  let f : ℕ+ × ℕ+ → ℂ := fun q => (moebius q.1 : ℂ) * A (q.1.val * q.2.val)
  let e := Equiv.prodCongr Equiv.pnatEquivNat.symm Equiv.pnatEquivNat.symm
  have hf : Summable f := e.summable_iff.mp hs
  have hd := sigmaAntidiagonalEquivProd.summable_iff.mpr hf
  have hsum (n : ℕ+) :
      (∑' d : Nat.divisorsAntidiagonal n, (f ∘ sigmaAntidiagonalEquivProd) ⟨n,d⟩) =
        if n = 1 then A 1 else 0 := by
    rw [tsum_fintype]
    calc
      _ = ∑ d ∈ (n : ℕ).divisorsAntidiagonal, (moebius d.1 : ℂ) * A n := by
        rw [← (n : ℕ).divisorsAntidiagonal.sum_attach]
        apply Finset.sum_congr rfl
        intro d _
        change (moebius d.val.1 : ℂ) * A (d.val.1 * d.val.2) = _
        rw [(Nat.mem_divisorsAntidiagonal.mp d.property).1]
      _ = _ := by
        rw [← Finset.sum_mul, Nat.sum_divisorsAntidiagonal (fun a _ => (moebius a : ℂ)),
          ← Int.cast_sum, ← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply]
        by_cases hn : n = 1
        · subst n; simp
        · have hv : n.val ≠ 1 := fun h => hn (Subtype.ext h)
          simp [hn, hv]
  rw [← hs.tsum_prod]
  change (∑' q, f (e q)) = _
  rw [e.tsum_eq f, ← sigmaAntidiagonalEquivProd.tsum_eq f]
  change (∑' q, (f ∘ sigmaAntidiagonalEquivProd) q) = _
  rw [hd.tsum_sigma]
  simp_rw [hsum]
  simp

variable {bad : Finset Nat.Primes}

private lemma powers {s : ℂ} (hs : 1 < s.re) :
    Summable (fun q : (ℕ × ℕ) × GoodPrime bad =>
      ‖((q.2.val.val : ℂ) ^ (-s)) ^ ((q.1.1 + 1) * (q.1.2 + 1))‖) := by
  let z : GoodPrime bad → ℂ := fun p => (p.val.val : ℂ) ^ (-s)
  have hz (p : GoodPrime bad) : ‖z p‖ = (p.val.val : ℝ) ^ (-s.re) :=
    Complex.norm_natCast_cpow_of_pos p.val.property.pos _
  have hp : Summable (fun p : GoodPrime bad => ‖z p‖) := by
    simp_rw [hz]
    exact (Nat.Primes.summable_rpow.mpr (neg_lt_neg hs)).subtype _
  have hhalf (p : GoodPrime bad) : ‖z p‖ ≤ 1 / 2 := by
    have h2 : (2 : ℝ) ≤ p.val.val := by exact_mod_cast p.val.property.two_le
    rw [hz]
    apply (Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ p.val.val)
      (neg_le_neg hs.le)).trans
    rw [Real.rpow_neg_one, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h2
  have hg : Summable (fun i : ℕ => (1 / 2 : ℝ) ^ i) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hd := hg.mul_of_nonneg hg (fun i => by dsimp; positivity) (fun i => by dsimp; positivity)
  have ht := hd.mul_of_nonneg hp (fun i => by dsimp; positivity) (fun p => norm_nonneg _)
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ ht
  rintro ⟨⟨i,j⟩,p⟩
  change ‖z p ^ ((i + 1) * (j + 1))‖ ≤ (1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ j * ‖z p‖
  rw [norm_pow, ← pow_add]
  calc
    _ ≤ ‖z p‖ ^ (i + j + 1) := pow_le_pow_of_le_one (norm_nonneg _)
      ((hhalf p).trans (by norm_num)) (by nlinarith)
    _ ≤ _ := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hhalf p) _) (norm_nonneg _)

private lemma div_bound (x : ℂ) {m : ℕ} (hm : 0 < m) : ‖x / (m : ℂ)‖ ≤ ‖x‖ := by
  rw [norm_div, Complex.norm_natCast]
  exact div_le_self (norm_nonneg _) (by exact_mod_cast hm)

private noncomputable def series (F : GoodPrime bad → G) (C : Set (Subgroup G)) (s : ℂ)
    (n : ℕ) : ℂ :=
  ∑' p : GoodPrime bad, splittingWeight C (F p ^ n) * ((p.val.val : ℂ) ^ (-s)) ^ n / (n : ℂ)

omit [Fintype G] in
private lemma series_sum (F : GoodPrime bad → G) (C : Set (Subgroup G)) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun q : ℕ × ℕ => (moebius (q.1 + 1) : ℂ) *
      series F C s ((q.1 + 1) * (q.2 + 1))) := by
  let f (n : ℕ) (p : GoodPrime bad) :=
    splittingWeight C (F p ^ n) * ((p.val.val : ℂ) ^ (-s)) ^ n / (n : ℂ)
  have ht : Summable (fun q : (ℕ × ℕ) × GoodPrime bad =>
      (moebius (q.1.1 + 1) : ℂ) * f ((q.1.1 + 1) * (q.1.2 + 1)) q.2) := by
    apply Summable.of_norm_bounded (powers (bad := bad) hs)
    rintro ⟨⟨i,j⟩,p⟩
    have hm : ‖(moebius (i + 1) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast (abs_moebius_le_one (n := i + 1))
    dsimp only [f]
    rw [norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) hm).trans
    apply (div_bound _ (by positivity)).trans
    unfold splittingWeight
    split <;> simp
  simpa only [series, f, tsum_mul_left] using ht.prod

private noncomputable def entry (F : GoodPrime bad → G) (s : ℂ) (i : ℕ)
    (H : Subgroup G) (q : ℕ × GoodPrime bad) : ℂ :=
  permCharacter H (F q.2 ^ (q.1 + 1)) *
    ((q.2.val.val : ℂ) ^ (-s)) ^ ((i + 1) * (q.1 + 1)) / ((q.1 + 1 : ℕ) : ℂ)

private lemma entry_sum (F : GoodPrime bad → G) {s : ℂ} (hs : 1 < s.re)
    (i : ℕ) (H : Subgroup G) : Summable (entry F s i H) := by
  obtain ⟨B,hB⟩ := (Set.finite_range (fun g : G => ‖permCharacter H g‖)).bddAbove
  let e : ℕ × GoodPrime bad → (ℕ × ℕ) × GoodPrime bad := fun q => ((i,q.1),q.2)
  have he : Function.Injective e := by
    rintro ⟨a,p⟩ ⟨b,q⟩ h
    simpa [e] using h
  apply Summable.of_norm_bounded (((powers hs).comp_injective he).mul_left B)
  intro q
  unfold entry
  apply (div_bound _ (Nat.succ_pos _)).trans
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hB (Set.mem_range_self _)) (norm_nonneg _)

private lemma row (F : GoodPrime bad → G) (C : Set (Subgroup G)) (c : ℕ → Subgroup G → ℂ)
    (hc : ∀ n g, (∑ H, c n H * permCharacter H g) = splittingWeight C (g ^ n))
    {s : ℂ} (hs : 1 < s.re) (i : ℕ) :
    formulaTerm F c s i =
      ∑' j : ℕ, (moebius (i + 1) : ℂ) * series F C s ((i + 1) * (j + 1)) := by
  let a := c ((i + 1) % Nat.card G)
  have hl (H : Subgroup G) : logArtin F H (((i + 1 : ℕ) : ℂ) * s) =
      ∑' q, entry F s i H q := by
    unfold logArtin entry
    apply tsum_congr
    intro q
    rw [← mul_neg, Complex.cpow_nat_mul, pow_mul]
  let f (H : Subgroup G) (q : ℕ × GoodPrime bad) := a H * entry F s i H q
  have hf (H : Subgroup G) (_ : H ∈ Finset.univ) : Summable (f H) :=
    (entry_sum F hs i H).mul_left _
  have ht : Summable (fun q => ∑ H, f H q) := summable_sum hf
  unfold formulaTerm
  rw [tsum_fintype]
  simp_rw [hl, ← tsum_mul_left]
  change _ * (∑ H, ∑' q, f H q) = _
  rw [← Summable.tsum_finsetSum hf, ht.tsum_prod, ← tsum_mul_left]
  apply tsum_congr
  intro j
  unfold series
  rw [← tsum_mul_left, ← tsum_mul_left]
  apply tsum_congr
  intro p
  dsimp only [f, entry, a]
  simp_rw [← mul_div_assoc, ← mul_assoc, ← Finset.sum_div, ← Finset.sum_mul]
  rw [hc, pow_mod_natCard, ← pow_mul, Nat.mul_comm (j + 1) (i + 1), Nat.cast_mul]
  ring

end OMA.MoProof

open OMA.MoProof OMA.S_mo_513303

theorem OMA.solution : type_of% @OMA.S_mo_513303.main := by
  classical
  intro L _ _ _ C hC
  choose c hc using coefficients C hC
  refine ⟨c, ?_⟩
  intro bad D s hs
  have ht := series_sum D.frobenius C hs
  simp_rw [row D.frobenius C c hc hs]
  refine ⟨ht.prod.norm, ?_⟩
  rw [inversion _ ht]
  simp [series, primeZeta]
