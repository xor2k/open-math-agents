import OMAStatements.S_mo_185585
import Mathlib.Tactic.Linarith

namespace OMA.S_mo_185585.Sol

noncomputable section

private lemma star_two : starRingEnd ℂ (2 : ℂ) = 2 :=
  map_ofNat (starRingEnd ℂ) 2

private lemma negFun_eq (K : CompactKahlerDolbeault) (f : K.Fun) :
    K.negFun f = K.smulFun (-1 : ℂ) f := by
  rw [K.neg_smulFun, K.one_smulFun]

private lemma neg11_eq (K : CompactKahlerDolbeault) (η : K.Form11) :
    K.neg11 η = K.smul11 (-1 : ℂ) η := by
  rw [K.neg_smul11, K.one_smul11]

private lemma im_real (K : CompactKahlerDolbeault) (φ : K.Fun) :
    K.conjFun (imPart K φ) = imPart K φ := by
  unfold imPart
  rw [K.conjFun_smul, K.conjFun_add, K.conjFun_neg, K.conjFun_conjFun]
  have hs : starRingEnd ℂ (-(Complex.I / 2)) = -(-(Complex.I / 2)) := by
    simp [map_div₀, star_two] <;> ring
  rw [hs, K.neg_smulFun, ← K.smulFun_neg]
  have h (f g : K.Fun) :
      K.negFun (K.addFun f (K.negFun g)) = K.addFun g (K.negFun f) := by
    rw [negFun_eq K (K.addFun f (K.negFun g)), K.smulFun_add, negFun_eq K g,
      K.smulFun_smul, show (-1 : ℂ) * (-1) = 1 by norm_num, K.one_smulFun,
      ← negFun_eq K f, K.addFun_comm]
  rw [h]

private lemma potential (K : CompactKahlerDolbeault) (X : HolVecField K)
    (hp : ∃ p, X.vanishesAt p) : HasComplexPotential K X := by
  obtain ⟨p, hp⟩ := hp
  obtain ⟨α, f, hα, hdec⟩ :=
    K.hodge_decomp_01 X.contractOmega X.contractOmega_closed
  obtain ⟨c, hc⟩ := K.holomorphic_const _
    (X.pair10_holomorphic _ (K.kahler_conj_harmonic α hα))
  have hz := X.pair10_vanish (K.conj01 α) p hp
  rw [hc, K.eval_constFun] at hz
  have hi := X.l2_contract_identity α
  rw [hdec, K.l2Inner_add_right, K.l2Inner_harmonic_exact α f hα, add_zero,
    hc, hz, K.constFun_zero, K.intFun_zero] at hi
  refine ⟨K.smulFun (-(1 / 2 : ℂ)) f, ?_⟩
  rw [K.dbar_smul, hdec, K.l2Inner_self_eq_zero α hi, K.zero01_add]

private lemma contract_exact (K : CompactKahlerDolbeault) (X : HolVecField K)
    (φ : K.Fun) (hφ : K.dbar φ = K.smul01 (-(1 / 2 : ℂ)) X.contractOmega) :
    X.contractOmega = K.dbar (K.smulFun (-2 : ℂ) φ) := by
  rw [K.dbar_smul, hφ, K.smul01_smul,
    show (-2 : ℂ) * (-(1 / 2)) = 1 by norm_num, K.one_smul01]

private lemma obstruction (K : CompactKahlerDolbeault) (X : HolVecField K)
    (hpot : HasComplexPotential K X) (α : K.Form01) (hα : K.isHarmonic01 α) :
    X.pair10 (K.conj01 α) = K.zeroFun := by
  obtain ⟨φ, hφ⟩ := hpot
  obtain ⟨c, hc⟩ := K.holomorphic_const _
    (X.pair10_holomorphic _ (K.kahler_conj_harmonic α hα))
  have hi : K.intFun (K.constFun c) = 0 := by
    rw [← hc, ← X.l2_contract_identity α, contract_exact K X φ hφ]
    exact K.l2Inner_harmonic_exact α _ hα
  rw [hc, K.intFun_const_eq_zero c hi, K.constFun_zero]

private lemma lie_eq (K : CompactKahlerDolbeault) (X : HolVecField K) (φ : K.Fun)
    (hφ : K.dbar φ = K.smul01 (-(1 / 2 : ℂ)) X.contractOmega) :
    lieReOmega K X = K.add11 (K.neg11 (K.ddbar φ)) (K.ddbar (K.conjFun φ)) := by
  have hdel : K.del01 X.contractOmega = K.smul11 (-2 : ℂ) (K.ddbar φ) := by
    rw [contract_exact K X φ hφ, K.dbar_smul, K.del01_smul, K.del01_dbar]
  rw [lieReOmega, hdel, K.conj11_smul, K.conj11_ddbar, neg11_eq K (K.ddbar φ),
    neg11_eq K (K.ddbar (K.conjFun φ))]
  simp only [K.smul11_smul]
  rw [show (1 / 2 : ℂ) * (-2) = -1 by norm_num,
    show (1 / 2 : ℂ) * (starRingEnd ℂ (-2) * (-1)) = 1 by
      rw [map_neg, star_two]
      norm_num, K.one_smul11]

private lemma cartan (K : CompactKahlerDolbeault) (X : HolVecField K) (φ : K.Fun)
    (hφ : K.dbar φ = K.smul01 (-(1 / 2 : ℂ)) X.contractOmega) :
    lieReOmega K X = K.smul11 (-(2 : ℂ) * Complex.I) (K.ddbar (imPart K φ)) := by
  have hm : -(2 : ℂ) * Complex.I * -(Complex.I / 2) = -1 := calc
    _ = Complex.I ^ 2 := by ring
    _ = -1 := Complex.I_sq
  rw [lie_eq K X φ hφ, imPart, K.ddbar_smul, K.ddbar_add, K.ddbar_neg,
    K.smul11_smul, hm, K.smul11_add, neg11_eq K (K.ddbar φ),
    neg11_eq K (K.ddbar (K.conjFun φ)), K.smul11_smul,
    show (-1 : ℂ) * (-1) = 1 by norm_num, K.one_smul11]

private lemma real_iff (K : CompactKahlerDolbeault) (X : HolVecField K)
    (hp : ∃ p, X.vanishesAt p) :
    HasRealPotential K X ↔ lieReOmega K X = K.zero11 := by
  constructor
  · rintro ⟨φ, hreal, hφ⟩
    rw [lie_eq K X φ hφ, hreal, K.add11_comm, K.add11_neg]
  · intro hlie
    obtain ⟨φ, hφ⟩ := potential K X hp
    rw [cartan K X φ hφ] at hlie
    have hz := congrArg (K.smul11 (Complex.I / 2)) hlie
    have hm : (Complex.I / 2) * (-(2 : ℂ) * Complex.I) = 1 := calc
      _ = -(Complex.I ^ 2) := by ring
      _ = 1 := by rw [Complex.I_sq, neg_neg]
    rw [K.smul11_smul, hm, K.one_smul11, K.smul11_zero] at hz
    obtain ⟨c, hc⟩ := K.pluriharmonic_real_const _ (im_real K φ) hz
    let z := K.constFun (Complex.I * (c : ℂ))
    have hdiff : K.addFun φ (K.negFun (K.conjFun φ)) = K.addFun z z := by
      have h := congrArg (K.smulFun (2 * Complex.I)) hc
      change K.smulFun (2 * Complex.I)
        (K.smulFun (-(Complex.I / 2)) (K.addFun φ (K.negFun (K.conjFun φ)))) =
        K.smulFun (2 * Complex.I) (K.constFun (c : ℂ)) at h
      have h₁ : (2 * Complex.I) * -(Complex.I / 2) = 1 := calc
        _ = -(Complex.I ^ 2) := by ring
        _ = 1 := by rw [Complex.I_sq, neg_neg]
      have h₂ : (2 * Complex.I) * (c : ℂ) =
          Complex.I * (c : ℂ) + Complex.I * (c : ℂ) := by ring
      rwa [K.smulFun_smul, K.smulFun_const, h₁, K.one_smulFun, h₂, K.constFun_add] at h
    have hφ' : K.addFun (K.addFun z z) (K.conjFun φ) = φ := by
      rw [← hdiff, K.addFun_assoc, K.addFun_comm (K.negFun (K.conjFun φ)),
        K.addFun_neg, K.addFun_comm φ K.zeroFun, K.zeroFun_add]
    refine ⟨K.addFun φ (K.negFun z), ?_, ?_⟩
    · have hcz : K.negFun (K.conjFun z) = z := by
        dsimp [z]
        rw [K.conjFun_const, negFun_eq, K.smulFun_const]
        simp [neg_mul]
      rw [K.conjFun_add, K.conjFun_neg, hcz]
      symm
      calc
        K.addFun φ (K.negFun z) =
            K.addFun (K.addFun (K.addFun z z) (K.conjFun φ)) (K.negFun z) :=
          congrArg (fun f => K.addFun f (K.negFun z)) hφ'.symm
        _ = K.addFun (K.conjFun φ) (K.addFun (K.addFun z z) (K.negFun z)) := by
          rw [K.addFun_comm (K.addFun z z) (K.conjFun φ), K.addFun_assoc]
        _ = K.addFun (K.conjFun φ) z := by
          rw [K.addFun_assoc z z, K.addFun_neg, K.addFun_comm z K.zeroFun, K.zeroFun_add]
    · have hd : K.dbar (K.negFun z) = K.zero01 := by
        dsimp [z]
        rw [negFun_eq, K.smulFun_const, K.dbar_const]
      rw [K.dbar_add, hd, K.add01_zero, hφ]

private abbrev model : CompactKahlerDolbeault where
  Pt := Unit
  Fun := ℂ × ℂ
  zeroFun := (0, 0)
  addFun := fun f g => (f.1 + g.1, f.2 + g.2)
  negFun := fun f => (-f.1, -f.2)
  addFun_comm := by intro f g; apply Prod.ext <;> exact add_comm _ _
  addFun_assoc := by intro f g h; apply Prod.ext <;> exact add_assoc _ _ _
  zeroFun_add := by intro f; apply Prod.ext <;> exact zero_add _
  addFun_neg := by intro f; apply Prod.ext <;> exact add_neg_cancel _
  smulFun := fun c f => (c * f.1, c * f.2)
  smulFun_add := by intro c f g; apply Prod.ext <;> exact mul_add _ _ _
  smulFun_neg := by intro c f; apply Prod.ext <;> exact mul_neg _ _
  neg_smulFun := by intro c f; apply Prod.ext <;> exact neg_mul _ _
  smulFun_smul := by intro a b f; apply Prod.ext <;> exact (mul_assoc _ _ _).symm
  one_smulFun := by intro f; apply Prod.ext <;> exact one_mul _
  Form01 := ℂ × ℂ
  zero01 := (0, 0)
  add01 := fun α β => (α.1 + β.1, α.2 + β.2)
  neg01 := fun α => (-α.1, -α.2)
  zero01_add := by intro α; apply Prod.ext <;> exact zero_add _
  add01_zero := by intro α; apply Prod.ext <;> exact add_zero _
  smul01 := fun c α => (c * α.1, c * α.2)
  smul01_smul := by intro a b α; apply Prod.ext <;> exact (mul_assoc _ _ _).symm
  one_smul01 := by intro α; apply Prod.ext <;> exact one_mul _
  Form10 := ℂ × ℂ
  Form11 := ℂ
  zero11 := 0
  add11 := (· + ·)
  neg11 := Neg.neg
  add11_comm := add_comm
  add11_assoc := add_assoc
  zero11_add := zero_add
  add11_neg := add_neg_cancel
  smul11 := (· * ·)
  smul11_add := mul_add
  smul11_neg := mul_neg
  neg_smul11 := neg_mul
  smul11_smul := fun a b η => (mul_assoc a b η).symm
  one_smul11 := one_mul
  smul11_zero := mul_zero
  eval := fun f _ => f.1 + f.2
  constFun := fun c => (c, 0)
  eval_constFun := by intro c _; exact add_zero c
  constFun_add := by intro a b; apply Prod.ext <;> simp
  constFun_zero := rfl
  smulFun_const := by intro a b; apply Prod.ext <;> simp
  conjFun := fun f => (starRingEnd ℂ f.1, starRingEnd ℂ f.2)
  conjFun_conjFun := by intro f; apply Prod.ext <;> simp
  conjFun_add := by intro f g; apply Prod.ext <;> simp
  conjFun_neg := by intro f; apply Prod.ext <;> simp
  conjFun_smul := by intro c f; apply Prod.ext <;> simp
  conjFun_const := by intro c; apply Prod.ext <;> simp
  dbar := fun f => (0, f.2)
  dbar_add := by intro f g; apply Prod.ext <;> simp
  dbar_neg := by intro f; apply Prod.ext <;> simp
  dbar_smul := by intro c f; apply Prod.ext <;> simp
  dbar_const := by intro c; rfl
  del01 := Prod.snd
  del01_smul := by intro c α; rfl
  ddbar := Prod.snd
  del01_dbar := by intro f; rfl
  ddbar_add := by intro f g; rfl
  ddbar_neg := by intro f; rfl
  ddbar_smul := by intro c f; rfl
  conj11 := fun η => -starRingEnd ℂ η
  conj11_smul := by intro c η; simp [mul_neg]
  conj11_ddbar := by intro f; rfl
  isDbarClosed01 := fun _ => True
  isHarmonic01 := fun α => α.2 = 0
  isHolomorphic10 := fun β => β.2 = 0
  conj01 := fun α => (starRingEnd ℂ α.1, starRingEnd ℂ α.2)
  kahler_conj_harmonic := by intro α h; change starRingEnd ℂ α.2 = 0; simp [h]
  hodge_decomp_01 := by
    intro β _
    exact ⟨(β.1, 0), (0, β.2), rfl, Prod.ext (add_zero _).symm (zero_add _).symm⟩
  l2Inner := fun α β => starRingEnd ℂ α.1 * β.1 + starRingEnd ℂ α.2 * β.2
  l2Inner_add_right := by intro α β γ; dsimp; ring
  l2Inner_smul_right := by intro α c β; dsimp; ring
  l2Inner_harmonic_exact := by
    intro α f h
    change starRingEnd ℂ α.1 * 0 + starRingEnd ℂ α.2 * f.2 = 0
    simp [h]
  l2Inner_self_eq_zero := by
    intro α h
    change starRingEnd ℂ α.1 * α.1 + starRingEnd ℂ α.2 * α.2 = 0 at h
    rw [mul_comm (starRingEnd ℂ α.1) α.1, mul_comm (starRingEnd ℂ α.2) α.2,
      Complex.mul_conj, Complex.mul_conj] at h
    have hr := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hr
    have h₁ : Complex.normSq α.1 = 0 :=
      le_antisymm (by linarith [Complex.normSq_nonneg α.2]) (Complex.normSq_nonneg _)
    have h₂ : Complex.normSq α.2 = 0 :=
      le_antisymm (by linarith [Complex.normSq_nonneg α.1]) (Complex.normSq_nonneg _)
    exact Prod.ext (Complex.normSq_eq_zero.mp h₁) (Complex.normSq_eq_zero.mp h₂)
  intFun := Prod.fst
  intFun_zero := rfl
  intFun_const_eq_zero := fun _ h => h
  holomorphic_const := by
    intro f h
    have h₂ := congrArg (fun z : ℂ × ℂ => z.2) h
    exact ⟨f.1, Prod.ext rfl h₂⟩
  pluriharmonic_real_const := by
    intro f hc hd
    have h : starRingEnd ℂ f.1 = f.1 := congrArg Prod.fst hc
    exact ⟨f.1.re, Prod.ext (Complex.conj_eq_iff_re.mp h).symm hd⟩

private abbrev field (a b : ℂ) : HolVecField model where
  vanishesAt := fun _ => a = 0
  contractOmega := (a, b)
  contractOmega_closed := trivial
  pair10 := fun β => (β.1 * a + β.2 * b, -(β.2 * b))
  pair10_holomorphic := by
    intro β h
    change β.2 = 0 at h
    change (0, -(β.2 * b)) = (0, 0)
    simp [h]
  pair10_vanish := by
    intro β p h
    change a = 0 at h
    change β.1 * a + β.2 * b + -(β.2 * b) = 0
    simp [h]
  l2_contract_identity := by intro α; rfl

private lemma witnesses :
    ∃ (K : CompactKahlerDolbeault) (α : K.Form01) (X₀ Xε Y : HolVecField K),
      K.isHarmonic01 α ∧ α ≠ K.zero01 ∧
      (∃ p : K.Pt, X₀.vanishesAt p) ∧ lieReOmega K X₀ = K.zero11 ∧ HasRealPotential K X₀ ∧
      (∃ p : K.Pt, Xε.vanishesAt p) ∧ lieReOmega K Xε ≠ K.zero11 ∧
        HasComplexPotential K Xε ∧ ¬ HasRealPotential K Xε ∧
      (∀ p : K.Pt, ¬ Y.vanishesAt p) ∧ ¬ HasComplexPotential K Y := by
  have hp₀ : ∃ p, (field 0 1).vanishesAt p := ⟨(), rfl⟩
  have hpε : ∃ p, (field 0 Complex.I).vanishesAt p := ⟨(), rfl⟩
  have hreal : HasRealPotential model (field 0 1) := by
    refine ⟨(0, -(1 / 2 : ℂ)), ?_, ?_⟩
    · change (starRingEnd ℂ 0, starRingEnd ℂ (-(1 / 2 : ℂ))) = (0, -(1 / 2 : ℂ))
      simp [star_two]
    · change ((0 : ℂ), -(1 / 2 : ℂ)) = (-(1 / 2 : ℂ) * 0, -(1 / 2 : ℂ) * 1)
      simp
  have hlie : lieReOmega model (field 0 Complex.I) ≠ model.zero11 := by
    change (1 / 2 : ℂ) * Complex.I + (1 / 2 : ℂ) * -starRingEnd ℂ Complex.I ≠ 0
    have h : (1 / 2 : ℂ) * Complex.I + (1 / 2 : ℂ) * -starRingEnd ℂ Complex.I =
        Complex.I := by rw [Complex.conj_I, neg_neg]; ring
    rw [h]
    exact Complex.I_ne_zero
  refine ⟨model, (1, 0), field 0 1, field 0 Complex.I, field 1 0, rfl, ?_,
    hp₀, (real_iff model _ hp₀).mp hreal, hreal, hpε, hlie, potential model _ hpε,
    fun h => hlie ((real_iff model _ hpε).mp h), ?_, ?_⟩
  · intro h
    exact one_ne_zero (congrArg Prod.fst h : (1 : ℂ) = 0)
  · intro p h
    exact one_ne_zero (show (1 : ℂ) = 0 from h)
  · intro h
    have hz := obstruction model (field 1 0) h (1, 0) rfl
    have hf := congrArg Prod.fst hz
    change starRingEnd ℂ 1 * 1 + starRingEnd ℂ 0 * 0 = 0 at hf
    simp at hf

end

end OMA.S_mo_185585.Sol

theorem OMA.solution : type_of% @OMA.S_mo_185585.main :=
  ⟨OMA.S_mo_185585.Sol.potential, OMA.S_mo_185585.Sol.obstruction,
    OMA.S_mo_185585.Sol.cartan, OMA.S_mo_185585.Sol.real_iff,
    OMA.S_mo_185585.Sol.witnesses⟩
