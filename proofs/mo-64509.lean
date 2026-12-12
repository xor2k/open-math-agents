import OMAStatements.S_mo_64509

open CategoryTheory CategoryTheory.Limits OMA.S_mo_64509

namespace SlopePhaseProof

private theorem slope_not_additive :
    ¬ ∃ L : ClassPair →+ ℂ, ∀ x, 0 < x.1 → L x = (OMA.S_mo_64509.slope x : ℂ) := by
  rintro ⟨L, hL⟩
  let a : ClassPair := (1, 1)
  have ha := hL a (by norm_num [a])
  have haa := hL (a + a) (by norm_num [a])
  rw [map_add, ha] at haa
  have h := congrArg Complex.re haa
  norm_num [a, OMA.S_mo_64509.slope] at h

private theorem charge_norm (x : ClassPair) :
    ‖((x.1 : ℝ), (x.2 : ℝ))‖ ≤ ‖Z x‖ := by
  rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
  change |(Z x).im| ≤ ‖Z x‖ ∧ |(x.2 : ℝ)| ≤ ‖Z x‖
  refine ⟨Complex.abs_im_le_norm (Z x), ?_⟩
  have h := Complex.abs_re_le_norm (Z x)
  change |-(x.2 : ℝ)| ≤ ‖Z x‖ at h
  rwa [abs_neg] at h

private theorem charge_phase (x : ClassPair) (hx : 0 < x.1) :
    (Z x).arg = Real.pi / 2 + Real.arctan (OMA.S_mo_64509.slope x) := by
  have hr : 0 < (Z x).im := by
    change 0 < (x.1 : ℝ)
    exact_mod_cast hx
  have hz : Z x ≠ 0 := fun h => by simp [h] at hr
  have hp : 0 < (Z x).arg :=
    lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hr.le)
      (fun h => hr.ne' (Complex.arg_eq_zero_iff.mp h.symm).2)
  have hpi : (Z x).arg < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr hr.ne')
  have ht : Real.tan ((Z x).arg - Real.pi / 2) = OMA.S_mo_64509.slope x := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_sub_pi_div_two, Real.cos_sub_pi_div_two,
      Complex.cos_arg hz, Complex.sin_arg]
    change (-(-(x.2 : ℝ) / ‖Z x‖)) / ((x.1 : ℝ) / ‖Z x‖) = (x.2 : ℝ) / (x.1 : ℝ)
    rw [← neg_div, neg_neg, div_div_div_cancel_right₀ (norm_ne_zero_iff.mpr hz)]
  have he := Real.arctan_tan (x := (Z x).arg - Real.pi / 2) (by linarith) (by linarith)
  rw [ht] at he
  linarith

private theorem compare_phase (x y : ClassPair) (hx : 0 < x.1) (hy : 0 < y.1) :
    (OMA.S_mo_64509.slope x < OMA.S_mo_64509.slope y ↔ (Z x).arg < (Z y).arg) ∧
      (OMA.S_mo_64509.slope x ≤ OMA.S_mo_64509.slope y ↔ (Z x).arg ≤ (Z y).arg) := by
  rw [charge_phase x hx, charge_phase y hy, add_lt_add_iff_left, add_le_add_iff_left,
    Real.arctan_lt_arctan_iff, Real.arctan_le_arctan_iff]
  exact ⟨Iff.rfl, Iff.rfl⟩

universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]

private theorem class_of_composite_kernel (cl : C → ClassPair)
    (hadd : ∀ {F E : C} (i : F ⟶ E), Mono i → cl E = cl F + cl (cokernel i))
    (hiso : ∀ {A B : C}, (A ≅ B) → cl A = cl B)
    {F E B : C} (i : F ⟶ E) [Mono i] (q : cokernel i ⟶ B) :
    cl (kernel (cokernel.π i ≫ q)) = cl F + cl (kernel q) := by
  let f := cokernel.π i
  have he := kernelCokernelCompSequence_exact f q
  let S := (kernelCokernelCompSequence f q).sc he.toIsComplex 0
  let T := (kernelCokernelCompSequence f q).sc he.toIsComplex 1
  have ht : T.g = 0 := (isZero_cokernel_of_epi f).eq_of_tgt _ _
  let _ : Epi S.g := (ShortComplex.exact_iff_epi T ht).mp (he.exact 1)
  have hm : S.f ≫ kernel.ι (f ≫ q) = kernel.ι f := by
    change kernel.map f (f ≫ q) (𝟙 _) q (by simp) ≫ _ = _
    simp
  have hmf : Mono (kernel.ι f) := by
    dsimp [f]
    infer_instance
  have hmono : Mono S.f := by
    constructor
    intro W a b hab
    apply @Mono.right_cancellation _ _ _ _ _ hmf
    calc
      a ≫ kernel.ι f = a ≫ (S.f ≫ kernel.ι (f ≫ q)) :=
        congrArg (fun k => a ≫ k) hm.symm
      _ = (a ≫ S.f) ≫ kernel.ι (f ≫ q) := (Category.assoc _ _ _).symm
      _ = (b ≫ S.f) ≫ kernel.ι (f ≫ q) :=
        congrArg (fun k => k ≫ kernel.ι (f ≫ q)) hab
      _ = b ≫ (S.f ≫ kernel.ι (f ≫ q)) := Category.assoc _ _ _
      _ = b ≫ kernel.ι f := congrArg (fun k => b ≫ k) hm
  have hi : F ≅ kernel f :=
    (Abelian.monoIsKernelOfCokernel _ (cokernelIsCokernel i)).conePointUniqueUpToIso
      (limit.isLimit (parallelPair f 0))
  have hy : cokernel S.f ≅ kernel q :=
    (cokernelIsCokernel S.f).coconePointUniqueUpToIso
      (ShortComplex.Exact.gIsCokernel (S := S) (he.exact 0))
  have hs := hadd S.f hmono
  change cl (kernel (f ≫ q)) = cl (kernel f) + cl (cokernel S.f) at hs
  rwa [← hiso hi, hiso hy] at hs

private theorem slope_phase_test (cl : C → ClassPair)
    (hzero : ∀ X, IsZero X → cl X = 0)
    (hpos : ∀ X, ¬ IsZero X → 0 < (cl X).1 ∨ ((cl X).1 = 0 ∧ 0 < (cl X).2))
    (hadd : ∀ {F E : C} (i : F ⟶ E), Mono i → cl E = cl F + cl (cokernel i))
    {E : C} (hE : 0 < (cl E).1) (htf : torsionFree cl E)
    {R : ℝ → ℝ → Prop} (hR : ∀ a b, a < b → R a b)
    (hc : ∀ x y : ClassPair, 0 < x.1 → 0 < y.1 →
      (R (OMA.S_mo_64509.slope x) (OMA.S_mo_64509.slope y) ↔ R (Z x).arg (Z y).arg)) :
    slopeTest cl E R ↔ phaseTest cl E R := by
  constructor
  · intro hs F i hm hi hn
    let _ := hm
    have hF := htf F i hm hn
    apply (hc _ _ hF hE).mp
    have hq : ¬ IsZero (cokernel i) := fun hz => by
      have := Preadditive.epi_of_isZero_cokernel i hz
      exact hi (isIso_of_mono_of_epi i)
    have hr := congrArg Prod.fst (hadd i hm)
    have hd := congrArg Prod.snd (hadd i hm)
    change (cl E).1 = (cl F).1 + (cl (cokernel i)).1 at hr
    change (cl E).2 = (cl F).2 + (cl (cokernel i)).2 at hd
    rcases hpos _ hq with h | ⟨h, hdq⟩
    · exact hs F i hm hi hF (by omega)
    · apply hR
      have hre : (cl E).1 = (cl F).1 := by omega
      have hfr : 0 < ((cl F).1 : ℝ) := by exact_mod_cast hF
      have hdeg : ((cl F).2 : ℝ) < ((cl E).2 : ℝ) := by exact_mod_cast (show (cl F).2 < (cl E).2 by omega)
      unfold OMA.S_mo_64509.slope
      rw [hre]
      exact div_lt_div_of_pos_right hdeg hfr
  · intro hp F i hm hi hF _
    apply (hc _ _ hF hE).mpr
    exact hp F i hm hi (fun hz => by simp [hzero F hz] at hF)

private theorem bundle_slope_test (cl : C → ClassPair)
    (hzero : ∀ X, IsZero X → cl X = 0)
    (hpos : ∀ X, ¬ IsZero X → 0 < (cl X).1 ∨ ((cl X).1 = 0 ∧ 0 < (cl X).2))
    (hadd : ∀ {F E : C} (i : F ⟶ E), Mono i → cl E = cl F + cl (cokernel i))
    (hiso : ∀ {A B : C}, (A ≅ B) → cl A = cl B)
    (hquot : ∀ Q : C, ∃ (B : C) (q : Q ⟶ B), Epi q ∧ (cl (kernel q)).1 = 0 ∧ torsionFree cl B)
    (E : C) {R : ℝ → ℝ → Prop}
    (hR : ∀ a b c, a ≤ b → R b c → R a c) :
    bundleTest cl E R ↔ slopeTest cl E R := by
  constructor
  · intro hb F i hm _ hF hFE
    let _ := hm
    obtain ⟨B, q, hq, hqr, htf⟩ := hquot (cokernel i)
    let _ := hq
    let p := cokernel.π i ≫ q
    have hclass : cl (kernel p) = cl F + cl (kernel q) :=
      class_of_composite_kernel cl hadd hiso i q
    have hr := congrArg Prod.fst hclass
    have hd := congrArg Prod.snd hclass
    change (cl (kernel p)).1 = (cl F).1 + (cl (kernel q)).1 at hr
    change (cl (kernel p)).2 = (cl F).2 + (cl (kernel q)).2 at hd
    have heq : (cl (kernel p)).1 = (cl F).1 := by omega
    have hdeg : 0 ≤ (cl (kernel q)).2 := by
      by_cases hz : IsZero (kernel q)
      · rw [hzero _ hz]
        exact le_rfl
      · rcases hpos _ hz with h | ⟨_, h⟩ <;> omega
    apply hR _ _ _ _ (hb B p (by dsimp [p]; infer_instance) htf (by rwa [heq]) (by rwa [heq]))
    have hfr : 0 < ((cl F).1 : ℝ) := by exact_mod_cast hF
    have hfd : ((cl F).2 : ℝ) ≤ ((cl (kernel p)).2 : ℝ) := by
      exact_mod_cast (show (cl F).2 ≤ (cl (kernel p)).2 by omega)
    unfold OMA.S_mo_64509.slope
    rw [heq]
    exact div_le_div_of_nonneg_right hfd hfr.le
  · intro hs B p _ _ hk hke
    apply hs (kernel p) (kernel.ι p) inferInstance _ hk hke
    intro hi
    let _ := hi
    exact hke.ne (congrArg Prod.fst (hiso (asIso (kernel.ι p))))

end SlopePhaseProof

open SlopePhaseProof in
theorem OMA.solution : type_of% @OMA.S_mo_64509.main := by
  intro C _ _
  refine ⟨slope_not_additive, charge_norm, charge_phase, compare_phase, ?_⟩
  intro cl
  constructor
  · rintro ⟨X, hX, hcl⟩ ⟨L, hL⟩
    have h := hL X hX
    rw [hcl, map_zero] at h
    simp [upper] at h
  · intro hzero hpos hadd
    refine ⟨?_, ?_, ?_⟩
    · intro X hX
      rcases hpos X hX with hr | ⟨hr, hd⟩
      · left
        change 0 < ((cl X).1 : ℝ)
        exact_mod_cast hr
      · right
        change ((cl X).1 : ℝ) = 0 ∧ -((cl X).2 : ℝ) < 0
        exact ⟨by exact_mod_cast hr, neg_lt_zero.mpr (by exact_mod_cast hd)⟩
    · intro F E i hi
      rw [hadd i hi, map_add]
    · intro E hE htf
      have hlt : slopeTest cl E (· < ·) ↔ phaseTest cl E (· < ·) :=
        slope_phase_test cl hzero hpos hadd hE htf (fun _ _ h => h)
          (fun x y hx hy => (compare_phase x y hx hy).1)
      have hle : slopeTest cl E (· ≤ ·) ↔ phaseTest cl E (· ≤ ·) :=
        slope_phase_test cl hzero hpos hadd hE htf (fun _ _ h => h.le)
          (fun x y hx hy => (compare_phase x y hx hy).2)
      refine ⟨hlt, hle, ?_⟩
      intro hiso hquot
      exact ⟨(bundle_slope_test cl hzero hpos hadd hiso hquot E (fun _ _ _ => lt_of_le_of_lt)).trans hlt,
        (bundle_slope_test cl hzero hpos hadd hiso hquot E (fun _ _ _ => le_trans)).trans hle⟩
