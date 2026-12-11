import OMAStatements.S_mo_220812

namespace OMA.S_mo_220812_sol

open OMA.S_mo_220812

private lemma mul_one (M : AbGrp) (a : M.G) : M.mul a M.one = a := by
  rw [M.mul_comm, M.one_mul]

private lemma inv_mul (M : AbGrp) (a : M.G) : M.mul (M.inv a) a = M.one := by
  rw [M.mul_comm, M.mul_inv]

private lemma inv_unique (M : AbGrp) {a b : M.G} (h : M.mul a b = M.one) :
    M.inv a = b := by
  calc M.inv a
      = M.mul (M.inv a) M.one := (mul_one M (M.inv a)).symm
    _ = M.mul (M.inv a) (M.mul a b) := by rw [h]
    _ = M.mul (M.mul (M.inv a) a) b := (M.mul_assoc _ _ _).symm
    _ = M.mul M.one b := by rw [inv_mul]
    _ = b := M.one_mul b

private lemma inv_inv (M : AbGrp) (a : M.G) : M.inv (M.inv a) = a :=
  inv_unique M (inv_mul M a)

private lemma mul_left_comm (M : AbGrp) (a b c : M.G) :
    M.mul a (M.mul b c) = M.mul b (M.mul a c) := by
  rw [← M.mul_assoc, M.mul_comm a b, M.mul_assoc]

private lemma inv_mul_rev (M : AbGrp) (a b : M.G) :
    M.inv (M.mul a b) = M.mul (M.inv a) (M.inv b) := by
  apply inv_unique M
  calc M.mul (M.mul a b) (M.mul (M.inv a) (M.inv b))
      = M.mul (M.mul a (M.inv a)) (M.mul b (M.inv b)) := by
          rw [M.mul_assoc, mul_left_comm M b (M.inv a) (M.inv b), ← M.mul_assoc]
    _ = M.mul M.one M.one := by rw [M.mul_inv, M.mul_inv]
    _ = M.one := M.one_mul M.one

private lemma div_inv (M : AbGrp) (a b : M.G) :
    M.inv (M.mul a (M.inv b)) = M.mul b (M.inv a) := by
  rw [inv_mul_rev, inv_inv, M.mul_comm]

private lemma div_mul_div (M : AbGrp) (a b c : M.G) :
    M.mul (M.mul a (M.inv b)) (M.mul b (M.inv c)) = M.mul a (M.inv c) := by
  calc M.mul (M.mul a (M.inv b)) (M.mul b (M.inv c))
      = M.mul a (M.mul (M.mul (M.inv b) b) (M.inv c)) := by
          rw [M.mul_assoc, M.mul_assoc]
    _ = M.mul a (M.mul M.one (M.inv c)) := by rw [inv_mul]
    _ = M.mul a (M.inv c) := by rw [M.one_mul]

private lemma eq_of_div_eq_one (M : AbGrp) {a b : M.G}
    (h : M.mul a (M.inv b) = M.one) : a = b := by
  calc a = M.mul a (M.mul (M.inv b) b) := by rw [inv_mul, mul_one]
    _ = M.mul (M.mul a (M.inv b)) b := (M.mul_assoc _ _ _).symm
    _ = M.mul M.one b := by rw [h]
    _ = b := M.one_mul b

private lemma hom_inv (M : AbGrp) (f : M.G → M.G)
    (hmul : ∀ x y, f (M.mul x y) = M.mul (f x) (f y))
    (hone : f M.one = M.one) (x : M.G) :
    f (M.inv x) = M.inv (f x) := by
  apply (inv_unique M _).symm
  rw [← hmul, M.mul_inv, hone]

private lemma F_inv (D : DworkExtData) (x : D.M.G) :
    D.F (D.M.inv x) = D.M.inv (D.F x) :=
  hom_inv D.M D.F D.F_mul D.F_one x

private lemma act_inv (D : DworkExtData) (σ : D.G) (x : D.M.G) :
    D.act σ (D.M.inv x) = D.M.inv (D.act σ x) :=
  hom_inv D.M (D.act σ) (D.act_mul σ) (D.act_one σ) x

private lemma norm_inv (D : DworkExtData) (x : D.M.G) :
    D.norm (D.M.inv x) = D.M.inv (D.norm x) :=
  hom_inv D.M D.norm D.norm_mul D.norm_one x

private lemma val_inv (D : DworkExtData) (x : D.M.G) : D.val (D.M.inv x) = -D.val x := by
  have h := D.val_mul x (D.M.inv x)
  rw [D.M.mul_inv, D.val_one] at h
  omega

private def deltaF (D : DworkExtData) (x : D.M.G) : D.M.G :=
  D.M.mul (D.F x) (D.M.inv x)

private lemma deltaF_mul (D : DworkExtData) (x y : D.M.G) :
    deltaF D (D.M.mul x y) = D.M.mul (deltaF D x) (deltaF D y) := by
  dsimp [deltaF]
  rw [D.F_mul, inv_mul_rev, D.M.mul_assoc, mul_left_comm D.M (D.F y) (D.M.inv x),
    ← D.M.mul_assoc]

private lemma deltaF_inv (D : DworkExtData) (x : D.M.G) :
    deltaF D (D.M.inv x) = D.M.inv (deltaF D x) := by
  dsimp [deltaF]
  rw [F_inv, inv_mul_rev]

private lemma deltaF_act (D : DworkExtData) (σ : D.G) (x : D.M.G) :
    deltaF D (D.act σ x) = D.act σ (deltaF D x) := by
  dsimp [deltaF]
  rw [D.act_mul, act_inv, D.act_comm_F]

private lemma deltaF_norm (D : DworkExtData) (x : D.M.G) :
    deltaF D (D.norm x) = D.norm (deltaF D x) := by
  dsimp [deltaF]
  rw [D.norm_mul, norm_inv, D.norm_comm_F]

private lemma inL_of_deltaF_eq_one (D : DworkExtData) {x : D.M.G}
    (h : deltaF D x = D.M.one) : inL D x :=
  eq_of_div_eq_one D.M h

private lemma part1a (D : DworkExtData) (σ : D.G) (piL y piSigma : D.M.G)
    (hpiL_val : D.val piL = 1) (hy : IsDworkUnit D σ piL y)
    (hpiS_val : D.val piSigma = 1) (hpiS_eq : D.F piSigma = D.act σ piSigma) :
    ModNorm D (D.norm piSigma) (D.norm y) := by
  have hz_val : D.val (D.M.mul piSigma (D.M.inv piL)) = 0 := by
    rw [D.val_mul, val_inv, hpiS_val, hpiL_val]
    omega
  obtain ⟨c, _, hc_eq⟩ := D.frob_unit_surj _ hz_val
  let l := D.M.mul (D.M.mul piSigma (D.M.inv y)) (D.M.mul c (D.M.inv (D.act σ c)))
  refine ⟨l, inL_of_deltaF_eq_one D ?_, ?_⟩
  · dsimp [l]
    rw [deltaF_mul, deltaF_mul, deltaF_mul, deltaF_inv, deltaF_inv, deltaF_act]
    have h1 : deltaF D piSigma = D.M.mul (D.act σ piSigma) (D.M.inv piSigma) := by
      dsimp [deltaF]
      rw [hpiS_eq]
    have h2 : deltaF D y = D.M.mul (D.act σ piL) (D.M.inv piL) := hy.2
    have h3 : deltaF D c = D.M.mul piSigma (D.M.inv piL) := hc_eq
    rw [h1, h2, h3, D.act_mul, act_inv, div_inv, div_inv]
    calc D.M.mul
          (D.M.mul (D.M.mul (D.act σ piSigma) (D.M.inv piSigma))
            (D.M.mul piL (D.M.inv (D.act σ piL))))
          (D.M.mul (D.M.mul piSigma (D.M.inv piL))
            (D.M.mul (D.act σ piL) (D.M.inv (D.act σ piSigma))))
        = D.M.mul
            (D.M.mul (D.M.mul (D.act σ piSigma) (D.M.inv piSigma))
              (D.M.mul piSigma (D.M.inv piL)))
            (D.M.mul (D.M.mul piL (D.M.inv (D.act σ piL)))
              (D.M.mul (D.act σ piL) (D.M.inv (D.act σ piSigma)))) := by
            rw [D.M.mul_assoc, mul_left_comm D.M (D.M.mul piL (D.M.inv (D.act σ piL))),
              ← D.M.mul_assoc]
      _ = D.M.mul (D.M.mul (D.act σ piSigma) (D.M.inv piL))
            (D.M.mul piL (D.M.inv (D.act σ piSigma))) := by
            rw [div_mul_div, div_mul_div]
      _ = D.M.mul (D.act σ piSigma) (D.M.inv (D.act σ piSigma)) := div_mul_div _ _ _ _
      _ = D.M.one := D.M.mul_inv _
  · dsimp [l]
    rw [D.norm_mul, D.norm_mul, D.norm_mul, norm_inv, norm_inv, D.norm_act]
    rw [D.M.mul_inv, mul_one, mul_left_comm, D.M.mul_inv, mul_one]

private lemma part1b (D : DworkExtData) (σ : D.G) (piL y piSigma' : D.M.G)
    (hpiL_val : D.val piL = 1) (hy : IsDworkUnit D σ piL y)
    (hpiS'_val : D.val piSigma' = 1) (hpiS'_eq : D.act σ (D.F piSigma') = piSigma') :
    ModNorm D (D.norm piSigma') (D.M.inv (D.norm y)) := by
  have hu_val : D.val (D.M.mul (D.F piSigma') (D.M.inv piL)) = 0 := by
    rw [D.val_mul, D.F_val, val_inv, hpiS'_val, hpiL_val]
    omega
  obtain ⟨c', _, hc'_eq⟩ := D.frob_unit_surj _ hu_val
  let l' := D.M.mul (D.M.mul piSigma' y) (D.M.mul (D.act σ c') (D.M.inv c'))
  refine ⟨l', inL_of_deltaF_eq_one D ?_, ?_⟩
  · dsimp [l']
    rw [deltaF_mul, deltaF_mul, deltaF_mul, deltaF_inv, deltaF_act]
    have h1 : deltaF D piSigma' = D.M.mul (D.F piSigma') (D.M.inv piSigma') := rfl
    have h2 : deltaF D y = D.M.mul (D.act σ piL) (D.M.inv piL) := hy.2
    have h3 : deltaF D c' = D.M.mul (D.F piSigma') (D.M.inv piL) := hc'_eq
    rw [h1, h2, h3, D.act_mul, act_inv, hpiS'_eq, div_inv]
    calc D.M.mul
          (D.M.mul (D.M.mul (D.F piSigma') (D.M.inv piSigma'))
            (D.M.mul (D.act σ piL) (D.M.inv piL)))
          (D.M.mul (D.M.mul piSigma' (D.M.inv (D.act σ piL)))
            (D.M.mul piL (D.M.inv (D.F piSigma'))))
        = D.M.mul
            (D.M.mul (D.M.mul (D.F piSigma') (D.M.inv piSigma'))
              (D.M.mul piSigma' (D.M.inv (D.act σ piL))))
            (D.M.mul (D.M.mul (D.act σ piL) (D.M.inv piL))
              (D.M.mul piL (D.M.inv (D.F piSigma')))) := by
            rw [D.M.mul_assoc, mul_left_comm D.M (D.M.mul (D.act σ piL) (D.M.inv piL)),
              ← D.M.mul_assoc]
      _ = D.M.mul (D.M.mul (D.F piSigma') (D.M.inv (D.act σ piL)))
            (D.M.mul (D.act σ piL) (D.M.inv (D.F piSigma'))) := by
            rw [div_mul_div, div_mul_div]
      _ = D.M.mul (D.F piSigma') (D.M.inv (D.F piSigma')) := div_mul_div _ _ _ _
      _ = D.M.one := D.M.mul_inv _
  · dsimp [l']
    rw [D.norm_mul, D.norm_mul, D.norm_mul, norm_inv, D.norm_act, D.M.mul_inv, mul_one,
      D.M.mul_comm (D.norm piSigma') (D.norm y), ← D.M.mul_assoc, inv_mul, D.M.one_mul]

private lemma part2_inK (D : DworkExtData) (σ : D.G) (piL y1 : D.M.G)
    (hy1 : IsDworkUnit D σ piL y1) : inK D (D.norm y1) := by
  refine ⟨inL_of_deltaF_eq_one D ?_, fun τ => D.act_norm τ y1⟩
  rw [deltaF_norm]
  have h : deltaF D y1 = D.M.mul (D.act σ piL) (D.M.inv piL) := hy1.2
  rw [h, D.norm_mul, norm_inv, D.norm_act, D.M.mul_inv]

private lemma part2_uniq_y (D : DworkExtData) (σ : D.G) (piL y1 y2 : D.M.G)
    (hy1 : IsDworkUnit D σ piL y1) (hy2 : IsDworkUnit D σ piL y2) :
    ModNorm D (D.norm y1) (D.norm y2) := by
  refine ⟨D.M.mul y1 (D.M.inv y2), inL_of_deltaF_eq_one D ?_, ?_⟩
  · rw [deltaF_mul, deltaF_inv]
    have h1 : deltaF D y1 = D.M.mul (D.act σ piL) (D.M.inv piL) := hy1.2
    have h2 : deltaF D y2 = D.M.mul (D.act σ piL) (D.M.inv piL) := hy2.2
    rw [h1, h2, D.M.mul_inv]
  · rw [D.norm_mul, norm_inv, D.M.mul_comm (D.norm y1), ← D.M.mul_assoc,
      D.M.mul_inv, D.M.one_mul]

private lemma part2_indep_piL (D : DworkExtData) (σ : D.G) (piL y1 piL2 : D.M.G)
    (hpiL_val : D.val piL = 1) (hy1 : IsDworkUnit D σ piL y1)
    (hpiL2_val : D.val piL2 = 1) :
    ∃ y2 : D.M.G, IsDworkUnit D σ piL2 y2 ∧ D.norm y2 = D.norm y1 := by
  have hu_val : D.val (D.M.mul piL2 (D.M.inv piL)) = 0 := by
    rw [D.val_mul, val_inv, hpiL2_val, hpiL_val]
    omega
  obtain ⟨c, hc_val, hc_eq⟩ := D.frob_unit_surj _ hu_val
  let y2 := D.M.mul y1 (D.M.mul (D.act σ c) (D.M.inv c))
  refine ⟨y2, ⟨?_, ?_⟩, ?_⟩
  · dsimp [y2]
    rw [D.val_mul, D.val_mul, val_inv, D.act_val, hy1.1, hc_val]
    omega
  · change deltaF D y2 = D.M.mul (D.act σ piL2) (D.M.inv piL2)
    dsimp [y2]
    rw [deltaF_mul, deltaF_mul, deltaF_inv, deltaF_act]
    have h1 : deltaF D y1 = D.M.mul (D.act σ piL) (D.M.inv piL) := hy1.2
    have h2 : deltaF D c = D.M.mul piL2 (D.M.inv piL) := hc_eq
    rw [h1, h2, D.act_mul, act_inv, div_inv]
    rw [mul_left_comm D.M (D.M.mul (D.act σ piL) (D.M.inv piL)),
      ← D.M.mul_assoc, div_mul_div, div_mul_div]
  · dsimp [y2]
    rw [D.norm_mul, D.norm_mul, norm_inv, D.norm_act, D.M.mul_inv, mul_one]

private lemma part3 (D : DworkExtData) (σ τ : D.G) (piL y1 y2 : D.M.G)
    (hy1 : IsDworkUnit D σ piL y1) (hy2 : IsDworkUnit D τ piL y2) :
    IsDworkUnit D (D.gmul σ τ) piL (D.M.mul (D.act σ y2) y1) ∧
    D.norm (D.M.mul (D.act σ y2) y1) = D.M.mul (D.norm y1) (D.norm y2) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [D.val_mul, D.act_val, hy1.1, hy2.1]
    rfl
  · change deltaF D (D.M.mul (D.act σ y2) y1) =
      D.M.mul (D.act (D.gmul σ τ) piL) (D.M.inv piL)
    rw [deltaF_mul, deltaF_act]
    have h1 : deltaF D y1 = D.M.mul (D.act σ piL) (D.M.inv piL) := hy1.2
    have h2 : deltaF D y2 = D.M.mul (D.act τ piL) (D.M.inv piL) := hy2.2
    rw [h1, h2, D.act_mul, act_inv, ← D.act_comp, div_mul_div]
  · rw [D.norm_mul, D.norm_act, D.M.mul_comm]

private lemma part4 (D : DworkExtData) :
    (∀ a, ModNorm D a a) ∧
    (∀ a b, ModNorm D a b → ModNorm D b a) ∧
    (∀ a b c, ModNorm D a b → ModNorm D b c → ModNorm D a c) ∧
    (∀ a1 b1 a2 b2, ModNorm D a1 b1 → ModNorm D a2 b2 →
      ModNorm D (D.M.mul a1 a2) (D.M.mul b1 b2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a
    exact ⟨D.M.one, D.F_one, by rw [D.norm_one, mul_one]⟩
  · rintro a b ⟨l, hl, hab⟩
    refine ⟨D.M.inv l, ?_, ?_⟩
    · change D.F (D.M.inv l) = D.M.inv l
      rw [F_inv, hl]
    · rw [hab, norm_inv, D.M.mul_assoc, D.M.mul_inv, mul_one]
  · rintro a b c ⟨l1, hl1, hab⟩ ⟨l2, hl2, hbc⟩
    refine ⟨D.M.mul l2 l1, ?_, ?_⟩
    · change D.F (D.M.mul l2 l1) = D.M.mul l2 l1
      rw [D.F_mul, hl1, hl2]
    · rw [hab, hbc, D.norm_mul, D.M.mul_assoc]
  · rintro a1 b1 a2 b2 ⟨l1, hl1, h1⟩ ⟨l2, hl2, h2⟩
    refine ⟨D.M.mul l1 l2, ?_, ?_⟩
    · change D.F (D.M.mul l1 l2) = D.M.mul l1 l2
      rw [D.F_mul, hl1, hl2]
    · rw [h1, h2, D.norm_mul, D.M.mul_assoc, mul_left_comm D.M (D.norm l1) b2, ← D.M.mul_assoc]

end OMA.S_mo_220812_sol

theorem OMA.solution : type_of% @OMA.S_mo_220812.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro D σ piL y _ hpiL_val hy
    exact ⟨fun piSigma hpiS_val hpiS_eq =>
        OMA.S_mo_220812_sol.part1a D σ piL y piSigma hpiL_val hy hpiS_val hpiS_eq,
      fun piSigma' hpiS'_val hpiS'_eq =>
        OMA.S_mo_220812_sol.part1b D σ piL y piSigma' hpiL_val hy hpiS'_val hpiS'_eq⟩
  · intro D σ piL y1 _ hpiL_val hy1
    exact ⟨OMA.S_mo_220812_sol.part2_inK D σ piL y1 hy1,
      fun y2 hy2 => OMA.S_mo_220812_sol.part2_uniq_y D σ piL y1 y2 hy1 hy2,
      fun piL2 _ hpiL2_val =>
        OMA.S_mo_220812_sol.part2_indep_piL D σ piL y1 piL2 hpiL_val hy1 hpiL2_val⟩
  · intro D σ τ piL y1 y2 hy1 hy2
    exact OMA.S_mo_220812_sol.part3 D σ τ piL y1 y2 hy1 hy2
  · exact OMA.S_mo_220812_sol.part4
