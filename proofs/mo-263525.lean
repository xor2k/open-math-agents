import OMAStatements.S_mo_263525

namespace OMA.S_mo_263525_Proof

open OMA.S_mo_263525

private lemma ab_add_neg_left (A : AbGroup) (a : A.carrier) :
    A.add (A.neg a) a = A.zero := by
  rw [A.add_comm, A.add_neg]

private lemma ab_eq_neg_of_add_eq_zero (A : AbGroup) (u v : A.carrier)
    (h : A.add u v = A.zero) : v = A.neg u := by
  calc
    v = A.add A.zero v := (A.zero_add v).symm
    _ = A.add (A.add (A.neg u) u) v := by rw [ab_add_neg_left]
    _ = A.add (A.neg u) (A.add u v) := A.add_assoc _ _ _
    _ = A.add (A.neg u) A.zero := by rw [h]
    _ = A.neg u := A.add_zero _

private lemma ab_eq_of_add_neg_eq_zero (A : AbGroup) (a b : A.carrier)
    (h : A.add a (A.neg b) = A.zero) : a = b := by
  calc
    a = A.add a A.zero := (A.add_zero a).symm
    _ = A.add a (A.add (A.neg b) b) := by rw [ab_add_neg_left]
    _ = A.add (A.add a (A.neg b)) b := (A.add_assoc _ _ _).symm
    _ = A.add A.zero b := by rw [h]
    _ = b := A.zero_add b

private lemma ab_map_zero {A B : AbGroup} (f : AbHom A B) :
    f.toFun A.zero = B.zero := by
  have h1 : f.toFun A.zero = B.add (f.toFun A.zero) (f.toFun A.zero) := by
    calc
      f.toFun A.zero = f.toFun (A.add A.zero A.zero) := by rw [A.add_zero]
      _ = B.add (f.toFun A.zero) (f.toFun A.zero) := f.map_add _ _
  calc
    f.toFun A.zero = B.add (f.toFun A.zero) B.zero := (B.add_zero _).symm
    _ = B.add (f.toFun A.zero) (B.add (f.toFun A.zero) (B.neg (f.toFun A.zero))) := by
        rw [B.add_neg]
    _ = B.add (B.add (f.toFun A.zero) (f.toFun A.zero)) (B.neg (f.toFun A.zero)) :=
        (B.add_assoc _ _ _).symm
    _ = B.add (f.toFun A.zero) (B.neg (f.toFun A.zero)) := by rw [← h1]
    _ = B.zero := B.add_neg _

private lemma ab_map_neg {A B : AbGroup} (f : AbHom A B) (a : A.carrier) :
    f.toFun (A.neg a) = B.neg (f.toFun a) := by
  apply ab_eq_neg_of_add_eq_zero
  calc
    B.add (f.toFun a) (f.toFun (A.neg a)) = f.toFun (A.add a (A.neg a)) := (f.map_add _ _).symm
    _ = f.toFun A.zero := by rw [A.add_neg]
    _ = B.zero := ab_map_zero f

private lemma blowup_part1 (CHZ CHE CHX CHXt : AbGroup)
    (D : BlowupZeroCycleData CHZ CHE CHX CHXt) :
    (∀ x, D.piPush.toFun (D.piPull.toFun x) = x) ∧
    (∀ y, D.piPull.toFun (D.piPush.toFun y) = y) ∧
    (∀ x1 x2, D.piPull.toFun x1 = D.piPull.toFun x2 → x1 = x2) ∧
    (∀ y, ∃ x, D.piPull.toFun x = y) := by
  have h_left : ∀ x, D.piPush.toFun (D.piPull.toFun x) = x := D.piPush_piPull
  have h_right : ∀ y, D.piPull.toFun (D.piPush.toFun y) = y := by
    intro y
    rcases D.beta_surj y with ⟨e, x, hy⟩
    have hker :
        CHXt.add (D.jPush.toFun (D.phi.toFun (D.gPush.toFun e)))
          (D.piPull.toFun (CHX.neg (D.iPush.toFun (D.gPush.toFun e)))) = CHXt.zero :=
      (D.beta_ker (D.phi.toFun (D.gPush.toFun e))
        (CHX.neg (D.iPush.toFun (D.gPush.toFun e)))).mpr
        ⟨D.gPush.toFun e, rfl, rfl⟩
    rw [D.phi_gPush, ab_map_neg D.piPull] at hker
    have hj : D.jPush.toFun e = D.piPull.toFun (D.iPush.toFun (D.gPush.toFun e)) :=
      ab_eq_of_add_neg_eq_zero CHXt _ _ hker
    have hpush : D.piPush.toFun y = CHX.add (D.iPush.toFun (D.gPush.toFun e)) x := by
      rw [← hy, D.piPush.map_add, D.piPush_jPush, D.piPush_piPull]
    rw [hpush, D.piPull.map_add, ← hj, hy]
  refine ⟨h_left, h_right, ?_, ?_⟩
  · intro x1 x2 h
    calc
      x1 = D.piPush.toFun (D.piPull.toFun x1) := (h_left x1).symm
      _ = D.piPush.toFun (D.piPull.toFun x2) := by rw [h]
      _ = x2 := h_left x2
  · intro y
    exact ⟨D.piPush.toFun y, h_right y⟩

private lemma cone_equiv_normal {P : Type} (v : P) :
    ∀ c : ZeroCycle P, ConeRatEquiv v c [(cycleDeg c, v)]
  | [] => ConeRatEquiv.symm (ConeRatEquiv.zero_term [])
  | (m, p) :: rest => by
      have ih := cone_equiv_normal v rest
      have h1 : ConeRatEquiv v ((m, p) :: rest) ((m, v) :: rest) :=
        ConeRatEquiv.ruling m p rest
      have h2 : ConeRatEquiv v ((m, v) :: rest) ((m, v) :: [(cycleDeg rest, v)]) :=
        ConeRatEquiv.cons_congr (m, v) ih
      have h3 : ConeRatEquiv v ((m, v) :: [(cycleDeg rest, v)])
          [(m + cycleDeg rest, v)] :=
        ConeRatEquiv.merge m (cycleDeg rest) []
      exact ConeRatEquiv.trans h1 (ConeRatEquiv.trans h2 h3)

private lemma cycleDeg_of_cone_equiv {P : Type} (v : P) {c1 c2 : ZeroCycle P}
    (h : ConeRatEquiv v c1 c2) : cycleDeg c1 = cycleDeg c2 := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | ruling m p rest => rfl
  | merge m1 m2 rest =>
      change m1 + (m2 + cycleDeg rest) = m1 + m2 + cycleDeg rest
      omega
  | cons_congr term _ ih =>
      rcases term with ⟨m, p⟩
      change m + cycleDeg _ = m + cycleDeg _
      rw [ih]
  | zero_term rest =>
      change 0 + cycleDeg rest = cycleDeg rest
      omega

private lemma planeCurveGenus_ge_one {d : Nat} (hd : 3 ≤ d) :
    1 ≤ planeCurveGenus d := by
  unfold planeCurveGenus
  have h1 : 2 ≤ d - 1 := by omega
  have h2 : 1 ≤ d - 2 := by omega
  have hmul : 2 ≤ (d - 1) * (d - 2) := by
    calc
      2 = 2 * 1 := rfl
      _ ≤ (d - 1) * (d - 2) := Nat.mul_le_mul h1 h2
  omega

private lemma planeCurveGenus_eq_zero_iff {d : Nat} (hd : 1 ≤ d) :
    planeCurveGenus d = 0 ↔ d = 1 ∨ d = 2 := by
  constructor
  · intro h
    by_cases h3 : 3 ≤ d
    · have hge := planeCurveGenus_ge_one h3
      omega
    · omega
  · rintro (rfl | rfl) <;> rfl

end OMA.S_mo_263525_Proof

theorem OMA.solution : type_of% @OMA.S_mo_263525.main := by
  open OMA.S_mo_263525 in
  open OMA.S_mo_263525_Proof in
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact blowup_part1
  · refine ⟨?_, ?_⟩
    · intro r i _ hi1 _
      omega
    · intro r k _ hk
      omega
  · intro P v
    refine ⟨cone_equiv_normal v, ?_⟩
    intro c1 c2
    constructor
    · exact cycleDeg_of_cone_equiv v
    · intro hdeg
      have h1 := cone_equiv_normal v c1
      have h2 := cone_equiv_normal v c2
      rw [hdeg] at h1
      exact ConeRatEquiv.trans h1 (ConeRatEquiv.symm h2)
  · exact ⟨fun _ hd => planeCurveGenus_eq_zero_iff hd, fun _ hd => planeCurveGenus_ge_one hd⟩
  · refine ⟨?_, ?_⟩
    · intro d hd
      have hg : 1 ≤ planeCurveGenus d := planeCurveGenus_ge_one hd
      have hpos : 0 < 2 * planeCurveGenus d := by omega
      let t : Int × (Fin (2 * planeCurveGenus d) → Bool) := (0, fun _ => true)
      have ht_ne : t ≠ pic2TorsionZero (planeCurveGenus d) := by
        intro heq
        have hfun : (fun _ : Fin (2 * planeCurveGenus d) => true) = fun _ => false :=
          congrArg Prod.snd heq
        have hval := congrFun hfun ⟨0, hpos⟩
        simp at hval
      have ht_add :
          pic2TorsionAdd (planeCurveGenus d) t t = pic2TorsionZero (planeCurveGenus d) := by
        ext i
        · simp [t, pic2TorsionAdd, pic2TorsionZero]
        · simp [t, pic2TorsionAdd, pic2TorsionZero]
      refine ⟨?_, ⟨t, ht_ne, rfl, ht_add⟩⟩
      rintro ⟨f, hf_add, hf_inj⟩
      have hf0 : f (pic2TorsionZero (planeCurveGenus d)) = 0 := by
        have h00 :
            pic2TorsionAdd (planeCurveGenus d) (pic2TorsionZero (planeCurveGenus d))
              (pic2TorsionZero (planeCurveGenus d)) =
              pic2TorsionZero (planeCurveGenus d) := by
          ext i <;> simp [pic2TorsionAdd, pic2TorsionZero]
        have h := hf_add (pic2TorsionZero (planeCurveGenus d)) (pic2TorsionZero (planeCurveGenus d))
        rw [h00] at h
        omega
      have hft : f t = 0 := by
        have h := hf_add t t
        rw [ht_add, hf0] at h
        omega
      exact ht_ne (hf_inj t (pic2TorsionZero (planeCurveGenus d)) (hft.trans hf0.symm))
    · intro d hd
      have hg0 : planeCurveGenus d = 0 := (planeCurveGenus_eq_zero_iff (by omega)).mpr hd
      refine ⟨?_, ?_⟩
      · intro x y hxy
        ext i
        · exact hxy
        · have hi : i.val < 0 := by
            have := i.isLt
            omega
          exact False.elim (Nat.not_lt_zero _ hi)
      · intro m
        exact ⟨(m, fun _ => false), rfl⟩
