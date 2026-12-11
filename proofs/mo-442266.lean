import OMAStatements.S_mo_442266

namespace OMA.Mo442266Proof

open OMA.S_mo_442266 Set

private lemma unitBounds {x y : ℝ} (h : x^2 + y^2 = 1) :
    |x| ≤ 1 ∧ |y| ≤ 1 := by
  constructor <;> apply abs_le_of_sq_le_sq _ zero_le_one <;> nlinarith [sq_nonneg x, sq_nonneg y]

private lemma offsetBounds (R : ℝ) (p : C) (u v : ℝ)
    (h : sqLen (off R p u v) ≤ 1) :
    |u*p.1.1 - 20*Real.cos (R*p.1.1)*v| ≤ 1 ∧ |v| ≤ 1 ∧ |u| ≤ 22 := by
  let x := u*p.1.1 - 20*Real.cos (R*p.1.1)*v
  let y := u*p.1.2
  change x^2 + y^2 + v^2 ≤ 1 at h
  have hx : |x| ≤ 1 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg y, sq_nonneg v]) zero_le_one
  have hy : |y| ≤ 1 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg x, sq_nonneg v]) zero_le_one
  have hv : |v| ≤ 1 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg x, sq_nonneg y]) zero_le_one
  obtain ⟨hp, hq⟩ := unitBounds p.2
  have hc : |Real.cos (R*p.1.1)| ≤ 1 := abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  refine ⟨hx, hv, ?_⟩
  have he : u = (x*p.1.1 + y*p.1.2) + (20*Real.cos (R*p.1.1)*v)*p.1.1 := by
    dsimp [x, y]
    linear_combination -u * p.2
  have h₁ : |x*p.1.1| ≤ 1 := by
    rw [abs_mul]
    simpa using mul_le_mul hx hp (abs_nonneg _) zero_le_one
  have h₂ : |y*p.1.2| ≤ 1 := by
    rw [abs_mul]
    simpa using mul_le_mul hy hq (abs_nonneg _) zero_le_one
  have h₃ : |(20*Real.cos (R*p.1.1)*v)*p.1.1| ≤ 20 := by
    simp only [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 20)]
    calc
      20 * |Real.cos (R*p.1.1)| * |v| * |p.1.1| ≤ 20 * 1 * 1 * 1 := by gcongr
      _ = 20 := by norm_num
  rw [he]
  linarith [abs_add_le (x*p.1.1 + y*p.1.2) ((20*Real.cos (R*p.1.1)*v)*p.1.1),
    abs_add_le (x*p.1.1) (y*p.1.2)]

private lemma sinSecant (a b : ℝ) : ∃ c : ℝ,
    Real.sin b - Real.sin a = Real.cos c * (b-a) ∧
    |a-c| ≤ |b-a| ∧ |b-c| ≤ |b-a| := by
  have ordered (s t : ℝ) (hst : s < t) : ∃ c ∈ Ioo s t,
      Real.sin t - Real.sin s = Real.cos c * (t-s) := by
    obtain ⟨c, hc, he⟩ := exists_deriv_eq_slope Real.sin hst
      Real.continuous_sin.continuousOn Real.differentiable_sin.differentiableOn
    rw [Real.deriv_sin, eq_div_iff (sub_ne_zero.mpr hst.ne')] at he
    exact ⟨c, hc, he.symm⟩
  rcases lt_trichotomy a b with hab | rfl | hba
  · obtain ⟨c, ⟨hac, hcb⟩, he⟩ := ordered a b hab
    refine ⟨c, he, ?_, ?_⟩
    · rw [abs_of_neg (sub_neg.mpr hac), abs_of_pos (sub_pos.mpr hab)]
      linarith
    · rw [abs_of_pos (sub_pos.mpr hcb), abs_of_pos (sub_pos.mpr hab)]
      linarith
  · exact ⟨a, by simp, by simp, by simp⟩
  · obtain ⟨c, ⟨hbc, hca⟩, he⟩ := ordered b a hba
    refine ⟨c, by linarith only [he], ?_, ?_⟩
    · rw [abs_of_pos (sub_pos.mpr hca), abs_of_neg (sub_neg.mpr hba)]
      linarith
    · rw [abs_of_neg (sub_neg.mpr hbc), abs_of_neg (sub_neg.mpr hba)]
      linarith

private lemma layerEq (k l : Fin 10) (a b v w x y : ℝ)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hv : |v| ≤ 1) (hw : |w| ≤ 1)
    (hd : 1000*(b-a) = x-y)
    (hz : 1000*(k:ℝ) + 20000*Real.sin a + v =
      1000*(l:ℝ) + 20000*Real.sin b + w) : k = l := by
  have hab : |b-a| ≤ 2/1000 := by
    have hh := congrArg abs hd
    rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1000)] at hh
    linarith [abs_sub x y]
  have hs := (Real.abs_sin_sub_sin_le b a).trans hab
  have hk : |((k:ℝ) - (l:ℝ))| < 1 := by
    apply abs_lt.mpr
    obtain ⟨hs₁, hs₂⟩ := abs_le.mp hs
    obtain ⟨hv₁, hv₂⟩ := abs_le.mp hv
    obtain ⟨hw₁, hw₂⟩ := abs_le.mp hw
    constructor <;> linarith
  have hi : |((k:ℕ):ℤ) - ((l:ℕ):ℤ)| < 1 := by exact_mod_cast hk
  apply Fin.ext
  have hh := abs_lt.mp hi
  omega

private lemma samePoint (R : ℝ) (hR : 1 ≤ R) (p q : C) (u v U V : ℝ)
    (hu : |u| ≤ 22) (hU : |U| ≤ 22) (hv : |v| ≤ 1) (hV : |V| ≤ 1)
    (hx : 1000*(R*p.1.1) + (u*p.1.1 - 20*Real.cos (R*p.1.1)*v) =
      1000*(R*q.1.1) + (U*q.1.1 - 20*Real.cos (R*q.1.1)*V))
    (hy : 1000*(R*p.1.2) + u*p.1.2 = 1000*(R*q.1.2) + U*q.1.2)
    (hz : v - V = 20000*(Real.sin (R*q.1.1) - Real.sin (R*p.1.1))) :
    p = q := by
  let a := R*p.1.1
  let b := R*q.1.1
  let dx := q.1.1 - p.1.1
  let dy := q.1.2 - p.1.2
  let Q := dx^2 + dy^2
  obtain ⟨c, hc, hca, hcb⟩ := sinSecant a b
  let E := (Real.cos a - Real.cos c)*v - (Real.cos b - Real.cos c)*V
  have hd : b-a = R*dx := by dsimp [a, b, dx]; ring
  change v - V = 20000*(Real.sin b - Real.sin a) at hz
  -- Dot the horizontal equality with the chord, using both unit-circle equations.
  have hdot : (2000*R+u+U)*Q = -40*dx*(Real.cos a*v - Real.cos b*V) := by
    change 1000*(R*p.1.1) + (u*p.1.1 - 20*Real.cos a*v) =
      1000*(R*q.1.1) + (U*q.1.1 - 20*Real.cos b*V) at hx
    dsimp only [Q, dx, dy]
    linear_combination
      -2*(q.1.1-p.1.1)*hx - 2*(q.1.2-p.1.2)*hy +
        (U-u)*p.2 + (u-U)*q.2
  -- The secant component contributes a square with the favorable sign.
  have hsplit : Real.cos a*v - Real.cos b*V =
      20000*R*(Real.cos c)^2*dx + E := by
    calc
      _ = Real.cos c*(v-V) + E := by dsimp [E]; ring
      _ = _ := by rw [hz, hc, hd]; ring
  have hE : |E| ≤ 2*(R*|dx|) := by
    have hab : |b-a| = R*|dx| := by
      rw [hd, abs_mul, abs_of_nonneg (by linarith : 0 ≤ R)]
    have ha := (Real.abs_cos_sub_cos_le a c).trans (hab ▸ hca)
    have hb := (Real.abs_cos_sub_cos_le b c).trans (hab ▸ hcb)
    have hRdx : 0 ≤ R*|dx| := by positivity
    have hav := mul_le_mul ha hv (abs_nonneg v) hRdx
    have hbV := mul_le_mul hb hV (abs_nonneg V) hRdx
    dsimp [E]
    linarith only [abs_sub ((Real.cos a - Real.cos c)*v) ((Real.cos b - Real.cos c)*V),
      (show |(Real.cos a - Real.cos c)*v| ≤ R*|dx| * 1 by rwa [abs_mul]),
      (show |(Real.cos b - Real.cos c)*V| ≤ R*|dx| * 1 by rwa [abs_mul])]
  have hdxE : |dx*E| ≤ 2*R*dx^2 := by
    rw [abs_mul]
    calc
      _ ≤ |dx| * (2*(R*|dx|)) := mul_le_mul_of_nonneg_left hE (abs_nonneg dx)
      _ = 2*R*dx^2 := by rw [← sq_abs dx]; ring
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hprod : 0 ≤ 800000*R*(Real.cos c)^2*dx^2 := by positivity
  have hineq : (2000*R+u+U)*Q ≤ 80*R*Q := by
    rw [hsplit] at hdot
    have hdy : 0 ≤ 80*R*dy^2 := by positivity
    have haux := (abs_le.mp hdxE).1
    dsimp only [Q] at *
    linarith only [hdot, hprod, haux, hdy]
  have hcoeff : 0 < 1920*R+u+U := by
    linarith [(abs_le.mp hu).1, (abs_le.mp hU).1]
  have hzero : Q = 0 := by
    by_contra hn
    have hh := mul_pos hcoeff (lt_of_le_of_ne hQ (Ne.symm hn))
    linarith only [hh, hineq]
  have hdx : dx = 0 := by
    have : dx^2 = 0 := by dsimp [Q] at hzero; linarith only [hzero, sq_nonneg dx, sq_nonneg dy]
    simpa using this
  have hdy : dy = 0 := by
    have : dy^2 = 0 := by dsimp [Q] at hzero; linarith only [hzero, sq_nonneg dx, sq_nonneg dy]
    simpa using this
  exact Subtype.ext (Prod.ext (sub_eq_zero.mp hdx).symm (sub_eq_zero.mp hdy).symm)

private lemma placeInjective (R : ℝ) (hR : 1 ≤ R) : Function.Injective (place R) := by
  rintro ⟨⟨k,p,u,v⟩, hp⟩ ⟨⟨l,q,U,V⟩, hq⟩ he
  have hx := congrArg Prod.fst he
  have hy := congrArg (fun z : P => z.2.1) he
  have hz := congrArg (fun z : P => z.2.2) he
  change 1000*(R*p.1.1) + (u*p.1.1-20*Real.cos (R*p.1.1)*v) =
    1000*(R*q.1.1) + (U*q.1.1-20*Real.cos (R*q.1.1)*V) at hx
  change 1000*(R*p.1.2) + u*p.1.2 = 1000*(R*q.1.2) + U*q.1.2 at hy
  change 1000*(k:ℝ)+20000*Real.sin (1000*(R*p.1.1)/1000)+v =
    1000*(l:ℝ)+20000*Real.sin (1000*(R*q.1.1)/1000)+V at hz
  rw [mul_div_cancel_left₀ _ (by norm_num : (1000:ℝ) ≠ 0),
    mul_div_cancel_left₀ _ (by norm_num : (1000:ℝ) ≠ 0)] at hz
  obtain ⟨hpx, hv, hu⟩ := offsetBounds R p u v hp
  obtain ⟨hqx, hV, hU⟩ := offsetBounds R q U V hq
  have hkl := layerEq k l _ _ _ _ _ _ hpx hqx hv hV (by linarith only [hx]) hz
  subst l
  have hpq := samePoint R hR p q u v U V hu hU hv hV hx hy (by linarith only [hz])
  subst q
  have hvV : v = V := by linarith only [hz]
  subst V
  have huU : u = U := by
    have h := p.2
    suffices (u-U)*(p.1.1^2+p.1.2^2) = 0 by rwa [h, mul_one, sub_eq_zero] at this
    linear_combination p.1.1*hx + p.1.2*hy
  subst U
  rfl

private lemma circleCompact : CompactSpace C := by
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_Icc.prod isCompact_Icc : IsCompact
    (Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1)).of_isClosed_subset
  · exact isClosed_eq (by fun_prop) continuous_const
  · intro p hp
    obtain ⟨hx, hy⟩ := unitBounds hp
    exact ⟨abs_le.mp hx, abs_le.mp hy⟩

private lemma tubeCompact (R : ℝ) : CompactSpace (Tube R) := by
  let := circleCompact
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_univ.prod (isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc)) :
    IsCompact ((univ : Set (Fin 10)) ×ˢ (univ : Set C) ×ˢ
      Icc (-22:ℝ) 22 ×ˢ Icc (-1:ℝ) 1)).of_isClosed_subset
  · refine isClosed_le (f := fun x : Fin 10 × C × ℝ × ℝ =>
      sqLen (off R x.2.1 x.2.2.1 x.2.2.2)) (g := fun _ => (1:ℝ)) ?_ continuous_const
    unfold sqLen off
    dsimp
    fun_prop
  · rintro ⟨k,p,u,v⟩ h
    obtain ⟨_, hv, hu⟩ := offsetBounds R p u v h
    exact ⟨mem_univ _, mem_univ _, abs_le.mp hu, abs_le.mp hv⟩

private lemma placeContinuous (R : ℝ) : Continuous (place R) := by
  have hk : Continuous (fun k : Fin 10 => (k:ℝ)) := continuous_of_discreteTopology
  unfold place curve bend flat off
  dsimp only
  fun_prop

private noncomputable def bendHomeomorph : P ≃ₜ P where
  toFun := bend
  invFun x := (x.1, x.2.1, x.2.2 - 20000*Real.sin (x.1/1000))
  left_inv := by
    rintro ⟨x,y,z⟩
    simp [bend]
  right_inv := by
    rintro ⟨x,y,z⟩
    simp [bend]
  continuous_toFun := by unfold bend; fun_prop
  continuous_invFun := by fun_prop

end OMA.Mo442266Proof

open OMA.Mo442266Proof in
theorem OMA.solution : type_of% @OMA.S_mo_442266.main := by
  refine ⟨⟨bendHomeomorph, fun _ => rfl⟩, ?_⟩
  intro R hR
  let := tubeCompact R
  exact (placeContinuous R).isClosedEmbedding (placeInjective R hR)
