import OMAStatements.S_mo_97284
open OMA.S_mo_97284
open OnePoint Complex Matrix

namespace Mo97284

abbrev P := OnePoint ℂ
abbrev G := GL (Fin 2) ℂ
abbrev M := Matrix (Fin 2) (Fin 2) ℂ

noncomputable def act (g : G) : P → P := fun x => g • x

lemma action_proj (g : G) (x : P) :
    equivProjectivization ℂ (g • x) = g • equivProjectivization ℂ x := by
  change (equivProjectivization ℂ) ((equivProjectivization ℂ).symm _) = _
  exact Equiv.apply_symm_apply _ _

lemma act_inf (g : G) :
    act g ∞ = if (g : M) 1 0 = 0 then ∞ else ↑((g : M) 0 0 / (g : M) 1 0) := by
  unfold act
  rw [← (equivProjectivization ℂ).symm_apply_apply (g • (∞ : P)),
    action_proj, equivProjectivization_apply_infinity, Projectivization.smul_mk,
    equivProjectivization_symm_apply_mk]
  change (if (((g : M) *ᵥ ![1, 0]) 1) = 0 then ∞ else
    ((↑((((g : M) *ᵥ ![1, 0]) 1)⁻¹ * (((g : M) *ᵥ ![1, 0]) 0))) : P)) = _
  simp [mulVec_fin_two, div_eq_mul_inv, mul_comm]

lemma act_fin (g : G) (z : ℂ) :
    act g ↑z = if (g : M) 1 0 * z + (g : M) 1 1 = 0 then ∞ else
      ↑(((g : M) 0 0 * z + (g : M) 0 1) / ((g : M) 1 0 * z + (g : M) 1 1)) := by
  unfold act
  rw [← (equivProjectivization ℂ).symm_apply_apply (g • (↑z : P)),
    action_proj, equivProjectivization_apply_coe, Projectivization.smul_mk,
    equivProjectivization_symm_apply_mk]
  change (if (((g : M) *ᵥ ![z, 1]) 1) = 0 then ∞ else
    ((↑((((g : M) *ᵥ ![z, 1]) 1)⁻¹ * (((g : M) *ᵥ ![z, 1]) 0))) : P)) = _
  simp [mulVec_fin_two, div_eq_mul_inv, mul_comm]

noncomputable def mat (a b c d : ℂ) (h : a*d-b*c ≠ 0) : G :=
  GeneralLinearGroup.mkOfDetNeZero !![a,b;c,d] (by simpa [det_fin_two] using h)

@[simp] lemma mat_val (a b c d : ℂ) (h : a*d-b*c ≠ 0) :
    (mat a b c d h : M) = !![a,b;c,d] := rfl

lemma entries_eq (A B : M) (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

lemma act_scalar (g k : G) (r : ℂ) (hr : r ≠ 0)
    (h : (g : M) = r • (k : M)) : act g = act k := by
  funext x
  cases x using OnePoint.rec with
  | infty =>
    rw [act_inf, act_inf, h]
    simp only [Matrix.smul_apply, smul_eq_mul, mul_eq_zero, hr, false_or]
    split_ifs with hh
    · rfl
    · congr 1
      field_simp
  | coe z =>
    rw [act_fin, act_fin, h]
    simp only [Matrix.smul_apply, smul_eq_mul]
    simp only [mul_assoc, ← mul_add, mul_eq_zero, hr, false_or]
    split_ifs with hh
    · rfl
    · congr 1
      field_simp

noncomputable def scale (r : ℂ) (hr : r ≠ 0) : G := mat r 0 0 1 (by simpa)
noncomputable def swap : G := mat 0 1 1 0 (by norm_num)
noncomputable def frac (u w : ℂ) (hu : u ≠ 0) (hw : w ≠ 0) : G :=
  mat u (u*w) 1 (-w) (by
    convert mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (by norm_num : (2:ℂ) ≠ 0)) hu) hw using 1
    ring)

@[simp] lemma scale_inf (r : ℂ) (hr : r ≠ 0) : act (scale r hr) ∞ = ∞ := by
  simp [act_inf, scale]

@[simp] lemma scale_fin (r : ℂ) (hr : r ≠ 0) (z : ℂ) :
    act (scale r hr) ↑z = (↑(r*z) : P) := by
  simp [act_fin, scale]

@[simp] lemma swap_inf : act swap ∞ = (↑(0:ℂ) : P) := by
  simp [act_inf, swap]

lemma swap_fin (z : ℂ) :
    act swap ↑z = if z = 0 then ∞ else (↑(1/z) : P) := by
  simp [act_fin, swap]

@[simp] lemma frac_inf (u w : ℂ) (hu : u ≠ 0) (hw : w ≠ 0) :
    act (frac u w hu hw) ∞ = (↑u : P) := by
  simp [act_inf, frac]

lemma frac_fin (u w : ℂ) (hu : u ≠ 0) (hw : w ≠ 0) (z : ℂ) :
    act (frac u w hu hw) ↑z =
      if z = w then ∞ else (↑(u*(z+w)/(z-w)) : P) := by
  simp [act_fin, frac, sub_eq_add_neg, ← mul_add, ← sub_eq_add_neg, sub_eq_zero]

lemma mul_act (g k : G) (x : P) : act (g*k) x = act g (act k x) := mul_smul _ _ _

lemma memU (u : ℂ) : u ∈ U4 ↔ u = 1 ∨ u = -1 ∨ u = I ∨ u = -I := by
  simp [U4]

lemma u_ne (u : ℂ) (h : u ∈ U4) : u ≠ 0 := by
  rcases (memU u).mp h with rfl | rfl | rfl | rfl <;> simp [Complex.I_ne_zero]

lemma i_ne_neg_i : I ≠ -I := by
  intro h
  have hh := congrArg Complex.im h
  norm_num at hh

lemma i_ne_one : I ≠ 1 := by
  intro h
  have hh := congrArg Complex.im h
  norm_num at hh

lemma i_ne_neg_one : I ≠ -1 := by
  intro h
  have hh := congrArg Complex.im h
  norm_num at hh

lemma neg_i_ne_one : -I ≠ 1 := by
  intro h
  have hh := congrArg Complex.im h
  norm_num at hh

lemma neg_i_ne_neg_one : -I ≠ -1 := by simpa using i_ne_one

lemma i_inv : I⁻¹ = -I := by
  apply inv_eq_of_mul_eq_one_left
  simpa [Complex.I_mul_I]

lemma u_inv (u : ℂ) (h : u ∈ U4) : u⁻¹ ∈ U4 := by
  rcases (memU u).mp h with rfl | rfl | rfl | rfl <;> simp [memU, i_inv]

lemma u_mul (u v : ℂ) (hu : u ∈ U4) (hv : v ∈ U4) : u*v ∈ U4 := by
  rcases (memU u).mp hu with rfl | rfl | rfl | rfl <;>
    rcases (memU v).mp hv with rfl | rfl | rfl | rfl <;>
    simp [memU, Complex.I_mul_I]

lemma memX_inf : (∞ : P) ∈ X0 := by simp [X0]

lemma memX_fin (z : ℂ) : (↑z : P) ∈ X0 ↔ z = 0 ∨ z ∈ U4 := by
  simp [X0, U4, OnePoint.coe_injective.eq_iff]

lemma x_finite : X0.Finite := by
  unfold X0
  simp

lemma u_finite : U4.Finite := by
  unfold U4
  simp

lemma u_card : U4.ncard = 4 := by
  classical
  unfold U4
  repeat rw [Set.ncard_insert_of_notMem]
  · simp
  all_goals first | (simp [i_ne_one, i_ne_neg_one, i_ne_neg_i, neg_i_ne_one, neg_i_ne_neg_one, eq_comm] <;> norm_num) | exact Set.toFinite _

lemma x_card : X0.ncard = 6 := by
  classical
  unfold X0
  repeat rw [Set.ncard_insert_of_notMem]
  · simp
  all_goals first | (simp [OnePoint.coe_injective.eq_iff, i_ne_one, i_ne_neg_one, i_ne_neg_i,
    Complex.I_ne_zero, eq_comm] <;> norm_num <;> exact neg_i_ne_one) | exact Set.toFinite _

def Pres (g : G) : Prop := act g '' X0 = X0

lemma pres_maps {g : G} (h : Pres g) {x : P} (hx : x ∈ X0) : act g x ∈ X0 := by
  rw [← h]
  exact ⟨x, hx, rfl⟩

lemma pres_of_maps (g : G) (h : Set.MapsTo (act g) X0 X0) : Pres g := by
  unfold Pres
  exact Set.eq_of_subset_of_ncard_le (Set.image_subset_iff.mpr h)
    (by rw [Set.ncard_image_of_injective _ (show Function.Injective (act g) from (MulAction.bijective g).injective)]) x_finite

lemma pres_mul {g k : G} (hg : Pres g) (hk : Pres k) : Pres (g*k) := by
  apply pres_of_maps
  intro x hx
  rw [mul_act]
  exact pres_maps hg (pres_maps hk hx)

lemma pres_inv {g : G} (hg : Pres g) : Pres g⁻¹ := by
  apply pres_of_maps
  intro x hx
  rw [← hg] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  simpa [act, ← mul_smul] using hy

lemma pres_scale (r : ℂ) (hr : r ∈ U4) : Pres (scale r (u_ne r hr)) := by
  apply pres_of_maps
  intro z hz
  cases z using OnePoint.rec with
  | infty => simpa using memX_inf
  | coe z =>
    rw [scale_fin, memX_fin]
    rcases (memX_fin z).mp hz with rfl | h
    · simp
    · exact Or.inr (u_mul r z hr h)

lemma pres_swap : Pres swap := by
  apply pres_of_maps
  intro z hz
  cases z using OnePoint.rec with
  | infty => simp [memX_fin]
  | coe z =>
    rw [swap_fin]
    rcases (memX_fin z).mp hz with rfl | h
    · simpa using memX_inf
    · rw [if_neg (u_ne z h), memX_fin, one_div]
      exact Or.inr (u_inv z h)

lemma pres_T : Pres (frac 1 1 one_ne_zero one_ne_zero) := by
  apply pres_of_maps
  intro z hz
  cases z using OnePoint.rec with
  | infty => simp [memX_fin, memU]
  | coe z =>
    rw [frac_fin]
    rcases (memX_fin z).mp hz with rfl | h
    · norm_num [memX_fin, memU]
    rcases (memU z).mp h with rfl | rfl | rfl | rfl
    · simpa using memX_inf
    · norm_num [memX_fin]
    · have hh : (I+1)/(I-1) = -I := by
        apply (div_eq_iff (sub_ne_zero.mpr i_ne_one)).2
        linear_combination Complex.I_mul_I
      simp [i_ne_one, hh, memX_fin, memU]
    · have hn : -I ≠ 1 := by simpa [neg_eq_iff_eq_neg] using i_ne_neg_one
      have hh : (-I+1)/(-I-1) = I := by
        apply (div_eq_iff (sub_ne_zero.mpr hn)).2
        linear_combination Complex.I_mul_I
      simp [hn, hh, memX_fin, memU]

end Mo97284

namespace Mo97284

noncomputable def F : Finset ℂ := by
  classical
  exact {0, 1, -1, I, -I}

lemma memF (z : ℂ) : z ∈ F ↔ (↑z : P) ∈ X0 := by
  classical
  simp [F, memX_fin, memU]

lemma sumF : ∑ z ∈ F, z = 0 := by
  classical
  have h0 : (0 : ℂ) ∉ ({1, -1, I, -I} : Finset ℂ) := by
    simp [Ne.symm Complex.I_ne_zero]
  have h1 : (1 : ℂ) ∉ ({-1, I, -I} : Finset ℂ) := by
    simp [Ne.symm i_ne_one, Ne.symm neg_i_ne_one]
    norm_num
  have h2 : (-1 : ℂ) ∉ ({I, -I} : Finset ℂ) := by
    simp [Ne.symm i_ne_neg_one, Ne.symm neg_i_ne_neg_one]
  have h3 : I ∉ ({-I} : Finset ℂ) := by simpa using i_ne_neg_i
  simp only [F, Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_insert h2,
    Finset.sum_insert h3, Finset.sum_singleton]
  ring

lemma F_nonempty : F.Nonempty := by
  classical
  exact ⟨0, by simp [F]⟩

lemma affine (g : G) (hg : act g ∞ = ∞) :
    (g : M) 1 0 = 0 ∧ (g : M) 0 0 ≠ 0 ∧ (g : M) 1 1 ≠ 0 := by
  have hz : (g : M) 1 0 = 0 := by
    simpa [act_inf, apply_ite] using hg
  have hd := GeneralLinearGroup.det_ne_zero g
  rw [det_fin_two, hz, mul_zero, sub_zero, mul_ne_zero_iff] at hd
  exact ⟨hz, hd⟩

lemma affine_fin (g : G) (hg : act g ∞ = ∞) (z : ℂ) :
    act g ↑z = (↑(((g : M) 0 0 / (g : M) 1 1)*z + (g : M) 0 1 / (g : M) 1 1) : P) := by
  obtain ⟨hc,ha,hd⟩ := affine g hg
  rw [act_fin]
  simp [hc, hd, add_div, mul_div_right_comm]

lemma affine_pres (g : G) (hg : Pres g) (hi : act g ∞ = ∞) :
    ∃ r : ℂ, ∃ hr : r ∈ U4, act g = act (scale r (u_ne r hr)) := by
  classical
  let a := (g : M) 0 0 / (g : M) 1 1
  let b := (g : M) 0 1 / (g : M) 1 1
  have hh (z : ℂ) : act g ↑z = (↑(a*z+b) : P) := affine_fin g hi z
  have hs : ∑ z ∈ F, (a*z+b) = ∑ z ∈ F, z := by
    refine Finset.sum_bij (fun z _ => a*z+b) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro z hz
      rw [memF] at hz ⊢
      simpa only [hh] using pres_maps hg hz
    · intro z hz w hw h
      exact OnePoint.coe_injective ((MulAction.bijective g).injective
        (show act g ↑z = act g ↑w by rw [hh, hh, h]))
    · intro w hw
      have hw' := (memF w).mp hw
      rw [← hg] at hw'
      obtain ⟨z,hz,hzw⟩ := hw'
      cases z using OnePoint.rec with
      | infty => rw [hi] at hzw; exact (OnePoint.infty_ne_coe _ hzw).elim
      | coe z => exact ⟨z, (memF z).mpr hz, OnePoint.coe_injective ((hh z).symm.trans hzw)⟩
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sumF] at hs
  simp only [mul_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_eq_zero] at hs
  have hb : b = 0 := hs.resolve_left (by exact_mod_cast F_nonempty.card_pos.ne')
  have ha : a ≠ 0 := div_ne_zero (affine g hi).2.1 (affine g hi).2.2
  have h1 : (↑(1:ℂ) : P) ∈ X0 := by simp [memX_fin, memU]
  have hm := pres_maps hg h1
  rw [hh, mul_one, hb, add_zero, memX_fin] at hm
  obtain hr := hm.resolve_left ha
  refine ⟨a, hr, ?_⟩
  funext z
  cases z using OnePoint.rec with
  | infty => simpa using hi
  | coe z => simp [hh, hb]

lemma mat_mul (g k : G) (i j : Fin 2) :
    ((g*k : G) : M) i j =
      (g : M) i 0 * (k : M) 0 j + (g : M) i 1 * (k : M) 1 j := by
  rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]

lemma scale_comp (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    scale a ha * scale b hb = scale (a*b) (mul_ne_zero ha hb) := by
  apply Units.ext
  apply entries_eq <;> simp [mat_mul, scale]

lemma frac_comp (u w r : ℂ) (hu : u ≠ 0) (hw : w ≠ 0) (hr : r ≠ 0) :
    act (frac u w hu hw * scale r hr) =
      act (frac u (w/r) hu (div_ne_zero hw hr)) := by
  apply act_scalar _ _ r hr
  apply entries_eq <;>
    simp [mat_mul, frac, scale, Matrix.smul_apply, smul_eq_mul] <;> field_simp <;> ring

lemma swap_comp (r : ℂ) (hr : r ≠ 0) :
    act (swap * scale r hr) = act (mat 0 r⁻¹ 1 0 (by simpa using inv_ne_zero hr)) := by
  apply act_scalar _ _ r hr
  apply entries_eq <;> simp [mat_mul, swap, scale, Matrix.smul_apply, smul_eq_mul, hr]

lemma frac_one_pres (u : ℂ) (hu : u ∈ U4) : Pres (frac u 1 (u_ne u hu) one_ne_zero) := by
  have he : scale u (u_ne u hu) * frac 1 1 one_ne_zero one_ne_zero =
      frac u 1 (u_ne u hu) one_ne_zero := by
    apply Units.ext
    apply entries_eq <;> simp [mat_mul, scale, frac]
  rw [← he]
  exact pres_mul (pres_scale u hu) pres_T

lemma div_one_unit (w : ℂ) (hw : w ∈ U4) : 1/w ∈ U4 := by
  simpa [one_div] using u_inv w hw

noncomputable def rep (x : P) : G := by
  classical
  exact OnePoint.rec (scale 1 one_ne_zero)
    (fun z => if hz : z = 0 then swap else frac z 1 hz one_ne_zero) x

lemma rep_inf : rep (∞ : P) = scale 1 one_ne_zero := rfl

lemma rep_fin (z : ℂ) :
    rep (↑z : P) = if hz : z = 0 then swap else frac z 1 hz one_ne_zero := rfl

lemma rep_act (x : P) : act (rep x) ∞ = x := by
  cases x using OnePoint.rec with
  | infty => simp [rep_inf]
  | coe z =>
    rw [rep_fin]
    split_ifs with h
    · simp [h]
    · simp

lemma rep_pres (x : P) (hx : x ∈ X0) : Pres (rep x) := by
  cases x using OnePoint.rec with
  | infty => exact pres_scale 1 (by simp [memU])
  | coe z =>
    rw [rep_fin]
    rcases (memX_fin z).mp hx with rfl | h
    · simpa using pres_swap
    · simpa [u_ne z h] using frac_one_pres z h

lemma act_inv_left (g : G) (x : P) : act g⁻¹ (act g x) = x := by
  simp [act, ← mul_smul]

lemma act_inv_right (g : G) (x : P) : act g (act g⁻¹ x) = x := by
  simp [act, ← mul_smul]

lemma normal_pres (g : G) (hg : Pres g) :
    ∃ x ∈ X0, ∃ r : ℂ, ∃ hr : r ∈ U4,
      act g = act (rep x * scale r (u_ne r hr)) := by
  let x := act g ∞
  have hx := pres_maps hg memX_inf
  have hp := rep_pres x hx
  have hi : act ((rep x)⁻¹ * g) ∞ = ∞ := by
    rw [mul_act]
    change act (rep x)⁻¹ x = ∞
    nth_rw 2 [← rep_act x]
    exact act_inv_left _ _
  obtain ⟨r, hr, he⟩ := affine_pres _ (pres_mul (pres_inv hp) hg) hi
  refine ⟨x, hx, r, hr, ?_⟩
  funext z
  have h := congrFun he z
  rw [mul_act] at h ⊢
  rw [← h, act_inv_right]

def Stab : Set (P → P) := {f ∈ moebius | f '' X0 = X0}

lemma mem_stab (f : P → P) : f ∈ Stab ↔ ∃ g : G, Pres g ∧ f = act g := by
  constructor
  · rintro ⟨⟨g,rfl⟩,h⟩
    exact ⟨g,h,rfl⟩
  · rintro ⟨g,h,rfl⟩
    exact ⟨⟨g,rfl⟩,h⟩

lemma stab_card : Stab.ncard = 24 := by
  classical
  have h := Set.ncard_congr (s := X0 ×ˢ U4) (t := Stab)
    (fun p hp => act (rep p.1 * scale p.2 (u_ne p.2 hp.2))) ?_ ?_ ?_
  · rw [Set.ncard_prod, x_card, u_card] at h
    exact h.symm
  · intro p hp
    exact (mem_stab _).2 ⟨_, pres_mul (rep_pres _ hp.1) (pres_scale _ hp.2), rfl⟩
  · rintro ⟨x,r⟩ ⟨y,s⟩ ⟨hx,hr⟩ ⟨hy,hs⟩ he
    have e := congrFun he ∞
    simp only [mul_act, scale_inf, rep_act] at e
    subst y
    have f := congrFun he (↑(1:ℂ) : P)
    simp only [mul_act, scale_fin, mul_one] at f
    exact Prod.ext rfl (OnePoint.coe_injective ((MulAction.bijective (rep x)).injective f))
  · intro f hf
    obtain ⟨g,hg,rfl⟩ := (mem_stab f).mp hf
    obtain ⟨x,hx,r,hr,he⟩ := normal_pres g hg
    exact ⟨(x,r), ⟨hx,hr⟩, he.symm⟩

lemma stab_eq :
    Stab = {f | ∃ g : G, (g : M) ∈ octahedral ∧ f = act g} := by
  ext f
  constructor
  · intro hf
    obtain ⟨g,hg,rfl⟩ := (mem_stab f).1 hf
    obtain ⟨x,hx,r,hr,he⟩ := normal_pres g hg
    cases x using OnePoint.rec with
    | infty =>
      rw [rep_inf, scale_comp] at he
      have he' : act g = act (scale r (u_ne r hr)) := by simpa only [one_mul] using he
      exact ⟨_, ⟨r,hr,1,by simp [memU],Or.inl rfl⟩, he'⟩
    | coe z =>
      rw [rep_fin] at he
      rcases (memX_fin z).mp hx with rfl | hz
      · rw [dif_pos rfl, swap_comp] at he
        exact ⟨_, ⟨r⁻¹,u_inv _ hr,1,by simp [memU],Or.inr (Or.inl rfl)⟩, he⟩
      · rw [dif_neg (u_ne z hz), frac_comp] at he
        exact ⟨_, ⟨z,hz,1/r,div_one_unit _ hr,Or.inr (Or.inr rfl)⟩, he⟩
  · rintro ⟨g, ⟨u,hu,w,hw,h⟩, rfl⟩
    rcases h with h | h | h
    · have he : g = scale u (u_ne u hu) := Units.ext h
      subst g
      exact (mem_stab _).2 ⟨_,pres_scale _ hu,rfl⟩
    · let r := u⁻¹
      have hr : r ∈ U4 := u_inv _ hu
      have he := swap_comp r (u_ne _ hr)
      have hh : (mat 0 r⁻¹ 1 0 (by simpa using inv_ne_zero (u_ne _ hr)) : M) = (g : M) := by
        simpa [r] using h.symm
      rw [show mat 0 r⁻¹ 1 0 (by simpa using inv_ne_zero (u_ne _ hr)) = g from Units.ext hh] at he
      exact (mem_stab _).2 ⟨_, pres_mul pres_swap (pres_scale _ hr), he.symm⟩
    · let r := w⁻¹
      have hr : r ∈ U4 := u_inv _ hw
      have he := frac_comp u 1 r (u_ne _ hu) one_ne_zero (u_ne _ hr)
      have hh : (frac u (1/r) (u_ne _ hu) (div_ne_zero one_ne_zero (u_ne _ hr)) : M) = (g : M) := by
        simpa [frac, r, one_div] using h.symm
      rw [show frac u (1/r) (u_ne _ hu) (div_ne_zero one_ne_zero (u_ne _ hr)) = g from Units.ext hh] at he
      exact (mem_stab _).2 ⟨_, pres_mul (frac_one_pres _ hu) (pres_scale _ hr), he.symm⟩

end Mo97284

namespace Mo97284

lemma normalize (a b c : P) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ g : G, act g a = ∞ ∧ act g b = (↑(0:ℂ) : P) ∧ act g c = (↑(1:ℂ) : P) := by
  classical
  have hex : ∃ h : G, act h a = ∞ := by
    cases a using OnePoint.rec with
    | infty => exact ⟨scale 1 one_ne_zero, scale_inf _ _⟩
    | coe z =>
      refine ⟨mat 0 1 1 (-z) (by norm_num), ?_⟩
      simp [act_fin]
  obtain ⟨h,hh⟩ := hex
  have hinj : Function.Injective (act h) := (MulAction.bijective h).injective
  obtain ⟨y,hy⟩ := OnePoint.ne_infty_iff_exists.mp (fun h' => hab (hinj (hh.trans h'.symm)))
  obtain ⟨z,hz⟩ := OnePoint.ne_infty_iff_exists.mp (fun h' => hac (hinj (hh.trans h'.symm)))
  have hyz : z-y ≠ 0 := by
    intro he
    have e := sub_eq_zero.mp he
    exact hbc (hinj (by rw [← hy, ← hz, e]))
  refine ⟨mat 1 (-y) 0 (z-y) (by simpa) * h, ?_, ?_, ?_⟩
  · simp [mul_act, hh, act_inf]
  · simp [mul_act, ← hy, act_fin, hyz]
  · simp [mul_act, ← hz, act_fin, ← sub_eq_add_neg, hyz]

lemma fix_base (g : G) (hi : act g ∞ = ∞)
    (h0 : act g (↑(0:ℂ) : P) = (↑(0:ℂ) : P))
    (h1 : act g (↑(1:ℂ) : P) = (↑(1:ℂ) : P)) : act g = id := by
  obtain ⟨hc,ha,hd⟩ := affine g hi
  have hb : (g : M) 0 1 = 0 := by
    rw [affine_fin g hi] at h0
    simpa [OnePoint.coe_injective.eq_iff, hd] using h0
  have he : (g : M) 0 0 = (g : M) 1 1 := by
    rw [affine_fin g hi] at h1
    simpa [OnePoint.coe_injective.eq_iff, hb, div_eq_iff hd] using h1
  funext x
  cases x using OnePoint.rec with
  | infty => exact hi
  | coe z => simp [affine_fin g hi, hb, he, hd]

lemma unique_act (g h : G) (a b c : P) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ea : act g a = act h a) (eb : act g b = act h b) (ec : act g c = act h c) :
    act g = act h := by
  obtain ⟨n,ni,n0,n1⟩ := normalize a b c hab hac hbc
  have e (x y : P) (hn : act n x = y) (eh : act g x = act h x) :
      act (n * h⁻¹ * g * n⁻¹) y = y := by
    have hnx : act n⁻¹ y = x := by rw [← hn, act_inv_left]
    simp only [mul_act, hnx, eh, act_inv_left, hn]
  have z := fix_base (n * h⁻¹ * g * n⁻¹) (e _ _ ni ea) (e _ _ n0 eb) (e _ _ n1 ec)
  funext x
  have zz := congrFun z (act n x)
  simp only [mul_act, act_inv_left, id_eq] at zz
  have h' := (MulAction.bijective n).injective zz
  have h'' := congrArg (act h) h'
  simpa only [act_inv_right] using h''

abbrev T := P × P × P

def Dist (t : T) : Prop := t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2

def Trip : Set T := {t | t.1 ∈ X0 ∧ t.2.1 ∈ X0 ∧ t.2.2 ∈ X0 ∧ Dist t}

noncomputable def vert (i : Fin 6) : P :=
  ![∞, (↑(0:ℂ) : P), (↑(1:ℂ) : P), (↑(-1:ℂ) : P), (↑I : P), (↑(-I) : P)] i

lemma vert_mem (i : Fin 6) : vert i ∈ X0 := by
  fin_cases i <;> simp [vert, X0]

lemma vert_inj : Function.Injective vert := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [vert, OnePoint.coe_injective.eq_iff,
    Complex.I_ne_zero, i_ne_one, i_ne_neg_one, i_ne_neg_i, neg_i_ne_one, neg_i_ne_neg_one,
    Ne.symm Complex.I_ne_zero, Ne.symm i_ne_one, Ne.symm i_ne_neg_one, Ne.symm i_ne_neg_i,
    Ne.symm neg_i_ne_one, Ne.symm neg_i_ne_neg_one] <;> norm_num at *

lemma vert_surj (x : P) (hx : x ∈ X0) : ∃ i, vert i = x := by
  simp only [X0, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩
  · exact ⟨4,rfl⟩
  · exact ⟨5,rfl⟩

def IndexTrip : Finset (Fin 6 × Fin 6 × Fin 6) :=
  Finset.univ.filter (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
lemma index_card : IndexTrip.card = 120 := by decide

lemma trip_card : Trip.ncard = 120 := by
  have hc := Set.ncard_congr (s := (↑IndexTrip : Set (Fin 6 × Fin 6 × Fin 6))) (t := Trip)
    (fun p _ => (vert p.1, vert p.2.1, vert p.2.2)) ?_ ?_ ?_
  · simpa [Set.ncard_coe_finset, index_card] using hc.symm
  · intro p hp
    have hh : p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 := by
      simpa [IndexTrip] using hp
    exact ⟨vert_mem _,vert_mem _,vert_mem _,fun e => hh.1 (vert_inj e), fun e => hh.2.1 (vert_inj e), fun e => hh.2.2 (vert_inj e)⟩
  · intro a b ha hb he
    exact Prod.ext (vert_inj (congrArg Prod.fst he))
      (Prod.ext (vert_inj (congrArg (fun x : T => x.2.1) he))
        (vert_inj (congrArg (fun x : T => x.2.2) he)))
  · intro t ht
    obtain ⟨i,hi⟩ := vert_surj t.1 ht.1
    obtain ⟨j,hj⟩ := vert_surj t.2.1 ht.2.1
    obtain ⟨k,hk⟩ := vert_surj t.2.2 ht.2.2.1
    have hd := ht.2.2.2
    refine ⟨(i,j,k), ?_, Prod.ext hi (Prod.ext hj hk)⟩
    simp [IndexTrip, ← hi, ← hj, ← hk, Dist] at hd ⊢
    exact ⟨fun h => hd.1 (congrArg vert h), fun h => hd.2.1 (congrArg vert h),
      fun h => hd.2.2 (congrArg vert h)⟩

noncomputable def norm (t : T) : G := by
  classical
  exact if h : Dist t then (normalize t.1 t.2.1 t.2.2 h.1 h.2.1 h.2.2).choose else 1

lemma norm_spec (t : T) (h : Dist t) :
    act (norm t) t.1 = ∞ ∧ act (norm t) t.2.1 = (↑(0:ℂ) : P) ∧
      act (norm t) t.2.2 = (↑(1:ℂ) : P) := by
  simpa only [norm, dif_pos h] using (normalize t.1 t.2.1 t.2.2 h.1 h.2.1 h.2.2).choose_spec

def TA (f : P → P) (t : T) : T := (f t.1, f t.2.1, f t.2.2)

lemma ta_comp (g h : G) (t : T) : TA (act (g*h)) t = TA (act g) (TA (act h) t) := by
  simp [TA, mul_act]

lemma ta_inv_left (g : G) (t : T) : TA (act g⁻¹) (TA (act g) t) = t := by
  simp [TA, act_inv_left]

lemma ta_inv_right (g : G) (t : T) : TA (act g) (TA (act g⁻¹) t) = t := by
  simp [TA, act_inv_right]

lemma ta_dist {f : P → P} (hf : Function.Injective f) {t : T} (ht : Dist t) :
    Dist (TA f t) := ⟨fun e => ht.1 (hf e), fun e => ht.2.1 (hf e), fun e => ht.2.2 (hf e)⟩

noncomputable def B : T := (∞, (↑(0:ℂ) : P), (↑(1:ℂ) : P))

lemma B_dist : Dist B := by
  simp [Dist,B,OnePoint.coe_injective.eq_iff]

lemma norm_ta (t : T) (ht : Dist t) : TA (act (norm t)) t = B := by
  obtain ⟨h1,h2,h3⟩ := norm_spec t ht
  exact Prod.ext h1 (Prod.ext h2 h3)

lemma ta_unique {g h : G} {t : T} (ht : Dist t)
    (he : TA (act g) t = TA (act h) t) : act g = act h :=
  unique_act g h t.1 t.2.1 t.2.2 ht.1 ht.2.1 ht.2.2
    (congrArg Prod.fst he) (congrArg (fun x : T => x.2.1) he) (congrArg (fun x : T => x.2.2) he)

lemma act_image_mul (g h : G) (s : Set P) :
    act (g*h) '' s = act g '' (act h '' s) := by
  rw [Set.image_image]
  exact congrArg (fun f : P → P => f '' s) (funext (mul_act g h))

lemma act_image_inv (g : G) (s : Set P) : act g⁻¹ '' (act g '' s) = s := by
  rw [Set.image_image]
  simp only [act_inv_left, Set.image_id']

lemma act_image_inv' (g : G) (s : Set P) : act g '' (act g⁻¹ '' s) = s := by
  rw [Set.image_image]
  simp only [act_inv_right, Set.image_id']

end Mo97284

namespace Mo97284

def Through (t : T) : Set (Set P) :=
  {Y ∈ configs | t.1 ∈ Y ∧ t.2.1 ∈ Y ∧ t.2.2 ∈ Y}

noncomputable def Cmap (k : G) (t : T) : Set P := act (k * norm t) '' X0

lemma cmap_ta (k : G) (t : T) (ht : Dist t) :
    TA (act (k * norm t)) t = TA (act k) B := by rw [ta_comp, norm_ta t ht]

lemma cmap_maps (k : G) : Set.MapsTo (Cmap k) Trip (Through (TA (act k) B)) := by
  intro t ht
  have he := cmap_ta k t ht.2.2.2
  change Cmap k t ∈ configs ∧ _
  refine ⟨⟨act (k * norm t), ⟨_,rfl⟩, rfl⟩, ?_⟩
  rw [← he]
  exact ⟨⟨t.1,ht.1,rfl⟩, ⟨t.2.1,ht.2.1,rfl⟩, ⟨t.2.2,ht.2.2.1,rfl⟩⟩

lemma through_witness (y : T) (Y : Set P) (hY : Y ∈ Through y) :
    ∃ g : G, Y = act g '' X0 ∧ TA (act g⁻¹) y ∈ X0 ×ˢ (X0 ×ˢ X0) := by
  obtain ⟨⟨f,⟨g,rfl⟩,h⟩, ha,hb,hc⟩ := hY
  refine ⟨g,h,?_⟩
  rw [h] at ha hb hc
  obtain ⟨a,ha,ea⟩ := ha
  obtain ⟨b,hb,eb⟩ := hb
  obtain ⟨c,hc,ec⟩ := hc
  change act g a = y.1 at ea
  change act g b = y.2.1 at eb
  change act g c = y.2.2 at ec
  change act g⁻¹ y.1 ∈ X0 ∧ act g⁻¹ y.2.1 ∈ X0 ∧ act g⁻¹ y.2.2 ∈ X0
  rw [← ea, ← eb, ← ec, act_inv_left, act_inv_left, act_inv_left]
  exact ⟨ha,hb,hc⟩

lemma cmap_surj (k : G) :
    Through (TA (act k) B) = Cmap k '' Trip := by
  apply Set.Subset.antisymm
  · intro Y hY
    let y := TA (act k) B
    obtain ⟨g,hg,hm⟩ := through_witness y Y hY
    have hy : Dist y := ta_dist (MulAction.bijective k).injective B_dist
    let t := TA (act g⁻¹) y
    have dt : Dist t := ta_dist (MulAction.bijective g⁻¹).injective hy
    refine ⟨t, ⟨hm.1, hm.2.1, hm.2.2, dt⟩, ?_⟩
    have he : act (k * norm t) = act g := ta_unique dt (by
      rw [cmap_ta k t dt]
      exact (ta_inv_right g y).symm)
    change act (k * norm t) '' X0 = Y
    rw [he, hg]
  · exact Set.image_subset_iff.mpr (cmap_maps k)

lemma fiber_card (k : G) (Y : Set P) (hY : Y ∈ Through (TA (act k) B)) :
    {t ∈ Trip | Cmap k t = Y}.ncard = 24 := by
  let y := TA (act k) B
  obtain ⟨g,hg,hm⟩ := through_witness y Y hY
  let u := TA (act g⁻¹) y
  have du : Dist u := ta_dist (MulAction.bijective g⁻¹).injective
    (ta_dist (MulAction.bijective k).injective B_dist)
  have hc := Set.ncard_congr (s := Stab) (t := {t ∈ Trip | Cmap k t = Y})
    (fun f _ => TA f u) ?_ ?_ ?_
  · exact hc.symm.trans stab_card
  · intro f hf
    obtain ⟨h,hh,rfl⟩ := (mem_stab f).mp hf
    let t := TA (act h) u
    have dt : Dist t := ta_dist (MulAction.bijective h).injective du
    refine ⟨⟨pres_maps hh hm.1, pres_maps hh hm.2.1, pres_maps hh hm.2.2, dt⟩, ?_⟩
    have he : act (k * norm t) = act (g * h⁻¹) := ta_unique dt (by
      rw [cmap_ta k t dt, ta_comp]
      change y = TA (act g) (TA (act h⁻¹) (TA (act h) u))
      rw [ta_inv_left]
      exact (ta_inv_right g y).symm)
    change act (k * norm t) '' X0 = Y
    rw [he, act_image_mul, (show act h⁻¹ '' X0 = X0 from pres_inv hh), hg]
  · intro f f' hf hf' he
    obtain ⟨h,hh,rfl⟩ := (mem_stab f).mp hf
    obtain ⟨h',hh',rfl⟩ := (mem_stab f').mp hf'
    exact ta_unique du he
  · intro t ht
    let d := k * norm t
    have hd : act d '' X0 = Y := ht.2
    have he : Pres (d⁻¹ * g) := by
      unfold Pres
      rw [act_image_mul, ← hg, ← hd, act_image_inv]
    refine ⟨act (d⁻¹ * g), (mem_stab _).2 ⟨_,he,rfl⟩, ?_⟩
    change TA (act (d⁻¹ * g)) (TA (act g⁻¹) y) = t
    rw [ta_comp, ta_inv_right]
    change TA (act d⁻¹) (TA (act k) B) = t
    rw [← cmap_ta k t ht.1.2.2.2]
    exact ta_inv_left d t

lemma count_through (k : G) : (Through (TA (act k) B)).ncard = 5 := by
  classical
  have hT : Trip.Finite := Set.finite_of_ncard_ne_zero (by rw [trip_card]; decide)
  have hY : (Through (TA (act k) B)).Finite := by
    rw [cmap_surj]
    exact hT.image _
  have hmaps : Set.MapsTo (Cmap k) (↑hT.toFinset : Set T)
      (↑hY.toFinset : Set (Set P)) := by
    intro x hx
    exact hY.mem_toFinset.mpr (cmap_maps k (hT.mem_toFinset.mp hx))
  have hs := Finset.card_eq_sum_card_fiberwise hmaps
  have hconst (Y : Set P) (hmem : Y ∈ hY.toFinset) :
      (hT.toFinset.filter (fun t => Cmap k t = Y)).card = 24 := by
    have he : (↑(hT.toFinset.filter (fun t => Cmap k t = Y)) : Set T) =
        {t ∈ Trip | Cmap k t = Y} := by
      ext t
      simp [Set.Finite.mem_toFinset]
    rw [← Set.ncard_coe_finset, he]
    exact fiber_card k Y (hY.mem_toFinset.mp hmem)
  rw [Finset.sum_const_nat hconst, ← Set.ncard_eq_toFinset_card _ hT,
    ← Set.ncard_eq_toFinset_card _ hY, trip_card] at hs
  omega

lemma count_all (a b c : P) (ha : a ≠ b) (hb : a ≠ c) (hc : b ≠ c) :
    (Through (a,b,c)).ncard = 5 := by
  obtain ⟨g,h₁,h₂,h₃⟩ := normalize a b c ha hb hc
  have he : TA (act g) (a,b,c) = B := Prod.ext h₁ (Prod.ext h₂ h₃)
  have he' : TA (act g⁻¹) B = (a,b,c) := by rw [← he, ta_inv_left]
  simpa only [he'] using count_through g⁻¹

end Mo97284

open Mo97284

theorem OMA.solution : type_of% @OMA.S_mo_97284.main := by
  exact ⟨stab_eq, stab_card, count_all⟩
