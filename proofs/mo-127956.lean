import OMAStatements.S_mo_127956
open OMA.S_mo_127956
open scoped TensorProduct
open UniformSpace
namespace SymOrbit

noncomputable abbrev H := SepHilb
noncomputable abbrev A := H ⊗[ℂ] H
noncomputable abbrev T := Completion A
noncomputable abbrev U := H ≃ₗᵢ[ℂ] H

noncomputable def t (x y : H) : T := ((x ⊗ₜ[ℂ] y : A) : T)

@[simp] lemma ti (a b c d : H) :
    inner ℂ (t a b) (t c d) = inner ℂ a c * inner ℂ b d := by
  simp [t, Completion.inner_coe, TensorProduct.inner_tmul]

@[simp] lemma tn (a b : H) : ‖t a b‖ = ‖a‖ * ‖b‖ := by
  simp [t, TensorProduct.norm_tmul]

lemma tl (a b c : H) : t (a+b) c = t a c + t b c := by
  simp [t, TensorProduct.add_tmul, Completion.coe_add]

lemma tr (a b c : H) : t a (b+c) = t a b + t a c := by
  simp [t, TensorProduct.tmul_add, Completion.coe_add]

lemma tsl (z : ℂ) (a b : H) : t (z • a) b = z • t a b := by
  simp [t, TensorProduct.smul_tmul, TensorProduct.tmul_smul, Completion.coe_smul]

lemma tsr (z : ℂ) (a b : H) : t a (z • b) = z • t a b := by
  simp [t, TensorProduct.tmul_smul, Completion.coe_smul]

lemma closed_t (P : T → Prop) (hc : IsClosed {x | P x})
    (hz : P 0) (ha : ∀ x y, P x → P y → P (x+y)) (ht : ∀ x y, P (t x y))
    (x : T) : P x := by
  refine Completion.induction_on (p := P) x hc ?_
  intro a
  induction a using TensorProduct.induction_on with
  | zero => simpa [Completion.coe_zero] using hz
  | tmul x y => exact ht x y
  | add x y hx hy => rw [Completion.coe_add]; exact ha _ _ hx hy

noncomputable def alg (u : U) : A ≃ₗᵢ[ℂ] A :=
  { TensorProduct.congr u.toLinearEquiv u.toLinearEquiv with
    norm_map' := by
      let f := TensorProduct.congr u.toLinearEquiv u.toLinearEquiv
      change ∀ x : A, ‖f x‖ = ‖x‖
      suffices hh : ∀ x y : A, inner ℂ (f x) (f y) = inner ℂ x y by
        intro x
        rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ) x, hh]
      intro x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => intro z; simp [inner_add_left, hx, hy]
      | tmul a b =>
        intro y
        induction y using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp [inner_add_right, hx, hy]
        | tmul c d => simp [f, TensorProduct.inner_tmul, u.inner_map_map] }

noncomputable def actL (u : U) : T →L[ℂ] T :=
  ContinuousLinearMap.completion (alg u).toLinearIsometry.toContinuousLinearMap

@[simp] lemma act_t (u : U) (x y : H) : actL u (t x y) = t (u x) (u y) := by
  change Completion.map (alg u) (↑(x ⊗ₜ[ℂ] y : A)) = _
  rw [Completion.map_coe (alg u).isometry.uniformContinuous]
  rfl

lemma act_norm (u : U) (x : T) : ‖actL u x‖ = ‖x‖ := by
  refine Completion.induction_on (p := fun y => ‖actL u y‖ = ‖y‖) x
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro a
  change ‖Completion.map (alg u) (a : T)‖ = _
  rw [Completion.map_coe (alg u).isometry.uniformContinuous]
  simp

lemma act_comp (u v : U) (x : T) :
    actL v (actL u x) = actL (u.trans v) x := by
  apply closed_t (fun x => actL v (actL u x) = actL (u.trans v) x)
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · simp
  · intro a b ha hb; simp [ha,hb]
  · intros; simp

lemma act_id (x : T) : actL (LinearIsometryEquiv.refl ℂ H) x = x := by
  apply closed_t (fun x => actL (LinearIsometryEquiv.refl ℂ H) x = x)
  · exact isClosed_eq (by fun_prop) continuous_id
  · simp
  · intro a b ha hb; simp [ha,hb]
  · intros; simp

noncomputable def S : Submodule ℂ T :=
  (Submodule.span ℂ (Set.range fun x : H => t x x)).topologicalClosure

lemma sClosed : IsClosed (S : Set T) := isClosed_closure

noncomputable instance : CompleteSpace S := sClosed.completeSpace_coe

lemma sq_mem (x : H) : t x x ∈ S :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨x,rfl⟩)

lemma act_mem (u : U) {x : T} (hx : x ∈ S) : actL u x ∈ S := by
  apply (Submodule.span ℂ (Set.range fun x : H => t x x)).topologicalClosure_minimal
    (t := S.comap (actL u).toLinearMap) _ (sClosed.preimage (actL u).continuous) hx
  apply Submodule.span_le.mpr
  rintro _ ⟨y,rfl⟩
  change actL u (t y y) ∈ S
  simpa using sq_mem (u y)

noncomputable def sq (x : H) : S := ⟨t x x, sq_mem x⟩

noncomputable def rep (u : U) : S ≃ₗᵢ[ℂ] S where
  toFun x := ⟨actL u x, act_mem u x.property⟩
  invFun x := ⟨actL u.symm x, act_mem u.symm x.property⟩
  left_inv x := Subtype.ext (by simp [act_comp, act_id])
  right_inv x := Subtype.ext (by simp [act_comp, act_id])
  map_add' x y := Subtype.ext (by simp)
  map_smul' c x := Subtype.ext (by simp)
  norm_map' x := act_norm u x

@[simp] lemma rep_sq (u : U) (x : H) : rep u (sq x) = sq (u x) :=
  Subtype.ext (act_t u x x)

end SymOrbit
namespace SymOrbit

noncomputable def e (n : ℕ) : H := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ H) n

lemma eb : Orthonormal ℂ e :=
  (HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ H)).orthonormal

lemma e_coord (x : H) (n : ℕ) : inner ℂ (e n) x = x n :=
  ((HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ H)).repr_apply_apply x n).symm

lemma e_single (n : ℕ) : e n = lp.single 2 n 1 :=
  (HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ H)).repr_self n

noncomputable def lpReindex {α β : Type} (p : α ≃ β) :
    lp (fun _ : α => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : β => ℂ) 2 where
  toFun x := ⟨fun j => x (p.symm j), memℓp_gen
    (p.symm.summable_iff.mpr ((memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).mp x.property))⟩
  invFun x := ⟨fun j => x (p j), memℓp_gen
    (p.summable_iff.mpr ((memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).mp x.property))⟩
  left_inv x := by ext j; simp
  right_inv x := by ext j; simp
  map_add' x y := by ext j; rfl
  map_smul' c x := by ext j; rfl
  norm_map' x := by
    rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ENNReal).toReal),
      lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ENNReal).toReal)]
    congr 1
    exact p.symm.tsum_eq (fun j : α => ‖x j‖ ^ (2 : ENNReal).toReal)

lemma perm_e (p : Equiv.Perm ℕ) (n : ℕ) : lpReindex p (e n) = e (p n) := by
  rw [e_single, e_single]
  apply Subtype.ext
  funext j
  change (lp.single 2 n (1 : ℂ) : H) (p.symm j) = (lp.single 2 (p n) (1 : ℂ) : H) j
  by_cases hj : j = p n
  · subst j; simp
  · rw [lp.single_apply_ne _ _ _ (by intro he; exact hj (by simpa using congrArg p he)), lp.single_apply_ne _ _ _ hj]

def cycle : ℕ → Equiv.Perm ℕ
  | 0 => Equiv.refl _
  | n+1 => (Equiv.swap n (n+1)).trans (cycle n)

lemma cycle_high (n j : ℕ) (h : n < j) : cycle n j = j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change cycle n (Equiv.swap n (n+1) j) = j
    rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), ih (by omega)]

lemma cycle_low (n j : ℕ) (h : j < n) : cycle n j = j+1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    change cycle n (Equiv.swap n (n+1) j) = j+1
    by_cases hj : j = n
    · subst j; rw [Equiv.swap_apply_left, cycle_high _ _ (by omega)]
    · rw [Equiv.swap_apply_of_ne_of_ne hj (by omega), ih (by omega)]

lemma sq_dense : (Submodule.span ℂ (Set.range sq)).topologicalClosure = ⊤ := by
  let W := (Submodule.span ℂ (Set.range sq)).topologicalClosure
  have hc : IsClosed (W : Set S) := isClosed_closure
  have hc' : IsClosed ((W.map S.subtype) : Set T) :=
    sClosed.isClosedEmbedding_subtypeVal.isClosedMap _ hc
  have hm : S ≤ W.map S.subtype := by
    apply Submodule.topologicalClosure_minimal _ _ hc'
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact ⟨sq x, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨x,rfl⟩),rfl⟩
  apply top_unique
  intro x _
  obtain ⟨y,hy,he⟩ := hm x.property
  exact (Subtype.ext he : y = x) ▸ hy

end SymOrbit
namespace SymOrbit

noncomputable def r : ℂ := 1/2

lemma r_ne : r ≠ 0 := by norm_num [r]

lemma geom (f : ℕ → H) (hf : ∀ i, ‖f i‖ = 1) :
    Summable (fun i => r^i • sq (f i)) := by
  apply Summable.of_norm
  have hr : ‖r‖ < 1 := by norm_num [r, norm_div]
  convert summable_geometric_of_lt_one (norm_nonneg r) hr using 1
  funext i
  rw [norm_smul]
  change ‖r^i‖ * ‖t (f i) (f i)‖ = ‖r‖^i
  simp [hf]

noncomputable def V : S := ∑' i, r^i • sq (e i)
noncomputable def Z : S := ∑' i, r^i • sq (e (i+1))

lemma en (i : ℕ) : ‖e i‖ = 1 := eb.norm_eq_one i

lemma orbit_close (ε : ℝ) (hε : 0 < ε) : ∃ u : U, ‖rep u V - Z‖ < ε := by
  have hv := (geom e en).tendsto_sum_tsum_nat
  have hz := (geom (fun i => e (i+1)) (fun _ => en _)).tendsto_sum_tsum_nat
  have hev := (Metric.tendsto_atTop.mp hv) (ε/2) (by linarith)
  have hez := (Metric.tendsto_atTop.mp hz) (ε/2) (by linarith)
  obtain ⟨m,hm⟩ := hev
  obtain ⟨n,hn⟩ := hez
  let k := max m n
  let p := lpReindex (cycle k)
  let a := ∑ i ∈ Finset.range k, r^i • sq (e i)
  let b := ∑ i ∈ Finset.range k, r^i • sq (e (i+1))
  have hak : ‖V-a‖ < ε/2 := by
    rw [norm_sub_rev]
    simpa only [dist_eq_norm, a, V] using hm k (le_max_left _ _)
  have hbk : ‖b-Z‖ < ε/2 := by simpa only [dist_eq_norm, b, Z] using hn k (le_max_right _ _)
  have hp : rep p a = b := by
    dsimp [a,b]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [map_smul, rep_sq, perm_e, cycle_low _ _ (Finset.mem_range.mp hi)]
  refine ⟨p, ?_⟩
  have ht := norm_add_le (rep p V - rep p a) (b - Z)
  rw [← map_sub, (rep p).norm_map] at ht
  have he : rep p (V-a) + (b-Z) = rep p V-Z := by rw [map_sub, hp]; abel
  rw [he] at ht
  linarith

noncomputable def test (x y : H) : S →L[ℂ] ℂ :=
  (innerSL ℂ (t x y)).comp S.subtypeL

@[simp] lemma test_sq (a b x : H) :
    test a b (sq x) = inner ℂ a x * inner ℂ b x := ti _ _ _ _

lemma diag_test (f : ℕ → H) (hf : Orthonormal ℂ f) (a : H) (j : ℕ) :
    test a (f j) (∑' i, r^i • sq (f i)) = r^j * inner ℂ a (f j) := by
  rw [← ((geom f hf.norm_eq_one).hasSum.mapL (test a (f j))).tsum_eq]
  rw [tsum_eq_single j]
  · simp [hf.norm_eq_one]
  · intro i hi
    have hh := hf.inner_eq_zero (Ne.symm hi)
    simp [hh]

lemma z_kill (b : H) : test (e 0) b Z = 0 := by
  rw [Z, ← ((geom (fun i => e (i+1)) (fun _ => en _)).hasSum.mapL (test (e 0) b)).tsum_eq]
  trans ∑' _ : ℕ, (0 : ℂ)
  · apply tsum_congr
    intro i
    have hz : inner ℂ (e 0) (e (i+1)) = 0 := eb.inner_eq_zero (by omega)
    simp [hz]
  · simp

lemma Z_ne : Z ≠ 0 := by
  intro h
  have hs : Orthonormal ℂ (fun i : ℕ => e (i+1)) := eb.comp _ (by intro i j h; change i+1 = j+1 at h; omega)
  have ht := diag_test _ hs (e 1) 0
  change test (e 1) (e 1) Z = _ at ht
  rw [h] at ht
  simpa [inner_self_eq_norm_sq_to_K, en] using ht

lemma no_orbit (c : ℂ) (u : U) : c • rep u V ≠ Z := by
  intro he
  have hc : c ≠ 0 := by
    intro h; exact Z_ne (by simpa [h] using he.symm)
  let f : ℕ → H := fun i => u (e i)
  have hf : Orthonormal ℂ f := (orthonormal_iff_ite.mpr (by
    intro i j
    simp [f, u.inner_map_map, orthonormal_iff_ite.mp eb]))
  have hv : rep u V = ∑' i, r^i • sq (f i) := by
    have hh := (geom e en).hasSum.mapL (rep u).toLinearIsometry.toContinuousLinearMap
    simpa [V, f] using hh.tsum_eq.symm
  have hz (j : ℕ) : inner ℂ (e 0) (f j) = 0 := by
    have hh := congrArg (test (e 0) (f j)) he
    rw [map_smul, z_kill, hv, diag_test f hf] at hh
    change c * (r^j * inner ℂ (e 0) (f j)) = 0 at hh
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hc)).resolve_left (pow_ne_zero _ r_ne)
  have hall (j : ℕ) : u.symm (e 0) j = 0 := by
    rw [← e_coord, ← u.inner_map_map, u.apply_symm_apply]
    exact inner_eq_zero_symm.mp (hz j)
  have hh : u.symm (e 0) = 0 := Subtype.ext (funext hall)
  have ht := congrArg norm hh
  simpa [en] using ht

lemma V_ne : V ≠ 0 := by
  intro h
  have ht := diag_test e eb (e 0) 0
  change test (e 0) (e 0) V = _ at ht
  rw [h] at ht
  simpa [inner_self_eq_norm_sq_to_K, en] using ht

end SymOrbit
namespace SymOrbit

noncomputable def proj (x : H) : H →ₗ[ℂ] H :=
  (innerSL ℂ x).toLinearMap.smulRight x

lemma proj_apply (x y : H) : proj x y = inner ℂ x y • x := rfl

noncomputable def phL (x : H) (z : ℂ) : H →ₗ[ℂ] H :=
  LinearMap.id + (z-1) • proj x

lemma ph_apply (x y : H) (z : ℂ) :
    phL x z y = z • proj x y + (y - proj x y) := by
  change y + (z-1) • proj x y = _
  rw [sub_smul, one_smul]
  abel

lemma ph_inner (x y : H) (hx : ‖x‖ = 1) (z : ℂ) :
    inner ℂ x (phL x z y) = z * inner ℂ x y := by
  rw [ph_apply]
  simp [proj_apply, inner_add_right, inner_sub_right, inner_smul_right,
    inner_self_eq_norm_sq_to_K, hx]

noncomputable def phase (x : H) (hx : ‖x‖ = 1) (z : ℂ) (hz : ‖z‖ = 1) : U where
  toLinearEquiv := LinearEquiv.ofLinear (phL x z) (phL x (star z))
    (by
      apply LinearMap.ext
      intro y
      change phL x z (phL x (star z) y) = y
      have hh : z * star z = 1 := by
        simpa [Complex.normSq_eq_norm_sq, hz] using Complex.mul_conj z
      simp only [phL, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply]
      change y + (star z-1) • proj x y + (z-1) • proj x (phL x (star z) y) = y
      rw [show proj x (phL x (star z) y) = star z • proj x y by
        simp [proj_apply, ph_inner x y hx, mul_smul]]
      rw [smul_smul,add_assoc,← add_smul]
      have hzero : (star z-1) + (z-1)*star z = 0 := by linear_combination hh
      rw [hzero,zero_smul,add_zero])
    (by
      apply LinearMap.ext
      intro y
      change phL x (star z) (phL x z y) = y
      have hh : star z * z = 1 := by
        rw [mul_comm]; simpa [Complex.normSq_eq_norm_sq, hz] using Complex.mul_conj z
      simp only [phL, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply]
      change y + (z-1) • proj x y + (star z-1) • proj x (phL x z y) = y
      rw [show proj x (phL x z y) = z • proj x y by
        simp [proj_apply, ph_inner x y hx, mul_smul]]
      rw [smul_smul,add_assoc,← add_smul]
      have hzero : (z-1) + (star z-1)*z = 0 := by linear_combination hh
      rw [hzero,zero_smul,add_zero])
  norm_map' y := by
    change ‖phL x z y‖ = ‖y‖
    rw [ph_apply]
    have ho : inner ℂ (proj x y) (y-proj x y) = 0 := by
      rw [inner_sub_right]
      apply sub_eq_zero.mpr
      rw [proj_apply, inner_smul_left, inner_smul_left, inner_smul_right,
        inner_self_eq_norm_sq_to_K, hx]
      simp
    have h₁ := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      (z • proj x y) (y-proj x y) (by rw [inner_smul_left, ho, mul_zero])
    have h₂ := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      (proj x y) (y-proj x y) ho
    rw [show proj x y + (y-proj x y) = y by abel] at h₂
    rw [norm_smul, hz, one_mul] at h₁
    nlinarith [norm_nonneg (z • proj x y + (y-proj x y)), norm_nonneg y]

noncomputable def pick (x : H) (hx : ‖x‖ = 1) : S →L[ℂ] S :=
  let L := fun u : U => (rep u).toLinearIsometry.toContinuousLinearMap
  (1/4 : ℂ) • (L (phase x hx 1 (by simp)) + L (phase x hx (-1) (by simp)) -
    L (phase x hx Complex.I Complex.norm_I) - L (phase x hx (-Complex.I) (by simp [Complex.norm_I])))

lemma pick_sq (x y : H) (hx : ‖x‖ = 1) :
    pick x hx (sq y) = test x x (sq y) • sq x := by
  apply Subtype.ext
  change (1/4 : ℂ) •
    (actL (phase x hx 1 _) (t y y) + actL (phase x hx (-1) _) (t y y) -
     actL (phase x hx Complex.I _) (t y y) -
     actL (phase x hx (-Complex.I) _) (t y y)) = _
  simp only [act_t, test_sq, Submodule.coe_smul]
  change _ = (inner ℂ x y * inner ℂ x y) • t x x
  have hp (z : ℂ) (hz : ‖z‖ = 1) :
      phase x hx z hz y = z • proj x y + (y - proj x y) := ph_apply x y z
  simp only [hp, tl, tr, tsl, tsr, smul_add, smul_smul, one_smul, neg_mul,
    mul_neg, neg_neg, Complex.I_mul_I, one_mul, mul_one]
  rw [show t (proj x y) (proj x y) = (inner ℂ x y * inner ℂ x y) • t x x by
    rw [proj_apply, tsl, tsr, smul_smul]]
  module

lemma pick_eq (x : H) (hx : ‖x‖ = 1) (v : S) :
    pick x hx v = test x x v • sq x := by
  let f := (test x x).smulRight (sq x)
  have he : Submodule.span ℂ (Set.range sq) ≤ (pick x hx - f).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y,rfl⟩
    change pick x hx (sq y) - test x x (sq y) • sq x = 0
    rw [pick_sq, sub_self]
  have hh := (Submodule.span ℂ (Set.range sq)).topologicalClosure_minimal he
    (pick x hx - f).isClosed_ker
  rw [sq_dense] at hh
  exact sub_eq_zero.mp (hh (Submodule.mem_top : v ∈ (⊤ : Submodule ℂ S)))

lemma irred (W : Submodule ℂ S) (hc : IsClosed (W : Set S))
    (hw : ∀ (u : U) (x : S), x ∈ W → rep u x ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  classical
  by_cases hh : W = ⊥
  · exact Or.inl hh
  right
  have force (x : H) (v : S) (hv : v ∈ W) (hn : test x x v ≠ 0) : sq x ∈ W := by
    have hnx : x ≠ 0 := by intro h; subst x; simp [test, t, Completion.coe_zero] at hn
    let a : ℂ := (↑‖x‖)⁻¹
    have ha : a ≠ 0 := by simp [a, hnx]
    have hx : ‖a • x‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hnx)
    have hq : sq (a • x) = (a*a) • sq x := Subtype.ext (by
      change t (a • x) (a • x) = (a*a) • t x x
      rw [tsl,tsr,smul_smul])
    have ht : test (a • x) (a • x) v ≠ 0 := by
      change inner ℂ (t (a • x) (a • x)) (v : T) ≠ 0
      rw [tsl,tsr,smul_smul,inner_smul_left]
      exact mul_ne_zero (by simp [ha]) hn
    have hm : pick (a • x) hx v ∈ W :=
      W.smul_mem _ (W.sub_mem (W.sub_mem (W.add_mem (hw _ _ hv) (hw _ _ hv)) (hw _ _ hv)) (hw _ _ hv))
    rw [pick_eq, hq, smul_smul] at hm
    have hmul := mul_ne_zero ht (mul_ne_zero ha ha)
    have hh := W.smul_mem (test (a • x) (a • x) v * (a*a))⁻¹ hm
    rw [smul_smul, inv_mul_cancel₀ hmul, one_smul] at hh
    exact hh
  obtain ⟨v,hv,hv0⟩ : ∃ v ∈ W, v ≠ (0 : S) := by
    by_contra! h
    exact hh (bot_unique fun v hv => by simpa using h v hv)
  obtain ⟨x,hx⟩ : ∃ x : H, test x x v ≠ 0 := by
    by_contra! h
    let f := innerSL ℂ v
    have hk : Submodule.span ℂ (Set.range sq) ≤ f.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x,rfl⟩
      change inner ℂ (v : T) (t x x) = 0
      exact (inner_eq_zero_symm (𝕜 := ℂ)).mp (show inner ℂ (t x x) (v : T) = 0 from h x)
    have ht := Submodule.topologicalClosure_minimal _ hk f.isClosed_ker
    rw [sq_dense] at ht
    have hz : inner ℂ (v : T) (v : T) = 0 := ht (Submodule.mem_top : v ∈ (⊤ : Submodule ℂ S))
    exact hv0 (Subtype.ext ((inner_self_eq_zero (𝕜 := ℂ)).mp hz))
  have hxs := force x v hv hx
  have hx0 : x ≠ 0 := by intro h; subst x; simp [test, t, Completion.coe_zero] at hx
  have hin : ∀ y : H, sq y ∈ W := by
    intro y
    by_cases h : inner ℂ y x = 0
    · by_cases hy : y = 0
      · subst y
        have h0 : sq 0 = 0 := Subtype.ext (by simp [sq,t,Completion.coe_zero])
        rw [h0]; exact W.zero_mem
      have hxy : sq (x+y) ∈ W := by
        apply force _ _ hxs
        rw [test_sq, inner_add_left,h,add_zero]
        exact mul_ne_zero (by simp [inner_self_eq_norm_sq_to_K,hx0])
          (by simp [inner_self_eq_norm_sq_to_K,hx0])
      apply force _ _ hxy
      rw [test_sq, inner_add_right,h,zero_add]
      exact mul_ne_zero (by simp [inner_self_eq_norm_sq_to_K,hy])
        (by simp [inner_self_eq_norm_sq_to_K,hy])
    · exact force _ _ hxs (by rw [test_sq]; exact mul_ne_zero h h)
  apply top_unique
  rw [← sq_dense]
  exact Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr (by rintro _ ⟨x,rfl⟩; exact hin x)) hc

end SymOrbit
namespace SymOrbit

lemma square_cont : Continuous sq := by
  apply Continuous.subtype_mk
  exact (Completion.continuous_coe A).comp
    (TensorProduct.continuous_tmul.comp (continuous_id.prodMk continuous_id))

lemma sq_diff (x y : H) :
    ‖sq x - sq y‖ ≤ ‖x-y‖ * (‖x‖ + ‖y‖) := by
  have ht : t x x - t y y = t (x-y) x + t y (x-y) := by
    have hu := tl (x-y) y x
    have hv := tr y (x-y) y
    rw [sub_add_cancel] at hu hv
    rw [hu,hv]
    abel
  change ‖t x x - t y y‖ ≤ _
  rw [ht]
  calc
    _ ≤ ‖t (x-y) x‖ + ‖t y (x-y)‖ := norm_add_le _ _
    _ = _ := by simp only [tn]; ring

set_option maxHeartbeats 1500000 in
lemma rep_cont (u₀ : U) (v : S) (ε : ℝ) (hε : 0 < ε) :
    ∃ (F : Finset H) (δ : ℝ), 0 < δ ∧
      ∀ u : U, (∀ x ∈ F, ‖u x - u₀ x‖ < δ) → ‖rep u v - rep u₀ v‖ < ε := by
  classical
  let good := fun v : S => ∀ ε : ℝ, 0 < ε →
    ∃ (F : Finset H) (δ : ℝ), 0 < δ ∧
      ∀ u : U, (∀ x ∈ F, ‖u x - u₀ x‖ < δ) → ‖rep u v - rep u₀ v‖ < ε
  have hg (z : S) (hz : z ∈ Submodule.span ℂ (Set.range sq)) : good z := by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨x,rfl⟩ := hz
      intro η hη
      let k := ‖x‖ + ‖x‖ + 1
      have hk : 0 < k := by dsimp [k]; positivity
      refine ⟨{x}, η/k, div_pos hη hk, fun u hu => ?_⟩
      simp only [rep_sq]
      have h := sq_diff (u x) (u₀ x)
      rw [u.norm_map,u₀.norm_map] at h
      have hh := (lt_div_iff₀ hk).mp (hu x (Finset.mem_singleton_self x))
      dsimp [k] at hh
      nlinarith [norm_nonneg (u x-u₀ x)]
    | zero =>
      intro η hη
      exact ⟨∅,1,by norm_num,by simpa using fun (_ : U) => hη⟩
    | add a b _ _ ha hb =>
      intro η hη
      obtain ⟨F,d,hd,hF⟩ := ha (η/2) (by linarith)
      obtain ⟨G,e,he,hG⟩ := hb (η/2) (by linarith)
      refine ⟨F ∪ G,min d e, lt_min hd he,fun u hu => ?_⟩
      have h₁ := hF u (fun x hx => (hu x (Finset.mem_union_left _ hx)).trans_le (min_le_left _ _))
      have h₂ := hG u (fun x hx => (hu x (Finset.mem_union_right _ hx)).trans_le (min_le_right _ _))
      rw [map_add,map_add,show rep u a + rep u b - (rep u₀ a + rep u₀ b) =
        (rep u a-rep u₀ a)+(rep u b-rep u₀ b) by abel]
      exact (norm_add_le _ _).trans_lt (by linarith)
    | smul z a _ ha =>
      intro η hη
      have hp : 0 < ‖z‖+1 := by positivity
      obtain ⟨F,d,hd,hF⟩ := ha (η/(‖z‖+1)) (div_pos hη hp)
      refine ⟨F,d,hd,fun u hu => ?_⟩
      rw [map_smul,map_smul,← smul_sub,norm_smul]
      have ht := (lt_div_iff₀ hp).mp (hF u hu)
      nlinarith [norm_nonneg (rep u a-rep u₀ a)]
  have hv : v ∈ closure (↑(Submodule.span ℂ (Set.range sq)) : Set S) := by
    rw [← Submodule.topologicalClosure_coe, sq_dense]
    trivial
  obtain ⟨a,ha,hd⟩ := Metric.mem_closure_iff.mp hv (ε/3) (by linarith)
  rw [dist_eq_norm] at hd
  obtain ⟨F,d,hp,hF⟩ := hg a ha (ε/3) (by linarith)
  refine ⟨F,d,hp,fun u hu => ?_⟩
  have ht := hF u hu
  have h₁ : ‖rep u v - rep u a‖ = ‖v-a‖ := by rw [← map_sub,(rep u).norm_map]
  have h₂ : ‖rep u₀ a - rep u₀ v‖ = ‖v-a‖ := by
    rw [norm_sub_rev,← map_sub,(rep u₀).norm_map]
  calc
    ‖rep u v - rep u₀ v‖ =
      ‖(rep u v-rep u a) + (rep u a-rep u₀ a) + (rep u₀ a-rep u₀ v)‖ := by congr 1; abel
    _ ≤ (‖rep u v-rep u a‖ + ‖rep u a-rep u₀ a‖) + ‖rep u₀ a-rep u₀ v‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ < ε := by rw [h₁,h₂]; linarith

end SymOrbit
namespace SymOrbit

lemma hSep : TopologicalSpace.SeparableSpace H := by
  let f : (Σ n : ℕ, Fin n → ℂ) → H := fun p => ∑ i : Fin p.1, p.2 i • e i
  have hc : Continuous f := by
    apply continuous_sigma
    intro n
    change Continuous (fun a : Fin n → ℂ => ∑ i : Fin n, a i • e i)
    exact continuous_finset_sum Finset.univ (fun i _ => (continuous_apply (A := fun _ : Fin n => ℂ) i).smul
      (continuous_const (y := e i)))
  apply DenseRange.separableSpace _ hc
  intro x
  have hh := (HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ H)).hasSum_repr x
  have ht := hh.summable.tendsto_sum_tsum_nat
  rw [hh.tsum_eq] at ht
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨n,hn⟩ := Metric.tendsto_atTop.mp ht ε hε
  refine ⟨f ⟨n,fun i => x i⟩, ⟨_,rfl⟩, ?_⟩
  rw [dist_comm]
  convert hn n le_rfl using 1
  congr 1
  change (∑ i : Fin n, x i • e i) = ∑ i ∈ Finset.range n, x i • e i
  exact Fin.sum_univ_eq_sum_range (fun i : ℕ => x i • e i) n

lemma sSep : TopologicalSpace.SeparableSpace S := by
  letI : TopologicalSpace.SeparableSpace H := hSep
  classical
  let f : (Σ n : ℕ, Fin n → ℂ × H) → S :=
    fun p => ∑ i : Fin p.1, (p.2 i).1 • sq (p.2 i).2
  have hc : Continuous f := by
    apply continuous_sigma
    intro n
    change Continuous (fun a : Fin n → ℂ × H => ∑ i : Fin n, (a i).1 • sq (a i).2)
    exact continuous_finset_sum Finset.univ (fun i _ =>
      ((continuous_apply (A := fun _ : Fin n => ℂ × H) i).fst).smul
        (square_cont.comp (continuous_apply (A := fun _ : Fin n => ℂ × H) i).snd))
  apply DenseRange.separableSpace _ hc
  intro x
  have hx : x ∈ closure (↑(Submodule.span ℂ (Set.range sq)) : Set S) := by
    rw [← Submodule.topologicalClosure_coe,sq_dense]
    trivial
  apply closure_mono _ hx
  intro y hy
  change y ∈ Submodule.span ℂ (Set.range sq) at hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨z,rfl⟩ := hy
    exact ⟨⟨1,fun _ => (1,z)⟩,by simp [f]⟩
  | zero => exact ⟨⟨0,fun i => Fin.elim0 i⟩,by simp [f]⟩
  | add x y _ _ hx hy =>
    obtain ⟨⟨m,a⟩,rfl⟩ := hx
    obtain ⟨⟨n,b⟩,rfl⟩ := hy
    exact ⟨⟨m+n,Fin.addCases a b⟩,by simp [f,Fin.sum_univ_add]⟩
  | smul c x _ hx =>
    obtain ⟨⟨n,a⟩,rfl⟩ := hx
    exact ⟨⟨n,fun i => (c*(a i).1,(a i).2)⟩,by simp [f,Finset.smul_sum,mul_smul]⟩

lemma sOn : Orthonormal ℂ (fun n => sq (e n)) := by
  apply orthonormal_iff_ite.mpr
  intro i j
  change inner ℂ (t (e i) (e i)) (t (e j) (e j)) = _
  rw [ti, orthonormal_iff_ite.mp eb]
  split <;> simp

lemma countBasis {ι : Type} (b : HilbertBasis ι ℂ S) : Countable ι := by
  classical
  letI : TopologicalSpace.SeparableSpace S := sSep
  obtain ⟨D,hD,hd⟩ := TopologicalSpace.SeparableSpace.exists_countable_dense (α := S)
  have he (i : ι) : ∃ x : D, dist (b i) (x : S) < (1/2 : ℝ) := by
    obtain ⟨x,hx,he⟩ := hd.exists_dist_lt (b i) (show (0:ℝ) < 1/2 by norm_num)
    exact ⟨⟨x,hx⟩,he⟩
  choose p hp using he
  letI : Countable D := hD.to_subtype
  apply Function.Injective.countable (f := p)
  intro i j hij
  by_contra hn
  have hh := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) (b i) (-b j)
    (by rw [inner_neg_right,b.orthonormal.inner_eq_zero hn,neg_zero])
  rw [← sub_eq_add_neg, norm_neg, b.orthonormal.norm_eq_one, b.orthonormal.norm_eq_one] at hh
  have h₁ := hp i
  have h₂ := hp j
  rw [hij] at h₁
  have ht := dist_triangle_right (b i) (b j) (p j : S)
  rw [dist_eq_norm] at ht
  nlinarith [norm_nonneg (b i-b j)]

noncomputable def transport : S ≃ₗᵢ[ℂ] H := by
  classical
  let ex := exists_hilbertBasis ℂ S
  let D := Classical.choose ex
  let b := Classical.choose (Classical.choose_spec ex)
  letI : Countable D := countBasis b
  letI : Infinite D := by
    by_contra hn
    letI : Finite D := not_infinite_iff_finite.mp hn
    letI : Fintype D := Fintype.ofFinite D
    letI : Module.Finite ℂ S := Module.Finite.of_basis b.toOrthonormalBasis.toBasis
    letI : Finite ℕ := sOn.linearIndependent.finite
    exact not_finite ℕ
  letI : Encodable D := Encodable.ofCountable D
  letI : Denumerable D := Denumerable.ofEncodableOfInfinite D
  exact b.repr.trans (lpReindex (Denumerable.eqv D))

end SymOrbit

open SymOrbit in
theorem OMA.solution : type_of% @OMA.S_mo_127956.main := by
  let π := fun u : U => (transport.symm.trans (rep u)).trans transport
  refine ⟨π,?_,?_,?_,?_,?_⟩
  · apply LinearIsometryEquiv.ext
    intro x
    have hh : rep (LinearIsometryEquiv.refl ℂ H) (transport.symm x) = transport.symm x :=
      Subtype.ext (act_id _)
    change transport (rep (LinearIsometryEquiv.refl ℂ H) (transport.symm x)) = x
    rw [hh,transport.apply_symm_apply]
  · intro u v
    apply LinearIsometryEquiv.ext
    intro x
    change transport (rep (u.trans v) (transport.symm x)) =
      transport (rep v (transport.symm (transport (rep u (transport.symm x)))))
    rw [transport.symm_apply_apply]
    exact congrArg transport (Subtype.ext (act_comp u v _).symm)
  · intro u v ε h
    obtain ⟨F,d,hd,hF⟩ := rep_cont u (transport.symm v) ε h
    refine ⟨F,d,hd,fun z hz => ?_⟩
    change ‖transport (rep z (transport.symm v)) - transport (rep u (transport.symm v))‖ < ε
    rw [← map_sub,transport.norm_map]
    exact hF z hz
  · intro W hW hw
    let K := W.comap transport.toLinearEquiv.toLinearMap
    have hK : IsClosed (K : Set S) := hW.preimage transport.continuous
    have hi (u : U) (x : S) (hx : x ∈ K) : rep u x ∈ K := by
      have hh := hw u (transport x) hx
      change transport (rep u (transport.symm (transport x))) ∈ W at hh
      change transport (rep u x) ∈ W
      simpa using hh
    rcases irred K hK hi with hn | ht
    · left
      apply bot_unique
      intro x hx
      have hh : transport.symm x ∈ K := by
        change transport (transport.symm x) ∈ W
        simpa
      rw [hn,Submodule.mem_bot] at hh
      have hz := congrArg transport hh
      simpa using hz
    · right
      apply top_unique
      intro x _
      have hh : transport.symm x ∈ K := by rw [ht]; trivial
      change transport (transport.symm x) ∈ W at hh
      simpa using hh
  · refine ⟨transport V,transport Z,?_,?_,?_,?_⟩
    · exact fun h => V_ne (transport.injective (h.trans (map_zero transport).symm))
    · exact fun h => Z_ne (transport.injective (h.trans (map_zero transport).symm))
    · intro ε hε
      obtain ⟨u,hu⟩ := orbit_close ε hε
      refine ⟨u,?_⟩
      change ‖transport (rep u (transport.symm (transport V))) - transport Z‖ < ε
      rwa [transport.symm_apply_apply,← map_sub,transport.norm_map]
    · intro c u he
      apply no_orbit c u
      apply transport.injective
      rw [map_smul]
      change c • transport (rep u (transport.symm (transport V))) = transport Z at he
      simpa using he
