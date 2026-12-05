import OMAStatements.S_mo_218385
open OMA.S_mo_218385
open scoped ENNReal InnerProductSpace ComplexOrder Topology
open Filter Set

namespace Gamma218385

universe u

noncomputable abbrev Hil (G : Type u) := lp (fun _ : G => ℂ) 2
noncomputable abbrev Op (G : Type u) := Hil G →L[ℂ] Hil G

set_option maxHeartbeats 1500000 in
noncomputable def reindex {G K : Type u} (e : G ≃ K) : Hil G ≃ₗᵢ[ℂ] Hil K where
  toFun x := ⟨fun k => x (e.symm k), memℓp_gen <|
    e.symm.summable_iff.mpr ((lp.memℓp x).summable (by norm_num))⟩
  invFun x := ⟨fun g => x (e g), memℓp_gen <|
    e.summable_iff.mpr ((lp.memℓp x).summable (by norm_num))⟩
  left_inv x := Subtype.ext (funext fun g => by simp)
  right_inv x := Subtype.ext (funext fun k => by simp)
  map_add' x y := rfl
  map_smul' c x := rfl
  norm_map' x := by
    simp only [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    change (∑' k : K, ‖x (e.symm k)‖ ^ (2 : ℝ≥0∞).toReal) ^ (1 / (2 : ℝ≥0∞).toReal) =
      (∑' g : G, ‖x g‖ ^ (2 : ℝ≥0∞).toReal) ^ (1 / (2 : ℝ≥0∞).toReal)
    exact congrArg (fun t : ℝ => t ^ (1 / (2 : ℝ≥0∞).toReal))
      (e.symm.tsum_eq (fun g => ‖x g‖ ^ (2 : ℝ≥0∞).toReal))

noncomputable def L {G : Type u} [Group G] (g : G) : Op G :=
  (reindex (Equiv.mulLeft g)).toLinearIsometry.toContinuousLinearMap

noncomputable def R {G : Type u} [Group G] (g : G) : Op G :=
  (reindex (Equiv.mulRight g)).toLinearIsometry.toContinuousLinearMap

@[simp] lemma L_apply {G : Type u} [Group G] (g : G) (x : Hil G) (k : G) :
    (L g x) k = x (g⁻¹ * k) := rfl

@[simp] lemma R_apply {G : Type u} [Group G] (g : G) (x : Hil G) (k : G) :
    (R g x) k = x (k * g⁻¹) := rfl

noncomputable def d {G : Type u} (g : G) : Hil G := by
  classical
  exact lp.single 2 g 1

open Classical in
lemma d_apply {G : Type u} (g k : G) :
    (d g) k = if k = g then 1 else 0 := by
  classical
  simp [d, lp.single_apply, Pi.single_apply]

@[simp] lemma L_d {G : Type u} [Group G] (g k : G) : L g (d k) = d (g*k) := by
  classical
  apply Subtype.ext
  funext z
  change (L g (d k)) z = (d (g*k)) z
  rw [L_apply, d_apply, d_apply, inv_mul_eq_iff_eq_mul]

@[simp] lemma R_d {G : Type u} [Group G] (g k : G) : R g (d k) = d (k*g) := by
  classical
  apply Subtype.ext
  funext z
  change (R g (d k)) z = (d (k*g)) z
  rw [R_apply, d_apply, d_apply, mul_inv_eq_iff_eq_mul]

lemma op_ext {G : Type u} {a b : Op G} (h : ∀ g, a (d g) = b (d g)) : a = b := by
  classical
  refine lp.ext_continuousLinearMap (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) ?_
  intro i
  apply ContinuousLinearMap.ext
  intro c
  change a (lp.single 2 i c) = b (lp.single 2 i c)
  have hc : lp.single 2 i c = c • d i := by
    simp [d, ← lp.single_smul]
  rw [hc, map_smul, map_smul, h i]

lemma L_R {G : Type u} [Group G] (g k : G) : L g * R k = R k * L g := by
  ext1 x
  apply Subtype.ext
  funext z
  change (L g (R k x)) z = (R k (L g x)) z
  simp [mul_assoc]

lemma L_mul {G : Type u} [Group G] (g k : G) : L g * L k = L (g*k) := by
  apply op_ext
  intro z
  simp [mul_assoc]

lemma L_one {G : Type u} [Group G] : L (1 : G) = 1 := by
  apply op_ext
  intro z
  simp

lemma star_L {G : Type u} [Group G] (g : G) : star (L g) = L g⁻¹ := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  have he := (reindex (Equiv.mulLeft g)).inner_map_map (L g⁻¹ x) y
  have ha : L g (L g⁻¹ x) = x := by
    change (L g * L g⁻¹) x = x
    rw [L_mul, mul_inv_cancel, L_one]
    rfl
  change ⟪L g (L g⁻¹ x), L g y⟫_ℂ = ⟪L g⁻¹ x, y⟫_ℂ at he
  rw [ha] at he
  exact he.symm

lemma star_R {G : Type u} [Group G] (g : G) : star (R g) = R g⁻¹ := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  have he := (reindex (Equiv.mulRight g)).inner_map_map (R g⁻¹ x) y
  have ha : R g (R g⁻¹ x) = x := by
    apply Subtype.ext
    funext z
    change (R g (R g⁻¹ x)) z = x z
    rw [R_apply, R_apply, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
  change ⟪R g (R g⁻¹ x), R g y⟫_ℂ = ⟪R g⁻¹ x, y⟫_ℂ at he
  rw [ha] at he
  exact he.symm

noncomputable def proj {G : Type u} (s : Set G) : Op G := by
  classical
  let f : Hil G →ₗ[ℂ] Hil G :=
    { toFun := fun x => ⟨s.indicator x, memℓp_gen <|
        ((lp.memℓp x).summable (by norm_num)).of_nonneg_of_le
          (fun i => Real.rpow_nonneg (norm_nonneg _) _)
          (fun i => by by_cases hi : i ∈ s <;> simp [hi])⟩
      map_add' := fun x y => Subtype.ext (funext fun i => by
        change s.indicator (fun j => x j + y j) i = s.indicator x i + s.indicator y i
        by_cases hi : i ∈ s <;> simp [hi])
      map_smul' := fun c x => Subtype.ext (funext fun i => by
        change s.indicator (fun j => c * x j) i = c * s.indicator x i
        by_cases hi : i ∈ s <;> simp [hi]) }
  exact f.mkContinuous 1 (fun x => by
    rw [one_mul]
    apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    intro i
    change ‖s.indicator x i‖ ≤ ‖x i‖
    by_cases hi : i ∈ s <;> simp [hi])

@[simp] lemma proj_apply {G : Type u} (s : Set G) (x : Hil G) (i : G) :
    (proj s x) i = s.indicator x i := rfl

lemma star_proj {G : Type u} (s : Set G) : star (proj s) = proj s := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  congr 1
  funext i
  simp only [proj_apply]
  by_cases hi : i ∈ s <;> simp [hi]

noncomputable def gen {G : Type u} [Group G] (K : Subgroup G) : Set (Op G) :=
  insert (proj (K : Set G)) (range R)

lemma star_gen {G : Type u} [Group G] (K : Subgroup G) {a : Op G}
    (ha : a ∈ gen K) : star a ∈ gen K := by
  rcases ha with ha | ⟨g, rfl⟩
  · change a = proj (K : Set G) at ha
    rw [ha, star_proj]
    exact Or.inl rfl
  · rw [star_R]
    exact Or.inr ⟨_, rfl⟩

noncomputable def model {G : Type u} [Group G] (K : Subgroup G) : VonNeumannAlgebra (Hil G) where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ (gen K)
  centralizer_centralizer' := by
    change Set.centralizer (Set.centralizer (StarSubalgebra.centralizer ℂ (gen K) : Set (Op G))) =
      (StarSubalgebra.centralizer ℂ (gen K) : Set (Op G))
    rw [StarSubalgebra.coe_centralizer, Set.centralizer_centralizer_centralizer]

noncomputable abbrev A {G : Type u} [Group G] (K : Subgroup G) := (model K).toStarSubalgebra

lemma in_model {G : Type u} [Group G] (K : Subgroup G) (a : Op G) :
    a ∈ A K ↔ ∀ b ∈ gen K, b * a = a * b := by
  rw [show A K = StarSubalgebra.centralizer ℂ (gen K) from rfl,
    StarSubalgebra.mem_centralizer_iff]
  exact ⟨fun h b hb => (h b hb).1, fun h b hb => ⟨h b hb, h _ (star_gen K hb)⟩⟩

lemma L_mem {G : Type u} [Group G] {K : Subgroup G} {g : G} (hg : g ∈ K) :
    L g ∈ A K := by
  apply (in_model K _).2
  rintro b (hb | ⟨k, rfl⟩)
  · change b = proj (K : Set G) at hb
    subst b
    ext1 x
    apply Subtype.ext
    funext i
    change (proj (K : Set G) (L g x)) i = (L g (proj (K : Set G) x)) i
    simp only [proj_apply, L_apply]
    have hi : g⁻¹ * i ∈ K ↔ i ∈ K := by
      constructor
      · intro h
        simpa [mul_assoc] using K.mul_mem hg h
      · exact K.mul_mem (K.inv_mem hg)
    by_cases h : i ∈ K <;> simp [Set.indicator, h, hi]
  · exact (L_R g k).symm

noncomputable def U {G : Type u} [Group G] {K : Subgroup G} (g : K) : A K :=
  ⟨L g, L_mem g.property⟩

lemma comm_R {G : Type u} [Group G] {K : Subgroup G} (a : A K) (g : G) :
    R g * (a : Op G) = (a : Op G) * R g :=
  (in_model K _).1 a.property _ (Or.inr ⟨g, rfl⟩)

lemma eval_d {G : Type u} [Group G] {K : Subgroup G} (a : A K) (g : G) :
    (a : Op G) (d g) = R g ((a : Op G) (d 1)) := by
  have h := congrArg (fun T : Op G => T (d 1)) (comm_R a g)
  simpa [ContinuousLinearMap.mul_apply] using h.symm

lemma eval_inj {G : Type u} [Group G] (K : Subgroup G) :
    Function.Injective (fun a : A K => (a : Op G) (d 1)) := by
  intro a b h
  apply Subtype.ext
  apply op_ext
  intro g
  change (a : Op G) (d 1) = (b : Op G) (d 1) at h
  rw [eval_d a g, eval_d b g, h]

lemma eval_support {G : Type u} [Group G] {K : Subgroup G} (a : A K) {g : G}
    (hg : g ∉ K) : ((a : Op G) (d 1)) g = 0 := by
  have h := (in_model K _).1 a.property _ (Or.inl rfl)
  have he : proj (K : Set G) (d 1) = d 1 := by
    classical
    apply Subtype.ext
    funext i
    change (proj (K : Set G) (d 1)) i = (d 1 : Hil G) i
    by_cases hi : i ∈ K
    · simp [hi]
    · have hne : i ≠ (1 : G) := fun h => hi (h ▸ K.one_mem)
      simp [hi, d_apply, hne]
  have hh := congrArg (fun T : Op G => (T (d 1)) g) h
  simpa [ContinuousLinearMap.mul_apply, he, hg] using hh.symm


section
variable {G : Type u} [Group G] {K : Subgroup G}

lemma inner_d (g : G) (x : Hil G) : ⟪d g, x⟫_ℂ = x g := by
  classical
  simp [d, lp.inner_single_left]

noncomputable def tau (K : Subgroup G) : A K →ₗ[ℂ] ℂ where
  toFun a := ⟪d (1 : G), (a : Op G) (d 1)⟫_ℂ
  map_add' a b := by
    change ⟪d (1 : G), ((a : Op G) + (b : Op G)) (d 1)⟫_ℂ = _
    rw [ContinuousLinearMap.add_apply, inner_add_right]
  map_smul' c a := by
    change ⟪d (1 : G), (c • (a : Op G)) (d 1)⟫_ℂ = _
    rw [ContinuousLinearMap.smul_apply, inner_smul_right]
    rfl

lemma tau_apply (a : A K) : tau K a = ((a : Op G) (d 1)) 1 := inner_d _ _

lemma tau_one : tau K 1 = 1 := by
  rw [tau_apply]
  change (d (1 : G)) 1 = 1
  simp [d_apply]

lemma star_eval (a : A K) (g : G) :
    star (((star a : A K) : Op G) (d 1) g) = ((a : Op G) (d 1)) g⁻¹ := by
  have h : ⟪d g, star (a : Op G) (d 1)⟫_ℂ = ⟪(a : Op G) (d g), d 1⟫_ℂ := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  rw [← inner_d g]
  change star ⟪d g, star (a : Op G) (d 1)⟫_ℂ = _
  rw [h, ← inner_conj_symm, inner_d, eval_d a g, R_apply, one_mul]
  exact star_star _

lemma tau_mul (a b : A K) : tau K (a*b) = tau K (b*a) := by
  have he (a b : A K) :
      tau K (a*b) = ∑' g : G, ((a : Op G) (d 1)) g⁻¹ * ((b : Op G) (d 1)) g := by
    change ⟪d (1 : G), (a : Op G) ((b : Op G) (d 1))⟫_ℂ = _
    have h : ⟪d (1 : G), (a : Op G) ((b : Op G) (d 1))⟫_ℂ =
        ⟪(star (a : Op G)) (d 1), (b : Op G) (d 1)⟫_ℂ := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    rw [h, lp.inner_eq_tsum]
    congr 1
    funext g
    simp only [RCLike.inner_apply]
    have hh := star_eval a g
    change (starRingEnd ℂ) (((star (a : Op G)) (d 1)) g) = _ at hh
    rw [hh, mul_comm]
  rw [he, he]
  calc
    _ = ∑' g : G, ((a : Op G) (d 1)) g * ((b : Op G) (d 1)) g⁻¹ := by
      simpa only [Equiv.inv_apply, inv_inv] using
        ((Equiv.inv G).tsum_eq (fun g => ((a : Op G) (d 1)) g⁻¹ * ((b : Op G) (d 1)) g)).symm
    _ = _ := by simp only [mul_comm]

lemma tau_pos (a : A K) (ha : 0 ≤ a) : 0 ≤ (tau K a).re ∧ (tau K a).im = 0 := by
  have hp := (ContinuousLinearMap.nonneg_iff_isPositive (a : Op G)).mp ha
  obtain ⟨hr, hi⟩ := Complex.nonneg_iff.mp (hp.inner_nonneg_right (d 1))
  exact ⟨hr, hi.symm⟩

lemma tau_sq (a : A K) : tau K (star a * a) = (‖(a : Op G) (d 1)‖ ^ 2 : ℝ) := by
  change ⟪d (1 : G), (star (a : Op G)) ((a : Op G) (d 1))⟫_ℂ = _
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    inner_self_eq_norm_sq_to_K]
  norm_cast

lemma tau_faithful (a : A K) (h : tau K (star a * a) = 0) : a = 0 := by
  apply eval_inj K
  rw [tau_sq] at h
  have hr := congrArg Complex.re h
  have hz : (a : Op G) (d 1) = 0 := by
    apply norm_eq_zero.mp
    simp only [Complex.ofReal_re, Complex.zero_re] at hr
    nlinarith [norm_nonneg ((a : Op G) (d 1))]
  exact hz

lemma U_inj : Function.Injective (U (K := K)) := by
  classical
  intro g h e
  have he := congrArg (fun a : A K => ((a : Op G) (d 1)) (g : G)) e
  change (L (g : G) (d 1)) (g : G) = (L (h : G) (d 1)) (g : G) at he
  rw [L_d, L_d, mul_one, mul_one, d_apply, d_apply] at he
  apply Subtype.ext
  by_contra hn
  simp [hn] at he

lemma U_unitary (g : K) : U g ∈ unitary (A K) := by
  constructor <;> apply Subtype.ext <;> change _ = (1 : Op G)
  · change star (L (g : G)) * L (g : G) = 1
    rw [star_L, L_mul, inv_mul_cancel, L_one]
  · change L (g : G) * star (L (g : G)) = 1
    rw [star_L, L_mul, mul_inv_cancel, L_one]

lemma tau_U (g : K) (hg : g ≠ 1) : tau K (U g) = 0 := by
  classical
  rw [tau_apply]
  change (L (g : G) (d 1)) 1 = 0
  have hn : (1 : G) ≠ (g : G) := fun h => hg (Subtype.ext h.symm)
  simp [d_apply, hn]

lemma infinite_dim [Infinite K] : ¬ FiniteDimensional ℂ (A K) := by
  classical
  intro hf
  let f : A K →ₗ[ℂ] Hil G :=
    { toFun := fun a => (a : Op G) (d 1), map_add' := fun _ _ => rfl,
      map_smul' := fun _ _ => rfl }
  have ho : Orthonormal ℂ (fun g : K => d (g : G)) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [inner_d, d_apply]
    by_cases h : i = j
    · simp [h]
    · have h' : (j : G) ≠ (i : G) := fun e => h (Subtype.ext e.symm)
      simp [h, h']
  have hl : LinearIndependent ℂ (fun g : K => f (U g)) := by
    have he (g : K) : f (U g) = d (g : G) := by
      change L (g : G) (d 1) = d (g : G)
      simp
    simpa only [he] using ho.linearIndependent
  letI : Finite K := (hl.of_comp f).finite
  exact Infinite.false (inferInstance : Infinite K)

end

def finPerm (X : Type u) : Subgroup (Equiv.Perm X) where
  carrier := {g | {i | g i ≠ i}.Finite}
  one_mem' := by simp
  mul_mem' {p q} hp hq :=
    (hp.union hq).subset (Equiv.Perm.set_support_mul_subset p q)
  inv_mem' {p} hp := by
    change {i | p.symm i ≠ i}.Finite
    rw [Equiv.Perm.set_support_symm_eq]
    exact hp

abbrev P (X : Type u) := finPerm X

noncomputable def sw {X : Type u} (a b : X) : P X := by
  classical
  refine ⟨Equiv.swap a b, ((finite_singleton a).insert b).subset ?_⟩
  intro i hi
  by_contra hh
  have ha : i ≠ a := fun e => hh (by simp [e])
  have hb : i ≠ b := fun e => hh (by simp [e])
  exact hi (Equiv.swap_apply_of_ne_of_ne ha hb)

lemma sw_apply_left {X : Type u} (a b : X) : (sw a b : Equiv.Perm X) a = b := by
  classical
  exact Equiv.swap_apply_left a b

lemma sw_apply_right {X : Type u} (a b : X) : (sw a b : Equiv.Perm X) b = a := by
  classical
  exact Equiv.swap_apply_right a b

lemma sw_apply_other {X : Type u} {a b x : X} (ha : x ≠ a) (hb : x ≠ b) :
    (sw a b : Equiv.Perm X) x = x := by
  classical
  exact Equiv.swap_apply_of_ne_of_ne ha hb

lemma sw_sq {X : Type u} (a b : X) : (sw a b)⁻¹ = sw a b := by
  classical
  apply Subtype.ext
  exact Equiv.swap_inv a b

lemma fresh_perm {X : Type u} [Infinite X] (t : Finset (P X)) :
    ∃ g : P X, g ≠ 1 ∧ ∀ x ∈ t, Commute g x := by
  classical
  let s : Set X := ⋃ p ∈ (t : Set (P X)), {i | (p : Equiv.Perm X) i ≠ i}
  have hs : s.Finite := t.finite_toSet.biUnion fun p _ => p.property
  obtain ⟨a, ha⟩ := hs.exists_notMem
  obtain ⟨b, hb⟩ := (hs.insert a).exists_notMem
  have hba : b ≠ a := fun h => hb (by simp [h])
  refine ⟨sw a b, ?_, ?_⟩
  · intro h
    have e := congrArg (fun p : P X => (p : Equiv.Perm X) a) h
    change (sw a b : Equiv.Perm X) a = a at e
    exact hba ((sw_apply_left a b).symm.trans e)
  intro p hp
  have hpa : (p : Equiv.Perm X) a = a := by
    by_contra h
    exact ha (mem_iUnion₂.mpr ⟨p, hp, h⟩)
  have hpb : (p : Equiv.Perm X) b = b := by
    by_contra h
    exact hb (Or.inr (mem_iUnion₂.mpr ⟨p, hp, h⟩))
  apply Subtype.ext
  apply Equiv.ext
  intro z
  change (sw a b : Equiv.Perm X) ((p : Equiv.Perm X) z) =
    (p : Equiv.Perm X) ((sw a b : Equiv.Perm X) z)
  by_cases hza : z = a
  · subst z
    rw [hpa, sw_apply_left, hpb]
  by_cases hzb : z = b
  · subst z
    rw [hpb, sw_apply_right, hpa]
  rw [sw_apply_other hza hzb, sw_apply_other
    (fun h => hza ((p : Equiv.Perm X).injective (h.trans hpa.symm)))
    (fun h => hzb ((p : Equiv.Perm X).injective (h.trans hpb.symm)))]

lemma conj_perm {X : Type u} [Infinite X] (g : P X) (hg : g ≠ 1) (t : Finset (P X)) :
    ∃ k : P X, k * g * k⁻¹ ∉ t := by
  classical
  have hm : ∃ a : X, (g : Equiv.Perm X) a ≠ a := by
    by_contra! h
    exact hg (Subtype.ext (Equiv.ext h))
  obtain ⟨a, ha⟩ := hm
  let b := (g : Equiv.Perm X) a
  let s : Set X := ⋃ p ∈ (t : Set (P X)), {i | (p : Equiv.Perm X) i ≠ i}
  have hs : s.Finite := t.finite_toSet.biUnion fun p _ => p.property
  obtain ⟨x, hx⟩ := ((hs.insert a).insert b).exists_notMem
  have hxa : x ≠ a := fun h => hx (by simp [h])
  have hxb : x ≠ b := fun h => hx (by simp [h])
  refine ⟨sw a x, fun ht => hx (Or.inr (Or.inr (mem_iUnion₂.mpr ⟨_, ht, ?_⟩)))⟩
  rw [sw_sq]
  change (sw a x : Equiv.Perm X) ((g : Equiv.Perm X) ((sw a x : Equiv.Perm X) x)) ≠ x
  rw [sw_apply_right, show (g : Equiv.Perm X) a = b from rfl, sw_apply_other ha hxb.symm]
  exact hxb.symm

def Idx : ℕ → Type u
  | 0 => PUnit
  | n+1 => Set (P (ℕ ⊕ Idx n) → ℂ)

abbrev GP (n : ℕ) := P (ℕ ⊕ Idx.{u} n)
abbrev Big := ∀ n : ℕ, GP.{u} n

noncomputable def coord (n : ℕ) : GP n →* Big := by
  classical
  exact MonoidHom.mulSingle (fun n => GP n) n

lemma coord_at (n : ℕ) (g : GP n) : coord n g n = g := by
  classical
  simp [coord]

lemma coord_off {n i : ℕ} (h : i ≠ n) (g : GP n) : coord n g i = 1 := by
  classical
  simp [coord, h]

noncomputable def Knd (n : ℕ) : Subgroup Big := (coord n).range

noncomputable def embed (n : ℕ) (g : GP n) : Knd n := ⟨coord n g, ⟨g, rfl⟩⟩

lemma embed_inj (n : ℕ) : Function.Injective (embed n) := by
  intro g h e
  have he := congrArg (fun x : Knd n => x.val n) e
  change coord n g n = coord n h n at he
  simpa only [coord_at] using he

noncomputable def swapIdx (n : ℕ) (i : Idx n) : GP n :=
  sw (Sum.inl 0) (Sum.inr i)

lemma swapIdx_inj (n : ℕ) : Function.Injective (swapIdx n) := by
  intro i j h
  have e := congrArg (fun p : GP n => (p : Equiv.Perm (ℕ ⊕ Idx n)) (Sum.inl 0)) h
  exact Sum.inr.inj (by simpa only [swapIdx, sw_apply_left] using e)

instance (n : ℕ) : Infinite (Knd n) := by
  let j : Idx n := match n with
    | 0 => PUnit.unit
    | k+1 => (∅ : Set (GP k → ℂ))
  let f : ℕ → GP n := fun i => sw (Sum.inr j) (Sum.inl i)
  apply Infinite.of_injective (embed n ∘ f)
  apply (embed_inj n).comp
  intro i j' h
  have e := congrArg (fun p : GP n => (p : Equiv.Perm (ℕ ⊕ Idx n)) (Sum.inr j)) h
  change (sw (Sum.inr j) (Sum.inl i) : Equiv.Perm (ℕ ⊕ Idx n)) (Sum.inr j) =
    (sw (Sum.inr j) (Sum.inl j') : Equiv.Perm (ℕ ⊕ Idx n)) (Sum.inr j) at e
  exact Sum.inl.inj (by simpa only [sw_apply_left] using e)

lemma fresh_K (n : ℕ) (t : Finset Big) :
    ∃ g : Knd n, g ≠ 1 ∧ ∀ x ∈ t, Commute (g : Big) x := by
  classical
  obtain ⟨g, hg, hc⟩ := fresh_perm (t.image (fun x : Big => x n))
  refine ⟨embed n g, ?_, ?_⟩
  · intro h
    apply hg
    apply embed_inj n
    exact h.trans (Subtype.ext (coord n).map_one).symm
  intro x hx
  show coord n g * x = x * coord n g
  funext i
  change coord n g i * x i = x i * coord n g i
  by_cases hi : i = n
  · subst i
    rw [coord_at]
    exact hc _ (Finset.mem_image_of_mem _ hx)
  · simp [coord_off hi]

lemma conj_K (n : ℕ) (g : Knd n) (hg : g ≠ 1) (t : Finset Big) :
    ∃ k : Knd n, (k : Big) * g * (k : Big)⁻¹ ∉ t := by
  classical
  obtain ⟨q, hq⟩ := g.property
  have eg : g = embed n q := Subtype.ext hq.symm
  have hq1 : q ≠ 1 := by
    intro e
    apply hg
    rw [eg, e]
    apply Subtype.ext
    exact (coord n).map_one
  obtain ⟨k, hk⟩ := conj_perm q hq1 (t.image (fun x : Big => x n))
  refine ⟨embed n k, fun ht => hk ?_⟩
  have he := Finset.mem_image_of_mem (fun x : Big => x n) ht
  rw [eg] at he
  change coord n k n * coord n q n * (coord n k n)⁻¹ ∈ _ at he
  simpa only [coord_at] using he

section
variable {G : Type u}

noncomputable def q (a : Op G) (x : Hil G) := (⟪a x, x⟫_ℂ).re

lemma q_mono {a b : Op G} (h : a ≤ b) (x : Hil G) : q a x ≤ q b x := by
  have hh := (show (b - a).IsPositive from h).re_inner_nonneg_left x
  change 0 ≤ (⟪b x - a x, x⟫_ℂ).re at hh
  simpa only [inner_sub_left, Complex.sub_re, sub_nonneg, q] using hh

lemma pos_bound_aux {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {a : H →L[ℂ] H} (ha : 0 ≤ a) (x : H) :
    ‖a x‖ ^ 2 ≤ ‖a‖ * (⟪a x, x⟫_ℂ).re := by
  obtain ⟨s, hs⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
  have he : a x = star s (s x) := congrArg (fun T : H →L[ℂ] H => T x) hs
  have hq : (⟪a x, x⟫_ℂ).re = ‖s x‖ ^ 2 := by
    rw [he, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
      inner_self_eq_norm_sq_to_K]
    norm_cast
  have hn : ‖s‖ * ‖s‖ = ‖a‖ := by
    rw [hs, CStarRing.norm_star_mul_self]
  rw [hq, ← hn, ← pow_two ‖s‖, ← mul_pow, he]
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  simpa only [norm_star] using (star s).le_opNorm (s x)

lemma strong_order_closed {ι : Type*} {l : Filter ι} [l.NeBot]
    {f : ι → Op G} {a b : Op G} (hf : ∀ x, Tendsto (fun i => f i x) l (𝓝 (a x)))
    (h : ∀ᶠ i in l, b ≤ f i) : b ≤ a := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff_complex]
  intro x
  have t : Tendsto (fun _ : ι => x) l (𝓝 x) := tendsto_const_nhds
  have ht := ((hf x).sub (tendsto_const_nhds (x := b x))).inner t (𝕜 := ℂ)
  have he : 0 ≤ ⟪(a - b) x, x⟫_ℂ := ge_of_tendsto ht (h.mono fun i hi =>
    (show (f i - b).IsPositive from hi).inner_nonneg_left x)
  obtain ⟨hr, hi⟩ := Complex.nonneg_iff.mp he
  exact ⟨Complex.ext rfl hi, hr⟩

lemma strong_order_closed' {ι : Type*} {l : Filter ι} [l.NeBot]
    {f : ι → Op G} {a b : Op G} (hf : ∀ x, Tendsto (fun i => f i x) l (𝓝 (a x)))
    (h : ∀ᶠ i in l, f i ≤ b) : a ≤ b := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff_complex]
  intro x
  have t : Tendsto (fun _ : ι => x) l (𝓝 x) := tendsto_const_nhds
  have ht := ((tendsto_const_nhds (x := b x)).sub (hf x)).inner t (𝕜 := ℂ)
  have he : 0 ≤ ⟪(b - a) x, x⟫_ℂ := ge_of_tendsto ht (h.mono fun i hi =>
    (show (b - f i).IsPositive from hi).inner_nonneg_left x)
  obtain ⟨hr, hi⟩ := Complex.nonneg_iff.mp he
  exact ⟨Complex.ext rfl hi, hr⟩

set_option maxHeartbeats 1500000 in
lemma strong_sup [Group G] {K : Subgroup G} {S : Set (A K)} {a : A K}
    (hne : S.Nonempty) (hd : DirectedOn (· ≤ ·) S) (hp : S ⊆ Ici 0)
    (ha : IsLUB S a) :
    ∀ x, Tendsto (fun i : S => (i.val : Op G) x) atTop (𝓝 ((a : Op G) x)) := by
  classical
  letI : Nonempty S := hne.to_subtype
  letI : IsDirectedOrder S := ⟨fun i j => by
    obtain ⟨k, hk, hik, hjk⟩ := hd i.val i.property j.val j.property
    exact ⟨⟨k, hk⟩, hik, hjk⟩⟩
  let f (i : S) : Op G := i.val
  have hmono : Monotone f := fun _ _ h => h
  have hpos (i : S) : 0 ≤ f i := hp i.property
  have hle (i : S) : f i ≤ (a : Op G) := ha.1 i.property
  have hb (i : S) : ‖f i‖ ≤ ‖(a : Op G)‖ :=
    CStarAlgebra.norm_le_norm_of_nonneg_of_le (hpos i) (hle i)
  have hc (x : Hil G) : ∃ y, Tendsto (fun i => f i x) atTop (𝓝 y) := by
    apply cauchySeq_tendsto_of_complete
    change Cauchy (Filter.map (fun i => f i x) atTop)
    refine Metric.cauchy_iff.mpr ⟨inferInstance, ?_⟩
    intro ε hε
    let C : ℝ := ‖(a : Op G)‖ + 1
    have hC : 0 < C := by dsimp [C]; positivity
    let δ := (ε / 2)^2 / C
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hqm : Monotone (fun i => q (f i) x) := fun i j h => q_mono (hmono h) x
    have hqb : BddAbove (range (fun i => q (f i) x)) :=
      ⟨q (a : Op G) x, by rintro _ ⟨i, rfl⟩; exact q_mono (hle i) x⟩
    let Q := sSup (range (fun i => q (f i) x))
    have hQ (i : S) : q (f i) x ≤ Q := le_csSup hqb ⟨i, rfl⟩
    obtain ⟨y, ⟨N, rfl⟩, hN⟩ := exists_lt_of_lt_csSup
      (range_nonempty (fun i => q (f i) x)) (show Q - δ < Q by linarith)
    have hclose (i k : S) (hi : N ≤ i) (hik : i ≤ k) :
        dist (f i x) (f k x) < ε / 2 := by
      have hki : q (f k) x - q (f i) x < δ := by
        linarith [hQ k, hqm hi]
      have hd0 : 0 ≤ f k - f i := sub_nonneg.mpr (hmono hik)
      have hd1 : f k - f i ≤ f k := sub_le_self _ (hpos i)
      have hn := CStarAlgebra.norm_le_norm_of_nonneg_of_le hd0 (hd1.trans (hle k))
      have hq : q (f k - f i) x = q (f k) x - q (f i) x := by
        simp [q, inner_sub_left]
      have hsq : ‖(f k - f i) x‖ ^ 2 ≤ ‖f k - f i‖ * q (f k - f i) x := pos_bound_aux hd0 x
      rw [hq] at hsq
      have hlt : ‖(f k - f i) x‖ ^ 2 < (ε / 2)^2 := by
        apply hsq.trans_lt
        calc
          _ ≤ C * (q (f k) x - q (f i) x) :=
            mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (sub_nonneg.mpr (hqm hik))
          _ < C * δ := mul_lt_mul_of_pos_left hki hC
          _ = _ := by dsimp [δ]; field_simp
      rw [dist_comm, dist_eq_norm]
      change ‖(f k - f i) x‖ < ε / 2
      nlinarith [norm_nonneg ((f k - f i) x)]
    refine ⟨(fun i => f i x) '' Ici N, ?_, ?_⟩
    · exact mem_map.mpr (mem_of_superset (Ici_mem_atTop N) fun i hi => ⟨i, hi, rfl⟩)
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
    obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
    have ht := dist_triangle (f i x) (f k x) (f j x)
    rw [dist_comm (f k x) (f j x)] at ht
    linarith [hclose i k hi hik, hclose j k hj hjk]
  choose v hv using hc
  let bₗ : Hil G →ₗ[ℂ] Hil G :=
    { toFun := v
      map_add' := fun x y => tendsto_nhds_unique (hv (x+y)) (by
        simpa only [map_add] using (hv x).add (hv y))
      map_smul' := fun c x => tendsto_nhds_unique (hv (c • x)) (by
        simpa only [map_smul, RingHom.id_apply] using (hv x).const_smul c) }
  let b : Op G := bₗ.mkContinuous ‖(a : Op G)‖ (fun x =>
    le_of_tendsto (hv x).norm (Eventually.of_forall fun i =>
      (f i).le_opNorm x |>.trans (mul_le_mul_of_nonneg_right (hb i) (norm_nonneg x))))
  have ht (x : Hil G) : Tendsto (fun i => f i x) atTop (𝓝 (b x)) := hv x
  have hmem : b ∈ A K := by
    apply (in_model K _).2
    intro c hc
    ext1 x
    have he (i : S) : c (f i x) = f i (c x) :=
      congrArg (fun T : Op G => T x) ((in_model K _).1 i.val.property c hc)
    exact tendsto_nhds_unique ((c.continuous.tendsto _).comp (ht x))
      ((ht (c x)).congr (fun i => (he i).symm))
  let b' : A K := ⟨b, hmem⟩
  have hba : b ≤ (a : Op G) :=
    strong_order_closed' ht (Eventually.of_forall hle)
  have hab : (a : Op G) ≤ b := by
    change a ≤ b'
    apply ha.2
    intro i hi
    change (i : Op G) ≤ b
    apply strong_order_closed ht
    exact eventually_atTop.mpr ⟨⟨i, hi⟩, fun j hj => hmono hj⟩
  have e := le_antisymm hba hab
  simpa only [e] using ht

lemma normal [Group G] (K : Subgroup G) :
    ScottContinuousOn {s : Set (A K) | s ⊆ Ici 0} (fun a => (tau K a).re) := by
  intro S hp hn hd a ha
  letI : Nonempty S := hn.to_subtype
  letI : IsDirectedOrder S := ⟨fun i j => by
    obtain ⟨k, hk, hik, hjk⟩ := hd i.val i.property j.val j.property
    exact ⟨⟨k, hk⟩, hik, hjk⟩⟩
  have tt : Tendsto (fun _ : S => d (1 : G)) atTop (𝓝 (d (1 : G))) := tendsto_const_nhds
  have ht := tt.inner (strong_sup hn hd hp ha (d (1 : G))) (𝕜 := ℂ)
  have hr := (Complex.continuous_re.tendsto _).comp ht
  have hmono : Monotone (fun i : S => (tau K i.val).re) := by
    intro i j h
    have hp := (tau_pos (j.val-i.val) (sub_nonneg.mpr h)).1
    simpa only [map_sub, Complex.sub_re, sub_nonneg] using hp
  have he : range (fun i : S => (tau K i.val).re) = (fun a => (tau K a).re) '' S := by
    ext y
    simp
  rw [← he]
  exact isLUB_of_tendsto_atTop hmono hr

end

section
variable {G : Type u} [Group G] {K : Subgroup G}

set_option maxHeartbeats 1000000 in
lemma scalar_center
    (hc : ∀ g : K, g ≠ 1 → ∀ t : Finset G,
      ∃ k : K, (k : G) * g * (k : G)⁻¹ ∉ t) :
    Subalgebra.center ℂ (A K) = ⊥ := by
  classical
  apply le_antisymm _ bot_le
  intro a ha
  have ha' := Subalgebra.mem_center_iff.mp ha
  let v := (a : Op G) (d 1)
  have hinv (g : G) (k : K) : v ((k : G) * g * (k : G)⁻¹) = v g := by
    have hh := congrArg (fun t : A K => ((t : Op G) (d 1)) ((k : G) * g)) (ha' (U k))
    change (L (k : G) v) ((k : G) * g) =
      ((a : Op G) (L (k : G) (d 1))) ((k : G) * g) at hh
    rw [L_d, mul_one, eval_d a, L_apply, R_apply, inv_mul_cancel_left] at hh
    exact hh.symm
  have hv (g : G) (hg : g ≠ 1) : v g = 0 := by
    by_cases hK : g ∈ K
    · by_contra hn
      let F : G → ℝ := fun i => ‖v i‖ ^ (2 : ℝ≥0∞).toReal
      have hF : Summable F := (lp.memℓp v).summable (by norm_num)
      have hp : 0 < F g := Real.rpow_pos_of_pos (norm_pos_iff.mpr hn) _
      have hf : {i | ¬ F i < F g}.Finite :=
        hF.tendsto_cofinite_zero.eventually (gt_mem_nhds hp)
      obtain ⟨k, hk⟩ := hc ⟨g, hK⟩ (fun h => hg (congrArg Subtype.val h)) hf.toFinset
      apply hk
      apply hf.mem_toFinset.mpr
      change ¬ F ((k : G) * g * (k : G)⁻¹) < F g
      simp only [F, hinv, lt_self_iff_false, not_false_eq_true]
    · exact eval_support a hK
  rw [Algebra.mem_bot]
  refine ⟨v 1, ?_⟩
  apply eval_inj K
  apply Subtype.ext
  funext g
  change ((algebraMap ℂ (Op G) (v 1)) (d 1)) g = v g
  rw [Algebra.algebraMap_eq_smul_one]
  change v 1 * (d (1 : G)) g = v g
  by_cases hg : g = 1
  · subst g
    simp [d_apply]
  · simp [d_apply, hg, hv g hg]

set_option maxHeartbeats 1000000 in
lemma gamma
    (hc : ∀ t : Finset G, ∃ g : K, g ≠ 1 ∧ ∀ x ∈ t, Commute (g : G) x)
    (ε : ℝ) (hε : 0 < ε) (s : Finset (A K)) :
      ∃ y : A K, y ∈ unitary (A K) ∧ tau K y = 0 ∧
        ∑ x ∈ s, Real.sqrt (tau K (star (x*y-y*x) * (x*y-y*x))).re < ε := by
  classical
  let δ := ε / (2 * ((s.card : ℝ) + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let v (a : A K) := (a : Op G) (d 1)
  let p (a : A K) (t : Finset G) := ∑ i ∈ t, lp.single 2 i (v a i)
  have he (a : A K) : ∀ᶠ t : Finset G in atTop, ‖p a t - v a‖ < δ := by
    have ht := lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (v a)
    exact (Metric.tendsto_nhds.mp ht δ hδ).mono (by
      intro t ht
      simpa only [dist_eq_norm] using ht)
  have hall : ∀ᶠ t : Finset G in atTop, ∀ a ∈ s, ‖p a t - v a‖ < δ := by
    exact (Finset.eventually_all s).2 (fun a _ => he a)
  obtain ⟨t, ht⟩ := hall.exists
  obtain ⟨g, hg, hcomm⟩ := hc t
  refine ⟨U g, U_unitary g, tau_U g hg, ?_⟩
  have hbound (a : A K) (ha : a ∈ s) :
      Real.sqrt (tau K (star (a * U g - U g * a) * (a * U g - U g * a))).re ≤ 2 * δ := by
    rw [tau_sq, Complex.ofReal_re, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
    change ‖(a : Op G) (L (g : G) (d 1)) - L (g : G) (v a)‖ ≤ _
    rw [L_d, mul_one, eval_d a]
    have hsingle (i : G) : lp.single 2 i (v a i) = v a i • d i := by
      simp [d, ← lp.single_smul]
    have hp : R (g : G) (p a t) = L (g : G) (p a t) := by
      simp only [p, map_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [hsingle, map_smul, map_smul, R_d, L_d, (hcomm i hi).eq]
    have hRe : ‖R (g : G) (v a - p a t)‖ = ‖v a - p a t‖ :=
      (reindex (Equiv.mulRight (g : G))).norm_map _
    have hLe : ‖L (g : G) (p a t - v a)‖ = ‖p a t - v a‖ :=
      (reindex (Equiv.mulLeft (g : G))).norm_map _
    calc
      _ = ‖R (g : G) (v a - p a t) + L (g : G) (p a t - v a)‖ := by
        rw [map_sub, map_sub, hp]
        congr 1
        abel
      _ ≤ ‖v a - p a t‖ + ‖p a t - v a‖ := by
        simpa only [hRe, hLe] using
          norm_add_le (R (g : G) (v a - p a t)) (L (g : G) (p a t - v a))
      _ ≤ _ := by rw [norm_sub_rev (v a)]; linarith [ht a ha]
  calc
    _ ≤ ∑ _x ∈ s, 2 * δ := Finset.sum_le_sum hbound
    _ = (s.card : ℝ) * (2 * δ) := by simp
    _ < ε := by
      dsimp [δ]
      have hcard : (0 : ℝ) ≤ s.card := by positivity
      have hden : 0 < 2 * ((s.card : ℝ) + 1) := by positivity
      rw [← mul_assoc, ← mul_div_assoc]
      exact (div_lt_iff₀ hden).2 (by nlinarith)

end

open Cardinal in
lemma card_strict : StrictMono (fun n => #(A (Knd.{u} n))) := by
  apply strictMono_nat_of_lt_succ
  intro n
  let f (a : A (Knd n)) (g : GP n) := ((a : Op Big) (d 1)) (coord n g)
  have h : Function.Injective f := by
    intro a b hab
    apply eval_inj (Knd n)
    apply Subtype.ext
    funext g
    change ((a : Op Big) (d 1)) g = ((b : Op Big) (d 1)) g
    by_cases hg : g ∈ Knd n
    · obtain ⟨k, rfl⟩ := hg
      exact congrFun hab k
    · rw [eval_support a hg, eval_support b hg]
  have h1 := Cardinal.mk_le_of_injective h
  have h2 := Cardinal.mk_le_of_injective
    (U_inj.comp ((embed_inj (n+1)).comp (swapIdx_inj (n+1))))
  have h3 : #(GP n → ℂ) < #(Idx (n+1)) := by
    change #(GP n → ℂ) < #(Set (GP n → ℂ))
    rw [Cardinal.mk_set]
    exact Cardinal.cantor _
  exact h1.trans_lt (h3.trans_le h2)

end Gamma218385

open Gamma218385

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_218385.main := by
  classical
  refine ⟨Hil Big, inferInstance, inferInstance, inferInstance, fun n => model (Knd n), ?_, ?_⟩
  · intro n
    exact ⟨scalar_center (conj_K n), infinite_dim, tau (Knd n), tau_one,
      tau_mul, tau_pos, tau_faithful, normal (Knd n), gamma (fresh_K n)⟩
  · intro i j hij ⟨e⟩
    exact hij (card_strict.injective (Cardinal.mk_congr e.toEquiv))
