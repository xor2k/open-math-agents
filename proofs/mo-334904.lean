import OMAStatements.S_mo_334904
open OMA.S_mo_334904
open scoped Manifold ContDiff

namespace Counterexample334904
open Set Filter Topology

abbrev T := Multiplicative (AddCircle (1 : ℝ))

def q (t : ℝ) : T := Multiplicative.ofAdd (↑t : AddCircle (1 : ℝ))

@[simp] lemma q_zero : q 0 = 1 := rfl
@[simp] lemma q_add (x y : ℝ) : q (x+y) = q x * q y := AddCircle.coe_add _ _ _
@[simp] lemma q_neg (x : ℝ) : q (-x) = (q x)⁻¹ := AddCircle.coe_neg _

lemma q_cont : Continuous q := QuotientAddGroup.continuous_mk
lemma q_open : IsOpenMap q := QuotientAddGroup.isOpenMap_coe
lemma q_surj : Function.Surjective q := QuotientAddGroup.mk_surjective

instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
instance : ConnectedSpace T := q_surj.connectedSpace q_cont

abbrev W : Set ℝ := Ioo (-(1/2)) (1/2)

lemma zero_W : (0 : ℝ) ∈ W := by constructor <;> norm_num

lemma q_injOn : Set.InjOn q W := by
  intro x hx y hy h
  have hh : q (y-x) = 1 := by rw [sub_eq_add_neg, q_add, q_neg, h, mul_inv_cancel]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hh
  have hnr : (n : ℝ) = y-x := by simpa using hn
  have hn1 : (-1 : ℤ) < n := by exact_mod_cast (show (-1 : ℝ) < (n : ℝ) by linarith [hx.2, hy.1])
  have hn2 : n < (1 : ℤ) := by exact_mod_cast (show (n : ℝ) < (1 : ℝ) by linarith [hx.1, hy.2])
  have : n = 0 := by omega
  rw [this] at hnr
  simpa using (show x = y by norm_num at hnr; linarith)

noncomputable def liftChart (x : T) : OpenPartialHomeomorph ℝ T := by
  classical
  let f : ℝ → T := fun t => x * q t
  have hi : Set.InjOn f W := fun _ ha _ hb h => q_injOn ha hb (mul_left_cancel h)
  let e : PartialEquiv ℝ T :=
    { toFun := f
      invFun := fun y => if h : y ∈ f '' W then Classical.choose h else 0
      source := W
      target := f '' W
      map_source' := fun a ha => ⟨a, ha, rfl⟩
      map_target' := by
        intro y h
        rw [dif_pos h]
        exact (Classical.choose_spec h).1
      left_inv' := by
        intro a ha
        have h : f a ∈ f '' W := ⟨a, ha, rfl⟩
        rw [dif_pos h]
        exact hi (Classical.choose_spec h).1 ha (Classical.choose_spec h).2
      right_inv' := by
        intro y h
        rw [dif_pos h]
        exact (Classical.choose_spec h).2 }
  exact OpenPartialHomeomorph.ofContinuousOpen e (continuous_const.mul q_cont).continuousOn
    ((Homeomorph.mulLeft x).isOpenMap.comp q_open) isOpen_Ioo

@[simp] lemma liftChart_apply (x : T) (t : ℝ) : liftChart x t = x * q t := rfl

noncomputable instance : ChartedSpace ℝ T where
  atlas := Set.range (fun x : T => (liftChart x).symm)
  chartAt x := (liftChart x).symm
  mem_chart_source x := by
    have h := (liftChart x).map_source (show (0 : ℝ) ∈ (liftChart x).source from zero_W)
    simpa using h
  chart_mem_atlas x := ⟨x, rfl⟩

lemma echart_apply (x : T) (t : ℝ) (ht : t ∈ W) :
    extChartAt 𝓘(ℝ, ℝ) x (x * q t) = t := by
  exact (liftChart x).left_inv ht

@[simp] lemma echart_center (x : T) : extChartAt 𝓘(ℝ, ℝ) x x = 0 := by
  simpa using echart_apply x 0 zero_W

noncomputable instance prodRealChart (M N : Type) [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace ℝ M] [ChartedSpace ℝ N] : ChartedSpace (ℝ × ℝ) (M × N) :=
  inferInstanceAs (ChartedSpace (ModelProd ℝ ℝ) (M × N))

lemma transition_smooth (x y : T) : ContDiffOn ℝ ∞
    (liftChart x ≫ₕ (liftChart y).symm) (liftChart x ≫ₕ (liftChart y).symm).source := by
  intro t ht
  have hh : liftChart x t ∈ (liftChart y).target := ht.2
  let u := (liftChart y).symm (liftChart x t)
  have hu : u ∈ W := (liftChart y).map_target hh
  have hxy : y * q u = x * q t := (liftChart y).right_inv hh
  have hs : ContDiff ℝ ∞ (fun s : ℝ => u + (s - t)) :=
    contDiff_const.add (contDiff_id.sub contDiff_const)
  apply ContDiffAt.contDiffWithinAt
  apply hs.contDiffAt.congr_of_eventuallyEq
  have hnear : ∀ᶠ s in 𝓝 t, u + (s - t) ∈ W :=
    ((continuous_const.add (continuous_id.sub continuous_const) :
      Continuous (fun s : ℝ => u + (s - t))).continuousAt :
      ContinuousAt (fun s : ℝ => u + (s - t)) t).eventually_mem
        (by
          change W ∈ 𝓝 (u + (t-t))
          rw [sub_self, add_zero]
          exact isOpen_Ioo.mem_nhds hu)
  filter_upwards [hnear] with s h
  change (liftChart y).symm (x * q s) = u + (s - t)
  have he : y * q (u + (s - t)) = x * q s := by
    rw [q_add, ← mul_assoc, hxy, mul_assoc, ← q_add]
    congr 2
    abel
  rw [← he]
  exact (liftChart y).left_inv h

instance : IsManifold 𝓘(ℝ, ℝ) ∞ T where
  compatible := by
    rintro e e' ⟨x, rfl⟩ ⟨y, rfl⟩
    change ContDiffOn ℝ ∞ _ _ ∧ ContDiffOn ℝ ∞ _ _
    simpa [ModelWithCorners.range_eq_univ] using
      And.intro (transition_smooth x y) (transition_smooth y x)

lemma t_mul_smooth : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞
    (fun p : T × T => p.1 * p.2) := by
  intro p
  apply contMDiffAt_iff.mpr
  refine ⟨(continuous_fst.mul continuous_snd).continuousAt, ?_⟩
  have hs : ContDiff ℝ ∞ (fun ab : ℝ × ℝ => ab.1 + ab.2) :=
    contDiff_fst.add contDiff_snd
  have hc : extChartAt 𝓘(ℝ, ℝ × ℝ) p p = (0,0) := by
    change (extChartAt 𝓘(ℝ, ℝ) p.1 p.1, extChartAt 𝓘(ℝ, ℝ) p.2 p.2) = _
    rw [echart_center, echart_center]
  rw [hc, ModelWithCorners.range_eq_univ]
  rw [contDiffWithinAt_univ]
  apply hs.contDiffAt.congr_of_eventuallyEq
  have hw : ∀ᶠ ab : ℝ × ℝ in 𝓝 (0,0), ab.1 + ab.2 ∈ W :=
    ((continuous_fst.add continuous_snd : Continuous (fun ab : ℝ × ℝ => ab.1 + ab.2)).continuousAt :
      ContinuousAt (fun ab : ℝ × ℝ => ab.1 + ab.2) (0,0)).eventually_mem
        (show W ∈ 𝓝 ((0 : ℝ) + 0) by simpa only [neg_zero, add_zero] using (isOpen_Ioo.mem_nhds zero_W : W ∈ 𝓝 (0 : ℝ)))
  filter_upwards [hw] with ab hab
  change extChartAt 𝓘(ℝ, ℝ) (p.1 * p.2)
    ((p.1 * q ab.1) * (p.2 * q ab.2)) = ab.1 + ab.2
  rw [mul_mul_mul_comm, ← q_add, echart_apply _ _ hab]

lemma t_inv_smooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun x : T => x⁻¹) := by
  intro x
  apply contMDiffAt_iff.mpr
  refine ⟨continuous_inv.continuousAt, ?_⟩
  rw [echart_center, ModelWithCorners.range_eq_univ, contDiffWithinAt_univ]
  have hs : ContDiff ℝ ∞ (fun t : ℝ => -t) := contDiff_id.neg
  apply hs.contDiffAt.congr_of_eventuallyEq
  have hw : ∀ᶠ t : ℝ in 𝓝 0, -t ∈ W :=
    (continuous_neg.continuousAt : ContinuousAt (fun t : ℝ => -t) 0).eventually_mem
      (show W ∈ 𝓝 (-(0 : ℝ)) by simpa only [neg_zero, add_zero] using (isOpen_Ioo.mem_nhds zero_W : W ∈ 𝓝 (0 : ℝ)))
  filter_upwards [hw] with t ht
  change extChartAt 𝓘(ℝ, ℝ) x⁻¹ ((x * q t)⁻¹) = -t
  rw [mul_inv, ← q_neg, echart_apply _ _ ht]

instance : LieGroup 𝓘(ℝ, ℝ) ∞ T where
  contMDiff_mul := t_mul_smooth
  contMDiff_inv := t_inv_smooth

abbrev G := T × T
noncomputable abbrev I := 𝓘(ℝ, ℝ × ℝ)
noncomputable abbrev A := SmoothAut (G := G) I

instance g_lie : LieGroup I ∞ G := by
  change LieGroup 𝓘(ℝ, ℝ × ℝ) ∞ G
  rw [modelWithCornersSelf_prod]
  exact
    { toIsManifold := IsManifold.prod T T
      contMDiff_mul := (ContMDiffMul.prod 𝓘(ℝ, ℝ) T 𝓘(ℝ, ℝ) T).contMDiff_mul
      contMDiff_inv := (t_inv_smooth.comp contMDiff_fst).prodMk
        (t_inv_smooth.comp contMDiff_snd) }

lemma smooth_fst : ContMDiff I 𝓘(ℝ, ℝ) ∞ (Prod.fst : G → T) := by
  rw [show I = (𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ) from modelWithCornersSelf_prod]
  exact contMDiff_fst

lemma smooth_snd : ContMDiff I 𝓘(ℝ, ℝ) ∞ (Prod.snd : G → T) := by
  rw [show I = (𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ) from modelWithCornersSelf_prod]
  exact contMDiff_snd

lemma smooth_pair {f g : G → T} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g) :
    ContMDiff I I ∞ (fun x => (f x, g x)) := by
  have h := hf.prodMk hg
  rw [← modelWithCornersSelf_prod] at h
  exact h

lemma amenable_of_injective {K L : Type*} [Group K] [Group L]
    (f : K →* L) (hf : Function.Injective f) (h : DiscreteAmenable L) :
    DiscreteAmenable K := by
  classical
  obtain ⟨μ, h1, hp, ha, hi⟩ := h
  let c : L → L ⧸ f.range := fun x => QuotientGroup.mk x⁻¹
  have hc (g : K) (x : L) : c (f g * x) = c x := by
    apply Quotient.sound
    apply QuotientGroup.leftRel_apply.mpr
    simp [mul_assoc]
  have he (x : L) : ∃ k : K, f k = x * (c x).out := by
    have hh := Quotient.exact (Quotient.out_eq (c x)).symm
    have hm := QuotientGroup.leftRel_apply.mp hh
    rw [inv_inv] at hm
    exact hm
  let r : L → K := fun x => Classical.choose (he x)
  have hr (g : K) (x : L) : r (f g * x) = g * r x := by
    apply hf
    change f (Classical.choose (he (f g * x))) = f (g * Classical.choose (he x))
    rw [Classical.choose_spec (he (f g * x)), map_mul, Classical.choose_spec (he x), hc, mul_assoc]
  refine ⟨fun s => μ (r ⁻¹' s), by simpa using h1, fun _ => hp _, ?_, ?_⟩
  · intro s t hd
    exact ha _ _ (hd.preimage r)
  · intro g s
    have hh : r ⁻¹' ((fun k => g * k) ⁻¹' s) =
        (fun x => f g * x) ⁻¹' (r ⁻¹' s) := by
      ext x
      simp only [mem_preimage, hr]
    change μ (r ⁻¹' ((fun k => g * k) ⁻¹' s)) = μ (r ⁻¹' s)
    rw [hh, hi]

def upEquiv (n : ℤ) : MulAut G where
  toFun p := (p.1 * p.2 ^ n, p.2)
  invFun p := (p.1 * (p.2 ^ n)⁻¹, p.2)
  left_inv p := by simp
  right_inv p := by simp
  map_mul' p r := by
    change ((p.1 * r.1) * (p.2 * r.2) ^ n, p.2 * r.2) =
      ((p.1 * p.2 ^ n) * (r.1 * r.2 ^ n), p.2 * r.2)
    rw [mul_zpow, mul_mul_mul_comm p.1 r.1]

def downEquiv (n : ℤ) : MulAut G where
  toFun p := (p.1, p.2 * p.1 ^ n)
  invFun p := (p.1, p.2 * (p.1 ^ n)⁻¹)
  left_inv p := by simp
  right_inv p := by simp
  map_mul' p r := by
    change (p.1 * r.1, (p.2 * r.2) * (p.1 * r.1) ^ n) =
      (p.1 * r.1, (p.2 * p.1 ^ n) * (r.2 * r.1 ^ n))
    rw [mul_zpow, mul_mul_mul_comm p.2 r.2]

lemma smooth_zpow {f : G → T} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (n : ℤ) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => f x ^ n) := by
  cases n with
  | ofNat n =>
    change ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => f x ^ (n : ℤ))
    simpa only [zpow_natCast] using hf.pow n
  | negSucc n =>
    simpa only [zpow_negSucc] using (hf.pow (n+1)).inv

noncomputable def up (n : ℤ) : A :=
  ⟨upEquiv n, smooth_pair (smooth_fst.mul (smooth_zpow smooth_snd n)) smooth_snd,
    smooth_pair (smooth_fst.mul (smooth_zpow smooth_snd n).inv) smooth_snd⟩

noncomputable def down (n : ℤ) : A :=
  ⟨downEquiv n, smooth_pair smooth_fst (smooth_snd.mul (smooth_zpow smooth_fst n)),
    smooth_pair smooth_fst (smooth_snd.mul (smooth_zpow smooth_fst n).inv)⟩

def j (v : ℤ × ℤ) (t : ℝ) : G := (q ((v.1 : ℝ) * t), q ((v.2 : ℝ) * t))

lemma slope_inj {a b : ℝ} (h : ∀ t : ℝ, q (a*t) = q (b*t)) : a = b := by
  by_contra hn
  let t : ℝ := (1/4)/(a-b)
  have he : a*t - b*t = 1/4 := by
    rw [← sub_mul]
    dsimp [t]
    field_simp [sub_ne_zero.mpr hn]
  have hq : q (a*t - b*t) = q 0 := by
    rw [sub_eq_add_neg, q_add, q_neg, h, mul_inv_cancel, q_zero]
  rw [he] at hq
  have hh := q_injOn (show (1/4 : ℝ) ∈ W by constructor <;> norm_num) zero_W hq
  norm_num at hh

lemma j_inj : Function.Injective j := by
  intro v w h
  apply Prod.ext
  · exact_mod_cast (slope_inj fun t => congrArg Prod.fst (congrFun h t))
  · exact_mod_cast (slope_inj fun t => congrArg Prod.snd (congrFun h t))

def U (n : ℤ) (v : ℤ × ℤ) : ℤ × ℤ := (v.1 + n*v.2, v.2)
def D (n : ℤ) (v : ℤ × ℤ) : ℤ × ℤ := (v.1, v.2 + n*v.1)

lemma q_zpow (x : ℝ) (n : ℤ) : q x ^ n = q ((n : ℝ) * x) := by
  change n • (↑x : AddCircle (1 : ℝ)) = _
  rw [← AddCircle.coe_zsmul, zsmul_eq_mul]
  rfl

lemma up_j (n : ℤ) (v : ℤ × ℤ) (t : ℝ) : (up n).val (j v t) = j (U n v) t := by
  change (q ((v.1 : ℝ)*t) * q ((v.2 : ℝ)*t)^n, q ((v.2 : ℝ)*t)) = _
  simp only [q_zpow, ← q_add, j, U, Int.cast_add, Int.cast_mul]
  congr 2
  ring

lemma down_j (n : ℤ) (v : ℤ × ℤ) (t : ℝ) : (down n).val (j v t) = j (D n v) t := by
  change (q ((v.1 : ℝ)*t), q ((v.2 : ℝ)*t) * q ((v.1 : ℝ)*t)^n) = _
  simp only [q_zpow, ← q_add, j, D, Int.cast_add, Int.cast_mul]
  congr 2
  ring

def Preserves (a : A) : Prop :=
  ∀ v : ℤ × ℤ, ∃ w : ℤ × ℤ, ∀ t : ℝ, a.val (j v t) = j w t

lemma preserves_mul {a b : A} (ha : Preserves a) (hb : Preserves b) :
    Preserves (a*b) := by
  intro v
  obtain ⟨w, hw⟩ := hb v
  obtain ⟨u, hu⟩ := ha w
  refine ⟨u, fun t => ?_⟩
  change a.val (b.val (j v t)) = j u t
  rw [hw, hu]

def H : Subgroup A where
  carrier := {a | Preserves a ∧ Preserves a⁻¹}
  one_mem' := ⟨fun v => ⟨v, fun _ => rfl⟩, fun v => ⟨v, fun _ => rfl⟩⟩
  mul_mem' ha hb := ⟨preserves_mul ha.1 hb.1, by
    rw [mul_inv_rev]
    exact preserves_mul hb.2 ha.2⟩
  inv_mem' ha := ⟨ha.2, by simpa only [inv_inv] using ha.1⟩

lemma up_inv (n : ℤ) : (up n)⁻¹ = up (-n) := by
  apply Subtype.ext
  apply MulEquiv.ext
  intro p
  change (p.1 * (p.2 ^ n)⁻¹, p.2) = (p.1 * p.2 ^ (-n), p.2)
  rw [zpow_neg]

lemma down_inv (n : ℤ) : (down n)⁻¹ = down (-n) := by
  apply Subtype.ext
  apply MulEquiv.ext
  intro p
  change (p.1, p.2 * (p.1 ^ n)⁻¹) = (p.1, p.2 * p.1 ^ (-n))
  rw [zpow_neg]

noncomputable def upH (n : ℤ) : H :=
  ⟨up n, fun v => ⟨U n v, up_j n v⟩, by
    rw [up_inv]
    exact fun v => ⟨U (-n) v, up_j (-n) v⟩⟩

noncomputable def downH (n : ℤ) : H :=
  ⟨down n, fun v => ⟨D n v, down_j n v⟩, by
    rw [down_inv]
    exact fun v => ⟨D (-n) v, down_j (-n) v⟩⟩

noncomputable def act (a : H) (v : ℤ × ℤ) : ℤ × ℤ :=
  Classical.choose (a.property.1 v)

lemma act_spec (a : H) (v : ℤ × ℤ) (t : ℝ) :
    a.val.val (j v t) = j (act a v) t :=
  Classical.choose_spec (a.property.1 v) t

lemma act_mul (a b : H) (v : ℤ × ℤ) : act (a*b) v = act a (act b v) := by
  apply j_inj
  funext t
  rw [← act_spec, ← act_spec a, ← act_spec b]
  rfl

lemma act_one (v : ℤ × ℤ) : act 1 v = v := by
  apply j_inj
  funext t
  rw [← act_spec]
  rfl

lemma act_zero (a : H) : act a (0,0) = (0,0) := by
  apply j_inj
  funext t
  rw [← act_spec]
  have h : j (0,0) t = 1 := by
    change (q ((0 : ℤ) * t), q ((0 : ℤ) * t)) = ((1 : T), (1 : T))
    simp
  rw [h, map_one]

lemma act_up (n : ℤ) (v : ℤ × ℤ) : act (upH n) v = U n v := by
  apply j_inj
  funext t
  rw [← act_spec]
  exact up_j n v t

lemma act_down (n : ℤ) (v : ℤ × ℤ) : act (downH n) v = D n v := by
  apply j_inj
  funext t
  rw [← act_spec]
  exact down_j n v t

noncomputable def orbit (a : H) : ℤ × ℤ := act a (1,0)

lemma orbit_ne_zero (a : H) : orbit a ≠ (0,0) := by
  intro h
  have hh := congrArg (act a⁻¹) h
  rw [orbit, ← act_mul, inv_mul_cancel, act_one, act_zero] at hh
  norm_num at hh

lemma measure_mono {K : Type*} (μ : Set K → ℝ)
    (hp : ∀ s, 0 ≤ μ s)
    (ha : ∀ s t, Disjoint s t → μ (s ∪ t) = μ s + μ t)
    {s t : Set K} (h : s ⊆ t) : μ s ≤ μ t := by
  have he : s ∪ (t \ s) = t := by
    ext x
    simp only [mem_union, Set.mem_sdiff]
    exact ⟨fun hx => hx.elim (fun hs => h hs) And.left, fun ht => by
      by_cases hs : x ∈ s
      · exact Or.inl hs
      · exact Or.inr ⟨ht, hs⟩⟩
  have hd : Disjoint s (t \ s) := Set.disjoint_left.mpr fun _ hs ht => ht.2 hs
  rw [← he, ha _ _ hd]
  linarith [hp (t \ s)]

lemma twice_le_of_images {K : Type*} [Group K] (μ : Set K → ℝ)
    (hp : ∀ s, 0 ≤ μ s)
    (ha : ∀ s t, Disjoint s t → μ (s ∪ t) = μ s + μ t)
    (hi : ∀ (g : K) (s : Set K), μ ((fun x => g*x) ⁻¹' s) = μ s)
    (g h : K) (s t : Set K) (P : K → Prop)
    (hg : ∀ x ∈ s, g*x ∈ t ∧ P (g*x))
    (hh : ∀ x ∈ s, h*x ∈ t ∧ ¬ P (h*x)) :
    μ s + μ s ≤ μ t := by
  let sg := (fun x => g⁻¹*x) ⁻¹' s
  let sh := (fun x => h⁻¹*x) ⁻¹' s
  have hgs (x : K) (hx : x ∈ sg) : x ∈ t ∧ P x := by
    have := hg (g⁻¹*x) hx
    simpa [mul_assoc] using this
  have hhs (x : K) (hx : x ∈ sh) : x ∈ t ∧ ¬ P x := by
    have := hh (h⁻¹*x) hx
    simpa [mul_assoc] using this
  have hd : Disjoint sg sh := Set.disjoint_left.mpr fun x hx hy =>
    (hhs x hy).2 (hgs x hx).2
  have hm := measure_mono μ hp ha (s := sg ∪ sh) (t := t) (by
    rintro x (hx | hx)
    · exact (hgs x hx).1
    · exact (hhs x hx).1)
  rw [ha _ _ hd] at hm
  change μ ((fun x => g⁻¹*x) ⁻¹' s) + μ ((fun x => h⁻¹*x) ⁻¹' s) ≤ μ t at hm
  simpa only [hi] using hm

def Same (x y : ℤ) : Prop := (0 < x ∧ 0 < y) ∨ (x < 0 ∧ y < 0)

lemma shear_split (x y : ℤ) (hy : y ≠ 0) (h : |x| ≤ |y|) :
    (|y| < |x+3*y| ∧ Same (x+3*y) y) ∧
    (|y| < |x+(-3)*y| ∧ ¬ Same (x+(-3)*y) y) := by
  have hb := abs_le.mp h
  by_cases hy0 : 0 ≤ y
  · rw [abs_of_nonneg hy0] at hb ⊢
    have ha : 0 ≤ x+3*y := by omega
    have hc : x+(-3)*y ≤ 0 := by omega
    rw [abs_of_nonneg ha, abs_of_nonpos hc]
    unfold Same
    omega
  · have hy' : y ≤ 0 := by omega
    rw [abs_of_nonpos hy'] at hb ⊢
    have ha : x+3*y ≤ 0 := by omega
    have hc : 0 ≤ x+(-3)*y := by omega
    rw [abs_of_nonpos ha, abs_of_nonneg hc]
    unfold Same
    omega

lemma orbit_up (n : ℤ) (a : H) : orbit (upH n * a) = U n (orbit a) := by
  rw [orbit, act_mul, act_up, orbit]

lemma orbit_down (n : ℤ) (a : H) : orbit (downH n * a) = D n (orbit a) := by
  rw [orbit, act_mul, act_down, orbit]

lemma H_nonamenable : ¬ DiscreteAmenable H := by
  intro h
  obtain ⟨μ, h1, hp, ha, hi⟩ := h
  let X : Set H := {a | |(orbit a).2| ≤ |(orbit a).1|}
  let Y : Set H := {a | |(orbit a).1| < |(orbit a).2|}
  have hu (a : H) (hy : a ∈ Y) :=
    shear_split (orbit a).1 (orbit a).2 (by
      intro hz
      change |(orbit a).1| < |(orbit a).2| at hy
      rw [hz, abs_zero] at hy
      exact (not_lt_of_ge (abs_nonneg _)) hy) (le_of_lt hy)
  have hd (a : H) (hx : a ∈ X) :=
    shear_split (orbit a).2 (orbit a).1 (by
      intro hz
      change |(orbit a).2| ≤ |(orbit a).1| at hx
      rw [hz, abs_zero] at hx
      have hz' : (orbit a).2 = 0 := (abs_eq_zero.mp (le_antisymm hx (abs_nonneg _)))
      exact orbit_ne_zero a (Prod.ext hz hz')) hx
  have hU := twice_le_of_images μ hp ha hi (upH 3) (upH (-3)) Y X
    (fun a => Same (orbit a).1 (orbit a).2) (by
      intro a hy
      simpa only [X, mem_ofPred_eq, orbit_up, U] using
        And.intro (le_of_lt (hu a hy).1.1) (hu a hy).1.2) (by
      intro a hy
      simpa only [X, mem_ofPred_eq, orbit_up, U] using
        And.intro (le_of_lt (hu a hy).2.1) (hu a hy).2.2)
  have hD := twice_le_of_images μ hp ha hi (downH 3) (downH (-3)) X Y
    (fun a => Same (orbit a).2 (orbit a).1) (by
      intro a hx
      simpa only [Y, mem_ofPred_eq, orbit_down, D] using (hd a hx).1) (by
      intro a hx
      simpa only [Y, mem_ofPred_eq, orbit_down, D] using (hd a hx).2)
  have hdis : Disjoint X Y := Set.disjoint_left.mpr fun a hx hy =>
    (not_lt_of_ge (show |(orbit a).2| ≤ |(orbit a).1| from hx)) hy
  have hun : X ∪ Y = univ := by
    ext a
    simp only [mem_union, mem_univ, iff_true, X, Y, mem_ofPred_eq]
    exact le_or_gt _ _
  rw [← hun, ha _ _ hdis] at h1
  linarith

lemma inner_trivial (f : A) (hf : f ∈ innerSubgroup I) : f = 1 := by
  obtain ⟨g, rfl⟩ := hf
  apply Subtype.ext
  apply MulEquiv.ext
  intro x
  change g * x * g⁻¹ = x
  rw [mul_comm g x, mul_assoc, mul_inv_cancel, mul_one]

lemma outer_inj : Function.Injective (QuotientGroup.mk' (innerSubgroup (G := G) I)) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply le_antisymm _ bot_le
  intro f hf
  have he : (f : Outer (G := G) I) = 1 := hf
  exact Subgroup.mem_bot.mpr (inner_trivial f ((QuotientGroup.eq_one_iff f).mp he))

end Counterexample334904

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334904.main) := by
  intro h
  open Counterexample334904 in
  have hh := h (ℝ × ℝ) G
  open Counterexample334904 in
  apply H_nonamenable
  open Counterexample334904 in
  exact amenable_of_injective ((QuotientGroup.mk' (innerSubgroup I)).comp H.subtype)
    (outer_inj.comp Subtype.val_injective) (hh.2.2 hh.2.1)
