import OMAStatements.S_mo_267920
import Mathlib
open Topology Set Filter
noncomputable section
namespace Helper

abbrev B := BoundedContinuousFunction ℕ ℝ
abbrev E := B →L[ℝ] ℝ

def L (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] E :=
  ∑ j : Fin n, (LinearMap.proj j).smulRight (BoundedContinuousFunction.evalCLM ℝ j.val)

lemma inj (n : ℕ) : Function.Injective (L n) := by
    intro x y h
    funext j
    let b : B := BoundedContinuousFunction.mkOfBound
      ⟨fun i => if j.val = i then 1 else 0, continuous_of_discreteTopology⟩ 1 (by
        intro a b
        simp only [ContinuousMap.coe_mk, Real.dist_eq]
        split_ifs <;> norm_num)
    have he := DFunLike.congr_fun h b
    have hb (i : Fin n) : (BoundedContinuousFunction.evalCLM ℝ i.val : E) b =
        if j = i then 1 else 0 := by
      change (if j.val = i.val then (1 : ℝ) else 0) = _
      simp [Fin.val_inj]
    simpa [L, LinearMap.sum_apply, sum_apply, hb] using he


lemma fill {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (V : Submodule ℝ D) [FiniteDimensional ℝ V] : ∃ g : ℝ → D, Continuous g ∧
    (∀ x, x ≤ -1 ∨ 2 ≤ x → g x = 0) ∧
    ∀ v : V, ‖v‖ ≤ 1 → ∃ x ∈ Icc (0 : ℝ) 1, g x = v.val := by
  let : TietzeExtension V := TietzeExtension.of_tvs ℝ
  let K := Metric.closedBall (0 : V) 1
  let : Nonempty K := ⟨⟨0, Metric.mem_closedBall_self (by norm_num)⟩⟩
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  obtain ⟨f,hf,hs⟩ := exists_nat_bool_continuous_surjective_of_compact K
  let p : C(cantorSet, V) := ⟨fun x => (f (cantorSetHomeomorphNatToBool x)).val,
    continuous_subtype_val.comp (hf.comp cantorSetHomeomorphNatToBool.continuous)⟩
  obtain ⟨q,hq⟩ := ContinuousMap.exists_extension isClosed_cantorSet.isClosedEmbedding_subtypeVal p
  refine ⟨fun x => max 0 (min 1 (min (x+1) (2-x))) • (q x).val, by fun_prop, ?_, ?_⟩
  · intro x hx
    dsimp only
    rw [max_eq_left (show min 1 (min (x+1) (2-x)) ≤ 0 by
                        rcases hx with h|h
                        · exact min_le_of_right_le (min_le_of_left_le (by linarith))
                        · exact min_le_of_right_le (min_le_of_right_le (by linarith))), zero_smul]
  · intro v hv
    obtain ⟨a,ha⟩ := hs ⟨v, by simpa [K, Metric.mem_closedBall] using hv⟩
    obtain ⟨x,rfl⟩ := cantorSetHomeomorphNatToBool.surjective a
    have hx := cantorSet_subset_unitInterval x.property
    refine ⟨x.val,hx,?_⟩
    have he : q x.val = v := (DFunLike.congr_fun hq x).trans (congrArg Subtype.val ha)
    dsimp only
    rw [he, min_eq_left (show (1:ℝ) ≤ min (x.val+1) (2-x.val) from
      le_min (by linarith [hx.1]) (by linarith [hx.2])), max_eq_right zero_le_one, one_smul]

lemma sweep {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (V : ℕ → Submodule ℝ D) [∀ n, FiniteDimensional ℝ (V n)]
    (hd : ∀ n, Module.finrank ℝ (V n) = n) :
    ∃ g : ℝ → D, Continuous g ∧ ∀ (k : ℕ) (A : D →ₗ[ℝ] (Fin k → ℝ)) (r : ℝ),
      ∃ x > r, ‖g x‖ = 1 ∧ A (g x) = 0 := by
  choose p hp hz hs using fun n => fill (V n)
  let f (n : ℕ) (x : ℝ) := p n (x - 4*n)
  refine ⟨fun x => ∑ᶠ n, f n x, continuous_finsum (fun n => (hp n).comp (by fun_prop)) ?_, ?_⟩
  · intro x
    obtain ⟨N,hN⟩ := exists_nat_gt (|x|+3)
    refine ⟨Iio (x+1), Iio_mem_nhds (by linarith), (finite_Iio N).subset ?_⟩
    rintro n ⟨y,hy',hy⟩
    by_contra! h
    have hn : (N : ℝ) ≤ n := by exact_mod_cast (show N ≤ n from le_of_not_gt h)
    change y < x+1 at hy
    exact hy' (hz n _ (.inl (by linarith [le_abs_self x])))
  · intro k A r
    obtain ⟨n,hn⟩ := exists_nat_gt (max (k : ℝ) r)
    obtain ⟨hk,hr⟩ := max_lt_iff.mp hn
    let T := A.comp (V n).subtype
    have ht : LinearMap.ker T ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
      rw [hd, Module.finrank_pi, Fintype.card_fin]
      exact_mod_cast hk)
    obtain ⟨w,hw,hw'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ht
    let v := ‖w‖⁻¹ • w
    have hv : ‖v‖ = 1 := norm_smul_inv_norm hw'
    obtain ⟨x,hx,hp'⟩ := hs n v hv.le
    refine ⟨x+4*n, by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n], ?_⟩
    have he : (∑ᶠ i, f i (x+4*n)) = v.val := by
      rw [finsum_eq_single _ n]
      · simpa [f] using hp'
      intro i hi
      apply hz
      rcases lt_or_gt_of_ne hi with h|h
      · have : (i : ℝ)+1 ≤ n := by exact_mod_cast h
        right
        linarith [hx.1]
      · have : (n : ℝ)+1 ≤ i := by exact_mod_cast h
        left
        linarith [hx.2]
    dsimp only
    rw [he]
    exact ⟨hv, LinearMap.mem_ker.mp ((LinearMap.ker T).smul_mem _ hw)⟩

lemma viaRange {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (l : ∀ n : ℕ, (Fin n → ℝ) →ₗ[ℝ] D)
    (hi : ∀ n, Function.Injective (l n)) :
    ∃ g : ℝ → D, Continuous g ∧ ∀ (k : ℕ) (A : D →ₗ[ℝ] (Fin k → ℝ)) (r : ℝ),
      ∃ x > r, ‖g x‖ = 1 ∧ A (g x) = 0 := by
  let : ∀ n, FiniteDimensional ℝ (l n).range := fun n => Module.Finite.range (l n)
  exact sweep (fun n => (l n).range) (fun n => by
    rw [LinearMap.finrank_range_of_inj (hi n), Module.finrank_pi, Fintype.card_fin])

lemma result : ∃ g : ℝ → E, Continuous g ∧ ∀ (k : ℕ) (A : E →ₗ[ℝ] (Fin k → ℝ)) (r : ℝ),
      ∃ x > r, ‖g x‖ = 1 ∧ A (g x) = 0 := by
  exact viaRange (D := E) L inj

lemma curve {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (a : D) (e : D →L[ℝ] ℝ) (ha : e a = 1)
    (w : ℝ → D) (hw : Continuous w) (hne : ∀ x, w x ≠ 0) (he : ∀ x, e (w x) = 0)
    (hit : ∀ (k : ℕ) (A : D →ₗ[ℝ] (Fin k → ℝ)) (r : ℝ), ∃ x > r, A (w x) = 0) :
    ∃ i : ℝ → D, IsEmbedding i ∧ ∀ (U : Set ℝ), IsOpen U → 0 ∈ U →
      ∀ (k : ℕ) (A : D →ₗ[ℝ] (Fin k → ℝ)), ¬ Function.Injective (fun y : U => A (i y)) := by
  let v (x : ℝ) := ‖w x‖⁻¹ • w x
  have hv : Continuous v := (hw.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (hne x))).smul hw
  have hn (x : ℝ) : ‖v x‖ = 1 := norm_smul_inv_norm (hne x)
  let b (t : ℝ) := t • v |t|⁻¹
  have hb : Continuous b := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    by_cases h : t = 0
    · subst t
      rw [ContinuousAt, show b 0 = 0 by simp [b], tendsto_zero_iff_norm_tendsto_zero]
      simpa [b, norm_smul, hn] using (continuous_abs.tendsto (0 : ℝ))
    · exact continuousAt_id.smul (hv.continuousAt.comp (continuous_abs.continuousAt.inv₀
        (abs_ne_zero.mpr h)))
  let i (t : ℝ) := |t| • a + b t
  have hi : Continuous i := (continuous_abs.smul continuous_const).add hb
  have hei (t : ℝ) : e (i t) = |t| := by simp [i,b,v,ha,he]
  refine ⟨i, ?_, ?_⟩
  · have hinj : Function.Injective i := by
      intro s t h
      have hst : |s| = |t| := by rw [← hei, ← hei, h]
      have h' : (s-t) • v |t|⁻¹ = 0 := by
        simp only [i,b,hst] at h
        rw [sub_smul, sub_eq_zero]
        exact add_left_cancel h
      exact sub_eq_zero.mp ((smul_eq_zero.mp h').resolve_right (by
        intro h0
        simpa [h0] using hn |t|⁻¹))
    have hp : IsProperMap (e ∘ i) := by
      rw [show e ∘ i = abs from funext hei, isProperMap_iff_tendsto_cocompact]
      exact ⟨continuous_abs, (tendsto_norm_cocompact_atTop (E := ℝ)).mono_right atTop_le_cocompact⟩
    exact (IsClosedEmbedding.of_continuous_injective_isClosedMap hi hinj
      (isProperMap_of_comp_of_t2 hi e.continuous hp).isClosedMap).isEmbedding
  · intro U ho hu k A h
    obtain ⟨δ,hδ,hd⟩ := Metric.isOpen_iff.mp ho 0 hu
    obtain ⟨x,hx,hA⟩ := hit k A δ⁻¹
    have hx0 : 0 < x := lt_trans (by positivity) hx
    have ht : x⁻¹ < δ := (inv_lt_comm₀ hx0 hδ).mpr hx
    have hu₁ : x⁻¹ ∈ U := hd (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hx0] using ht)
    have hu₂ : -x⁻¹ ∈ U := hd (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hx0] using ht)
    have hh := h (a₁ := ⟨x⁻¹,hu₁⟩) (a₂ := ⟨-x⁻¹,hu₂⟩) (by
      simp [i,b,v,abs_of_pos hx0,hA])
    have : x⁻¹ = -x⁻¹ := congrArg Subtype.val hh
    linarith [inv_pos.mpr hx0]

abbrev F := ℝ × ℝ × B
abbrev D := F →L[ℝ] ℝ

lemma normFacts {Y : Type} [NormedAddCommGroup Y] {g : ℝ → Y} (hg : Continuous g) :
    Continuous (fun x => ‖g x‖) ∧ ∀ x, g x = 0 → ‖g x‖ = 0 :=
  ⟨hg.norm, fun _ h => norm_eq_zero.mpr h⟩

lemma bad : ∃ i : ℝ → D, IsEmbedding i ∧ ∀ (U : Set ℝ), IsOpen U → 0 ∈ U →
      ∀ (k : ℕ) (A : D →ₗ[ℝ] (Fin k → ℝ)), ¬ Function.Injective (fun y : U => A (i y)) := by
  obtain ⟨g,hg,hs⟩ := result
  obtain ⟨hg',hzero⟩ := normFacts (Y := E) hg
  let a : D := ContinuousLinearMap.fst ℝ ℝ (ℝ × B)
  let p := ContinuousLinearMap.snd ℝ ℝ (ℝ × B)
  let c : D := (ContinuousLinearMap.fst ℝ ℝ B).comp p
  let q := (ContinuousLinearMap.snd ℝ ℝ B).comp p
  let e : D →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((1,0,0) : F)
  let w (x : ℝ) : D := (g x).comp q + (1 - ‖g x‖) • c
  apply curve (D := D) a e (by rfl) w
  · exact (hg.clm_comp_const q).add (by fun_prop)
  · intro x h
    have hh := DFunLike.congr_fun h (0,1,0)
    change g x 0 + (1 - ‖g x‖) * 1 = 0 at hh
    have hz : g x = 0 := by
      ext b
      have hb := DFunLike.congr_fun h (0,0,b)
      change g x b + (1 - ‖g x‖) * 0 = 0 at hb
      simpa using hb
    have hn : ‖g x‖ = 0 := hzero x hz
    rw [hn, map_zero] at hh
    norm_num at hh
  · intro x
    change g x 0 + (1 - ‖g x‖) * 0 = 0
    simp
  · intro k A r
    let T : E →ₗ[ℝ] D := {
      toFun := fun z => z.comp q
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
    obtain ⟨x,hx,hn,hA⟩ := hs k (A.comp T) r
    refine ⟨x,hx,?_⟩
    simp only [w, hn, sub_self, zero_smul, add_zero]
    exact hA

universe u v w
abbrev K := ULift.{u} ℝ
abbrev X := ULift.{v} F

local instance fieldK : DenselyNormedField K where
  dist_eq x y := by change dist x.down y.down = ‖-x.down + y.down‖; rw [dist_comm, dist_eq_norm, sub_eq_neg_add]
  norm_mul x y := norm_mul x.down y.down
  lt_norm_lt x y a b := by
    obtain ⟨z,hz⟩ := DenselyNormedField.lt_norm_lt (α := ℝ) x y a b
    exact ⟨ULift.up z,hz⟩

local instance realK : RCLike K where
  star := id
  star_involutive _ := rfl
  star_mul x y := mul_comm x y
  star_add _ _ := rfl
  algebraMap := ULift.ringEquiv.symm.toRingHom
  commutes' _ _ := mul_comm _ _
  smul_def' _ _ := rfl
  norm_smul_le x y := (norm_mul x y.down).le
  re := ULift.ringEquiv.toAddEquiv.toAddMonoidHom
  im := 0
  I := 0
  I_re_ax := rfl
  I_mul_I_ax := .inl rfl
  re_add_im_ax z := by change z + 0 * 0 = z; simp
  ofReal_re_ax _ := rfl
  ofReal_im_ax _ := rfl
  mul_re_ax x y := by change x.down*y.down = x.down*y.down - 0*0; simp
  mul_im_ax x y := by simp
  conj_re_ax _ := rfl
  conj_im_ax _ := by simp
  conj_I_ax := by change (0 : K) = -0; simp
  norm_sq_eq_def_ax z := by
    change ‖z.down‖ ^ 2 = z.down * z.down + 0*0
    rw [Real.norm_eq_abs, sq_abs, pow_two, zero_mul, add_zero]
  mul_im_I_ax _ := by simp
  le_iff_re_im := by exact ⟨fun h => ⟨h,rfl⟩, fun h => h.1⟩

local instance spaceX : NormedSpace K X where
  smul a x := ULift.up (a.down • x.down)
  one_smul x := congrArg ULift.up (one_smul ℝ x.down)
  mul_smul a b x := congrArg ULift.up (mul_smul a.down b.down x.down)
  smul_zero a := congrArg ULift.up (smul_zero a.down)
  smul_add a x y := congrArg ULift.up (smul_add a.down x.down y.down)
  add_smul a b x := congrArg ULift.up (add_smul a.down b.down x.down)
  zero_smul x := congrArg ULift.up (zero_smul ℝ x.down)
  norm_smul_le a x := (norm_smul a.down x.down).le

def liftD (z : D) : X →L[K] K where
  toFun x := ULift.up (z x.down)
  map_add' x y := congrArg ULift.up (map_add z x.down y.down)
  map_smul' a x := congrArg ULift.up (map_smul z a.down x.down)
  cont := Homeomorph.ulift.symm.continuous.comp (z.continuous.comp Homeomorph.ulift.continuous)

lemma iso : Isometry liftD.{u,v} := by
  intro x y
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
  congr 1
  apply le_antisymm
  · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (x-y)) fun z =>
      (x-y).le_opNorm z.down
  · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (liftD.{u,v} x - liftD y)) fun z =>
      (liftD.{u,v} x - liftD y).le_opNorm (ULift.up z)

end Helper

open Helper

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_267920.main) := by
  intro h
  let home := (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans
    (Homeomorph.funUnique (Fin 1) ℝ)
  let : ChartedSpace (EuclideanSpace ℝ (Fin 1)) (ULift ℝ) :=
    (home.trans Homeomorph.ulift.symm).chartedSpace
  obtain ⟨i,hi,hbad⟩ := bad
  letI := fieldK
  letI := realK
  letI := spaceX
  obtain ⟨k,U,ho,hu,f,hf⟩ := h K X 1 (ULift ℝ) (liftD ∘ i ∘ ULift.down)
    (.inl (iso.isEmbedding.comp (hi.comp Homeomorph.ulift.isEmbedding))) (ULift.up 0)
  let A : D →ₗ[ℝ] (Fin k → ℝ) := LinearMap.pi fun j =>
    (ContinuousLinearMap.apply ℝ ℝ (f j).down).toLinearMap
  apply hbad (ULift.up ⁻¹' U) (ho.preimage Homeomorph.ulift.symm.continuous) hu k A
  intro x y he
  have he' : (⟨ULift.up x.val,x.property⟩ : U) = ⟨ULift.up y.val,y.property⟩ := by
    apply hf.injective
    funext j
    exact congrArg ULift.up (congrFun he j)
  exact Subtype.ext (congrArg (fun z : U => z.val.down) he')
