import OMAStatements.S_mo_453817

open OMA.S_mo_453817
open Filter TopologicalSpace ContinuousLinearMap
open scoped ENNReal InnerProductSpace Topology

namespace Mo453817

universe u

abbrev I := ULift.{u} ℕ

noncomputable abbrev E := lp (fun _ : I.{u} => ℂ) 2

def next (i : I.{u}) : I.{u} := ⟨i.down + 1⟩

lemma next_ne (i : I.{u}) : next i ≠ i := by
  intro h
  have hh := congrArg ULift.down h
  change i.down + 1 = i.down at hh
  omega

lemma next_injective : Function.Injective (next.{u}) := by
  intro i j h
  have hh := congrArg ULift.down h
  change i.down + 1 = j.down + 1 at hh
  exact ULift.ext _ _ (by omega)

noncomputable def axis (n : I.{u}) : ℂ →ₗᵢ[ℂ] E.{u} where
  toLinearMap := (lp.singleContinuousLinearMap ℂ (fun _ : I.{u} => ℂ) 2 n).toLinearMap
  norm_map' a := by
    change ‖(lp.single 2 n a : E.{u})‖ = ‖a‖
    exact lp.norm_single (p := 2) (E := fun _ : I.{u} => ℂ) (by norm_num) n a

lemma shiftFamily : OrthogonalFamily ℂ (fun _ : I.{u} => ℂ) (fun n => axis (next n)) := by
  intro i j hij a b
  change inner ℂ (lp.single 2 (next i) a : E.{u}) (lp.single 2 (next j) b) = 0
  have hn : next i ≠ next j := next_injective.ne hij
  simp [lp.inner_single_left, Pi.single_eq_of_ne hn]

noncomputable def shift : B E.{u} := shiftFamily.linearIsometry.toContinuousLinearMap

lemma shift_single (n : I.{u}) (a : ℂ) :
    shift.{u} (lp.single 2 n a) = lp.single 2 (next n) a :=
  shiftFamily.linearIsometry_apply_single (i := n) a

noncomputable def flipVec (n : I.{u}) (x : E.{u}) : E.{u} :=
  x - lp.single 2 n (2 * x n)

lemma flipVec_apply (n i : I.{u}) (x : E.{u}) :
    flipVec n x i = if i = n then -x i else x i := by
  by_cases h : i = n
  · subst i
    rw [if_pos rfl]
    change x n - (lp.single 2 n (2 * x n) : E.{u}) n = -x n
    rw [lp.single_apply_self]
    ring
  · change x i - (lp.single 2 n (2 * x n) : E.{u}) i = _
    simp [lp.single_apply, h]

noncomputable def flip (n : I.{u}) : E.{u} →ₗᵢ[ℂ] E.{u} where
  toFun := flipVec n
  map_add' x y := by
    apply lp.ext
    funext i
    change flipVec n (x + y) i = flipVec n x i + flipVec n y i
    rcases eq_or_ne i n with rfl | h <;> simp [flipVec_apply, *, neg_add_rev, add_comm]
  map_smul' c x := by
    apply lp.ext
    funext i
    change flipVec n (c • x) i = c • flipVec n x i
    by_cases h : i = n <;> simp [flipVec_apply, h, lp.coeFn_smul]
  norm_map' x := by
    change ‖flipVec n x‖ = ‖x‖
    rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal),
      lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    congr 2
    funext i
    by_cases h : i = n <;> simp [flipVec_apply, h]

noncomputable abbrev flipOp (n : I.{u}) : B E.{u} := (flip n).toContinuousLinearMap

lemma flip_apply (n i : I.{u}) (x : E.{u}) :
    flipOp n x i = if i = n then -x i else x i := flipVec_apply n i x

lemma flip_square (n : I.{u}) : flipOp n * flipOp n = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext i
  change flipOp n (flipOp n x) i = x i
  rw [flip_apply, flip_apply]
  split_ifs <;> simp_all

lemma flip_adjoint_mul (n : I.{u}) : star (flipOp n) * flipOp n = 1 :=
  (flip n).adjoint_comp_self

lemma flip_star (n : I.{u}) : star (flipOp n) = flipOp n := by
  calc
    star (flipOp n) = star (flipOp n) * (flipOp n * flipOp n) := by
      rw [flip_square, mul_one]
    _ = flipOp n := by rw [← mul_assoc, flip_adjoint_mul, one_mul]

noncomputable def flipU (n : I.{u}) : U E.{u} :=
  ⟨flipOp n, Unitary.mem_iff.mpr (by rw [flip_star, flip_square]; exact ⟨rfl, rfl⟩)⟩

lemma e_separable : SeparableSpace E.{u} := by
  let v : I.{u} → E.{u} := fun n => lp.single 2 n 1
  let S : Submodule ℂ E.{u} := Submodule.span ℂ (Set.range v)
  have hS : IsSeparable (S : Set E.{u}) := (Set.countable_range v).isSeparable.span
  have hd : closure (S : Set E.{u}) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    apply mem_closure_of_tendsto (lp.hasSum_single (by norm_num) x)
    exact Eventually.of_forall fun s => S.sum_mem fun i hi => by
      have hv : v i ∈ S := Submodule.subset_span (Set.mem_range_self i)
      have hs := S.smul_mem (x i) hv
      simpa [v, ← lp.single_smul] using hs
  have h := hS.closure
  rw [hd] at h
  exact isSeparable_univ_iff.mp h

lemma flip_tendsto (x : E.{u}) : Tendsto (fun n => flipOp n x) cofinite (𝓝 x) := by
  have hs : Summable (fun n => ‖x n‖ ^ (2 : ℕ)) := by
    simpa [Real.rpow_natCast] using
      (lp.memℓp x).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : ∀ᶠ n in cofinite, ‖x n‖ ^ (2 : ℕ) < (ε / 2) ^ (2 : ℕ) :=
    (tendsto_order.mp hs.tendsto_cofinite_zero).2 _ (by positivity)
  filter_upwards [he] with n hn
  have hn' := abs_lt_of_sq_lt_sq hn (by positivity : 0 ≤ ε / 2)
  rw [abs_of_nonneg (norm_nonneg _)] at hn'
  have hsub : flipOp n x - x = -lp.single 2 n (2 * x n) := by
    change (x - lp.single 2 n (2 * x n)) - x = _
    abel
  rw [dist_eq_norm, hsub, norm_neg, lp.norm_single (by norm_num), norm_mul]
  norm_num
  linarith

lemma strong_tendsto :
    Tendsto flipU cofinite (@nhds (U E.{u}) (strong E.{u}) 1) := by
  rw [nhds_induced, tendsto_comap_iff]
  apply PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mpr
  intro x
  exact flip_tendsto x

lemma conjugation_shift (n : I.{u}) :
    1 ≤ ‖(project E.{u} (flipU n)).val shift.{u} - shift.{u}‖ := by
  have hcalc :
      (((project E.{u} (flipU n)).val shift - shift) (lp.single 2 n 1) : E.{u}) (next n) = -2 := by
    change ((conjugation E.{u} (flipU n) shift.{u} - shift.{u}) (lp.single 2 n 1) : E.{u}) (next n) = _
    rw [conjugation, Unitary.conjStarAlgAut_apply]
    change (flipOp n (shift (star (flipOp n) (lp.single 2 n 1))) -
      shift (lp.single 2 n 1)) (next n) = _
    have hf : flipOp n (lp.single 2 n 1) = lp.single 2 n (-1) := by
      apply lp.ext
      funext i
      rw [flip_apply]
      by_cases h : i = n
      · subst i
        simp
      · simp [lp.single_apply, h]
    rw [flip_star, hf, shift_single, shift_single]
    change flipOp n (lp.single 2 (next n) (-1)) (next n) -
      (lp.single 2 (next n) 1 : E.{u}) (next n) = _
    rw [flip_apply, if_neg (next_ne n), lp.single_apply_self, lp.single_apply_self]
    norm_num
  let D := (project E.{u} (flipU n)).val shift - shift
  have hop := D.le_opNorm (lp.single 2 n 1)
  have he := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (D (lp.single 2 n 1)) (next n)
  rw [hcalc] at he
  rw [lp.norm_single (by norm_num)] at hop
  norm_num at he hop
  linarith

set_option maxHeartbeats 1000000 in
lemma unequal : pointNorm (↥E.{u}) ≠ quotientStrong (↥E.{u}) := by
  intro ht
  have hev : @Continuous (PU (↥E.{u})) (B (↥E.{u})) (pointNorm (↥E.{u})) inferInstance
      (fun q => q.val shift.{u}) :=
    @continuous_iInf_dom _ _ _ _ _ _ shift.{u} continuous_induced_dom
  rw [ht] at hev
  have hc : @Continuous (U (↥E.{u})) (B (↥E.{u})) (strong (↥E.{u})) inferInstance
      (fun u => (project (↥E.{u}) u).val shift.{u}) := continuous_coinduced_dom.mp hev
  have hcont := @Continuous.tendsto (U (↥E.{u})) (B (↥E.{u})) (strong (↥E.{u}))
    inferInstance (fun u => (project (↥E.{u}) u).val shift.{u}) hc (1 : U (↥E.{u}))
  have hlim : Tendsto (fun n => (project (↥E.{u}) (flipU n)).val shift.{u}) cofinite
      (𝓝 shift.{u}) := by
    have hone : (project (↥E.{u}) (1 : U (↥E.{u}))).val shift.{u} = shift.{u} := by
      change conjugation (↥E.{u}) 1 shift.{u} = shift.{u}
      rw [map_one]
      rfl
    have hs : Tendsto (fun n : I.{u} => (project (↥E.{u}) (flipU n)).val shift.{u})
        cofinite (𝓝 ((project (↥E.{u}) (1 : U (↥E.{u}))).val shift.{u})) :=
      hcont.comp strong_tendsto.{u}
    rw [hone] at hs
    exact hs
  have he := (Metric.tendsto_nhds.mp hlim) 1 zero_lt_one
  obtain ⟨n, hn⟩ := he.exists
  exact (not_lt_of_ge (conjugation_shift n)) (by simpa only [dist_eq_norm] using hn)

end Mo453817

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_453817.main) := by
  intro h
  exact Mo453817.unequal (@h (↥Mo453817.E) _ _ _ Mo453817.e_separable).2.1
