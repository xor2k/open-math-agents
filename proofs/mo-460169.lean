import OMAStatements.S_mo_460169
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Tactic

open OMA.S_mo_460169 Filter Topology
namespace HC

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
abbrev G := Matrix.GeneralLinearGroup (Fin 2) ℝ
abbrev E := Fin 2 → Fin 2 → ℝ

noncomputable def shift (A : Mat) (t : ℝ) : Mat :=
  A - t • Matrix.single 0 0 (1 : ℝ)

open scoped Matrix.Norms.Operator in
lemma nearby (g : G) {U : Set G} (hU : U ∈ 𝓝 g) :
    ∀ᶠ t : ℝ in 𝓝 0, ∃ h ∈ U, h.val = shift g.val t := by
  have hc : Continuous (shift g.val) := by unfold shift; fun_prop
  have h := hc.continuousAt (x := 0)
  unfold ContinuousAt at h
  rw [show shift g.val 0 = g.val by simp [shift]] at h
  exact h (Units.isOpenMap_val.image_mem_nhds hU)

lemma disc_shift (A : Mat) (t : ℝ) :
    gl2Disc (shift A t) = gl2Disc A + t^2 + 2*t*(A 1 1 - A 0 0) := by
  simp [gl2Disc, Matrix.trace_fin_two, Matrix.det_fin_two, shift]
  ring

lemma dense_reg : Dense gl2Reg := by
  intro g
  apply mem_closure_iff_nhds.mpr
  intro U hU
  by_cases hg : gl2Disc g.val ≠ 0
  · exact ⟨g, mem_of_mem_nhds hU, hg⟩
  push Not at hg
  have hp := nearby g hU
  have hn : ∀ᶠ t : ℝ in 𝓝 0, ∃ h ∈ U, h.val = shift g.val (-t) :=
    (continuous_neg.tendsto (0 : ℝ)).eventually (by simpa using hp)
  obtain ⟨t, ht, ⟨a, ha, ea⟩, b, hb, eb⟩ :=
    ((eventually_mem_nhdsWithin).and ((hp.and hn).filter_mono
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))).exists
  change 0 < t at ht
  by_cases e : gl2Disc a.val ≠ 0
  · exact ⟨a, ha, e⟩
  refine ⟨b, hb, ?_⟩
  change gl2Disc b.val ≠ 0
  push Not at e
  rw [ea, disc_shift, hg] at e
  rw [eb, disc_shift, hg]
  nlinarith [sq_pos_of_pos ht]

lemma det_smooth (A : E) :
    ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun x : E => (Matrix.of x).det) A := by
  simp only [Matrix.det_fin_two, Matrix.of_apply]
  fun_prop

lemma disc_smooth (A : E) :
    ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun x : E => gl2Disc (Matrix.of x)) A := by
  simp only [gl2Disc, Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.of_apply]
  fun_prop

lemma smooth (g : G) (hg : g ∈ gl2Reg) :
    ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun x : E => gl2PrincipalChar (Matrix.of x)) g.val := by
  have hd := disc_smooth g.val
  have he : (Matrix.of g.val).det ≠ 0 := (Matrix.isUnits_det_units g).ne_zero
  change gl2Disc (Matrix.of g.val) ≠ 0 at hg
  rcases hg.lt_or_gt with hn | hp
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hd.continuousAt.eventually (gt_mem_nhds hn)] with x hx
    exact if_neg (not_lt.mpr (le_of_lt (show gl2Disc (Matrix.of x) < 0 from hx)))
  · have ha : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun x : E => |(Matrix.of x).det|) g.val := by
      have d := det_smooth g.val
      rcases he.lt_or_gt with h | h
      · apply d.neg.congr_of_eventuallyEq
        filter_upwards [d.continuousAt.eventually (gt_mem_nhds h)] with x hx
        exact abs_of_neg hx
      · apply d.congr_of_eventuallyEq
        filter_upwards [d.continuousAt.eventually (lt_mem_nhds h)] with x hx
        exact abs_of_pos hx
    have hs := ha.sqrt (abs_ne_zero.mpr he)
    apply ((contDiffAt_const (c := (2 : ℝ)) |>.mul hs).div (hd.sqrt hg)
      (Real.sqrt_pos.mpr hp).ne').congr_of_eventuallyEq
    filter_upwards [hd.continuousAt.eventually (lt_mem_nhds hp)] with x hx
    exact if_pos (show 0 < gl2Disc (Matrix.of x) from hx)

lemma conj_eq (g h : G) :
    gl2Disc (h * g * h⁻¹).val = gl2Disc g.val ∧
    (h * g * h⁻¹).val.det = g.val.det := by
  have ht : (h * g * h⁻¹).val.trace = g.val.trace := by
    rw [Units.val_mul, Matrix.trace_mul_comm, ← Units.val_mul, inv_mul_cancel_left]
  have hd : (h * g * h⁻¹).val.det = g.val.det := by
    rw [Units.val_mul, Matrix.det_mul, mul_comm, ← Matrix.det_mul, ← Units.val_mul,
      inv_mul_cancel_left]
  exact ⟨by rw [gl2Disc, ht, hd]; rfl, hd⟩

lemma neg_disc : gl2Disc (negId 2).val = 0 := by
  norm_num [negId, gl2Disc, Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.one_apply]

lemma central (n : ℕ) :
    negId n ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin n) ℝ) ∧
    ∀ (Θ : Matrix.GeneralLinearGroup (Fin n) ℝ → ℝ) (c : ℝ),
      c ≠ 0 → (∀ g, Θ (negId n * g) = c * Θ g) →
      (ContinuousAt Θ (negId n) ↔ ContinuousAt Θ 1) := by
  constructor
  · rw [Subgroup.mem_center_iff]
    intro g
    apply Units.ext
    simp [negId]
  intro Θ c hc h
  have step (x) (hx : ContinuousAt Θ (negId n * x)) : ContinuousAt Θ x := by
    have hh := hx.comp (show ContinuousAt (fun y => negId n * y) x from
      continuousAt_const.mul (continuousAt_id' x))
    have e : Θ = fun y => c⁻¹ * Θ (negId n * y) := by
      ext y
      rw [h, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    rw [e]
    exact continuousAt_const.mul hh
  constructor
  · intro hx
    apply step
    simpa using hx
  · intro hx
    apply step
    rw [show negId n * negId n = 1 by apply Units.ext; simp [negId]]
    exact hx

lemma blow (U : Set G) (hU : U ∈ 𝓝 (negId 2)) (M : ℝ) :
    ∃ g ∈ U ∩ gl2Reg, M < gl2PrincipalChar g.val := by
  have sm : ∀ᶠ t : ℝ in 𝓝 0, M * t < 1 :=
    (continuous_const.mul continuous_id').continuousAt.eventually
      (gt_mem_nhds (by simp : M * (0 : ℝ) < 1))
  obtain ⟨t, ht, hm, g, hg, eg⟩ :=
    (eventually_mem_nhdsWithin.and ((sm.and (nearby _ hU)).filter_mono
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))).exists
  change 0 < t at ht
  have ed : gl2Disc g.val = t^2 := by
    rw [eg, disc_shift, neg_disc]
    simp [negId]
  have det : g.val.det = 1 + t := by
    rw [eg]
    simp [negId, shift, Matrix.det_fin_two]
    ring
  have pos : 0 < gl2Disc g.val := ed.symm ▸ sq_pos_of_pos ht
  refine ⟨g, ⟨hg, pos.ne'⟩, ?_⟩
  rw [gl2PrincipalChar, if_pos pos, ed, Real.sqrt_sq ht.le, det, lt_div_iff₀ ht]
  have hh : 1 ≤ Real.sqrt |1 + t| := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ |1 + t| by
      exact le_trans (by linarith : 1 ≤ 1 + t) (le_abs_self _))
  linarith

lemma mismatch (f : G → ℝ) (hf : ContinuousAt f (negId 2))
    (U : Set G) (hU : U ∈ 𝓝 (negId 2)) :
    ∃ g ∈ U ∩ gl2Reg, f g ≠ gl2PrincipalChar g.val := by
  have h := hf.preimage_mem_nhds (gt_mem_nhds (lt_add_one (f (negId 2))))
  obtain ⟨g, ⟨⟨gu, gf⟩, gr⟩, hgt⟩ := blow _ (inter_mem hU h) (f (negId 2) + 1)
  exact ⟨g, ⟨gu, gr⟩, (lt_trans (show f g < f (negId 2) + 1 from gf) hgt).ne⟩

lemma op : IsOpen gl2Reg := by
  have hc : Continuous (fun x : E => gl2Disc (Matrix.of x)) :=
    continuous_iff_continuousAt.mpr fun x => (disc_smooth x).continuousAt
  have hv : Continuous (fun g : G => (g.val : E)) := Units.continuous_val
  exact isOpen_ne_fun (hc.comp hv) continuous_const

lemma smooth_cont (g : G) (hg : g ∈ gl2Reg) :
    ContinuousAt (fun x : G => gl2PrincipalChar x.val) g := by
  have hv : Continuous (fun x : G => (x.val : E)) := Units.continuous_val
  exact (smooth g hg).continuousAt.comp hv.continuousAt

lemma neg_char (g : G) :
    gl2PrincipalChar (negId 2 * g).val = gl2PrincipalChar g.val := by
  simp [gl2PrincipalChar, gl2Disc, negId, Matrix.det_neg]

end HC

theorem OMA.solution : type_of% @OMA.S_mo_460169.main := by
  refine ⟨HC.central, ⟨HC.op, HC.dense_reg, ?_, ?_⟩,
    ⟨?_, HC.neg_char, fun g hg => ⟨HC.smooth g hg, HC.smooth_cont g hg⟩⟩,
    HC.blow, ?_, HC.mismatch⟩
  · intro g h hg
    change gl2Disc (h * g * h⁻¹).val ≠ 0
    rw [(HC.conj_eq g h).1]
    exact hg
  · exact fun hg => hg HC.neg_disc
  · intro g h
    obtain ⟨hd, he⟩ := HC.conj_eq g h
    unfold gl2PrincipalChar
    rw [hd, he]
  · intro hc
    obtain ⟨g, _, h⟩ := HC.mismatch _ hc Set.univ univ_mem
    exact h rfl
