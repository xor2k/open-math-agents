import OMAStatements.S_mo_49289

open OMA.S_mo_49289
open Set Filter Topology
open scoped unitInterval
namespace MO49289

def clamp (r : ℝ) : I :=
  ⟨max 0 (min 1 r), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma clamp_cont : Continuous clamp := by
  apply Continuous.subtype_mk
  fun_prop

@[simp] lemma clamp_coe (x : I) : clamp (x : ℝ) = x := by
  apply Subtype.ext
  exact max_eq_right (le_trans x.2.1 (le_of_eq (min_eq_right x.2.2).symm)) |>.trans
    (min_eq_right x.2.2)

@[simp] lemma clamp_zero : clamp 0 = 0 := by
  apply Subtype.ext
  change max (0 : ℝ) (min 1 0) = 0
  norm_num

@[simp] lemma clamp_one : clamp 1 = 1 := by
  apply Subtype.ext
  change max (0 : ℝ) (min 1 1) = 1
  norm_num

def inc : C(Fin 2, I) :=
  ⟨fun a => if a = 0 then 0 else 1, continuous_of_discreteTopology⟩

lemma inc_hep : Hurewicz inc := by
  intro Z _ f h hh
  let l : ℝ → Z := fun r => h (0, clamp (-r))
  let m : ℝ → Z := fun r => f (clamp r)
  let q : ℝ → Z := fun r => h (1, clamp (r - 1))
  have hl : Continuous l :=
    h.continuous.comp (continuous_const.prodMk (clamp_cont.comp continuous_neg))
  have hm : Continuous m := f.continuous.comp clamp_cont
  have hq : Continuous q :=
    h.continuous.comp (continuous_const.prodMk (clamp_cont.comp (continuous_id.sub continuous_const)))
  let v : ℝ → Z := fun r => if r ≤ 1 then m r else q r
  have hv : Continuous v := by
    apply Continuous.if_le hm hq continuous_id continuous_const
    intro r hr
    change r = (1 : ℝ) at hr
    subst r
    have e := hh 1
    change h (1, 0) = f 1 at e
    simpa [m, q] using e.symm
  let w : ℝ → Z := fun r => if r ≤ 0 then l r else v r
  have hw : Continuous w := by
    apply Continuous.if_le hl hv continuous_id continuous_const
    intro r hr
    change r = (0 : ℝ) at hr
    subst r
    have e := hh 0
    change h (0, 0) = f 0 at e
    simpa [l, v, m] using e
  let p : I × I → ℝ := fun z => (z.1 : ℝ) + (2 * (z.1 : ℝ) - 1) * (z.2 : ℝ)
  have hp : Continuous p := by fun_prop
  refine ⟨⟨w ∘ p, hw.comp hp⟩, ?_, ?_⟩
  · intro x
    change w (p (x, 0)) = f x
    have ep : p (x, 0) = (x : ℝ) := by simp [p]
    rw [ep]
    by_cases ex : (x : ℝ) ≤ 0
    · have xx : x = 0 := Subtype.ext (le_antisymm ex x.2.1)
      subst x
      have e := hh 0
      change h (0, 0) = f 0 at e
      simpa [w, l] using e
    · simp [w, v, m, ex, x.2.2]
  · intro a t
    change w (p (inc a, t)) = h (a, t)
    fin_cases a
    · change w (p (inc 0, t)) = h (0, t)
      have ep : p (inc 0, t) = -(t : ℝ) := by simp [p, inc]
      rw [ep]
      have ht : -(t : ℝ) ≤ 0 := neg_nonpos.mpr t.2.1
      simp [w, l, ht]
    · change w (p (inc 1, t)) = h (1, t)
      have ep : p (inc 1, t) = 1 + (t : ℝ) := by norm_num [p, inc]
      rw [ep]
      have hn : ¬ 1 + (t : ℝ) ≤ 0 := by linarith [t.2.1]
      by_cases ht : 1 + (t : ℝ) ≤ 1
      · have tt : t = 0 := Subtype.ext (by change (t : ℝ) = 0; linarith [t.2.1])
        subst t
        have e := hh 1
        change h (1, 0) = f 1 at e
        simpa [w, v, m, show ¬ (1 : ℝ) ≤ 0 by norm_num] using e.symm
      · have ee : 1 + (t : ℝ) - 1 = (t : ℝ) := by ring
        simp [w, v, q, hn, ht, ee]


def fnHomeo (B : Type) [TopologicalSpace B] : C(ℕ, B) ≃ₜ (ℕ → B) :=
  ContinuousMap.homeoFnOfDiscrete

lemma cg_compact (B : Type) [TopologicalSpace B] [CompactSpace B] [T2Space B] :
    CompactlyGenerated B := by
  intro s hs
  exact hs B (ContinuousMap.id B)

lemma cg_maps (B : Type) [TopologicalSpace B] [CompactSpace B] [T2Space B] :
    CompactlyGenerated C(ℕ, B) := by
  letI : CompactSpace C(ℕ, B) := (fnHomeo B).symm.compactSpace
  exact cg_compact _

abbrev M := C(ℕ, I)
abbrev N := C(ℕ, Fin 2)

def j : C(N, M) := postcomp inc

def b : N := ContinuousMap.const ℕ 0

def d (n : ℕ) (t : I) : M :=
  (fnHomeo I).symm (fun k => if k = n then t else 0)

lemma d_apply (n k : ℕ) (t : I) : d n t k = if k = n then t else 0 := rfl

lemma d_cont (n : ℕ) : Continuous (d n) := by
  apply (fnHomeo I).symm.continuous.comp
  apply continuous_pi
  intro k
  by_cases hk : k = n
  · simp only [if_pos hk]
    exact continuous_id
  · simp only [if_neg hk]
    exact continuous_const

lemma d_zero (n : ℕ) : d n 0 = j b := by
  apply ContinuousMap.ext
  intro k
  rw [d_apply]
  change (if k = n then (0 : I) else 0) = inc 0
  simp [inc]

def bAt (n : ℕ) : N :=
  ⟨fun k => if k = n then 1 else 0, continuous_of_discreteTopology⟩

lemma d_one (n : ℕ) : d n 1 = j (bAt n) := by
  apply ContinuousMap.ext
  intro k
  rw [d_apply]
  change (if k = n then (1 : I) else 0) = inc (if k = n then 1 else 0)
  by_cases hk : k = n <;> simp [hk, inc]

lemma d_tendsto (t : ℕ → I) : Tendsto (fun n => d n (t n)) atTop (𝓝 (j b)) := by
  have hh : Tendsto (fun n k => if k = n then t n else (0 : I)) atTop
      (𝓝 (fun _ : ℕ => (0 : I))) := by
    rw [tendsto_pi_nhds]
    intro k
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop k] with n hn
    simp [ne_of_lt hn]
  have he : (fnHomeo I).symm (fun _ : ℕ => (0 : I)) = j b := by
    apply ContinuousMap.ext
    intro k
    rfl
  simpa only [Function.comp_def, he, d] using
    ((fnHomeo I).symm.continuous.tendsto (fun _ : ℕ => (0 : I))).comp hh

abbrev P := {z : M × I // z.2 = 0 ∨ z.1 ∈ range j}

lemma j_not_hep : ¬ Hurewicz j := by
  classical
  intro hj
  let f : C(M, P) :=
    ⟨fun g => ⟨(g, 0), Or.inl rfl⟩, (continuous_id.prodMk continuous_const).subtype_mk _⟩
  let h : C(N × I, P) :=
    ⟨fun z => ⟨(j z.1, z.2), Or.inr ⟨z.1, rfl⟩⟩,
      ((j.continuous.comp continuous_fst).prodMk continuous_snd).subtype_mk _⟩
  have hf : ∀ a, h (a, 0) = f (j a) := fun _ => rfl
  obtain ⟨H, H0, H1⟩ := hj P f h hf
  let u : M → ℝ := fun g => ((H (g, 1)).1.2 : ℝ)
  have hc : Continuous u := by
    exact continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp
      (H.continuous.comp (continuous_id.prodMk continuous_const))))
  have hu : u (j b) = 1 := by
    change ((H (j b, 1)).1.2 : ℝ) = 1
    rw [H1]
    rfl
  have hn : ∃ n, ∀ t, 0 < u (d n t) := by
    by_contra! hh
    choose t ht using hh
    have hl := (hc.tendsto (j b)).comp (d_tendsto t)
    rw [hu] at hl
    have hm : (1 : ℝ) ∈ Iic 0 := isClosed_Iic.mem_of_tendsto hl (Eventually.of_forall ht)
    norm_num at hm
  obtain ⟨n, hn⟩ := hn
  let F : I → ℝ := fun t => (((H (d n t, 1)).1.1 n : I) : ℝ)
  have hF : Continuous F := by
    have ev : Continuous (fun g : M => g n) :=
      (continuous_apply n).comp (fnHomeo I).continuous
    exact continuous_subtype_val.comp (ev.comp (continuous_fst.comp
      (continuous_subtype_val.comp (H.continuous.comp ((d_cont n).prodMk continuous_const)))))
  have F0 : F 0 = 0 := by
    change (((H (d n 0, 1)).1.1 n : I) : ℝ) = 0
    rw [d_zero, H1]
    rfl
  have F1 : F 1 = 1 := by
    change (((H (d n 1, 1)).1.1 n : I) : ℝ) = 1
    rw [d_one, H1]
    change ((inc (if n = n then 1 else 0) : I) : ℝ) = 1
    simp [inc]
  have hmid : (1/2 : ℝ) ∈ Icc (F 0) (F 1) := by rw [F0, F1]; norm_num
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc (show (0 : I) ≤ 1 from bot_le)
    hF.continuousOn hmid
  rcases (H (d n t, 1)).2 with hz | ⟨a, ha⟩
  · have hh := hn t
    change 0 < ((H (d n t, 1)).1.2 : ℝ) at hh
    rw [hz] at hh
    exact (lt_irrefl (0 : ℝ)) hh
  · change (((H (d n t, 1)).1.1 n : I) : ℝ) = 1/2 at ht
    rw [← ha] at ht
    change ((inc (a n) : I) : ℝ) = 1/2 at ht
    by_cases e : a n = 0 <;> norm_num [inc, e] at ht

end MO49289

theorem OMA.solution : type_of% @OMA.S_mo_49289.main := by
  intro h
  have hh := h (Fin 2) I ℕ MO49289.inc (MO49289.cg_compact _) (MO49289.cg_compact _)
    (fun s _ => isClosed_discrete s) (MO49289.cg_maps _) (MO49289.cg_maps _) MO49289.inc_hep
  exact MO49289.j_not_hep hh
