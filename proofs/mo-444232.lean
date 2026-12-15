import OMAStatements.S_mo_444232
import Mathlib

open OMA.S_mo_444232 Real Set Topology

namespace Modality

noncomputable section

abbrev Plane := ℝ × ℝ
abbrev Space := ℝ × ℝ × ℝ × ℝ

def point (a b : ℝ) : Space := (cos a, sin a, cos b, sin b)

lemma onT (a b : ℝ) : point a b ∈ Torus2 :=
  ⟨cos_sq_add_sin_sq a, cos_sq_add_sin_sq b⟩

lemma actPoint (t a b : ℝ) :
    kroneckerAct t (point a b) = point (a + t) (b + √2 * t) := by
  simp [kroneckerAct, point, cos_add, sin_add, mul_comm, add_comm]

lemma unitArg (z : ℂ) (h : z.re ^ 2 + z.im ^ 2 = 1) :
    cos z.arg = z.re ∧ sin z.arg = z.im := by
  have hn : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply, ← sq, ← sq, h, Real.sqrt_one]
  simpa [hn] using And.intro (Complex.norm_mul_cos_arg z) (Complex.norm_mul_sin_arg z)

lemma param {p : Space} (hp : p ∈ Torus2) : ∃ a b, point a b = p := by
  obtain ⟨x, y, z, w⟩ := p
  obtain ⟨h, k⟩ := unitArg ⟨x, y⟩ hp.1
  obtain ⟨i, j⟩ := unitArg ⟨z, w⟩ hp.2
  exact ⟨_, _, Prod.ext h (Prod.ext k (Prod.ext i j))⟩

def periods := AddSubgroup.closure ({√2 * (2 * π), 2 * π} : Set ℝ)

lemma densePeriods : Dense (periods : Set ℝ) := by
  apply dense_addSubgroupClosure_pair_iff.mpr
  rw [mul_div_cancel_right₀ _ (by positivity)]
  exact irrational_sqrt_two

lemma hit {a b x y : ℝ}
    (h : (y - √2 * x) - (b - √2 * a) ∈ periods) :
    point x y ∈ Orbit kroneckerAct (point a b) := by
  obtain ⟨m, n, he⟩ := AddSubgroup.mem_closure_pair.mp h
  simp only [zsmul_eq_mul] at he
  refine ⟨x - a + m * (2 * π), ?_⟩
  rw [actPoint, show a + (x - a + m * (2 * π)) = x + m * (2 * π) by ring,
    show b + √2 * (x - a + m * (2 * π)) = y + (-n : ℤ) * (2 * π) by
      push_cast
      linear_combination he]
  simp only [point, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

lemma periodEq {a b : ℝ} (hc : cos a = cos b) (hs : sin a = sin b) :
    ∃ n : ℤ, n * (2 * π) = a - b := by
  apply (Real.cos_eq_one_iff _).mp
  rw [cos_sub, hc, hs, ← sq, ← sq, cos_sq_add_sin_sq]

lemma countFiber (a : ℝ) {p : Space} (hp : p ∈ Torus2) :
    {y : ℝ | point a y ∈ Orbit kroneckerAct p}.Countable := by
  obtain ⟨x, z, rfl⟩ := param hp
  apply (countable_range (fun mn : ℤ × ℤ =>
    z + √2 * (a + mn.1 * (2 * π) - x) - mn.2 * (2 * π))).mono
  rintro y ⟨t, h⟩
  rw [actPoint] at h
  simp only [point, Prod.mk.injEq] at h
  obtain ⟨m, hm⟩ := periodEq h.1 h.2.1
  obtain ⟨n, hn⟩ := periodEq h.2.2.1 h.2.2.2
  refine ⟨(m, n), ?_⟩
  dsimp
  rw [hm, hn]
  ring

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℝ → E → E} {X U : Set E} {m : ℕ}

lemma zeroDisk (d : ℕ) : (0 : Fin d → ℝ) ∈ OpenDisk d := by
  simp [OpenDisk]

lemma lower (g : ℝ → E) (hg : Continuous g) (hx : ∀ t, g t ∈ X)
    (hc : ∀ p ∈ X, {t | g t ∈ Orbit A p}.Countable)
    {r : ℝ} (ho : IsOpen U) (hr : g r ∈ U) :
    ¬ CoveredBySmoothFamilies A X U 0 := by
  rintro ⟨N, d, f, hd, hf, cover⟩
  obtain ⟨s, hs, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (mem_nhdsWithin_of_mem_nhds ((ho.preimage hg).mem_nhds (show r ∈ g ⁻¹' U from hr)))
  apply hs.not_ge
  apply Cardinal.Real.Ioo_countable_iff.mp
  apply (countable_iUnion (fun i : Fin N => hc (f i 0) ((hf i).2 0 (zeroDisk _)))).mono
  intro t ht
  obtain ⟨i, v, _, hv⟩ := cover (g t) ⟨hsub (Ioo_subset_Icc_self ht), hx t⟩
  have he : v = 0 := by
    funext j
    have := j.isLt
    have := hd i
    omega
  subst v
  exact mem_iUnion.mpr ⟨i, hv⟩

lemma weaken (h : CoveredByRestrictedEmbeddings A X U m) (k : ℕ)
    (hd : ∀ n f, n ≤ m → IsRestrictedOrbitEmbedding A X n f → n ≤ k) :
    CoveredBySmoothFamilies A X U k := by
  obtain ⟨N, d, f, hdim, hf, cover⟩ := h
  exact ⟨N, d, f, fun i => hd _ _ (hdim i) (hf i), fun i => (hf i).1, cover⟩

lemma torusLower {p : Space} (hp : p ∈ Torus2) {V : Set Space}
    (ho : IsOpen V) (hv : p ∈ V) :
    ¬ CoveredBySmoothFamilies kroneckerAct Torus2 V 0 := by
  obtain ⟨a, b, rfl⟩ := param hp
  exact lower (point a) (by unfold point; fun_prop) (onT a) (fun _ => countFiber a) ho hv

lemma torusMod (p : Space) (hp : p ∈ Torus2) :
    HasSmoothModality kroneckerAct Torus2 p 1 := by
  constructor
  · refine ⟨univ, isOpen_univ, mem_univ _, 1, fun _ => 1,
      fun _ v => point 0 (v 0), fun _ => le_rfl, ?_, ?_⟩
    · exact fun _ => ⟨(show ContDiff ℝ (⊤ : ℕ∞) (fun v : Fin 1 → ℝ =>
        point 0 (v 0)) by unfold point; fun_prop).contDiffOn, fun _ _ => onT _ _⟩
    rintro q ⟨_, hq⟩
    obtain ⟨a, b, rfl⟩ := param hq
    let r := b - √2 * a
    obtain ⟨z, hz, hl, hu⟩ := densePeriods.exists_between (show r - 1 < r by linarith)
    refine ⟨0, fun _ => r - z, ?_, hit ?_⟩
    · simp [OpenDisk]
      rw [abs_lt]
      constructor <;> linarith
    · simpa [r, sub_sub_cancel] using hz
  · intro k hk V ho hv
    have : k = 0 := by omega
    subst k
    exact torusLower hp ho hv

lemma localAngle (x y : ℝ → ℝ) (hx : Continuous x) (hy : Continuous y)
    (hu : ∀ t, x t ^ 2 + y t ^ 2 = 1) :
    ∃ a : ℝ → ℝ, ∃ s ∈ 𝓝 (0 : ℝ), ContinuousOn a s ∧
      ∀ t, cos (a t) = x t ∧ sin (a t) = y t := by
  let z : ℝ → ℂ := fun t => ⟨x t, y t⟩
  have hz : Continuous z := by
    have e : z = fun t => (x t : ℂ) + (y t : ℂ) * Complex.I := by
      funext t
      apply Complex.ext <;> simp [z]
    rw [e]
    fun_prop
  have hn : z 0 ≠ 0 := by
    intro he
    have hh : (z 0).re ^ 2 + (z 0).im ^ 2 = 1 := hu 0
    simp [he] at hh
  rcases Complex.mem_slitPlane_or_neg_mem_slitPlane hn with h | h
  · exact ⟨Complex.arg ∘ z, z ⁻¹' Complex.slitPlane,
      (Complex.isOpen_slitPlane.preimage hz).mem_nhds h,
      Complex.continuousOn_arg.comp hz.continuousOn (fun _ ht => ht),
      fun t => unitArg (z t) (hu t)⟩
  · refine ⟨fun t => Complex.arg (-z t) + π, (-z) ⁻¹' Complex.slitPlane,
      (Complex.isOpen_slitPlane.preimage hz.neg).mem_nhds h, ?_, ?_⟩
    · exact (Complex.continuousOn_arg.comp hz.neg.continuousOn
        (fun _ ht => ht)).add continuousOn_const
    · intro t
      obtain ⟨hc, hs⟩ := unitArg (-z t) (by simpa [z] using hu t)
      rw [cos_add_pi, sin_add_pi, hc, hs]
      simp [z]

lemma returnTime (d : ℝ → ℝ) {u : ℝ} (hu : 0 < u)
    (hd : ContinuousOn d (Icc 0 u)) (hz : d 0 = 0) :
    ∃ t ∈ Ioc 0 u, d t ∈ periods := by
  rcases lt_trichotomy (d 0) (d u) with h | h | h
  · obtain ⟨r, hr, h1, h2⟩ := densePeriods.exists_between h
    obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc hu.le hd (show r ∈ Icc _ _ from ⟨h1.le, h2.le⟩)
    exact ⟨t, ⟨ht.1.lt_of_ne (by rintro rfl; exact lt_irrefl _ h1), ht.2⟩, hr⟩
  · exact ⟨u, ⟨hu, le_rfl⟩, by rw [← h, hz]; exact periods.zero_mem⟩
  · obtain ⟨r, hr, h1, h2⟩ := densePeriods.exists_between h
    obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc' hu.le hd (show r ∈ Icc _ _ from ⟨h1.le, h2.le⟩)
    exact ⟨t, ⟨ht.1.lt_of_ne (by rintro rfl; exact lt_irrefl _ h2), ht.2⟩, hr⟩

lemma pathHit (g : ℝ → Space) (hg : Continuous g) (ht : ∀ t, g t ∈ Torus2) :
    ∃ t ∈ Ioo 0 π, g t ∈ Orbit kroneckerAct (g 0) := by
  obtain ⟨a, s, hs, ha, ea⟩ := localAngle _ _ hg.fst hg.snd.fst (fun t => (ht t).1)
  obtain ⟨b, v, hv, hb, eb⟩ :=
    localAngle _ _ hg.snd.snd.fst hg.snd.snd.snd (fun t => (ht t).2)
  have he (t : ℝ) : point (a t) (b t) = g t :=
    Prod.ext (ea t).1 (Prod.ext (ea t).2 (Prod.ext (eb t).1 (eb t).2))
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (mem_nhdsWithin_of_mem_nhds (Filter.inter_mem (Filter.inter_mem hs hv) (gt_mem_nhds pi_pos)))
  let d := fun t => (b t - √2 * a t) - (b 0 - √2 * a 0)
  have hd : ContinuousOn d (Icc 0 u) :=
    ((hb.mono (fun _ h => (hsub h).1.2)).sub
      (continuousOn_const.mul (ha.mono (fun _ h => (hsub h).1.1)))).sub continuousOn_const
  obtain ⟨t, h, hper⟩ := returnTime d hu hd (sub_self _)
  refine ⟨t, ⟨h.1, (hsub (Ioc_subset_Icc_self h)).2⟩, ?_⟩
  rw [← he t, ← he 0]
  exact hit hper

lemma kzero (p : Space) : kroneckerAct 0 p = p := by
  simp [kroneckerAct]

lemma kadd (s t : ℝ) (p : Space) :
    kroneckerAct (s + t) p = kroneckerAct s (kroneckerAct t p) := by
  simp only [kroneckerAct, mul_add (√2), cos_add, sin_add, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring⟩

lemma ksmooth :
    ContDiff ℝ (⊤ : ℕ∞) (fun tp : ℝ × Space => kroneckerAct tp.1 tp.2) := by
  unfold kroneckerAct
  fun_prop

lemma stays (t : ℝ) (p : Space) (hp : p ∈ Torus2) : kroneckerAct t p ∈ Torus2 := by
  obtain ⟨a, b, rfl⟩ := param hp
  rw [actPoint]
  exact onT _ _

lemma collision (m : ℕ) (hm : 1 ≤ m) (f : (Fin m → ℝ) → Space)
    (hf : ContinuousOn f (OpenDisk m)) (ht : ∀ v ∈ OpenDisk m, f v ∈ Torus2)
    (hi : InjOn f (OpenDisk m)) :
    ∃ v₁ ∈ OpenDisk m, ∃ v₂ ∈ OpenDisk m,
      f v₁ ≠ f v₂ ∧ f v₂ ∈ Orbit kroneckerAct (f v₁) := by
  let i : Fin m := ⟨0, hm⟩
  let c : ℝ → Fin m → ℝ := fun t j => if j = i then sin t / 2 else 0
  have hc : Continuous c := by
    apply continuous_pi
    intro j
    by_cases h : j = i <;> simp [c, h] <;> fun_prop
  have hv (t : ℝ) : c t ∈ OpenDisk m := by
    simp [OpenDisk, c, ite_pow]
    have := abs_sin_le_one t
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  obtain ⟨t, h, hh⟩ := pathHit (f ∘ c) (hf.comp_continuous hc hv) (fun t => ht _ (hv t))
  refine ⟨c 0, hv _, c t, hv _, ?_, hh⟩
  intro he
  have e := congrFun (hi (hv 0) (hv t) he) i
  simp [c] at e
  linarith [sin_pos_of_pos_of_lt_pi h.1 h.2]

lemma noRestricted (p : Space) (hp : p ∈ Torus2) (m : ℕ) :
    ¬ HasRestrictedModality kroneckerAct Torus2 p m := by
  rintro ⟨⟨V, ho, hv, h⟩, _⟩
  apply torusLower hp ho hv
  apply weaken h
  intro n f _ hf
  by_contra! hn
  have hi : InjOn f (OpenDisk n) := by
    intro x hx y hy he
    exact congrArg Subtype.val (hf.2.1.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) he)
  obtain ⟨x, hx, y, hy, hne, hor⟩ := collision n hn f hf.1.1.continuousOn hf.1.2 hi
  exact hne (hf.2.2 _ (hf.1.2 x hx) x hx y hy ⟨0, kzero _⟩ hor)

def radius (p : Plane) := ‖(⟨p.1, p.2⟩ : ℂ)‖

lemma rCont : Continuous radius := by
  unfold radius
  simp only [Complex.norm_def, Complex.normSq_apply]
  fun_prop

lemma rNonneg (p : Plane) : 0 ≤ radius p := norm_nonneg _

lemma rAxis (r : ℝ) : radius (r, 0) = |r| := by
  simp [radius, Complex.norm_def, Complex.normSq_apply, ← sq, Real.sqrt_sq_eq_abs]

lemma rAct (t : ℝ) (p : Plane) : radius (rotAct t p) = radius p := by
  simp only [radius, Complex.norm_def, Complex.normSq_apply, rotAct]
  congr 1
  linear_combination (p.1 ^ 2 + p.2 ^ 2) * (cos_sq_add_sin_sq t)

lemma rOrbit {p q : Plane} (h : q ∈ Orbit rotAct p) : radius q = radius p := by
  obtain ⟨t, rfl⟩ := h
  exact rAct t p

lemma polar (p : Plane) : p ∈ Orbit rotAct (radius p, 0) := by
  let z : ℂ := ⟨p.1, p.2⟩
  refine ⟨z.arg, ?_⟩
  simp only [rotAct, zero_mul, sub_zero, add_zero]
  exact Prod.ext (Complex.norm_mul_cos_arg z) (Complex.norm_mul_sin_arg z)

lemma rotLower {p : Plane} {V : Set Plane} (ho : IsOpen V) (hp : p ∈ V) :
    ¬ CoveredBySmoothFamilies rotAct univ V 0 := by
  obtain ⟨a, ha⟩ := polar p
  apply lower (fun t => rotAct a (t, 0)) (by unfold rotAct; fun_prop)
    (fun _ => mem_univ _) _ (r := radius p) ho (ha.symm ▸ hp : rotAct a (radius p, 0) ∈ V)
  intro q _
  apply (show ({radius q, -radius q} : Set ℝ).Countable by simp).mono
  intro t ht
  have he := rOrbit ht
  rw [rAct, rAxis] at he
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h] at he
    exact Or.inl he
  · rw [abs_of_nonpos h] at he
    exact Or.inr (by change t = -radius q; linarith)

def segment (R : ℝ) (v : Fin 1 → ℝ) : Plane := (R * (v 0 + 1), 0)

lemma segPos {R : ℝ} (hR : 0 < R) {v : Fin 1 → ℝ} (hv : v ∈ OpenDisk 1) :
    0 < R * (v 0 + 1) := by
  simp [OpenDisk, abs_lt] at hv
  exact mul_pos hR (by linarith)

lemma segEmbed {R : ℝ} (hR : 0 < R) :
    IsRestrictedOrbitEmbedding rotAct univ 1 (segment R) := by
  refine ⟨⟨(show ContDiff ℝ (⊤ : ℕ∞) (segment R) by unfold segment; fun_prop).contDiffOn,
    fun _ _ => mem_univ _⟩, ?_, ?_⟩
  · let inv : Plane → Fin 1 → ℝ := fun p _ => p.1 / R - 1
    have hl : Function.LeftInverse inv (segment R) := by
      intro v
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      simp [inv, segment, hi, hR.ne']
    exact (hl.isEmbedding (by unfold inv; fun_prop) (by unfold segment; fun_prop)).comp
      Topology.IsEmbedding.subtypeVal
  · intro p _ v hv w hw h1 h2
    have he := (rOrbit h1).trans (rOrbit h2).symm
    unfold segment at *
    rw [rAxis, rAxis, abs_of_pos (segPos hR hv), abs_of_pos (segPos hR hw)] at he
    exact Prod.ext he rfl

lemma originEmbed :
    IsRestrictedOrbitEmbedding rotAct univ 0 (fun _ => (0, 0)) := by
  refine ⟨⟨contDiff_const.contDiffOn, fun _ _ => mem_univ _⟩, ?_, fun _ _ _ _ _ _ _ _ => rfl⟩
  let inv : Plane → OpenDisk 0 := fun _ => ⟨0, zeroDisk 0⟩
  have h : Function.LeftInverse inv (fun _ : OpenDisk 0 => ((0, 0) : Plane)) :=
    fun _ => Subsingleton.elim _ _
  exact h.isEmbedding continuous_const continuous_const

lemma rotCover (p : Plane) :
    ∃ V : Set Plane, IsOpen V ∧ p ∈ V ∧ CoveredByRestrictedEmbeddings rotAct univ V 1 := by
  let R := radius p + 1
  have hR : 0 < R := by unfold R; linarith [rNonneg p]
  let f : ∀ i : Fin 2, (Fin i.val → ℝ) → Plane :=
    Fin.cases (fun _ => (0, 0)) (fun _ v => (R * (v ⟨0, Nat.zero_lt_succ _⟩ + 1), 0))
  refine ⟨{q | radius q < R}, isOpen_lt rCont continuous_const,
    show radius p < radius p + 1 by linarith, 2, Fin.val, f, ?_, ?_, ?_⟩
  · intro i
    omega
  · intro i
    fin_cases i
    · exact originEmbed
    · exact segEmbed hR
  · rintro q ⟨hq, _⟩
    change radius q < R at hq
    have h := polar q
    rcases (rNonneg q).eq_or_lt with he | he
    · refine ⟨0, 0, zeroDisk _, ?_⟩
      rw [← he] at h
      exact h
    · let v : Fin 1 → ℝ := fun _ => radius q / R - 1
      refine ⟨1, v, ?_, ?_⟩
      · change v ∈ OpenDisk 1
        simp [v, OpenDisk, abs_lt]
        constructor <;> linarith [div_pos he hR, (div_lt_one hR).mpr hq]
      · change q ∈ Orbit rotAct (segment R v)
        simpa [segment, v, mul_div_cancel₀ _ hR.ne'] using h

lemma rotMod (p : Plane) :
    HasSmoothModality rotAct univ p 1 ∧ HasRestrictedModality rotAct univ p 1 := by
  obtain ⟨V, ho, hp, hc⟩ := rotCover p
  refine ⟨⟨⟨V, ho, hp, weaken hc 1 (fun _ _ h _ => h)⟩, ?_⟩, ⟨⟨V, ho, hp, hc⟩, ?_⟩⟩
  · intro k hk W hw h
    have : k = 0 := by omega
    subst k
    exact rotLower hw h
  · intro k hk W hw h hcov
    exact rotLower hw h (weaken hcov 0 (fun _ _ hd _ => by omega))

lemma rsmooth : ContDiff ℝ (⊤ : ℕ∞) (fun tp : ℝ × Plane => rotAct tp.1 tp.2) := by
  unfold rotAct
  fun_prop

lemma rzero (p : Plane) : rotAct 0 p = p := by simp [rotAct]

lemma radd (s t : ℝ) (p : Plane) : rotAct (s + t) p = rotAct s (rotAct t p) := by
  simp only [rotAct, cos_add, sin_add, Prod.mk.injEq]
  constructor <;> ring

end
end Modality

open Modality

theorem OMA.solution : type_of% @OMA.S_mo_444232.main :=
  ⟨⟨ksmooth, kzero, kadd, stays⟩, torusMod, collision, noRestricted,
    rsmooth, rzero, radd, rotMod⟩
