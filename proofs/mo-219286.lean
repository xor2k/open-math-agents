import OMAStatements.S_mo_219286
import Mathlib

namespace OMA_Helpers
open Real

lemma zexp (x : ℝ) (n : ℤ) : Circle.exp x ^ n = Circle.exp (n * x) :=
  (Circle.exp_intCast_mul x n).symm

lemma const_of_exp {A : Type*} [TopologicalSpace A] [PreconnectedSpace A] {g : A → ℝ}
    (hg : Continuous g) (h : ∀ a, Circle.exp (g a) = 1) (a b : A) : g a = g b :=
  Circle.isCoveringMap_exp.const_of_comp hg (fun a b => by rw [h, h]) a b

lemma exp_surj (z : Circle) : ∃ x : ℝ, Circle.exp x = z := ⟨_, Circle.exp_arg z⟩

lemma exists_deg (f : C(Circle, Circle)) :
    ∃ (n : ℤ) (φ : C(Circle, ℝ)), ∀ z, f z = z ^ n * Circle.exp (φ z) := by
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (f.comp Circle.exp) 0 (Complex.arg (f (Circle.exp 0))) (by simp)
  have hF' : ∀ x, Circle.exp (F x) = f (Circle.exp x) := fun x => congrFun hF x
  have h1 : ∀ x, Circle.exp (F (x + 2 * π) - F x) = 1 := by
    intro x
    rw [Circle.exp_sub, hF', hF', Circle.exp_add_two_pi, div_self']
  have h2 := const_of_exp (g := fun x => F (x + 2 * π) - F x) (by fun_prop) h1
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 (h1 0)
  have h3 : ∀ x, F (x + 2 * π) = F x + n * (2 * π) := by
    intro x
    have := h2 x 0
    linarith
  have hp : Function.Periodic (fun x => F x - n * x) (2 * π) := by
    intro x
    simp only [h3]
    ring
  have hq : ∀ x : ℝ, (fun x => F x - n * x) (Complex.arg (Circle.exp x)) = F x - n * x := by
    intro x
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp x))
    rw [hm]
    exact hp.int_mul m x
  have hc : Continuous (fun z : Circle => (fun x => F x - n * x) (Complex.arg z)) := by
    rw [(Circle.isCoveringMap_exp.isQuotientMap (fun z => exp_surj z)).continuous_iff]
    have : (fun z : Circle => (fun x => F x - n * x) (Complex.arg z)) ∘ Circle.exp
        = fun x => F x - n * x := funext hq
    rw [this]
    fun_prop
  refine ⟨n, ⟨_, hc⟩, fun z => ?_⟩
  obtain ⟨x, rfl⟩ := exp_surj z
  have h4 : (⟨_, hc⟩ : C(Circle, ℝ)) (Circle.exp x) = F x - n * x := hq x
  rw [h4, zexp, ← Circle.exp_add, ← hF']
  congr 1
  ring

lemma deg_unique {n m : ℤ} {φ ψ : C(Circle, ℝ)}
    (h : ∀ z : Circle, z ^ n * Circle.exp (φ z) = z ^ m * Circle.exp (ψ z)) :
    n = m ∧ ∀ z w, φ z - ψ z = φ w - ψ w := by
  have hnm : n = m := by
    have h1 : ∀ x : ℝ, Circle.exp ((n * x + φ (Circle.exp x)) - (m * x + ψ (Circle.exp x))) = 1 := by
      intro x
      rw [Circle.exp_sub, Circle.exp_add, Circle.exp_add, ← zexp, ← zexp, h, div_self']
    have h2 := const_of_exp (by fun_prop) h1 (2 * π) 0
    simp only [Circle.exp_two_pi, Circle.exp_zero] at h2
    have h3 : ((n : ℝ) - m) * (2 * π) = 0 := by linarith
    have h4 : (n : ℝ) - m = 0 := by
      rcases mul_eq_zero.1 h3 with h | h
      · exact h
      · exact absurd h (by positivity)
    exact_mod_cast sub_eq_zero.1 h4
  subst hnm
  refine ⟨rfl, ?_⟩
  refine const_of_exp (g := fun z => φ z - ψ z) (by fun_prop) (fun z => ?_)
  rw [Circle.exp_sub, mul_left_cancel (h z), div_self']

lemma near (f : C(Circle, Circle)) : ∀ᶠ g : C(Circle, Circle) in nhds f,
    ∀ z, ((g z / f z : Circle) : ℂ) ∈ Complex.slitPlane := by
  have hU : IsOpen {w : Circle | (w : ℂ) ∈ Complex.slitPlane} :=
    Complex.isOpen_slitPlane.preimage continuous_subtype_val
  have hc : Continuous (fun g : C(Circle, Circle) => g / f) := by fun_prop
  have := (ContinuousMap.isOpen_setOfPred_mapsTo (X := Circle) isCompact_univ hU).preimage hc
  filter_upwards [this.mem_nhds (by intro z _; simp)] with g hg z
  exact hg (Set.mem_univ z)

lemma near_deg {f g : C(Circle, Circle)}
    (h : ∀ z, ((g z / f z : Circle) : ℂ) ∈ Complex.slitPlane) {n : ℤ} {φ : C(Circle, ℝ)}
    (hf : ∀ z, f z = z ^ n * Circle.exp (φ z)) :
    ∃ ψ : C(Circle, ℝ), (∀ z, g z = z ^ n * Circle.exp (ψ z)) ∧
      ∀ z, ψ z = φ z + Complex.arg (g z / f z : Circle) := by
  refine ⟨⟨fun z => φ z + Complex.arg (g z / f z : Circle), ?_⟩, fun z => ?_, fun z => rfl⟩
  · refine φ.continuous.add (continuous_iff_continuousAt.2 fun z => ?_)
    exact (Complex.continuousAt_arg (h z)).comp
      (f := fun z => ((g z / f z : Circle) : ℂ))
      (continuous_subtype_val.comp (by fun_prop : Continuous fun z => g z / f z)).continuousAt
  · change g z = z ^ n * Circle.exp (φ z + Complex.arg (g z / f z : Circle))
    rw [Circle.exp_add, Circle.exp_arg, ← mul_assoc, ← hf, mul_div_cancel]

lemma mono (φ : C(Circle, ℝ)) (n : ℤ) (hn : n * n = 1)
    (h : Function.Injective fun z : Circle => z ^ n * Circle.exp (φ z)) :
    StrictMono fun x : ℝ => x + φ (Circle.exp (n * x)) := by
  have hn' : (n : ℝ) * n = 1 := by exact_mod_cast hn
  have key : ∀ x : ℝ, Circle.exp (n * x) ^ n * Circle.exp (φ (Circle.exp (n * x)))
      = Circle.exp (x + φ (Circle.exp (n * x))) := by
    intro x
    rw [zexp, ← mul_assoc, hn', one_mul, Circle.exp_add]
  have inj : Function.Injective fun x : ℝ => x + φ (Circle.exp (n * x)) := by
    intro x y hxy
    simp only at hxy
    have : Circle.exp (n * x) = Circle.exp (n * y) := by
      apply h
      simp only [key, hxy]
    rw [this] at hxy
    linarith
  rcases Continuous.strictMono_of_inj (by fun_prop) inj with h | h
  · exact h
  · have := h (show (0:ℝ) < 2 * π by positivity)
    simp only [mul_zero, Circle.exp_int_mul_two_pi, Circle.exp_zero] at this
    have := Real.pi_pos
    linarith

lemma bij (φ : C(Circle, ℝ)) (n : ℤ) (hn : n * n = 1)
    (h : StrictMono fun x : ℝ => x + φ (Circle.exp (n * x))) :
    Function.Bijective fun z : Circle => z ^ n * Circle.exp (φ z) := by
  have hn' : (n : ℝ) * n = 1 := by exact_mod_cast hn
  have key : ∀ x : ℝ, Circle.exp (n * x) ^ n * Circle.exp (φ (Circle.exp (n * x)))
      = Circle.exp (x + φ (Circle.exp (n * x))) := by
    intro x
    rw [zexp, ← mul_assoc, hn', one_mul, Circle.exp_add]
  have sj : ∀ z : Circle, ∃ x : ℝ, Circle.exp (n * x) = z := by
    intro z
    obtain ⟨x, rfl⟩ := exp_surj z
    exact ⟨n * x, by rw [← mul_assoc, hn', one_mul]⟩
  constructor
  · intro z w hzw
    obtain ⟨x, rfl⟩ := sj z
    obtain ⟨y, rfl⟩ := sj w
    simp only [key] at hzw
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hzw
    have e : Circle.exp (n * (y + m * (2 * π))) = Circle.exp (n * y) := by
      refine Circle.exp_eq_exp.2 ⟨n * m, ?_⟩
      push_cast
      ring
    have : x = y + m * (2 * π) := by
      apply h.injective
      simp only [e]
      linarith
    rw [this, e]
  · intro w
    obtain ⟨s, rfl⟩ := exp_surj w
    obtain ⟨M, hM⟩ := (isCompact_range φ.continuous).isBounded.exists_norm_le
    have hM' : ∀ z, |φ z| ≤ M := fun z => hM _ ⟨z, rfl⟩
    have : s ∈ Set.range fun x : ℝ => x + φ (Circle.exp (n * x)) := by
      refine mem_range_of_exists_le_of_exists_ge (by fun_prop) ⟨s - M, ?_⟩ ⟨s + M, ?_⟩
      · have := (abs_le.1 (hM' (Circle.exp (n * (s - M))))).2
        linarith
      · have := (abs_le.1 (hM' (Circle.exp (n * (s + M))))).1
        linarith
    obtain ⟨x, hx⟩ := this
    refine ⟨Circle.exp (n * x), ?_⟩
    simp only at hx ⊢
    rw [key, hx]

noncomputable def nn (f : C(Circle, Circle)) : ℤ := (exists_deg f).choose
noncomputable def ph (f : C(Circle, Circle)) : C(Circle, ℝ) := (exists_deg f).choose_spec.choose
lemma spec (f : C(Circle, Circle)) : ∀ z, f z = z ^ nn f * Circle.exp (ph f z) :=
  (exists_deg f).choose_spec.choose_spec

noncomputable def dl (f : C(Circle, Circle)) (z : Circle) : ℝ := ph f 1 - ph f z

lemma nn_eq {f : C(Circle, Circle)} {n : ℤ} {φ : C(Circle, ℝ)}
    (h : ∀ z, f z = z ^ n * Circle.exp (φ z)) : nn f = n :=
  (deg_unique (fun z => (spec f z).symm.trans (h z))).1

lemma dl_eq {f : C(Circle, Circle)} {n : ℤ} {φ : C(Circle, ℝ)}
    (h : ∀ z, f z = z ^ n * Circle.exp (φ z)) (z : Circle) : dl f z = φ 1 - φ z := by
  have := (deg_unique (fun z => (spec f z).symm.trans (h z))).2 1 z
  unfold dl
  linarith

lemma dl_cont : Continuous fun p : C(Circle, Circle) × Circle => dl p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨f, z0⟩
  have h1 : ContinuousAt (fun p : C(Circle, Circle) × Circle =>
      (ph f 1 + Complex.arg (p.1 1 / f 1 : Circle)) -
        (ph f p.2 + Complex.arg (p.1 p.2 / f p.2 : Circle))) (f, z0) := by
    refine (continuousAt_const.add ?_).sub ((by fun_prop : ContinuousAt _ _).add ?_)
    · exact ContinuousAt.comp (f := fun p : C(Circle, Circle) × Circle =>
        ((p.1 1 / f 1 : Circle) : ℂ)) (Complex.continuousAt_arg (by simp))
        (continuous_subtype_val.comp (by fun_prop :
          Continuous fun p : C(Circle, Circle) × Circle => p.1 1 / f 1)).continuousAt
    · exact ContinuousAt.comp (f := fun p : C(Circle, Circle) × Circle =>
        ((p.1 p.2 / f p.2 : Circle) : ℂ)) (Complex.continuousAt_arg (by simp))
        (continuous_subtype_val.comp (by fun_prop :
          Continuous fun p : C(Circle, Circle) × Circle => p.1 p.2 / f p.2)).continuousAt
  refine h1.congr ?_
  filter_upwards [(continuous_fst.tendsto (f, z0)).eventually (near f)] with p hp
  obtain ⟨ψ, h2, h3⟩ := near_deg hp (spec f)
  rw [dl_eq h2, h3, h3]

noncomputable def HH : C(unitInterval × C(Circle, Circle), C(Circle, Circle)) where
  toFun p := ⟨fun z => p.2 z * Circle.exp (p.1 * dl p.2 z), by
    have : Continuous fun z => dl p.2 z := dl_cont.comp (by fun_prop : Continuous fun z => (p.2, z))
    fun_prop⟩
  continuous_toFun := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have : Continuous fun q : (unitInterval × C(Circle, Circle)) × Circle => dl q.1.2 q.2 :=
      dl_cont.comp (by fun_prop : Continuous fun q : (unitInterval × C(Circle, Circle)) × Circle =>
        (q.1.2, q.2))
    change Continuous fun q : (unitInterval × C(Circle, Circle)) × Circle =>
      q.1.2 q.2 * Circle.exp (q.1.1 * dl q.1.2 q.2)
    fun_prop

lemma HH_apply (t : unitInterval) (f : C(Circle, Circle)) (z : Circle) :
    HH (t, f) z = f z * Circle.exp (t * dl f z) := rfl

lemma HH_zero (f : C(Circle, Circle)) : HH (0, f) = f := by
  ext z; simp [HH_apply]

lemma HH_homotopic (t : unitInterval) (f : C(Circle, Circle)) : (HH (t, f)).Homotopic f := by
  refine ContinuousMap.Homotopic.symm ⟨⟨⟨fun p => HH (p.1 * t, f) p.2, ?_⟩, ?_, ?_⟩⟩
  · have := HH.continuous
    fun_prop
  · intro z; simp [HH_zero]
  · intro z; simp

lemma nn_const {f g : C(Circle, Circle)} (h : f.Homotopic g) : nn f = nn g := by
  obtain ⟨H⟩ := h
  have hl : IsLocallyConstant nn := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro f
    filter_upwards [near f] with g hg
    obtain ⟨ψ, h2, -⟩ := near_deg hg (spec f)
    exact nn_eq h2
  have := PreconnectedSpace.constant (inferInstance : PreconnectedSpace unitInterval)
    (hl.continuous.comp H.curry.continuous) (x := 0) (y := 1)
  have h0 : H.curry 0 = f := by ext z; simp
  have h1 : H.curry 1 = g := by ext z; simp
  simpa [h0, h1] using this

lemma nn_sq {f : C(Circle, Circle)} (h : f ∈ OMA.S_mo_219286.homotopyEquivalences) :
    nn f * nn f = 1 := by
  obtain ⟨g, h1, -⟩ := h
  have h2 : nn (f.comp g) = nn g * nn f := by
    refine nn_eq (φ := ⟨fun z => nn f * ph g z + ph f (g z), by fun_prop⟩) fun z => ?_
    change f (g z) = z ^ (nn g * nn f) * Circle.exp (nn f * ph g z + ph f (g z))
    rw [spec f (g z), Circle.exp_add, ← zexp, ← mul_assoc, zpow_mul, ← mul_zpow, ← spec g z]
  have h3 : nn (ContinuousMap.id Circle) = 1 := nn_eq (φ := 0) fun z => by simp
  rw [nn_const h1, h3] at h2
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' h2.symm with h | h <;> simp [h.2]

lemma iso_iff (f : C(Circle, Circle)) : f ∈ OMA.S_mo_219286.isometries ↔
    ∃ (n : ℤ) (a : ℝ), n * n = 1 ∧ ∀ z, f z = z ^ n * Circle.exp a := by
  constructor
  · rintro ⟨c, h⟩
    obtain ⟨a, rfl⟩ := exp_surj c
    rcases h with h | h
    · exact ⟨1, a, rfl, fun z => by rw [h, zpow_one, mul_comm]⟩
    · exact ⟨-1, a, rfl, fun z => by rw [h, zpow_neg_one, mul_comm]⟩
  · rintro ⟨n, a, hn, h⟩
    refine ⟨Circle.exp a, ?_⟩
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hn with rfl | rfl
    · exact .inl fun z => by rw [h, zpow_one, mul_comm]
    · exact .inr fun z => by rw [h, zpow_neg_one, mul_comm]

lemma iso_homeo : OMA.S_mo_219286.isometries ⊆ OMA.S_mo_219286.homeomorphisms := by
  intro f hf
  obtain ⟨n, a, hn, h⟩ := (iso_iff f).1 hf
  have := bij (.const _ a) n hn (fun x y hxy => by simpa using hxy)
  change Function.Bijective f
  rwa [show (f : Circle → Circle) = _ from funext h]

lemma homeo_he : OMA.S_mo_219286.homeomorphisms ⊆ OMA.S_mo_219286.homotopyEquivalences := by
  intro f hf
  let e : Circle ≃ₜ Circle :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf) f.continuous
  have h1 : f.comp ⟨e.symm, e.symm.continuous⟩ = ContinuousMap.id Circle :=
    ContinuousMap.ext fun z => e.apply_symm_apply z
  have h2 : (⟨e.symm, e.symm.continuous⟩ : C(Circle, Circle)).comp f = ContinuousMap.id Circle :=
    ContinuousMap.ext fun z => e.symm_apply_apply z
  exact ⟨⟨e.symm, e.symm.continuous⟩, h1 ▸ .refl _, h2 ▸ .refl _⟩

lemma HH_he (t : unitInterval) {f : C(Circle, Circle)}
    (hf : f ∈ OMA.S_mo_219286.homotopyEquivalences) :
    HH (t, f) ∈ OMA.S_mo_219286.homotopyEquivalences := by
  obtain ⟨g, h1, h2⟩ := hf
  exact ⟨g, ((HH_homotopic t f).comp (.refl g)).trans h1,
    ((ContinuousMap.Homotopic.refl g).comp (HH_homotopic t f)).trans h2⟩

lemma HH_one {f : C(Circle, Circle)}
    (hf : f ∈ OMA.S_mo_219286.homotopyEquivalences) :
    HH (1, f) ∈ OMA.S_mo_219286.isometries := by
  refine (iso_iff _).2 ⟨nn f, ph f 1, nn_sq hf, fun z => ?_⟩
  rw [HH_apply, spec f z, mul_assoc, ← Circle.exp_add]
  congr 2
  simp [dl]

lemma HH_iso (t : unitInterval) {f : C(Circle, Circle)}
    (hf : f ∈ OMA.S_mo_219286.isometries) : HH (t, f) = f := by
  obtain ⟨n, a, hn, h⟩ := (iso_iff f).1 hf
  refine ContinuousMap.ext fun z => ?_
  rw [HH_apply, dl_eq (φ := .const _ a) h]
  simp

lemma HH_homeo (t : unitInterval) {f : C(Circle, Circle)}
    (hf : f ∈ OMA.S_mo_219286.homeomorphisms) :
    HH (t, f) ∈ OMA.S_mo_219286.homeomorphisms := by
  have hn := nn_sq (homeo_he hf)
  have hi : Function.Injective fun z : Circle => z ^ nn f * Circle.exp (ph f z) := by
    intro z w hzw
    simp only [← spec f] at hzw
    exact hf.1 hzw
  have hm := mono (ph f) (nn f) hn hi
  have := bij ⟨fun z => ph f z + t * (ph f 1 - ph f z), by fun_prop⟩ (nn f) hn (by
    intro x y hxy
    have h1 := hm hxy
    simp only [ContinuousMap.coe_mk] at h1 ⊢
    have h2 := t.2.1
    have h3 := t.2.2
    rcases h2.eq_or_lt with h | h
    · rw [← h]; linarith
    · nlinarith [mul_pos h (sub_pos.2 hxy), mul_nonneg (sub_nonneg.2 h3) (sub_pos.2 h1).le])
  have e : (HH (t, f) : Circle → Circle) =
      fun z => z ^ nn f * Circle.exp (ph f z + t * (ph f 1 - ph f z)) := funext fun z => by
    rw [HH_apply, spec f z, mul_assoc, ← Circle.exp_add, dl]
  change Function.Bijective (HH (t, f))
  rw [e]
  exact this

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_219286.main := by
  have hc := HH.continuous
  refine ⟨iso_homeo, homeo_he, ⟨⟨fun p => ⟨HH (p.1, p.2), HH_he p.1 p.2.2⟩, by fun_prop⟩,
    fun f => Subtype.ext (HH_zero f), fun f => HH_one f.2, fun t f hf => Subtype.ext (HH_iso t hf),
    fun t f hf => HH_homeo t hf⟩, ?_⟩
  refine ⟨⟨⟨fun f => ⟨f, homeo_he f.2⟩, by fun_prop⟩,
    ⟨fun f => ⟨HH (1, f), iso_homeo (HH_one f.2)⟩, by fun_prop⟩, ?_, ?_⟩, fun f => rfl⟩
  · refine ContinuousMap.Homotopic.symm
      ⟨⟨⟨fun p => ⟨HH (p.1, p.2), HH_homeo p.1 p.2.2⟩, by fun_prop⟩, ?_, ?_⟩⟩
    · intro f; exact Subtype.ext (HH_zero f)
    · intro f; rfl
  · refine ContinuousMap.Homotopic.symm
      ⟨⟨⟨fun p => ⟨HH (p.1, p.2), HH_he p.1 p.2.2⟩, by fun_prop⟩, ?_, ?_⟩⟩
    · intro f; exact Subtype.ext (HH_zero f)
    · intro f; rfl
