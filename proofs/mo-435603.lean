import OMAStatements.S_mo_435603

open OMA.S_mo_435603
open Filter
open scoped Topology

namespace OMA.Mo435603Proof

def ReturnJet (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, (∀ᶠ z in 𝓝 (1 : ℝ), HasDerivAt f (g z) z) ∧
    g 1 = a ∧ HasDerivAt g b 1

lemma ReturnJet.first {f : ℝ → ℝ} {a b : ℝ} (h : ReturnJet f a b) :
    HasDerivAt f a 1 := by
  rcases h with ⟨g, hg, ha, _⟩
  have hh : HasDerivAt f (g 1) 1 := hg.self_of_nhds
  rwa [ha] at hh

lemma ReturnJet.second {f : ℝ → ℝ} {a b : ℝ} (h : ReturnJet f a b) :
    HasDerivAt (deriv f) b 1 := by
  rcases h with ⟨g, hg, _, hb⟩
  apply hb.congr_of_eventuallyEq
  exact hg.mono (fun _ hz => hz.deriv)

lemma ReturnJet.congr {f g : ℝ → ℝ} {a b c d : ℝ}
    (h : ReturnJet f a b) (hfg : f = g) (ha : a = c) (hb : b = d) :
    ReturnJet g c d := by
  subst g
  subst c
  subst d
  exact h

lemma jet_const (c : ℝ) : ReturnJet (fun _ => c) 0 0 := by
  exact ⟨fun _ => 0, Filter.Eventually.of_forall (fun z => hasDerivAt_const z c),
    rfl, hasDerivAt_const (1 : ℝ) (0 : ℝ)⟩

lemma jet_id : ReturnJet (fun z : ℝ => z) 1 0 := by
  exact ⟨fun _ => 1, Filter.Eventually.of_forall (fun z => hasDerivAt_id' z),
    rfl, hasDerivAt_const (1 : ℝ) (1 : ℝ)⟩

lemma ReturnJet.add {f g : ℝ → ℝ} {a b c d : ℝ}
    (hf : ReturnJet f a b) (hg : ReturnJet g c d) :
    ReturnJet (fun z => f z + g z) (a + c) (b + d) := by
  rcases hf with ⟨u, hu, hua, hub⟩
  rcases hg with ⟨v, hv, hva, hvb⟩
  refine ⟨fun z => u z + v z, ?_, ?_, hub.add hvb⟩
  · filter_upwards [hu, hv] with z hzu hzv
    exact hzu.add hzv
  · change u 1 + v 1 = a + c
    rw [hua, hva]

lemma ReturnJet.constSub {f : ℝ → ℝ} {a b : ℝ}
    (hf : ReturnJet f a b) (c : ℝ) :
    ReturnJet (fun z => c - f z) (-a) (-b) := by
  rcases hf with ⟨u, hu, hua, hub⟩
  refine ⟨fun z => -u z, hu.mono (fun _ hz => hz.const_sub c), ?_, hub.neg⟩
  change -u 1 = -a
  rw [hua]

lemma ReturnJet.constMul {f : ℝ → ℝ} {a b : ℝ}
    (hf : ReturnJet f a b) (c : ℝ) :
    ReturnJet (fun z => c * f z) (c * a) (c * b) := by
  rcases hf with ⟨u, hu, hua, hub⟩
  refine ⟨fun z => c * u z, hu.mono (fun _ hz => hz.const_mul c), ?_, hub.const_mul c⟩
  change c * u 1 = c * a
  rw [hua]

lemma ReturnJet.mul {f g : ℝ → ℝ} {a b c d : ℝ}
    (hf : ReturnJet f a b) (hg : ReturnJet g c d) :
    ReturnJet (fun z => f z * g z)
      (a * g 1 + f 1 * c) (b * g 1 + 2 * a * c + f 1 * d) := by
  have hf₁ := hf.first
  have hg₁ := hg.first
  rcases hf with ⟨u, hu, hua, hub⟩
  rcases hg with ⟨v, hv, hva, hvb⟩
  refine ⟨fun z => u z * g z + f z * v z, ?_, ?_, ?_⟩
  · filter_upwards [hu, hv] with z hzu hzv
    exact hzu.mul hzv
  · change u 1 * g 1 + f 1 * v 1 = a * g 1 + f 1 * c
    rw [hua, hva]
  · apply ((hub.mul hg₁).add (hf₁.mul hvb)).congr_deriv
    change b * g 1 + u 1 * c + (a * v 1 + f 1 * d) =
      b * g 1 + 2 * a * c + f 1 * d
    rw [hua, hva]
    ring

lemma ReturnJet.invAtOne {f : ℝ → ℝ} {a b : ℝ}
    (hf : ReturnJet f a b) (hval : f 1 = 1) :
    ReturnJet (fun z => (f z)⁻¹) (-a) (2 * a^2 - b) := by
  have hf₁ := hf.first
  have hn : f 1 ≠ 0 := by rw [hval]; exact one_ne_zero
  have hnear : ∀ᶠ z in 𝓝 (1 : ℝ), f z ≠ 0 :=
    hf₁.continuousAt.eventually_ne hn
  have hr : HasDerivAt (fun z => (f z)⁻¹) (-a) 1 := by
    change HasDerivAt f⁻¹ (-a) 1
    simpa only [hval, one_pow, div_one] using hf₁.inv hn
  rcases hf with ⟨u, hu, hua, hub⟩
  refine ⟨fun z => -u z * ((f z)⁻¹)^2, ?_, ?_, ?_⟩
  · filter_upwards [hu, hnear] with z hz hnz
    change HasDerivAt f⁻¹ (-u z * ((f z)⁻¹)^2) z
    simpa only [div_eq_mul_inv, inv_pow] using hz.inv hnz
  · change -u 1 * ((f 1)⁻¹)^2 = -a
    rw [hua, hval, inv_one, one_pow, mul_one]
  · have hs : HasDerivAt (fun z => ((f z)⁻¹)^2) (-a + -a) 1 := by
      simp only [pow_two]
      change HasDerivAt ((fun z => (f z)⁻¹) * fun z => (f z)⁻¹) (-a + -a) 1
      simpa only [hval, inv_one, mul_one, one_mul] using hr.mul hr
    apply (hub.neg.mul hs).congr_deriv
    change -b * ((f 1)⁻¹)^2 + (-u 1) * (-a + -a) = 2 * a^2 - b
    rw [hua, hval, inv_one, one_pow]
    ring

noncomputable def momentWeight : Forest → ℝ
  | .nil => 0
  | .cons k s =>
      momentWeight k + (8 * (count k : ℝ)^2 + 8 * (count k : ℝ) + 4) + momentWeight s

lemma branchSum_one (f : Forest) : branchSum f 1 = (width f : ℝ) := by
  induction f with
  | nil => simp only [branchSum, width, Nat.cast_zero]
  | cons k s hk hs =>
    have hd : (width k : ℝ) + 1 + (-1) * (1 * branchSum k 1) = 1 := by
      rw [hk]
      ring
    simp only [branchSum, hd, inv_one, mul_one, hs, width, Nat.cast_add, Nat.cast_one]

lemma forest_jet (f : Forest) :
    ReturnJet (fun z => z * branchSum f z) (2 * (count f : ℝ))
      (momentWeight f - 2 * (count f : ℝ)) := by
  induction f with
  | nil =>
    simpa only [branchSum, count, momentWeight, Nat.cast_zero, mul_zero, sub_zero]
      using jet_const 0
  | cons k s hk hs =>
    let den : ℝ → ℝ := fun z => (width k : ℝ) + 1 - z * branchSum k z
    have hden : den 1 = 1 := by
      change (width k : ℝ) + 1 - 1 * branchSum k 1 = 1
      rw [branchSum_one]
      ring
    have hjden : ReturnJet den (-(2 * (count k : ℝ)))
        (-(momentWeight k - 2 * (count k : ℝ))) :=
      hk.constSub ((width k : ℝ) + 1)
    have hsq : ReturnJet (fun z : ℝ => z * z) 2 2 := by
      refine (jet_id.mul jet_id).congr rfl ?_ ?_ <;> norm_num
    have h := (hsq.mul (hjden.invAtOne hden)).add hs
    refine h.congr ?_ ?_ ?_
    · funext z
      simp only [branchSum, den, sub_eq_add_neg, neg_one_mul, mul_add, mul_assoc]
    · simp only [hden, inv_one, mul_one, one_mul, count, Nat.cast_add, Nat.cast_one]
      ring
    · simp only [hden, inv_one, mul_one, one_mul, count, momentWeight,
        Nat.cast_add, Nat.cast_one]
      ring

lemma width_mul_secondMoment (f : Forest) (hw : 0 < width f) :
    (width f : ℝ) * secondMoment f = momentWeight f := by
  have h := (forest_jet f).constMul (1 / (width f : ℝ))
  have hs : HasDerivAt (returnGen f)
      ((1 / (width f : ℝ)) * (2 * (count f : ℝ))) 1 := h.first
  have ht : HasDerivAt (deriv (returnGen f))
      ((1 / (width f : ℝ)) * (momentWeight f - 2 * (count f : ℝ))) 1 := h.second
  have hd : (width f : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt hw)
  unfold secondMoment
  rw [hs.deriv, ht.deriv, ← mul_add, ← mul_assoc, one_div, mul_inv_cancel₀ hd,
    one_mul, sub_add_cancel]

noncomputable def momentBound (x : ℝ) : ℝ := (8 * x^3 + 4 * x) / 3

lemma momentBound_succ (x : ℝ) :
    momentBound (x + 1) = momentBound x + (8 * x^2 + 8 * x + 4) := by
  unfold momentBound
  ring

lemma momentBound_add (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    momentBound x + momentBound y ≤ momentBound (x + y) := by
  have h : momentBound (x + y) = momentBound x + momentBound y + 8 * x * y * (x + y) := by
    unfold momentBound
    ring
  have hn : 0 ≤ 8 * x * y * (x + y) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hx) hy) (add_nonneg hx hy)
  rw [h]
  simpa only [add_zero] using add_le_add (le_refl (momentBound x + momentBound y)) hn

lemma momentWeight_le (f : Forest) : momentWeight f ≤ momentBound (count f : ℝ) := by
  induction f with
  | nil => norm_num [momentWeight, momentBound, count]
  | cons k s hk hs =>
    simp only [momentWeight, count, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ momentBound (count k : ℝ) + (8 * (count k : ℝ)^2 + 8 * (count k : ℝ) + 4) +
          momentBound (count s : ℝ) :=
        add_le_add (add_le_add hk (le_refl _)) hs
      _ = momentBound ((count k : ℝ) + 1) + momentBound (count s : ℝ) := by
        rw [momentBound_succ]
      _ ≤ _ := momentBound_add _ _ (by positivity) (by positivity)

lemma path_data (m : ℕ) : count (path m) = m ∧ momentWeight (path m) = momentBound (m : ℝ) := by
  induction m with
  | zero => norm_num [path, count, momentWeight, momentBound]
  | succ m ih =>
    rcases ih with ⟨hc, hm⟩
    constructor
    · change count (Forest.cons (path m) Forest.nil) = m.succ
      simp only [count, hc, Nat.add_zero, Nat.succ_eq_add_one]
    · change momentWeight (Forest.cons (path m) Forest.nil) = momentBound (m.succ : ℝ)
      simp only [momentWeight, hc, hm, add_zero, Nat.cast_succ, momentBound_succ]

end OMA.Mo435603Proof

open OMA.Mo435603Proof

theorem OMA.solution : type_of% @OMA.S_mo_435603.main := by
  constructor
  · intro f hf
    rw [width_mul_secondMoment f hf]
    exact momentWeight_le f
  · intro m hm
    cases m with
    | zero => omega
    | succ m =>
      have hw : width (path m.succ) = 1 := rfl
      have hwpos : 0 < width (path m.succ) := by norm_num [hw]
      have h := width_mul_secondMoment (path m.succ) hwpos
      rw [hw, Nat.cast_one, one_mul] at h
      exact h.trans (path_data m.succ).2
