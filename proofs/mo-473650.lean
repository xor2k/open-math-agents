import OMAStatements.S_mo_473650
import Mathlib

namespace OMA_H_S
open OMA.S_mo_473650 Filter Topology

lemma nexp (t : ℝ) : ‖Complex.exp ((t:ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I t

lemma flow_sph (p q : ℕ) (θ : ℝ) (x : ℂ × ℂ) (h : x ∈ sphere3) : milnorFlow p q θ x ∈ sphere3 := by
  unfold sphere3 milnorFlow at *
  simp only [Set.mem_setOf_eq, norm_mul, nexp, one_mul]
  exact h

lemma flow_f (p q : ℕ) (θ : ℝ) (x : ℂ × ℂ) :
    (milnorFlow p q θ x).1 ^ p + (milnorFlow p q θ x).2 ^ q =
      Complex.exp ((((p:ℝ)*q*θ : ℝ) : ℂ) * Complex.I) * (x.1 ^ p + x.2 ^ q) := by
  unfold milnorFlow
  simp only [mul_pow, ← Complex.exp_nat_mul]
  rw [mul_add]
  congr 3
  · push_cast; ring
  · push_cast; ring

lemma flow_map (p q : ℕ) (θ : ℝ) (x : ℂ × ℂ) :
    milnorMap p q (milnorFlow p q θ x) =
      Complex.exp ((((p:ℝ)*q*θ : ℝ) : ℂ) * Complex.I) * milnorMap p q x := by
  unfold milnorMap
  rw [flow_f, norm_mul, nexp, one_mul, mul_div_assoc]

lemma flow_ne (p q : ℕ) (θ : ℝ) (x : ℂ × ℂ) (h : x.1 ^ p + x.2 ^ q ≠ 0) :
    (milnorFlow p q θ x).1 ^ p + (milnorFlow p q θ x).2 ^ q ≠ 0 := by
  rw [flow_f]
  exact mul_ne_zero (Complex.exp_ne_zero _) h

lemma flow_add (p q : ℕ) (a b : ℝ) (x : ℂ × ℂ) :
    milnorFlow p q a (milnorFlow p q b x) = milnorFlow p q (a+b) x := by
  unfold milnorFlow
  simp only [← mul_assoc, ← Complex.exp_add]
  apply Prod.ext
  · simp only; congr 2; push_cast; ring
  · simp only; congr 2; push_cast; ring

lemma flow_zero (p q : ℕ) (x : ℂ × ℂ) : milnorFlow p q 0 x = x := by
  simp [milnorFlow]

lemma mem_diff (p q : ℕ) (x : ℂ × ℂ) :
    x ∈ sphere3 \ torusKnot p q ↔ x ∈ sphere3 ∧ x.1 ^ p + x.2 ^ q ≠ 0 := by
  unfold torusKnot
  simp only [Set.mem_diff, Set.mem_setOf_eq, not_and]
  exact ⟨fun h => ⟨h.1, h.2 h.1⟩, fun h => ⟨h.1, fun _ => h.2⟩⟩

lemma norm_map (p q : ℕ) (x : ℂ × ℂ) (h : x.1 ^ p + x.2 ^ q ≠ 0) : ‖milnorMap p q x‖ = 1 := by
  unfold milnorMap
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self (norm_ne_zero_iff.mpr h)]

lemma lam (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) :
    ∃ l : ℝ, 0 < l ∧ (l^q)^2 * a + (l^p)^2 * b = 1 ∧
      min 1 (Real.sqrt (a+b))⁻¹ ≤ l ∧ l ≤ max 1 (Real.sqrt (a+b))⁻¹ := by
  set s := Real.sqrt (a+b) with hs
  have s0 : 0 < s := Real.sqrt_pos.mpr hab
  have s2 : s^2 = a + b := Real.sq_sqrt hab.le
  have up : ∀ l : ℝ, 1 ≤ l → l^2*(a+b) ≤ (l^q)^2 * a + (l^p)^2 * b := by
    intro l hl
    have h1 : l ≤ l^q := le_self_pow₀ hl (by omega)
    have h2 : l ≤ l^p := le_self_pow₀ hl (by omega)
    rw [mul_add]
    have l0 : 0 ≤ l := by linarith
    gcongr
  have dn : ∀ l : ℝ, 0 ≤ l → l ≤ 1 → (l^q)^2 * a + (l^p)^2 * b ≤ l^2*(a+b) := by
    intro l l0 hl
    have h1 : l^q ≤ l := pow_le_of_le_one l0 hl (by omega)
    have h2 : l^p ≤ l := pow_le_of_le_one l0 hl (by omega)
    rw [mul_add]
    gcongr
  have R1 : (1:ℝ) ≤ max 1 s⁻¹ := le_max_left _ _
  have hR : 1 ≤ ((max 1 s⁻¹)^q)^2 * a + ((max 1 s⁻¹)^p)^2 * b := by
    refine le_trans ?_ (up _ R1)
    have : 1 ≤ max 1 s⁻¹ * s := by
      have := mul_le_mul_of_nonneg_right (le_max_right 1 s⁻¹) s0.le
      rwa [inv_mul_cancel₀ s0.ne'] at this
    rw [← s2, ← mul_pow]
    exact one_le_pow₀ this
  have cont : Continuous (fun l : ℝ => (l^q)^2 * a + (l^p)^2 * b) := by fun_prop
  have h0 : ((0:ℝ)^q)^2 * a + ((0:ℝ)^p)^2 * b = 0 := by
    simp [zero_pow (by omega : p ≠ 0), zero_pow (by omega : q ≠ 0)]
  have := intermediate_value_Icc (f := fun l : ℝ => (l^q)^2 * a + (l^p)^2 * b)
    (le_trans zero_le_one R1) cont.continuousOn
  obtain ⟨l, hl, e⟩ := this (show (1:ℝ) ∈ Set.Icc _ _ from ⟨by simp only [h0]; norm_num, hR⟩)
  simp only at e
  have lpos : 0 < l := by
    rcases hl.1.lt_or_eq with h | h
    · exact h
    · rw [← h, h0] at e; norm_num at e
  refine ⟨l, lpos, e, ?_, ?_⟩
  · rcases le_total l 1 with h | h
    · refine le_trans (min_le_right _ _) ?_
      have := dn l lpos.le h
      rw [e, ← s2, ← mul_pow] at this
      have h3 : 1 ≤ l * s := (one_le_sq_iff₀ (mul_nonneg lpos.le s0.le)).mp this
      rw [inv_eq_one_div, div_le_iff₀ s0]
      exact h3
    · exact le_trans (min_le_left _ _) h
  · rcases le_total l 1 with h | h
    · exact le_trans h (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      have := up l h
      rw [e, ← s2, ← mul_pow] at this
      have h3 : l * s ≤ 1 := (sq_le_one_iff₀ (mul_nonneg lpos.le s0.le)).mp this
      rw [inv_eq_one_div, le_div_iff₀ s0]
      exact h3

lemma clos (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (u : ℂ) (hu : ‖u‖ = 1) :
    closure (milnorFiber p q u) = milnorFiber p q u ∪ torusKnot p q := by
  apply Set.Subset.antisymm
  · have hc : IsClosed {x : ℂ × ℂ | ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 = 1 ∧
        x.1 ^ p + x.2 ^ q = (‖x.1 ^ p + x.2 ^ q‖ : ℂ) * u} := by
      apply IsClosed.and
      · exact isClosed_eq (by fun_prop) continuous_const
      · exact isClosed_eq (by fun_prop) (by fun_prop)
    have sub : milnorFiber p q u ⊆ {x : ℂ × ℂ | ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 = 1 ∧
        x.1 ^ p + x.2 ^ q = (‖x.1 ^ p + x.2 ^ q‖ : ℂ) * u} := by
      rintro x ⟨h1, h2, h3⟩
      refine ⟨h1, ?_⟩
      rw [← h3]
      unfold milnorMap
      rw [mul_div_cancel₀]
      exact_mod_cast norm_ne_zero_iff.mpr h2
    intro x hx
    obtain ⟨h1, h2⟩ := closure_minimal sub hc hx
    by_cases h : x.1 ^ p + x.2 ^ q = 0
    · exact Or.inr ⟨h1, h⟩
    · refine Or.inl ⟨h1, h, ?_⟩
      unfold milnorMap
      rw [div_eq_iff (by exact_mod_cast norm_ne_zero_iff.mpr h), mul_comm]
      exact h2
  · apply Set.union_subset subset_closure
    rintro ⟨z, w⟩ ⟨hs, hf⟩
    change ‖z‖ ^ 2 + ‖w‖ ^ 2 = 1 at hs
    change z ^ p + w ^ q = 0 at hf
    have hz : z ≠ 0 := by
      intro h
      subst h
      rw [zero_pow (by omega), zero_add] at hf
      have : w = 0 := pow_eq_zero_iff (by omega : q ≠ 0) |>.mp hf
      subst this
      simp at hs
    set c := u / z^p with hc
    let r : ℕ → ℝ := fun n => 1/((n:ℝ)+1)
    let α : ℕ → ℂ := fun n => (1 + (r n : ℂ) * c) ^ ((p:ℂ)⁻¹)
    have rpos : ∀ n, 0 < r n := fun n => by positivity
    have rt : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have αp : ∀ n, α n ^ p = 1 + (r n : ℂ) * c := fun n =>
      Complex.cpow_nat_inv_pow _ (by omega)
    have αt : Tendsto α atTop (𝓝 1) := by
      have h1 : Tendsto (fun n => 1 + (r n : ℂ) * c) atTop (𝓝 1) := by
        have := ((Complex.continuous_ofReal.tendsto 0).comp rt).mul_const c
        simpa using this.const_add 1
      have h2 := (continuousAt_cpow_const (a := (1:ℂ)) (b := (p:ℂ)⁻¹) Complex.one_mem_slitPlane).tendsto.comp h1
      rw [Complex.one_cpow] at h2
      exact h2
    let N : ℕ → ℝ := fun n => ‖α n * z‖^2 + ‖w‖^2
    have Nt : Tendsto N atTop (𝓝 1) := by
      have := (((αt.mul_const z).norm).pow 2).add_const (‖w‖^2)
      rw [one_mul, hs] at this
      exact this
    have Npos : ∀ n, 0 < N n := by
      intro n
      have : α n ≠ 0 ∨ w ≠ 0 := by
        by_cases hw : w = 0
        · subst hw
          rw [zero_pow (by omega), add_zero] at hf
          exact absurd (pow_eq_zero_iff (by omega : p ≠ 0) |>.mp hf) hz
        · exact Or.inr hw
      rcases this with h | h
      · have : 0 < ‖α n * z‖ := norm_pos_iff.mpr (mul_ne_zero h hz)
        positivity
      · have : 0 < ‖w‖ := norm_pos_iff.mpr h
        positivity
    have ex := fun n => lam p q hp hq (‖α n * z‖^2) (‖w‖^2) (sq_nonneg _) (sq_nonneg _) (Npos n)
    choose l lpos le lb ub using ex
    have st : Tendsto (fun n => (Real.sqrt (N n))⁻¹) atTop (𝓝 1) := by
      have := (Nt.sqrt).inv₀ (by simp)
      simpa using this
    have lt : Tendsto l atTop (𝓝 1) := by
      have h1 := (tendsto_const_nhds (x := (1:ℝ))).min st
      have h2 := (tendsto_const_nhds (x := (1:ℝ))).max st
      rw [min_self] at h1
      rw [max_self] at h2
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2 lb ub
    have lc : Tendsto (fun n => (l n : ℂ)) atTop (𝓝 1) := by
      have := (Complex.continuous_ofReal.tendsto 1).comp lt
      simpa [Function.comp_def] using this
    let y : ℕ → ℂ × ℂ := fun n => ((l n : ℂ)^q * (α n * z), (l n : ℂ)^p * w)
    apply mem_closure_of_tendsto (f := y) (b := atTop)
    · have h1 := (lc.pow q).mul (αt.mul_const z)
      have h2 := (lc.pow p).mul_const w
      simp only [one_pow, one_mul] at h1 h2
      exact h1.prodMk_nhds h2
    · refine Eventually.of_forall (fun n => ?_)
      have fy : (y n).1 ^ p + (y n).2 ^ q = ((l n ^ (p*q) * r n : ℝ) : ℂ) * u := by
        have hcz : z^p * c = u := by
          rw [hc, mul_div_cancel₀]
          exact pow_ne_zero _ hz
        have hw : w^q = - z^p := by linear_combination hf
        simp only [y, mul_pow, ← pow_mul, αp, hw, Nat.mul_comm q p]
        push_cast
        linear_combination ((l n : ℂ)^(p*q) * (r n : ℂ)) * hcz
      have pos : 0 < l n ^ (p*q) * r n := mul_pos (pow_pos (lpos n) _) (rpos n)
      have nf : ‖(y n).1 ^ p + (y n).2 ^ q‖ = l n ^ (p*q) * r n := by
        rw [fy, norm_mul, hu, mul_one, Complex.norm_real, Real.norm_of_nonneg pos.le]
      have ne : (y n).1 ^ p + (y n).2 ^ q ≠ 0 := by
        rw [← norm_ne_zero_iff, nf]; exact pos.ne'
      refine ⟨?_, ne, ?_⟩
      · have nl : ‖(l n : ℂ)‖ = l n := by
          rw [Complex.norm_real, Real.norm_of_nonneg (lpos n).le]
        change ‖(l n : ℂ)^q * (α n * z)‖^2 + ‖(l n : ℂ)^p * w‖^2 = 1
        rw [norm_mul, norm_mul ((l n : ℂ)^p), norm_pow, norm_pow, nl, mul_pow, mul_pow]
        exact le n
      · unfold milnorMap
        rw [nf, fy, mul_div_cancel_left₀]
        exact_mod_cast pos.ne'

end OMA_H_S

open OMA.S_mo_473650 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_473650.main := by
  refine ⟨?_, ?_⟩
  swap
  · intro X p q n h u
    constructor
    · ext x
      simp [h]
    · intro a _ b _ hab
      exact Set.disjoint_left.mpr (fun x hx hy => hab (by
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx hy
        rw [← hx, ← hy]))
  intro p q hp hq
  have pq0 : (p:ℝ) * q ≠ 0 := by
    have : (0:ℝ) < p := by exact_mod_cast hp
    have : (0:ℝ) < q := by exact_mod_cast hq
    positivity
  have cancel : ∀ θ : ℝ, (p:ℝ) * q * (θ / ((p:ℝ)*q)) = θ := fun θ => mul_div_cancel₀ θ pq0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact norm_map p q x ((mem_diff p q x).mp hx).2
  · unfold milnorMap
    refine ContinuousOn.div (by fun_prop) (by fun_prop) (fun x hx => ?_)
    exact_mod_cast norm_ne_zero_iff.mpr ((mem_diff p q x).mp hx).2
  · intro u hu
    change ‖u‖ = 1 at hu
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq u (show 0 < p by omega)
    have nz : ‖z‖ = 1 := by
      have : ‖z‖^p = 1 := by rw [← norm_pow, hz, hu]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).mp this
    have e : z^p + (0:ℂ)^q = u := by rw [hz, zero_pow (by omega), add_zero]
    refine ⟨(z, 0), ?_, ?_, ?_⟩
    · simp [sphere3, nz]
    · change z^p + (0:ℂ)^q ≠ 0
      rw [e, ← norm_ne_zero_iff, hu]; norm_num
    · unfold milnorMap
      simp only [e, hu]
      simp
  · intro u0 hu0
    change ‖u0‖ = 1 at hu0
    have u00 : u0 ≠ 0 := by rw [← norm_ne_zero_iff, hu0]; norm_num
    constructor
    · rintro θ hθ x ⟨h1, h2, h3⟩
      intro y
      have hm : milnorMap p q y = Complex.exp ((θ:ℂ) * Complex.I) * u0 := by
        simp only [y, flow_map, cancel, h3]
      refine ⟨(mem_diff p q y).mpr ⟨flow_sph _ _ _ _ h1, flow_ne _ _ _ _ h2⟩, hm, ?_⟩
      rw [hm]
      intro e
      have e' : Complex.exp ((θ:ℂ) * Complex.I) = -1 := by
        apply mul_right_cancel₀ u00
        rw [e]; ring
      have := congrArg Complex.re e'
      rw [Complex.exp_ofReal_mul_I_re, Complex.neg_re, Complex.one_re] at this
      have c : Real.cos (-Real.pi) < Real.cos (-|θ|) := by
        rw [Real.cos_neg, Real.cos_neg, Real.cos_abs]
        have h := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg θ) le_rfl (abs_lt.mpr ⟨hθ.1, hθ.2⟩)
        rwa [Real.cos_abs] at h
      rw [Real.cos_neg, Real.cos_neg, Real.cos_abs, Real.cos_pi, this] at c
      exact lt_irrefl _ c
    · intro y hy hne
      obtain ⟨hs, hf⟩ := (mem_diff p q y).mp hy
      set v := milnorMap p q y / u0 with hv
      have nv : ‖v‖ = 1 := by rw [hv, norm_div, norm_map p q y hf, hu0, div_one]
      have ev : Complex.exp ((v.arg : ℂ) * Complex.I) = v := by
        have := Complex.norm_mul_exp_arg_mul_I v
        rwa [nv, Complex.ofReal_one, one_mul] at this
      have argne : v.arg ≠ Real.pi := by
        intro h
        apply hne
        have : v = -1 := by rw [← ev, h, Complex.exp_pi_mul_I]
        rw [hv, div_eq_iff u00] at this
        rw [this]; ring
      have mem : v.arg ∈ Set.Ioo (-Real.pi) Real.pi :=
        ⟨Complex.neg_pi_lt_arg v, lt_of_le_of_ne (Complex.arg_le_pi v) argne⟩
      refine ⟨(v.arg, milnorFlow p q (-(v.arg / ((p:ℝ)*q))) y), ⟨mem, ?_, ?_⟩, ?_⟩
      · refine ⟨flow_sph _ _ _ _ hs, flow_ne _ _ _ _ hf, ?_⟩
        rw [flow_map, mul_neg, cancel]
        have : milnorMap p q y = v * u0 := by rw [hv, div_mul_cancel₀ _ u00]
        rw [this, ← mul_assoc]
        conv_lhs => arg 1; arg 2; rw [← ev]
        rw [← Complex.exp_add]
        push_cast
        rw [neg_mul, neg_add_cancel, Complex.exp_zero, one_mul]
      · simp only
        rw [flow_add, add_neg_cancel, flow_zero]
      · rintro ⟨θ, x⟩ ⟨h1, h2, h3⟩
        simp only at h1 h2 h3
        have : v = Complex.exp ((θ:ℂ) * Complex.I) := by
          rw [hv, ← h3, flow_map, cancel, h2.2.2, mul_div_cancel_right₀ _ u00]
        have ht : v.arg = θ := by
          rw [this, Complex.arg_exp_mul_I, toIocMod_eq_self]
          exact ⟨h1.1, by linarith [h1.2]⟩
        rw [ht, ← h3, flow_add, neg_add_cancel, flow_zero]
  · rintro u hu x ⟨h1, h2, h3⟩
    have e2 : (p:ℝ) * q * (2 * Real.pi / ((p:ℝ)*q)) = 2 * Real.pi := cancel _
    constructor
    · refine ⟨flow_sph _ _ _ _ h1, flow_ne _ _ _ _ h2, ?_⟩
      unfold monodromy
      rw [flow_map, e2, h3]
      push_cast
      rw [Complex.exp_two_pi_mul_I, one_mul]
    · have it : ∀ n : ℕ, (monodromy p q)^[n] x = milnorFlow p q (n * (2 * Real.pi / ((p:ℝ)*q))) x := by
        intro n
        induction n with
        | zero => simp [flow_zero]
        | succ n ih =>
          rw [Function.iterate_succ_apply', ih]
          unfold monodromy
          rw [flow_add]
          congr 1
          push_cast; ring
      rw [it, Nat.cast_mul, e2]
      have per : ∀ k : ℕ, Complex.exp ((((k:ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) = 1 := by
        intro k
        have := Complex.exp_nat_mul_two_pi_mul_I k
        rw [← this]
        congr 1
        push_cast; ring
      unfold milnorFlow
      rw [per, per, one_mul, one_mul]
  · intro u hu
    exact clos p q hp hq u hu
