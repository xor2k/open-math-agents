import OMAStatements.S_mo_168645
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_168645 Matrix

lemma tz (n : ℕ) (x : ℤ_[2]) : PadicInt.toZModPow n x = 0 ↔ (2:ℤ_[2]) ^ n ∣ x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  norm_num

lemma tz_cont (n : ℕ) : Continuous (PadicInt.toZModPow (p := 2) n) := by
  rw [continuous_iff_continuousAt]
  intro x
  refine Filter.Tendsto.mono_right (Filter.tendsto_pure.2 ?_) (pure_le_nhds _)
  rw [Metric.eventually_nhds_iff]
  refine ⟨((2:ℕ):ℝ) ^ (-n : ℤ), by positivity, fun y hy => ?_⟩
  rw [dist_eq_norm] at hy
  have := (PadicInt.norm_le_pow_iff_mem_span_pow (p := 2) (y - x) n).1 hy.le
  rwa [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero] at this

lemma unit_of (x : ℤ_[2]) (h : ¬ (2:ℤ_[2]) ∣ x) : IsUnit x := by
  by_contra hx
  apply h
  have := (PadicInt.norm_lt_one_iff_dvd (p := 2) x).1 (PadicInt.mem_nonunits.1 hx)
  exact_mod_cast this

lemma two_not_dvd : ¬ (2:ℤ_[2]) ∣ 1 := by
  intro h
  have h2 : ((2:ℕ):ℤ_[2]) ∣ 1 := by exact_mod_cast h
  have := (PadicInt.norm_lt_one_iff_dvd (p := 2) 1).2 h2
  simp at this

lemma red_eq (n : ℕ) (g h : GL (Fin 2) ℤ_[2]) :
    redPow n g = redPow n h ↔ ∀ i j, (2:ℤ_[2]) ^ n ∣ g.val i j - h.val i j := by
  rw [Units.ext_iff, ← Matrix.ext_iff]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [← tz, map_sub, sub_eq_zero]
  rfl

lemma red_one (n : ℕ) (g : GL (Fin 2) ℤ_[2]) :
    redPow n g = 1 ↔ ∃ X : Matrix (Fin 2) (Fin 2) ℤ_[2], g.val = 1 + (2:ℤ_[2]) ^ n • X := by
  rw [← map_one (redPow n), red_eq]
  constructor
  · intro h
    choose X hX using h
    refine ⟨Matrix.of X, ?_⟩
    ext i j
    have := hX i j
    simp only [Units.val_one] at this
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    linear_combination this
  · rintro ⟨X, hX⟩ i j
    exact ⟨X i j, by rw [hX]; simp⟩

lemma mk (m : ℕ) (hm : 1 ≤ m) (X : Matrix (Fin 2) (Fin 2) ℤ_[2]) :
    ∃ w : GL (Fin 2) ℤ_[2], w.val = 1 + (2:ℤ_[2]) ^ m • X := by
  have : IsUnit (1 + (2:ℤ_[2]) ^ m • X) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    apply unit_of
    rintro ⟨c, hc⟩
    apply two_not_dvd
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [Matrix.det_fin_two] at hc
    simp at hc
    refine ⟨c - 2^k * (X 0 0 + X 1 1 + 2^(1+k) * (X 0 0 * X 1 1 - X 0 1 * X 1 0)), ?_⟩
    linear_combination hc
  exact ⟨this.unit, rfl⟩

lemma mono {m n : ℕ} (h : m ≤ n) {g k : GL (Fin 2) ℤ_[2]} (e : redPow n g = redPow n k) :
    redPow m g = redPow m k := by
  rw [red_eq] at *
  exact fun i j => (pow_dvd_pow _ h).trans (e i j)

lemma step (H : Subgroup (GL (Fin 2) ℤ_[2])) (n : ℕ) (hn : 3 ≤ n)
    (hS : ∀ g ∈ Gamma 1, ∃ h ∈ H, redPow n h = redPow n g) :
    ∀ g ∈ Gamma 1, ∃ h ∈ H, redPow (n+1) h = redPow (n+1) g := by
  intro g hg
  obtain ⟨h0, h0H, e0⟩ := hS g hg
  obtain ⟨X, hX⟩ := (red_one n (g * h0⁻¹)).1 (by rw [map_mul, map_inv, e0, mul_inv_cancel])
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨w, hw⟩ := mk (m+2) (by omega) X
  have hwG : w ∈ Gamma 1 := by
    have := (red_one (m+2) w).2 ⟨X, hw⟩
    rw [← map_one (redPow (m+2))] at this
    have := mono (show 1 ≤ m+2 by omega) this
    rwa [map_one] at this
  obtain ⟨k, kH, ek⟩ := hS w hwG
  rw [red_eq] at ek
  choose Y hY using ek
  have hk : k.val = 1 + (2:ℤ_[2])^(m+2) • (X + (2:ℤ_[2]) • Matrix.of Y) := by
    ext i j
    have := hY i j
    rw [hw] at this
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul] at this ⊢
    linear_combination this
  refine ⟨k^2 * h0, H.mul_mem (H.pow_mem kH 2) h0H, ?_⟩
  have : redPow (3+m+1) (k^2) = redPow (3+m+1) (g * h0⁻¹) := by
    rw [red_eq]
    intro i j
    set Z := X + (2:ℤ_[2]) • Matrix.of Y with hZ
    refine ⟨Y i j + 2^m * (Z*Z) i j, ?_⟩
    have e : (k^2).val = 1 + (2:ℤ_[2])^(m+3) • Z + (2:ℤ_[2])^(2*m+4) • (Z*Z) := by
      rw [Units.val_pow_eq_pow_val, hk, pow_two, add_mul, mul_add, mul_add]
      simp only [one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul]
      module
    rw [e, hX, hZ]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    ring
  rw [map_mul, this, ← map_mul, inv_mul_cancel_right]

lemma tends (f : ℕ → GL (Fin 2) ℤ_[2]) (g : GL (Fin 2) ℤ_[2])
    (h : ∀ n, redPow n (f n) = redPow n g) :
    Filter.Tendsto (fun n => (f n).val) Filter.atTop (nhds g.val) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (g := fun n => ((1:ℝ)/2)^n) (fun n => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  obtain ⟨c, hc⟩ := (red_eq _ _ _).1 (h n) i j
  rw [hc, norm_mul, norm_pow]
  have h2 : ‖(2:ℤ_[2])‖ = 1/2 := by
    have := PadicInt.norm_p (p := 2)
    norm_num at this ⊢
    exact this
  rw [h2]
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one c)

lemma lift (H : Subgroup (GL (Fin 2) ℤ_[2])) (hH : H ≤ Gamma 1)
    (hc : IsClosed (H : Set (GL (Fin 2) ℤ_[2])))
    (hS : ∀ g ∈ Gamma 1, ∃ h ∈ H, redPow 3 h = redPow 3 g) : H = Gamma 1 := by
  refine le_antisymm hH fun g hg => ?_
  have all : ∀ n, ∃ h ∈ H, redPow n h = redPow n g := by
    intro n
    have : ∀ n, 3 ≤ n → ∀ g ∈ Gamma 1, ∃ h ∈ H, redPow n h = redPow n g := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact hS
      | succ n hn ih => exact step H n hn ih
    obtain ⟨h, hh, e⟩ := this (n+3) (by omega) g hg
    exact ⟨h, hh, mono (by omega) e⟩
  choose f fH hf using all
  refine hc.mem_of_tendsto (f := f) (b := Filter.atTop) ?_ (Filter.Eventually.of_forall fH)
  rw [Units.isInducing_embedProduct.tendsto_nhds_iff]
  refine Filter.Tendsto.prodMk_nhds (tends f g hf) ?_
  exact (MulOpposite.continuous_op.tendsto _).comp
    (tends (fun n => (f n)⁻¹) g⁻¹ (fun n => by rw [map_inv, map_inv, hf]))

lemma det_red (n : ℕ) (g : GL (Fin 2) ℤ_[2]) :
    IsUnit (PadicInt.toZModPow n g.val.det) :=
  ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).map _

noncomputable def dt : GL (Fin 2) ℤ_[2] →* ZMod (2^3) :=
  (PadicInt.toZModPow 3).toMonoidHom.comp (Matrix.detMonoidHom.comp (Units.coeHom _))

lemma dt_apply (g : GL (Fin 2) ℤ_[2]) : dt g = PadicInt.toZModPow 3 g.val.det := rfl

lemma dt_cont : Continuous dt := by
  have h : Continuous fun g : GL (Fin 2) ℤ_[2] => g.val.det :=
    Continuous.matrix_det Units.continuous_val
  exact (tz_cont 3).comp h

lemma sq8 : ∀ x : ZMod (2^3), IsUnit x → x^2 = 1 := by decide

lemma cases8 : ∀ x : ZMod (2^3), IsUnit x → (x = 1 ∨ x = -1) ∨ (5*x = 1 ∨ 5*x = -1) := by decide

noncomputable def K : Subgroup (GL (Fin 2) ℤ_[2]) where
  carrier := {g | g ∈ Gamma 1 ∧ (dt g = 1 ∨ dt g = -1)}
  one_mem' := ⟨one_mem _, by simp⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨mul_mem ha hb, ?_⟩
    rw [map_mul]
    rcases ha' with h | h <;> rcases hb' with h' | h' <;> simp [h, h']
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨inv_mem ha, ?_⟩
    have : dt a * dt a⁻¹ = 1 := by rw [← map_mul]; simp
    rcases ha' with h | h <;> rw [h] at this
    · left; simpa using this
    · right; linear_combination -this

lemma five : ∃ w : GL (Fin 2) ℤ_[2], redPow 2 w = 1 ∧ dt w = 5 := by
  obtain ⟨w, hw⟩ := mk 2 (by norm_num) !![1,0;0,0]
  refine ⟨w, (red_one _ _).2 ⟨_, hw⟩, ?_⟩
  have h5 : w.val.det = ((5:ℕ):ℤ_[2]) := by
    rw [hw, Matrix.det_fin_two]
    simp
    norm_num
  rw [dt_apply, h5, map_natCast]
  rfl

lemma le12 {g : GL (Fin 2) ℤ_[2]} (h : redPow 2 g = 1) : g ∈ Gamma 1 := by
  rw [← map_one (redPow 2)] at h
  have := mono (show 1 ≤ 2 by omega) h
  rwa [map_one] at this

lemma Gclosed : IsClosed (Gamma 1 : Set (GL (Fin 2) ℤ_[2])) := by
  have : (Gamma 1 : Set (GL (Fin 2) ℤ_[2])) =
      ⋂ i, ⋂ j, {g | PadicInt.toZModPow 1 (g.val i j) = PadicInt.toZModPow 1 ((1 : Matrix (Fin 2) (Fin 2) ℤ_[2]) i j)} := by
    ext g
    simp only [Set.mem_iInter, Set.mem_setOf_eq]
    change redPow 1 g = 1 ↔ _
    rw [← map_one (redPow 1), Units.ext_iff, ← Matrix.ext_iff]
    rfl
  rw [this]
  refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq ?_ continuous_const
  exact (tz_cont 1).comp (Units.continuous_val.matrix_elem i j)

lemma Kpart : K < Gamma 1 ∧ IsClosed (K : Set (GL (Fin 2) ℤ_[2])) ∧
      (∀ g ∈ Gamma 1, ∃ k ∈ K, redPow 2 k = redPow 2 g) := by
  obtain ⟨w, hw, hd⟩ := five
  refine ⟨lt_of_le_of_ne (fun g hg => hg.1) ?_, ?_, ?_⟩
  · intro h
    have : w ∈ K := h ▸ le12 hw
    have := this.2
    rw [hd] at this
    revert this
    decide
  · exact Gclosed.inter ((isClosed_discrete ({1, -1} : Set (ZMod (2^3)))).preimage dt_cont)
  · intro g hg
    rcases cases8 (dt g) (det_red 3 g) with h | h
    · exact ⟨g, ⟨hg, h⟩, rfl⟩
    · exact ⟨w * g, ⟨mul_mem (le12 hw) hg, by rwa [map_mul, hd]⟩, by rw [map_mul, hw, one_mul]⟩

lemma surj : Function.Surjective (redPow 1) := by
  intro M
  choose L hL using fun i j => ZMod.ringHom_surjective (PadicInt.toZModPow (p := 2) 1) (M.val i j)
  have hm : (PadicInt.toZModPow (p := 2) 1).mapMatrix (Matrix.of L) = M.val := by
    ext i j; exact hL i j
  have : IsUnit (Matrix.of L) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    apply unit_of
    intro h
    have h0 := (tz 1 _).2 (by simpa using h)
    rw [RingHom.map_det, hm] at h0
    have h1 := (Matrix.isUnit_iff_isUnit_det _).1 M.isUnit
    rw [h0] at h1
    revert h1
    decide
  exact ⟨this.unit, Units.ext hm⟩

lemma card6 : Nat.card (GL (Fin 2) (ZMod 2)) = 6 := by
  rw [Matrix.card_GL_field]
  simp [Fin.prod_univ_two, ZMod.card]

lemma idx : (Gamma 1).index = 6 := by
  have h : (Gamma 1).index = Nat.card (GL (Fin 2) (ZMod (2^1))) := by
    rw [Gamma, Subgroup.index_ker, MonoidHom.range_eq_top.2 surj]
    exact Nat.card_congr Subgroup.topEquiv.toEquiv
  rw [h]
  have e : 2^1 = 2 := rfl
  rw [e]
  exact card6

lemma sqpart (A : GL (Fin 2) ℤ_[2]) : dt (A ^ 2) = 1 := by
  rw [map_pow]
  exact sq8 _ (det_red 3 A)

lemma compart (A B : GL (Fin 2) ℤ_[2]) : dt (A * B * A⁻¹ * B⁻¹) = 1 := by
  have h1 : dt A * dt A⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have h2 : dt B * dt B⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  rw [map_mul, map_mul, map_mul]
  linear_combination dt B * dt B⁻¹ * h1 + h2

end OMA_Helpers

open OMA_Helpers OMA.S_mo_168645 in
theorem OMA.solution : type_of% @OMA.S_mo_168645.main := by
  refine ⟨idx, lift, ⟨K, Kpart⟩, fun A _ => ?_, fun A _ B _ => ?_⟩
  · exact (dt_apply _).symm.trans (sqpart A)
  · exact (dt_apply _).symm.trans (compart A B)
