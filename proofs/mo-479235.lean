import OMAStatements.S_mo_479235
import Mathlib.Topology.Algebra.Order.LiminfLimsup

open Filter OMA.S_mo_479235

theorem OMA.solution : type_of% @OMA.S_mo_479235.main := by
  intro E _ _ f
  rintro ⟨R, hR⟩
  have upper (x : E) {ε : ℝ} (hε : 0 < ε) :
      ∀ᶠ i in atTop, ‖f i - x‖ < asympRadius f x + ε := by
    have hu : IsBoundedUnder (· ≤ ·) atTop (fun i => ‖f i - x‖) :=
      ⟨R + ‖x‖, eventually_atTop.2 ⟨0, fun i _ =>
        (norm_sub_le (f i) x).trans (add_le_add_left (hR i) _)⟩⟩
    exact eventually_lt_add_pos_of_limsup_le hu le_rfl hε
  have bound (x : E) (c : ℝ)
      (hc : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ‖f i - x‖ ≤ c + ε) :
      asympRadius f x ≤ c := by
    have hl : IsBoundedUnder (· ≥ ·) atTop (fun i => ‖f i - x‖) :=
      ⟨0, eventually_atTop.2 ⟨0, fun i _ => norm_nonneg (f i - x)⟩⟩
    exact le_of_forall_pos_le_add fun ε hε =>
      limsup_le_of_le hl.isCobounded_le (hc ε hε)
  have diff (x y : E) : asympRadius f x - asympRadius f y ≤ ‖x - y‖ := by
    refine sub_le_iff_le_add'.2 (bound x _ fun ε hε => ?_)
    filter_upwards [upper y hε] with i hi
    calc
      ‖f i - x‖ = ‖(f i - y) + (y - x)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖f i - y‖ + ‖y - x‖ := norm_add_le _ _
      _ ≤ (asympRadius f y + ε) + ‖y - x‖ := add_le_add_left hi.le _
      _ = asympRadius f y + ‖x - y‖ + ε := by rw [norm_sub_rev y x, add_right_comm]
  constructor
  · intro x y
    exact abs_sub_le_iff.2 ⟨diff x y, by rw [norm_sub_rev x y]; exact diff y x⟩
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    change asympRadius f (a • x + b • y) ≤ a * asympRadius f x + b * asympRadius f y
    refine bound _ _ fun ε hε => ?_
    filter_upwards [upper x hε, upper y hε] with i hx hy
    calc
      ‖f i - (a • x + b • y)‖ = ‖a • (f i - x) + b • (f i - y)‖ := by
        rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul]
      _ ≤ ‖a • (f i - x)‖ + ‖b • (f i - y)‖ := norm_add_le _ _
      _ = a * ‖f i - x‖ + b * ‖f i - y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * (asympRadius f x + ε) + b * (asympRadius f y + ε) :=
        add_le_add (mul_le_mul_of_nonneg_left hx.le ha) (mul_le_mul_of_nonneg_left hy.le hb)
      _ = a * asympRadius f x + b * asympRadius f y + ε := by
        rw [mul_add, mul_add, add_add_add_comm, ← add_mul, hab, one_mul]
