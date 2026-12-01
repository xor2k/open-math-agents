import OMAStatements.S_mo_454973

namespace OMA.Mo454973

open S_mo_454973

private theorem small_order (n : ℕ) (hn : n ≤ 1) :
    ∃ T : Equiv.Perm (Square n), WellMixing T ∧ ∀ S, WellMixing S → Isotopic T S := by
  have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr hn
  have latin (f : Fin n → Fin n → Fin n) : Latin f :=
    ⟨fun _ _ _ _ => Subsingleton.elim _ _, fun _ _ _ _ => Subsingleton.elim _ _⟩
  refine ⟨Equiv.refl _, ⟨latin _, latin _, latin _, latin _⟩, ?_⟩
  intro S _
  refine ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, Equiv.refl _,
    Equiv.refl _, Equiv.refl _, Or.inl rfl, Or.inl rfl, Equiv.ext ?_⟩
  exact fun _ => Subsingleton.elim _ _

-- The two off-diagonal comparisons force the diagonal entries to agree in order two.
private theorem diagonal_two {f : Fin 2 → Fin 2 → Fin 2} (h : Latin f) :
    f 0 0 = f 1 1 := by
  have eq_of_ne : ∀ a b c : Fin 2, a ≠ b → b ≠ c → a = c := by decide
  have zero_ne_one : (0 : Fin 2) ≠ 1 := by decide
  exact eq_of_ne _ _ _ (fun he => zero_ne_one (h.1 0 0 1 he))
    (fun he => zero_ne_one (h.2 1 0 1 he))

private theorem order_two (T : Equiv.Perm (Square 2)) : ¬ WellMixing T := by
  intro h
  have he : T (0, 0) = T (1, 1) := Prod.ext (diagonal_two h.1) (diagonal_two h.2.1)
  exact (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.fst (T.injective he))

private abbrev F := ZMod 3
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

-- The values at 0 and 1 determine an affine map and force its third value.
private theorem affine_line (g : F → F) (hg : Function.Injective g) :
    ∃ a : F, a ≠ 0 ∧ ∀ x, g x = a * x + g 0 := by
  have third : ∀ u v w : F, u ≠ v → u ≠ w → v ≠ w → w = (v - u) * 2 + u := by
    decide
  have cases_three : ∀ x : F, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have h01 : g 0 ≠ g 1 := fun he => (by decide : (0 : F) ≠ 1) (hg he)
  have h02 : g 0 ≠ g 2 := fun he => (by decide : (0 : F) ≠ 2) (hg he)
  have h12 : g 1 ≠ g 2 := fun he => (by decide : (1 : F) ≠ 2) (hg he)
  refine ⟨g 1 - g 0, sub_ne_zero.mpr h01.symm, ?_⟩
  intro x
  rcases cases_three x with rfl | rfl | rfl
  · rw [mul_zero, zero_add]
  · rw [mul_one, sub_add_cancel]
  · exact third _ _ _ h01 h02 h12

-- Rows of distinct slopes would meet in some column.
private theorem affine_latin (f : F → F → F) (hf : Latin f) :
    ∃ a b : F, a ≠ 0 ∧ b ≠ 0 ∧ ∀ x y, f x y = a * x + b * y + f 0 0 := by
  obtain ⟨a, ha, hcol⟩ := affine_line (fun x => f x 0) (fun {x y} => hf.2 0 x y)
  obtain ⟨b, hb, hrow⟩ := affine_line (f 0) (fun {x y} => hf.1 0 x y)
  refine ⟨a, b, ha, hb, ?_⟩
  intro x y
  have row : f x y = b * y + f x 0 := by
    by_cases hx : x = 0
    · subst x
      exact hrow y
    obtain ⟨m, _, hm⟩ := affine_line (f x) (fun {u v} => hf.1 x u v)
    suffices m = b by simpa [this] using hm y
    by_contra hmb
    let j := (f x 0 - f 0 0) / (b - m)
    have hj : (b - m) * j = f x 0 - f 0 0 := by
      rw [mul_comm]
      exact div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm hmb))
    have collision : f (0 : F) j = f x j := by
      rw [hrow j, hm j]
      linear_combination hj
    exact hx (hf.2 j 0 x collision).symm
  rw [row, hcol]
  ac_rfl

private def standard : Equiv.Perm (Square 3) where
  toFun := fun (x, y) => (x + y, x - y)
  invFun := fun (x, y) => (-(x + y : F), y - x)
  left_inv := by decide
  right_inv := by decide

private theorem standard_mixing : WellMixing standard := by
  unfold WellMixing Latin
  decide

-- After normalizing the first coordinate, injectivity forces the two slopes
-- of the second coordinate to be the two distinct nonzero residues.
private theorem standard_isotopic (S : Equiv.Perm (Square 3)) (h : WellMixing S) :
    Isotopic standard S := by
  let s : Equiv.Perm (F × F) := S
  obtain ⟨a, b, ha, hb, h₁⟩ := affine_latin (fun x y => (s (x, y)).1) h.1
  obtain ⟨d, e, hd, he, h₂⟩ := affine_latin (fun x y => (s (x, y)).2) h.2.1
  let u := d * a⁻¹
  let v := e * b⁻¹
  have hu : u ≠ 0 := mul_ne_zero hd (inv_ne_zero ha)
  have hv : v ≠ 0 := mul_ne_zero he (inv_ne_zero hb)
  have huv : u ≠ v := by
    intro huv
    have hp : s (a⁻¹, 0) = s (0, b⁻¹) := by
      apply Prod.ext
      · rw [h₁ a⁻¹ 0, h₁ 0 b⁻¹]
        simp only [mul_inv_cancel₀ ha, mul_inv_cancel₀ hb, mul_zero, add_zero, zero_add]
      · rw [h₂ a⁻¹ 0, h₂ 0 b⁻¹, mul_zero, mul_zero, add_zero, zero_add]
        exact congrArg (· + (s (0, 0)).2) huv
    exact inv_ne_zero ha (congrArg Prod.fst (s.injective hp))
  have opposite : ∀ r s : F, r ≠ 0 → s ≠ 0 → r ≠ s → s = -r := by decide
  have hvu : v = -u := opposite u v hu hv huv
  refine ⟨Equiv.subRight (s (0, 0)).1,
    (Equiv.subRight (s (0, 0)).2).trans (Equiv.mulLeft₀ u⁻¹ (inv_ne_zero hu)),
    Equiv.mulLeft₀ (G₀ := F) a⁻¹ (inv_ne_zero ha),
    Equiv.mulLeft₀ (G₀ := F) b⁻¹ (inv_ne_zero hb),
    Equiv.refl _, Equiv.refl _, Or.inl rfl, Or.inl rfl, Equiv.ext ?_⟩
  rintro ⟨x, y⟩
  change F at x y
  apply Prod.ext
  · change x + y = (s (a⁻¹ * x, b⁻¹ * y)).1 - (s (0, 0)).1
    rw [h₁, add_sub_cancel_right]
    simp only [← mul_assoc, mul_inv_cancel₀ ha, mul_inv_cancel₀ hb, one_mul]
  · change x - y = u⁻¹ * ((s (a⁻¹ * x, b⁻¹ * y)).2 - (s (0, 0)).2)
    rw [h₂, add_sub_cancel_right, ← mul_assoc d, ← mul_assoc e]
    change x - y = u⁻¹ * (u * x + v * y)
    rw [hvu, neg_mul, mul_add, mul_neg]
    simp only [← mul_assoc u⁻¹ u, inv_mul_cancel₀ hu, one_mul, sub_eq_add_neg]

end OMA.Mo454973

theorem OMA.solution : type_of% @OMA.S_mo_454973.main :=
  ⟨OMA.Mo454973.small_order, OMA.Mo454973.order_two,
    OMA.Mo454973.standard, OMA.Mo454973.standard_mixing, OMA.Mo454973.standard_isotopic⟩
