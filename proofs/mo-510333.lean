import OMAStatements.S_mo_510333

namespace OMA.Mo510333

open S_mo_510333

private theorem qBinom_eq_zero_of_lt (q n d : ℕ) (h : n < d) :
    qBinom q n d = 0 := by
  induction n generalizing d with
  | zero =>
      cases d with
      | zero => omega
      | succ d => rfl
  | succ n ih =>
      cases d with
      | zero => omega
      | succ d =>
          rw [qBinom, ih (d + 1) (by omega), ih d (by omega)]
          simp

end OMA.Mo510333

open OMA.S_mo_510333

theorem OMA.solution : type_of% @OMA.S_mo_510333.main := by
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro L _ _ S
    constructor
    · rintro ⟨hS, hn⟩
      refine ⟨hS, ?_⟩
      intro x hx y hy
      apply hn x hx y hy
      have hx' : x ≠ ⊥ := hS hx
      change x ⊔ y ≠ ⊥
      intro h
      exact hx' (le_bot_iff.mp (h ▸ le_sup_left))
    · rintro ⟨hS, hc⟩
      exact ⟨hS, fun x hx y hy _ => hc x hx y hy⟩
  · intro F K _ _ ι n v
    constructor
    · rintro h W ⟨w, hw, hw₀⟩
      exact ⟨w, hw, h w hw₀⟩
    · intro h w hw
      obtain ⟨u, hu, hdot⟩ := h {w} ⟨w, rfl, hw⟩
      change u = w at hu
      subst u
      exact hdot
  · intro K _ n i t y hi
    constructor
    · intro h
      have ht := congrFun h i
      simpa [bl0Map, hi] using ht
    · rintro rfl
      funext j
      simp [bl0Map]
  · intro K _ n c t y
    simp only [dotProd, bl0Map, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · intro K _ n j t y hy
    refine ⟨div_self hy, ?_⟩
    funext k
    change (t * y j) * (y k / y j) = t * y k
    rw [mul_assoc, mul_div_cancel₀ _ hy]
  · intro R _ _ h hh
    constructor
    · intro k r s hrs
      exact mul_right_cancel₀ (pow_ne_zero k hh) hrs
    · intro k m r s
      simp only [reesMap, pow_add]
      ring
  · intro q n
    induction n with
    | zero => simp [qBinom]
    | succ n ih =>
        conv_rhs => rw [Fin.sum_univ_succ]
        rw [qBinom, ih, Finset.mul_sum]
        simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ', mul_one, qBinom]
        exact Nat.add_comm _ _
  · intro q
    simp [boundaryDivisorCount, qBinom]
  · intro q
    simp [boundaryDivisorCount, qBinom]
    <;> ring
  · intro q n
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [qBinom, OMA.Mo510333.qBinom_eq_zero_of_lt q n (n + 1) (by omega), ih]
        simp
