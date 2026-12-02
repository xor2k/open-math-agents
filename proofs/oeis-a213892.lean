import OMAStatements.S_oeis_a213892

namespace OMA.A213892Proof

open S_oeis_a213892
open Function
open scoped Nat

private abbrev frac (a b : ℕ) : ℚ := (a : ℚ) / b

private theorem frac_den {a b : ℕ} (hb : 0 < b) (hab : a.Coprime b) :
    (frac a b).den = b := by
  let q : ℚ := ⟨a, b, by omega, by simpa using hab⟩
  have hq : q = frac a b := by
    change (⟨(a : ℤ), b, _, _⟩ : ℚ) = _
    rw [Rat.mk_eq_divInt, Rat.divInt_eq_div]
    simp
  rw [← hq]

private theorem frac_step {a b : ℕ} (hb : 0 < b) :
    frac a b - (a / b : ℕ) = frac (a % b) b := by
  have he : (b : ℚ)*(a/b : ℕ) + (a%b : ℕ) = a := by
    exact_mod_cast Nat.div_add_mod a b
  apply (eq_div_iff (by positivity : (b : ℚ) ≠ 0)).2
  rw [sub_mul, div_mul_cancel₀ _ (by positivity : (b : ℚ) ≠ 0)]
  linarith

private theorem cfList_step {f a b : ℕ} (hb : 0 < b) (hr : 0 < a % b) :
    cfList (f+1) (frac a b) = ((a / b : ℕ) : ℤ) :: cfList f (frac b (a % b)) := by
  rw [cfList, Rat.floor_natCast_div_natCast, if_neg]
  · congr 1
    change cfList f (1 / (frac a b - ((a / b : ℕ) : ℚ))) = _
    rw [frac_step hb]
    simp [one_div, inv_div]
  · intro h
    have hz : frac a b - (a / b : ℕ) = 0 := sub_eq_zero.mpr h
    rw [frac_step hb] at hz
    exact (by positivity : 0 < frac (a % b) b).ne' hz

private theorem cfList_int (f a : ℕ) :
    cfList (f+1) (a : ℚ) = [(a : ℤ)] := by
  simp [cfList]

private theorem cfList_head {f a b : ℕ} :
    (cfList (f+1) (frac a b)).headD 0 = (a / b : ℕ) := by
  rw [cfList, Rat.floor_natCast_div_natCast]
  split <;> rfl

/-- The two columns just before the last continued fraction step, including their determinant. -/
private theorem cfList_columns {b : ℕ} :
    ∀ {a f : ℕ}, 0 < b → b < a → b < f → a.Coprime b →
      ∃ k u d v e : ℕ,
        cfList f (frac a b) ≠ [] ∧
        (cfList f (frac a b)).getLastD 0 = k ∧
        2 ≤ k ∧ a = k*u+v ∧ b = k*d+e ∧
        v ≤ u ∧ (1 < b → 0 < d ∧ e ≤ d) ∧
        (b = 1 → d = 0 ∧ e = 1 ∧ v = 0) ∧
        ((u : ℤ)*e - d*v = 1 ∨ (u : ℤ)*e - d*v = -1) := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro a f hb hba hf hco
    obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f ≠ 0)
    by_cases h : b = 1
    · subst b
      have hlist : cfList (f+1) (frac a 1) = [(a : ℤ)] := by
        simpa only [frac, Nat.cast_one, div_one] using cfList_int f a
      exact ⟨a, 1, 0, 0, 1, by simp [hlist],
        by simp only [hlist, List.getLastD_cons, List.getLastD_nil],
        by omega, by simp, by simp, by simp, by omega, by simp, Or.inl (by norm_num)⟩
    have hr : 0 < a%b := by
      by_contra! hz
      have hd : b ∣ a := Nat.dvd_of_mod_eq_zero (by omega)
      exact h (hco.symm.eq_one_of_dvd hd)
    have hrb : a%b < b := Nat.mod_lt _ hb
    have hc : b.Coprime (a%b) := by
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm]
      exact (Nat.gcd_rec b a).symm.trans hco.symm
    obtain ⟨k,u,d,v,e,hn,hl,hk,ha',hb',hv,he,he1,hdet⟩ :=
      ih (a%b) hrb (f := f) hr hrb (by omega) hc
    have hj : 0 < a/b := Nat.div_pos (by omega) hb
    have hu : 0 < u := by
      by_contra! h
      have hu0 : u = 0 := by omega
      have hv0 : v = 0 := by omega
      simp [hu0, hv0] at ha'
      omega
    rw [cfList_step hb hr]
    refine ⟨k, a/b*u+d, u, a/b*v+e, v, by simp, ?_, hk, ?_, ha', ?_, ?_, by omega, ?_⟩
    · simpa only [List.getLastD_eq_getLast?, List.getLast?_cons_of_ne_nil hn] using hl
    · calc
        a = (a/b)*b + a%b := by simpa [Nat.mul_comm] using (Nat.div_add_mod a b).symm
        _ = k * (a/b*u+d) + (a/b*v+e) := by rw [hb', ha']; ring
    · by_cases hr1 : 1 < a%b
      · exact Nat.add_le_add (Nat.mul_le_mul_left _ hv) (he hr1).2
      · have hr' : a%b = 1 := by omega
        have hdf := he1 hr'
        obtain ⟨hd, he, hv⟩ := he1 hr'
        rw [hd, he, hv, Nat.mul_zero, Nat.zero_add, Nat.add_zero]
        exact hj.trans_le (by simpa using Nat.mul_le_mul_left (a/b) hu)
    · exact fun _ => ⟨hu, hv⟩
    · push_cast
      rcases hdet with ht | ht
      · right
        linear_combination -ht
      · left
        linear_combination -ht

private def U : ℕ → ℕ := F 0 1

private theorem U_one : U 1 = 1 := rfl
private theorem U_add_two (i : ℕ) : U (i+2) = 3*U (i+1) + U i := by
  exact F.eq_3 0 1 i

private theorem U_pos (i : ℕ) : 0 < U (i+1) := by
  induction i with
  | zero => decide
  | succ i hi =>
    rw [U_add_two]
    omega

private theorem U_det (i : ℕ) :
    ((U (i+2) : ℤ) * U i - (U (i+1) : ℤ)^2 = 1) ∨
    ((U (i+2) : ℤ) * U i - (U (i+1) : ℤ)^2 = -1) := by
  induction i with
  | zero =>
    right
    decide
  | succ i hi =>
    rw [U_add_two (i+1)]
    push_cast
    change ((3*(U (i+2) : ℤ)+U (i+1))*U (i+1)-(U (i+2) : ℤ)^2 = 1) ∨ _
    have he : (U (i+2) : ℤ) = 3*U (i+1)+U i := by exact_mod_cast U_add_two i
    rcases hi with h | h
    · right
      change (3*(U (i+2) : ℤ)+U (i+1))*U (i+1)-(U (i+2) : ℤ)^2 = -1
      linear_combination -h - (U (i+2) : ℤ) * he
    · left
      linear_combination -h - (U (i+2) : ℤ) * he

/-- Reciprocal on the projective line, interchanging zero and infinity. -/
private def swapInv {p : ℕ} [Fact p.Prime] : Option (ZMod p) → Option (ZMod p)
  | none => some 0
  | some x => if x = 0 then none else some x⁻¹

private theorem swapInv_involutive {p : ℕ} [Fact p.Prime] :
    Involutive (@swapInv p _) := by
  intro x
  cases x with
  | none => simp [swapInv]
  | some x => by_cases hx : x = 0 <;> simp [swapInv, hx]

private def step {p : ℕ} [Fact p.Prime] (s : Option (ZMod p)) : Option (ZMod p) :=
  (swapInv s).map (fun x => 3 + x)

private theorem step_injective {p : ℕ} [Fact p.Prime] :
    Injective (@step p _) := by
  apply Injective.comp _ swapInv_involutive.injective
  intro x y h
  cases x <;> cases y <;> simp_all

private def slope {p : ℕ} [Fact p.Prime] (x y : ZMod p) : Option (ZMod p) :=
  if x = 0 then none else some (y / x)

private theorem slope_none {p : ℕ} [Fact p.Prime] (x y : ZMod p) :
    slope x y = none ↔ x = 0 := by
  by_cases hx : x = 0 <;> simp [slope, hx]

private theorem step_slope {p : ℕ} [Fact p.Prime] (x y : ZMod p) (h : x ≠ 0 ∨ y ≠ 0) :
    step (slope x y) = slope y (3*y+x) := by
  by_cases hx : x = 0
  · have hy := h.resolve_left (not_not_intro hx)
    simp [step, slope, hx, hy, swapInv]
  by_cases hy : y = 0
  · simp [step, slope, hx, hy, swapInv]
  simp [step, slope, hx, hy, swapInv, add_div, inv_div]

private theorem F_pair_ne_zero {p : ℕ} (x y : ℕ) (h : (x : ZMod p) ≠ 0 ∨ (y : ZMod p) ≠ 0)
    (i : ℕ) : (F x y i : ZMod p) ≠ 0 ∨ (F x y (i+1) : ZMod p) ≠ 0 := by
  induction i with
  | zero => exact h
  | succ i hi =>
    by_cases hz : (F x y (i+1) : ZMod p) = 0
    · right
      simpa only [Nat.succ_eq_add_one, F.eq_3, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        hz, mul_zero, zero_add] using hi.resolve_right (not_not_intro hz)
    · exact Or.inl hz

private theorem iterate_slope {p : ℕ} [Fact p.Prime] (x y : ℕ)
    (h : (x : ZMod p) ≠ 0 ∨ (y : ZMod p) ≠ 0) (i : ℕ) :
    (@step p _)^[i] (slope (x : ZMod p) (y : ZMod p)) =
      slope (F x y i : ZMod p) (F x y (i+1) : ZMod p) := by
  induction i with
  | zero => rfl
  | succ i hi =>
    rw [iterate_succ_apply', hi, step_slope _ _ (F_pair_ne_zero x y h i)]
    simp only [F.eq_3, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]

private theorem period_iff {p : ℕ} [Fact p.Prime] (i : ℕ) :
    IsPeriodicPt (@step p _) i none ↔ p ∣ U i := by
  change (@step p _)^[i] none = none ↔ _
  have ht := iterate_slope (p := p) 0 1 (Or.inr (by simp)) i
  have hs : slope (0 : ZMod p) 1 = none := by simp [slope]
  rw [Nat.cast_zero, Nat.cast_one, hs] at ht
  rw [ht]
  change slope (F 0 1 i : ZMod p) (F 0 1 (i+1) : ZMod p) = none ↔ _
  rw [slope_none, ZMod.natCast_eq_zero_iff, U]

private theorem orbit_full_iff {α : Type*} [Fintype α] {t : α → α} (ht : Injective t) (b : α) :
    (∀ x, ∃ i : ℕ, t^[i] x = b) ↔ minimalPeriod t b = Fintype.card α := by
  classical
  have hb := ht.mem_periodicPts b
  let r := minimalPeriod t b
  let orbit : Fin r → α := fun i => t^[i.val] b
  have hi : Injective orbit := by
    intro i j h
    exact Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod i.isLt j.isLt).mp h)
  have he (x : α) : (∃ i : ℕ, t^[i] x = b) ↔ ∃ i : ℕ, t^[i] b = x := by
    have inverse (x y : α) (n : ℕ) (h : t^[n] x = y) : ∃ m : ℕ, t^[m] y = x := by
      obtain ⟨k, hk, hp⟩ := mem_periodicPts.mp (ht.mem_periodicPts x)
      refine ⟨n*k-n, ?_⟩
      rw [← h, ← iterate_add_apply, Nat.sub_add_cancel]
      · exact hp.const_mul n
      · exact Nat.le_mul_of_pos_right _ hk
    exact ⟨fun ⟨n,h⟩ => inverse _ _ n h, fun ⟨n,h⟩ => inverse _ _ n h⟩
  have hs : (∀ x, ∃ i : ℕ, t^[i] b = x) ↔ Surjective orbit := by
    constructor
    · intro h x
      obtain ⟨i, hi⟩ := h x
      exact ⟨⟨i % r, Nat.mod_lt _ (minimalPeriod_pos_of_mem_periodicPts hb)⟩,
        (iterate_mod_minimalPeriod_eq.trans hi)⟩
    · intro h x
      obtain ⟨i, hi⟩ := h x
      exact ⟨i.val, hi⟩
  simp_rw [he]
  rw [hs]
  constructor
  · intro h
    have h₁ := Fintype.card_le_of_injective orbit hi
    have h₂ := Fintype.card_le_of_surjective orbit h
    simpa [r] using le_antisymm h₁ h₂
  · intro h
    apply (Fintype.bijective_iff_injective_and_card _).mpr ⟨hi, ?_⟩ |>.2
    simpa [r] using h

private theorem every_F_iff {p : ℕ} [Fact p.Prime] :
    (∀ x y : ℕ, 1 ≤ x → 1 ≤ y → ∃ i : ℕ, p ∣ F x y i) ↔
      minimalPeriod (@step p _) none = p+1 := by
  have hp := (Fact.out : p.Prime)
  let : NeZero p := ⟨hp.ne_zero⟩
  have hc : Fintype.card (Option (ZMod p)) = p+1 := by rw [Fintype.card_option, ZMod.card]
  rw [← hc, ← orbit_full_iff step_injective]
  have hits (x y : ℕ) (h : (x : ZMod p) ≠ 0 ∨ (y : ZMod p) ≠ 0) (i : ℕ) :
      (@step p _)^[i] (slope (x : ZMod p) (y : ZMod p)) = none ↔ p ∣ F x y i := by
    rw [iterate_slope x y h, slope_none, ZMod.natCast_eq_zero_iff]
  constructor
  · intro h s
    cases s with
    | none => exact ⟨0, rfl⟩
    | some s =>
      have hy : ((s.val + p : ℕ) : ZMod p) = s := by simp
      obtain ⟨i, hi⟩ := h 1 (s.val+p) (by omega) (by have := hp.two_le; omega)
      refine ⟨i, ?_⟩
      have hh := (hits 1 (s.val+p) (Or.inl (by simp)) i).2 hi
      simpa [slope, hy] using hh
  · intro h x y _ _
    by_cases hz : (x : ZMod p) ≠ 0 ∨ (y : ZMod p) ≠ 0
    · obtain ⟨i, hi⟩ := h (slope (x : ZMod p) (y : ZMod p))
      exact ⟨i, (hits x y hz i).1 hi⟩
    · refine ⟨0, ?_⟩
      exact (ZMod.natCast_eq_zero_iff x p).mp (by tauto)


private theorem cfVal_tail (p : ℕ) (hp : 0 < p) (i : ℕ) :
    cfVal (List.replicate (i+1) 3 ++ [p]) =
      frac (p*U (i+2)+U (i+1)) (p*U (i+1)+U i) := by
  induction i with
  | zero =>
    change cfVal [3,p] = _
    rw [cfVal, cfVal]
    norm_num [U, F]
    field_simp
    push_cast
    ring
  | succ i hi =>
    have hpos : 0 < p*U (i+2)+U (i+1) := by
      have := U_pos i
      omega
    have hpos' : 0 < p*U (i+1)+U i := Nat.add_pos_left (Nat.mul_pos hp (U_pos i)) _
    have ht : cfVal (List.replicate (i+1+1) 3 ++ [p]) =
        3 + 1 / cfVal (List.replicate (i+1) 3 ++ [p]) := by
      simp only [List.replicate_succ, List.cons_append, cfVal.eq_3, Nat.cast_ofNat]
    rw [ht, hi, U_add_two (i+1)]
    have hu := U_add_two i
    have he : p*(3*U (i+2)+U (i+1))+U (i+2) =
        3*(p*U (i+2)+U (i+1))+(p*U (i+1)+U i) := by
      nlinarith
    -- The numerator at the next step is three times the old numerator plus the old denominator.
    change 3 + 1 / frac (p*U (i+2)+U (i+1)) (p*U (i+1)+U i) =
      frac (p*(3*U (i+2)+U (i+1)) + U (i+2))
        (p*U (i+2)+U (i+1))
    rw [he]
    field_simp
    push_cast
    ring

private theorem prodCF_frac (p : ℕ) (hp : 0 < p) (i : ℕ) :
    let A := p*U (i+2)+U (i+1)
    let B := p*U (i+1)+U i
    let N := p*p*A+p*B
    prodCF p (i+1) = cfList ((frac N A).den+1) (frac N A) := by
  dsimp only [prodCF]
  have hpos : 0 < p*U (i+2)+U (i+1) := by
    have := U_pos i
    omega
  have hpos' : 0 < p*U (i+1)+U i := Nat.add_pos_left (Nat.mul_pos hp (U_pos i)) _
  have ht : cfVal (p :: List.replicate (i+1) 3 ++ [p]) =
      (p : ℚ) + 1 / cfVal (List.replicate (i+1) 3 ++ [p]) := by
    simp only [List.replicate_succ, List.cons_append, cfVal.eq_3]
  rw [ht, cfVal_tail p hp i]
  have he : (p : ℚ) * ((p : ℚ) + 1 / frac (p*U (i+2)+U (i+1)) (p*U (i+1)+U i)) =
      frac (p*p*(p*U (i+2)+U (i+1))+p*(p*U (i+1)+U i)) (p*U (i+2)+U (i+1)) := by
    field_simp
    push_cast
    ring
  rw [he]

private def SignedUnit (z : ℤ) : Prop := z = 1 ∨ z = -1

private theorem signedUnit_coprime {a b : ℕ} {u v : ℤ}
    (h : SignedUnit ((a : ℤ)*u - b*v)) : a.Coprime b := by
  rw [Nat.coprime_iff_gcd_eq_one, ← Nat.dvd_one]
  have ha : (↑(a.gcd b) : ℤ) ∣ a := by exact_mod_cast Nat.gcd_dvd_left a b
  have hb : (↑(a.gcd b) : ℤ) ∣ b := by exact_mod_cast Nat.gcd_dvd_right a b
  have he := dvd_sub (dvd_mul_of_dvd_left ha u) (dvd_mul_of_dvd_left hb v)
  have he' : (↑(a.gcd b) : ℤ) ∣ 1 := by rcases h with h | h <;> simpa [h] using he
  exact_mod_cast he'

private theorem small_dvd_zero {a z : ℤ} (hz₁ : -a < z) (hz₂ : z < a) (h : a ∣ z) : z = 0 := by
  apply Int.eq_zero_of_abs_lt_dvd h
  exact abs_lt.mpr ⟨hz₁, hz₂⟩

private theorem small_inverse_unique {A B x y u v : ℤ} (hx : 0 < x) (hy : 0 < y)
    (hxy : x+y < A) (h₁ : SignedUnit (B*x - A*u)) (h₂ : SignedUnit (B*y - A*v)) :
    x = y := by
  have hd : A ∣ (x-y) ∨ A ∣ (x+y) := by
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · left
      refine ⟨u*y-v*x, ?_⟩
      linear_combination y*h₁ - x*h₂
    · right
      refine ⟨v*x-u*y, ?_⟩
      linear_combination x*h₂ - y*h₁
    · right
      refine ⟨u*y-v*x, ?_⟩
      linear_combination y*h₁ - x*h₂
    · left
      refine ⟨v*x-u*y, ?_⟩
      linear_combination x*h₂ - y*h₁
  rcases hd with hd | hd
  · have := small_dvd_zero (by omega) (by omega) hd
    omega
  · have := small_dvd_zero (by omega) hxy hd
    omega

private theorem snd_eq_of_signedUnit {A B x u v : ℤ} (hA : 2 < A)
    (h₁ : SignedUnit (B*x-A*u)) (h₂ : SignedUnit (B*x-A*v)) : u = v := by
  let z := B*x-A*u - (B*x-A*v)
  have hz : -2 ≤ z ∧ z ≤ 2 := by
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> dsimp [z] <;> omega
  have hz' : z = A*(v-u) := by
    dsimp [z]
    ring
  have hzero := small_dvd_zero (a := A) (z := z) (by omega) (by omega) ⟨_, hz'⟩
  rw [hz', mul_eq_zero] at hzero
  omega

/-- Before the denominator acquires a factor of the prime, matching end coefficients
    are equivalent to divisibility of the next recurrence term. -/
private theorem ends_match {p : ℕ} (hp : p.Prime) (i : ℕ) (hD : ¬p ∣ U (i+1)) :
    (prodCF p (i+1)).headD 0 = (prodCF p (i+1)).getLastD 0 ↔ p ∣ U (i+2) := by
  let C := U (i+2)
  let D := U (i+1)
  let E := U i
  let A := p*C+D
  let B := p*D+E
  let N := p*p*A+p*B
  have hp2 := hp.two_le
  have hd0 : 0 < D := U_pos i
  have hc3 : 3 ≤ C := by
    dsimp only [C]
    rw [U_add_two]
    omega
  have hc0 : 0 < C := by omega
  have hcA : C < A := by
    have hh := Nat.mul_le_mul_right C hp2
    dsimp only [A]
    omega
  have ha2 : 2 < A := by omega
  have ha0 : 0 < A := by omega
  have hna : A < N := by
    have hpp := Nat.mul_le_mul_right p hp2
    have hh := Nat.mul_le_mul_right A (show 2 ≤ p*p by omega)
    dsimp only [N]
    omega
  have hdet : SignedUnit ((B : ℤ)*C-A*D) := by
    have he : (B : ℤ)*C-A*D = (C : ℤ)*E-(D : ℤ)^2 := by
      dsimp only [A, B]
      push_cast
      ring
    rw [he]
    exact U_det i
  have hpA : p.Coprime A := by
    rw [hp.coprime_iff_not_dvd]
    intro h
    exact hD ((Nat.dvd_add_iff_right (dvd_mul_right p C)).mpr h)
  have hco : N.Coprime A := by
    change (p*p*A+p*B).Coprime A
    rw [Nat.coprime_mul_right_add_left]
    exact hpA.mul_left (signedUnit_coprime hdet)
  rw [prodCF_frac p hp.pos i]
  change (cfList ((frac N A).den+1) (frac N A)).headD 0 =
    (cfList ((frac N A).den+1) (frac N A)).getLastD 0 ↔ p ∣ C
  rw [frac_den ha0 hco, cfList_head]
  obtain ⟨k,u,d,v,e,_,hk,hk2,hn,ha,hvu,hde,_,hde'⟩ :=
    cfList_columns ha0 hna (Nat.lt_succ_self A) hco
  rw [hk, Int.natCast_inj]
  have hd0' := (hde (by omega)).1
  have hdet' : SignedUnit ((N : ℤ)*d-A*u) := by
    have he : (N : ℤ)*d-A*u = -((u : ℤ)*e-d*v) := by
      have hn' : (N : ℤ) = k*u+v := by exact_mod_cast hn
      have ha' : (A : ℤ) = k*d+e := by exact_mod_cast ha
      rw [hn', ha']
      ring
    rw [he]
    rcases hde' with h | h <;> simp [SignedUnit, h]
  constructor
  · intro h
    have hpk : p*p ≤ k := by
      rw [← h, Nat.le_div_iff_mul_le ha0]
      exact Nat.le_add_right _ _
    have hpd : p*(p*d) ≤ A := by
      calc
        p*(p*d) = (p*p)*d := by ring
        _ ≤ k*d := Nat.mul_le_mul_right d hpk
        _ ≤ A := by omega
    have hpd' : p*d < C+D := by
      apply Nat.lt_of_mul_lt_mul_left
      refine hpd.trans_lt ?_
      dsimp [A]
      rw [Nat.mul_add]
      have hh := Nat.mul_le_mul_right D hp2
      omega
    have hsmall : p*d+C < A := by
      have hh := Nat.mul_le_mul_right C hp2
      dsimp [A]
      omega
    -- Both p*d and C are signed inverses of B modulo A.
    have hinv : SignedUnit ((B : ℤ)*(p*d)-A*((u : ℤ)-p*p*d)) := by
      convert hdet' using 1
      dsimp only [N]
      push_cast
      ring
    have hh := small_inverse_unique (by positivity : 0 < (p : ℤ)*d)
      (by exact_mod_cast hc0) (by exact_mod_cast hsmall) hinv hdet
    exact ⟨d, by exact_mod_cast hh.symm⟩
  · rintro ⟨x,hx⟩
    have hx0 : 0 < x := by
      by_contra! h
      have : x = 0 := by omega
      simp [this] at hx
      omega
    have hax : 2*x < A := by
      calc
        2*x ≤ p*x := Nat.mul_le_mul_right x hp2
        _ = C := hx.symm
        _ < A := hcA
    have had : 2*d ≤ A := (Nat.mul_le_mul_right d hk2).trans (by omega)
    have hsmall : d+x < A := by omega
    have hinv : SignedUnit ((N : ℤ)*x-A*A) := by
      convert hdet using 1
      have hx' : (C : ℤ) = p*x := by exact_mod_cast hx
      dsimp only [N, A]
      push_cast
      rw [hx']
      ring
    have hdx : d = x := by
      exact_mod_cast small_inverse_unique (by exact_mod_cast hd0' : 0 < (d : ℤ))
        (by exact_mod_cast hx0) (by exact_mod_cast hsmall) hdet' hinv
    -- The penultimate numerator equals the denominator of the full fraction.
    have hua : u = A := by
      rw [← hdx] at hinv
      exact_mod_cast snd_eq_of_signedUnit (by exact_mod_cast ha2) hdet' hinv
    subst u
    have hvlt : v < A := by
      by_contra! h
      have hva : v = A := by omega
      subst v
      have hdvd : (A : ℤ) ∣ (A : ℤ)*e-d*A := ⟨(e : ℤ)-d, by ring⟩
      have ha2' : (2 : ℤ) < A := by exact_mod_cast ha2
      rcases hde' with hd | hd <;>
        have hz := small_dvd_zero (by omega) (by omega) hdvd <;> omega
    apply Nat.div_eq_of_lt_le
    · omega
    · rw [Nat.add_mul, Nat.one_mul]
      omega

private theorem h_eq_period_sub_one {p : ℕ} [Fact p.Prime] :
    h p = minimalPeriod (@step p _) none - 1 := by
  have hp : p.Prime := Fact.out
  let r := minimalPeriod (@step p _) none
  let m := r-1
  have hperiod : IsPeriodicPt (@step p _) r none := isPeriodicPt_minimalPeriod _ _
  have hr0 : 0 < r := minimalPeriod_pos_of_mem_periodicPts (step_injective.mem_periodicPts none)
  have hr2 : 2 ≤ r := by
    by_contra! hr
    have he : r = 1 := by omega
    have hd := (period_iff (p := p) r).mp hperiod
    rw [he, U_one] at hd
    exact hp.ne_one (Nat.dvd_one.mp hd)
  have no_zero (j : ℕ) (hj : 0 < j) (hjr : j < r) : ¬p ∣ U j := by
    intro hd
    exact hjr.not_ge (((period_iff (p := p) j).2 hd).minimalPeriod_le hj)
  have hm : 1 ≤ m := by dsimp [m]; omega
  have matching (j : ℕ) (hj : 1 ≤ j) (hjr : j < r) :
      (prodCF p j).headD 0 = (prodCF p j).getLastD 0 ↔ p ∣ U (j+1) := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    exact ends_match hp i (no_zero _ (by omega) hjr)
  have hmr : m < r := by dsimp [m]; omega
  have hwork : m ∈ {j : ℕ | 1 ≤ j ∧ (prodCF p j).headD 0 = (prodCF p j).getLastD 0} := by
    refine ⟨hm, (matching m hm hmr).mpr ?_⟩
    have he : m+1 = r := by dsimp [m]; omega
    rw [he]
    exact (period_iff (p := p) r).1 hperiod
  change sInf _ = m
  apply le_antisymm (Nat.sInf_le hwork)
  have hh := Nat.sInf_mem ⟨m, hwork⟩
  generalize sInf {j : ℕ | 1 ≤ j ∧ (prodCF p j).headD 0 = (prodCF p j).getLastD 0} = j at hh ⊢
  obtain ⟨hj, heq⟩ := hh
  by_contra! hlt
  have hjr : j < r := hlt.trans hmr
  have hjr' : j+1 < r := by dsimp [m] at hlt; omega
  exact no_zero _ (by omega) hjr' ((matching j hj hjr).mp heq)

end OMA.A213892Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a213892.main := by
  intro p hp
  let : Fact p.Prime := ⟨hp⟩
  rw [OMA.A213892Proof.every_F_iff]
  change (2 ≤ p ∧ OMA.S_oeis_a213892.h p = p) ↔ _
  rw [OMA.A213892Proof.h_eq_period_sub_one, and_iff_right hp.two_le]
  have := hp.two_le
  omega
