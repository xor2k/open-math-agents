import OMAStatements.S_mo_366137
import Mathlib

namespace OMA.H366

open OMA.S_mo_366137 OMA.S_mo_366137.CyclicTransport OMA.S_mo_366137.CyclicDisplacements
  OMA.S_mo_366137.CyclicDynamics OMA.S_mo_366137.CyclicAnswer

variable {n : ℕ} [NeZero n]

lemma part1 (k : ℕ) (p : Equiv.Perm (ZMod n)) (hb : banded p k) (x : ZMod n) :
    |signed p k x| ≤ k ∧ p x = x + (signed p k x : ZMod n) := by
  unfold signed
  split_ifs with h
  · refine ⟨by rw [abs_of_nonneg (by positivity)]; exact_mod_cast h, ?_⟩
    simp
  · have hb' := hb x
    have : (x - p x).val ≤ k := by
      rcases le_total (p x - x).val (x - p x).val with h1 | h1
      · rw [min_eq_left h1] at hb'; omega
      · rw [min_eq_right h1] at hb'; exact hb'
    refine ⟨by rw [abs_neg, abs_of_nonneg (by positivity)]; exact_mod_cast this, ?_⟩
    simp

lemma uniq_int (k : ℕ) (hk : 2 * k < n) (a b : ℤ) (ha : |a| ≤ k) (hb : |b| ≤ k)
    (h : (a : ZMod n) = (b : ZMod n)) : a = b := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  have : b - a = 0 := by
    apply Int.eq_zero_of_abs_lt_dvd h
    have h1 := abs_le.1 ha
    have h2 := abs_le.1 hb
    rw [abs_lt]
    constructor <;> omega
  omega

lemma sum_cast (k : ℕ) (p : Equiv.Perm (ZMod n)) (hb : banded p k) :
    (((∑ x, signed p k x : ℤ)) : ZMod n) = 0 := by
  push_cast
  have : ∀ x, ((signed p k x : ℤ) : ZMod n) = p x - x := by
    intro x
    rw [(part1 k p hb x).2]; ring
  simp only [this, Finset.sum_sub_distrib]
  rw [Equiv.sum_comp p (fun x => x)]
  ring

lemma part3 (k : ℕ) (p : Equiv.Perm (ZMod n)) (hb : banded p k) :
    sumDisplacement (signed p k) = (n : ℤ) * winding p k := by
  unfold sumDisplacement winding
  have hd : (n : ℤ) ∣ ∑ x, signed p k x := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact sum_cast k p hb
  rw [Int.mul_ediv_cancel' hd]

lemma sum_abs_le (k : ℕ) (p : Equiv.Perm (ZMod n)) (hb : banded p k) :
    |∑ x, signed p k x| ≤ (n : ℤ) * k := by
  calc |∑ x, signed p k x| ≤ ∑ x, |signed p k x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x : ZMod n, (k : ℤ) := Finset.sum_le_sum fun x _ => (part1 k p hb x).1
    _ = (n : ℤ) * k := by simp [ZMod.card]

lemma part4 (k : ℕ) (p : Equiv.Perm (ZMod n)) (hb : banded p k) :
    |winding p k| ≤ k := by
  have h3 := part3 k p hb
  have h := sum_abs_le k p hb
  unfold sumDisplacement at h3
  rw [h3, abs_mul] at h
  have hn : (0 : ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  rw [abs_of_pos hn] at h
  exact le_of_mul_le_mul_left h hn

lemma part7 (k : ℕ) (p : Equiv.Perm (ZMod n)) (hb : banded p k) (hw : winding p k = k) :
    ∀ x, p x = x + (k : ZMod n) := by
  have h3 := part3 k p hb
  unfold sumDisplacement at h3
  rw [hw] at h3
  have hle : ∀ x ∈ Finset.univ, signed p k x ≤ k := fun x _ => (abs_le.1 (part1 k p hb x).1).2
  have hsum : ∑ x, signed p k x = ∑ _x : ZMod n, (k : ℤ) := by
    rw [h3]; simp [ZMod.card]
  have heq := (Finset.sum_eq_sum_iff_of_le hle).1 hsum
  intro x
  rw [(part1 k p hb x).2, heq x (Finset.mem_univ _)]
  simp

lemma part8 (k : ℕ) (p : Equiv.Perm (ZMod n)) (hb : banded p k) (m : ℕ) :
    (∀ x, (p^m) x = x+(accumulated p (signed p k) m x : ZMod n)) ∧
      (∀ x, |accumulated p (signed p k) m x| ≤ (m:ℤ)*k) ∧
      sumDisplacement (accumulated p (signed p k) m) = (n:ℤ)*(m*winding p k) := by
  induction m with
  | zero =>
    refine ⟨fun x => by simp [accumulated], fun x => by simp [accumulated], by simp [sumDisplacement, accumulated]⟩
  | succ m ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨fun x => ?_, fun x => ?_, ?_⟩
    · rw [pow_succ', Equiv.Perm.mul_apply, (part1 k p hb ((p ^ m) x)).2]
      simp only [accumulated]
      push_cast
      rw [← add_assoc, ← h1 x, Equiv.Perm.coe_pow]
    · simp only [accumulated]
      calc |accumulated p (signed p k) m x + signed p k ((p ^ m) x)|
          ≤ |accumulated p (signed p k) m x| + |signed p k ((p ^ m) x)| := abs_add_le _ _
        _ ≤ (m : ℤ) * k + k := add_le_add (h2 x) (part1 k p hb _).1
        _ = ((m + 1 : ℕ) : ℤ) * k := by push_cast; ring
    · unfold sumDisplacement at h3 ⊢
      simp only [accumulated, Finset.sum_add_distrib, h3]
      rw [Equiv.sum_comp (p ^ m) (signed p k)]
      have := part3 k p hb
      unfold sumDisplacement at this
      rw [this]
      push_cast
      ring

lemma part2 (k : ℕ) (hk : 2 * k < n) (p : Equiv.Perm (ZMod n)) (hb : banded p k)
    (h' : ZMod n → ℤ) (hh : ∀ x, |h' x| ≤ k ∧ p x = x + (h' x : ZMod n)) : h' = signed p k := by
  funext x
  apply uniq_int k hk _ _ (hh x).1 (part1 k p hb x).1
  have e1 := (hh x).2
  have e2 := (part1 k p hb x).2
  rw [e1] at e2
  exact add_left_cancel e2

def Phi (g : ZMod n → ℝ) (Y : ℕ) : ℝ := ∑ i ∈ Finset.range Y, g (i : ZMod n)

lemma tele (f : ZMod n → ℝ) (A d : ℕ) :
    |f ((A + d : ℕ) : ZMod n) - f (A : ZMod n)| ≤
      Phi (fun e => |f (e+1) - f e|) (A + d) - Phi (fun e => |f (e+1) - f e|) A := by
  induction d with
  | zero => simp
  | succ d ih =>
    have : Phi (fun e => |f (e+1) - f e|) (A + (d + 1)) =
        Phi (fun e => |f (e+1) - f e|) (A + d) + |f (((A + d : ℕ) : ZMod n) + 1) - f ((A + d : ℕ) : ZMod n)| := by
      unfold Phi
      rw [← add_assoc, Finset.sum_range_succ]
    rw [this]
    have e : (((A + (d+1) : ℕ)) : ZMod n) = ((A + d : ℕ) : ZMod n) + 1 := by push_cast; ring
    rw [e]
    calc |f (((A + d : ℕ) : ZMod n) + 1) - f (A : ZMod n)|
        ≤ |f (((A + d : ℕ) : ZMod n) + 1) - f ((A + d : ℕ) : ZMod n)| + |f ((A + d : ℕ) : ZMod n) - f (A : ZMod n)| :=
          abs_sub_le _ _ _
      _ ≤ _ := by linarith

lemma Phi_add_n (g : ZMod n → ℝ) (Y : ℕ) : Phi g (Y + n) = Phi g Y + ∑ e, g e := by
  unfold Phi
  rw [Finset.sum_range_add]
  congr 1
  have : ∀ i : ℕ, g ((Y + i : ℕ) : ZMod n) = (fun z : ZMod n => g ((Y : ZMod n) + z)) (i : ZMod n) := by
    intro i; push_cast; rfl
  simp_rw [this]
  rw [← Fin.sum_univ_eq_sum_range (fun i => (fun z : ZMod n => g ((Y : ZMod n) + z)) (i : ZMod n))]
  have hbij : Function.Bijective (fun i : Fin n => ((i : ℕ) : ZMod n)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp [ZMod.card]⟩
    intro i j hij
    apply Fin.ext
    have := congrArg ZMod.val hij
    simp only at this
    rwa [ZMod.val_cast_of_lt i.isLt, ZMod.val_cast_of_lt j.isLt] at this
  rw [hbij.sum_comp (fun z : ZMod n => g ((Y : ZMod n) + z))]
  exact Equiv.sum_comp (Equiv.addLeft (Y : ZMod n)) g

lemma Phi_mod (g : ZMod n → ℝ) (Y : ℕ) : Phi g Y = Phi g (Y % n) + (Y / n : ℕ) * ∑ e, g e := by
  conv_lhs => rw [← Nat.mod_add_div Y n]
  generalize Y / n = q
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, ← add_assoc, Phi_add_n, ih]
    push_cast; ring

/-- transport inequality (flux count: every edge is covered by exactly k - w arcs). -/
lemma core (k : ℕ) (hk : 2 * k < n) (p : Equiv.Perm (ZMod n)) (hb : banded p k)
    : ∃ N1 N2 : ZMod n → ℕ, (∀ x, N2 x ≤ N1 x ∧ N1 x ≤ N2 x + 2 * k ∧
      ((N1 x : ℕ) : ZMod n) = x + k ∧ ((N2 x : ℕ) : ZMod n) = p x) ∧
      (∀ x, (N1 x : ℤ) - N2 x = k - signed p k x) ∧
      ∀ g : ZMod n → ℝ, ∑ x, (Phi g (N1 x) - Phi g (N2 x)) =
        ((k:ℝ)-winding p k)*∑ e, g e := by
  set h := signed p k with hh
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hkn : k < n := by omega
  let N1 : ZMod n → ℕ := fun x => x.val + n + k
  let N2 : ZMod n → ℕ := fun x => ((x.val : ℤ) + n + h x).toNat
  have hhb : ∀ x, -(k : ℤ) ≤ h x ∧ h x ≤ k := fun x => abs_le.1 (part1 k p hb x).1
  have hN2 : ∀ x, ((N2 x : ℕ) : ℤ) = (x.val : ℤ) + n + h x := by
    intro x
    have := hhb x
    simp only [N2]
    rw [Int.toNat_of_nonneg (by omega)]
  have hle : ∀ x, N2 x ≤ N1 x := by
    intro x
    have := hN2 x
    have := hhb x
    simp only [N1]
    omega
  have c1 : ∀ x, ((N1 x : ℕ) : ZMod n) = x + k := by
    intro x; simp [N1]
  have c2 : ∀ x, ((N2 x : ℕ) : ZMod n) = p x := by
    intro x
    have : ((N2 x : ℕ) : ZMod n) = (((N2 x : ℕ) : ℤ) : ZMod n) := by push_cast; rfl
    rw [this, hN2 x, (part1 k p hb x).2]
    push_cast
    simp [hh]
  refine ⟨N1, N2, fun x => ⟨hle x, ?_, c1 x, c2 x⟩, fun x => ?_, ?_⟩
  · have := hN2 x
    have := hhb x
    simp only [N1]
    omega
  · have := hN2 x
    simp only [N1]
    push_cast
    omega
  · intro g
    have m1 : ∀ x, N1 x % n = (x + (k : ZMod n)).val := by
      intro x; rw [← c1 x, ZMod.val_natCast]
    have m2 : ∀ x, N2 x % n = (p x).val := by
      intro x; rw [← c2 x, ZMod.val_natCast]
    simp_rw [Phi_mod g (N1 _), Phi_mod g (N2 _), m1, m2]
    have s1 : ∑ x : ZMod n, Phi g (x + (k : ZMod n)).val = ∑ y : ZMod n, Phi g y.val :=
      Equiv.sum_comp (Equiv.addRight (k : ZMod n)) (fun y => Phi g y.val)
    have s2 : ∑ x : ZMod n, Phi g (p x).val = ∑ y : ZMod n, Phi g y.val :=
      Equiv.sum_comp p (fun y => Phi g y.val)
    have v1 : ∑ x : ZMod n, ((x + (k : ZMod n)).val : ℤ) = ∑ y : ZMod n, (y.val : ℤ) :=
      Equiv.sum_comp (Equiv.addRight (k : ZMod n)) (fun y => (y.val : ℤ))
    have v2 : ∑ x : ZMod n, ((p x).val : ℤ) = ∑ y : ZMod n, (y.val : ℤ) :=
      Equiv.sum_comp p (fun y => (y.val : ℤ))
    have key : (∑ x, ((N1 x / n : ℕ) : ℤ)) - ∑ x, ((N2 x / n : ℕ) : ℤ) = k - winding p k := by
      have d1 : ∀ x, (n : ℤ) * ((N1 x / n : ℕ) : ℤ) = (N1 x : ℤ) - ((x + (k : ZMod n)).val : ℤ) := by
        intro x
        have := Nat.div_add_mod (N1 x) n
        rw [m1] at this
        omega
      have d2 : ∀ x, (n : ℤ) * ((N2 x / n : ℕ) : ℤ) = (N2 x : ℤ) - ((p x).val : ℤ) := by
        intro x
        have := Nat.div_add_mod (N2 x) n
        rw [m2] at this
        omega
      have h3 := part3 k p hb
      unfold sumDisplacement at h3
      have hnz : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
      apply mul_left_cancel₀ hnz
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
      simp_rw [d1, d2]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, v1, v2]
      have e1 : ∑ x : ZMod n, (N1 x : ℤ) - ∑ x : ZMod n, (N2 x : ℤ) = ∑ x : ZMod n, ((k : ℤ) - h x) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro x _
        rw [hN2 x]
        simp only [N1]
        push_cast
        ring
      have e2 : ∑ x : ZMod n, ((k : ℤ) - h x) = n * k - n * winding p k := by
        rw [Finset.sum_sub_distrib, ← h3]
        simp [ZMod.card, hh]
      linarith
    have keyR : (∑ x, ((N1 x / n : ℕ) : ℝ)) - ∑ x, ((N2 x / n : ℕ) : ℝ) = k - (winding p k : ℝ) := by
      exact_mod_cast key
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, s1, s2,
      ← Finset.sum_mul, ← Finset.sum_mul, ← keyR]
    ring

lemma part5 (k : ℕ) (hk : 2 * k < n) (p : Equiv.Perm (ZMod n)) (hb : banded p k)
    (f : ZMod n → ℝ) :
    (∑ x, |f (x+(k:ZMod n))-f (p x)|) ≤ ((k:ℝ)-winding p k)*totalVariation f := by
  obtain ⟨N1, N2, hN, -, hsum'⟩ := core k hk p hb
  have hsum := hsum' (fun e => |f (e+1) - f e|)
  rw [show totalVariation f = ∑ e, |f (e+1) - f e| from rfl, ← hsum]
  apply Finset.sum_le_sum
  intro x _
  have := tele f (N2 x) (N1 x - N2 x)
  rw [Nat.add_sub_cancel' (hN x).1, (hN x).2.2.1, (hN x).2.2.2] at this
  exact this

lemma tele_eq (f : ZMod n → ℝ) (A d : ℕ)
    (h1 : ∀ j1 j2 : ℕ, j1 < d → j2 < d →
      f (((A + j1 : ℕ) : ZMod n) + 1) - f ((A + j1 : ℕ) : ZMod n) ≠ 0 →
      f (((A + j2 : ℕ) : ZMod n) + 1) - f ((A + j2 : ℕ) : ZMod n) ≠ 0 → j1 = j2) :
    |f ((A + d : ℕ) : ZMod n) - f (A : ZMod n)| =
      Phi (fun e => |f (e+1) - f e|) (A + d) - Phi (fun e => |f (e+1) - f e|) A := by
  unfold Phi
  rw [Finset.sum_range_add, add_sub_cancel_left]
  set D : ℕ → ℝ := fun j => f (((A + j : ℕ) : ZMod n) + 1) - f ((A + j : ℕ) : ZMod n) with hD
  have hsum : f ((A + d : ℕ) : ZMod n) - f (A : ZMod n) = ∑ j ∈ Finset.range d, D j := by
    have := Finset.sum_range_sub (fun j => f ((A + j : ℕ) : ZMod n)) d
    simp only [Nat.add_zero] at this
    rw [← this]
    apply Finset.sum_congr rfl
    intro j _
    simp only [hD]
    congr 2
    push_cast; ring
  rw [hsum]
  have hg : ∀ j, |f ((A + j : ℕ) + 1 : ZMod n) - f ((A + j : ℕ) : ZMod n)| = |D j| := by
    intro j
    simp only [hD]
  simp_rw [hg]
  by_cases hex : ∃ j ∈ Finset.range d, D j ≠ 0
  · obtain ⟨j, hj, hDj⟩ := hex
    have hz : ∀ i ∈ Finset.range d, i ≠ j → D i = 0 := by
      intro i hi hij
      by_contra hne
      exact hij (h1 i j (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) hne hDj)
    rw [Finset.sum_eq_single_of_mem j hj hz, Finset.sum_eq_single_of_mem j hj (fun i hi hij => by
      rw [hz i hi hij, abs_zero])]
  · push Not at hex
    rw [Finset.sum_eq_zero hex, Finset.sum_eq_zero (fun i hi => by rw [hex i hi, abs_zero]), abs_zero]

def arcF (L : ℕ) (x : ZMod n) : ℝ := if x.val < L then 1 else 0

lemma val_succ (e : ZMod n) : (e + 1).val = (e.val + 1) % n := by
  have : e + 1 = ((e.val + 1 : ℕ) : ZMod n) := by push_cast; simp
  rw [this, ZMod.val_natCast]

lemma jump_vals (L : ℕ) (hL0 : 0 < L) (hLn : L < n) (e : ZMod n) :
    |arcF L (e+1) - arcF L e| = (if e.val + 1 = L then 1 else 0) + (if e.val + 1 = n then 1 else 0) := by
  have hv := ZMod.val_lt e
  unfold arcF
  rw [val_succ]
  by_cases h : e.val + 1 < n
  · rw [Nat.mod_eq_of_lt h]
    split_ifs <;> norm_num <;> omega
  · have h3 : e.val + 1 = n := by omega
    rw [h3, Nat.mod_self]
    split_ifs <;> norm_num <;> omega

lemma jump_nz (L : ℕ) (hL0 : 0 < L) (hLn : L < n) (e : ZMod n)
    (h : arcF L (e+1) - arcF L e ≠ 0) : e.val + 1 = L ∨ e.val + 1 = n := by
  have := jump_vals L hL0 hLn e
  by_contra hc
  push Not at hc
  rw [if_neg hc.1, if_neg hc.2] at this
  simp at this
  exact h this

lemma sep (L k A j1 j2 : ℕ) (hLn : L < n) (h1 : 2 * k ≤ L) (h2 : 2 * k ≤ n - L)
    (hj : j1 < j2) (hd : j2 < j1 + 2 * k)
    (e1 : (A + j1) % n + 1 = L ∨ (A + j1) % n + 1 = n)
    (e2 : (A + j2) % n + 1 = L ∨ (A + j2) % n + 1 = n) : False := by
  have d1 := Nat.div_add_mod (A + j1) n
  have d2 := Nat.div_add_mod (A + j2) n
  have hq : (A + j1) / n ≤ (A + j2) / n := Nat.div_le_div_right (by omega)
  rcases Nat.lt_or_ge ((A + j1) / n) ((A + j2) / n) with hlt | hge
  · have : n * ((A + j1) / n) + n ≤ n * ((A + j2) / n) := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hlt
    generalize n * ((A + j1) / n) = M1 at *
    generalize n * ((A + j2) / n) = M2 at *
    omega
  · have : (A + j1) / n = (A + j2) / n := le_antisymm hq hge
    rw [this] at d1
    generalize n * ((A + j2) / n) = M at *
    omega

lemma tv_arc (L : ℕ) (hL0 : 0 < L) (hLn : L < n) : totalVariation (arcF (n := n) L) = 2 := by
  unfold totalVariation
  simp_rw [jump_vals L hL0 hLn]
  rw [Finset.sum_add_distrib]
  have hc : ∀ c : ℕ, c < n → (∑ e : ZMod n, (if e.val + 1 = c + 1 then (1 : ℝ) else 0)) = 1 := by
    intro c hc
    have : ∀ e : ZMod n, (e.val + 1 = c + 1) ↔ e = (c : ZMod n) := by
      intro e
      constructor
      · intro h
        have : e.val = c := by omega
        rw [← this, ZMod.natCast_zmod_val]
      · rintro rfl
        rw [ZMod.val_cast_of_lt hc]
    simp_rw [this]
    simp
  have a1 := hc (L - 1) (by omega)
  have a2 := hc (n - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at a1
  rw [Nat.sub_add_cancel (by omega)] at a2
  rw [a1, a2]; norm_num

/-- equality for an arc indicator with both arcs of length at least 2k. -/
lemma part6 (k : ℕ) (hk : 2 * k < n) (p : Equiv.Perm (ZMod n)) (hb : banded p k) :
    2≤n → 4*k≤n → ∃ f : ZMod n → ℝ, (∀ x, f x=0 ∨ f x=1) ∧ totalVariation f=2 ∧
      (∑ x, |f (x+(k:ZMod n))-f (p x)|)=2*((k:ℝ)-winding p k) := by
  intro h2n h4k
  set L := n / 2 with hLdef
  have hL0 : 0 < L := by omega
  have hLn : L < n := by omega
  have hk1 : 2 * k ≤ L := by omega
  have hk2 : 2 * k ≤ n - L := by omega
  refine ⟨arcF L, fun x => by unfold arcF; split_ifs <;> simp, tv_arc L hL0 hLn, ?_⟩
  obtain ⟨N1, N2, hN, -, hsum'⟩ := core k hk p hb
  have hsum := hsum' (fun e : ZMod n => |arcF L (e+1) - arcF L e|)
  rw [show (∑ e : ZMod n, |arcF L (e+1) - arcF L e|) = totalVariation (arcF (n := n) L) from rfl,
    tv_arc L hL0 hLn] at hsum
  have hx : ∀ x : ZMod n, |arcF L (x+(k:ZMod n)) - arcF L (p x)| =
      Phi (fun e : ZMod n => |arcF L (e+1) - arcF L e|) (N1 x) -
        Phi (fun e : ZMod n => |arcF L (e+1) - arcF L e|) (N2 x) := by
    intro x
    have hle := (hN x).1
    have hd := (hN x).2.1
    have := tele_eq (arcF L) (N2 x) (N1 x - N2 x) (by
      have key : ∀ j1 j2 : ℕ, j1 < j2 → j2 < N1 x - N2 x →
          arcF L (((N2 x + j1 : ℕ) : ZMod n) + 1) - arcF L ((N2 x + j1 : ℕ) : ZMod n) ≠ 0 →
          arcF L (((N2 x + j2 : ℕ) : ZMod n) + 1) - arcF L ((N2 x + j2 : ℕ) : ZMod n) ≠ 0 → False := by
        intro j1 j2 hj hj2 n1 n2
        have e1 := jump_nz L hL0 hLn _ n1
        have e2 := jump_nz L hL0 hLn _ n2
        rw [ZMod.val_natCast] at e1 e2
        exact sep L k (N2 x) j1 j2 hLn hk1 hk2 hj (by omega) e1 e2
      intro j1 j2 hj1 hj2 n1 n2
      rcases lt_trichotomy j1 j2 with h | h | h
      · exact (key j1 j2 h hj2 n1 n2).elim
      · exact h
      · exact (key j2 j1 h hj1 n2 n1).elim)
    rw [Nat.add_sub_cancel' hle, (hN x).2.2.1, (hN x).2.2.2] at this
    exact this
  simp_rw [hx]
  rw [hsum]
  ring

lemma Phi_diff (g : ZMod n → ℝ) (a d : ℕ) :
    Phi g (a + d) - Phi g a = ∑ i ∈ Finset.range d, g ((a + i : ℕ) : ZMod n) := by
  unfold Phi
  rw [Finset.sum_range_add, add_sub_cancel_left]

lemma Phi_diff_nonneg (g : ZMod n → ℝ) (hg : ∀ e, 0 ≤ g e) (a b : ℕ) (hab : a ≤ b) :
    0 ≤ Phi g b - Phi g a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [Phi_diff]
  exact Finset.sum_nonneg fun i _ => hg _

lemma Phi_diff_hit (e0 : ZMod n) (a d j : ℕ) (hj : j < d) (he : ((a + j : ℕ) : ZMod n) = e0) :
    1 ≤ Phi (fun e => if e = e0 then (1:ℝ) else 0) (a + d) - Phi (fun e => if e = e0 then (1:ℝ) else 0) a := by
  rw [Phi_diff]
  have := Finset.single_le_sum (f := fun i => (fun e => if e = e0 then (1:ℝ) else 0) ((a + i : ℕ) : ZMod n))
    (fun i _ => by positivity) (Finset.mem_range.2 hj)
  simp only [he, if_true] at this
  exact this

lemma cover_one (k : ℕ) (hk : 2 * k < n) (p : Equiv.Perm (ZMod n)) (hb : banded p k)
    (hw : winding p k = (k:ℤ)-1) (N1 N2 : ZMod n → ℕ) (hN : ∀ x, N2 x ≤ N1 x)
    (hsum : ∀ g : ZMod n → ℝ, ∑ x, (Phi g (N1 x) - Phi g (N2 x)) = ((k:ℝ)-winding p k)*∑ e, g e)
    (e0 : ZMod n) (z z' : ZMod n) (hzz : z ≠ z')
    (j : ℕ) (hj : j < N1 z - N2 z) (he : ((N2 z + j : ℕ) : ZMod n) = e0)
    (j' : ℕ) (hj' : j' < N1 z' - N2 z') (he' : ((N2 z' + j' : ℕ) : ZMod n) = e0) : False := by
  set g : ZMod n → ℝ := fun e => if e = e0 then (1:ℝ) else 0 with hg
  have h1 := hsum g
  have hw' : ((k:ℝ) - winding p k) = 1 := by rw [hw]; push_cast; ring
  rw [hw', one_mul] at h1
  have hg1 : ∑ e, g e = 1 := by simp [hg]
  rw [hg1] at h1
  have T1 := Phi_diff_hit e0 (N2 z) (N1 z - N2 z) j hj he
  have T2 := Phi_diff_hit e0 (N2 z') (N1 z' - N2 z') j' hj' he'
  rw [Nat.add_sub_cancel' (hN z)] at T1
  rw [Nat.add_sub_cancel' (hN z')] at T2
  have hnn : ∀ x ∈ (Finset.univ : Finset (ZMod n)), 0 ≤ Phi g (N1 x) - Phi g (N2 x) :=
    fun x _ => Phi_diff_nonneg g (fun e => by simp only [hg]; split_ifs <;> norm_num) _ _ (hN x)
  have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {z, z'})
    (fun x hx _ => hnn x hx)
  rw [Finset.sum_pair hzz] at this
  linarith

lemma part9b (k : ℕ) (hk : 2 * k < n) (p : Equiv.Perm (ZMod n)) (hb : banded p k)
    (hw : winding p k = (k:ℤ)-1) : ∀ x (j : ℕ), 0<j → j<gap p k x →
      comparePerm p k (x+(j:ZMod n))=x+(j:ZMod n) := by
  obtain ⟨N1, N2, hN, hlen, hsum⟩ := core k hk p hb
  intro x j hj0 hjg
  by_contra hne
  have hq : comparePerm p k (x + (j : ZMod n)) = p.symm (x + j) + k := rfl
  set z := p.symm x with hz
  set z' := p.symm (x + j) with hz'
  have hgap : (gap p k x : ℤ) = N1 z - N2 z := by
    have h1 := hlen z
    have h2 := (abs_le.1 (part1 k p hb z).1).2
    have : gap p k x = ((k:ℤ) - signed p k z).toNat := rfl
    rw [this, Int.toNat_of_nonneg (by omega), h1]
  have hl1 : j < N1 z - N2 z := by have := (hN z).1; omega
  have hne' : N2 z' ≠ N1 z' := by
    intro heq
    apply hne
    rw [hq, ← (hN z').2.2.1, ← heq, (hN z').2.2.2, hz', Equiv.apply_symm_apply]
  have hgk : gap p k x ≤ 2 * k := by
    have := (hN z).2.1; have := (hN z).1; omega
  have hzz : z ≠ z' := by
    intro h
    have : p z = p z' := by rw [h]
    rw [hz, hz', Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
    have h2 : ((j : ℕ) : ZMod n) = 0 := by
      have := congrArg (fun y => y - x) this
      simpa using this.symm
    rw [ZMod.natCast_eq_zero_iff] at h2
    have := Nat.le_of_dvd hj0 h2
    omega
  refine cover_one k hk p hb hw N1 N2 (fun x => (hN x).1) hsum (x + j) z z' hzz j hl1 ?_ 0
    (by have := (hN z').1; omega) ?_
  · push_cast
    rw [(hN z).2.2.2, hz, Equiv.apply_symm_apply]
  · simp only [Nat.add_zero]
    rw [(hN z').2.2.2, hz', Equiv.apply_symm_apply]

lemma cover_exists (k : ℕ) (p : Equiv.Perm (ZMod n))
    (hw : winding p k = (k:ℤ)-1) (N1 N2 : ZMod n → ℕ) (hN : ∀ x, N2 x ≤ N1 x)
    (hsum : ∀ g : ZMod n → ℝ, ∑ x, (Phi g (N1 x) - Phi g (N2 x)) = ((k:ℝ)-winding p k)*∑ e, g e)
    (e0 : ZMod n) : ∃ z, ∃ j < N1 z - N2 z, ((N2 z + j : ℕ) : ZMod n) = e0 := by
  by_contra hcon
  push Not at hcon
  set g : ZMod n → ℝ := fun e => if e = e0 then (1:ℝ) else 0 with hg
  have h1 := hsum g
  have hw' : ((k:ℝ) - winding p k) = 1 := by rw [hw]; push_cast; ring
  rw [hw', one_mul] at h1
  have hg1 : ∑ e, g e = 1 := by simp [hg]
  rw [hg1] at h1
  have h0 : ∀ x, Phi g (N1 x) - Phi g (N2 x) = 0 := by
    intro x
    have := Phi_diff g (N2 x) (N1 x - N2 x)
    rw [Nat.add_sub_cancel' (hN x)] at this
    rw [this]
    apply Finset.sum_eq_zero
    intro i hi
    simp only [hg]
    rw [if_neg (hcon x i (Finset.mem_range.1 hi))]
  simp only [h0, Finset.sum_const_zero] at h1
  norm_num at h1

/-- the cycle statement for winding k - 1. -/
lemma part9 (k : ℕ) (hk : 2 * k < n) (p : Equiv.Perm (ZMod n)) (hb : banded p k) :
    winding p k = (k:ℤ)-1 → (comparePerm p k).IsCycle ∧ (∀ x (j : ℕ), 0<j → j<gap p k x →
      comparePerm p k (x+(j:ZMod n))=x+(j:ZMod n)) := by
  intro hw
  refine ⟨?_, part9b k hk p hb hw⟩
  obtain ⟨N1, N2, hN, hlen, hsum⟩ := core k hk p hb
  set q := comparePerm p k with hqdef
  have hq : ∀ y, q y = p.symm y + k := fun y => rfl
  have hgapz : ∀ z, gap p k (p z) = N1 z - N2 z := by
    intro z
    have h1 := hlen z
    have h2 := (abs_le.1 (part1 k p hb z).1).2
    have : gap p k (p z) = ((k:ℤ) - signed p k z).toNat := by
      show ((k:ℤ) - signed p k (p.symm (p z))).toNat = _
      rw [Equiv.symm_apply_apply]
    rw [this]
    have := (hN z).1
    omega
  have hqz : ∀ z, q (p z) = ((N1 z : ℕ) : ZMod n) := by
    intro z; rw [hq, Equiv.symm_apply_apply, (hN z).2.2.1]
  have hpz : ∀ z, p z = ((N2 z : ℕ) : ZMod n) := fun z => ((hN z).2.2.2).symm
  have hmoved : ∀ z, 1 ≤ N1 z - N2 z → q (p z) ≠ p z := by
    intro z hl heq
    rw [hqz, hpz] at heq
    have h1 := (hN z).1
    have h2 := (hN z).2.1
    have : (((N1 z - N2 z : ℕ)) : ZMod n) = 0 := by
      rw [Nat.cast_sub h1, heq, sub_self]
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd hl this
    omega
  have hpred : ∀ y, q y ≠ y → ∃ z, 1 ≤ N1 z - N2 z ∧ q (p z) = y ∧ p z + ((N1 z - N2 z : ℕ) : ZMod n) = y := by
    intro y hy
    obtain ⟨z, j, hj, he⟩ := cover_exists k p hw N1 N2 (fun x => (hN x).1) hsum (y - 1)
    have hend : p z + ((N1 z - N2 z : ℕ) : ZMod n) = q (p z) := by
      rw [hqz, hpz, ← Nat.cast_add, Nat.add_sub_cancel' (hN z).1]
    rcases Nat.lt_or_ge (j + 1) (N1 z - N2 z) with hlt | hge
    · exfalso
      have := part9b k hk p hb hw (p z) (j + 1) (by omega) (by rw [hgapz]; exact hlt)
      have hy' : p z + ((j + 1 : ℕ) : ZMod n) = y := by
        have h' := he; push_cast at h'
        rw [hpz]; push_cast; rw [← add_assoc, h']; ring
      rw [hy'] at this
      exact hy this
    · have hjl : j + 1 = N1 z - N2 z := by omega
      have h' := he; push_cast at h'
      refine ⟨z, by omega, ?_, ?_⟩
      · rw [← hend, ← hjl, hpz]; push_cast; rw [← add_assoc, h']; ring
      · rw [← hjl, hpz]; push_cast; rw [← add_assoc, h']; ring
  obtain ⟨z0, j0, hj0, -⟩ := cover_exists k p hw N1 N2 (fun x => (hN x).1) hsum 0
  set x0 := p z0 with hx0
  have hx0m : q x0 ≠ x0 := hmoved z0 (by omega)
  refine ⟨x0, hx0m, ?_⟩
  intro y hy
  induction hD : (y - x0).val using Nat.strong_induction_on generalizing y with
  | _ D ih =>
    by_cases hD0 : D = 0
    · subst hD0
      rw [ZMod.val_eq_zero, sub_eq_zero] at hD
      rw [hD]
    · obtain ⟨z, hl, hqy, hsy⟩ := hpred y hy
      set L := N1 z - N2 z with hL
      have hyx : y - x0 = ((D : ℕ) : ZMod n) := by rw [← hD, ZMod.natCast_zmod_val]
      have hDn : D < n := by rw [← hD]; exact ZMod.val_lt _
      rcases Nat.lt_or_ge D L with hlt | hge
      · exfalso
        have := part9b k hk p hb hw (p z) (L - D) (by omega) (by rw [hgapz]; omega)
        have hx : p z + ((L - D : ℕ) : ZMod n) = x0 := by
          rw [Nat.cast_sub hlt.le]
          have : x0 = y - (D : ZMod n) := by rw [← hyx]; ring
          rw [this, ← hsy]; ring
        rw [hx] at this
        exact hx0m this
      · have hs : (p z - x0).val = D - L := by
          have : p z - x0 = ((D - L : ℕ) : ZMod n) := by
            rw [Nat.cast_sub hge, ← hyx, ← hsy]; ring
          rw [this, ZMod.val_cast_of_lt (by omega)]
        have := ih (D - L) (by omega) (hmoved z hl) hs
        rw [← hqy]
        exact (Equiv.Perm.sameCycle_apply_right).2 this

end OMA.H366

open OMA.H366 in
theorem OMA.solution : type_of% @OMA.S_mo_366137.main := by
  intro n k _ p hk hb
  exact ⟨fun x => part1 k p hb x, part2 k hk p hb, part3 k p hb, part4 k p hb, part5 k hk p hb,
    part6 k hk p hb, part7 k p hb, part8 k p hb, part9 k hk p hb⟩
