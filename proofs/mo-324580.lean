import OMAStatements.S_mo_324580

open OMA.S_mo_324580

namespace OMA.S_mo_324580

private lemma hecke_one (R : Type*) [CommRing R] (k : ℕ) (f : ℕ → R) :
    hecke R k 1 f = f := by
  funext m
  simp [hecke]

private lemma hecke_prime_apply (R : Type*) [CommRing R] (k p : ℕ) (hp : p.Prime)
    (f : ℕ → R) (m : ℕ) :
    hecke R k p f m = f (p * m) + if p ∣ m then (p : R) ^ (k - 1) * f (m / p) else 0 := by
  unfold hecke
  by_cases hpm : p ∣ m
  · have hgcd : Nat.gcd p m = p := Nat.gcd_eq_left hpm
    rw [hgcd, hp.divisors, Finset.sum_pair hp.ne_one.symm, if_pos hpm]
    simp only [Nat.cast_one, one_pow, one_mul, Nat.div_one]
    have hdiv : p * m / p ^ 2 = m / p := by
      rw [sq, Nat.mul_div_mul_left _ _ hp.pos]
    rw [hdiv]
  · have hgcd : Nat.gcd p m = 1 :=
      (hp.coprime_iff_not_dvd.mpr hpm).gcd_eq_one
    rw [hgcd, if_neg hpm]
    simp

private lemma dvd_mul_split_of_coprime {a b d : ℕ} (hcop : Nat.Coprime a b) (hd : d ∣ a * b) :
    d = Nat.gcd d a * Nat.gcd d b := by
  have hcg : Nat.Coprime (Nat.gcd d a) (Nat.gcd d b) :=
    (hcop.coprime_dvd_left (Nat.gcd_dvd_right d a)).coprime_dvd_right (Nat.gcd_dvd_right d b)
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr hd
  · exact hcg.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left d a) (Nat.gcd_dvd_left d b)

private lemma gcd_mul_left_of_coprime' {a b m : ℕ} (hcop : Nat.Coprime a b) :
    Nat.gcd (a * b) m = Nat.gcd a m * Nat.gcd b m := by
  have hcg : Nat.Coprime (Nat.gcd a m) (Nat.gcd b m) :=
    (hcop.coprime_dvd_left (Nat.gcd_dvd_left a m)).coprime_dvd_right (Nat.gcd_dvd_left b m)
  apply Nat.dvd_antisymm
  · have hsplit := dvd_mul_split_of_coprime hcop (Nat.gcd_dvd_left (a * b) m)
    rw [hsplit]
    exact mul_dvd_mul
      (Nat.dvd_gcd (Nat.gcd_dvd_right _ _) ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)))
      (Nat.dvd_gcd (Nat.gcd_dvd_right _ _) ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)))
  · exact hcg.mul_dvd_of_dvd_of_dvd
      (Nat.dvd_gcd ((Nat.gcd_dvd_left a m).trans (dvd_mul_right a b)) (Nat.gcd_dvd_right a m))
      (Nat.dvd_gcd ((Nat.gcd_dvd_left b m).trans (dvd_mul_left b a)) (Nat.gcd_dvd_right b m))

lemma hecke_mul_coprime (R : Type*) [CommRing R] (k a b : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) (f : ℕ → R) :
    hecke R k a (hecke R k b f) = hecke R k (a * b) f := by
  funext m
  simp only [hecke]
  have expand : ∀ x ∈ (Nat.gcd a m).divisors,
      (x : R) ^ (k - 1) * ∑ y ∈ (Nat.gcd b (a * m / x ^ 2)).divisors,
        (y : R) ^ (k - 1) * f (b * (a * m / x ^ 2) / y ^ 2) =
      ∑ y ∈ (Nat.gcd b m).divisors,
        ((x * y : ℕ) : R) ^ (k - 1) * f (a * b * m / (x * y) ^ 2) := by
    intro x hx
    have hx_dvd : x ∣ Nat.gcd a m := (Nat.mem_divisors.mp hx).1
    have hx_a : x ∣ a := hx_dvd.trans (Nat.gcd_dvd_left a m)
    have hx_m : x ∣ m := hx_dvd.trans (Nat.gcd_dvd_right a m)
    have hx_pos : 0 < x := Nat.pos_of_dvd_of_pos hx_a ha
    have hx_cop_b : Nat.Coprime b x := hcop.symm.coprime_dvd_right hx_a
    have hdiv_eq : a * m / x ^ 2 = (a / x) * (m / x) := by
      obtain ⟨a', ha'⟩ := hx_a
      obtain ⟨m', hm'⟩ := hx_m
      subst ha'; subst hm'
      have h1 : x * a' * (x * m') = x ^ 2 * (a' * m') := by ring
      rw [h1, Nat.mul_div_right _ (by positivity),
        Nat.mul_div_right _ hx_pos, Nat.mul_div_right _ hx_pos]
    have hgcd_eq : Nat.gcd b (a * m / x ^ 2) = Nat.gcd b m := by
      have hcop_ax : Nat.Coprime b (a / x) :=
        hcop.symm.coprime_dvd_right (Nat.div_dvd_of_dvd hx_a)
      rw [hdiv_eq, Nat.gcd_comm, hcop_ax.symm.gcd_mul_left_cancel]
      have h2 : Nat.gcd b m = Nat.gcd (x * (m / x)) b := by
        rw [Nat.mul_div_cancel' hx_m, Nat.gcd_comm]
      rw [h2, hx_cop_b.symm.gcd_mul_left_cancel]
    rw [hgcd_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hx2_dvd : x ^ 2 ∣ a * m := by rw [sq]; exact mul_dvd_mul hx_a hx_m
    have harg : b * (a * m / x ^ 2) / y ^ 2 = a * b * m / (x * y) ^ 2 := by
      rw [(Nat.mul_div_assoc b hx2_dvd).symm, Nat.div_div_eq_div_mul]
      congr 1 <;> ring
    rw [harg, Nat.cast_mul, ← mul_assoc, ← mul_pow]
  rw [Finset.sum_congr rfl expand, ← Finset.sum_product']
  have hgcd_a_ne : Nat.gcd a m ≠ 0 := (Nat.gcd_pos_of_pos_left m ha).ne'
  have hgcd_b_ne : Nat.gcd b m ≠ 0 := (Nat.gcd_pos_of_pos_left m hb).ne'
  have hgcd_ab_ne : Nat.gcd (a * b) m ≠ 0 := (Nat.gcd_pos_of_pos_left m (Nat.mul_pos ha hb)).ne'
  refine Finset.sum_nbij (fun p : ℕ × ℕ => p.1 * p.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨x, y⟩ hp
    simp only [Finset.mem_product, Nat.mem_divisors] at hp ⊢
    refine ⟨?_, hgcd_ab_ne⟩
    rw [gcd_mul_left_of_coprime' hcop]
    exact mul_dvd_mul hp.1.1 hp.2.1
  · rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ heq
    simp only [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors] at h₁ h₂
    have hx₁ : x₁ ∣ a := h₁.1.1.trans (Nat.gcd_dvd_left a m)
    have hy₁ : y₁ ∣ b := h₁.2.1.trans (Nat.gcd_dvd_left b m)
    have hx₂ : x₂ ∣ a := h₂.1.1.trans (Nat.gcd_dvd_left a m)
    have hy₂ : y₂ ∣ b := h₂.2.1.trans (Nat.gcd_dvd_left b m)
    have hx1_eq : x₁ = Nat.gcd (x₁ * y₁) a := by
      have : Nat.Coprime y₁ a := hcop.symm.coprime_dvd_left hy₁
      rw [mul_comm, this.gcd_mul_left_cancel, Nat.gcd_eq_left hx₁]
    have hx2_eq : x₂ = Nat.gcd (x₂ * y₂) a := by
      have : Nat.Coprime y₂ a := hcop.symm.coprime_dvd_left hy₂
      rw [mul_comm, this.gcd_mul_left_cancel, Nat.gcd_eq_left hx₂]
    have hy1_eq : y₁ = Nat.gcd (x₁ * y₁) b := by
      have : Nat.Coprime x₁ b := hcop.coprime_dvd_left hx₁
      rw [this.gcd_mul_left_cancel, Nat.gcd_eq_left hy₁]
    have hy2_eq : y₂ = Nat.gcd (x₂ * y₂) b := by
      have : Nat.Coprime x₂ b := hcop.coprime_dvd_left hx₂
      rw [this.gcd_mul_left_cancel, Nat.gcd_eq_left hy₂]
    dsimp only at heq
    apply Prod.ext
    · dsimp only; rw [hx1_eq, hx2_eq, heq]
    · dsimp only; rw [hy1_eq, hy2_eq, heq]
  · intro d hd
    simp only [Finset.mem_coe, Nat.mem_divisors] at hd
    have hsplit : d = Nat.gcd d (Nat.gcd a m) * Nat.gcd d (Nat.gcd b m) := by
      have hcop_g : Nat.Coprime (Nat.gcd a m) (Nat.gcd b m) :=
        (hcop.coprime_dvd_left (Nat.gcd_dvd_left a m)).coprime_dvd_right (Nat.gcd_dvd_left b m)
      exact dvd_mul_split_of_coprime hcop_g (by rw [← gcd_mul_left_of_coprime' hcop]; exact hd.1)
    refine ⟨(Nat.gcd d (Nat.gcd a m), Nat.gcd d (Nat.gcd b m)), ?_, hsplit.symm⟩
    simp only [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors]
    exact ⟨⟨Nat.gcd_dvd_right _ _, hgcd_a_ne⟩, ⟨Nat.gcd_dvd_right _ _, hgcd_b_ne⟩⟩

private lemma hecke_prime_pow_eq_sum (R : Type*) [CommRing R] (k p : ℕ) (hp : p.Prime)
    (r : ℕ) (f : ℕ → R) (m : ℕ) :
    hecke R k (p ^ r) f m =
      ∑ j ∈ Finset.range (if m = 0 then r + 1 else min r (padicValNat p m) + 1),
        (p : R) ^ (j * (k - 1)) * f (p ^ r * m / p ^ (2 * j)) := by
  have : Fact p.Prime := ⟨hp⟩
  unfold hecke
  have hgcd : Nat.gcd (p ^ r) m = p ^ (if m = 0 then r else min r (padicValNat p m)) := by
    by_cases hm : m = 0
    · subst hm; simp
    · simp only [hm, ↓reduceIte]
      have h1 : padicValNat p (Nat.gcd (p ^ r) m) = min r (padicValNat p m) := by
        apply le_antisymm
        · exact le_min
            (((padicValNat_dvd_iff_le (pow_ne_zero r hp.ne_zero)).mp
              ((pow_padicValNat_dvd (p := p)).trans (Nat.gcd_dvd_left _ _))).trans_eq
              (padicValNat.prime_pow r))
            ((padicValNat_dvd_iff_le hm).mp
              ((pow_padicValNat_dvd (p := p)).trans (Nat.gcd_dvd_right _ _)))
        · exact (padicValNat_dvd_iff_le (Nat.gcd_pos_of_pos_left m (pow_pos hp.pos r)).ne').mp
            (Nat.dvd_gcd (pow_dvd_pow p (min_le_left _ _))
              ((pow_dvd_pow p (min_le_right _ _)).trans pow_padicValNat_dvd))
      have hdvd : Nat.gcd (p ^ r) m ∣ p ^ r := Nat.gcd_dvd_left _ _
      obtain ⟨t, ht_le, ht_eq⟩ := (Nat.dvd_prime_pow hp).mp hdvd
      rw [ht_eq] at h1 ⊢
      have : t = min r (padicValNat p m) := by simpa [padicValNat.prime_pow] using h1
      rw [this]
  rw [hgcd, Nat.divisors_prime_pow hp, Finset.sum_map]
  have hcongr : ∀ j, ((p ^ j : ℕ) : R) ^ (k - 1) * f (p ^ r * m / (p ^ j) ^ 2) =
      (p : R) ^ (j * (k - 1)) * f (p ^ r * m / p ^ (2 * j)) := fun j => by
    rw [Nat.cast_pow, ← pow_mul, ← pow_mul, mul_comm j 2]
  by_cases hm : m = 0
  · subst hm
    simp only [↓reduceIte, mul_zero, Nat.zero_div]
    exact Finset.sum_congr rfl fun j _ => by
      simp only [Function.Embedding.coeFn_mk, Nat.cast_pow, ← pow_mul]
  · simp only [hm, ↓reduceIte]
    exact Finset.sum_congr rfl fun j _ => hcongr j

lemma hecke_prime_pow_succ (R : Type*) [CommRing R] (k p r : ℕ) (hp : p.Prime)
    (hr : 1 ≤ r) (f : ℕ → R) (m : ℕ) :
    hecke R k (p ^ (r + 1)) f m =
      hecke R k p (hecke R k (p ^ r) f) m - (p : R) ^ (k - 1) * hecke R k (p ^ (r - 1)) f m := by
  rw [hecke_prime_apply R k p hp]
  by_cases hm : m = 0
  · subst hm
    simp only [mul_zero, dvd_zero, ↓reduceIte, Nat.zero_div]
    rw [hecke_prime_pow_eq_sum R k p hp (r + 1),
      hecke_prime_pow_eq_sum R k p hp r,
      hecke_prime_pow_eq_sum R k p hp (r - 1)]
    simp only [↓reduceIte, mul_zero, Nat.zero_div]
    have hshift : ∀ t : ℕ, (p : R) ^ (k - 1) * ∑ j ∈ Finset.range t, (p : R) ^ (j * (k - 1)) * f 0 =
        ∑ j ∈ Finset.range t, (p : R) ^ ((j + 1) * (k - 1)) * f 0 := fun t => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_assoc, ← pow_add, add_mul, one_mul, add_comm]
    have hsplit : ∀ s : ℕ,
        ∑ j ∈ Finset.range (s + 1), (p : R) ^ (j * (k - 1)) * f 0 =
        f 0 + ∑ j ∈ Finset.range s, (p : R) ^ ((j + 1) * (k - 1)) * f 0 := fun s => by
      rw [Finset.sum_range_succ']; simp [add_comm]
    have hrr : r - 1 + 1 = r := Nat.sub_add_cancel hr
    rw [hrr, hshift (r + 1), hshift r, hsplit (r + 1), hsplit r]
    ring
  · have hpm_ne : p * m ≠ 0 := Nat.mul_ne_zero hp.ne_zero hm
    have hv_pm : padicValNat p (p * m) = padicValNat p m + 1 := by
      have : Fact p.Prime := ⟨hp⟩
      rw [padicValNat.mul hp.ne_zero hm, padicValNat.self hp.one_lt, add_comm]
    have harg1 : ∀ j : ℕ, p ^ r * (p * m) / p ^ (2 * j) = p ^ (r + 1) * m / p ^ (2 * j) := fun j => by
      congr 1; rw [pow_succ]; ring
    have harg2 : ∀ j : ℕ, p ^ (r - 1) * m / p ^ (2 * j) = p ^ (r + 1) * m / p ^ (2 * (j + 1)) := fun j => by
      have hnum : p ^ (r + 1) * m = p ^ 2 * (p ^ (r - 1) * m) := by
        have : r + 1 = 2 + (r - 1) := by omega
        rw [this, pow_add]; ring
      have hden : p ^ (2 * (j + 1)) = p ^ 2 * p ^ (2 * j) := by
        rw [show 2 * (j + 1) = 2 + 2 * j by omega, pow_add]
      rw [hnum, hden, Nat.mul_div_mul_left _ _ (pow_pos hp.pos 2)]
    rw [hecke_prime_pow_eq_sum R k p hp (r + 1) f m,
      hecke_prime_pow_eq_sum R k p hp r f (p * m),
      hecke_prime_pow_eq_sum R k p hp (r - 1) f m]
    simp only [hm, hpm_ne, ↓reduceIte, hv_pm, harg1]
    have hshift_r1 : (p : R) ^ (k - 1) * ∑ j ∈ Finset.range (min (r - 1) (padicValNat p m) + 1),
          (p : R) ^ (j * (k - 1)) * f (p ^ (r - 1) * m / p ^ (2 * j)) =
        ∑ j ∈ Finset.range (min (r - 1) (padicValNat p m) + 1),
          (p : R) ^ ((j + 1) * (k - 1)) * f (p ^ (r + 1) * m / p ^ (2 * (j + 1))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [harg2 j, ← mul_assoc, ← pow_add, add_mul, one_mul, add_comm]
    rw [hshift_r1]
    have hmin_eq : min (r - 1) (padicValNat p m) + 1 = min r (padicValNat p m + 1) := by omega
    rw [hmin_eq, Finset.sum_range_succ' (f := fun j => (p : R) ^ (j * (k - 1)) * f (p ^ (r + 1) * m / p ^ (2 * j)))]
    simp only [zero_mul, pow_zero, one_mul, Nat.div_one]
    by_cases hpm : p ∣ m
    · have hv_pos : 1 ≤ padicValNat p m := by
        have : Fact p.Prime := ⟨hp⟩
        exact one_le_padicValNat_of_dvd (p := p) hm hpm
      have hmp_ne : m / p ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hpm) hp.pos).ne'
      have hv_mp : padicValNat p (m / p) = padicValNat p m - 1 := by
        have : Fact p.Prime := ⟨hp⟩
        have hmul := padicValNat.mul (p := p) hp.ne_zero hmp_ne
        rw [Nat.mul_div_cancel' hpm, padicValNat.self hp.one_lt] at hmul
        omega
      have harg3 : ∀ j : ℕ, p ^ r * (m / p) / p ^ (2 * j) = p ^ (r + 1) * m / p ^ (2 * (j + 1)) := fun j => by
        have hnum : p ^ (r + 1) * m = p ^ 2 * (p ^ r * (m / p)) := by
          have : m = p * (m / p) := (Nat.mul_div_cancel' hpm).symm
          conv_lhs => rw [this, pow_succ]
          ring
        have hden : p ^ (2 * (j + 1)) = p ^ 2 * p ^ (2 * j) := by
          rw [show 2 * (j + 1) = 2 + 2 * j by omega, pow_add]
        rw [hnum, hden, Nat.mul_div_mul_left _ _ (pow_pos hp.pos 2)]
      rw [if_pos hpm, hecke_prime_pow_eq_sum R k p hp r f (m / p)]
      simp only [hmp_ne, ↓reduceIte, hv_mp]
      have hshift_mp : (p : R) ^ (k - 1) * ∑ j ∈ Finset.range (min r (padicValNat p m - 1) + 1),
            (p : R) ^ (j * (k - 1)) * f (p ^ r * (m / p) / p ^ (2 * j)) =
          ∑ j ∈ Finset.range (min r (padicValNat p m - 1) + 1),
            (p : R) ^ ((j + 1) * (k - 1)) * f (p ^ (r + 1) * m / p ^ (2 * (j + 1))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [harg3 j, ← mul_assoc, ← pow_add, add_mul, one_mul, add_comm]
      rw [hshift_mp]
      have hmin2 : min r (padicValNat p m - 1) + 1 = min (r + 1) (padicValNat p m) := by omega
      rw [hmin2, Finset.sum_range_succ' (f := fun j => (p : R) ^ (j * (k - 1)) * f (p ^ (r + 1) * m / p ^ (2 * j)))]
      simp only [zero_mul, pow_zero, one_mul, Nat.div_one]
      ring
    · have hv0 : padicValNat p m = 0 := padicValNat.eq_zero_of_not_dvd hpm
      rw [if_neg hpm, hv0]
      simp only [Nat.zero_le, min_eq_right, min_eq_left, zero_add, Finset.range_one,
        Finset.sum_singleton, zero_mul, pow_zero, add_zero]
      rw [min_eq_right hr, Finset.sum_range_succ' (f := fun j => (p : R) ^ (j * (k - 1)) * f (p ^ (r + 1) * m / p ^ (2 * j)))]
      simp only [zero_mul, pow_zero, one_mul]
      ring

private lemma hecke_sub_const (R : Type*) [CommRing R] (k n : ℕ) (g h : ℕ → R) (c : R) :
    hecke R k n (fun x => g x - c * h x) = fun m => hecke R k n g m - c * hecke R k n h m := by
  funext m
  simp only [hecke, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun d _ => by ring

private lemma hecke_prime_comm_pow (R : Type*) [CommRing R] (k p : ℕ) (hp : p.Prime)
    (r : ℕ) (f : ℕ → R) :
    hecke R k p (hecke R k (p ^ r) f) = hecke R k (p ^ r) (hecke R k p f) := by
  induction r using Nat.strong_induction_on generalizing f with
  | h r ih =>
    match r with
    | 0 => simp [hecke_one]
    | 1 => simp
    | s + 2 =>
      funext m
      have hr : 1 ≤ s + 1 := Nat.succ_pos s
      have h1 : hecke R k (p ^ (s + 2)) f =
          fun n => hecke R k p (hecke R k (p ^ (s + 1)) f) n -
            (p : R) ^ (k - 1) * hecke R k (p ^ s) f n := by
        funext n; exact hecke_prime_pow_succ R k p (s + 1) hp hr f n
      have h2 := hecke_prime_pow_succ R k p (s + 1) hp hr (hecke R k p f) m
      rw [h1, hecke_sub_const, h2,
        ih (s + 1) (by omega) f, ih s (by omega) f]
      rfl

private lemma hecke_pow_comm_pow (R : Type*) [CommRing R] (k p : ℕ) (hp : p.Prime)
    (i j : ℕ) (f : ℕ → R) :
    hecke R k (p ^ i) (hecke R k (p ^ j) f) = hecke R k (p ^ j) (hecke R k (p ^ i) f) := by
  induction i using Nat.strong_induction_on generalizing f with
  | h i ih =>
    match i with
    | 0 => simp [hecke_one]
    | 1 => simpa using hecke_prime_comm_pow R k p hp j f
    | s + 2 =>
      funext m
      have hr : 1 ≤ s + 1 := Nat.succ_pos s
      have hL : hecke R k (p ^ (s + 2)) (hecke R k (p ^ j) f) m =
          hecke R k p (hecke R k (p ^ (s + 1)) (hecke R k (p ^ j) f)) m -
            (p : R) ^ (k - 1) * hecke R k (p ^ s) (hecke R k (p ^ j) f) m :=
        hecke_prime_pow_succ R k p (s + 1) hp hr (hecke R k (p ^ j) f) m
      have hR_eq : hecke R k (p ^ (s + 2)) f =
          fun n => hecke R k p (hecke R k (p ^ (s + 1)) f) n -
            (p : R) ^ (k - 1) * hecke R k (p ^ s) f n := by
        funext n; exact hecke_prime_pow_succ R k p (s + 1) hp hr f n
      rw [hL, hR_eq, hecke_sub_const,
        ih (s + 1) (by omega) f, ih s (by omega) f,
        hecke_prime_comm_pow R k p hp j (hecke R k (p ^ (s + 1)) f)]

lemma hecke_comm (R : Type*) [CommRing R] (k a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (f : ℕ → R) :
    hecke R k a (hecke R k b f) = hecke R k b (hecke R k a f) := by
  induction a using Nat.strong_induction_on generalizing b f with
  | h a iha =>
    by_cases ha1 : a = 1
    · subst ha1; simp [hecke_one]
    · set p := a.minFac
      have hp : p.Prime := Nat.minFac_prime ha1
      have hp_dvd_a : p ∣ a := Nat.minFac_dvd a
      set i := padicValNat p a
      set a' := a / p ^ i
      have ha_eq : a = p ^ i * a' := (Nat.mul_div_cancel' pow_padicValNat_dvd).symm
      have hi_pos : 0 < i := by
        have : Fact p.Prime := ⟨hp⟩
        exact one_le_padicValNat_of_dvd ha.ne' hp_dvd_a
      have ha'_pos : 0 < a' := Nat.div_pos (Nat.le_of_dvd ha pow_padicValNat_dvd) (pow_pos hp.pos i)
      have ha'_cop : Nat.Coprime (p ^ i) a' := by
        have : Fact p.Prime := ⟨hp⟩
        apply Nat.Coprime.pow_left
        rw [hp.coprime_iff_not_dvd]
        intro hpa'
        have h1 : p ^ (i + 1) ∣ a := by
          rw [ha_eq, pow_succ]
          exact mul_dvd_mul_left (p ^ i) hpa'
        have h2 : i + 1 ≤ i := (padicValNat_dvd_iff_le ha.ne').mp h1
        omega
      have ha'_lt : a' < a := by
        have h1 : 1 < p ^ i := Nat.one_lt_pow hi_pos.ne' hp.one_lt
        exact Nat.div_lt_self ha h1
      set j := padicValNat p b
      set b' := b / p ^ j
      have hb_eq : b = p ^ j * b' := (Nat.mul_div_cancel' pow_padicValNat_dvd).symm
      have hb'_pos : 0 < b' := Nat.div_pos (Nat.le_of_dvd hb pow_padicValNat_dvd) (pow_pos hp.pos j)
      have hb'_cop : Nat.Coprime (p ^ j) b' := by
        have : Fact p.Prime := ⟨hp⟩
        apply Nat.Coprime.pow_left
        rw [hp.coprime_iff_not_dvd]
        intro hpb'
        have h1 : p ^ (j + 1) ∣ b := by
          rw [hb_eq, pow_succ]
          exact mul_dvd_mul_left (p ^ j) hpb'
        have h2 : j + 1 ≤ j := (padicValNat_dvd_iff_le hb.ne').mp h1
        omega
      have hcop_pi_b' : Nat.Coprime (p ^ i) b' := by
        have : Fact p.Prime := ⟨hp⟩
        apply Nat.Coprime.pow_left
        rw [hp.coprime_iff_not_dvd]
        intro hpb'
        have h1 : p ^ (j + 1) ∣ b := by rw [hb_eq, pow_succ]; exact mul_dvd_mul_left (p ^ j) hpb'
        have h2 : j + 1 ≤ j := (padicValNat_dvd_iff_le hb.ne').mp h1
        omega
      have hcop_a'_pj : Nat.Coprime a' (p ^ j) := by
        have : Fact p.Prime := ⟨hp⟩
        apply Nat.Coprime.pow_right
        exact (hp.coprime_iff_not_dvd.mpr (fun hpa' => by
          have h1 : p ^ (i + 1) ∣ a := by rw [ha_eq, pow_succ]; exact mul_dvd_mul_left (p ^ i) hpa'
          have h2 : i + 1 ≤ i := (padicValNat_dvd_iff_le ha.ne').mp h1
          omega)).symm
      have hpi_comm_b : ∀ g : ℕ → R,
          hecke R k (p ^ i) (hecke R k b g) = hecke R k b (hecke R k (p ^ i) g) := fun g => by
        rw [hb_eq,
          ← hecke_mul_coprime R k (p ^ j) b' (pow_pos hp.pos j) hb'_pos hb'_cop g,
          ← hecke_mul_coprime R k (p ^ j) b' (pow_pos hp.pos j) hb'_pos hb'_cop (hecke R k (p ^ i) g),
          hecke_pow_comm_pow R k p hp i j (hecke R k b' g)]
        have h1 : hecke R k (p ^ i) (hecke R k b' g) = hecke R k b' (hecke R k (p ^ i) g) := by
          rw [hecke_mul_coprime R k (p ^ i) b' (pow_pos hp.pos i) hb'_pos hcop_pi_b' g,
            hecke_mul_coprime R k b' (p ^ i) hb'_pos (pow_pos hp.pos i) hcop_pi_b'.symm g,
            mul_comm]
        rw [h1]
      rw [ha_eq,
        ← hecke_mul_coprime R k (p ^ i) a' (pow_pos hp.pos i) ha'_pos ha'_cop (hecke R k b f),
        ← hecke_mul_coprime R k (p ^ i) a' (pow_pos hp.pos i) ha'_pos ha'_cop f,
        iha a' ha'_lt b ha'_pos hb f,
        hpi_comm_b (hecke R k a' f)]

end OMA.S_mo_324580

theorem OMA.solution : type_of% @OMA.S_mo_324580.main := by
  intro R _ k
  refine ⟨OMA.S_mo_324580.hecke_mul_coprime R k,
    OMA.S_mo_324580.hecke_prime_pow_succ R k,
    OMA.S_mo_324580.hecke_comm R k, ?_⟩
  intro f lam hf1 hlam n hn
  have h := congrFun (hlam n hn) 1
  simp only [hecke, Nat.gcd_one_right, Nat.divisors_one, Finset.sum_singleton,
    Nat.cast_one, one_pow, one_mul, mul_one, Nat.div_one, hf1] at h
  exact h.symm
