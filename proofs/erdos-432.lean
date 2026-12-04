import OMAStatements.S_erdos_432
open OMA.S_erdos_432
open Filter
open scoped Topology

lemma erdos432_modular_count (S : Set ℕ) (m k : ℕ) (hm : 0 < m)
    (hS : ∀ x ∈ S, x < k * m ∧ m.Coprime x) :
    S.ncard ≤ k * m.totient := by
  classical
  let R := (Finset.range m).filter (fun a => m.Coprime a)
  have hc : R.card = m.totient := (Nat.totient_eq_card_coprime m).symm
  have h := Set.ncard_le_ncard_of_injOn
    (s := S) (t := (↑((Finset.range k).product R) : Set (ℕ × ℕ)))
    (fun x => (x / m, x % m)) (by
      intro x hx
      rcases hS x hx with ⟨hb, hp⟩
      apply Finset.mem_product.mpr
      refine ⟨Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hm).mpr hb), ?_⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr (Nat.mod_lt x hm), ?_⟩
      change m.gcd (x % m) = 1
      rw [Nat.gcd_comm m (x % m), ← Nat.gcd_rec m x]
      exact hp) (by
      intro x hx y hy he
      have hq : x / m = y / m := congrArg Prod.fst he
      have hr : x % m = y % m := congrArg Prod.snd he
      calc
        x = x % m + m * (x / m) := (Nat.mod_add_div x m).symm
        _ = y % m + m * (y / m) := by rw [hr, hq]
        _ = y := Nat.mod_add_div y m)
  have hp := Finset.card_product (Finset.range k) R
  change ((Finset.range k).product R).card = _ at hp
  simpa only [Set.ncard_coe_finset, hp, Finset.card_range, hc] using h

lemma erdos432_totient_bound (m d : ℕ) (hm : 0 < m) (hd : d ∣ m) :
    m.totient ≤ d * (m / d).totient := by
  have hp : (m / d) * d = m := Nat.div_mul_cancel hd
  have hp' : d * (m / d) = m := by simpa [Nat.mul_comm] using hp
  have hpos : 0 < m / d := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, Nat.zero_mul] at hp
    exact hm.ne' hp.symm
  have hd' : m / d ∣ m := ⟨d, hp.symm⟩
  let F := (Finset.range m).filter (fun x => m.Coprime x)
  have h := erdos432_modular_count (↑F : Set ℕ) (m / d) d hpos (by
    intro x hx
    have hx' := Finset.mem_filter.mp (show x ∈ F from hx)
    refine ⟨?_, hx'.2.of_dvd_left hd'⟩
    rw [hp']
    exact Finset.mem_range.mp hx'.1)
  rwa [Set.ncard_coe_finset, ← Nat.totient_eq_card_coprime] at h

lemma erdos432_small_totient (e : ℝ) (he : 0 < e) :
    ∃ m : ℕ, 0 < m ∧ (m.totient : ℝ) / (m : ℝ) < e := by
  classical
  obtain ⟨k, hk⟩ := eventually_atTop.mp
    (tendsto_atTop.mp Real.tendsto_sum_range_one_div_nat_succ_atTop (2 / e))
  let m := k.factorial
  have hm : 0 < m := Nat.factorial_pos k
  refine ⟨m, hm, ?_⟩
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hprod : ∀ i ∈ Finset.range k, (m / i.succ) * i.succ = m := by
    intro i hi
    exact Nat.div_mul_cancel (Nat.dvd_factorial (Nat.succ_pos i) (Finset.mem_range.mp hi))
  let F := (Finset.range k).image (fun i => m / i.succ)
  have hsub : F ⊆ m.divisors := by
    intro d hd
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hd
    exact Nat.mem_divisors.mpr ⟨⟨i.succ, (hprod i hi).symm⟩, hm.ne'⟩
  have h₁ : (∑ i ∈ Finset.range k, (1 / ((i : ℝ) + 1)) * (m.totient : ℝ)) ≤
      ∑ i ∈ Finset.range k, ((m / i.succ).totient : ℝ) := by
    apply Finset.sum_le_sum
    intro i hi
    have hd := Nat.dvd_factorial (Nat.succ_pos i) (Finset.mem_range.mp hi)
    have h := erdos432_totient_bound m i.succ hm hd
    have hR : (m.totient : ℝ) ≤ ((i : ℝ) + 1) * ((m / i.succ).totient : ℝ) := by
      exact_mod_cast h
    rw [one_div, inv_mul_eq_div]
    exact (div_le_iff₀ (by positivity : 0 < (i : ℝ) + 1)).mpr (by simpa [mul_comm] using hR)
  have hinj : Set.InjOn (fun i : ℕ => m / i.succ) (↑(Finset.range k) : Set ℕ) := by
    intro i hi j hj heq
    change m / i.succ = m / j.succ at heq
    have hi' := hprod i hi
    have hj' := hprod j hj
    have hip : 0 < m / i.succ := by
      apply Nat.pos_of_ne_zero
      intro hz
      rw [hz, Nat.zero_mul] at hi'
      exact hm.ne' hi'.symm
    rw [← heq] at hj'
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hip (hi'.trans hj'.symm))
  have h₂ : (∑ i ∈ Finset.range k, ((m / i.succ).totient : ℝ)) ≤ (m : ℝ) := by
    rw [← Finset.sum_image (f := fun d : ℕ => (d.totient : ℝ)) hinj]
    calc
      _ ≤ ∑ d ∈ m.divisors, (d.totient : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
      _ = _ := by exact_mod_cast Nat.sum_totient m
  rw [← Finset.sum_mul] at h₁
  have hh := h₁.trans h₂
  have hk' := hk k le_rfl
  change 2 / e ≤ ∑ i ∈ Finset.range k, 1 / ((i : ℝ) + 1) at hk'
  have hmul := mul_le_mul_of_nonneg_left hk' (show 0 ≤ (m.totient : ℝ) by positivity)
  have hb : (m.totient : ℝ) * (2 / e) ≤ (m : ℝ) :=
    hmul.trans (by simpa [mul_comm] using hh)
  rw [← mul_div_assoc] at hb
  have hh' := (div_le_iff₀ he).mp hb
  apply (div_lt_iff₀ hmR).mpr
  have hpos := mul_pos he hmR
  nlinarith

lemma erdos432_window_bound (S : Set ℕ)
    (hS : ∀ x y, x ∈ S → y ∈ S → x ≠ y → x.gcd y = 1)
    (m n : ℕ) (hm : 0 < m) :
    (S ∩ Set.Icc 1 n).ncard ≤ (n / m + 1) * m.totient + (m + 1) := by
  classical
  let G := {x : ℕ | x ∈ S ∩ Set.Icc 1 n ∧ m.Coprime x}
  let E := {x : ℕ | x ∈ S ∩ Set.Icc 1 n ∧ ¬ m.Coprime x}
  have hu : S ∩ Set.Icc 1 n = G ∪ E := by
    ext x
    change _ ↔ (_ ∧ m.Coprime x) ∨ (_ ∧ ¬ m.Coprime x)
    tauto
  have hg : G.ncard ≤ (n / m + 1) * m.totient := by
    apply erdos432_modular_count G m (n / m + 1) hm
    intro x hx
    have hb : n < (n / m + 1) * m :=
      (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self (n / m))
    exact ⟨hx.1.2.2.trans_lt hb, hx.2⟩
  have hb : E.ncard ≤ m + 1 := by
    have hh := Set.ncard_le_ncard_of_injOn
      (s := E) (t := (↑(Finset.range (m + 1)) : Set ℕ)) (Nat.gcd m) (by
        intro x hx
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd hm (Nat.gcd_dvd_left m x)))) (by
        intro x hx y hy heq
        by_contra hn
        have hd : m.gcd x ∣ y := by
          rw [heq]
          exact Nat.gcd_dvd_right m y
        have hv := Nat.dvd_gcd (Nat.gcd_dvd_right m x) hd
        rw [hS x y hx.1.1 hy.1.1 hn] at hv
        exact hx.2 (Nat.dvd_one.mp hv))
    simpa only [Set.ncard_coe_finset, Finset.card_range] using hh
  rw [hu]
  exact (Set.ncard_union_le G E).trans (Nat.add_le_add hg hb)

theorem OMA.solution : type_of% @OMA.S_erdos_432.main := by
  intro A B hA hB h
  unfold upperDensity
  apply Tendsto.limsup_eq
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall (fun n => ha.trans_le (by positivity))
  · intro a ha
    obtain ⟨m, hm, hsmall⟩ := erdos432_small_totient (a / 2) (by positivity)
    have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
    obtain ⟨N, hN⟩ := exists_nat_gt (((m.totient : ℝ) + (m : ℝ) + 1) / (a / 2))
    filter_upwards [eventually_ge_atTop (max N 1)] with n hn
    have hnR : 0 < (n : ℝ) := by
      have : 1 ≤ n := (le_max_right N 1).trans hn
      exact_mod_cast this
    have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_left N 1).trans hn
    have herr : (m.totient : ℝ) + (m : ℝ) + 1 < (n : ℝ) * (a / 2) :=
      (div_lt_iff₀ (by positivity : 0 < a / 2)).mp (hN.trans_le hNn)
    have hq : (↑(n / m) : ℝ) ≤ (n : ℝ) / (m : ℝ) := by
      apply (le_div_iff₀ hmR).mpr
      exact_mod_cast Nat.div_mul_le_self n m
    have hh := erdos432_window_bound (sumset A B) h m n hm
    have hhR : ((sumset A B ∩ Set.Icc 1 n).ncard : ℝ) ≤
        ((↑(n / m) : ℝ) + 1) * (m.totient : ℝ) + ((m : ℝ) + 1) := by
      exact_mod_cast hh
    apply (div_lt_iff₀ hnR).mpr
    calc
      _ ≤ ((n : ℝ) / (m : ℝ) + 1) * (m.totient : ℝ) + ((m : ℝ) + 1) :=
        hhR.trans (add_le_add
          (mul_le_mul_of_nonneg_right (add_le_add hq le_rfl) (by positivity)) le_rfl)
      _ = (n : ℝ) * ((m.totient : ℝ) / (m : ℝ)) + ((m.totient : ℝ) + (m : ℝ) + 1) := by ring
      _ < a * (n : ℝ) := by
        have hv := mul_lt_mul_of_pos_left hsmall hnR
        linarith
