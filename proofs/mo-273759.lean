import OMAStatements.S_mo_273759
import Mathlib

namespace OMA.Helper

theorem l3 (n x y z : ℕ) (hx : x ∣ n) (hy : y ∣ n) (hz : z ∣ n) (hn : 0 < n)
    (hxn : 2 * x ≤ n) (hx2 : 2 ≤ x) (cxy : Nat.Coprime x y) (cxz : Nat.Coprime x z)
    (cyz : Nat.Coprime y z) : 2 * (x + y + z) ≤ n + 6 := by
  obtain ⟨q, rfl⟩ := hx
  have hyq : y ∣ q := Nat.Coprime.dvd_of_dvd_mul_left cxy.symm hy
  have hzq : z ∣ q := Nat.Coprime.dvd_of_dvd_mul_left cxz.symm hz
  have hyzq : y * z ∣ q := Nat.Coprime.mul_dvd_of_dvd_of_dvd cyz hyq hzq
  have hq : 0 < q := Nat.pos_of_mul_pos_left hn
  have hq2 : 2 ≤ q := by nlinarith
  have h1 := Nat.le_of_dvd hq hyzq
  have hy1 : 1 ≤ y := Nat.pos_of_dvd_of_pos hyq hq
  have hz1 : 1 ≤ z := Nat.pos_of_dvd_of_pos hzq hq
  nlinarith

theorem tri (n x : ℕ) (hx : x ∣ n) (h : 2 * x ≤ n) : 2 * x = n ∨ 3 * x ≤ n := by
  obtain ⟨q, rfl⟩ := hx
  rcases Nat.lt_or_ge q 3 with hq | hq
  · interval_cases q <;> omega
  · right; rw [Nat.mul_comm]; exact Nat.mul_le_mul_left x hq

theorem aux2 (n x y z : ℕ) (hx : 2 * x = n) (hy : 2 * y = n) (hz : z ∣ n)
    (F : ∀ t, t ∣ x → t ∣ y → t ∣ z → t = 1) : z ≤ 2 := by
  have hxy : x = y := by omega
  subst hxy
  have c : Nat.Coprime z x := by
    have := F (Nat.gcd x z) (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    exact Nat.Coprime.symm this
  rw [← hx] at hz
  exact Nat.le_of_dvd (by norm_num) (Nat.Coprime.dvd_of_dvd_mul_right c hz)

theorem l4 (n x y z w : ℕ) (hn : 2 ≤ n) (hx : x ∣ n) (hy : y ∣ n) (hz : z ∣ n) (hw : w ∣ n)
    (hx2 : 2 * x ≤ n) (hy2 : 2 * y ≤ n) (hz2 : 2 * z ≤ n) (hw2 : 2 * w ≤ n)
    (Fxyz : ∀ t, t ∣ x → t ∣ y → t ∣ z → t = 1)
    (Fxyw : ∀ t, t ∣ x → t ∣ y → t ∣ w → t = 1)
    (Fxzw : ∀ t, t ∣ x → t ∣ z → t ∣ w → t = 1)
    (Fyzw : ∀ t, t ∣ y → t ∣ z → t ∣ w → t = 1) :
    2 * (x + y + z + w) ≤ 3 * n + 6 := by
  have t1 := tri n x hx hx2
  have t2 := tri n y hy hy2
  have t3 := tri n z hz hz2
  have t4 := tri n w hw hw2
  have i1 : 2 * x = n → 2 * y = n → z ≤ 2 := fun a b => aux2 n x y z a b hz Fxyz
  have i2 : 2 * x = n → 2 * y = n → w ≤ 2 := fun a b => aux2 n x y w a b hw Fxyw
  have i3 : 2 * x = n → 2 * z = n → y ≤ 2 := fun a b => aux2 n x z y a b hy
    (fun t a b c => Fxyz t a c b)
  have i4 : 2 * x = n → 2 * z = n → w ≤ 2 := fun a b => aux2 n x z w a b hw Fxzw
  have i5 : 2 * x = n → 2 * w = n → y ≤ 2 := fun a b => aux2 n x w y a b hy
    (fun t a b c => Fxyw t a c b)
  have i6 : 2 * x = n → 2 * w = n → z ≤ 2 := fun a b => aux2 n x w z a b hz
    (fun t a b c => Fxzw t a c b)
  have i7 : 2 * y = n → 2 * z = n → x ≤ 2 := fun a b => aux2 n y z x a b hx
    (fun t a b c => Fxyz t c a b)
  have i8 : 2 * y = n → 2 * z = n → w ≤ 2 := fun a b => aux2 n y z w a b hw Fyzw
  have i9 : 2 * y = n → 2 * w = n → x ≤ 2 := fun a b => aux2 n y w x a b hx
    (fun t a b c => Fxyw t c a b)
  have i10 : 2 * y = n → 2 * w = n → z ≤ 2 := fun a b => aux2 n y w z a b hz
    (fun t a b c => Fyzw t a c b)
  have i11 : 2 * z = n → 2 * w = n → x ≤ 2 := fun a b => aux2 n z w x a b hx
    (fun t a b c => Fxzw t c a b)
  have i12 : 2 * z = n → 2 * w = n → y ≤ 2 := fun a b => aux2 n z w y a b hy
    (fun t a b c => Fyzw t c a b)
  clear Fxyz Fxyw Fxzw Fyzw hx hy hz hw
  rcases t1 with a1 | a1 <;> rcases t2 with a2 | a2 <;> rcases t3 with a3 | a3 <;>
    rcases t4 with a4 | a4 <;>
    (try have := i1 a1 a2) <;> (try have := i2 a1 a2) <;> (try have := i3 a1 a3) <;>
    (try have := i4 a1 a3) <;> (try have := i5 a1 a4) <;> (try have := i6 a1 a4) <;>
    (try have := i7 a2 a3) <;> (try have := i8 a2 a3) <;> (try have := i9 a2 a4) <;>
    (try have := i10 a2 a4) <;> (try have := i11 a3 a4) <;> (try have := i12 a3 a4) <;>
    clear i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 i11 i12 <;> omega

theorem part1 (g n : ℕ) (hg : 2 ≤ g) (hn : 1 ≤ n) (C : OMA.S_mo_273759.CyclicOrbifoldCover g n) :
    n ≤ 4 * g + 2 := by
  obtain ⟨h, k, m, a, hm_ge, hm_dvd, ha_gcd, ha_sum, ha_gen, hrh⟩ := C
  have hd_dvd : ∀ i, n / m i ∣ n := fun i => Nat.div_dvd_of_dvd (hm_dvd i)
  have hd2 : ∀ i, 2 * (n / m i) ≤ n := by
    intro i
    calc 2 * (n / m i) ≤ m i * (n / m i) := Nat.mul_le_mul_right _ (hm_ge i)
    _ = n := Nat.mul_div_cancel' (hm_dvd i)
  have hS : 2 * ∑ i, n / m i ≤ k * n := by
    rw [Finset.mul_sum]
    calc ∑ i, 2 * (n / m i) ≤ ∑ _i : Fin k, n := Finset.sum_le_sum fun i _ => hd2 i
    _ = k * n := by simp
  have hF : h = 0 → ∀ j : Fin k, ∀ t, t ∣ n → (∀ i, i ≠ j → t ∣ n / m i) → t = 1 := by
    intro h0 j t htn ht
    obtain ⟨c, hc⟩ := ha_gen h0
    have hta : ∀ i, i ≠ j → t ∣ a i := fun i hi => by
      have := ht i hi
      rw [← ha_gcd i] at this
      exact this.trans (Nat.gcd_dvd_left _ _)
    have htj : t ∣ a j := by
      have h1 : t ∣ ∑ i, a i := htn.trans ha_sum
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at h1
      have h2 : t ∣ ∑ i ∈ Finset.univ.erase j, a i :=
        Finset.dvd_sum fun i hi => hta i (Finset.ne_of_mem_erase hi)
      exact (Nat.dvd_add_left h2).mp h1
    have hall : ∀ i, t ∣ a i := fun i => by
      by_cases hij : i = j
      · subst hij; exact htj
      · exact hta i hij
    have h3 : (t:ℤ) ∣ ∑ i, c i * (a i : ℤ) :=
      Finset.dvd_sum fun i _ => Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr (hall i)) _
    have h4 : (t:ℤ) ∣ (∑ i, c i * (a i : ℤ)) - 1 := (Int.natCast_dvd_natCast.mpr htn).trans hc
    have h5 : (t:ℤ) ∣ ((1:ℕ):ℤ) := by
      have := dvd_sub h3 h4
      simpa using this
    exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp h5)
  generalize hSdef : ∑ i, n / m i = S at hS hrh
  rcases Nat.lt_or_ge h 1 with h0 | h1
  · have h0 : h = 0 := by omega
    subst h0
    rcases Nat.lt_or_ge k 5 with hk | hk
    · interval_cases k
      · simp at hSdef; omega
      · rw [Fin.sum_univ_one] at hSdef
        have := hd2 0
        omega
      · rw [Fin.sum_univ_two] at hSdef
        omega
      · rw [Fin.sum_univ_three] at hSdef
        have F2 : ∀ t, t ∣ n / m 0 → t ∣ n / m 1 → t = 1 := fun t h0 h1 =>
          hF rfl 2 t (h0.trans (hd_dvd 0)) (by
            intro i hi; fin_cases i
            · exact h0
            · exact h1
            · exact absurd rfl hi)
        have F1 : ∀ t, t ∣ n / m 0 → t ∣ n / m 2 → t = 1 := fun t h0 h1 =>
          hF rfl 1 t (h0.trans (hd_dvd 0)) (by
            intro i hi; fin_cases i
            · exact h0
            · exact absurd rfl hi
            · exact h1)
        have F0 : ∀ t, t ∣ n / m 1 → t ∣ n / m 2 → t = 1 := fun t h0 h1 =>
          hF rfl 0 t (h0.trans (hd_dvd 1)) (by
            intro i hi; fin_cases i
            · exact absurd rfl hi
            · exact h0
            · exact h1)
        have c01 : Nat.Coprime (n / m 0) (n / m 1) := F2 _ (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
        have c02 : Nat.Coprime (n / m 0) (n / m 2) := F1 _ (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
        have c12 : Nat.Coprime (n / m 1) (n / m 2) := F0 _ (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
        have key : 2 * S ≤ n + 6 := by
          rw [← hSdef]
          rcases Nat.lt_or_ge (n / m 0) 2 with a0 | a0
          · rcases Nat.lt_or_ge (n / m 1) 2 with a1 | a1
            · rcases Nat.lt_or_ge (n / m 2) 2 with a2 | a2
              · omega
              · have := l3 n _ _ _ (hd_dvd 2) (hd_dvd 0) (hd_dvd 1) (by omega) (hd2 2) a2
                  c02.symm c12.symm c01
                omega
            · have := l3 n _ _ _ (hd_dvd 1) (hd_dvd 0) (hd_dvd 2) (by omega) (hd2 1) a1
                c01.symm c12 c02
              omega
          · exact l3 n _ _ _ (hd_dvd 0) (hd_dvd 1) (hd_dvd 2) (by omega) (hd2 0) a0 c01 c02 c12
        omega
      · rw [Fin.sum_univ_four] at hSdef
        have G : ∀ j : Fin 4, ∀ t, (∀ i, i ≠ j → t ∣ n / m i) → t = 1 := by
          intro j t ht
          apply hF rfl j t _ ht
          by_cases hj : j = 0
          · exact (ht 1 (by rw [hj]; decide)).trans (hd_dvd 1)
          · exact (ht 0 (Ne.symm hj)).trans (hd_dvd 0)
        have hn2 : 2 ≤ n := by
          have := hd2 0
          have := Nat.div_pos (Nat.le_of_dvd (by omega) (hm_dvd 0)) (by linarith [hm_ge 0] : 0 < m 0)
          omega
        have key := l4 n _ _ _ _ hn2 (hd_dvd 0) (hd_dvd 1) (hd_dvd 2) (hd_dvd 3) (hd2 0) (hd2 1)
          (hd2 2) (hd2 3)
          (fun t a b c => G 3 t (by
            intro i hi; fin_cases i
            · exact a
            · exact b
            · exact c
            · exact absurd rfl hi))
          (fun t a b c => G 2 t (by
            intro i hi; fin_cases i
            · exact a
            · exact b
            · exact absurd rfl hi
            · exact c))
          (fun t a b c => G 1 t (by
            intro i hi; fin_cases i
            · exact a
            · exact absurd rfl hi
            · exact b
            · exact c))
          (fun t a b c => G 0 t (by
            intro i hi; fin_cases i
            · exact absurd rfl hi
            · exact a
            · exact b
            · exact c))
        omega
    · have : 5 * n ≤ n * k := by nlinarith
      have : k * n = n * k := Nat.mul_comm _ _
      simp at hrh
      omega
  · have hkn : k * n = n * k := Nat.mul_comm _ _
    rcases Nat.lt_or_ge h 2 with h2 | h2
    · have : h = 1 := by omega
      subst this
      rcases Nat.lt_or_ge k 1 with hk | hk
      · have : k = 0 := by omega
        subst this
        simp at hS hrh
        omega
      · have : n ≤ n * k := Nat.le_mul_of_pos_right n hk
        simp at hrh
        omega
    · have : 2 * n ≤ n * h := by nlinarith
      have : 2 * n * h = 2 * (n * h) := by ring
      omega

theorem part2 (g : ℕ) (hg : 2 ≤ g) :
    Nonempty (OMA.S_mo_273759.CyclicOrbifoldCover g (4 * g + 2)) := by
  have e1 : (4 * g + 2) / 2 = 2 * g + 1 := by omega
  have e2 : (4 * g + 2) / (2 * g + 1) = 2 := by
    apply Nat.div_eq_of_eq_mul_left (by omega); ring
  have e3 : (4 * g + 2) / (4 * g + 2) = 1 := Nat.div_self (by omega)
  have g1 : Nat.gcd (2 * g + 1) (4 * g + 2) = 2 * g + 1 :=
    Nat.gcd_eq_left ⟨2, by ring⟩
  have g2 : Nat.gcd (2 * g) (4 * g + 2) = 2 := by
    have : 4 * g + 2 = 2 + 2 * (2 * g) := by ring
    rw [this, Nat.gcd_add_mul_right_right]
    exact Nat.gcd_eq_right ⟨g, rfl⟩
  refine ⟨⟨0, 3, ![2, 2 * g + 1, 4 * g + 2], ![2 * g + 1, 2 * g, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i; fin_cases i <;> simp <;> omega
  · intro i; fin_cases i
    · exact ⟨2 * g + 1, by simp; ring⟩
    · exact ⟨2, by simp; ring⟩
    · simp
  · intro i; fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]; rw [g1, e1]
    · show Nat.gcd (2 * g) (4 * g + 2) = (4 * g + 2) / (2 * g + 1)
      rw [g2, e2]
    · simp [e3]
  · rw [Fin.sum_univ_three]; simp
    exact ⟨1, by ring⟩
  · intro _
    refine ⟨![0, 0, 1], ?_⟩
    rw [Fin.sum_univ_three]; simp
  · rw [Fin.sum_univ_three]; simp [e1, e2, e3]; ring

end OMA.Helper

open OMA.Helper in
theorem OMA.solution : type_of% @OMA.S_mo_273759.main := by
  refine ⟨part1, part2, ?_, ?_⟩
  · intro K _ _ c s v₁ v₂ hR hv hF
    obtain ⟨hF1, hF2⟩ := hF
    unfold OMA.S_mo_273759.IsRotationMatrix at hR
    have e1 : (2 : K) * (s * v₂) = 0 := by
      linear_combination v₁ * hR + (-c - 1) * hF1 + (-s) * hF2
    have e2 : (2 : K) * (s * v₁) = 0 := by
      linear_combination (-v₂) * hR + (-s) * hF1 + (c + 1) * hF2
    have two : (2 : K) ≠ 0 := two_ne_zero
    have s1 : s * v₂ = 0 := (mul_eq_zero.mp e1).resolve_left two
    have s2 : s * v₁ = 0 := (mul_eq_zero.mp e2).resolve_left two
    have hs : s = 0 := by
      rcases hv with h | h
      · exact (mul_eq_zero.mp s2).resolve_right h
      · exact (mul_eq_zero.mp s1).resolve_right h
    subst hs
    refine ⟨?_, rfl⟩
    rcases hv with h | h
    · have : (c - 1) * v₁ = 0 := by linear_combination hF1
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right h)
    · have : (c - 1) * v₂ = 0 := by linear_combination hF2
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right h)
  · intro G H _ _ φ hk
    refine ⟨?_, ?_⟩
    · rintro x ⟨m, hm1, hm⟩ n hn
      constructor
      · intro h; rw [← map_pow, h, map_one]
      · intro h
        apply hk (x ^ n) m (by rw [map_pow]; exact h) hm1
        rw [← pow_mul, mul_comm, pow_mul, hm, one_pow]
    · intro hH x n hn hx
      apply hk x n _ hn hx
      exact hH (φ x) n hn (by rw [← map_pow, hx, map_one])
