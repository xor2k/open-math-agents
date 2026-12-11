import OMAStatements.S_mo_512004
import Mathlib

namespace OMA.S_mo_512004.Proof

open OMA.S_mo_512004

noncomputable def Φ (f : FPS2) : PowerSeries (PowerSeries ℚ) :=
  PowerSeries.mk fun a => PowerSeries.mk fun b => f (a, b)

lemma Φ_coeff (f : FPS2) (a b : ℕ) :
    PowerSeries.coeff b (PowerSeries.coeff a (Φ f)) = f (a, b) := by
  simp [Φ]

lemma Φ_inj {f g : FPS2} (h : Φ f = Φ g) : f = g := by
  funext ⟨a, b⟩
  rw [← Φ_coeff f, ← Φ_coeff g, h]

lemma Φ_mul (f g : FPS2) : Φ (fpsMul f g) = Φ f * Φ g := by
  ext a b
  rw [Φ_coeff, PowerSeries.coeff_mul, map_sum]
  simp only [PowerSeries.coeff_mul, Φ_coeff, fpsMul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

lemma fpsMul_assoc (f g h : FPS2) : fpsMul (fpsMul f g) h = fpsMul f (fpsMul g h) :=
  Φ_inj (by rw [Φ_mul, Φ_mul, Φ_mul, Φ_mul, mul_assoc])

lemma fpsMul_comm (f g : FPS2) : fpsMul f g = fpsMul g f :=
  Φ_inj (by rw [Φ_mul, Φ_mul, mul_comm])

lemma fpsMul_one (f : FPS2) : fpsMul fpsOne f = f := by
  funext ⟨m, n⟩
  simp only [fpsMul, fpsOne]
  rw [Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single 0]
    · simp
    · intro b _ hb
      simp [hb]
    · intro h0
      exact False.elim (h0 (Finset.mem_range.mpr (Nat.zero_lt_succ n)))
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [ha]
  · intro h0
    exact False.elim (h0 (Finset.mem_range.mpr (Nat.zero_lt_succ m)))

lemma fpsMul_add (f g h : FPS2) :
    fpsMul f (fpsAdd g h) = fpsAdd (fpsMul f g) (fpsMul f h) := by
  funext ⟨m, n⟩
  simp only [fpsMul, fpsAdd, mul_add, Finset.sum_add_distrib]

lemma fpsMul_fpsMonom_left (a b : ℕ) (g : FPS2) (i j : ℕ) :
    fpsMul (fpsMonom a b) g (i, j) = if a ≤ i ∧ b ≤ j then g (i - a, j - b) else 0 := by
  simp only [fpsMul, fpsMonom]
  split_ifs with hab
  · rcases hab with ⟨hai, hbj⟩
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro y _ hy
        simp [hy]
      · intro hb
        exact False.elim (hb (Finset.mem_range.mpr (Nat.lt_succ_of_le hbj)))
    · intro x _ hx
      refine Finset.sum_eq_zero fun y _ => ?_
      simp [hx]
    · intro ha
      exact False.elim (ha (Finset.mem_range.mpr (Nat.lt_succ_of_le hai)))
  · refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
    have hxi : x ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
    have hyj : y ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)
    split_ifs with hxy
    · exact False.elim (hab ⟨hxy.1 ▸ hxi, hxy.2 ▸ hyj⟩)
    · simp

lemma fpsMul_fpsMonom (i1 j1 i2 j2 : ℕ) :
    fpsMul (fpsMonom i1 j1) (fpsMonom i2 j2) = fpsMonom (i1 + i2) (j1 + j2) := by
  funext ⟨i, j⟩
  rw [fpsMul_fpsMonom_left]
  simp only [fpsMonom]
  split_ifs <;> first | rfl | omega

lemma inVeroneseRing_fpsMul (n : ℕ) (f g : FPS2)
    (hf : InVeroneseRing n f) (hg : InVeroneseRing n g) :
    InVeroneseRing n (fpsMul f g) := by
  intro i j hij
  simp only [fpsMul]
  refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
  have hai : a ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have hbj : b ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
  by_cases ha_div : n ∣ a + b
  · have h_not : ¬ (n ∣ (i - a) + (j - b)) := by
      intro hd
      apply hij
      have h_eq : (a + b) + ((i - a) + (j - b)) = i + j := by omega
      rw [← h_eq]
      exact Nat.dvd_add ha_div hd
    rw [hg (i - a) (j - b) h_not, mul_zero]
  · rw [hf a b ha_div, zero_mul]

lemma inMaxIdeal_veroneseGen (n r : ℕ) (hn : 1 ≤ n) (hr : r ≤ n) :
    InMaxIdeal n (veroneseGen n r) := by
  refine ⟨?_, ?_⟩
  · intro i j hij
    simp only [veroneseGen, fpsMonom]
    split_ifs with h
    · exfalso
      apply hij
      have h_eq : i + j = n := by omega
      rw [h_eq]
    · rfl
  · simp only [veroneseGen, fpsMonom]
    split_ifs with h
    · omega
    · rfl

lemma fpsMul_inMaxIdeal_lt (n : ℕ) (g h : FPS2)
    (hg : InMaxIdeal n g) (hh : InMaxIdeal n h) {i j : ℕ} (hij : i + j < 2 * n) :
    fpsMul g h (i, j) = 0 := by
  simp only [fpsMul]
  refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
  have hai : a ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have hbj : b ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
  by_cases hga : g (a, b) = 0
  · rw [hga, zero_mul]
  · have h_dvd_a : n ∣ a + b := by
      by_contra h_ndvd
      exact hga (hg.1 a b h_ndvd)
    have h_pos_a : 0 < a + b := by
      by_contra h0
      have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      subst ha0; subst hb0
      exact hga hg.2
    have h_le_a : n ≤ a + b := Nat.le_of_dvd h_pos_a h_dvd_a
    have h_lt_b : (i - a) + (j - b) < n := by omega
    by_cases h_zero_b : (i - a) + (j - b) = 0
    · have hia : i - a = 0 := by omega
      have hjb : j - b = 0 := by omega
      rw [hia, hjb, hh.2, mul_zero]
    · have h_ndvd_b : ¬ (n ∣ (i - a) + (j - b)) := by
        intro hd
        have h_le_b : n ≤ (i - a) + (j - b) := Nat.le_of_dvd (Nat.pos_of_ne_zero h_zero_b) hd
        omega
      rw [hh.1 (i - a) (j - b) h_ndvd_b, mul_zero]

lemma inMaxIdealSq_decomp (n : ℕ) (hn : 1 ≤ n) (f : FPS2)
    (hf : InVeroneseRing n f) (hvan : ∀ i j : ℕ, i + j < 2 * n → f (i, j) = 0) :
    ∃ h0 hn_f : FPS2, InMaxIdeal n h0 ∧ InMaxIdeal n hn_f ∧
      f = fpsAdd (fpsMul (veroneseGen n 0) h0) (fpsMul (veroneseGen n n) hn_f) := by
  let h0 : FPS2 := fun p => if n ≤ p.1 + p.2 then f (p.1 + n, p.2) else 0
  let hn_f : FPS2 := fun p => if n ≤ p.1 + p.2 ∧ p.1 < n then f (p.1, p.2 + n) else 0
  refine ⟨h0, hn_f, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro i j hij
      dsimp [h0]
      split_ifs with hle
      · apply hf (i + n) j
        intro hd
        apply hij
        have h_eq : (i + n) + j = (i + j) + n := by omega
        rw [h_eq] at hd
        exact (Nat.dvd_add_left (dvd_refl n)).mp hd
      · rfl
    · dsimp [h0]
      split_ifs with hle
      · omega
      · rfl
  · refine ⟨?_, ?_⟩
    · intro i j hij
      dsimp [hn_f]
      split_ifs with hle
      · apply hf i (j + n)
        intro hd
        apply hij
        have h_eq : i + (j + n) = (i + j) + n := by omega
        rw [h_eq] at hd
        exact (Nat.dvd_add_left (dvd_refl n)).mp hd
      · rfl
    · dsimp [hn_f]
      split_ifs with hle
      · omega
      · rfl
  · funext ⟨i, j⟩
    simp only [fpsAdd, veroneseGen, Nat.sub_zero, Nat.sub_self]
    rw [fpsMul_fpsMonom_left n 0 h0 i j, fpsMul_fpsMonom_left 0 n hn_f i j]
    dsimp [h0, hn_f]
    by_cases hlt : i + j < 2 * n
    · rw [hvan i j hlt]
      split_ifs <;> first | omega | simp
    · split_ifs <;> (try simp only [add_zero, zero_add]) <;>
        first | omega | (congr 1; ext <;> simp <;> omega)

lemma inMaxIdealSq_of_vanishing (n : ℕ) (hn : 1 ≤ n) (f : FPS2)
    (hf : InVeroneseRing n f) (hvan : ∀ i j : ℕ, i + j < 2 * n → f (i, j) = 0) :
    InMaxIdealSq n f := by
  obtain ⟨h0, hnf, hh0, hhn, hfeq⟩ := inMaxIdealSq_decomp n hn f hf hvan
  refine ⟨2,
    fun idx : Fin 2 => if idx.1 = 0 then veroneseGen n 0 else veroneseGen n n,
    fun idx : Fin 2 => if idx.1 = 0 then h0 else hnf,
    ?_, ?_, ?_⟩
  · intro idx
    by_cases hidx : idx.1 = 0
    · simp [hidx, inMaxIdeal_veroneseGen n 0 hn (Nat.zero_le n)]
    · simp [hidx, inMaxIdeal_veroneseGen n n hn le_rfl]
  · intro idx
    by_cases hidx : idx.1 = 0
    · simp [hidx, hh0]
    · simp [hidx, hhn]
  · funext p
    rw [hfeq, Fin.sum_univ_two]
    rfl

end OMA.S_mo_512004.Proof

theorem OMA.solution : type_of% @OMA.S_mo_512004.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    refine ⟨?_, ?_, ?_⟩
    · intro m a ham
      simp only [OMA.S_mo_512004.chartToExp, OMA.S_mo_512004.expToChart]
      have hsum : m * n - a + a = m * n := Nat.sub_add_cancel ham
      refine ⟨?_, ?_⟩
      · rw [hsum]
        exact ⟨m, mul_comm _ _⟩
      · rw [hsum, Nat.mul_div_left m hn]
    · intro i j hij
      simp only [OMA.S_mo_512004.expToChart, OMA.S_mo_512004.chartToExp]
      have hmul : (i + j) / n * n = i + j := Nat.div_mul_cancel hij
      refine ⟨?_, ?_⟩
      · rw [hmul]
        omega
      · rw [hmul]
        simp
    · intro m
      refine ⟨?_, ?_⟩
      · intro r
        exact Nat.sub_add_cancel (Nat.lt_succ_iff.mp r.isLt)
      · intro i j hij
        refine ⟨⟨j, Nat.lt_succ_of_le (by omega)⟩, ⟨by show m * n - j = i; omega, rfl⟩, ?_⟩
        intro s hs
        exact Fin.ext hs.2
  · refine ⟨OMA.S_mo_512004.Proof.fpsMul_assoc,
      OMA.S_mo_512004.Proof.fpsMul_comm,
      OMA.S_mo_512004.Proof.fpsMul_one,
      OMA.S_mo_512004.Proof.fpsMul_add,
      ?_, ?_⟩
    · intro n
      refine ⟨?_, ?_, ?_⟩
      · intro i j _
        rfl
      · intro i j hij
        simp only [OMA.S_mo_512004.fpsOne]
        split_ifs with h0
        · exfalso
          apply hij
          rw [h0.1, h0.2]
          exact dvd_zero n
        · rfl
      · intro f g hf hg
        refine ⟨?_, ?_, OMA.S_mo_512004.Proof.inVeroneseRing_fpsMul n f g hf hg⟩
        · intro i j hij
          simp only [OMA.S_mo_512004.fpsAdd, hf i j hij, hg i j hij, add_zero]
        · intro i j hij
          simp only [OMA.S_mo_512004.fpsNeg, hf i j hij, neg_zero]
    · intro f i j hij
      exact False.elim (hij (one_dvd (i + j)))
  · intro n r s r' s' hr hs hr' hs' hsum
    simp only [OMA.S_mo_512004.veroneseGen]
    rw [OMA.S_mo_512004.Proof.fpsMul_fpsMonom, OMA.S_mo_512004.Proof.fpsMul_fpsMonom]
    have h1 : n - r + (n - s) = n - r' + (n - s') := by omega
    rw [h1, hsum]
  · simp only [OMA.S_mo_512004.veroneseGen]
    rw [OMA.S_mo_512004.Proof.fpsMul_fpsMonom, OMA.S_mo_512004.Proof.fpsMul_fpsMonom]
  · intro n hn f hf
    refine ⟨?_, OMA.S_mo_512004.Proof.inMaxIdealSq_decomp n hn f hf⟩
    constructor
    · rintro ⟨k, g, h, hg, hh, hfeq⟩ i j hij
      rw [hfeq]
      refine Finset.sum_eq_zero fun idx _ => ?_
      exact OMA.S_mo_512004.Proof.fpsMul_inMaxIdeal_lt n (g idx) (h idx) (hg idx) (hh idx) hij
    · exact OMA.S_mo_512004.Proof.inMaxIdealSq_of_vanishing n hn f hf
  · intro n hn
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro f g
      rfl
    · intro c f
      rfl
    · intro v
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro i j hij
        simp only [OMA.S_mo_512004.degNSection, OMA.S_mo_512004.fpsSmul,
          OMA.S_mo_512004.veroneseGen, OMA.S_mo_512004.fpsMonom]
        refine Finset.sum_eq_zero fun r _ => ?_
        split_ifs with h
        · exfalso
          apply hij
          have hr : r.1 ≤ n := Nat.lt_succ_iff.mp r.isLt
          have heq : i + j = n := by omega
          rw [heq]
        · simp
      · simp only [OMA.S_mo_512004.degNSection, OMA.S_mo_512004.fpsSmul,
          OMA.S_mo_512004.veroneseGen, OMA.S_mo_512004.fpsMonom]
        refine Finset.sum_eq_zero fun r _ => ?_
        split_ifs with h
        · omega
        · simp
      · funext s
        simp only [OMA.S_mo_512004.degNMap, OMA.S_mo_512004.degNSection,
          OMA.S_mo_512004.fpsSmul, OMA.S_mo_512004.veroneseGen, OMA.S_mo_512004.fpsMonom]
        rw [Finset.sum_eq_single s]
        · simp
        · intro r _ hrs
          split_ifs with h
          · exfalso
            exact hrs (Fin.ext h.2.symm)
          · simp
        · intro hs
          exact False.elim (hs (Finset.mem_univ s))
    · intro f hf
      constructor
      · intro hdeg
        refine OMA.S_mo_512004.Proof.inMaxIdealSq_of_vanishing n hn f hf.1 ?_
        intro i j hij
        by_cases hd : n ∣ i + j
        · obtain ⟨q, hq⟩ := hd
          have hq2 : q < 2 := by nlinarith
          interval_cases q
          · have hi0 : i = 0 := by omega
            have hj0 : j = 0 := by omega
            rw [hi0, hj0, hf.2]
          · have hj_le : j ≤ n := by omega
            have hi_eq : i = n - j := by omega
            have hval := congr_fun hdeg ⟨j, Nat.lt_succ_of_le hj_le⟩
            simpa [OMA.S_mo_512004.degNMap, hi_eq] using hval
        · exact hf.1 i j hd
      · rintro ⟨k, g, h, hg, hh, hfeq⟩
        funext r
        simp only [OMA.S_mo_512004.degNMap]
        rw [hfeq]
        refine Finset.sum_eq_zero fun idx _ => ?_
        have hr : r.1 ≤ n := Nat.lt_succ_iff.mp r.isLt
        exact OMA.S_mo_512004.Proof.fpsMul_inMaxIdeal_lt n (g idx) (h idx) (hg idx) (hh idx) (by omega)
    · omega
  · intro n k hn hk
    have hkn : 1 * 1 ≤ k * n := Nat.mul_le_mul hk hn
    exact ⟨by omega, Nat.zero_le _⟩
