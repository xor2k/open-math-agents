import OMAStatements.S_erdos_335

open Filter Topology
open OMA.S_erdos_335

namespace OMA_Helpers

private def residues (R : Finset ℕ) : Set ℕ := {n | n % 5 ∈ R}

private theorem count_blocks (R : Finset ℕ) (hR : ∀ r ∈ R, r < 5) (q : ℕ) :
    (residues R ∩ Set.Iio (5 * q)).ncard = q * R.card := by
  let T := (Finset.range (5 * q)).filter (fun n => n % 5 ∈ R)
  have hT : (T : Set ℕ) = residues R ∩ Set.Iio (5 * q) := by
    ext n
    simp [T, residues, and_comm]
  rw [← hT, Set.ncard_coe_finset, ← Finset.card_range q, ← Finset.card_product]
  symm
  refine Finset.card_bij (fun p _ => 5 * p.1 + p.2) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hk, hr⟩ := Finset.mem_product.mp hp
    rw [Finset.mem_range] at hk
    have hr' := hR _ hr
    change 5 * p.1 + p.2 ∈ (Finset.range (5 * q)).filter _
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by rwa [show (5 * p.1 + p.2) % 5 = p.2 by omega]⟩
  · intro p hp p' hp' he
    have hr := hR _ (Finset.mem_product.mp hp).2
    have hr' := hR _ (Finset.mem_product.mp hp').2
    apply Prod.ext <;> omega
  · intro n hn
    change n ∈ (Finset.range (5 * q)).filter _ at hn
    rw [Finset.mem_filter, Finset.mem_range] at hn
    refine ⟨(n / 5, n % 5), Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, hn.2⟩, ?_⟩
    · have h := hn.1
      omega
    · dsimp
      omega

private theorem density_residues (R : Finset ℕ) (hR : ∀ r ∈ R, r < 5) :
    HasDensity (residues R) ((R.card : ℝ) / 5) := by
  let m : ℝ := R.card
  let c : ℝ := m / 5
  let C (n : ℕ) : ℝ := (residues R ∩ Set.Iio n).ncard
  have hmono : Monotone (fun n : ℕ => (residues R ∩ Set.Iio n).ncard) := by
    intro a b hab
    apply Set.ncard_le_ncard _ ((Set.finite_Iio b).subset Set.inter_subset_right)
    exact fun x hx => ⟨hx.1, lt_of_lt_of_le hx.2 hab⟩
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have herr : Tendsto (fun n : ℕ => m / n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hinv.const_mul m
  have hl : Tendsto (fun n : ℕ => c - m / n) atTop (𝓝 c) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub herr
  have hu : Tendsto (fun n : ℕ => c + m / n) atTop (𝓝 c) := by
    simpa only [add_zero] using tendsto_const_nhds.add herr
  have hb : ∀ᶠ n : ℕ in atTop, c - m / n ≤ C n / n ∧ C n / n ≤ c + m / n := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    let q := n / 5
    have hlN : 5 * q ≤ n := by dsimp [q]; omega
    have huN : n ≤ 5 * (q + 1) := by dsimp [q]; omega
    have hlo := hmono hlN
    have hhi := hmono huN
    dsimp only at hlo hhi
    rw [count_blocks R hR q] at hlo
    rw [count_blocks R hR (q + 1)] at hhi
    have hlo' : (q : ℝ) * m ≤ C n := by
      dsimp [C, m]
      exact_mod_cast hlo
    have hhi' : C n ≤ ((q : ℝ) + 1) * m := by
      dsimp [C, m]
      exact_mod_cast hhi
    have hlR : (5 : ℝ) * q ≤ n := by exact_mod_cast hlN
    have huR : (n : ℝ) ≤ 5 * ((q : ℝ) + 1) := by exact_mod_cast huN
    have hm : 0 ≤ m := by positivity
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have h₁ := mul_le_mul_of_nonneg_right hlR hm
    have h₂ := mul_le_mul_of_nonneg_right huR hm
    constructor
    · apply (le_div_iff₀ hn').2
      rw [sub_mul, div_mul_cancel₀ _ hn'.ne']
      dsimp [c]
      nlinarith only [hlo', h₂]
    · apply (div_le_iff₀ hn').2
      rw [add_mul, div_mul_cancel₀ _ hn'.ne']
      dsimp [c]
      nlinarith only [hhi', h₁]
  exact hl.squeeze' hu (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

private theorem sumset_residues :
    Set.image2 (· + ·) A B = residues {0, 1, 2, 3} := by
  ext n
  rw [Set.mem_image2]
  simp only [residues, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    change a % 5 = 0 ∨ a % 5 = 1 at ha
    change b % 5 = 0 ∨ b % 5 = 2 at hb
    rw [Nat.add_mod]
    omega
  · intro hn
    rcases hn with h | h | h | h
    · exact ⟨n, Or.inl h, 0, by simp [B], Nat.add_zero n⟩
    · exact ⟨n, Or.inr h, 0, by simp [B], Nat.add_zero n⟩
    · exact ⟨0, by simp [A], n, Or.inr h, Nat.zero_add n⟩
    · refine ⟨n - 2, Or.inr ?_, 2, by simp [B], by omega⟩
      omega

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_erdos_335.main := by
  have hA : A = residues {0, 1} := by
    ext n
    simp [A, residues]
  have hB : B = residues {0, 2} := by
    ext n
    simp [B, residues]
  refine ⟨?_, ?_, ?_⟩
  · rw [hA]
    have h := density_residues {0, 1} (by intro r hr; simp at hr; omega)
    convert h using 1
    norm_num [Finset.card_insert_of_notMem]
  · rw [hB]
    have h := density_residues {0, 2} (by intro r hr; simp at hr; omega)
    convert h using 1
    norm_num [Finset.card_insert_of_notMem]
  · rw [sumset_residues]
    have h := density_residues {0, 1, 2, 3} (by intro r hr; simp at hr; omega)
    convert h using 1
    norm_num [Finset.card_insert_of_notMem]
