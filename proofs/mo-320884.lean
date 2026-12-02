import OMAStatements.S_mo_320884

open Filter Set Topology

namespace OMA.Mo320884

private abbrev Bits := ℕ → Fin 2

private theorem bit_cases (b : Fin 2) : b = 0 ∨ b = 1 := by
  fin_cases b <;> decide

private def flip (b : Fin 2) : Fin 2 := if b = 0 then 1 else 0

private theorem flip_flip (b : Fin 2) : flip (flip b) = b := by
  fin_cases b <;> decide

private theorem flip_eq_zero (b : Fin 2) : flip b = 0 ↔ b ≠ 0 := by
  fin_cases b <;> decide

/-- Flip every coordinate from `m` onward. -/
private def tailFlip (m : ℕ) : Bits ≃ₜ Bits := by
  let f : Bits → Bits := fun x i => if i < m then x i else flip (x i)
  have hf : Function.Involutive f := by
    intro x
    funext i
    by_cases hi : i < m <;> simp [f, hi, flip_flip]
  have hc : Continuous f := by
    apply continuous_pi
    intro i
    by_cases hi : i < m
    · simpa [f, hi] using (continuous_apply i : Continuous fun x : Bits => x i)
    · simpa [f, hi, Function.comp_def] using
        (continuous_of_discreteTopology (f := flip)).comp
          (continuous_apply i : Continuous fun x : Bits => x i)
  exact ⟨hf.toPerm f, hc, hc⟩

private def zeroSet (G : Ultrafilter ℕ) : Set Bits :=
  {x | ∀ᶠ i in (G : Filter ℕ), x i = 0}

private theorem tailFlip_mem (G : Ultrafilter ℕ) (hG : (G : Filter ℕ) ≤ atTop)
    (m : ℕ) (x : Bits) : tailFlip m x ∈ zeroSet G ↔ x ∉ zeroSet G := by
  change (∀ᶠ i in (G : Filter ℕ), (if i < m then x i else flip (x i)) = 0) ↔
    ¬ (∀ᶠ i in (G : Filter ℕ), x i = 0)
  rw [← Ultrafilter.eventually_not]
  have ht := hG (eventually_ge_atTop m)
  constructor <;> intro hx <;>
    filter_upwards [ht, hx] with i hi hxi <;>
    simpa [not_lt_of_ge hi, flip_eq_zero] using hxi

/-- On any cylinder, the tail flip preserves the prefix and interchanges ultrafilter
membership with its complement. This contradicts Baire measurability on that cylinder. -/
private theorem not_borel_zeroSet (G : Ultrafilter ℕ) (hG : (G : Filter ℕ) ≤ atTop) :
    ¬ @MeasurableSet Bits (borel Bits) (zeroSet G) := by
  borelize Bits
  intro h
  obtain ⟨U, hU, hEq⟩ := h.residualEq_isOpen
  have hex : ∃ (x : Bits) (m : ℕ), ∀ y ∈ PiNat.cylinder x m, (y ∈ U ↔ x ∈ U) := by
    by_cases hn : U.Nonempty
    · obtain ⟨x, hx⟩ := hn
      obtain ⟨C, ⟨z, m, rfl⟩, hxC, hCU⟩ :=
        (PiNat.isTopologicalBasis_cylinders (fun _ => Fin 2)).exists_subset_of_mem_open hx hU
      exact ⟨z, m, fun y hy =>
        iff_of_true (hCU hy) (hCU (PiNat.self_mem_cylinder z m))⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hn
      exact ⟨fun _ => 0, 0, fun _ _ => by simp [hn]⟩
  obtain ⟨x, m, hC⟩ := hex
  have hEq' := hEq.mem_iff
  have hp := (tendsto_residual_of_isOpenMap (tailFlip m).continuous (tailFlip m).isOpenMap)
    |>.eventually hEq'
  have hd : Dense {y | (y ∈ zeroSet G ↔ y ∈ U) ∧
      (tailFlip m y ∈ zeroSet G ↔ tailFlip m y ∈ U)} :=
    dense_of_mem_residual (hEq'.and hp)
  obtain ⟨y, hy, hyS, hyFlip⟩ := hd.inter_open_nonempty _ (PiNat.isOpen_cylinder (fun _ => Fin 2) x m)
    ⟨x, PiNat.self_mem_cylinder x m⟩
  have hy' : tailFlip m y ∈ PiNat.cylinder x m := by
    apply PiNat.mem_cylinder_iff.mpr
    intro i hi
    change (if i < m then y i else flip (y i)) = x i
    rw [if_pos hi]
    exact PiNat.mem_cylinder_iff.mp hy i hi
  have hSame := hyFlip.trans ((hC _ hy').trans ((hC _ hy).symm.trans hyS.symm))
  exact iff_not_self (hSame.symm.trans (tailFlip_mem G hG m y))

private noncomputable def density (x : Bits) (n : ℕ) : ℝ :=
  (((Finset.Icc 1 n).filter (fun k => x k = 1)).card : ℝ) / (n : ℝ)

/-- If all coordinates after `m` through `n` agree with `b`, only the first
`m` coordinates can contribute to the discrepancy from `b`. -/
private theorem density_bound (x : Bits) (b : Fin 2) {m n : ℕ}
    (hn : 0 < n) (hm : m ≤ n) (h : ∀ k, m < k → k ≤ n → x k = b) :
    dist (density x n) (b.val : ℝ) ≤ (m : ℝ) / (n : ℝ) := by
  let C := (Finset.Icc 1 n).filter (fun k => x k = 1)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hC : C.card ≤ n := by
    calc
      C.card ≤ (Finset.Icc 1 n).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = n := by simp [Nat.card_Icc]
  have hCR : (C.card : ℝ) ≤ n := by exact_mod_cast hC
  change dist ((C.card : ℝ) / n) (b.val : ℝ) ≤ (m : ℝ) / n
  rcases bit_cases b with rfl | rfl
  · have hbnd : C.card ≤ m := by
      calc
        C.card ≤ (Finset.Icc 1 m).card := by
          apply Finset.card_le_card
          intro k hk
          have ⟨hk', hk1⟩ := Finset.mem_filter.mp hk
          have ⟨hklo, hkhi⟩ := Finset.mem_Icc.mp hk'
          refine Finset.mem_Icc.mpr ⟨hklo, le_of_not_gt fun hkm => ?_⟩
          simp [h k hkm hkhi] at hk1
        _ = m := by simp [Nat.card_Icc]
    rw [Real.dist_eq]
    simp only [Fin.val_zero, Nat.cast_zero, sub_zero, abs_of_nonneg (by positivity :
      0 ≤ (C.card : ℝ) / n)]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hbnd) hnR.le
  · have hbnd : n - m ≤ C.card := by
      calc
        n - m = (Finset.Icc (m + 1) n).card := by rw [Nat.card_Icc]; omega
        _ ≤ C.card := by
          apply Finset.card_le_card
          intro k hk
          have ⟨hklo, hkhi⟩ := Finset.mem_Icc.mp hk
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨by omega, hkhi⟩, h k (by omega) hkhi⟩
    have hsum : (n : ℝ) ≤ (m : ℝ) + (C.card : ℝ) := by
      exact_mod_cast (show n ≤ m + C.card by omega)
    have hdiv : (C.card : ℝ) / n ≤ 1 := (div_le_iff₀ hnR).mpr (by simpa using hCR)
    rw [Real.dist_eq, Fin.val_one, Nat.cast_one, abs_of_nonpos (sub_nonpos.mpr hdiv), neg_sub]
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hnR, one_mul]
    exact hsum

private theorem exists_block (n : ℕ) : ∃ j : ℕ, n ≤ (j + 1).factorial :=
  ⟨n, (Nat.le_succ n).trans (Nat.self_le_factorial (n + 1))⟩

/-- Block `j` ends at `(j + 1)!`. -/
private def block (n : ℕ) : ℕ := Nat.find (exists_block n)

private theorem block_upper (n : ℕ) : n ≤ (block n + 1).factorial :=
  Nat.find_spec (exists_block n)

private theorem block_lower {n j : ℕ} (hj : j < block n) : (j + 1).factorial < n :=
  lt_of_not_ge (Nat.find_min (exists_block n) hj)

private theorem block_le {n j : ℕ} (h : n ≤ (j + 1).factorial) : block n ≤ j :=
  Nat.find_min' (exists_block n) h

private theorem tendsto_block : Tendsto block atTop atTop := by
  apply tendsto_atTop.mpr
  intro j
  filter_upwards [eventually_ge_atTop ((j + 1).factorial + 1)] with n hn
  by_contra! h
  have h' := (block_upper n).trans (Nat.factorial_le (show block n + 1 ≤ j + 1 by omega))
  omega

/-- Repeat each selected bit on its block and on the immediately preceding block. -/
private def encode (p : ℕ) (x : Bits) : Bits :=
  fun k => x (if block k % 2 = p then block k else block k + 1)

private theorem continuous_encode (p : ℕ) : Continuous (encode p) :=
  continuous_pi fun k => continuous_apply (if block k % 2 = p then block k else block k + 1)

private theorem encode_bound (p : ℕ) (x : Bits) {n : ℕ}
    (hp : block n % 2 = p) (hj : 2 ≤ block n) :
    dist (density (encode p x) n) ((x (block n)).val : ℝ) ≤ (block n : ℝ)⁻¹ := by
  obtain ⟨t, ht⟩ : ∃ t : ℕ, block n = t + 2 := ⟨block n - 2, by omega⟩
  have hn : (t + 2).factorial < n := block_lower (j := t + 1) (by omega)
  have hm : (t + 1).factorial ≤ (t + 2).factorial := Nat.factorial_le (by omega)
  have hconst : ∀ k, (t + 1).factorial < k → k ≤ n → encode p x k = x (block n) := by
    intro k hk hkn
    have hhi : block k ≤ t + 2 := block_le (hkn.trans (ht ▸ block_upper n))
    have hlo : t + 1 ≤ block k := by
      by_contra! h
      exact (not_le_of_gt hk) ((block_upper k).trans (Nat.factorial_le (by omega)))
    have hh : block k = t + 1 ∨ block k = t + 2 := by omega
    rcases hh with h | h
    · have hp' : block k % 2 ≠ p := by omega
      unfold encode
      rw [if_neg hp', h, ht]
    · have hp' : block k % 2 = p := by omega
      unfold encode
      rw [if_pos hp', h, ht]
  refine (density_bound _ _ (by omega) (hm.trans hn.le) hconst).trans ?_
  have hmul : (t + 2) * (t + 1).factorial < n := by
    simpa only [Nat.factorial_succ (t + 1), Nat.add_assoc] using hn
  have hmulR : (t + 2 : ℝ) * ((t + 1).factorial : ℝ) < n := by exact_mod_cast hmul
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [ht, inv_eq_one_div, div_le_div_iff₀ hnR (by positivity)]
  push_cast
  linarith

private theorem tendsto_encode {F : Ultrafilter ℕ} (hF : (F : Filter ℕ) ≤ atTop)
    {p : ℕ} (hp : ∀ᶠ n in (F : Filter ℕ), block n % 2 = p) {x : Bits} {b : Fin 2}
    (hb : ∀ᶠ n in (F : Filter ℕ), x (block n) = b) :
    Tendsto (density (encode p x)) (F : Filter ℕ) (𝓝 (b.val : ℝ)) := by
  have hblock := tendsto_block.mono_left hF
  have hj : ∀ᶠ n in (F : Filter ℕ), 2 ≤ block n := hblock.eventually (eventually_ge_atTop 2)
  have hinv : Tendsto (fun n => (block n : ℝ)⁻¹) (F : Filter ℕ) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hblock)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlt : ∀ᶠ n in (F : Filter ℕ), (block n : ℝ)⁻¹ < ε := (tendsto_order.mp hinv).2 ε hε
  filter_upwards [hp, hj, hb, hlt] with n hnP hnJ hnB hlt
  rw [← hnB]
  exact (encode_bound p x hnP hnJ).trans_lt hlt

end OMA.Mo320884

open OMA.Mo320884 in
theorem OMA.solution : type_of% @OMA.S_mo_320884.main := by
  intro F hF hB
  let G := Ultrafilter.map block F
  have hG : (G : Filter ℕ) ≤ atTop := by
    change (↑(Ultrafilter.map block F) : Filter ℕ) ≤ atTop
    rw [Ultrafilter.coe_map]
    exact tendsto_block.mono_left hF
  have hparity : ∀ᶠ n in (F : Filter ℕ), block n % 2 = 0 ∨ block n % 2 = 1 :=
    Eventually.of_forall fun n => by omega
  obtain ⟨p, hp⟩ : ∃ p : ℕ, ∀ᶠ n in (F : Filter ℕ), block n % 2 = p := by
    rcases Ultrafilter.eventually_or.mp hparity with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  have hpre : encode p ⁻¹' {x | Tendsto (density x) (F : Filter ℕ) (𝓝 0)} = zeroSet G := by
    ext x
    change Tendsto (density (encode p x)) (F : Filter ℕ) (𝓝 0) ↔
      ∀ᶠ n in (F : Filter ℕ), x (block n) = 0
    constructor
    · intro hd
      by_contra hb
      have hones : ∀ᶠ n in (F : Filter ℕ), x (block n) = 1 := by
        filter_upwards [Ultrafilter.eventually_not.mpr hb] with n hn
        exact (bit_cases _).resolve_left hn
      have hd' := tendsto_encode hF hp hones
      have heq := tendsto_nhds_unique hd hd'
      norm_num at heq
    · intro hb
      simpa using tendsto_encode hF hp hb
  apply not_borel_zeroSet G hG
  rw [← hpre]
  borelize Bits
  exact (continuous_encode p).measurable hB
