import OMAReductions.R_Erdos142_erdos_142_variants_lower_R99_H1_R3_H1_R1
import Mathlib

open OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R3_H1_R1

lemma erdos142_cover_ap_contradiction {S : Set ℕ} {k a s : ℕ}
    (hfree : S.IsAPOfLengthFree (k : ℕ∞)) (hk : 3 ≤ k) (hs : 0 < s)
    (hmem : ∀ j < k, a + j * s ∈ S) : False := by
  let f : Fin k → ℕ := fun j => a + j.val * s
  have hf : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    change a + i.val * s = a + j.val * s at hij
    exact Nat.eq_of_mul_eq_mul_right hs (by omega)
  have hsubset : Set.range f ⊆ S := by
    rintro _ ⟨j, rfl⟩
    exact hmem j.val j.isLt
  have hap : (Set.range f).IsAPOfLength (k : ℕ∞) := by
    refine ⟨a, s, ?_, ?_⟩
    · calc
        ENat.card (Set.range f) = ENat.card (Fin k) :=
          ENat.card_congr (Equiv.ofInjective f hf).symm
        _ = (k : ℕ∞) := by rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    · apply Set.ext
      intro v
      constructor
      · rintro ⟨j, hj⟩
        refine ⟨j.val, ?_, ?_⟩
        · exact_mod_cast j.isLt
        · simpa [f, nsmul_eq_mul] using hj
      · rintro ⟨j, hj, hv⟩
        have hj' : j < k := by exact_mod_cast hj
        refine ⟨⟨j, hj'⟩, ?_⟩
        change a + j * s = v
        simpa [nsmul_eq_mul] using hv
  have hle : (k : ℕ∞) ≤ ((1 : ℕ) : ℕ∞) :=
    hfree (Set.range f) hsubset hap
  have hsmall : k ≤ 1 := by exact_mod_cast hle
  omega

lemma erdos142_quarter_step {N d a b : ℕ}
    (hN : 0 < N) (hd : d < N) (ha : a < N)
    (hb : b = (a + d) % N) (hq : 4 * a / N = 4 * b / N) :
    (b = a + d ∧ 4 * d < N) ∨ (b + (N - d) = a ∧ ¬ 4 * d < N) := by
  have hdist : 4 * a < 4 * b + N ∧ 4 * b < 4 * a + N := by
    have hda := Nat.mod_add_div (4 * a) N
    have hdb := Nat.mod_add_div (4 * b) N
    rw [hq] at hda
    have hma := Nat.mod_lt (4 * a) hN
    have hmb := Nat.mod_lt (4 * b) hN
    constructor <;> omega
  obtain ⟨hab, hba⟩ := hdist
  by_cases h : a + d < N
  · have he : b = a + d := hb.trans (Nat.mod_eq_of_lt h)
    exact Or.inl ⟨he, by omega⟩
  · have hge : N ≤ a + d := by omega
    have hlt : a + d - N < N := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt] at hb
    exact Or.inr ⟨by omega, by omega⟩

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R3_H1_R1.H2 := by
  classical
  intro k N t hk hN A hcover hfree
  have hcover' (v : ℕ) : ∃ i, v % N + 1 ∈ A i := by
    apply hcover (v % N + 1)
    change 1 ≤ v % N + 1 ∧ v % N + 1 ≤ N
    have hv := Nat.mod_lt v hN
    omega
  let idx (v : ℕ) : Fin t := Classical.choose (hcover' v)
  have hidx (v : ℕ) : v % N + 1 ∈ A (idx v) :=
    Classical.choose_spec (hcover' v)
  let quarter (v : ℕ) : ℕ := 4 * (v % N) / N
  have hquarter (v : ℕ) : quarter v < 4 := by
    change 4 * (v % N) / N < 4
    apply (Nat.div_lt_iff_lt_mul hN).2
    have hv := Nat.mod_lt v hN
    omega
  let c : ℕ → Fin (4 * t) := fun v =>
    ⟨4 * (idx v).val + quarter v, by
      have hi := (idx v).isLt
      have hq := hquarter v
      omega⟩
  refine ⟨c, ?_⟩
  intro x hx d hd hne
  by_contra hbad
  have hmono (j : Fin k) : c ((x + j.val * d) % N) = c x := by
    by_contra hj
    exact hbad ⟨j, hj⟩
  let r (j : ℕ) : ℕ := (x + j * d) % N
  have hr (j : ℕ) : r j < N := Nat.mod_lt _ hN
  have hr0 : r 0 = x := by
    simp only [r, Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt hx]
  have hdata (j : ℕ) (hj : j < k) :
      idx (r j) = idx x ∧ 4 * r j / N = 4 * x / N := by
    have h := congrArg (fun z : Fin (4 * t) => z.val) (hmono ⟨j, hj⟩)
    change 4 * (idx (r j)).val + quarter (r j) =
      4 * (idx x).val + quarter x at h
    have hqj := hquarter (r j)
    have hqx := hquarter x
    have hq : quarter (r j) = quarter x := by omega
    constructor
    · apply Fin.ext
      omega
    · change 4 * (r j % N) / N = 4 * (x % N) / N at hq
      simpa only [Nat.mod_eq_of_lt (hr j), Nat.mod_eq_of_lt hx] using hq
  have hmem (j : ℕ) (hj : j < k) : r j + 1 ∈ A (idx x) := by
    have hm : r j + 1 ∈ A (idx (r j)) := by
      simpa only [Nat.mod_eq_of_lt (hr j)] using hidx (r j)
    rw [(hdata j hj).1] at hm
    exact hm
  have hnext (j : ℕ) : r (j + 1) = (r j + d) % N := by
    change (x + (j + 1) * d) % N = ((x + j * d) % N + d) % N
    rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc, Nat.mod_add_mod]
  have hsteps (j : ℕ) (hj : j + 1 < k) :
      (r (j + 1) = r j + d ∧ 4 * d < N) ∨
        (r (j + 1) + (N - d) = r j ∧ ¬ 4 * d < N) := by
    exact erdos142_quarter_step hN hd (hr j) (hnext j)
      ((hdata j (by omega)).2.trans (hdata (j + 1) hj).2.symm)
  by_cases hsmall : 4 * d < N
  · have hstep (j : ℕ) (hj : j + 1 < k) : r (j + 1) = r j + d := by
      rcases hsteps j hj with h | h
      · exact h.1
      · exact (h.2 hsmall).elim
    have he (j : ℕ) (hj : j < k) : r j = x + j * d := by
      induction j with
      | zero => simpa only [Nat.zero_mul, Nat.add_zero] using hr0
      | succ j ih =>
        calc
          r (j + 1) = r j + d := hstep j hj
          _ = x + (j + 1) * d := by
            rw [ih (by omega), Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    refine erdos142_cover_ap_contradiction (a := x + 1) (s := d)
      (hfree (idx x)) hk (by omega) ?_
    intro j hj
    have hm := hmem j hj
    rw [he j hj, Nat.add_right_comm x (j * d) 1] at hm
    exact hm
  · let e := N - d
    have hepos : 0 < e := by
      change 0 < N - d
      omega
    have hstep (j : ℕ) (hj : j + 1 < k) : r (j + 1) + e = r j := by
      rcases hsteps j hj with h | h
      · exact (hsmall h.2).elim
      · exact h.1
    have he (j : ℕ) (hj : j < k) : r j + j * e = x := by
      induction j with
      | zero => simpa only [Nat.zero_mul, Nat.add_zero] using hr0
      | succ j ih =>
        calc
          r (j + 1) + (j + 1) * e = (r (j + 1) + e) + j * e := by
            rw [Nat.add_mul, Nat.one_mul]
            ac_rfl
          _ = x := by rw [hstep j hj, ih (by omega)]
    let l := k - 1
    have hl : l < k := by
      change k - 1 < k
      omega
    refine erdos142_cover_ap_contradiction (a := r l + 1) (s := e)
      (hfree (idx x)) hk hepos ?_
    intro j hj
    have hjl : j ≤ l := by
      change j ≤ k - 1
      omega
    have hm : l - j < k := by omega
    have hv : r (l - j) = r l + j * e := by
      have hlast := he l hl
      have hterm := he (l - j) hm
      have hsum : (l - j) * e + j * e = l * e := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hjl]
      omega
    have h := hmem (l - j) hm
    rw [hv, Nat.add_right_comm (r l) (j * e) 1] at h
    exact h

-- Lean checking was unavailable in this workspace.
