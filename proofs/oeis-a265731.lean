import OMAStatements.S_oeis_a265731

open OMA.S_oeis_a265731

private theorem a265731_base_le (a e : ℕ) (ha : 0 < a) (he : 0 < e) :
    a ≤ a^e := by
  cases e with
  | zero => omega
  | succ k =>
    rw [pow_succ]
    have hp : 1 ≤ a^k := Nat.pow_pos ha
    simpa using Nat.mul_le_mul_right a hp

private theorem a265731_exp_le (a e : ℕ) (ha : 2 ≤ a) : e + 1 ≤ a^e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ]
    calc
      e + 1 + 1 ≤ (e + 1) * 2 := by omega
      _ ≤ a^e * a := Nat.mul_le_mul ih ha

private theorem a265731_normalize (a e m : ℕ) (ha : 0 < a) (he : 1 < e)
    (hm : 2 ≤ m) (hp : a^e ≤ m) :
    ∃ k ∈ Finset.Icc 2 m, a^k = a^e := by
  by_cases h : a = 1
  · subst a
    exact ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩, by simp⟩
  · have hb : 2 ≤ a := by omega
    have hc := a265731_exp_le a e hb
    exact ⟨e, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩

private theorem a265731_bounded_iff (m : ℕ) : Bounded m ↔ Qualifies m := by
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, x, hx, y, hy, z, hz, hcz, hm⟩
    exact ⟨a, b, c, x, y, z, (Finset.mem_Icc.mp ha).1, (Finset.mem_Icc.mp hb).1,
      (Finset.mem_Icc.mp hc).1, (Finset.mem_Icc.mp hx).1, (Finset.mem_Icc.mp hy).1,
      (Finset.mem_Icc.mp hz).1, hcz, hm⟩
  · rintro ⟨a, b, c, x, y, z, ha, hb, hc, hx, hy, hz, hcz, hm⟩
    have hp : 0 < a^x := Nat.pow_pos ha
    have hq : 0 < b^y := Nat.pow_pos hb
    have hm₂ : 2 ≤ m := by omega
    have hax : a^x ≤ m := by omega
    have hby : b^y ≤ m := by omega
    have hcz' : c^z ≤ m := hcz.le
    have ha' := (a265731_base_le a x ha (by omega)).trans hax
    have hb' := (a265731_base_le b y hb (by omega)).trans hby
    have hc' := (a265731_base_le c z hc (by omega)).trans hcz'
    obtain ⟨x', hx', hxx⟩ := a265731_normalize a x m ha hx hm₂ hax
    obtain ⟨y', hy', hyy⟩ := a265731_normalize b y m hb hy hm₂ hby
    obtain ⟨z', hz', hzz⟩ := a265731_normalize c z m hc hz hm₂ hcz'
    exact ⟨a, Finset.mem_Icc.mpr ⟨ha, ha'⟩, b, Finset.mem_Icc.mpr ⟨hb, hb'⟩,
      c, Finset.mem_Icc.mpr ⟨hc, hc'⟩, x', hx', y', hy', z', hz',
      hzz.trans hcz, by rw [hxx, hyy, ← hm]⟩

private theorem a265731_mem (N m : ℕ) : m ∈ termsThrough N ↔ Qualifies m ∧ m ≤ N := by
  simp only [termsThrough, Finset.mem_sort, Finset.mem_filter, Finset.mem_Icc,
    a265731_bounded_iff]
  constructor
  · rintro ⟨⟨_, hN⟩, hq⟩
    exact ⟨hq, hN⟩
  · rintro ⟨hq, hN⟩
    obtain ⟨a, b, c, x, y, z, ha, hb, hc, hx, hy, hz, hcz, hm⟩ := hq
    have hp : 0 < c^z := Nat.pow_pos hc
    exact ⟨⟨by omega, hN⟩, ⟨a, b, c, x, y, z, ha, hb, hc, hx, hy, hz, hcz, hm⟩⟩

private theorem a265731_family (k : ℕ) (hk : 0 < k) : Qualifies ((5*k)^2) := by
  refine ⟨3*k, 4*k, 5*k, 2, 2, 2, by omega, by omega, by omega,
    by decide, by decide, by decide, rfl, ?_⟩
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a265731.main := by
  constructor
  · intro N
    refine ⟨?_, ?_, a265731_mem N⟩
    · unfold termsThrough
      first
      | apply Finset.pairwise_sort
      | apply Finset.sort_sorted
      | exact?
    · unfold termsThrough
      apply Finset.sort_nodup
  · intro n hn
    let f : ℕ ↪ ℕ :=
      ⟨fun i => (5*(i+1))^2, by
        intro i j h
        change (5*(i+1))^2 = (5*(j+1))^2 at h
        have hmono : StrictMono (fun k : ℕ => (5*(k+1))^2) := by
          intro a b hab
          exact Nat.pow_lt_pow_left (by omega) (by decide)
        exact hmono.injective h⟩
    have hsub : (Finset.range n).map f ⊆ (Finset.Icc 1 (25*n^2)).filter Bounded := by
      intro m hm
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hm
      have hi' : i + 1 ≤ n := Finset.mem_range.mp hi
      have hb : (5*(i+1))^2 ≤ (5*n)^2 := Nat.pow_le_pow_left (by omega) _
      have hN : (5*(i+1))^2 ≤ 25*n^2 := by
        calc
          _ ≤ (5*n)^2 := hb
          _ = 25*n^2 := by ring
      have hq := a265731_family (i+1) (by omega)
      have hmem := (a265731_mem _ _).mpr ⟨hq, hN⟩
      change (5*(i+1))^2 ∈ (Finset.Icc 1 (25*n^2)).filter Bounded
      simpa only [termsThrough, Finset.mem_sort] using hmem
    have hcard := Finset.card_le_card hsub
    simpa [termsThrough] using hcard
