import OMAStatements.S_mo_328751
import Mathlib

namespace OMA.S_mo_328751_aux

open OMA.S_mo_328751

private lemma ri_zero (b : ℕ) : radicalInverse b 0 = 0 := by
  rw [radicalInverse]
  split <;> simp

private lemma ri_step (b n : ℕ) (hb : 2 ≤ b) :
    (b : ℝ) * radicalInverse b n = (n % b : ℕ) + radicalInverse b (n / b) := by
  by_cases hn : n = 0
  · subst n
    simp [ri_zero]
  · conv_lhs => rw [radicalInverse]
    have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
    simp only [hb, hn, ↓reduceDIte, ↓reduceIte, mul_add, mul_div_cancel₀ _ hb']

private lemma ri_bounds (b : ℕ) (hb : 2 ≤ b) (n : ℕ) :
    0 ≤ radicalInverse b n ∧ radicalInverse b n < 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn, ri_zero]
    have h := ih (n / b) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by omega))
    have hb' : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
    have hm : (n % b : ℕ) < b := Nat.mod_lt _ (by omega)
    have hm' : ((n % b : ℕ) : ℝ) + 1 ≤ b := by exact_mod_cast hm
    constructor
    · apply nonneg_of_mul_nonneg_right _ hb'
      rw [ri_step b n hb]
      exact add_nonneg (Nat.cast_nonneg _) h.1
    · apply (mul_lt_mul_iff_right₀ hb').mp
      rw [mul_one, ri_step b n hb]
      linarith [h.2]

private lemma cell (j k : ℕ) (z : ℝ) (hz : 0 ≤ z ∧ z < 1) :
    ((k : ℝ) ≤ (j : ℝ) + z ∧ (j : ℝ) + z < (k : ℝ) + 1) ↔ j = k := by
  constructor
  · rintro ⟨hl, hu⟩
    rcases lt_trichotomy j k with h | h | h
    · have h' : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
      linarith [hz.2]
    · exact h
    · have h' : (k : ℝ) + 1 ≤ j := by exact_mod_cast h
      linarith [hz.1]
  · rintro rfl
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩

private lemma ri_injective (b : ℕ) (hb : 2 ≤ b) : Function.Injective (radicalInverse b) := by
  have aux : ∀ s n m : ℕ, n + m ≤ s → radicalInverse b n = radicalInverse b m → n = m := by
    intro s
    induction s with
    | zero => intro n m h; omega
    | succ s ih =>
      intro n m hsum he
      by_cases hz : n = 0 ∧ m = 0
      · omega
      have h := congrArg (fun z : ℝ => (b : ℝ) * z) he
      change (b : ℝ) * radicalInverse b n = (b : ℝ) * radicalInverse b m at h
      rw [ri_step b n hb, ri_step b m hb] at h
      have hmod : n % b = m % b := (cell _ _ _ (ri_bounds b hb _)).mp (by
        rw [h]
        constructor <;> linarith [(ri_bounds b hb (m / b)).1, (ri_bounds b hb (m / b)).2])
      have hquot : n / b = m / b := by
        apply ih
        · have hn := Nat.div_le_self n b
          have hm := Nat.div_le_self m b
          rcases Nat.eq_zero_or_pos n with hn0 | hn0
          · have hm0 : 0 < m := by omega
            have := Nat.div_lt_self hm0 (by omega : 1 < b)
            omega
          · have := Nat.div_lt_self hn0 (by omega : 1 < b)
            omega
        · simpa [hmod] using h
      calc
        n = b * (n / b) + n % b := (Nat.div_add_mod n b).symm
        _ = m := by rw [hquot, hmod, Nat.div_add_mod]
  intro n m h
  exact aux (n + m) n m le_rfl h

private lemma dig_step (b n : ℕ) (hb : 2 ≤ b) :
    digitSum b n = n % b + digitSum b (n / b) := by
  by_cases hn : n = 0
  · subst n
    simp only [Nat.zero_mod, Nat.zero_div, zero_add]
  · conv_lhs => rw [digitSum]
    simp [hb, hn]

private lemma dig_zero (b : ℕ) : digitSum b 0 = 0 := by
  rw [digitSum]
  split <;> simp

private lemma dig_bound (b : ℕ) (hb : 2 ≤ b) (k n : ℕ) (hn : n < b ^ k) :
    digitSum b n ≤ (b - 1) * k := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    simp [this, dig_zero]
  | succ k ih =>
    rw [pow_succ'] at hn
    have hd := ih (n / b) (Nat.div_lt_of_lt_mul hn)
    have hm := Nat.mod_lt n (by omega : 0 < b)
    rw [dig_step b n hb, Nat.mul_succ]
    omega

private lemma dig_pow (b : ℕ) (hb : 2 ≤ b) (k : ℕ) : digitSum b (b ^ k) = 1 := by
  induction k with
  | zero =>
    rw [pow_zero, dig_step b 1 hb]
    have h : 1 < b := by omega
    simp [Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h, dig_zero]
  | succ k ih =>
    rw [dig_step _ _ hb, pow_succ, Nat.mul_mod_left, Nat.mul_div_left _ (by omega), zero_add, ih]

private lemma block_div {b t : ℕ} (ht : t < b) (a : ℕ) : (t + a * b) / b = a := by
  rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ht, zero_add]

private lemma block_mod {b t : ℕ} (ht : t < b) (a : ℕ) : (t + a * b) % b = t := by
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]

private lemma block_lt {b a t M : ℕ} (ha : a < M) (ht : t < b) : t + a * b < M * b := by
  calc
    t + a * b < b + a * b := Nat.add_lt_add_right ht _
    _ = (a + 1) * b := by ring
    _ ≤ M * b := Nat.mul_le_mul_right _ ha

private def rev (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, t => (t % b) * b ^ k + rev b k (t / b)

private lemma rev_lt (b : ℕ) (hb : 2 ≤ b) (k t : ℕ) : rev b k t < b ^ k := by
  induction k generalizing t with
  | zero => simp [rev]
  | succ k ih =>
    calc
      rev b (k + 1) t < (t % b) * b ^ k + b ^ k := Nat.add_lt_add_left (ih _) _
      _ = (t % b + 1) * b ^ k := by ring
      _ ≤ b ^ (k + 1) := by
        rw [pow_succ']
        exact Nat.mul_le_mul_right _ (Nat.mod_lt _ (by omega))

private lemma ri_block (b : ℕ) (hb : 2 ≤ b) (k a t : ℕ) (ht : t < b ^ k) :
    ((b ^ k : ℕ) : ℝ) * radicalInverse b (t + a * b ^ k) =
      (rev b k t : ℝ) + radicalInverse b a := by
  induction k generalizing t with
  | zero =>
    have : t = 0 := by simpa using ht
    simp [this, rev]
  | succ k ih =>
    have hd : t / b < b ^ k := Nat.div_lt_of_lt_mul (by simpa only [pow_succ'] using ht)
    have hdiv : (t + a * (b ^ k * b)) / b = t / b + a * b ^ k := by
      rw [← mul_assoc, Nat.add_mul_div_right _ _ (by omega)]
    have hmod : (t + a * (b ^ k * b)) % b = t % b := by
      rw [← mul_assoc, Nat.add_mul_mod_self_right]
    rw [pow_succ, Nat.cast_mul, mul_assoc, ri_step _ _ hb, hdiv, hmod, mul_add, ih _ hd, rev]
    push_cast
    ring

private lemma rev_bij (b : ℕ) (hb : 2 ≤ b) (k : ℕ) :
    Function.Bijective (fun t : Fin (b ^ k) => (⟨rev b k t, rev_lt b hb k t⟩ : Fin (b ^ k))) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, rfl⟩
  intro t u h
  have h' := congrArg Fin.val h
  change rev b k t = rev b k u at h'
  have ht := ri_block b hb k 0 t t.isLt
  have hu := ri_block b hb k 0 u u.isLt
  simp only [zero_mul, add_zero, ri_zero] at ht hu
  have hp : (0 : ℝ) < ((b ^ k : ℕ) : ℝ) := by
    exact_mod_cast (pow_pos (by omega : 0 < b) k)
  apply Fin.ext
  apply ri_injective b hb
  apply (mul_right_inj' hp.ne').mp
  rw [ht, hu, h']

private noncomputable def cut (N : ℕ) (p : ℕ → Prop) : Finset ℕ :=
  letI := Classical.decPred p
  (Finset.range N).filter p

private lemma mem_cut {N n : ℕ} {p : ℕ → Prop} :
    n ∈ cut N p ↔ n < N ∧ p n := by
  simp [cut]

private noncomputable def count (b N : ℕ) (x : ℝ) : ℕ :=
  (cut N (fun n => radicalInverse b n < x)).card

private lemma count_mul (b M : ℕ) (hb : 2 ≤ b) (x : ℝ) (hx : 0 ≤ x) (hx' : x < 1) :
    count b (M * b) x =
      M * Nat.floor ((b : ℝ) * x) + count b M ((b : ℝ) * x - (Nat.floor ((b : ℝ) * x) : ℝ)) := by
  classical
  let d := Nat.floor ((b : ℝ) * x)
  let y := (b : ℝ) * x - (d : ℝ)
  have hb' : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hd : d < b := by
    have h := (Nat.floor_le (mul_nonneg hb'.le hx)).trans_lt (mul_lt_of_lt_one_right hb' hx')
    exact_mod_cast h
  have hy : 0 ≤ y := sub_nonneg.mpr (Nat.floor_le (mul_nonneg hb'.le hx))
  have hy' : y < 1 := by
    dsimp [y, d]
    linarith [Nat.lt_floor_add_one ((b : ℝ) * x)]
  have split_point (n : ℕ) :
      radicalInverse b n < x ↔ n % b < d ∨ (n % b = d ∧ radicalInverse b (n / b) < y) := by
    rw [← mul_lt_mul_iff_right₀ hb', ri_step _ _ hb]
    have hxy : (b : ℝ) * x = (d : ℝ) + y := by dsimp [y]; ring
    rw [hxy]
    have hz := ri_bounds b hb (n / b)
    rcases lt_trichotomy (n % b) d with h | h | h
    · have h' : ((n % b : ℕ) : ℝ) + 1 ≤ d := by exact_mod_cast h
      simp only [h, true_or, iff_true]
      linarith [hz.2]
    · simp [h]
    · have h' : (d : ℝ) + 1 ≤ ((n % b : ℕ) : ℝ) := by exact_mod_cast h
      have hh : ¬ (n % b < d) := by omega
      have he : n % b ≠ d := by omega
      simp only [hh, he, false_and, or_false, iff_false]
      linarith [hz.1]
  let A := cut (M * b) (fun n => n % b < d)
  let B := cut (M * b) (fun n => n % b = d ∧ radicalInverse b (n / b) < y)
  have hsplit : cut (M * b) (fun n => radicalInverse b n < x) = A ∪ B := by
    ext n
    simp only [A, B, Finset.mem_union, mem_cut, split_point]
    tauto
  have hdis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro n ha hb₁
    simp only [A, B, mem_cut] at ha hb₁
    omega
  have hA : A.card = M * d := by
    rw [← Finset.card_range M, ← Finset.card_range d, ← Finset.card_product]
    refine Finset.card_bij (fun n _ => (n / b, n % b)) ?_ ?_ ?_
    · intro n hn
      simp only [A, mem_cut, Finset.mem_product, Finset.mem_range] at hn ⊢
      exact ⟨Nat.div_lt_of_lt_mul (by simpa only [mul_comm b M] using hn.1), hn.2⟩
    · intro n _ m _ h
      have hq := congrArg Prod.fst h
      have hr := congrArg Prod.snd h
      dsimp at hq hr
      calc
        n = b * (n / b) + n % b := (Nat.div_add_mod n b).symm
        _ = m := by rw [hq, hr, Nat.div_add_mod]
    · rintro ⟨q, r⟩ h
      simp only [Finset.mem_product, Finset.mem_range] at h
      have hr := h.2.trans hd
      refine ⟨r + q * b, ?_, ?_⟩
      · simp only [A, mem_cut, block_mod hr]
        exact ⟨block_lt h.1 hr, h.2⟩
      · simp [block_div hr, block_mod hr]
  have hB : B.card = count b M y := by
    unfold count
    refine Finset.card_bij (fun n _ => n / b) ?_ ?_ ?_
    · intro n hn
      simp only [B, mem_cut] at hn ⊢
      exact ⟨Nat.div_lt_of_lt_mul (by simpa only [mul_comm b M] using hn.1), hn.2.2⟩
    · intro n hn m hm h
      simp only [B, mem_cut] at hn hm
      calc
        n = b * (n / b) + n % b := (Nat.div_add_mod n b).symm
        _ = m := by rw [h, hn.2.1, ← hm.2.1, Nat.div_add_mod]
    · intro q hq
      rw [mem_cut] at hq
      refine ⟨d + q * b, ?_, block_div hd q⟩
      simp only [B, mem_cut, block_mod hd, block_div hd, true_and]
      exact ⟨block_lt hq.1 hd, hq.2⟩
  change (cut (M * b) (fun n => radicalInverse b n < x)).card = M * d + count b M y
  rw [hsplit, Finset.card_union_of_disjoint hdis, hA, hB]

private lemma count_append (b L R : ℕ) (x : ℝ) :
    ∃ C : ℕ, C ≤ R ∧ count b (L + R) x = count b L x + C := by
  classical
  let T := (Finset.Ico L (L + R)).filter (fun n => radicalInverse b n < x)
  have hd : Disjoint (cut L (fun n => radicalInverse b n < x)) T := by
    apply Finset.disjoint_left.mpr
    intro n hn ht
    simp only [T, mem_cut, Finset.mem_filter, Finset.mem_Ico] at hn ht
    omega
  have he : cut (L + R) (fun n => radicalInverse b n < x) =
      cut L (fun n => radicalInverse b n < x) ∪ T := by
    ext n
    simp only [T, Finset.mem_union, mem_cut, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨hn, hp⟩
      by_cases hl : n < L
      · exact Or.inl ⟨hl, hp⟩
      · exact Or.inr ⟨⟨by omega, hn⟩, hp⟩
    · rintro (⟨hn, hp⟩ | ⟨⟨_, hn⟩, hp⟩)
      · exact ⟨by omega, hp⟩
      · exact ⟨hn, hp⟩
  refine ⟨T.card, ?_, ?_⟩
  · have h := Finset.card_filter_le (Finset.Ico L (L + R)) (fun n => radicalInverse b n < x)
    simpa [T, Nat.card_Ico] using h
  · unfold count
    rw [he, Finset.card_union_of_disjoint hd]

private lemma count_bound (b : ℕ) (hb : 2 ≤ b) (N : ℕ) (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    |(count b N x : ℝ) - (N : ℝ) * x| ≤ (digitSum b N : ℝ) := by
  induction N using Nat.strong_induction_on generalizing x with
  | h N ih =>
    by_cases hN : N = 0
    · subst N
      simp [count, cut, dig_zero]
    by_cases hx1 : x = 1
    · subst x
      have he : count b N 1 = N := by
        unfold count cut
        rw [Finset.filter_true_of_mem (fun n _ => (ri_bounds b hb n).2), Finset.card_range]
      simp [he]
    let M := N / b
    let r := N % b
    have hN' : M * b + r = N := by simpa [M, r, mul_comm] using Nat.div_add_mod N b
    obtain ⟨C, hC, hc⟩ := count_append b (M * b) r x
    rw [hN', count_mul b M hb x hx (lt_of_le_of_ne hx' hx1)] at hc
    let d := Nat.floor ((b : ℝ) * x)
    let y := (b : ℝ) * x - (d : ℝ)
    have hbx : 0 ≤ (b : ℝ) * x := mul_nonneg (Nat.cast_nonneg _) hx
    have hy : 0 ≤ y := sub_nonneg.mpr (Nat.floor_le hbx)
    have hy' : y ≤ 1 := by
      dsimp [y, d]
      linarith [Nat.lt_floor_add_one ((b : ℝ) * x)]
    have hmain := ih M (Nat.div_lt_self (Nat.pos_of_ne_zero hN) (by omega)) y hy hy'
    have hrem : |(C : ℝ) - (r : ℝ) * x| ≤ (r : ℝ) := by
      have hC' : (C : ℝ) ≤ r := by exact_mod_cast hC
      have hrx : (r : ℝ) * x ∈ Set.Icc (0 : ℝ) (r : ℝ) :=
        ⟨mul_nonneg (Nat.cast_nonneg _) hx, mul_le_of_le_one_right (Nat.cast_nonneg _) hx'⟩
      exact abs_le.mpr ⟨by linarith [hrx.2, Nat.cast_nonneg (α := ℝ) C], by linarith [hrx.1]⟩
    change count b N x = M * d + count b M y + C at hc
    have hscale : (count b N x : ℝ) - (N : ℝ) * x =
        ((count b M y : ℝ) - (M : ℝ) * y) + ((C : ℝ) - (r : ℝ) * x) := by
      rw [hc]
      conv_lhs => rw [← hN']
      push_cast
      dsimp [y]
      ring
    rw [hscale, dig_step b N hb]
    push_cast
    exact (abs_add_le _ _).trans (by dsimp [M, r] at *; linarith)

private lemma box_line (N : ℕ) (f : ℕ → ℝ) (u : Fin 1 → ℝ) :
    boxCount (fun n : Fin N => fun _ : Fin 1 => f n) u =
      (cut N (fun n => f n < u 0)).card := by
  classical
  unfold boxCount
  refine Finset.card_bij (fun n _ => n.val) ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.forall_fin_one] at hn
    exact mem_cut.mpr ⟨n.isLt, hn⟩
  · intro n _ m _ h
    exact Fin.ext h
  · intro n hn
    obtain ⟨hn, hu⟩ := mem_cut.mp hn
    refine ⟨⟨n, hn⟩, ?_, rfl⟩
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.forall_fin_one] using hu

private lemma one_prod (u : Fin 1 → ℝ) : ∏ i : Fin 1, u i = u 0 := by
  simp

private lemma discrepancy_upper {N : ℕ} {pts : Fin N → Fin 1 → ℝ} {D : ℝ}
    (h : ∀ u, 0 ≤ u 0 → u 0 ≤ 1 → |(boxCount pts u : ℝ) / (N : ℝ) - u 0| ≤ D) :
    starDiscrepancy pts ≤ D := by
  apply csSup_le
  · exact ⟨_, fun _ => 0, fun _ => ⟨le_rfl, zero_le_one⟩, rfl⟩
  · rintro _ ⟨u, hu, rfl⟩
    simpa only [one_prod] using h u (hu 0).1 (hu 0).2

private lemma discrepancy_lower {N : ℕ} (hN : 0 < N) (pts : Fin N → Fin 1 → ℝ)
    (z : Fin N) (hz : pts z 0 = 0) : 1 / (N : ℝ) ≤ starDiscrepancy pts := by
  classical
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  have hbounded : BddAbove {d : ℝ | ∃ u : Fin 1 → ℝ,
      (∀ i, 0 ≤ u i ∧ u i ≤ 1) ∧ d = |(boxCount pts u : ℝ) / (N : ℝ) - ∏ i, u i|} := by
    refine ⟨1, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    rw [one_prod, abs_le]
    have hcard : boxCount pts u ≤ N := by
      unfold boxCount
      simpa using Finset.card_filter_le (Finset.univ : Finset (Fin N)) (fun n => ∀ i, pts n i < u i)
    have hcard' : (boxCount pts u : ℝ) ≤ N := by exact_mod_cast hcard
    have h₀ : 0 ≤ (boxCount pts u : ℝ) / (N : ℝ) := by positivity
    have h₁ := (div_le_one hp).mpr hcard'
    constructor <;> linarith [(hu 0).1, (hu 0).2]
  by_contra! h
  let x := min (1 / 2 : ℝ) ((1 / (N : ℝ) - starDiscrepancy pts) / 2)
  have hx : 0 < x := lt_min (by norm_num) (by linarith)
  have hx₁ : x ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hx₂ : x < 1 / (N : ℝ) - starDiscrepancy pts :=
    (min_le_right _ _).trans_lt (by linarith)
  have hcount : 1 ≤ boxCount pts (fun _ => x) := by
    unfold boxCount
    apply Finset.card_pos.mpr
    exact ⟨z, by simpa [Fin.forall_fin_one, hz] using hx⟩
  have hdiv : 1 / (N : ℝ) ≤ (boxCount pts (fun _ => x) : ℝ) / (N : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hcount) hp.le
  have hsup : |(boxCount pts (fun _ => x) : ℝ) / (N : ℝ) - x| ≤ starDiscrepancy pts := by
    apply le_csSup hbounded
    exact ⟨fun _ => x, fun _ => ⟨hx.le, hx₁⟩, by rw [one_prod]⟩
  have hab := le_abs_self ((boxCount pts (fun _ => x) : ℝ) / (N : ℝ) - x)
  linarith

private lemma halton_upper (b N : ℕ) (hb : 2 ≤ b) (hN : 0 < N) :
    starDiscrepancy (fun n : Fin N => haltonSeq 1 (fun _ => b) n.val) ≤
      (digitSum b N : ℝ) / (N : ℝ) := by
  apply discrepancy_upper
  intro u hu hu'
  change |(boxCount (fun n : Fin N => fun _ : Fin 1 => radicalInverse b n) u : ℝ) / (N : ℝ) -
    u 0| ≤ (digitSum b N : ℝ) / (N : ℝ)
  rw [box_line]
  change |(count b N (u 0) : ℝ) / (N : ℝ) - u 0| ≤ _
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  rw [← abs_of_pos hp, le_div_iff₀ (abs_pos.mpr hp.ne'), ← abs_mul, abs_of_pos hp, sub_mul,
    div_mul_cancel₀ _ hp.ne', mul_comm (u 0)]
  exact count_bound b hb N _ hu hu'

private lemma uniform_eq (N : ℕ) (hN : 0 < N) :
    starDiscrepancy (fun n : Fin N => fun _ : Fin 1 => (n.val : ℝ) / (N : ℝ)) = 1 / (N : ℝ) := by
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  apply le_antisymm
  · apply discrepancy_upper
    intro u hu hu'
    rw [box_line N (fun n => (n : ℝ) / (N : ℝ))]
    let y := (N : ℝ) * u 0
    let d := Nat.ceil y
    have hd : d ≤ N := Nat.ceil_le.mpr (mul_le_of_le_one_right hp.le hu')
    have hc : cut N (fun n => (n : ℝ) / (N : ℝ) < u 0) = Finset.range d := by
      ext n
      rw [mem_cut, Finset.mem_range, div_lt_iff₀ hp, mul_comm, ← Nat.lt_ceil]
      exact ⟨And.right, fun h => ⟨h.trans_le hd, h⟩⟩
    rw [hc, Finset.card_range]
    have hlo : y ≤ (d : ℝ) := Nat.le_ceil _
    have hhi : (d : ℝ) < y + 1 := Nat.ceil_lt_add_one (mul_nonneg hp.le hu)
    have he : (d : ℝ) / (N : ℝ) - u 0 = ((d : ℝ) - y) / (N : ℝ) := by
      apply (eq_div_iff hp.ne').mpr
      rw [sub_mul, div_mul_cancel₀ _ hp.ne', mul_comm (u 0)]
    rw [he, abs_div, abs_of_pos hp, abs_of_nonneg (sub_nonneg.mpr hlo)]
    exact div_le_div_of_nonneg_right (by linarith) hp.le
  · exact discrepancy_lower hN _ ⟨0, hN⟩ (by simp)

private lemma discrepancy_perm {s N : ℕ} (pts : Fin N → Fin s → ℝ) (σ : Equiv.Perm (Fin N)) :
    starDiscrepancy (pts ∘ σ) = starDiscrepancy pts := by
  classical
  have hbox (u : Fin s → ℝ) : boxCount (pts ∘ σ) u = boxCount pts u := by
    unfold boxCount
    apply Finset.card_bijective σ σ.bijective
    intro n
    simp
  simp only [starDiscrepancy, hbox]

private lemma quotient_cell {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (n a : ℕ) :
    ((a : ℝ) / (p : ℝ) ≤ (n : ℝ) / ((p * q : ℕ) : ℝ) ∧
      (n : ℝ) / ((p * q : ℕ) : ℝ) < ((a + 1 : ℕ) : ℝ) / (p : ℝ)) ↔ n / q = a := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [Nat.cast_mul, mul_comm (p : ℝ), ← div_div, div_le_div_iff_of_pos_right hp',
    div_lt_div_iff_of_pos_right hp', le_div_iff₀ hq', div_lt_iff₀ hq']
  have hl : (a : ℝ) * (q : ℝ) ≤ (n : ℝ) ↔ a ≤ n / q := by
    rw [Nat.le_div_iff_mul_le hq]
    exact_mod_cast (Iff.rfl : a * q ≤ n ↔ a * q ≤ n)
  have hu : (n : ℝ) < ((a + 1 : ℕ) : ℝ) * (q : ℝ) ↔ n / q < a + 1 := by
    rw [Nat.div_lt_iff_lt_mul hq]
    exact_mod_cast (Iff.rfl : n < (a + 1) * q ↔ n < (a + 1) * q)
  rw [hl, hu]
  omega

private lemma hammersley_net (b k r a c : ℕ) (hb : 2 ≤ b) (hr : r ≤ k)
    (ha : a < b ^ r) (hc : c < b ^ (k - r)) :
    ∃! n : Fin (b ^ k),
      (a : ℝ) / ((b ^ r : ℕ) : ℝ) ≤ hammersley2D b (b ^ k) n 0 ∧
      hammersley2D b (b ^ k) n 0 < ((a + 1 : ℕ) : ℝ) / ((b ^ r : ℕ) : ℝ) ∧
      (c : ℝ) / ((b ^ (k - r) : ℕ) : ℝ) ≤ hammersley2D b (b ^ k) n 1 ∧
      hammersley2D b (b ^ k) n 1 < ((c + 1 : ℕ) : ℝ) / ((b ^ (k - r) : ℕ) : ℝ) := by
  let m := k - r
  let p := b ^ r
  let q := b ^ m
  have hp : 0 < p := pow_pos (by omega) _
  have hq : 0 < q := pow_pos (by omega) _
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hpow : b ^ k = p * q := by
    dsimp [p, q, m]
    rw [← pow_add, Nat.add_sub_of_le hr]
  have first (n : Fin (b ^ k)) :
      ((a : ℝ) / (p : ℝ) ≤ hammersley2D b (b ^ k) n 0 ∧
       hammersley2D b (b ^ k) n 0 < ((a + 1 : ℕ) : ℝ) / (p : ℝ)) ↔ n.val / q = a := by
    change ((a : ℝ) / (p : ℝ) ≤ (n.val : ℝ) / ((b ^ k : ℕ) : ℝ) ∧
      (n.val : ℝ) / ((b ^ k : ℕ) : ℝ) < ((a + 1 : ℕ) : ℝ) / (p : ℝ)) ↔ _
    rw [show ((b ^ k : ℕ) : ℝ) = ((p * q : ℕ) : ℝ) from congrArg (fun z : ℕ => (z : ℝ)) hpow]
    exact quotient_cell hp hq n.val a
  have second (t : Fin q) :
      ((c : ℝ) / (q : ℝ) ≤ radicalInverse b (t.val + a * q) ∧
       radicalInverse b (t.val + a * q) < ((c + 1 : ℕ) : ℝ) / (q : ℝ)) ↔ rev b m t = c := by
    rw [div_le_iff₀ hq', lt_div_iff₀ hq', mul_comm (radicalInverse b _),
      ri_block b hb m a t t.isLt, Nat.cast_add, Nat.cast_one]
    exact cell _ _ _ (ri_bounds b hb a)
  obtain ⟨t, ht⟩ := (rev_bij b hb m).surjective (⟨c, hc⟩ : Fin q)
  let n₀ : Fin (b ^ k) := ⟨t.val + a * q, hpow.symm ▸ block_lt ha t.isLt⟩
  have hfirst := (first n₀).mpr (block_div t.isLt a)
  have hsecond := (second t).mpr (congrArg Fin.val ht)
  refine ⟨n₀, ⟨hfirst.1, hfirst.2, hsecond.1, hsecond.2⟩, ?_⟩
  rintro n ⟨hl, hu, hc₀, hc₁⟩
  have hn := (first n).mp ⟨hl, hu⟩
  let v : Fin q := ⟨n.val % q, Nat.mod_lt _ hq⟩
  have hnv : n.val = v.val + a * q := by
    dsimp [v]
    rw [← hn]
    simpa only [mul_comm, add_comm] using (Nat.div_add_mod n.val q).symm
  change (c : ℝ) / (q : ℝ) ≤ radicalInverse b n.val at hc₀
  change radicalInverse b n.val < ((c + 1 : ℕ) : ℝ) / (q : ℝ) at hc₁
  rw [hnv] at hc₀ hc₁
  have hv := (second v).mp ⟨hc₀, hc₁⟩
  have hvt : v = t := (rev_bij b hb m).injective (Fin.ext (hv.trans (congrArg Fin.val ht).symm))
  exact Fin.ext (by rw [hnv, hvt])

end OMA.S_mo_328751_aux

open OMA.S_mo_328751 OMA.S_mo_328751_aux in
theorem OMA.solution : type_of% @OMA.S_mo_328751.main := by
  refine ⟨?_, ?_, ?_, ?_, uniform_eq, hammersley_net⟩
  · intro s bases hs hb
    refine ⟨fun n i => ri_bounds (bases i) (hb i) n, ?_⟩
    intro n m h
    let i : Fin s := ⟨0, hs⟩
    exact ri_injective (bases i) (hb i) (congrFun h i)
  · intro s N pts σ
    exact discrepancy_perm pts σ
  · intro b N hb hN
    exact ⟨halton_upper b N hb hN, fun k hk => dig_bound b hb k N hk⟩
  · intro b k hb
    have hN : 0 < b ^ k := pow_pos (by omega) _
    apply le_antisymm
    · simpa only [dig_pow b hb k, Nat.cast_one] using halton_upper b (b ^ k) hb hN
    · exact discrepancy_lower hN _ ⟨0, hN⟩ (ri_zero b)
