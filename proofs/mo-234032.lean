import OMAStatements.S_mo_234032

namespace RowMajorities

open OMA.S_mo_234032 Finset Filter
open scoped BigOperators

private noncomputable def columns (n : ℕ) (α : ℝ) : ℕ := 2 ^ ⌊(n : ℝ) ^ α⌋₊

private def feasible (n : ℕ) (α β : ℝ) (k : ℕ) : Prop :=
  ∀ A : Fin (2^n) → Fin (columns n α) → Bool,
    (∀ i, β * (columns n α : ℝ) <
        ((univ.filter (fun j => A i j = true)).card : ℝ)) →
    ∃ S : Finset (Fin (columns n α)), S.card ≤ k ∧
      ∀ i, S.card < 2 * (S.filter (fun j => A i j = true)).card

private theorem worst_le {n : ℕ} {α β : ℝ} {k : ℕ} (h : feasible n α β k) :
    worst n α β ≤ k := by
  change sInf {j | feasible n α β j} ≤ k
  exact csInf_le' h

private theorem feasible_worst {n : ℕ} {α β : ℝ} (hβ : 1 / 2 ≤ β) :
    feasible n α β (worst n α β) := by
  change sInf {j | feasible n α β j} ∈ {j | feasible n α β j}
  apply Nat.sInf_mem
  refine ⟨columns n α, fun A hA => ⟨univ, by simp, fun i => ?_⟩⟩
  have h := hA i
  have hc : (0 : ℝ) ≤ columns n α := by positivity
  have h' : (columns n α : ℝ) <
      2 * ((univ.filter (fun j => A i j = true)).card : ℝ) := by nlinarith
  simpa only [card_univ, Fintype.card_fin] using (show columns n α <
    2 * (univ.filter (fun j => A i j = true)).card by exact_mod_cast h')

/-- Multiplying row weights by reciprocal factors gives a potential that decreases
when a column is chosen by averaging over the unused columns. -/
private theorem select_by_potential {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → κ → Bool) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1 / 4) (k : ℕ)
    (hm : 0 < Fintype.card κ) (hk : (k : ℝ) ≤ ε * (Fintype.card κ : ℝ) / 2)
    (hA : ∀ i, (1 / 2 + ε) * (Fintype.card κ : ℝ) ≤
      ((univ.filter (fun j => A i j = true)).card : ℝ))
    (hsmall : (Fintype.card ι : ℝ) * (1 - ε ^ 2 / 2) ^ k < 1) :
    ∃ S : Finset κ, S.card = k ∧ ∀ i, S.card < 2 * (S.filter (fun j => A i j = true)).card := by
  classical
  let r : ℝ := 1 + ε
  let d : ℝ := 1 - ε ^ 2 / 2
  have hr : 1 ≤ r := by dsimp [r]; linarith
  have hr0 : 0 < r := by linarith
  have hd : 0 ≤ d := by
    dsimp [d]
    nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hε')]
  let w : ι → κ → ℝ := fun i j => if A i j = true then r⁻¹ else r
  let P : ι → Finset κ → ℝ := fun i S => ∏ j ∈ S, w i j
  let V : Finset κ → ℝ := fun S => ∑ i, P i S
  have hP (i : ι) (S : Finset κ) : 0 ≤ P i S := by
    apply prod_nonneg
    intro j _
    dsimp [w]
    split_ifs <;> positivity
  have havg (S : Finset κ) (hS : (S.card : ℝ) ≤ ε * (Fintype.card κ : ℝ) / 2)
      (i : ι) :
      ∑ j ∈ (univ \ S), w i j ≤ ((univ \ S).card : ℝ) * d := by
    let T : Finset κ := univ \ S
    let p : κ → Prop := fun j => A i j = true
    let g : ℝ := ((T.filter p).card : ℝ)
    let t : ℝ := (T.card : ℝ)
    let m : ℝ := (Fintype.card κ : ℝ)
    have hdiff : T.filter p = univ.filter p \ S := by
      ext j
      constructor
      · intro hj
        obtain ⟨hjT, hjp⟩ := mem_filter.mp hj
        obtain ⟨_, hjS⟩ := mem_sdiff.mp hjT
        exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hjp⟩, hjS⟩
      · intro hj
        obtain ⟨hjp, hjS⟩ := mem_sdiff.mp hj
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hjS⟩, (mem_filter.mp hjp).2⟩
    have hg : (1 / 2 + ε) * m ≤ g + S.card := by
      apply (hA i).trans
      have hh := card_le_card_sdiff_add_card (s := univ.filter p) (t := S)
      rw [← hdiff] at hh
      change ((univ.filter p).card : ℝ) ≤ ((T.filter p).card : ℝ) + S.card
      exact_mod_cast hh
    have htm : t ≤ m := by
      change (T.card : ℝ) ≤ (Fintype.card κ : ℝ)
      exact_mod_cast (card_le_univ T)
    have hgt : (1 / 2 + ε / 2) * t ≤ g := by
      have hh := mul_le_mul_of_nonneg_left htm (show 0 ≤ 1 / 2 + ε / 2 by positivity)
      dsimp [m] at hg hS ⊢
      linarith
    have hsplit : ((T.filter (fun j => ¬p j)).card : ℝ) = t - g := by
      have hh := T.card_filter_add_card_filter_not p
      have hh' : ((T.filter p).card : ℝ) + ((T.filter (fun j => ¬p j)).card : ℝ) =
          (T.card : ℝ) := by exact_mod_cast hh
      dsimp [t, g]
      linarith
    have hgap : 0 ≤ r - r⁻¹ := by
      have h := (inv_le_one₀ hr0).mpr hr
      linarith
    change ∑ j ∈ T, (if p j then r⁻¹ else r) ≤ t * d
    rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, hsplit]
    change g * r⁻¹ + (t - g) * r ≤ t * d
    calc
      _ = t * r - g * (r - r⁻¹) := by ring
      _ ≤ t * r - ((1 / 2 + ε / 2) * t) * (r - r⁻¹) :=
        sub_le_sub_left (mul_le_mul_of_nonneg_right hgt hgap) _
      _ = t * d := by
        have hrr : r * r⁻¹ = 1 := mul_inv_cancel₀ hr0.ne'
        rw [show 1 / 2 + ε / 2 = r / 2 by dsimp [r]; ring]
        calc
          _ = t * (r - (r ^ 2 - r * r⁻¹) / 2) := by ring
          _ = _ := by rw [hrr]; dsimp [r, d]; ring
  have hbuild : ∀ l ≤ k, ∃ S : Finset κ, S.card = l ∧
      V S ≤ (Fintype.card ι : ℝ) * d ^ l := by
    intro l
    induction l with
    | zero => intro _; exact ⟨∅, by simp, by simp [V, P]⟩
    | succ l ih =>
      intro hl
      obtain ⟨S, hS, hV⟩ := ih (by omega)
      have hSk : (S.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show S.card ≤ k by omega)
      have hcap := hSk.trans hk
      let T : Finset κ := univ \ S
      have hm' : (0 : ℝ) < Fintype.card κ := by exact_mod_cast hm
      have hn : (ε * (Fintype.card κ : ℝ)) / 2 < (Fintype.card κ : ℝ) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hε') hm'.le]
      have hT : T.Nonempty := by
        apply sdiff_nonempty_of_card_lt_card
        simp only [card_univ]
        exact_mod_cast hcap.trans_lt hn
      have hsum : ∑ j ∈ T, V (insert j S) ≤ ∑ _j ∈ T, d * V S := by
        have hmul : ∑ j ∈ T, V (insert j S) =
            ∑ j ∈ T, ∑ i, P i S * w i j := by
          apply sum_congr rfl
          intro j hj
          have hjs := (mem_sdiff.mp hj).2
          apply sum_congr rfl
          intro i _
          simp [P, prod_insert hjs, mul_comm]
        rw [hmul, sum_comm, sum_const, nsmul_eq_mul]
        simp_rw [← mul_sum]
        calc
          _ ≤ ∑ i, P i S * ((T.card : ℝ) * d) :=
            sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (havg S hcap i) (hP i S))
          _ = _ := by
            rw [show (∑ i, P i S * ((T.card : ℝ) * d)) = V S * ((T.card : ℝ) * d) by
              exact (sum_mul _ _ _).symm]
            ring
      obtain ⟨j, hj, hjV⟩ := exists_le_of_sum_le hT hsum
      refine ⟨insert j S, by rw [card_insert_of_notMem (mem_sdiff.mp hj).2, hS], ?_⟩
      calc
        _ ≤ d * V S := hjV
        _ ≤ d * ((Fintype.card ι : ℝ) * d ^ l) := mul_le_mul_of_nonneg_left hV hd
        _ = _ := by rw [pow_succ]; ring
  obtain ⟨S, hS, hV⟩ := hbuild k le_rfl
  refine ⟨S, hS, fun i => ?_⟩
  by_contra! hfail
  let p : κ → Prop := fun j => A i j = true
  let a := (S.filter p).card
  let b := (S.filter (fun j => ¬p j)).card
  have hab : a + b = S.card := S.card_filter_add_card_filter_not p
  have hab' : a ≤ b := by change 2 * a ≤ S.card at hfail; omega
  have hrow : 1 ≤ P i S := by
    change 1 ≤ ∏ j ∈ S, (if p j then r⁻¹ else r)
    rw [prod_ite, prod_const, prod_const]
    change 1 ≤ r⁻¹ ^ a * r ^ b
    rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (pow_pos hr0 _), one_mul]
    exact pow_le_pow_right₀ hr hab'
  have hrow' : P i S ≤ V S := single_le_sum (fun j _ => hP j S) (mem_univ i)
  exact (not_lt_of_ge (hrow.trans hrow')) (hV.trans_lt hsmall)

private theorem eventually_pow_lt_exponential {α : ℝ} (hα : 0 < α) (p K : ℝ) :
    ∀ᶠ n : ℕ in atTop, K * (n : ℝ) ^ p < (2 : ℝ) ^ ((n : ℝ) ^ α) := by
  have ht := (tendsto_exp_mul_div_rpow_atTop (p / α) (Real.log 2)
    (Real.log_pos (by norm_num))).comp
      ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop)
  filter_upwards [ht.eventually_gt_atTop K, eventually_ge_atTop (1 : ℕ)] with n hn hn1
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  change K < Real.exp (Real.log 2 * (n : ℝ) ^ α) /
    (((n : ℝ) ^ α) ^ (p / α)) at hn
  rw [← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.rpow_mul hn0.le,
    show α * (p / α) = p by field_simp [hα.ne']] at hn
  exact (lt_div_iff₀ (Real.rpow_pos_of_pos hn0 _)).mp hn

private theorem eventually_pow_le_columns {α : ℝ} (hα : 0 < α) (p K : ℝ) :
    ∀ᶠ n : ℕ in atTop, K * (n : ℝ) ^ p ≤ columns n α := by
  filter_upwards [eventually_pow_lt_exponential hα p (2 * K)] with n hn
  have ht : (2 : ℝ) ^ ((n : ℝ) ^ α) < 2 * (columns n α : ℝ) := by
    calc
      _ < (2 : ℝ) ^ ((⌊(n : ℝ) ^ α⌋₊ : ℝ) + 1) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (Nat.lt_floor_add_one _)
      _ = _ := by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one, Real.rpow_natCast]
        simp [columns, mul_comm]
  linarith

private theorem polynomial_upper {α : ℝ} (hα : 0 < α) (β : ℕ → ℝ)
    (hβ : ∀ n : ℕ, 1 ≤ n → 1 / 2 + 1 / (4 * ((n : ℝ) + 1)) ≤ β n) :
    boundedByPower (fun n => worst n α (β n)) 3 := by
  have he : ∀ᶠ n : ℕ in atTop, 256 * ((n : ℝ) + 1) ^ (4 : ℕ) ≤ columns n α := by
    filter_upwards [eventually_pow_le_columns hα 4 4096, eventually_ge_atTop (1 : ℕ)] with n hn hn1
    have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn1
    refine le_trans ?_ hn
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc
      _ ≤ 256 * (2 * (n : ℝ)) ^ (4 : ℕ) := by gcongr; linarith
      _ = _ := by ring
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  refine ⟨256, by norm_num, max N 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn1
  have hcol := hN n ((le_max_left _ _).trans hn)
  let ε : ℝ := 1 / (4 * ((n : ℝ) + 1))
  let k : ℕ := 32 * (n + 1) ^ 3
  have he0 : 0 < ε := by dsimp [ε]; positivity
  have he1 : ε ≤ 1 / 4 := by
    dsimp [ε]
    gcongr
    linarith
  have hk : (k : ℝ) ≤ ε * (columns n α : ℝ) / 2 := by
    calc
      _ = ε * (256 * ((n : ℝ) + 1) ^ (4 : ℕ)) / 2 := by
        dsimp [k, ε]
        push_cast
        field_simp
        ring
      _ ≤ _ := by gcongr
  have hsmall : (2 : ℝ) ^ n * (1 - ε ^ 2 / 2) ^ k < 1 := by
    have hbase : 0 ≤ 1 - ε ^ 2 / 2 := by
      nlinarith [mul_nonneg he0.le (sub_nonneg.mpr he1)]
    have htwo : (2 : ℝ) ≤ Real.exp 1 := by
      have h := Real.add_one_le_exp (1 : ℝ)
      norm_num at h
      exact h
    have hexponent : (k : ℝ) * (-(ε ^ 2 / 2)) = -((n : ℝ) + 1) := by
      dsimp [k, ε]
      push_cast
      field_simp
      ring
    calc
      _ ≤ (Real.exp 1) ^ n * (Real.exp (-(ε ^ 2 / 2))) ^ k := by
        have hbound := Real.add_one_le_exp (-(ε ^ 2 / 2))
        gcongr
        linarith
      _ = Real.exp (-1) := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, hexponent]
        congr 1
        ring
      _ < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)
  have hw : worst n α (β n) ≤ k := by
    apply worst_le
    intro A hA
    have hA' (i : Fin (2 ^ n)) :
        (1 / 2 + ε) * (Fintype.card (Fin (columns n α)) : ℝ) ≤
          ((univ.filter (fun j => A i j = true)).card : ℝ) := by
      rw [Fintype.card_fin]
      exact (mul_le_mul_of_nonneg_right (hβ n hn1) (by positivity)).trans (hA i).le
    obtain ⟨S, hS, hmaj⟩ := select_by_potential A ε he0 he1 k
      (by rw [Fintype.card_fin]; unfold columns; positivity)
      (by simpa only [Fintype.card_fin] using hk)
      hA' (by simpa using hsmall)
    exact ⟨S, hS.le, hmaj⟩
  calc
    _ ≤ (k : ℝ) := by exact_mod_cast hw
    _ = 32 * ((n : ℝ) + 1) ^ (3 : ℕ) := by simp [k]
    _ ≤ 32 * (2 * (n : ℝ)) ^ (3 : ℕ) := by gcongr; linarith
    _ = 256 * (n : ℝ) ^ (3 : ℝ) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring

private theorem nat_le_rpow {ζ : ℝ} (hζ : 1 ≤ ζ) (n : ℕ) :
    (n : ℝ) ≤ (n : ℝ) ^ ζ := by
  by_cases hn : n = 0
  · subst n
    rw [Nat.cast_zero]
    exact Real.rpow_nonneg le_rfl _
  · have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn' hζ

private theorem two_pow_rows {ζ : ℝ} (hζ : 1 ≤ ζ) :
    admissible (fun x : ℝ => (2 : ℝ) ^ x) ζ := by
  refine ⟨fun a b hab => Real.rpow_le_rpow_of_exponent_le (by norm_num) hab,
    fun n => Real.rpow_le_rpow_of_exponent_le (by norm_num) (nat_le_rpow hζ n),
    1, fun n hn => ?_⟩
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hn'

private theorem linear_admissible {ζ : ℝ} (hζ : 1 ≤ ζ) :
    admissible (fun x : ℝ => x + 1) ζ := by
  have hpow (n : ℕ) : n + 1 ≤ 2 ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; omega
  refine ⟨fun a b hab => add_le_add_left hab 1, fun n => ?_, 1, fun n hn => ?_⟩
  · calc
      (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by exact_mod_cast hpow n
      _ = (2 : ℝ) ^ (n : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (nat_le_rpow hζ n)
  · have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp
    linarith

private theorem card_block_row {L Q : ℕ} (a : Fin L) (b : Bool) :
    ((univ : Finset (Fin L × Bool × Fin Q)).filter
      (fun j => j.1 = a ∨ j.2.1 = b)).card = (L + 1) * Q := by
  classical
  let U := (univ : Finset (Fin L)) ×ˢ (({b} : Finset Bool) ×ˢ (univ : Finset (Fin Q)))
  let V := ({a} : Finset (Fin L)) ×ˢ (({!b} : Finset Bool) ×ˢ (univ : Finset (Fin Q)))
  have heq : (univ.filter (fun j : Fin L × Bool × Fin Q => j.1 = a ∨ j.2.1 = b)) =
      U ∪ V := by
    ext j
    rcases j with ⟨j, c, q⟩
    cases b <;> cases c <;> simp [U, V] <;> exact eq_comm
  have hdis : Disjoint U V := by
    rw [disjoint_left]
    intro j hU hV
    rcases j with ⟨j, c, q⟩
    cases b <;> cases c <;> simp_all [U, V]
  rw [heq, card_union_of_disjoint hdis]
  simp [U, V, card_product, Nat.add_mul]

/-- Opposite rows agree on one block. Their strict majorities force that block
to meet the selected columns. -/
private theorem exponential_lower {α : ℝ} (hα : 1 ≤ α) {n : ℕ} (hn : 2 ≤ n) :
    2 ^ (n - 2) ≤ variableWorst α (fun x : ℝ => (2 : ℝ) ^ x) n := by
  classical
  let f := ⌊(n : ℝ) ^ α⌋₊
  let L : ℕ := 2 ^ (n - 2)
  let Q : ℕ := 2 ^ (f - (n - 1))
  have hnf : n ≤ f := Nat.le_floor (nat_le_rpow hα n)
  have hr : 2 ^ n = L * (2 * 2) := by
    change (2 : ℕ) ^ n = 2 ^ (n - 2) * 2 ^ (2 : ℕ)
    rw [← pow_add, Nat.sub_add_cancel hn]
  have hm : columns n α = L * (2 * Q) := by
    change 2 ^ f = L * (2 * Q)
    calc
      _ = 2 ^ ((n - 2) + (1 + (f - (n - 1)))) := by congr 1; omega
      _ = _ := by simp only [pow_add, pow_one, L, Q]
  let er : Fin (2 ^ n) ≃ Fin L × Bool × Bool := Fintype.equivOfCardEq (by simpa using hr)
  let ec : Fin (columns n α) ≃ Fin L × Bool × Fin Q :=
    Fintype.equivOfCardEq (by simpa using hm)
  let A : Fin (2 ^ n) → Fin (columns n α) → Bool := fun i j =>
    decide ((ec j).1 = (er i).1 ∨ (ec j).2.1 = (er i).2.1)
  have hAcard (i : Fin (2 ^ n)) :
      (univ.filter (fun j => A i j = true)).card = (L + 1) * Q := by
    have hmap : (univ.filter (fun j => A i j = true)).map ec.toEmbedding =
        univ.filter (fun j : Fin L × Bool × Fin Q =>
          j.1 = (er i).1 ∨ j.2.1 = (er i).2.1) := by
      rw [← map_univ_equiv ec, filter_map]
      congr 1
      apply filter_congr
      intro j _
      simp [A]
    calc
      _ = ((univ.filter (fun j => A i j = true)).map ec.toEmbedding).card := by simp
      _ = (L + 1) * Q := by rw [hmap, card_block_row]
  have hL : (0 : ℝ) < (L : ℝ) := by dsimp [L]; positivity
  have hQ : (0 : ℝ) < (Q : ℝ) := by dsimp [Q]; positivity
  have hr' : (2 : ℝ) ^ n = 4 * (L : ℝ) := by
    exact_mod_cast (show (2 : ℕ) ^ n = 4 * L by omega)
  have hm' : (columns n α : ℝ) = (L : ℝ) * (2 * (Q : ℝ)) := by exact_mod_cast hm
  let β : ℝ := 1 / 2 + 1 / ((2 : ℝ) ^ (n : ℝ))
  have hβ : 1 / 2 ≤ β := by
    exact le_add_of_nonneg_right (by positivity)
  have hA (i : Fin (2 ^ n)) :
      β * (columns n α : ℝ) < ((univ.filter (fun j => A i j = true)).card : ℝ) := by
    rw [hAcard, hm']
    dsimp [β]
    rw [Real.rpow_natCast, hr']
    push_cast
    calc
      _ = (L : ℝ) * (Q : ℝ) + (Q : ℝ) / 2 := by field_simp [hL.ne']; ring
      _ < _ := by linarith
  obtain ⟨S, hS, hmaj⟩ := feasible_worst hβ A hA
  have hfull : S.image (fun j => (ec j).1) = univ := by
    apply eq_univ_of_forall
    intro a
    let i₀ := er.symm (a, false, false)
    let i₁ := er.symm (a, true, false)
    let p₀ := fun j => A i₀ j = true
    let p₁ := fun j => A i₁ j = true
    have h₀ : S.card < 2 * (S.filter p₀).card := hmaj i₀
    have h₁ : S.card < 2 * (S.filter p₁).card := hmaj i₁
    obtain ⟨j, hj⟩ := inter_nonempty_of_card_lt_card_add_card
      (filter_subset p₀ S) (filter_subset p₁ S) (by omega)
    obtain ⟨hj₀, hj₁⟩ := mem_inter.mp hj
    refine mem_image.mpr ⟨j, (mem_filter.mp hj₀).1, ?_⟩
    have hfalse : (ec j).1 = a ∨ (ec j).2.1 = false := by
      simpa [p₀, A, i₀] using (mem_filter.mp hj₀).2
    have htrue : (ec j).1 = a ∨ (ec j).2.1 = true := by
      simpa [p₁, A, i₁] using (mem_filter.mp hj₁).2
    cases h : (ec j).2.1 <;> simp_all
  have hcard : L ≤ S.card := by
    simpa only [hfull, card_univ, Fintype.card_fin] using
      (card_image_le (s := S) (f := fun j => (ec j).1))
  exact hcard.trans hS

private theorem fast_not_bounded {α : ℝ} (hα : 1 ≤ α) (p : ℝ) :
    ¬ boundedByPower (variableWorst α (fun x : ℝ => (2 : ℝ) ^ x)) p := by
  intro ⟨K, _, N, hN⟩
  have he : ∀ᶠ n : ℕ in atTop,
      K * (n : ℝ) ^ p < (variableWorst α (fun x : ℝ => (2 : ℝ) ^ x) n : ℝ) := by
    filter_upwards [eventually_pow_lt_exponential (α := 1) zero_lt_one p (4 * K),
      eventually_ge_atTop (2 : ℕ)] with n hn hn2
    rw [Real.rpow_one, Real.rpow_natCast] at hn
    have hexp : (2 : ℝ) ^ n = 4 * (2 : ℝ) ^ (n - 2) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn2]
      rw [pow_add]
      norm_num
      ring
    rw [hexp] at hn
    have hl : (2 : ℝ) ^ (n - 2) ≤
        (variableWorst α (fun x : ℝ => (2 : ℝ) ^ x) n : ℝ) := by
      exact_mod_cast exponential_lower hα hn2
    linarith
  obtain ⟨n, hnN, hn⟩ := ((eventually_ge_atTop N).and he).exists
  exact (not_lt_of_ge (hN n hnN)) hn

private theorem fixed_upper {α : ℝ} (hα : 0 < α) :
    boundedByPower (fun n => worst n α (3 / 4)) 3 := by
  apply polynomial_upper hα
  intro n _
  have hn : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have h : 1 / (4 * ((n : ℝ) + 1)) ≤ 1 / 4 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  linarith

private theorem linear_upper {α : ℝ} (hα : 0 < α) :
    boundedByPower (variableWorst α (fun x : ℝ => x + 1)) 3 := by
  unfold variableWorst
  apply polynomial_upper hα
  intro n _
  have hn : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have h : 1 / (4 * ((n : ℝ) + 1)) ≤ 1 / ((n : ℝ) + 1) := by
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  linarith

private theorem not_dominates_of_bounded {F : ℕ → ℕ} {p : ℝ} (h : boundedByPower F p) :
    ¬ dominatesPower F p := by
  obtain ⟨K, hK, N, hN⟩ := h
  intro h'
  obtain ⟨M, hM⟩ := h' K hK
  exact (not_lt_of_ge (hN (max N M) (le_max_left _ _))) (hM (max N M) (le_max_right _ _))

end RowMajorities

open OMA.S_mo_234032 RowMajorities Filter in
theorem OMA.solution : type_of% @OMA.S_mo_234032.main := by
  refine ⟨?_, ?_⟩
  · intro α hα
    refine ⟨3 / α, by positivity, ?_⟩
    rw [show α * (3 / α) = 3 by field_simp [hα.ne']]
    exact fixed_upper hα
  · intro α ζ hζ hζα
    have hα : 1 ≤ α := hζ.trans hζα
    have hα0 : 0 < α := by linarith
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨γ, _, hγ⟩
      exact fast_not_bounded hα (α * γ) (hγ _ (two_pow_rows hζ))
    · intro h
      obtain ⟨γ, _, hγ⟩ := h _ (two_pow_rows hζ)
      exact fast_not_bounded hα (α * γ) hγ
    · intro h
      have ht : Tendsto (fun x : ℝ => x + 1) atTop atTop :=
        tendsto_atTop_add_const_right _ 1 tendsto_id
      have hp := h _ (linear_admissible hζ) ht (3 / α) (by positivity)
      rw [show α * (3 / α) = 3 by field_simp [hα0.ne']] at hp
      exact not_dominates_of_bounded (linear_upper hα0) hp
