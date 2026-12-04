import OMAStatements.S_oeis_a280417

open OMA.S_oeis_a280417
open Filter BigOperators

namespace A280417

abbrev Words (n : ℕ) := {w : Fin n → Bool // ∃ start : ℕ, block n start = w}

def word (n s : ℕ) : Words n := ⟨block n s, ⟨s, rfl⟩⟩

lemma zero_complexity : complexity 0 = 1 := by
  change Nat.card (Words 0) = 1
  let : Unique (Words 0) :=
    ⟨⟨word 0 0⟩, fun w => Subtype.ext (funext fun i => Fin.elim0 i)⟩
  exact Nat.card_unique

def starts : Fin 9 → ℕ := ![0, 1, 2, 3, 5, 6, 7, 8, 23]

lemma starts_injective : ∀ i j : Fin 9, block 4 (starts i) = block 4 (starts j) → i = j := by
  decide

lemma even_false (s : ℕ) (i : Fin 4) (hs : 2 ≤ s)
    (hi : 2 ∣ s + 1 + i.val) : block 4 s i = false := by
  apply decide_eq_false
  intro hp
  rcases hp.eq_one_or_self_of_dvd 2 hi with h | h <;> omega

lemma word_four (s : ℕ) : ∃ i : Fin 9, block 4 s = block 4 (starts i) := by
  by_cases hs : s < 2
  · interval_cases s
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  · by_cases hp : s % 2 = 0
    · have h1 : block 4 s 1 = false := even_false _ _ (by omega) (by change 2 ∣ s + 1 + 1; omega)
      have h3 : block 4 s 3 = false := even_false _ _ (by omega) (by change 2 ∣ s + 1 + 3; omega)
      cases h0 : block 4 s 0 <;> cases h2 : block 4 s 2
      · refine ⟨8, ?_⟩
        funext i
        fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3
      · refine ⟨7, ?_⟩
        funext i
        fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3
      · refine ⟨5, ?_⟩
        funext i
        fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3
      · refine ⟨2, ?_⟩
        funext i
        fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3
    · have h0 : block 4 s 0 = false := even_false _ _ (by omega) (by change 2 ∣ s + 1 + 0; omega)
      have h2 : block 4 s 2 = false := even_false _ _ (by omega) (by change 2 ∣ s + 1 + 2; omega)
      cases h1 : block 4 s 1 <;> cases h3 : block 4 s 3
      · refine ⟨8, ?_⟩
        funext i
        fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3
      · refine ⟨6, ?_⟩
        funext i
        fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3
      · refine ⟨4, ?_⟩
        funext i
        fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3
      · refine ⟨3, ?_⟩
        funext i
        fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3

lemma four_complexity : complexity 4 = 9 := by
  let f : Fin 9 → Words 4 := fun i => word 4 (starts i)
  have hi : Function.Injective f := fun i j h => starts_injective i j (congrArg Subtype.val h)
  have hs : Function.Surjective f := by
    rintro ⟨w, s, rfl⟩
    obtain ⟨i, hi⟩ := word_four s
    exact ⟨i, Subtype.ext hi.symm⟩
  simpa [complexity, Words] using (Nat.card_congr (Equiv.ofBijective f ⟨hi, hs⟩)).symm

lemma lower (n : ℕ) : n + 1 ≤ complexity n := by
  let A := (n + 1).factorial + 2
  have he : ∃ p, A ≤ p ∧ Nat.Prime p := Nat.exists_infinite_primes A
  classical
  let p := Nat.find he
  have hp : A ≤ p ∧ Nat.Prime p := Nat.find_spec he
  have hmin (k : ℕ) (hk : A ≤ k) (hlt : k < p) : ¬ Nat.Prime k := by
    intro hprime
    exact (Nat.not_le_of_lt hlt) (Nat.find_min' he ⟨hk, hprime⟩)
  have hgap : A + n ≤ p := by
    by_contra! h
    let d := p - A + 2
    have hd : d ∣ (n + 1).factorial := Nat.dvd_factorial (by dsimp [d]; omega) (by dsimp [d]; omega)
    have hpd : d ∣ p := by
      have hh : p = (n + 1).factorial + d := by dsimp [A, d] at *; omega
      exact hh ▸ dvd_add hd (dvd_refl d)
    rcases hp.2.eq_one_or_self_of_dvd d hpd with h' | h'
    · dsimp [d] at h'
      omega
    · have hf := Nat.factorial_pos (n + 1)
      dsimp [A, d] at *
      omega
  let f : Fin (n + 1) → Words n := fun i => word n (p - i.val - 1)
  have hf (i j : Fin (n + 1)) (hij : i.val < j.val) (h : f i = f j) : False := by
    let k : Fin n := ⟨i.val, by have := j.isLt; omega⟩
    have hb := congrArg (fun w : Words n => w.val k) h
    change decide (Nat.Prime (p - i.val - 1 + 1 + k.val)) =
      decide (Nat.Prime (p - j.val - 1 + 1 + k.val)) at hb
    have hpi : p - i.val - 1 + 1 + k.val = p := by
      have := i.isLt
      dsimp [A, k] at *
      omega
    have hpj : ¬ Nat.Prime (p - j.val - 1 + 1 + k.val) := by
      apply hmin <;> have := j.isLt <;> dsimp [A, k] at * <;> omega
    simp [hpi, hp.2, hpj] at hb
  have hinj : Function.Injective f := by
    intro i j h
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · exact (hf i j hlt h).elim
    · exact heq
    · exact (hf j i hgt h.symm).elim
  change n + 1 ≤ Nat.card (Words n)
  simpa using Nat.card_le_card_of_injective f hinj

lemma prod_primes_pos (s : Finset Nat.Primes) : 0 < ∏ p ∈ s, p.val := by
  exact Finset.prod_pos fun p _ => p.property.pos

lemma totient_product (s : Finset Nat.Primes) :
    ((∏ p ∈ s, p.val).totient : ℝ) / (∏ p ∈ s, p.val : ℕ) =
      ∏ p ∈ s, (1 - 1 / (p.val : ℝ)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hc : p.val.Coprime (∏ q ∈ s, q.val) := by
      apply Nat.Coprime.prod_right
      intro q hq
      apply p.property.coprime_iff_not_dvd.mpr
      intro hd
      rcases q.property.eq_one_or_self_of_dvd p.val hd with h | h
      · exact p.property.ne_one h
      · exact hp (Subtype.ext h ▸ hq)
    rw [Finset.prod_insert hp, Finset.prod_insert hp, Nat.totient_mul hc, Nat.cast_mul,
      Nat.cast_mul, mul_div_mul_comm, ih, Nat.totient_prime p.property,
      Nat.cast_sub p.property.one_le, Nat.cast_one, sub_div, div_self (by exact_mod_cast p.property.ne_zero)]

lemma sparse_modulus (δ : ℝ) (hδ : 0 < δ) :
    ∃ M : ℕ, 0 < M ∧ (M.totient : ℝ) / M < δ := by
  classical
  by_contra! h
  apply Nat.Primes.not_summable_one_div
  refine summable_of_sum_le (fun p => by positivity) (c := -Real.log δ) ?_
  intro s
  have hpos (p : Nat.Primes) : 0 < 1 - 1 / (p.val : ℝ) := by
    have hp : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
    rw [sub_pos, div_lt_iff₀ (by positivity)]
    simpa using hp
  have hprod := h _ (prod_primes_pos s)
  rw [totient_product] at hprod
  have hlog := Real.log_le_log hδ hprod
  rw [Real.log_prod (fun p _ => (hpos p).ne')] at hlog
  have hs : (∑ p ∈ s, Real.log (1 - 1 / (p.val : ℝ))) ≤
      ∑ p ∈ s, -(1 / (p.val : ℝ)) := by
    exact Finset.sum_le_sum fun p _ => by
      have hh := Real.log_le_sub_one_of_pos (hpos p)
      linarith
  rw [Finset.sum_neg_distrib] at hs
  linarith

abbrev Residues (M : ℕ) := {r : Fin M // M.Coprime r.val}

lemma card_residues (M : ℕ) : Nat.card (Residues M) = M.totient := by
  rw [Nat.totient_eq_card_lt_and_coprime]
  exact Nat.card_congr
    { toFun := fun r => ⟨r.val.val, r.val.isLt, r.property⟩
      invFun := fun r => ⟨⟨r.val, r.property.1⟩, r.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

lemma coprime_of_true {M n s : ℕ} (hM : 0 < M) (hs : M ≤ s) (i : Fin n)
    (h : block n s i = true) : M.Coprime (((s + 1) % M + i.val) % M) := by
  have hp : Nat.Prime (s + 1 + i.val) := of_decide_eq_true h
  have hco : (s + 1 + i.val).Coprime M := hp.coprime_iff_not_dvd.mpr fun hd =>
    (not_lt_of_ge (Nat.le_of_dvd hM hd)) (by omega)
  have he : ((s + 1) % M + i.val) % M = (s + 1 + i.val) % M := by
    conv_rhs => rw [Nat.add_mod]
    exact (Nat.add_mod_mod _ _ _).symm
  rw [he]
  change M.gcd ((s + 1 + i.val) % M) = 1
  rw [Nat.gcd_comm M, ← Nat.gcd_rec, Nat.gcd_comm M]
  exact hco

def storedBits {M n : ℕ} (a : ℕ) (w : Fin n → Bool)
    (x : Fin (n / M + 2) × Residues M) : Bool :=
  if h : x.1.val * M + x.2.val.val - a < n then
    w ⟨x.1.val * M + x.2.val.val - a, h⟩
  else false

lemma recover {M n : ℕ} (hM : 0 < M) {a : ℕ} (ha : a < M)
    (i : Fin n) (hr : M.Coprime ((a + i.val) % M)) :
    ∃ x : Fin (n / M + 2) × Residues M, ∀ v : Fin n → Bool, storedBits a v x = v i := by
  have hq : (a + i.val) / M < n / M + 2 := by
    rw [Nat.div_lt_iff_lt_mul hM, Nat.add_mul]
    have hn := Nat.mod_add_div n M
    have hm := Nat.mod_lt n hM
    have hi := i.isLt
    rw [Nat.mul_comm M] at hn
    omega
  let x : Fin (n / M + 2) × Residues M :=
    (⟨(a + i.val) / M, hq⟩, ⟨⟨(a + i.val) % M, Nat.mod_lt _ hM⟩, hr⟩)
  refine ⟨x, fun v => ?_⟩
  have he : x.1.val * M + x.2.val.val - a = i.val := by
    dsimp [x]
    have hh := Nat.mod_add_div (a + i.val) M
    rw [Nat.mul_comm M] at hh
    omega
  unfold storedBits
  split
  · congr 1
    exact Fin.ext he
  · exact (‹¬ _› (he ▸ i.isLt)).elim

lemma count_bound (n M : ℕ) (hM : 0 < M) :
    complexity n ≤ M + M * 2 ^ ((n / M + 2) * M.totient) := by
  classical
  let s (w : Words n) := Classical.choose w.property
  have hs (w : Words n) : block n (s w) = w.val := Classical.choose_spec w.property
  let a (w : Words n) := (s w + 1) % M
  have ha (w : Words n) : a w < M := Nat.mod_lt _ hM
  let f (w : Words n) : Fin M ⊕ (Fin M × (Fin (n / M + 2) × Residues M → Bool)) :=
    if h : s w < M then Sum.inl ⟨s w, h⟩
    else Sum.inr (⟨a w, ha w⟩, storedBits (a w) w.val)
  have hf : Function.Injective f := by
    intro u v h
    apply Subtype.ext
    by_cases hu : s u < M <;> by_cases hv : s v < M
    · simp only [f, dif_pos hu, dif_pos hv] at h
      have hh := congrArg Fin.val (Sum.inl.inj h)
      exact (hs u).symm.trans ((congrArg (block n) hh).trans (hs v))
    · simp [f, hu, hv] at h
    · simp [f, hu, hv] at h
    · simp only [f, dif_neg hu, dif_neg hv] at h
      have hh := Sum.inr.inj h
      have hphase : a u = a v := congrArg (fun x => x.1.val) hh
      have hbits : storedBits (M := M) (a u) u.val = storedBits (a u) v.val := by
        have hb : storedBits (M := M) (a u) u.val = storedBits (a v) v.val :=
          congrArg Prod.snd hh
        rwa [← hphase] at hb
      funext i
      by_cases hr : M.Coprime ((a u + i.val) % M)
      · obtain ⟨x, hx⟩ := recover hM (ha u) i hr
        simpa only [hx] using congrFun hbits x
      · have hz (w : Words n) (hw : M ≤ s w) (haw : a w = a u) : w.val i = false := by
          cases hwi : w.val i with
          | false => rfl
          | true =>
            have hp := coprime_of_true hM hw i ((congrFun (hs w) i).trans hwi)
            change M.Coprime ((a w + i.val) % M) at hp
            rw [haw] at hp
            exact (hr hp).elim
        exact (hz u (by omega) rfl).trans (hz v (by omega) hphase.symm).symm
  change Nat.card (Words n) ≤ _
  have hbool : Nat.card Bool = 2 := by simp
  simpa only [Nat.card_sum, Nat.card_prod, Nat.card_fun, Nat.card_fin, card_residues, hbool]
    using Nat.card_le_card_of_injective f hf

lemma entropy : Tendsto (fun n : ℕ => Real.log (complexity n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM, hdensity⟩ := sparse_modulus (ε / 2) (by positivity)
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  let C := Real.log (2 * (M : ℝ)) + 2 * (M.totient : ℝ)
  obtain ⟨N, hN⟩ := exists_nat_gt (C / (ε / 2))
  refine ⟨N + 1, fun n hn => ?_⟩
  have hnpos : (0 : ℝ) < n := by
    exact_mod_cast (show 0 < n by omega)
  have hnN : (N : ℝ) ≤ n := by
    exact_mod_cast (show N ≤ n by omega)
  have hC : C < (n : ℝ) * (ε / 2) :=
    (div_lt_iff₀ (by positivity : 0 < ε / 2)).mp (hN.trans_le hnN)
  have hc : (1 : ℝ) ≤ complexity n := by
    exact_mod_cast (show 1 ≤ complexity n from (by omega : 1 ≤ n + 1).trans (lower n))
  let k := (n / M + 2) * M.totient
  have hbound : complexity n ≤ (2 * M) * 2 ^ k := by
    have hk : 1 ≤ (2 : ℕ) ^ k := Nat.succ_le_of_lt (by positivity)
    have hh : M ≤ M * 2 ^ k := by simpa using Nat.mul_le_mul_left M hk
    calc
      complexity n ≤ M + M * 2 ^ k := count_bound n M hM
      _ ≤ M * 2 ^ k + M * 2 ^ k := Nat.add_le_add_right hh _
      _ = (2 * M) * 2 ^ k := by ring
  have hbound' : (complexity n : ℝ) ≤ (2 * (M : ℝ)) * (2 : ℝ) ^ k := by
    exact_mod_cast hbound
  have hdiv : ((n / M : ℕ) : ℝ) ≤ (n : ℝ) / M := by
    apply (le_div_iff₀ hm).mpr
    exact_mod_cast Nat.div_mul_le_self n M
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h ⊢
    exact h
  have hlog : Real.log (complexity n : ℝ) ≤ C + (n : ℝ) * ((M.totient : ℝ) / M) := by
    calc
      Real.log (complexity n : ℝ) ≤ Real.log ((2 * (M : ℝ)) * (2 : ℝ) ^ k) :=
        Real.log_le_log (by linarith) hbound'
      _ = Real.log (2 * (M : ℝ)) + (k : ℝ) * Real.log 2 := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      _ ≤ Real.log (2 * (M : ℝ)) + (k : ℝ) :=
        add_le_add_right (mul_le_of_le_one_right (Nat.cast_nonneg k) hlog2) _
      _ ≤ C + (n : ℝ) * ((M.totient : ℝ) / M) := by
        dsimp only [k, C]
        push_cast
        calc
          _ ≤ Real.log (2 * (M : ℝ)) + ((n : ℝ) / M + 2) * (M.totient : ℝ) :=
            add_le_add_right (mul_le_mul_of_nonneg_right (add_le_add_left hdiv 2)
              (Nat.cast_nonneg _)) _
          _ = _ := by ring
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Real.log_nonneg hc) hnpos.le)]
  apply (div_lt_iff₀ hnpos).mpr
  have hsmall := mul_lt_mul_of_pos_left hdensity hnpos
  linarith

end A280417

theorem OMA.solution : type_of% @OMA.S_oeis_a280417.main := by
  exact ⟨A280417.zero_complexity, A280417.four_complexity, A280417.lower, A280417.entropy⟩
