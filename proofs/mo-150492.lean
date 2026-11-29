import OMAStatements.S_mo_150492
import Mathlib


namespace OMA.P150492

open MvPowerSeries Finset

noncomputable section

open scoped Classical

/-- The geometric series of the monomial with exponent `e`. -/
noncomputable def geo (e : Fin 2 →₀ ℕ) : MvPowerSeries (Fin 2) ℚ :=
  fun d => if ∃ c : ℕ, c • e = d then 1 else 0

lemma coeff_geo (e d : Fin 2 →₀ ℕ) :
    coeff d (geo e) = if ∃ c : ℕ, c • e = d then 1 else 0 := rfl

lemma geo_eq (e : Fin 2 →₀ ℕ) (he : e ≠ 0) :
    (1 - monomial e (1 : ℚ))⁻¹ = geo e := by
  symm
  rw [MvPowerSeries.eq_inv_iff_mul_eq_one]
  · ext d
    rw [mul_sub, mul_one, map_sub, mul_comm, coeff_monomial_mul, coeff_geo, coeff_geo, coeff_one]
    by_cases hd : d = 0
    · subst hd
      have h1 : ¬ e ≤ 0 := fun h => he (le_antisymm h (zero_le))
      have h2 : ∃ c : ℕ, c • e = 0 := ⟨0, zero_smul _ _⟩
      simp [h1, h2]
    · rw [if_neg hd]
      by_cases h : ∃ c : ℕ, c • e = d
      · obtain ⟨c, rfl⟩ := h
        obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := by
          rcases c with _ | c'
          · simp at hd
          · exact ⟨c', rfl⟩
        have hle : e ≤ (c' + 1) • e := by
          rw [succ_nsmul]; exact le_add_self
        have h3 : ∃ c'' : ℕ, c'' • e = (c' + 1) • e - e :=
          ⟨c', by rw [succ_nsmul, add_tsub_cancel_right]⟩
        simp [hle, h3]
      · rw [if_neg h]
        split_ifs with h1 h2
        · exfalso
          obtain ⟨c, hc⟩ := h2
          apply h
          refine ⟨c + 1, ?_⟩
          rw [succ_nsmul, hc, tsub_add_cancel_of_le h1]
        · simp
        · simp
  · rw [map_sub, map_one, ← coeff_zero_eq_constantCoeff_apply, coeff_monomial, if_neg (Ne.symm he)]
    norm_num

/-- The exponent of `x^(u+v) y^v`, the monomial of the vector `(u, v)`. -/
def ev (w : ℕ × ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 (w.1 + w.2) + Finsupp.single 1 w.2

lemma ev_apply0 (w : ℕ × ℕ) : ev w 0 = w.1 + w.2 := by simp [ev]

lemma ev_apply1 (w : ℕ × ℕ) : ev w 1 = w.2 := by simp [ev]

lemma ev_injective : Function.Injective ev := by
  intro w w' h
  have h0 := congrArg (fun f => f 0) h
  have h1 := congrArg (fun f => f 1) h
  simp only [ev_apply0, ev_apply1] at h0 h1
  ext <;> omega

lemma ev_ne_zero (w : ℕ × ℕ) (hw : w ≠ 0) : ev w ≠ 0 := by
  intro h
  apply hw
  have h0 := congrArg (fun f => f 0) h
  have h1 := congrArg (fun f => f 1) h
  simp only [ev_apply0, ev_apply1, Finsupp.coe_zero, Pi.zero_apply] at h0 h1
  ext <;> simp <;> omega

lemma ev_add (w w' : ℕ × ℕ) : ev (w + w') = ev w + ev w' := by
  ext i
  fin_cases i <;> simp [ev] <;> omega

lemma ev_multiset_sum (V : Multiset (ℕ × ℕ)) : (V.map ev).sum = ev V.sum := by
  induction V using Multiset.induction_on with
  | empty => ext i; fin_cases i <;> simp [ev]
  | cons a V ih => simp [ih, ev_add]

lemma multiset_sum_pair (V : Multiset (ℕ × ℕ)) :
    V.sum = ((V.map Prod.fst).sum, (V.map Prod.snd).sum) := by
  induction V using Multiset.induction_on with
  | empty => rfl
  | cons a V ih => rw [Multiset.sum_cons, ih]; ext <;> simp

/-- The index set: the vectors `(u, v) ≠ 0` with `u + v ≤ t`. -/
def idx (t : ℕ) : Finset (ℕ × ℕ) :=
  (range (t + 1) ×ˢ range (t + 1)).filter (fun w => w ≠ 0 ∧ w.1 + w.2 ≤ t)

lemma mem_idx (t : ℕ) (w : ℕ × ℕ) : w ∈ idx t ↔ w ≠ 0 ∧ w.1 + w.2 ≤ t := by
  simp only [idx, mem_filter, mem_product, mem_range]
  constructor
  · intro h; exact h.2
  · intro h; exact ⟨⟨by omega, by omega⟩, h⟩

lemma genFun_eq (t : ℕ) :
    OMA.S_mo_150492.genFun t = ∏ w ∈ idx t, geo (ev w) := by
  unfold OMA.S_mo_150492.genFun
  refine Eq.trans (Finset.prod_finset_product' ((Icc 1 t ×ˢ range (t + 1)).filter
    (fun p => p.2 ≤ p.1)) (Icc 1 t) (fun i => range (i + 1)) ?_).symm ?_
  · intro x
    simp only [mem_filter, mem_product, mem_Icc, mem_range]
    omega
  · apply Finset.prod_nbij' (fun x => (x.1 - x.2, x.2)) (fun w => (w.1 + w.2, w.2))
    · intro x hx
      simp only [mem_coe, mem_filter, mem_product, mem_Icc, mem_range] at hx
      rw [mem_idx]
      refine ⟨?_, by simp; omega⟩
      intro h
      simp [Prod.ext_iff] at h
      omega
    · intro w hw
      rw [mem_idx] at hw
      have : w.1 + w.2 ≠ 0 := by
        intro h; apply hw.1; ext <;> simp <;> omega
      simp only [mem_coe, mem_filter, mem_product, mem_Icc, mem_range]
      omega
    · intro x hx
      simp only [mem_coe, mem_filter, mem_product, mem_Icc, mem_range] at hx
      ext <;> simp <;> omega
    · intro w hw
      ext <;> simp
    · intro x hx
      simp only [mem_filter, mem_product, mem_Icc, mem_range] at hx
      have hne : ((x.1 - x.2, x.2) : ℕ × ℕ) ≠ 0 := by
        intro h; simp [Prod.ext_iff] at h; omega
      rw [← geo_eq _ (ev_ne_zero _ hne)]
      congr 2
      rw [X_pow_eq, X_pow_eq, monomial_mul_monomial, one_mul]
      simp only [ev]
      rw [Nat.sub_add_cancel hx.2]

lemma coeff_prod_geo (S : Finset (ℕ × ℕ)) (m : Fin 2 →₀ ℕ) :
    coeff m (∏ w ∈ S, geo (ev w)) =
      (((finsuppAntidiag S m).filter (fun l : (ℕ × ℕ) →₀ (Fin 2 →₀ ℕ) => ∀ w ∈ S, ∃ c : ℕ, c • ev w = l w)).card : ℚ) := by
  classical
  rw [coeff_prod]
  simp only [coeff_geo]
  rw [Finset.sum_congr rfl (fun l _ => Finset.prod_boole), Finset.sum_boole]


/-- Multisets of nonzero vectors of `ℕ × ℕ` with sum `v0`. -/
def Parts (v0 : ℕ × ℕ) : Type := {V : Multiset (ℕ × ℕ) // (∀ w ∈ V, w ≠ 0) ∧ V.sum = v0}

lemma le_of_mem_sum {V : Multiset (ℕ × ℕ)} {w : ℕ × ℕ} (hw : w ∈ V) :
    w.1 ≤ V.sum.1 ∧ w.2 ≤ V.sum.2 := by
  rw [multiset_sum_pair]
  exact ⟨Multiset.le_sum_of_mem (Multiset.mem_map_of_mem _ hw),
    Multiset.le_sum_of_mem (Multiset.mem_map_of_mem _ hw)⟩

lemma sum_count_eq {S : Finset (ℕ × ℕ)} {V : Multiset (ℕ × ℕ)} (hV : ∀ w ∈ V, w ∈ S)
    (f : ℕ × ℕ → Fin 2 →₀ ℕ) : ∑ w ∈ S, V.count w • f w = (V.map f).sum := by
  rw [Finset.sum_multiset_map_count]
  symm
  apply Finset.sum_subset
  · intro w hw; exact hV w (Multiset.mem_toFinset.mp hw)
  · intro w _ hw
    rw [Multiset.count_eq_zero.mpr (fun h => hw (Multiset.mem_toFinset.mpr h)), zero_smul]

/-- The finite set counted by the coefficient. -/
def T (S : Finset (ℕ × ℕ)) (m : Fin 2 →₀ ℕ) : Finset ((ℕ × ℕ) →₀ (Fin 2 →₀ ℕ)) :=
  (finsuppAntidiag S m).filter
    (fun l : (ℕ × ℕ) →₀ (Fin 2 →₀ ℕ) => ∀ w ∈ S, ∃ c : ℕ, c • ev w = l w)

lemma mem_idx_of_mem {t : ℕ} {v0 : ℕ × ℕ} (ht : v0.1 + v0.2 ≤ t) (V : Parts v0) {w : ℕ × ℕ}
    (hw : w ∈ V.1) : w ∈ idx t := by
  rw [mem_idx]
  have := le_of_mem_sum hw
  rw [V.2.2] at this
  exact ⟨V.2.1 w hw, by omega⟩

/-- From a multiset of vectors to the family of exponents. -/
def Phi (t : ℕ) (v0 : ℕ × ℕ) (ht : v0.1 + v0.2 ≤ t) (V : Parts v0) :
    {l // l ∈ T (idx t) (ev v0)} :=
  ⟨Finsupp.onFinset (idx t) (fun w => V.1.count w • ev w) (by
      intro w hw
      apply mem_idx_of_mem ht V
      by_contra h
      apply hw
      rw [Multiset.count_eq_zero.mpr h, zero_smul]), by
    rw [T, mem_filter, mem_finsuppAntidiag]
    refine ⟨⟨?_, Finsupp.support_onFinset_subset⟩, ?_⟩
    · show ∑ w ∈ idx t, V.1.count w • ev w = ev v0
      rw [sum_count_eq (fun w hw => mem_idx_of_mem ht V hw), ev_multiset_sum, V.2.2]
    · intro w _
      exact ⟨V.1.count w, by simp [Finsupp.onFinset_apply]⟩⟩

lemma smul_ev_inj {a b : ℕ} {w : ℕ × ℕ} (hw : w ≠ 0) (h : a • ev w = b • ev w) : a = b := by
  have h0 := congrArg (fun f => f 0) h
  simp only [Finsupp.smul_apply, ev_apply0, smul_eq_mul] at h0
  have : 0 < w.1 + w.2 := by
    rcases w with ⟨u, v⟩
    simp only [ne_eq, Prod.mk_eq_zero] at hw
    simp only
    omega
  exact Nat.eq_of_mul_eq_mul_right this h0

lemma Phi_bij (t : ℕ) (v0 : ℕ × ℕ) (ht : v0.1 + v0.2 ≤ t) :
    Function.Bijective (Phi t v0 ht) := by
  constructor
  · intro V V' h
    have h' := congrArg Subtype.val h
    apply Subtype.ext
    ext w
    have hw := congrArg (fun l => l w) h'
    simp only [Phi, Finsupp.onFinset_apply] at hw
    by_cases hw0 : w = 0
    · subst hw0
      rw [Multiset.count_eq_zero.mpr (fun h => V.2.1 0 h rfl),
        Multiset.count_eq_zero.mpr (fun h => V'.2.1 0 h rfl)]
    · exact smul_ev_inj hw0 hw
  · rintro ⟨l, hl⟩
    rw [T, mem_filter, mem_finsuppAntidiag] at hl
    obtain ⟨⟨hsum, hsupp⟩, hc⟩ := hl
    choose! c hc using hc
    let V : Multiset (ℕ × ℕ) := ∑ w ∈ idx t, Multiset.replicate (c w) w
    have hcount : ∀ w, V.count w = if w ∈ idx t then c w else 0 := by
      intro w
      simp only [V, Multiset.count_sum', Multiset.count_replicate]
      rw [Finset.sum_ite_eq']
    have hmem : ∀ w ∈ V, w ∈ idx t := by
      intro w hw
      rw [← Multiset.count_pos, hcount] at hw
      by_contra h
      rw [if_neg h] at hw
      exact lt_irrefl _ hw
    have hl' : ∀ w, l w = V.count w • ev w := by
      intro w
      rw [hcount]
      split_ifs with h
      · exact (hc w h).symm
      · rw [zero_smul]
        by_contra h'
        exact h (hsupp (Finsupp.mem_support_iff.mpr h'))
    have hVsum : V.sum = v0 := by
      apply ev_injective
      rw [← ev_multiset_sum, ← sum_count_eq hmem, ← hsum]
      exact Finset.sum_congr rfl (fun w _ => (hl' w).symm)
    refine ⟨⟨V, fun w hw => ((mem_idx t w).mp (hmem w hw)).1, hVsum⟩, ?_⟩
    apply Subtype.ext
    refine Finsupp.ext fun w => ?_
    simp only [Phi, Finsupp.onFinset_apply]
    exact (hl' w).symm

section primes

variable {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
include hp hq hpq

lemma fact_pq (u v : ℕ) :
    (p ^ u * q ^ v).factorization p = u ∧ (p ^ u * q ^ v).factorization q = v := by
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
    hp.factorization_pow, hq.factorization_pow]
  simp [Finsupp.single_apply, hpq, Ne.symm hpq]

lemma g_inj : Function.Injective (fun w : ℕ × ℕ => p ^ w.1 * q ^ w.2) := by
  intro w w' h
  have h1 := fact_pq hp hq hpq w.1 w.2
  have h2 := fact_pq hp hq hpq w'.1 w'.2
  simp only at h
  rw [h] at h1
  exact Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2)

omit hp hq hpq in
lemma prod_map_g (V : Multiset (ℕ × ℕ)) :
    (V.map (fun w : ℕ × ℕ => p ^ w.1 * q ^ w.2)).prod =
      p ^ (V.map Prod.fst).sum * q ^ (V.map Prod.snd).sum := by
  induction V using Multiset.induction_on with
  | empty => simp
  | cons a V ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.map_cons, Multiset.map_cons,
      Multiset.sum_cons, Multiset.sum_cons, pow_add, pow_add]
    ring

lemma eq_pow_mul_pow {a b d : ℕ} (hd : d ∣ p ^ a * q ^ b) :
    d = p ^ (d.factorization p) * q ^ (d.factorization q) := by
  have hN : p ^ a * q ^ b ≠ 0 := mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hN (zero_dvd_iff.mp hd)
  have hle := (Nat.factorization_le_iff_dvd hd0 hN).mpr hd
  apply Nat.eq_of_factorization_eq hd0
    (mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero))
  intro r
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
    hp.factorization_pow, hq.factorization_pow]
  by_cases hrp : r = p
  · subst hrp
    simp [Finsupp.single_apply, hpq]
  by_cases hrq : r = q
  · subst hrq
    simp [Finsupp.single_apply, Ne.symm hpq]
  have := hle r
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
    hp.factorization_pow, hq.factorization_pow] at this
  simp only [Finsupp.add_apply, Finsupp.single_apply, if_neg (Ne.symm hrp),
    if_neg (Ne.symm hrq), add_zero, nonpos_iff_eq_zero] at this ⊢
  exact this

/-- From a multiset of vectors to a factorization. -/
def Psi (a b : ℕ) (V : Parts (a, b)) : OMA.S_mo_150492.Factorizations (p ^ a * q ^ b) :=
  ⟨V.1.map (fun w : ℕ × ℕ => p ^ w.1 * q ^ w.2), by
    constructor
    · intro d hd
      obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hd
      have hw0 := V.2.1 w hw
      have h1 : 1 ≤ p ^ w.1 := Nat.one_le_pow _ _ hp.pos
      have h2 : 1 ≤ q ^ w.2 := Nat.one_le_pow _ _ hq.pos
      rcases Nat.eq_zero_or_pos w.1 with hu | hu
      · have hv : w.2 ≠ 0 := by
          intro hv; apply hw0; exact Prod.ext hu hv
        have := Nat.one_lt_pow hv hq.one_lt
        nlinarith
      · have := Nat.one_lt_pow hu.ne' hp.one_lt
        nlinarith
    · rw [prod_map_g]
      have := multiset_sum_pair V.1
      rw [V.2.2] at this
      rw [← (Prod.mk.inj this).1, ← (Prod.mk.inj this).2]⟩

lemma Psi_bij (a b : ℕ) : Function.Bijective (Psi hp hq a b) := by
  constructor
  · intro V V' h
    have h' := congrArg Subtype.val h
    exact Subtype.ext (Multiset.map_injective (g_inj hp hq hpq) h')
  · rintro ⟨M, hM1, hM2⟩
    have hdvd : ∀ d ∈ M, d ∣ p ^ a * q ^ b := fun d hd => hM2 ▸ Multiset.dvd_prod hd
    let V := M.map (fun d => (d.factorization p, d.factorization q))
    have hVM : V.map (fun w : ℕ × ℕ => p ^ w.1 * q ^ w.2) = M := by
      simp only [V, Multiset.map_map, Function.comp_def]
      conv_rhs => rw [← Multiset.map_id M]
      exact Multiset.map_congr rfl (fun d hd => (eq_pow_mul_pow hp hq hpq (hdvd d hd)).symm)
    have hV0 : ∀ w ∈ V, w ≠ 0 := by
      intro w hw h0
      obtain ⟨d, hd, rfl⟩ := Multiset.mem_map.mp hw
      have := eq_pow_mul_pow hp hq hpq (hdvd d hd)
      rw [Prod.mk_eq_zero] at h0
      rw [h0.1, h0.2, pow_zero, pow_zero, mul_one] at this
      have h1 := hM1 d hd
      omega
    have hVsum : V.sum = (a, b) := by
      have hprod := congrArg Multiset.prod hVM
      rw [prod_map_g, hM2] at hprod
      have e1 := fact_pq hp hq hpq (V.map Prod.fst).sum (V.map Prod.snd).sum
      have e2 := fact_pq hp hq hpq a b
      rw [hprod] at e1
      rw [multiset_sum_pair, ← e1.1, ← e1.2, e2.1, e2.2]
    exact ⟨⟨V, hV0, hVsum⟩, Subtype.ext hVM⟩

end primes

theorem solution_aux (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (t n k : ℕ)
    (hk : k ≤ n) (hn : n ≤ t) :
    Finite (OMA.S_mo_150492.Factorizations (p ^ (n - k) * q ^ k)) ∧
      coeff (Finsupp.single 0 n + Finsupp.single 1 k) (OMA.S_mo_150492.genFun t) =
        (Nat.card (OMA.S_mo_150492.Factorizations (p ^ (n - k) * q ^ k)) : ℚ) := by
  have hm : Finsupp.single 0 n + Finsupp.single 1 k = ev (n - k, k) := by
    simp only [ev]
    rw [Nat.sub_add_cancel hk]
  have ht : (n - k, k).1 + (n - k, k).2 ≤ t := by simp only; omega
  have hb1 := Phi_bij t (n - k, k) ht
  have hb2 := Psi_bij hp hq hpq (n - k) k
  refine ⟨?_, ?_⟩
  · have : Finite (Parts (n - k, k)) := Finite.of_injective _ hb1.1
    exact Finite.of_surjective _ hb2.2
  · rw [genFun_eq, hm, coeff_prod_geo, ← Nat.card_eq_of_bijective _ hb2,
      Nat.card_eq_of_bijective _ hb1, Nat.card_eq_finsetCard]
    rfl

end

end OMA.P150492

theorem OMA.solution : type_of% @OMA.S_mo_150492.main :=
  fun p q hp hq hpq t n k hk hn => OMA.P150492.solution_aux p q hp hq hpq t n k hk hn
