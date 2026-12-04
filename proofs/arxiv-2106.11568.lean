import OMAStatements.S_arxiv_2106_11568
open OMA.S_arxiv_2106_11568

namespace OMA.Overlap

open Finset

abbrev Exponents := ℕ →₀ ℕ

def prefixSum (e : Exponents) (t : ℕ) : ℕ :=
  ∑ i ∈ Ico 1 t, e i

lemma sum_Icc_prefix (e : Exponents) {t : ℕ} (ht : 1 ≤ t) :
    (∑ i ∈ Icc 1 t, e i) = prefixSum e t + e t := by
  rw [Icc_eq_cons_Ico ht, sum_cons, prefixSum, Nat.add_comm]

lemma zero_off {e : Exponents} {s : Finset ℕ}
    (hs : e.support ⊆ s) {i : ℕ} (hi : i ∉ s) : e i = 0 :=
  Finsupp.notMem_support_iff.mp (fun h => hi (hs h))

lemma left_sum {p q : Exponents} {t n : ℕ} (ht : 1 ≤ t)
    (hq : q.support ⊆ Icc t n) :
    (∑ i ∈ Icc 1 t, p i) = prefixSum (p + q) t + p t := by
  rw [sum_Icc_prefix p ht]
  congr 1
  apply sum_congr rfl
  intro i hi
  have hit := (mem_Ico.mp hi).2
  rw [Finsupp.add_apply, zero_off hq (by simp [mem_Icc, not_le.mpr hit]), add_zero]

lemma crossing_exists (e : Exponents) {b : ℕ} (hb : 1 ≤ b) :
    ∃ t, 1 ≤ t ∧ t ≤ b ∧ t + prefixSum e t ≤ b ∧ b ≤ t + prefixSum e t + e t := by
  have hb' : b ≤ b + ∑ i ∈ Icc 1 b, e i := by omega
  have hex : ∃ t, b ≤ t + ∑ i ∈ Icc 1 t, e i := ⟨b, hb'⟩
  let t := Nat.find hex
  have hhi : b ≤ t + ∑ i ∈ Icc 1 t, e i := Nat.find_spec hex
  have htb : t ≤ b := Nat.find_min' hex hb'
  have ht : 1 ≤ t := by
    by_contra! h
    have hz : t = 0 := by omega
    simp [hz] at hhi
    omega
  refine ⟨t, ht, htb, ?_, ?_⟩
  · have hm := Nat.find_min hex (m := t - 1) (show t - 1 < t by omega)
    have hs : Icc 1 (t - 1) = Ico 1 t := by
      ext i
      simp only [mem_Icc, mem_Ico]
      omega
    rw [hs] at hm
    change ¬ b ≤ t - 1 + prefixSum e t at hm
    omega
  · rw [sum_Icc_prefix e ht] at hhi
    omega

lemma crossing_order (e : Exponents) {t u b : ℕ} (ht : 1 ≤ t)
    (hhi : b ≤ t + prefixSum e t + e t) (hlo : u + prefixSum e u ≤ b) :
    u ≤ t := by
  by_contra! htu
  have hsub : Icc 1 t ⊆ Ico 1 u := by
    intro i hi
    have h := mem_Icc.mp hi
    exact mem_Ico.mpr ⟨h.1, by omega⟩
  have hsum : (∑ i ∈ Icc 1 t, e i) ≤ prefixSum e u :=
    sum_le_sum_of_subset hsub
  rw [sum_Icc_prefix e ht] at hsum
  omega

lemma left_subset {t n : ℕ} (ht : t ≤ n) : Icc 1 t ⊆ Icc 1 n := by
  intro i hi
  exact mem_Icc.mpr ⟨(mem_Icc.mp hi).1, (mem_Icc.mp hi).2.trans ht⟩

lemma right_subset {t n : ℕ} (ht : 1 ≤ t) : Icc t n ⊆ Icc 1 n := by
  intro i hi
  exact mem_Icc.mpr ⟨ht.trans (mem_Icc.mp hi).1, (mem_Icc.mp hi).2⟩

lemma sum_extend {e : Exponents} {s S : Finset ℕ}
    (hs : s ⊆ S) (he : e.support ⊆ s) :
    (∑ i ∈ s, e i) = ∑ i ∈ S, e i :=
  sum_subset hs (fun _ _ hi => zero_off he hi)

lemma sum_merge {p q : Exponents} {t n : ℕ} (ht : 1 ≤ t) (htn : t ≤ n)
    (hp : p.support ⊆ Icc 1 t) (hq : q.support ⊆ Icc t n) :
    (∑ i ∈ Icc 1 n, (p + q) i) =
      (∑ i ∈ Icc 1 t, p i) + ∑ i ∈ Icc t n, q i := by
  simp only [Finsupp.add_apply, sum_add_distrib]
  rw [← sum_extend (left_subset htn) hp, ← sum_extend (right_subset ht) hq]

lemma support_merge {p q : Exponents} {t n : ℕ} (ht : 1 ≤ t) (htn : t ≤ n)
    (hp : p.support ⊆ Icc 1 t) (hq : q.support ⊆ Icc t n) :
    (p + q).support ⊆ Icc 1 n := by
  intro i hi
  rcases mem_union.mp (Finsupp.support_add hi) with hi | hi
  · exact left_subset htn (hp hi)
  · exact right_subset ht (hq hi)

lemma crossing_of_merge {p q : Exponents} {t n b l : ℕ} (ht : 1 ≤ t)
    (hb : t + l = b) (hq : q.support ⊆ Icc t n)
    (hp : (∑ i ∈ Icc 1 t, p i) = l) :
    t + prefixSum (p + q) t ≤ b ∧ b ≤ t + prefixSum (p + q) t + (p + q) t := by
  rw [left_sum ht hq] at hp
  rw [Finsupp.add_apply]
  omega

lemma merge_inj {p q p' q' : Exponents} {t u n b l l' : ℕ}
    (ht : 1 ≤ t) (hu : 1 ≤ u) (hb : t + l = b) (hb' : u + l' = b)
    (hp : p.support ⊆ Icc 1 t) (hq : q.support ⊆ Icc t n)
    (hp' : p'.support ⊆ Icc 1 u) (hq' : q'.support ⊆ Icc u n)
    (hl : (∑ i ∈ Icc 1 t, p i) = l) (hl' : (∑ i ∈ Icc 1 u, p' i) = l')
    (he : p + q = p' + q') : l = l' ∧ p = p' ∧ q = q' := by
  have h := crossing_of_merge ht hb hq hl
  have h' := crossing_of_merge hu hb' hq' hl'
  rw [← he] at h'
  have htu : t = u :=
    le_antisymm (crossing_order (p + q) hu h'.2 h.1)
      (crossing_order (p + q) ht h.2 h'.1)
  subst u
  have hll : l = l' := by omega
  rw [← hll] at hl'
  have hp_eq : p = p' := by
    apply Finsupp.ext
    intro i
    rcases lt_trichotomy i t with hi | rfl | hi
    · have hqi : q i = 0 := zero_off hq (by simp [mem_Icc, not_le.mpr hi])
      have hqi' : q' i = 0 := zero_off hq' (by simp [mem_Icc, not_le.mpr hi])
      simpa only [Finsupp.add_apply, hqi, hqi', add_zero] using
        congrArg (fun e : Exponents => e i) he
    · rw [left_sum ht hq] at hl
      rw [left_sum ht hq', ← he] at hl'
      omega
    · have hin : i ∉ Icc 1 t := by simp [mem_Icc, not_le.mpr hi]
      rw [zero_off hp hin, zero_off hp' hin]
  rw [hp_eq] at he
  exact ⟨hll, hp_eq, add_left_cancel he⟩

lemma split_exists {e : Exponents} {a b n : ℕ} (hb : 1 ≤ b) (hbn : b ≤ n)
    (he : e ∈ (Icc 1 n).finsuppAntidiag a) :
    ∃ l, l < b ∧ l ≤ a ∧
      ∃ (p q : Exponents),
        p ∈ (Icc 1 (b - l)).finsuppAntidiag l ∧
        q ∈ (Icc (b - l) n).finsuppAntidiag (a - l) ∧ p + q = e := by
  rcases mem_finsuppAntidiag.mp he with ⟨hea, hes⟩
  obtain ⟨t, ht, htb, hlo, hhi⟩ := crossing_exists e hb
  let l := b - t
  let c := l - prefixSum e t
  let p := Finsupp.filter (fun i => i < t) e + Finsupp.single t c
  let q := Finsupp.filter (fun i => t < i) e + Finsupp.single t (e t - c)
  have hc : c ≤ e t := by
    dsimp [c, l]
    omega
  have htn : t ≤ n := htb.trans hbn
  have hp : p.support ⊆ Icc 1 t := by
    intro i hi
    by_contra hin
    apply (Finsupp.notMem_support_iff.mpr ?_) hi
    have hit : i ≠ t := fun h => hin (by
      rw [h]
      exact mem_Icc.mpr ⟨ht, le_rfl⟩)
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hit, add_zero, Finsupp.filter_apply]
    split
    · apply zero_off hes
      intro his
      exact hin (mem_Icc.mpr ⟨(mem_Icc.mp his).1, by omega⟩)
    · rfl
  have hq : q.support ⊆ Icc t n := by
    intro i hi
    by_contra hin
    apply (Finsupp.notMem_support_iff.mpr ?_) hi
    have hit : i ≠ t := fun h => hin (by
      rw [h]
      exact mem_Icc.mpr ⟨le_rfl, htn⟩)
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hit, add_zero, Finsupp.filter_apply]
    split
    · apply zero_off hes
      intro his
      exact hin (mem_Icc.mpr ⟨by omega, (mem_Icc.mp his).2⟩)
    · rfl
  have hmerge : p + q = e := by
    apply Finsupp.ext
    intro i
    rcases lt_trichotomy i t with hi | rfl | hi
    · simp [p, q, Finsupp.add_apply,
        hi, not_lt.mpr hi.le, Finsupp.single_eq_of_ne hi.ne]
    · simpa [p, q, Finsupp.add_apply, Finsupp.filter_apply] using Nat.add_sub_of_le hc
    · simp [p, q, Finsupp.add_apply,
        hi, not_lt.mpr hi.le, Finsupp.single_eq_of_ne hi.ne']
  have hl : (∑ i ∈ Icc 1 t, p i) = l := by
    rw [left_sum ht hq, hmerge]
    have hpt : p t = c := by simp [p, Finsupp.add_apply]
    rw [hpt]
    dsimp [c, l]
    omega
  have ha := sum_merge ht htn hp hq
  rw [hmerge, hea, hl] at ha
  have hcut : b - l = t := by
    dsimp [l]
    omega
  have hlb : l < b := by
    dsimp [l]
    omega
  refine ⟨l, hlb, by omega, p, q, ?_, ?_, hmerge⟩
  · rw [hcut]
    exact mem_finsuppAntidiag.mpr ⟨hl, hp⟩
  · rw [hcut]
    have hqa : (∑ i ∈ Icc t n, q i) = a - l := by omega
    exact mem_finsuppAntidiag.mpr ⟨hqa, hq⟩

lemma prod_extend {R : Type} [CommRing R] (X : ℕ → R)
    {e : Exponents} {s S : Finset ℕ} (hs : s ⊆ S) (he : e.support ⊆ s) :
    (∏ i ∈ s, X i ^ e i) = ∏ i ∈ S, X i ^ e i :=
  prod_subset hs (fun i _ hi => by rw [zero_off he hi, pow_zero])

end OMA.Overlap

open Finset OMA.Overlap

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_11568.main := by
  classical
  intro R _ X a b n hb hbn
  let L := (range b).filter (fun l => l ≤ a)
  let T (l : ℕ) :=
    (Icc (b - l) n).finsuppAntidiag (a - l) ×ˢ (Icc 1 (b - l)).finsuppAntidiag l
  let w (z : Σ _ : ℕ, Exponents × Exponents) : R :=
    (∏ i ∈ Icc (b - z.1) n, X i ^ z.2.1 i) *
      ∏ i ∈ Icc 1 (b - z.1), X i ^ z.2.2 i
  have hrw :
      (∑ l ∈ range b,
        (if l ≤ a then h X (a - l) (Icc (b - l) n) else 0) *
          h X l (Icc 1 (b - l))) =
      ∑ z ∈ L.sigma T, w z := by
    simp only [ite_mul, zero_mul, ← sum_filter]
    rw [sum_sigma]
    apply sum_congr rfl
    intro l _
    change h X (a - l) (Icc (b - l) n) * h X l (Icc 1 (b - l)) =
      ∑ z ∈ T l, (∏ i ∈ Icc (b - l) n, X i ^ z.1 i) *
        ∏ i ∈ Icc 1 (b - l), X i ^ z.2 i
    unfold h T
    rw [sum_product, sum_mul]
    apply sum_congr rfl
    intro q _
    rw [mul_sum]
  rw [hrw]
  unfold h
  symm
  refine sum_bij (fun z _ => z.2.2 + z.2.1) ?_ ?_ ?_ ?_
  · rintro ⟨l, q, p⟩ hz
    simp only [L, T, mem_sigma, mem_filter, mem_range, mem_product,
      mem_finsuppAntidiag] at hz
    obtain ⟨⟨hlt, hla⟩, ⟨hqd, hqs⟩, ⟨hpd, hps⟩⟩ := hz
    have ht : 1 ≤ b - l := by omega
    have htn : b - l ≤ n := by omega
    apply mem_finsuppAntidiag.mpr
    change (∑ i ∈ Icc 1 n, (p + q) i) = a ∧ (p + q).support ⊆ Icc 1 n
    refine ⟨?_, support_merge ht htn hps hqs⟩
    rw [sum_merge ht htn hps hqs, hpd, hqd]
    omega
  · rintro ⟨l, q, p⟩ hz ⟨l', q', p'⟩ hz' he
    simp only [L, T, mem_sigma, mem_filter, mem_range, mem_product,
      mem_finsuppAntidiag] at hz hz'
    obtain ⟨⟨hlt, _⟩, ⟨_, hqs⟩, ⟨hpd, hps⟩⟩ := hz
    obtain ⟨⟨hlt', _⟩, ⟨_, hqs'⟩, ⟨hpd', hps'⟩⟩ := hz'
    change p + q = p' + q' at he
    obtain ⟨rfl, rfl, rfl⟩ :=
      merge_inj (b := b) (by omega) (by omega) (by omega) (by omega)
        hps hqs hps' hqs' hpd hpd' he
    rfl
  · intro e he
    obtain ⟨l, hlt, hla, p, q, hp, hq, hmerge⟩ := split_exists hb hbn he
    exact ⟨⟨l, q, p⟩, mem_sigma.mpr
      ⟨mem_filter.mpr ⟨mem_range.mpr hlt, hla⟩, mem_product.mpr ⟨hq, hp⟩⟩, hmerge⟩
  · rintro ⟨l, q, p⟩ hz
    simp only [L, T, mem_sigma, mem_filter, mem_range, mem_product,
      mem_finsuppAntidiag] at hz
    obtain ⟨⟨hlt, _⟩, ⟨_, hqs⟩, ⟨_, hps⟩⟩ := hz
    have ht : 1 ≤ b - l := by omega
    have htn : b - l ≤ n := by omega
    change (∏ i ∈ Icc (b - l) n, X i ^ q i) *
        (∏ i ∈ Icc 1 (b - l), X i ^ p i) = ∏ i ∈ Icc 1 n, X i ^ (p + q) i
    rw [prod_extend X (right_subset ht) hqs, prod_extend X (left_subset htn) hps]
    simp only [Finsupp.add_apply, pow_add, prod_mul_distrib]
    apply mul_comm
