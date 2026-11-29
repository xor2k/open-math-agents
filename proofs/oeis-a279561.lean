import OMAStatements.S_oeis_a279561
import Mathlib
namespace OMA.P_oeis_a279561
open OMA.S_oeis_a279561 Finset

lemma mem_invSeq {n : ℕ} (e : Fin n → ℕ) : e ∈ invSeq n ↔ ∀ i, e i ≤ i := by
  simp [invSeq, Fintype.mem_piFinset]

abbrev sn {n : ℕ} (d : Fin n → ℕ) (x : ℕ) : Fin (n+1) → ℕ := Fin.snoc (α := fun _ => ℕ) d x

lemma sn_cs {n : ℕ} (d : Fin n → ℕ) (x : ℕ) (i : Fin n) : sn d x i.castSucc = d i := by
  simp [sn]

lemma sn_last {n : ℕ} (d : Fin n → ℕ) (x : ℕ) : sn d x (Fin.last n) = x := by
  simp [sn]

lemma sn_mem {n : ℕ} (d : Fin n → ℕ) (x : ℕ) :
    sn d x ∈ invSeq (n+1) ↔ d ∈ invSeq n ∧ x ≤ n := by
  rw [mem_invSeq, mem_invSeq]
  constructor
  · intro h
    refine ⟨fun i => ?_, ?_⟩
    · have := h i.castSucc; rwa [sn_cs] at this
    · have := h (Fin.last n); rwa [sn_last] at this
  · rintro ⟨h1, h2⟩ i
    induction i using Fin.lastCases with
    | last => rw [sn_last]; simpa using h2
    | cast i => rw [sn_cs]; simpa using h1 i

lemma fiber_init {n : ℕ} (P : (Fin (n+1) → ℕ) → Prop) [DecidablePred P] (d : Fin n → ℕ)
    (hd : d ∈ invSeq n) :
    (((invSeq (n+1)).filter P).filter (fun e => Fin.init e = d)).card =
      ((range (n+1)).filter (fun x => P (sn d x))).card := by
  apply Finset.card_nbij' (fun e => e (Fin.last n)) (fun x => sn d x)
  · intro e he
    simp only [coe_filter, Set.mem_ofPred_eq, mem_filter] at he ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := he
    have : sn d (e (Fin.last n)) = e := by rw [← h3]; exact Fin.snoc_init_self e
    refine ⟨?_, ?_⟩
    · rw [mem_range]; have := (mem_invSeq e).1 h1 (Fin.last n); simp at this; omega
    · rw [this]; exact h2
  · intro x hx
    simp only [coe_filter, Set.mem_ofPred_eq, mem_filter, mem_range] at hx ⊢
    refine ⟨⟨(sn_mem d x).2 ⟨hd, by omega⟩, hx.2⟩, ?_⟩
    simp [sn]
  · intro e he
    simp only [coe_filter, Set.mem_ofPred_eq, mem_filter] at he
    rw [← he.2]; exact Fin.snoc_init_self e
  · intro x _
    simp [sn]


abbrev PA {n : ℕ} (e : Fin n → ℕ) : Prop :=
  ¬ ∃ i j k : Fin n, i < j ∧ j < k ∧ e j < e i ∧ e j ≠ e k

abbrev Mono {n : ℕ} (d : Fin n → ℕ) : Prop := ∀ i j : Fin n, i ≤ j → d i ≤ d j

def WIs (n : ℕ) : Finset (Fin n → ℕ) := (invSeq n).filter Mono

lemma a_eq (n : ℕ) : a n = ((invSeq n).filter PA).card := rfl

lemma lt_cs {n : ℕ} {j k : Fin (n+1)} (h : j < k) : ∃ j' : Fin n, j = j'.castSucc := by
  have : j ≠ Fin.last n := by
    intro hj; rw [hj] at h; exact absurd (Fin.le_last k) (not_le.2 h)
  obtain ⟨j', hj'⟩ := Fin.exists_castSucc_eq.2 this
  exact ⟨j', hj'.symm⟩

lemma mono_PA {n : ℕ} {d : Fin n → ℕ} (h : Mono d) : PA d := by
  rintro ⟨i, j, k, hij, _, hlt, _⟩
  exact absurd (h i j hij.le) (not_le.2 hlt)

lemma PA_init {n : ℕ} {e : Fin (n+1) → ℕ} (h : PA e) : PA (Fin.init e) := by
  rintro ⟨i, j, k, hij, hjk, h1, h2⟩
  exact h ⟨i.castSucc, j.castSucc, k.castSucc, Fin.castSucc_lt_castSucc_iff.2 hij,
    Fin.castSucc_lt_castSucc_iff.2 hjk, h1, h2⟩

lemma PA_sn_mono {n : ℕ} {d : Fin n → ℕ} (h : Mono d) (x : ℕ) : PA (sn d x) := by
  rintro ⟨i, j, k, hij, hjk, h1, _⟩
  obtain ⟨j', rfl⟩ := lt_cs hjk
  obtain ⟨i', rfl⟩ := lt_cs hij
  rw [sn_cs, sn_cs] at h1
  exact absurd (h i' j' (Fin.castSucc_lt_castSucc_iff.1 hij).le) (not_le.2 h1)

lemma PA_sn_nonmono {n : ℕ} {d : Fin n → ℕ} (hd : d ∈ invSeq n) (hA : PA d) (hm : ¬ Mono d) :
    ∃ t, t ≤ n ∧ ∀ x, PA (sn d x) ↔ x = t := by
  simp only [Mono, not_forall, not_le] at hm
  obtain ⟨i0, j0, hij0, hlt0⟩ := hm
  have hne : i0 ≠ j0 := by rintro rfl; omega
  have hij0' : i0 < j0 := lt_of_le_of_ne hij0 hne
  have hb := (mem_invSeq d).1 hd j0
  refine ⟨d j0, by have := j0.isLt; omega, fun x => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra hx
    apply h
    refine ⟨i0.castSucc, j0.castSucc, Fin.last n, Fin.castSucc_lt_castSucc_iff.2 hij0',
      Fin.castSucc_lt_last _, ?_, ?_⟩
    · rw [sn_cs, sn_cs]; exact hlt0
    · rw [sn_cs, sn_last]; exact fun h' => hx h'.symm
  · subst h
    rintro ⟨i, j, k, hij, hjk, h1, h2⟩
    obtain ⟨j', rfl⟩ := lt_cs hjk
    obtain ⟨i', rfl⟩ := lt_cs hij
    rw [sn_cs, sn_cs] at h1
    rw [sn_cs] at h2
    have hij' := Fin.castSucc_lt_castSucc_iff.1 hij
    induction k using Fin.lastCases with
    | last =>
      rw [sn_last] at h2
      rcases lt_trichotomy j' j0 with hh | hh | hh
      · exact hA ⟨i', j', j0, hij', hh, h1, h2⟩
      · exact h2 (hh ▸ rfl)
      · exact hA ⟨i0, j0, j', hij0', hh, hlt0, fun e => h2 e.symm⟩
    | cast k =>
      rw [sn_cs] at h2
      exact hA ⟨i', j', k, hij', Fin.castSucc_lt_castSucc_iff.1 hjk, h1, h2⟩

lemma cardA_succ (n : ℕ) :
    ((invSeq (n+1)).filter PA).card =
      ∑ d ∈ (invSeq n).filter PA, (if Mono d then n + 1 else 1) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Fin.init) (t := (invSeq n).filter PA)]
  · apply Finset.sum_congr rfl
    intro d hd
    rw [mem_filter] at hd
    rw [fiber_init _ d hd.1]
    split_ifs with hm
    · rw [Finset.filter_true_of_mem (fun x _ => PA_sn_mono hm x), card_range]
    · obtain ⟨t, ht, hiff⟩ := PA_sn_nonmono hd.1 hd.2 hm
      rw [Finset.card_eq_one]
      refine ⟨t, ?_⟩
      ext x
      simp only [mem_filter, mem_range, mem_singleton, hiff]
      constructor
      · exact fun h => h.2
      · rintro rfl; exact ⟨by omega, rfl⟩
  · intro e he
    simp only [coe_filter, Set.mem_ofPred_eq] at he ⊢
    refine ⟨?_, PA_init he.2⟩
    rw [mem_invSeq] at he ⊢
    intro i
    have := he.1 i.castSucc
    simpa [Fin.init] using this

lemma a_succ (n : ℕ) : a (n+1) = a n + n * (WIs n).card := by
  rw [a_eq, a_eq, cardA_succ]
  have h1 : ∀ d ∈ (invSeq n).filter PA, (if Mono d then n + 1 else 1) =
      1 + (if Mono d then n else 0) := by
    intro d _; split_ifs <;> omega
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_filter]
  simp only [sum_const, smul_eq_mul, mul_one]
  rw [mul_comm]
  congr 2
  rw [Finset.filter_filter]
  unfold WIs
  congr 1
  ext d
  simp only [mem_filter]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, mono_PA h.2, h.2⟩⟩


abbrev PB {n : ℕ} (e : Fin n → ℕ) : Prop :=
  ¬ ∃ i j k : Fin n, i < j ∧ j < k ∧ e i < e j ∧ e k < e j ∧ e i ≠ e k

lemma b_eq (n : ℕ) : b n = ((invSeq n).filter PB).card := rfl

lemma mono_PB {n : ℕ} {d : Fin n → ℕ} (h : Mono d) : PB d := by
  rintro ⟨i, j, k, _, hjk, _, h2, _⟩
  exact absurd (h j k hjk.le) (not_le.2 h2)

def gl (v : ℕ) : ℕ := if v = 0 then 0 else v + 1

lemma gl_lt {u v : ℕ} : gl u < gl v ↔ u < v := by
  unfold gl; by_cases hu : u = 0 <;> by_cases hv : v = 0 <;> simp [hu, hv] <;> omega

lemma gl_inj {u v : ℕ} : gl u = gl v ↔ u = v := by
  unfold gl; by_cases hu : u = 0 <;> by_cases hv : v = 0 <;> simp [hu, hv] <;> omega

lemma PB_comp_gl {n : ℕ} {e : Fin n → ℕ} (h : PB e) : PB (fun i => gl (e i)) := by
  rintro ⟨i, j, k, hij, hjk, h1, h2, h3⟩
  exact h ⟨i, j, k, hij, hjk, gl_lt.1 h1, gl_lt.1 h2, fun h' => h3 (by simp only [h'])⟩

abbrev cz {n : ℕ} (d : Fin n → ℕ) : Fin (n+1) → ℕ := Fin.cons (α := fun _ => ℕ) 0 d

lemma PB_cz {n : ℕ} {d : Fin n → ℕ} (hd : d ∈ invSeq n) (h : PB d) : PB (cz d) := by
  rintro ⟨i, j, k, hij, hjk, h1, h2, h3⟩
  have hj0 : j ≠ 0 := by rintro rfl; exact absurd hij (Fin.not_lt_zero i)
  have hk0 : k ≠ 0 := by rintro rfl; exact absurd hjk (Fin.not_lt_zero j)
  obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.2 hj0
  obtain ⟨k', rfl⟩ := Fin.exists_succ_eq.2 hk0
  simp only [cz, Fin.cons_succ] at h1 h2 h3
  have hjk' := Fin.succ_lt_succ_iff.1 hjk
  by_cases hi0 : i = 0
  · subst hi0
    simp only [cz, Fin.cons_zero] at h1 h3
    have hn : 0 < n := j'.pos
    have hd0 : d ⟨0, hn⟩ = 0 := by have := (mem_invSeq d).1 hd ⟨0, hn⟩; simpa using this
    have hj'0 : (⟨0, hn⟩ : Fin n) < j' := by
      rw [Fin.lt_def]
      rcases Nat.eq_zero_or_pos j'.val with h0 | h0
      · exfalso
        have : j' = ⟨0, hn⟩ := Fin.ext h0
        rw [this] at h1; omega
      · exact h0
    exact h ⟨⟨0, hn⟩, j', k', hj'0, hjk', by omega, h2, by omega⟩
  · obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.2 hi0
    simp only [cz, Fin.cons_succ] at h1 h3
    exact h ⟨i', j', k', Fin.succ_lt_succ_iff.1 hij, hjk', h1, h2, h3⟩


def pr {n : ℕ} (e : Fin (n+1) → ℕ) : Fin n → ℕ := fun i => e i.succ - 1

def lift {n : ℕ} (d : Fin n → ℕ) : Fin (n+1) → ℕ := fun i => gl (cz d i)

lemma pr_mem {n : ℕ} {e : Fin (n+1) → ℕ} (h : e ∈ invSeq (n+1)) : pr e ∈ invSeq n := by
  rw [mem_invSeq] at h ⊢
  intro i
  have := h i.succ
  simp only [Fin.val_succ] at this
  simp only [pr]; omega

lemma PB_pr {n : ℕ} {e : Fin (n+1) → ℕ} (h : PB e) : PB (pr e) := by
  rintro ⟨i, j, k, hij, hjk, h1, h2, h3⟩
  simp only [pr] at h1 h2 h3
  exact h ⟨i.succ, j.succ, k.succ, Fin.succ_lt_succ_iff.2 hij, Fin.succ_lt_succ_iff.2 hjk,
    by omega, by omega, by omega⟩

lemma lift_mem {n : ℕ} {d : Fin n → ℕ} (h : d ∈ invSeq n) : lift d ∈ invSeq (n+1) := by
  rw [mem_invSeq] at h ⊢
  intro i
  induction i using Fin.cases with
  | zero => simp [lift, gl]
  | succ i =>
    have := h i
    simp only [lift, cz, Fin.cons_succ, gl, Fin.val_succ]
    split_ifs <;> omega

lemma pr_lift {n : ℕ} (d : Fin n → ℕ) : pr (lift d) = d := by
  funext i
  simp only [pr, lift, cz, Fin.cons_succ, gl]
  split_ifs <;> omega

lemma PB_lift {n : ℕ} {d : Fin n → ℕ} (hd : d ∈ invSeq n) (h : PB d) : PB (lift d) :=
  PB_comp_gl (PB_cz hd h)

lemma e0 {n : ℕ} {e : Fin (n+1) → ℕ} (h : e ∈ invSeq (n+1)) : e 0 = 0 := by
  have := (mem_invSeq e).1 h 0; simpa using this

lemma key_mono {n : ℕ} {e : Fin (n+1) → ℕ} (he : e ∈ invSeq (n+1)) (hB : PB e)
    {s : Fin (n+1)} (hs : e s = 1) : Mono (pr e) := by
  intro p q hpq
  by_contra hc
  simp only [pr, not_le] at hc
  have hpq' : p < q := by
    rcases lt_or_eq_of_le hpq with h | h
    · exact h
    · subst h; omega
  have h0 := e0 he
  have hP : 2 ≤ e p.succ := by omega
  have hPQ : p.succ < q.succ := Fin.succ_lt_succ_iff.2 hpq'
  have h0P : (0 : Fin (n+1)) < p.succ := Fin.succ_pos p
  by_cases hQ : e q.succ = 0
  · rcases lt_trichotomy s p.succ with hh | hh | hh
    · exact hB ⟨s, p.succ, q.succ, hh, hPQ, by omega, by omega, by omega⟩
    · rw [hh] at hs; omega
    · exact hB ⟨0, p.succ, s, h0P, hh, by omega, by omega, by omega⟩
  · exact hB ⟨0, p.succ, q.succ, h0P, hPQ, by omega, by omega, by omega⟩

lemma fiber_nonmono {n : ℕ} {e : Fin (n+1) → ℕ} (he : e ∈ invSeq (n+1)) (hB : PB e)
    (hm : ¬ Mono (pr e)) : e = lift (pr e) := by
  funext i
  induction i using Fin.cases with
  | zero => simp [lift, gl, e0 he]
  | succ i =>
    simp only [lift, cz, Fin.cons_succ, gl, pr]
    have h1 : e i.succ ≠ 1 := fun h => hm (key_mono he hB h)
    split_ifs <;> omega


def SS {n : ℕ} (d : Fin n → ℕ) : Fin (n+1) → Finset ℕ :=
  Fin.cons (α := fun _ => Finset ℕ) {0} (fun i => if d i = 0 then {0, 1} else {d i + 1})

def om {n : ℕ} (d : Fin n → ℕ) : ℕ := ∏ i, if d i = 0 then 2 else 1

lemma fiber_mono {n : ℕ} {d : Fin n → ℕ} (hd : d ∈ invSeq n) (hm : Mono d) :
    ((invSeq (n+1)).filter PB).filter (fun e => pr e = d) = Fintype.piFinset (SS d) := by
  ext e
  simp only [mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨⟨he, _⟩, hpr⟩ i
    induction i using Fin.cases with
    | zero => simp [SS, e0 he]
    | succ i =>
      have h1 : e i.succ - 1 = d i := by rw [← hpr]; rfl
      have h2 := (mem_invSeq e).1 he i.succ
      simp only [SS, Fin.cons_succ]
      split_ifs with h
      · simp only [mem_insert, mem_singleton]; omega
      · simp only [mem_singleton]; omega
  · intro h
    have h0 : e 0 = 0 := by simpa [SS] using h 0
    have hs : ∀ i, (d i = 0 → e i.succ ≤ 1) ∧ (d i ≠ 0 → e i.succ = d i + 1) := by
      intro i
      have := h i.succ
      simp only [SS, Fin.cons_succ] at this
      split_ifs at this with hh
      · simp only [mem_insert, mem_singleton] at this
        exact ⟨fun _ => by omega, fun h' => absurd hh h'⟩
      · simp only [mem_singleton] at this
        exact ⟨fun h' => absurd h' hh, fun _ => this⟩
    have hdb := (mem_invSeq d).1 hd
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [mem_invSeq]
      intro i
      induction i using Fin.cases with
      | zero => simp [h0]
      | succ i =>
        have := hs i; have := hdb i
        simp only [Fin.val_succ]
        by_cases hh : d i = 0
        · have := (hs i).1 hh; omega
        · have := (hs i).2 hh; omega
    · rintro ⟨i, j, k, hij, hjk, h1, h2, h3⟩
      have hj0 : j ≠ 0 := by rintro rfl; exact absurd hij (Fin.not_lt_zero i)
      have hk0 : k ≠ 0 := by rintro rfl; exact absurd hjk (Fin.not_lt_zero j)
      obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.2 hj0
      obtain ⟨k', rfl⟩ := Fin.exists_succ_eq.2 hk0
      have hjk' := Fin.succ_lt_succ_iff.1 hjk
      by_cases hh : d j' = 0
      · have hj1 := (hs j').1 hh
        by_cases hk : d k' = 0
        · have := (hs k').1 hk; omega
        · have := (hs k').2 hk; omega
      · have hj1 := (hs j').2 hh
        have hmk := hm j' k' hjk'.le
        have := (hs k').2 (by omega)
        omega
    · funext i
      simp only [pr]
      by_cases hh : d i = 0
      · have := (hs i).1 hh; omega
      · have := (hs i).2 hh; omega

lemma cardB_succ (n : ℕ) :
    ((invSeq (n+1)).filter PB).card =
      ∑ d ∈ (invSeq n).filter PB, (if Mono d then om d else 1) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := pr) (t := (invSeq n).filter PB)]
  · apply Finset.sum_congr rfl
    intro d hd
    rw [mem_filter] at hd
    split_ifs with hm
    · rw [fiber_mono hd.1 hm, Fintype.card_piFinset, Fin.prod_univ_succ, om]
      simp only [SS, Fin.cons_zero, Fin.cons_succ, card_singleton, one_mul]
      apply Finset.prod_congr rfl
      intro i _
      split_ifs <;> simp
    · rw [Finset.card_eq_one]
      refine ⟨lift d, ?_⟩
      ext e
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨⟨he, hB⟩, hpr⟩
        rw [← hpr]
        exact fiber_nonmono he hB (hpr ▸ hm)
      · rintro rfl
        exact ⟨⟨lift_mem hd.1, PB_lift hd.1 hd.2⟩, pr_lift d⟩
  · intro e he
    simp only [coe_filter, Set.mem_ofPred_eq] at he ⊢
    exact ⟨pr_mem he.1, PB_pr he.2⟩

def H (n : ℕ) : ℕ := ∑ d ∈ WIs n, om d

lemma b_succ (n : ℕ) : b (n+1) + (WIs n).card = b n + H n := by
  rw [b_eq, b_eq, cardB_succ, Finset.sum_ite, H]
  have hW : ((invSeq n).filter PB).filter Mono = WIs n := by
    rw [Finset.filter_filter]
    unfold WIs
    congr 1
    ext d
    exact ⟨fun h => h.2, fun h => ⟨mono_PB h, h⟩⟩
  have hc := Finset.card_filter_add_card_filter_not (s := (invSeq n).filter PB) Mono
  rw [hW] at hc
  rw [hW]
  simp only [sum_const, smul_eq_mul, mul_one]
  omega


def dv {n : ℕ} (d : Fin n → ℕ) (t : ℕ) : ℕ := if h : t < n then d ⟨t, h⟩ else 0

lemma dv_val {n : ℕ} (d : Fin n → ℕ) (i : Fin n) : dv d i.val = d i := by
  simp [dv, i.isLt]

lemma dv_ext {n : ℕ} {d d' : Fin n → ℕ} (h : ∀ t, t < n → dv d t = dv d' t) : d = d' := by
  funext i; rw [← dv_val d i, ← dv_val d' i, h i.val i.isLt]

lemma mono_iff {n : ℕ} (d : Fin n → ℕ) :
    Mono d ↔ ∀ a b, a ≤ b → b < n → dv d a ≤ dv d b := by
  constructor
  · intro h a b hab hb
    have := h ⟨a, by omega⟩ ⟨b, hb⟩ (by rw [Fin.le_def]; exact hab)
    simpa [dv, hb, show a < n by omega] using this
  · intro h i j hij
    rw [← dv_val d i, ← dv_val d j]; exact h _ _ hij j.isLt

lemma inv_iff {n : ℕ} (d : Fin n → ℕ) : d ∈ invSeq n ↔ ∀ t, t < n → dv d t ≤ t := by
  rw [mem_invSeq]
  constructor
  · intro h t ht; have := h ⟨t, ht⟩; simpa [dv, ht] using this
  · intro h i; rw [← dv_val d i]; exact h _ i.isLt

def glue {j k : ℕ} (d1 : Fin j → ℕ) (d2 : Fin k → ℕ) : Fin (j + k + 1) → ℕ :=
  cz (Fin.append d1 (fun t => d2 t + (j + 1)))

lemma dv_glue {j k : ℕ} (d1 : Fin j → ℕ) (d2 : Fin k → ℕ) (t : ℕ) (ht : t < j + k + 1) :
    dv (glue d1 d2) t =
      if t = 0 then 0 else if t ≤ j then dv d1 (t - 1) else dv d2 (t - 1 - j) + (j + 1) := by
  rcases Nat.eq_zero_or_pos t with h0 | h0
  · subst h0; simp [dv, glue]
  · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    have hs : s < j + k := by omega
    have e1 : (⟨s + 1, ht⟩ : Fin (j + k + 1)) = Fin.succ ⟨s, hs⟩ := rfl
    simp only [dv, ht, dite_true, e1, glue, cz, Fin.cons_succ, Nat.add_sub_cancel,
      show s + 1 ≠ 0 by omega, if_false]
    by_cases hsj : s < j
    · have e2 : (⟨s, hs⟩ : Fin (j + k)) = Fin.castAdd k ⟨s, hsj⟩ := rfl
      rw [e2, Fin.append_left]
      simp [hsj, show s + 1 ≤ j by omega]
    · have hk : s - j < k := by omega
      have e2 : (⟨s, hs⟩ : Fin (j + k)) = Fin.natAdd j ⟨s - j, hk⟩ := by
        ext; simp; omega
      rw [e2, Fin.append_right]
      simp [hk, show ¬ s + 1 ≤ j by omega]


def sp1 {j k : ℕ} (d : Fin (j + k + 1) → ℕ) : Fin j → ℕ := fun t => d (Fin.succ (Fin.castAdd k t))

def sp2 {j k : ℕ} (d : Fin (j + k + 1) → ℕ) : Fin k → ℕ :=
  fun t => d (Fin.succ (Fin.natAdd j t)) - (j + 1)

lemma dv_sp1 {j k : ℕ} (d : Fin (j + k + 1) → ℕ) (t : ℕ) (ht : t < j) :
    dv (sp1 (k := k) d) t = dv d (t + 1) := by
  simp only [dv, ht, dite_true, show t + 1 < j + k + 1 by omega, sp1]
  rfl

lemma dv_sp2 {j k : ℕ} (d : Fin (j + k + 1) → ℕ) (t : ℕ) (ht : t < k) :
    dv (sp2 (j := j) d) t = dv d (t + 1 + j) - (j + 1) := by
  simp only [dv, ht, dite_true, show t + 1 + j < j + k + 1 by omega, sp2]
  congr 2
  ext; simp; omega

def Q {m : ℕ} (j : ℕ) (d : Fin (m + 1) → ℕ) : Prop :=
  (∀ i : Fin (m + 1), 1 ≤ i.val → i.val ≤ j → d i < i.val) ∧
    (∀ i : Fin (m + 1), j < i.val → j + 1 ≤ d i)

instance {m j : ℕ} : DecidablePred (Q (m := m) j) := fun d => by unfold Q; infer_instance

lemma Q_iff {m j : ℕ} (d : Fin (m + 1) → ℕ) :
    Q j d ↔ (∀ t, 1 ≤ t → t ≤ j → t < m + 1 → dv d t < t) ∧
      (∀ t, j < t → t < m + 1 → j + 1 ≤ dv d t) := by
  unfold Q
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun t a b c => ?_, fun t a b => ?_⟩
    · have := h1 ⟨t, c⟩ a b; simpa [dv, c] using this
    · have := h2 ⟨t, b⟩ a; simpa [dv, b] using this
  · rintro ⟨h1, h2⟩
    refine ⟨fun i a b => ?_, fun i a => ?_⟩
    · rw [← dv_val d i]; exact h1 _ a b i.isLt
    · rw [← dv_val d i]; exact h2 _ a i.isLt

lemma mem_WIs {n : ℕ} (d : Fin n → ℕ) :
    d ∈ WIs n ↔ (∀ t, t < n → dv d t ≤ t) ∧ (∀ a b, a ≤ b → b < n → dv d a ≤ dv d b) := by
  rw [WIs, mem_filter, inv_iff, mono_iff]

lemma sum_glue {j k : ℕ} (f : (Fin (j + k + 1) → ℕ) → ℕ) :
    ∑ p ∈ WIs j ×ˢ WIs k, f (glue p.1 p.2) = ∑ d ∈ (WIs (j + k + 1)).filter (Q j), f d := by
  apply Finset.sum_nbij' (fun p => glue p.1 p.2) (fun d => (sp1 d, sp2 d))
  · rintro ⟨d1, d2⟩ hp
    simp only [mem_product, mem_WIs] at hp
    obtain ⟨⟨i1, m1⟩, ⟨i2, m2⟩⟩ := hp
    simp only [mem_filter, mem_WIs, Q_iff]
    refine ⟨⟨fun t ht => ?_, fun a b hab hb => ?_⟩, fun t h1 h2 h3 => ?_, fun t h1 h2 => ?_⟩
    · rw [dv_glue _ _ t ht]
      split_ifs
      · omega
      · have := i1 (t - 1) (by omega); omega
      · have := i2 (t - 1 - j) (by omega); omega
    · rw [dv_glue _ _ a (by omega), dv_glue _ _ b hb]
      split_ifs
      all_goals first
        | omega
        | (have := m1 (a - 1) (b - 1) (by omega) (by omega); omega)
        | (have := m2 (a - 1 - j) (b - 1 - j) (by omega) (by omega); omega)
        | (have := i1 (a - 1) (by omega); omega)
    · rw [dv_glue _ _ t h3]
      split_ifs <;> first | omega | (have := i1 (t - 1) (by omega); omega)
    · rw [dv_glue _ _ t h2]
      split_ifs <;> omega
  · intro d hd
    simp only [mem_filter, mem_WIs, Q_iff] at hd
    obtain ⟨⟨hi, hm⟩, q1, q2⟩ := hd
    simp only [mem_product, mem_WIs]
    refine ⟨⟨fun t ht => ?_, fun a b hab hb => ?_⟩, fun t ht => ?_, fun a b hab hb => ?_⟩
    · rw [dv_sp1 _ _ ht]; have := q1 (t + 1) (by omega) (by omega) (by omega); omega
    · rw [dv_sp1 _ _ (by omega), dv_sp1 _ _ hb]; exact hm _ _ (by omega) (by omega)
    · rw [dv_sp2 _ _ ht]; have := hi (t + 1 + j) (by omega); omega
    · rw [dv_sp2 _ _ (by omega), dv_sp2 _ _ hb]
      have := hm (a + 1 + j) (b + 1 + j) (by omega) (by omega); omega
  · rintro ⟨d1, d2⟩ hp
    simp only [Prod.mk.injEq]
    constructor
    · apply dv_ext; intro t ht
      rw [dv_sp1 _ _ ht, dv_glue _ _ _ (by omega)]
      simp [show t + 1 ≤ j by omega]
    · apply dv_ext; intro t ht
      rw [dv_sp2 _ _ ht, dv_glue _ _ _ (by omega)]
      simp only [show t + 1 + j ≠ 0 by omega, show ¬ t + 1 + j ≤ j by omega, if_false]
      rw [show t + 1 + j - 1 - j = t by omega]; omega
  · intro d hd
    simp only [mem_filter, mem_WIs, Q_iff] at hd
    obtain ⟨⟨hi, hm⟩, q1, q2⟩ := hd
    apply dv_ext; intro t ht
    rw [dv_glue _ _ _ ht]
    split_ifs with h0 h1
    · subst h0; have := hi 0 ht; omega
    · rw [dv_sp1 _ _ (by omega)]; congr 1; omega
    · rw [dv_sp2 _ _ (by omega), show t - 1 - j + 1 + j = t by omega]
      have := q2 t (by omega) ht; omega
  · intro p _; rfl


lemma om_glue {j k : ℕ} (d1 : Fin j → ℕ) (d2 : Fin k → ℕ) : om (glue d1 d2) = 2 * om d1 := by
  unfold om
  rw [Fin.prod_univ_succ, Fin.prod_univ_add]
  simp [glue, cz, Fin.cons_succ, Fin.append_left, Fin.append_right]

lemma Q_exists {m : ℕ} {d : Fin (m + 1) → ℕ} (hd : d ∈ WIs (m + 1)) : ∃ j, j ≤ m ∧ Q j d := by
  rw [mem_WIs] at hd
  obtain ⟨hi, hm⟩ := hd
  have hex : ∃ j, j = m ∨ (j + 1 ≤ m ∧ j + 1 ≤ dv d (j + 1)) := ⟨m, Or.inl rfl⟩
  classical
  refine ⟨Nat.find hex, Nat.find_min' hex (Or.inl rfl), ?_⟩
  rw [Q_iff]
  have hs := Nat.find_spec hex
  refine ⟨fun t h1 h2 h3 => ?_, fun t h1 h2 => ?_⟩
  · have := Nat.find_min hex (show t - 1 < Nat.find hex by omega)
    simp only [not_or, not_and, not_le] at this
    have := this.2 (by omega)
    rwa [show t - 1 + 1 = t by omega] at this
  · rcases hs with hs | hs
    · omega
    · have := hm (Nat.find hex + 1) t (by omega) h2; omega

lemma Q_unique {m : ℕ} {d : Fin (m + 1) → ℕ} {j j' : ℕ} (hj' : j' ≤ m)
    (h : Q j d) (h' : Q j' d) (hlt : j < j') : False := by
  rw [Q_iff] at h h'
  have := h'.1 (j + 1) (by omega) (by omega) (by omega)
  have := h.2 (j + 1) (by omega) (by omega)
  omega

lemma sum_part {m : ℕ} (f : (Fin (m + 1) → ℕ) → ℕ) :
    ∑ d ∈ WIs (m + 1), f d = ∑ j ∈ range (m + 1), ∑ d ∈ (WIs (m + 1)).filter (Q j), f d := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  obtain ⟨j0, hj0, hq⟩ := Q_exists hd
  rw [← Finset.sum_filter]
  have : (range (m + 1)).filter (fun j => Q j d) = {j0} := by
    ext j
    simp only [mem_filter, mem_range, mem_singleton]
    constructor
    · rintro ⟨hj, hqj⟩
      rcases lt_trichotomy j j0 with h | h | h
      · exact (Q_unique hj0 hqj hq h).elim
      · exact h
      · exact (Q_unique (by omega) hq hqj h).elim
    · rintro rfl; exact ⟨by omega, hq⟩
  rw [this, Finset.sum_singleton]

lemma card_Q {m j : ℕ} (hj : j ≤ m) :
    ((WIs (m + 1)).filter (Q j)).card = (WIs j).card * (WIs (m - j)).card := by
  obtain ⟨k, rfl⟩ : ∃ k, m = j + k := ⟨m - j, by omega⟩
  rw [show j + k - j = k by omega, ← Finset.card_product, Finset.card_eq_sum_ones,
    Finset.card_eq_sum_ones, ← sum_glue (fun _ => 1)]

lemma om_Q {m j : ℕ} (hj : j ≤ m) :
    ∑ d ∈ (WIs (m + 1)).filter (Q j), om d = 2 * H j * (WIs (m - j)).card := by
  obtain ⟨k, rfl⟩ : ∃ k, m = j + k := ⟨m - j, by omega⟩
  rw [show j + k - j = k by omega, ← sum_glue om]
  simp only [om_glue]
  rw [Finset.sum_product]
  simp only [sum_const, smul_eq_mul, H, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  ring

lemma W_succ (m : ℕ) :
    (WIs (m + 1)).card = ∑ j ∈ range (m + 1), (WIs j).card * (WIs (m - j)).card := by
  rw [Finset.card_eq_sum_ones, sum_part]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← card_Q (by simpa [Nat.lt_succ_iff] using hj), Finset.card_eq_sum_ones]

lemma H_succ (m : ℕ) :
    H (m + 1) = ∑ j ∈ range (m + 1), 2 * H j * (WIs (m - j)).card := by
  rw [H, sum_part]
  apply Finset.sum_congr rfl
  intro j hj
  rw [om_Q (by simpa [Nat.lt_succ_iff] using hj)]

lemma H_eq (m : ℕ) : H m = (m + 1) * (WIs m).card := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | m
    · simp [H, om]
    · rw [H_succ, W_succ]
      have h1 : ∀ j ∈ range (m + 1), 2 * H j * (WIs (m - j)).card =
          (j + 1) * ((WIs j).card * (WIs (m - j)).card) +
            (j + 1) * ((WIs j).card * (WIs (m - j)).card) := by
        intro j hj
        rw [ih j (by simp at hj; omega)]; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
      have h2 : ∑ j ∈ range (m + 1), (j + 1) * ((WIs j).card * (WIs (m - j)).card) =
          ∑ j ∈ range (m + 1), (m - j + 1) * ((WIs j).card * (WIs (m - j)).card) := by
        rw [← Finset.sum_range_reflect]
        apply Finset.sum_congr rfl
        intro j hj
        simp at hj
        rw [show m + 1 - 1 - j = m - j by omega, show m - (m - j) = j by omega]
        ring
      conv_lhs => arg 2; rw [h2]
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      simp at hj
      rw [← add_mul]
      congr 1
      omega

end OMA.P_oeis_a279561

theorem OMA.solution : type_of% @OMA.S_oeis_a279561.main := by
  intro n
  induction n with
  | zero =>
    rw [OMA.P_oeis_a279561.a_eq, OMA.P_oeis_a279561.b_eq]
    congr 1
  | succ n ih =>
    have h1 := OMA.P_oeis_a279561.a_succ n
    have h2 := OMA.P_oeis_a279561.b_succ n
    have h3 := OMA.P_oeis_a279561.H_eq n
    rw [h3] at h2
    rw [h1, ih]
    have : (n + 1) * (OMA.P_oeis_a279561.WIs n).card =
        n * (OMA.P_oeis_a279561.WIs n).card + (OMA.P_oeis_a279561.WIs n).card := by ring
    omega
