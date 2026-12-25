import OMAStatements.S_mo_373954
import Mathlib

namespace OMA_Helpers
open Nat.Partrec Encodable Denumerable OMA.S_mo_373954

/-- size of a code -/
def sz (c : Code) : ℕ := Nat.size (encode c)

theorem sz_comp (a b : Code) (s : ℕ) (ha : sz a ≤ s) (hb : sz b ≤ s) :
    sz (Code.comp a b) ≤ 2 * s + 3 := by
  unfold sz at *
  rw [Nat.size_le] at *
  rw [Code.encodeCode_eq] at *
  have h := Nat.pair_lt_max_add_one_sq a.encodeCode b.encodeCode
  have h2 : max a.encodeCode b.encodeCode + 1 ≤ 2 ^ s := by
    have := max_lt ha hb
    omega
  have h3 := Nat.pow_le_pow_left h2 2
  have h4 : 2 ^ (2 * s + 3) = 8 * (2 ^ s) ^ 2 := by ring
  have h5 : 1 ≤ (2 ^ s) ^ 2 := Nat.one_le_two_pow.trans (by rw [← pow_mul])
  simp only [Code.encodeCode]
  omega

theorem code_of_primrec (f : ℕ → ℕ) (hf : Primrec f) : ∃ c : Code, ∀ n, f n ∈ c.eval n := by
  obtain ⟨c, hc⟩ := Code.exists_code.1 (Partrec.nat_iff.1 hf.to_comp.partrec)
  exact ⟨c, fun n => by rw [hc]; simp⟩

theorem mem_comp {a b : Code} {x y z : ℕ} (hb : y ∈ b.eval x) (ha : z ∈ a.eval y) :
    z ∈ (Code.comp a b).eval x := by
  simp only [Code.eval]
  exact Part.mem_bind hb ha

theorem short_const : ∃ K A : ℕ, ∀ n, 1 ≤ n → ∃ c : Code, n ∈ c.eval 0 ∧
    (sz c + A) ^ 2 ≤ K * n := by
  have hD : ∀ r, ∃ c : Code, ∀ n, 4 * n + r ∈ c.eval n := fun r =>
    code_of_primrec _ (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.id)
      (Primrec.const r))
  choose D hD using hD
  obtain ⟨B, hB⟩ : ∃ B, ∀ r < 4, sz (D r) ≤ B :=
    ⟨sz (D 0) + sz (D 1) + sz (D 2) + sz (D 3), fun r hr => by interval_cases r <;> omega⟩
  obtain ⟨G, hG⟩ : ∃ G, ∀ r < 4, sz (Code.const r) ≤ G :=
    ⟨sz (Code.const 0) + sz (Code.const 1) + sz (Code.const 2) + sz (Code.const 3),
      fun r hr => by interval_cases r <;> omega⟩
  refine ⟨(G + (2 * B + 3)) ^ 2, 2 * B + 3, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases h4 : n < 4
    · refine ⟨Code.const n, by simp, ?_⟩
      have := hG n h4
      calc _ ≤ (G + (2 * B + 3)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ ≤ _ := Nat.le_mul_of_pos_right _ hn
    · obtain ⟨c, hc, hs⟩ := ih (n / 4) (by omega) (by omega)
      refine ⟨Code.comp (D (n % 4)) c, ?_, ?_⟩
      · have := mem_comp hc (hD (n % 4) (n / 4))
        rwa [Nat.div_add_mod] at this
      · have h1 := sz_comp (D (n % 4)) c (B + sz c) (by have := hB (n % 4) (by omega); omega)
          (by omega)
        calc _ ≤ (2 * (sz c + (2 * B + 3))) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ = 4 * (sz c + (2 * B + 3)) ^ 2 := by ring
          _ ≤ 4 * ((G + (2 * B + 3)) ^ 2 * (n / 4)) := Nat.mul_le_mul_left _ hs
          _ = (G + (2 * B + 3)) ^ 2 * (4 * (n / 4)) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

/-- A fixed machine applied to `k` is eventually simple. -/
theorem simple_of_machine (M : Code) : ∃ k₀, ∀ k ≥ k₀, ∀ x, x ∈ M.eval k → Simple k x := by
  obtain ⟨K, A, h⟩ := short_const
  refine ⟨4 * K + 2 * sz M + 10, fun k hk x hx => ?_⟩
  obtain ⟨c, hc, hs⟩ := h k (by omega)
  refine ⟨encode (Code.comp M c), ?_, ?_⟩
  · have h1 := sz_comp M c (max (sz M) (sz c)) (le_max_left _ _) (le_max_right _ _)
    refine le_trans h1 ?_
    have h2 : 2 * sz c + 3 ≤ k := by
      by_contra hcon
      obtain ⟨t, rfl⟩ : ∃ t, k = t + 3 := ⟨k - 3, by omega⟩
      have : (sz c) ^ 2 ≤ K * (t + 3) := le_trans (Nat.pow_le_pow_left (by omega) 2) hs
      have h5 : t < 2 * sz c := by omega
      have h6 : 4 * K + 7 ≤ t := by omega
      nlinarith
    rcases max_cases (sz M) (sz c) with h | h <;> omega
  · rw [Denumerable.ofNat_encode]
    exact mem_comp hc hx

theorem uniformize (P : ℕ → ℕ × ℕ × ℕ × ℕ → Prop) (hP : PrimrecRel P) :
    ∃ M : Code, ∀ k, (∃ w, P k w) → ∃ w, P k w ∧ w.1 ∈ M.eval k := by
  classical
  have h1 : Primrec₂ (fun (k n : ℕ) => if P k (ofNat (ℕ × ℕ × ℕ × ℕ) n) then
      some (ofNat (ℕ × ℕ × ℕ × ℕ) n).1 else none) := by
    have ho : Primrec (fun p : ℕ × ℕ => ofNat (ℕ × ℕ × ℕ × ℕ) p.2) :=
      (Primrec.ofNat _).comp Primrec.snd
    exact Primrec.ite (hP.comp Primrec.fst ho) (Primrec.option_some.comp (Primrec.fst.comp ho))
      (Primrec.const none)
  obtain ⟨M, hM⟩ := Code.exists_code.1 (Partrec.nat_iff.1 (Partrec.rfindOpt h1.to_comp))
  refine ⟨M, fun k ⟨w, hw⟩ => ?_⟩
  rw [hM]
  have hd : (Nat.rfindOpt (fun n => if P k (ofNat (ℕ × ℕ × ℕ × ℕ) n) then
      some (ofNat (ℕ × ℕ × ℕ × ℕ) n).1 else none)).Dom := by
    rw [Nat.rfindOpt_dom]
    refine ⟨encode w, w.1, ?_⟩
    rw [Denumerable.ofNat_encode, if_pos hw]
    rfl
  obtain ⟨x, hx⟩ := Part.dom_iff_mem.1 hd
  obtain ⟨n, hn⟩ := Nat.rfindOpt_spec hx
  split_ifs at hn with hp
  · refine ⟨_, hp, ?_⟩
    simp only [Option.mem_def, Option.some.injEq] at hn
    rw [hn]; exact hx
  · simp at hn

/-- simple numbers found by stage `s` -/
def Q (y : ℕ) (p : ℕ × ℕ) : Prop := ∃ e < p.1, Code.evaln p.2 (ofNat Code e) 0 = some y

theorem Q_prim : PrimrecRel Q := by
  have h : PrimrecRel (fun (e : ℕ) (q : ℕ × ℕ) =>
      Code.evaln q.2 (ofNat Code e) 0 = some q.1) := by
    refine Primrec.eq.comp (Code.primrec_evaln.comp (g := fun p : ℕ × ℕ × ℕ => ((p.2.2, ofNat Code p.1), 0)) ?_)
      (Primrec.option_some.comp (Primrec.fst.comp Primrec.snd))
    exact ((Primrec.snd.comp Primrec.snd).pair ((Primrec.ofNat _).comp Primrec.fst)).pair
      (Primrec.const 0)
  have h2 := h.exists_mem_list
  exact h2.comp (f := fun p : ℕ × ℕ × ℕ => List.range p.2.1) (g := fun p => (p.1, p.2.2))
    (Primrec.list_range.comp (Primrec.fst.comp Primrec.snd))
    (Primrec.fst.pair (Primrec.snd.comp Primrec.snd)) |>.of_eq (fun p => by simp [Q])

open Classical in
/-- list of simple numbers found -/
noncomputable def L (m s : ℕ) : List ℕ := (List.range (m + 1)).filter (fun y => Q y (m, s))

theorem L_prim : Primrec₂ L := by
  classical
  have := (PrimrecRel.listFilter Q_prim).comp
    (Primrec.list_range.comp (Primrec.succ.comp (Primrec.fst (α := ℕ) (β := ℕ)))) Primrec.id
  exact this.of_eq fun p => by simp [L]

theorem pow_prim : Primrec (fun k : ℕ => 2 ^ k) :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.const 2) Primrec.id

theorem Q_simple {k s y : ℕ} (h : Q y (2 ^ k, s)) : Simple k y := by
  obtain ⟨e, he, h⟩ := h
  exact ⟨e, Nat.size_le.2 he, Code.evaln_sound h⟩

theorem simple_Q {k y : ℕ} (h : Simple k y) : ∃ s, ∀ t ≥ s, Q y (2 ^ k, t) := by
  obtain ⟨e, he, h⟩ := h
  obtain ⟨s, hs⟩ := Code.evaln_complete.1 h
  exact ⟨s, fun t ht => ⟨e, Nat.size_le.1 he, Code.evaln_mono ht hs⟩⟩

open Classical in
theorem N_eq (k : ℕ) : N k + ((Finset.range (2 ^ k + 1)).filter (Simple k)).card = 2 ^ k + 1 := by
  have h : N k = ((Finset.range (2 ^ k + 1)).filter (fun x => ¬ Simple k x)).card := by
    rw [N, ← Set.ncard_coe_finset]
    congr 1
    ext x
    simp [Nat.lt_succ_iff]
  rw [h, add_comm, Finset.card_filter_add_card_filter_not, Finset.card_range]

theorem N_pos (k : ℕ) : 1 ≤ N k := by
  classical
  by_contra h
  have h0 := N_eq k
  have hall : ∀ x : ℕ, x ∈ Finset.range (2 ^ k + 1) → Simple k x := by
    have : ((Finset.range (2 ^ k + 1)).filter (Simple k)) = Finset.range (2 ^ k + 1) :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [Finset.card_range]; omega)
    exact Finset.filter_eq_self.1 this
  choose! f hf using hall
  obtain ⟨x, hx, y, hy, hne, hxy⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (2 ^ k + 1)) (t := Finset.range (2 ^ k)) (f := f) (by simp)
    (fun x hx => Finset.mem_coe.2 (Finset.mem_range.2 (Nat.size_le.1 (hf x hx).1)))
  exact hne (Part.mem_unique (hf x hx).2 (hxy ▸ (hf y hy).2))

open Classical in
theorem L_toFinset_sub (k s : ℕ) :
    (L (2 ^ k) s).toFinset ⊆ (Finset.range (2 ^ k + 1)).filter (Simple k) := by
  intro y hy
  simp only [L, List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq] at hy
  exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hy.1, Q_simple hy.2⟩

theorem L_card (m s : ℕ) : (L m s).toFinset.card = (L m s).length :=
  List.toFinset_card_of_nodup (List.nodup_range.filter _)

open Classical in
theorem L_full (k : ℕ) : ∃ s, ∀ t ≥ s,
    (L (2 ^ k) t).toFinset = (Finset.range (2 ^ k + 1)).filter (Simple k) := by
  have h : ∀ y, ∃ s, Simple k y → ∀ t ≥ s, Q y (2 ^ k, t) := fun y => by
    by_cases hy : Simple k y
    · obtain ⟨s, hs⟩ := simple_Q hy; exact ⟨s, fun _ => hs⟩
    · exact ⟨0, fun h => absurd h hy⟩
  choose S hS using h
  refine ⟨(Finset.range (2 ^ k + 1)).sup S, fun t ht => ?_⟩
  refine Finset.Subset.antisymm (L_toFinset_sub k t) fun y hy => ?_
  rw [Finset.mem_filter] at hy
  simp only [L, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
  exact ⟨List.mem_range.2 (Finset.mem_range.1 hy.1), hS y hy.2 t ((Finset.le_sup hy.1).trans ht)⟩

theorem re_stage (p : ℕ × ℕ × ℕ → Prop) (hp : REPred p) :
    ∃ c : Code, ∀ a, p a ↔ ∃ s, ∀ t ≥ s, (Code.evaln t c (encode a)).isSome := by
  obtain ⟨c, hc⟩ := Code.exists_code.1 hp
  refine ⟨c, fun a => ?_⟩
  have h : p a ↔ ∃ x, x ∈ c.eval (encode a) := by
    rw [hc]
    simp only [encodek, Part.coe_some, Part.bind_some]
    simp [Part.mem_assert_iff]
  rw [h]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨s, hs⟩ := Code.evaln_complete.1 hx
    exact ⟨s, fun t ht => Option.isSome_iff_exists.2 ⟨x, Code.evaln_mono ht hs⟩⟩
  · rintro ⟨s, hs⟩
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (hs s le_rfl)
    exact ⟨x, Code.evaln_sound hx⟩

theorem key (T : ℕ → Set (ℕ × ℕ)) (hT : REPred (fun p : ℕ × ℕ × ℕ => (p.2.1, p.2.2) ∈ T p.1)) :
    ∃ k₀, ∀ k ≥ k₀, (∀ l, Sound (T l)) → ∀ l, (k, N k) ∉ T l := by
  classical
  obtain ⟨c, hc⟩ := re_stage _ hT
  let P : ℕ → ℕ × ℕ × ℕ × ℕ → Prop := fun k w =>
    (w.1 < 2 ^ k + 1 ∧ ¬ ∃ y ∈ L (2 ^ k) w.2.2.2, y = w.1) ∧
    (L (2 ^ k) w.2.2.2).length + w.2.2.1 = 2 ^ k + 1 ∧
    (Code.evaln w.2.2.2 c (encode (w.2.1, k, w.2.2.1))).isSome = true
  have hP : PrimrecRel P := by
    have f0 : Primrec (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.1) := Primrec.fst
    have f1 : Primrec (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.1) := Primrec.fst.comp Primrec.snd
    have g2 : Primrec (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2) := Primrec.snd.comp Primrec.snd
    have f2 : Primrec (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1) := Primrec.fst.comp g2
    have g3 : Primrec (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2) := Primrec.snd.comp g2
    have f3 : Primrec (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1) := Primrec.fst.comp g3
    have f4 : Primrec (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2) := Primrec.snd.comp g3
    have m : Primrec (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => 2 ^ p.1) := pow_prim.comp f0
    have m1 : Primrec (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => 2 ^ p.1 + 1) := Primrec.succ.comp m
    have hL : Primrec (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => L (2 ^ p.1) p.2.2.2.2) := L_prim.comp m f4
    have e : PrimrecRel (fun a b : ℕ => a = b) := Primrec.eq
    refine PrimrecPred.and (PrimrecPred.and (Primrec.nat_lt.comp f1 m1)
      (PrimrecPred.not (e.exists_mem_list.comp hL f1))) (PrimrecPred.and
        (Primrec.eq.comp (Primrec.nat_add.comp (Primrec.list_length.comp hL) f3) m1)
        (Primrec.eq.comp (Primrec.option_isSome.comp (Code.primrec_evaln.comp
          (g := fun p : ℕ × ℕ × ℕ × ℕ × ℕ => ((p.2.2.2.2, c), encode (p.2.2.1, p.1, p.2.2.2.1))) ?_))
          (Primrec.const true)))
    exact (f4.pair (Primrec.const c)).pair (Primrec.encode.comp (f2.pair (f0.pair f3)))
  obtain ⟨M, hM⟩ := uniformize P hP
  obtain ⟨k₀, hk₀⟩ := simple_of_machine M
  refine ⟨k₀, fun k hk hs l hl => ?_⟩
  have hNe := N_eq k
  have hex : ∃ w, P k w := by
    obtain ⟨s1, h1⟩ := L_full k
    obtain ⟨s2, h2⟩ := (hc (l, k, N k)).1 hl
    have hx : ∃ x, x < 2 ^ k + 1 ∧ ¬ Simple k x := by
      by_contra hcon
      push Not at hcon
      have := N_pos k
      rw [Finset.filter_true_of_mem (fun x hx => hcon x (Finset.mem_range.1 hx)),
        Finset.card_range] at hNe
      omega
    obtain ⟨x, hx, hns⟩ := hx
    have hf := h1 (max s1 s2) (le_max_left _ _)
    refine ⟨(x, l, N k, max s1 s2), ⟨hx, ?_⟩, ?_, h2 _ (le_max_right _ _)⟩
    · rintro ⟨y, hy, rfl⟩
      have := L_toFinset_sub k _ (List.mem_toFinset.2 hy)
      exact hns (Finset.mem_filter.1 this).2
    · show (L (2 ^ k) (max s1 s2)).length + N k = _
      rw [← L_card, hf]; omega
  obtain ⟨⟨x, l', j, s⟩, ⟨⟨hx, hxL⟩, hlen, hev⟩, hxM⟩ := hM k hex
  have hsimp := hk₀ k hk x hxM
  have hj : (k, j) ∈ T l' := by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hev
    exact (hc (l', k, j)).2 ⟨s, fun t ht =>
      Option.isSome_iff_exists.2 ⟨y, Code.evaln_mono ht hy⟩⟩
  have hjN := hs l' k j hj
  dsimp only at hx hxL hlen
  have hEq := Finset.eq_of_subset_of_card_le (L_toFinset_sub k s) (by rw [L_card]; omega)
  have : x ∈ (L (2 ^ k) s).toFinset := by
    rw [hEq]; exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hx, hsimp⟩
  exact hxL ⟨x, List.mem_toFinset.1 this, rfl⟩

end OMA_Helpers

open OMA.S_mo_373954 in
theorem OMA.solution : type_of% @OMA.S_mo_373954.main := by
  refine ⟨OMA_Helpers.N_pos, fun T hT => ?_, fun k => ?_⟩
  · obtain ⟨k₀, h⟩ := OMA_Helpers.key T hT
    refine ⟨k₀, fun k hk => ⟨?_, h k hk, ?_⟩⟩
    · rintro ⟨l, hl⟩
      by_contra hcon
      push Not at hcon
      exact h k hk hcon l hl
    · intro h0 hstep
      by_contra hcon
      push Not at hcon
      have hl : ∀ l, l + 1 ≤ N k → (k, l + 1) ∈ T l := by
        intro l
        induction l with
        | zero => exact fun _ => h0
        | succ l ih => exact fun hle => hstep l (ih (by omega)) (by omega)
      have h1 := OMA_Helpers.N_pos k
      have h2 := hl (N k - 1) (by omega)
      rw [Nat.sub_add_cancel h1] at h2
      exact h k hk hcon _ h2
  · refine ⟨{(k, N k)}, ?_, ?_, rfl⟩
    · have : PrimrecPred (fun p : ℕ × ℕ => p = (k, N k)) :=
        Primrec.eq.comp Primrec.id (Primrec.const _)
      exact this.computablePred.to_re
    · intro k' j hj
      have hj' : (k', j) = (k, N k) := hj
      simp only [Prod.mk.injEq] at hj'
      rw [hj'.1, hj'.2]
