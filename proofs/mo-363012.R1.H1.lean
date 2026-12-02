import OMAReductions.R_mo_363012_R1
import Mathlib

/-! Windows of bounded length contain few twin-prime starts.

For x ≥ 30 every twin-prime start n = x + 1 + o in a window (x, x + L] satisfies
gcd(n, q) = gcd(n + 2, q) = 1 for q = 30, 7, 11, 13, 17, 19, and these conditions only depend
on x modulo 30·7·11·13·17·19. A branching sieve over these residues (refined one modulus at a
time, stopping as soon as at most b candidates survive) shows that every window of length L
contains at most b twin-prime starts, where (L, b) runs over the lengths just before each new
twin-prime start up to 390. For x < 30 the windows are counted directly. Comparing with
π₂(y) gives π₂(x + y) ≤ π₂(x) + π₂(y) + 1 for 2 ≤ y ≤ 390. -/

namespace M363
open OMA.S_mo_363012

def tw (n : ℕ) : Prop := n.Prime ∧ (n + 2).Prime

instance : DecidablePred tw := fun n => by unfold tw; infer_instance

lemma pi2_succ (n : ℕ) : pi2 (n + 1) = pi2 n + if tw (n + 1) then 1 else 0 := by
  unfold pi2
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases h : tw (n + 1)
  · have h' : (n + 1).Prime ∧ (n + 1 + 2).Prime := h
    simp [tw, h', Finset.mem_filter]
  · have h' : ¬ ((n + 1).Prime ∧ (n + 1 + 2).Prime) := h
    simp [tw, h']

lemma pi2_mono : Monotone pi2 := by
  apply monotone_nat_of_le_succ
  intro n
  rw [pi2_succ]
  omega

/-- Number of twin-prime starts in the window `(x, x + L]`. -/
def cnt (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | L + 1 => cnt x L + if tw (x + 1 + L) then 1 else 0

lemma pi2_add (x L : ℕ) : pi2 (x + L) = pi2 x + cnt x L := by
  induction L with
  | zero => simp [cnt]
  | succ L ih =>
    rw [show x + (L + 1) = (x + L) + 1 by ring, pi2_succ, ih, cnt,
      show x + L + 1 = x + 1 + L by ring]
    ring

lemma cnt_eq (x L : ℕ) :
    cnt x L = ((Finset.range L).filter (fun o => tw (x + 1 + o))).card := by
  induction L with
  | zero => simp [cnt]
  | succ L ih =>
    rw [cnt, ih, Finset.range_add_one, Finset.filter_insert]
    by_cases h : tw (x + 1 + L)
    · rw [if_pos h, if_pos h, Finset.card_insert_of_notMem]
      simp
    · rw [if_neg h, if_neg h]
      simp

/-- Keep the offsets `o` for which `s + o` and `s + o + 2` are coprime to `q`. -/
def filt (q s : ℕ) (l : List ℕ) : List ℕ :=
  l.filter (fun o => Nat.gcd (s + o) q == 1 && Nat.gcd (s + o + 2) q == 1)

/-- Branching sieve: `r` is the residue of `x` modulo `M`, `alive` the surviving offsets. -/
def chk (b : ℕ) : List ℕ → ℕ → ℕ → List ℕ → Bool
  | [], _, _, alive => decide (alive.length ≤ b)
  | q :: qs, M, r, alive => decide (alive.length ≤ b) ||
      (List.range q).all fun j => chk b qs (M * q) (r + M * j) (filt q ((r + M * j + 1) % q) alive)

lemma gcd_ok {n q t : ℕ} (hn : n.Prime) (hq0 : 0 < q) (hq : q < n) (hmod : n % q = t % q) :
    Nat.gcd t q = 1 := by
  rw [Nat.gcd_comm, Nat.gcd_rec, ← hmod, ← Nat.gcd_rec]
  have : Nat.Coprime n q := by
    rw [Nat.Prime.coprime_iff_not_dvd hn]
    intro h
    have := Nat.le_of_dvd hq0 h
    omega
  exact Nat.Coprime.symm this

lemma modlem (x R q K t : ℕ) (hx : x = R + q * K) : (x + 1 + t) % q = ((R + 1) % q + t) % q := by
  rw [Nat.mod_add_mod, hx, show R + q * K + 1 + t = R + 1 + t + q * K by ring,
    Nat.add_mul_mod_self_left]

lemma leaf (b : ℕ) (alive : List ℕ) (x L : ℕ) (h : alive.length ≤ b)
    (ha : ∀ o < L, tw (x + 1 + o) → o ∈ alive) : cnt x L ≤ b := by
  rw [cnt_eq]
  calc _ ≤ alive.toFinset.card := by
        apply Finset.card_le_card
        intro o ho
        simp only [Finset.mem_filter, Finset.mem_range] at ho
        exact List.mem_toFinset.2 (ha o ho.1 ho.2)
    _ ≤ alive.length := List.toFinset_card_le _
    _ ≤ b := h

theorem sound (b : ℕ) : ∀ (qs : List ℕ) (M r : ℕ) (alive : List ℕ) (x L : ℕ),
    chk b qs M r alive = true → 0 < M → x % M = r → (∀ q ∈ qs, 0 < q ∧ q < x + 1) →
    (∀ o < L, tw (x + 1 + o) → o ∈ alive) → cnt x L ≤ b := by
  intro qs
  induction qs with
  | nil =>
    intro M r alive x L h _ _ _ ha
    simp only [chk, decide_eq_true_eq] at h
    exact leaf b alive x L h ha
  | cons q qs ih =>
    intro M r alive x L h hM hr hq ha
    simp only [chk, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
    rcases h with h | h
    · exact leaf b alive x L h ha
    have hq0 : 0 < q := (hq q (by simp)).1
    have hqx : q < x + 1 := (hq q (by simp)).2
    set j := x / M % q with hjdef
    have hj : j < q := Nat.mod_lt _ hq0
    have hR : x % (M * q) = r + M * j := by rw [Nat.mod_mul, hr]
    refine ih (M * q) (r + M * j) _ x L (h j hj) (Nat.mul_pos hM hq0) hR
      (fun q' hq' => hq q' (by simp [hq'])) ?_
    intro o ho ht
    have hx : x = (r + M * j) + q * (M * (x / (M * q))) := by
      have := Nat.mod_add_div x (M * q)
      rw [hR] at this
      rw [show q * (M * (x / (M * q))) = M * q * (x / (M * q)) by ring]
      omega
    unfold filt
    rw [List.mem_filter]
    refine ⟨ha o ho ht, ?_⟩
    simp only [Bool.and_eq_true, beq_iff_eq]
    constructor
    · exact gcd_ok ht.1 hq0 (by omega) (modlem x _ q _ o hx)
    · have := modlem x _ q _ (o + 2) hx
      rw [show x + 1 + (o + 2) = x + 1 + o + 2 by ring,
        show (r + M * j + 1) % q + (o + 2) = (r + M * j + 1) % q + o + 2 by ring] at this
      exact gcd_ok ht.2 hq0 (by omega) this

/-- Values of `pi2 n` for `n ≤ 420`. -/
def T : List ℕ := [0, 0, 0, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22]

theorem tab : ∀ n < 420, T.getD (n + 1) 0 = T.getD n 0 + if tw (n + 1) then 1 else 0 := by
  decide +kernel

theorem pi2_tab : ∀ n ≤ 420, pi2 n = T.getD n 0 := by
  intro n
  induction n with
  | zero => intro _; decide +kernel
  | succ n ih =>
    intro hn
    rw [pi2_succ, ih (by omega), tab n (by omega)]

abbrev QS : List ℕ := [7, 11, 13, 17, 19]

theorem sound_top (b L x : ℕ) (hx : 30 ≤ x)
    (h : ∀ j < 30, chk b QS 30 j (filt 30 ((j + 1) % 30) (List.range L)) = true) :
    cnt x L ≤ b := by
  apply sound b (30 :: QS) 1 0 (List.range L) x L _ (by norm_num) (Nat.mod_one x)
  · intro q hq
    simp only [QS, List.mem_cons, List.not_mem_nil, or_false] at hq
    omega
  · intro o ho _
    simpa using ho
  · show (decide ((List.range L).length ≤ b) || (List.range 30).all fun j =>
      chk b QS (1 * 30) (0 + 1 * j) (filt 30 ((0 + 1 * j + 1) % 30) (List.range L))) = true
    simp only [one_mul, zero_add]
    rw [Bool.or_eq_true]
    right
    rw [List.all_eq_true]
    intro j hj
    exact h j (List.mem_range.1 hj)

theorem small2 : ∀ x < 30, T.getD (x + 2) 0 ≤ T.getD x 0 + 1 := by decide +kernel

theorem small4 : ∀ x < 30, T.getD (x + 4) 0 ≤ T.getD x 0 + 2 := by decide +kernel

theorem small10 : ∀ x < 30, T.getD (x + 10) 0 ≤ T.getD x 0 + 3 := by decide +kernel

theorem small16 : ∀ x < 30, T.getD (x + 16) 0 ≤ T.getD x 0 + 4 := by decide +kernel

theorem small28 : ∀ x < 30, T.getD (x + 28) 0 ≤ T.getD x 0 + 5 := by decide +kernel

theorem small40 : ∀ x < 30, T.getD (x + 40) 0 ≤ T.getD x 0 + 6 := by decide +kernel

theorem small58 : ∀ x < 30, T.getD (x + 58) 0 ≤ T.getD x 0 + 7 := by decide +kernel

theorem small70 : ∀ x < 30, T.getD (x + 70) 0 ≤ T.getD x 0 + 8 := by decide +kernel

theorem small100 : ∀ x < 30, T.getD (x + 100) 0 ≤ T.getD x 0 + 9 := by decide +kernel

theorem small106 : ∀ x < 30, T.getD (x + 106) 0 ≤ T.getD x 0 + 10 := by decide +kernel

theorem small136 : ∀ x < 30, T.getD (x + 136) 0 ≤ T.getD x 0 + 11 := by decide +kernel

theorem small148 : ∀ x < 30, T.getD (x + 148) 0 ≤ T.getD x 0 + 12 := by decide +kernel

theorem small178 : ∀ x < 30, T.getD (x + 178) 0 ≤ T.getD x 0 + 13 := by decide +kernel

theorem small190 : ∀ x < 30, T.getD (x + 190) 0 ≤ T.getD x 0 + 14 := by decide +kernel

theorem small196 : ∀ x < 30, T.getD (x + 196) 0 ≤ T.getD x 0 + 15 := by decide +kernel

theorem small226 : ∀ x < 30, T.getD (x + 226) 0 ≤ T.getD x 0 + 16 := by decide +kernel

theorem small238 : ∀ x < 30, T.getD (x + 238) 0 ≤ T.getD x 0 + 17 := by decide +kernel

theorem small268 : ∀ x < 30, T.getD (x + 268) 0 ≤ T.getD x 0 + 18 := by decide +kernel

theorem small280 : ∀ x < 30, T.getD (x + 280) 0 ≤ T.getD x 0 + 19 := by decide +kernel

theorem small310 : ∀ x < 30, T.getD (x + 310) 0 ≤ T.getD x 0 + 20 := by decide +kernel

theorem small346 : ∀ x < 30, T.getD (x + 346) 0 ≤ T.getD x 0 + 21 := by decide +kernel

theorem small390 : ∀ x < 30, T.getD (x + 390) 0 ≤ T.getD x 0 + 22 := by decide +kernel

theorem c2_0 : ∀ j < 30, chk 1 QS 30 j (filt 30 ((j + 1) % 30) (List.range 2)) = true := by
  decide +kernel

theorem F2 (x : ℕ) (_hx : 2 ≤ x) : pi2 (x + 2) ≤ pi2 x + 1 := by
  rcases Nat.lt_or_ge x 30 with h | h
  · have := small2 x h
    rw [pi2_tab (x + 2) (by omega), pi2_tab x (by omega)]; omega
  rw [pi2_add]
  have := sound_top 1 2 x h (by
    intro j hj
    exact c2_0 j hj
  )
  omega

theorem c4_0 : ∀ j < 30, chk 2 QS 30 j (filt 30 ((j + 1) % 30) (List.range 4)) = true := by
  decide +kernel

theorem F4 (x : ℕ) (_hx : 2 ≤ x) : pi2 (x + 4) ≤ pi2 x + 2 := by
  rcases Nat.lt_or_ge x 30 with h | h
  · have := small4 x h
    rw [pi2_tab (x + 4) (by omega), pi2_tab x (by omega)]; omega
  rw [pi2_add]
  have := sound_top 2 4 x h (by
    intro j hj
    exact c4_0 j hj
  )
  omega

theorem c10_0 : ∀ j < 30, chk 3 QS 30 j (filt 30 ((j + 1) % 30) (List.range 10)) = true := by
  decide +kernel

theorem F10 (x : ℕ) (_hx : 2 ≤ x) : pi2 (x + 10) ≤ pi2 x + 3 := by
  rcases Nat.lt_or_ge x 30 with h | h
  · have := small10 x h
    rw [pi2_tab (x + 10) (by omega), pi2_tab x (by omega)]; omega
  rw [pi2_add]
  have := sound_top 3 10 x h (by
    intro j hj
    exact c10_0 j hj
  )
  omega

theorem c16_0 : ∀ j < 30, chk 4 QS 30 j (filt 30 ((j + 1) % 30) (List.range 16)) = true := by
  decide +kernel

theorem F16 (x : ℕ) (_hx : 2 ≤ x) : pi2 (x + 16) ≤ pi2 x + 4 := by
  rcases Nat.lt_or_ge x 30 with h | h
  · have := small16 x h
    rw [pi2_tab (x + 16) (by omega), pi2_tab x (by omega)]; omega
  rw [pi2_add]
  have := sound_top 4 16 x h (by
    intro j hj
    exact c16_0 j hj
  )
  omega

theorem c28_0 : ∀ j < 30, chk 5 QS 30 j (filt 30 ((j + 1) % 30) (List.range 28)) = true := by
  decide +kernel

theorem F28 (x : ℕ) (_hx : 2 ≤ x) : pi2 (x + 28) ≤ pi2 x + 5 := by
  rcases Nat.lt_or_ge x 30 with h | h
  · have := small28 x h
    rw [pi2_tab (x + 28) (by omega), pi2_tab x (by omega)]; omega
  rw [pi2_add]
  have := sound_top 5 28 x h (by
    intro j hj
    exact c28_0 j hj
  )
  omega

theorem c40_0 : ∀ j < 30, chk 6 QS 30 j (filt 30 ((j + 1) % 30) (List.range 40)) = true := by
  decide +kernel

theorem F40 (x : ℕ) (_hx : 2 ≤ x) : pi2 (x + 40) ≤ pi2 x + 6 := by
  rcases Nat.lt_or_ge x 30 with h | h
  · have := small40 x h
    rw [pi2_tab (x + 40) (by omega), pi2_tab x (by omega)]; omega
  rw [pi2_add]
  have := sound_top 6 40 x h (by
    intro j hj
    exact c40_0 j hj
  )
  omega

theorem c58_0 : ∀ j < 30, chk 7 QS 30 j (filt 30 ((j + 1) % 30) (List.range 58)) = true := by
  decide +kernel

theorem F58 (x : ℕ) (_hx : 2 ≤ x) : pi2 (x + 58) ≤ pi2 x + 7 := by
  rcases Nat.lt_or_ge x 30 with h | h
  · have := small58 x h
    rw [pi2_tab (x + 58) (by omega), pi2_tab x (by omega)]; omega
  rw [pi2_add]
  have := sound_top 7 58 x h (by
    intro j hj
    exact c58_0 j hj
  )
  omega

theorem c70_0 : ∀ j < 30, chk 8 QS 30 j (filt 30 ((j + 1) % 30) (List.range 70)) = true := by
  decide +kernel

theorem F70 (x : ℕ) (_hx : 2 ≤ x) : pi2 (x + 70) ≤ pi2 x + 8 := by
  rcases Nat.lt_or_ge x 30 with h | h
  · have := small70 x h
    rw [pi2_tab (x + 70) (by omega), pi2_tab x (by omega)]; omega
  rw [pi2_add]
  have := sound_top 8 70 x h (by
    intro j hj
    exact c70_0 j hj
  )
  omega

theorem c100_0 : ∀ j < 30, chk 9 QS 30 j (filt 30 ((j + 1) % 30) (List.range 100)) = true := by
  decide +kernel

theorem F100 (x : ℕ) (_hx : 2 ≤ x) : pi2 (x + 100) ≤ pi2 x + 9 := by
  rcases Nat.lt_or_ge x 30 with h | h
  · have := small100 x h
    rw [pi2_tab (x + 100) (by omega), pi2_tab x (by omega)]; omega
  rw [pi2_add]
  have := sound_top 9 100 x h (by
    intro j hj
    exact c100_0 j hj
  )
  omega

theorem c106_0 : ∀ j < 30, chk 10 QS 30 j (filt 30 ((j + 1) % 30) (List.range 106)) = true := by
  decide +kernel

theorem F106 (x : ℕ) (_hx : 2 ≤ x) : pi2 (x + 106) ≤ pi2 x + 10 := by
  rcases Nat.lt_or_ge x 30 with h | h
  · have := small106 x h
    rw [pi2_tab (x + 106) (by omega), pi2_tab x (by omega)]; omega
  rw [pi2_add]
  have := sound_top 10 106 x h (by
    intro j hj
    exact c106_0 j hj
  )
  omega

theorem c136_0 : ∀ j < 30, chk 11 QS 30 j (filt 30 ((j + 1) % 30) (List.range 136)) = true := by
  decide +kernel

theorem F136 (x : ℕ) (_hx : 2 ≤ x) : pi2 (x + 136) ≤ pi2 x + 11 := by
  rcases Nat.lt_or_ge x 30 with h | h
  · have := small136 x h
    rw [pi2_tab (x + 136) (by omega), pi2_tab x (by omega)]; omega
  rw [pi2_add]
  have := sound_top 11 136 x h (by
    intro j hj
    exact c136_0 j hj
  )
  omega

theorem c148_0 : ∀ j < 30, chk 12 QS 30 j (filt 30 ((j + 1) % 30) (List.range 148)) = true := by
  decide +kernel

theorem F148 (x : ℕ) (_hx : 2 ≤ x) : pi2 (x + 148) ≤ pi2 x + 12 := by
  rcases Nat.lt_or_ge x 30 with h | h
  · have := small148 x h
    rw [pi2_tab (x + 148) (by omega), pi2_tab x (by omega)]; omega
  rw [pi2_add]
  have := sound_top 12 148 x h (by
    intro j hj
    exact c148_0 j hj
  )
  omega

theorem c178_0 : ∀ j < 30, chk 13 QS 30 j (filt 30 ((j + 1) % 30) (List.range 178)) = true := by
  decide +kernel

theorem F178 (x : ℕ) (_hx : 2 ≤ x) : pi2 (x + 178) ≤ pi2 x + 13 := by
  rcases Nat.lt_or_ge x 30 with h | h
  · have := small178 x h
    rw [pi2_tab (x + 178) (by omega), pi2_tab x (by omega)]; omega
  rw [pi2_add]
  have := sound_top 13 178 x h (by
    intro j hj
    exact c178_0 j hj
  )
  omega

theorem c190_0 : ∀ j < 30, chk 14 QS 30 j (filt 30 ((j + 1) % 30) (List.range 190)) = true := by
  decide +kernel

theorem F190 (x : ℕ) (_hx : 2 ≤ x) : pi2 (x + 190) ≤ pi2 x + 14 := by
  rcases Nat.lt_or_ge x 30 with h | h
  · have := small190 x h
    rw [pi2_tab (x + 190) (by omega), pi2_tab x (by omega)]; omega
  rw [pi2_add]
  have := sound_top 14 190 x h (by
    intro j hj
    exact c190_0 j hj
  )
  omega

theorem c196_0 : ∀ j < 30, chk 15 QS 30 j (filt 30 ((j + 1) % 30) (List.range 196)) = true := by
  decide +kernel

theorem F196 (x : ℕ) (_hx : 2 ≤ x) : pi2 (x + 196) ≤ pi2 x + 15 := by
  rcases Nat.lt_or_ge x 30 with h | h
  · have := small196 x h
    rw [pi2_tab (x + 196) (by omega), pi2_tab x (by omega)]; omega
  rw [pi2_add]
  have := sound_top 15 196 x h (by
    intro j hj
    exact c196_0 j hj
  )
  omega

theorem c226_0 : ∀ j < 30, chk 16 QS 30 j (filt 30 ((j + 1) % 30) (List.range 226)) = true := by
  decide +kernel

theorem F226 (x : ℕ) (_hx : 2 ≤ x) : pi2 (x + 226) ≤ pi2 x + 16 := by
  rcases Nat.lt_or_ge x 30 with h | h
  · have := small226 x h
    rw [pi2_tab (x + 226) (by omega), pi2_tab x (by omega)]; omega
  rw [pi2_add]
  have := sound_top 16 226 x h (by
    intro j hj
    exact c226_0 j hj
  )
  omega

theorem c238_0 : ∀ j < 30, chk 17 QS 30 j (filt 30 ((j + 1) % 30) (List.range 238)) = true := by
  decide +kernel

theorem F238 (x : ℕ) (_hx : 2 ≤ x) : pi2 (x + 238) ≤ pi2 x + 17 := by
  rcases Nat.lt_or_ge x 30 with h | h
  · have := small238 x h
    rw [pi2_tab (x + 238) (by omega), pi2_tab x (by omega)]; omega
  rw [pi2_add]
  have := sound_top 17 238 x h (by
    intro j hj
    exact c238_0 j hj
  )
  omega

theorem c268_0 : ∀ j < 10, chk 18 QS 30 j (filt 30 ((j + 1) % 30) (List.range 268)) = true := by
  decide +kernel

theorem c268_10 : ∀ j < 10, chk 18 QS 30 (j + 10) (filt 30 (((j + 10) + 1) % 30) (List.range 268)) = true := by
  decide +kernel

theorem c268_20 : ∀ j < 10, chk 18 QS 30 (j + 20) (filt 30 (((j + 20) + 1) % 30) (List.range 268)) = true := by
  decide +kernel

theorem F268 (x : ℕ) (_hx : 2 ≤ x) : pi2 (x + 268) ≤ pi2 x + 18 := by
  rcases Nat.lt_or_ge x 30 with h | h
  · have := small268 x h
    rw [pi2_tab (x + 268) (by omega), pi2_tab x (by omega)]; omega
  rw [pi2_add]
  have := sound_top 18 268 x h (by
    intro j hj
    by_cases h0 : j < 10
    · exact c268_0 j (by omega)
    by_cases h1 : j < 20
    · have := c268_10 (j - 10) (by omega)
      rwa [show j - 10 + 10 = j by omega] at this
    have := c268_20 (j - 20) (by omega)
    rwa [show j - 20 + 20 = j by omega] at this
  )
  omega

theorem c280_0 : ∀ j < 10, chk 19 QS 30 j (filt 30 ((j + 1) % 30) (List.range 280)) = true := by
  decide +kernel

theorem c280_10 : ∀ j < 10, chk 19 QS 30 (j + 10) (filt 30 (((j + 10) + 1) % 30) (List.range 280)) = true := by
  decide +kernel

theorem c280_20 : ∀ j < 10, chk 19 QS 30 (j + 20) (filt 30 (((j + 20) + 1) % 30) (List.range 280)) = true := by
  decide +kernel

theorem F280 (x : ℕ) (_hx : 2 ≤ x) : pi2 (x + 280) ≤ pi2 x + 19 := by
  rcases Nat.lt_or_ge x 30 with h | h
  · have := small280 x h
    rw [pi2_tab (x + 280) (by omega), pi2_tab x (by omega)]; omega
  rw [pi2_add]
  have := sound_top 19 280 x h (by
    intro j hj
    by_cases h0 : j < 10
    · exact c280_0 j (by omega)
    by_cases h1 : j < 20
    · have := c280_10 (j - 10) (by omega)
      rwa [show j - 10 + 10 = j by omega] at this
    have := c280_20 (j - 20) (by omega)
    rwa [show j - 20 + 20 = j by omega] at this
  )
  omega

theorem c310_0 : ∀ j < 10, chk 20 QS 30 j (filt 30 ((j + 1) % 30) (List.range 310)) = true := by
  decide +kernel

theorem c310_10 : ∀ j < 10, chk 20 QS 30 (j + 10) (filt 30 (((j + 10) + 1) % 30) (List.range 310)) = true := by
  decide +kernel

theorem c310_20 : ∀ j < 10, chk 20 QS 30 (j + 20) (filt 30 (((j + 20) + 1) % 30) (List.range 310)) = true := by
  decide +kernel

theorem F310 (x : ℕ) (_hx : 2 ≤ x) : pi2 (x + 310) ≤ pi2 x + 20 := by
  rcases Nat.lt_or_ge x 30 with h | h
  · have := small310 x h
    rw [pi2_tab (x + 310) (by omega), pi2_tab x (by omega)]; omega
  rw [pi2_add]
  have := sound_top 20 310 x h (by
    intro j hj
    by_cases h0 : j < 10
    · exact c310_0 j (by omega)
    by_cases h1 : j < 20
    · have := c310_10 (j - 10) (by omega)
      rwa [show j - 10 + 10 = j by omega] at this
    have := c310_20 (j - 20) (by omega)
    rwa [show j - 20 + 20 = j by omega] at this
  )
  omega

theorem c346_0 : ∀ j < 10, chk 21 QS 30 j (filt 30 ((j + 1) % 30) (List.range 346)) = true := by
  decide +kernel

theorem c346_10 : ∀ j < 10, chk 21 QS 30 (j + 10) (filt 30 (((j + 10) + 1) % 30) (List.range 346)) = true := by
  decide +kernel

theorem c346_20 : ∀ j < 10, chk 21 QS 30 (j + 20) (filt 30 (((j + 20) + 1) % 30) (List.range 346)) = true := by
  decide +kernel

theorem F346 (x : ℕ) (_hx : 2 ≤ x) : pi2 (x + 346) ≤ pi2 x + 21 := by
  rcases Nat.lt_or_ge x 30 with h | h
  · have := small346 x h
    rw [pi2_tab (x + 346) (by omega), pi2_tab x (by omega)]; omega
  rw [pi2_add]
  have := sound_top 21 346 x h (by
    intro j hj
    by_cases h0 : j < 10
    · exact c346_0 j (by omega)
    by_cases h1 : j < 20
    · have := c346_10 (j - 10) (by omega)
      rwa [show j - 10 + 10 = j by omega] at this
    have := c346_20 (j - 20) (by omega)
    rwa [show j - 20 + 20 = j by omega] at this
  )
  omega

theorem c390_0 : ∀ j < 5, chk 22 QS 30 j (filt 30 ((j + 1) % 30) (List.range 390)) = true := by
  decide +kernel

theorem c390_5 : ∀ j < 5, chk 22 QS 30 (j + 5) (filt 30 (((j + 5) + 1) % 30) (List.range 390)) = true := by
  decide +kernel

theorem c390_10 : ∀ j < 5, chk 22 QS 30 (j + 10) (filt 30 (((j + 10) + 1) % 30) (List.range 390)) = true := by
  decide +kernel

theorem c390_15 : ∀ j < 5, chk 22 QS 30 (j + 15) (filt 30 (((j + 15) + 1) % 30) (List.range 390)) = true := by
  decide +kernel

theorem c390_20 : ∀ j < 5, chk 22 QS 30 (j + 20) (filt 30 (((j + 20) + 1) % 30) (List.range 390)) = true := by
  decide +kernel

theorem c390_25 : ∀ j < 5, chk 22 QS 30 (j + 25) (filt 30 (((j + 25) + 1) % 30) (List.range 390)) = true := by
  decide +kernel

theorem F390 (x : ℕ) (_hx : 2 ≤ x) : pi2 (x + 390) ≤ pi2 x + 22 := by
  rcases Nat.lt_or_ge x 30 with h | h
  · have := small390 x h
    rw [pi2_tab (x + 390) (by omega), pi2_tab x (by omega)]; omega
  rw [pi2_add]
  have := sound_top 22 390 x h (by
    intro j hj
    by_cases h0 : j < 5
    · exact c390_0 j (by omega)
    by_cases h1 : j < 10
    · have := c390_5 (j - 5) (by omega)
      rwa [show j - 5 + 5 = j by omega] at this
    by_cases h2 : j < 15
    · have := c390_10 (j - 10) (by omega)
      rwa [show j - 10 + 10 = j by omega] at this
    by_cases h3 : j < 20
    · have := c390_15 (j - 15) (by omega)
      rwa [show j - 15 + 15 = j by omega] at this
    by_cases h4 : j < 25
    · have := c390_20 (j - 20) (by omega)
      rwa [show j - 20 + 20 = j by omega] at this
    have := c390_25 (j - 25) (by omega)
    rwa [show j - 25 + 25 = j by omega] at this
  )
  omega

def tg : List (ℕ × ℕ × ℕ) := [(2, 2, 1), (3, 4, 2), (5, 10, 3), (11, 16, 4), (17, 28, 5), (29, 40, 6), (41, 58, 7), (59, 70, 8), (71, 100, 9), (101, 106, 10), (107, 136, 11), (137, 148, 12), (149, 178, 13), (179, 190, 14), (191, 196, 15), (197, 226, 16), (227, 238, 17), (239, 268, 18), (269, 280, 19), (281, 310, 20), (311, 346, 21), (347, 390, 22)]

theorem ycover : ∀ y < 391, 2 ≤ y → ∃ e ∈ tg, e.1 ≤ y ∧ y ≤ e.2.1 := by decide +kernel

theorem allF : ∀ e ∈ tg, e.2.2 ≤ pi2 e.1 + 1 ∧ ∀ x, 2 ≤ x → pi2 (x + e.2.1) ≤ pi2 x + e.2.2 := by
  intro e he
  simp only [tg, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨?_, F2⟩
    show 1 ≤ pi2 2 + 1
    rw [pi2_tab 2 (by norm_num)]
    decide +kernel
  · refine ⟨?_, F4⟩
    show 2 ≤ pi2 3 + 1
    rw [pi2_tab 3 (by norm_num)]
    decide +kernel
  · refine ⟨?_, F10⟩
    show 3 ≤ pi2 5 + 1
    rw [pi2_tab 5 (by norm_num)]
    decide +kernel
  · refine ⟨?_, F16⟩
    show 4 ≤ pi2 11 + 1
    rw [pi2_tab 11 (by norm_num)]
    decide +kernel
  · refine ⟨?_, F28⟩
    show 5 ≤ pi2 17 + 1
    rw [pi2_tab 17 (by norm_num)]
    decide +kernel
  · refine ⟨?_, F40⟩
    show 6 ≤ pi2 29 + 1
    rw [pi2_tab 29 (by norm_num)]
    decide +kernel
  · refine ⟨?_, F58⟩
    show 7 ≤ pi2 41 + 1
    rw [pi2_tab 41 (by norm_num)]
    decide +kernel
  · refine ⟨?_, F70⟩
    show 8 ≤ pi2 59 + 1
    rw [pi2_tab 59 (by norm_num)]
    decide +kernel
  · refine ⟨?_, F100⟩
    show 9 ≤ pi2 71 + 1
    rw [pi2_tab 71 (by norm_num)]
    decide +kernel
  · refine ⟨?_, F106⟩
    show 10 ≤ pi2 101 + 1
    rw [pi2_tab 101 (by norm_num)]
    decide +kernel
  · refine ⟨?_, F136⟩
    show 11 ≤ pi2 107 + 1
    rw [pi2_tab 107 (by norm_num)]
    decide +kernel
  · refine ⟨?_, F148⟩
    show 12 ≤ pi2 137 + 1
    rw [pi2_tab 137 (by norm_num)]
    decide +kernel
  · refine ⟨?_, F178⟩
    show 13 ≤ pi2 149 + 1
    rw [pi2_tab 149 (by norm_num)]
    decide +kernel
  · refine ⟨?_, F190⟩
    show 14 ≤ pi2 179 + 1
    rw [pi2_tab 179 (by norm_num)]
    decide +kernel
  · refine ⟨?_, F196⟩
    show 15 ≤ pi2 191 + 1
    rw [pi2_tab 191 (by norm_num)]
    decide +kernel
  · refine ⟨?_, F226⟩
    show 16 ≤ pi2 197 + 1
    rw [pi2_tab 197 (by norm_num)]
    decide +kernel
  · refine ⟨?_, F238⟩
    show 17 ≤ pi2 227 + 1
    rw [pi2_tab 227 (by norm_num)]
    decide +kernel
  · refine ⟨?_, F268⟩
    show 18 ≤ pi2 239 + 1
    rw [pi2_tab 239 (by norm_num)]
    decide +kernel
  · refine ⟨?_, F280⟩
    show 19 ≤ pi2 269 + 1
    rw [pi2_tab 269 (by norm_num)]
    decide +kernel
  · refine ⟨?_, F310⟩
    show 20 ≤ pi2 281 + 1
    rw [pi2_tab 281 (by norm_num)]
    decide +kernel
  · refine ⟨?_, F346⟩
    show 21 ≤ pi2 311 + 1
    rw [pi2_tab 311 (by norm_num)]
    decide +kernel
  · refine ⟨?_, F390⟩
    show 22 ≤ pi2 347 + 1
    rw [pi2_tab 347 (by norm_num)]
    decide +kernel

end M363

theorem OMA.solution : OMA.R_mo_363012_R1.H1 := by
  intro x y hx hy hy'
  obtain ⟨⟨t, L, b⟩, he, ht, hL⟩ := M363.ycover y (by omega) hy
  obtain ⟨hb, hF⟩ := M363.allF _ he
  have m1 := M363.pi2_mono (show x + y ≤ x + L by simp at hL; omega)
  have m2 := M363.pi2_mono (show t ≤ y by simpa using ht)
  have := hF x hx
  simp only at hb this
  omega
