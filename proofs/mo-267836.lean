import OMAStatements.S_mo_267836
import Mathlib

namespace OMA.S_mo_267836.Aux
open OMA.S_mo_267836

noncomputable def Lf (w : Weights) : ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 0
  | _ + 1, 0, _ => 0
  | _ + 1, _ + 1, 0 => 0
  | i + 1, j + 1, 1 => w (i + 1) (j + 1) + max (Lf w i (j + 1) 1) (Lf w (i + 1) j 1)
  | i + 1, j + 1, r + 2 =>
      max (Lf w i (j + 1) (r + 2)) (Lf w (i + 1) j (r + 2)) +
        min (Lf w i (j + 1) (r + 1)) (Lf w (i + 1) j (r + 1)) - Lf w i j (r + 1)
termination_by i j _ => i + j

lemma Lf_zero_left (w : Weights) (j r : ℕ) : Lf w 0 j r = 0 := by
  rw [Lf]

lemma Lf_zero_right (w : Weights) (i r : ℕ) : Lf w i 0 r = 0 := by
  cases i <;> rw [Lf]

lemma Lf_r0 (w : Weights) (i j : ℕ) : Lf w i j 0 = 0 := by
  cases i
  · exact Lf_zero_left _ _ _
  · cases j
    · exact Lf_zero_right _ _ _
    · rw [Lf]

lemma Lf_one (w : Weights) (i j : ℕ) :
    Lf w (i + 1) (j + 1) 1 = w (i + 1) (j + 1) + max (Lf w i (j + 1) 1) (Lf w (i + 1) j 1) := by
  rw [Lf]

lemma Lf_succ (w : Weights) (i j s : ℕ) :
    Lf w (i + 1) (j + 1) (s + 2) =
      max (Lf w i (j + 1) (s + 2)) (Lf w (i + 1) j (s + 2)) +
        min (Lf w i (j + 1) (s + 1)) (Lf w (i + 1) j (s + 1)) - Lf w i j (s + 1) := by
  rw [Lf]

lemma step (w : ℝ) (hw : 0 ≤ w) (κ l μ ν : ℕ → ℝ)
    (hκ1 : κ 1 = w + max (μ 1) (ν 1))
    (hκ : ∀ t, 1 ≤ t → κ (t + 1) = max (μ (t + 1)) (ν (t + 1)) + min (μ t) (ν t) - l t)
    (hμ : ∀ r, 1 ≤ r → μ (r + 1) ≤ l r ∧ l r ≤ μ r)
    (hν : ∀ r, 1 ≤ r → ν (r + 1) ≤ l r ∧ l r ≤ ν r)
    (hμ0 : ∀ r, 0 ≤ μ r) :
    (∀ r, 1 ≤ r → 0 ≤ κ r) ∧
    (∀ r, 1 ≤ r → κ (r + 1) ≤ μ r ∧ μ r ≤ κ r ∧ κ (r + 1) ≤ ν r ∧ ν r ≤ κ r) := by
  have key : ∀ r, 1 ≤ r → κ (r + 1) ≤ μ r ∧ μ r ≤ κ r ∧ κ (r + 1) ≤ ν r ∧ ν r ≤ κ r := by
    intro r hr
    have a := hμ r hr
    have b := hν r hr
    have h1 : max (μ (r + 1)) (ν (r + 1)) ≤ l r := max_le a.1 b.1
    have h2 := min_le_left (μ r) (ν r)
    have h3 := min_le_right (μ r) (ν r)
    have e := hκ r hr
    refine ⟨by linarith, ?_, by linarith, ?_⟩
    · rcases (by omega : r = 1 ∨ 2 ≤ r) with rfl | h
      · rw [hκ1]; have := le_max_left (μ 1) (ν 1); linarith
      · obtain ⟨t, rfl⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
        have ht : 1 ≤ t := by omega
        have e2 := hκ t ht
        have m1 := le_min (hμ t ht).2 (hν t ht).2
        have m2 := le_max_left (μ (t + 1)) (ν (t + 1))
        linarith
    · rcases (by omega : r = 1 ∨ 2 ≤ r) with rfl | h
      · rw [hκ1]; have := le_max_right (μ 1) (ν 1); linarith
      · obtain ⟨t, rfl⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
        have ht : 1 ≤ t := by omega
        have e2 := hκ t ht
        have m1 := le_min (hμ t ht).2 (hν t ht).2
        have m2 := le_max_right (μ (t + 1)) (ν (t + 1))
        linarith
  refine ⟨fun r hr => ?_, key⟩
  have := (key r hr).2.1
  have := hμ0 r
  linarith

def P (w : Weights) (a b : ℕ) : Prop :=
  (∀ r, 0 ≤ Lf w a b r) ∧
  (∀ r, (r = 0 ∨ min a b < r) → Lf w a b r = 0) ∧
  (∀ a', a = a' + 1 → ∀ r, 1 ≤ r → Lf w a b (r + 1) ≤ Lf w a' b r ∧ Lf w a' b r ≤ Lf w a b r) ∧
  (∀ b', b = b' + 1 → ∀ r, 1 ≤ r → Lf w a b (r + 1) ≤ Lf w a b' r ∧ Lf w a b' r ≤ Lf w a b r)

lemma P_all (m n : ℕ) (w : Weights) (hw : ∀ i j, InGrid m n i j → 0 ≤ w i j) :
    ∀ s a b, a + b = s → a ≤ m → b ≤ n → P w a b := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro a b hs ham hbn
  cases a with
  | zero =>
    refine ⟨fun r => by simp [Lf_zero_left], fun r _ => Lf_zero_left _ _ _, ?_, ?_⟩
    · intro a' h; omega
    · intro b' _ r _
      simp [Lf_zero_left]
  | succ a =>
    cases b with
    | zero =>
      refine ⟨fun r => by simp [Lf_zero_right], fun r _ => Lf_zero_right _ _ _, ?_, ?_⟩
      · intro a' _ r _
        simp [Lf_zero_right]
      · intro b' h; omega
    | succ b =>
      have Pl := ih (a + b) (by omega) a b rfl (by omega) (by omega)
      have Pm := ih (a + (b + 1)) (by omega) a (b + 1) rfl (by omega) (by omega)
      have Pn := ih (a + 1 + b) (by omega) (a + 1) b rfl (by omega) (by omega)
      have hwab : 0 ≤ w (a + 1) (b + 1) := hw _ _ ⟨by omega, by omega, by omega, by omega⟩
      have hμ := Pm.2.2.2 b rfl
      have hν := Pn.2.2.1 a rfl
      obtain ⟨hnn, hint⟩ := step (w (a + 1) (b + 1)) hwab (Lf w (a + 1) (b + 1))
        (Lf w a b) (Lf w a (b + 1)) (Lf w (a + 1) b)
        (by rw [Lf_one])
        (by
          intro t ht
          obtain ⟨s', rfl⟩ : ∃ s', t = s' + 1 := ⟨t - 1, by omega⟩
          exact Lf_succ w a b s')
        hμ hν Pm.1
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro r
        rcases Nat.eq_zero_or_pos r with rfl | hr
        · rw [Lf_r0]
        · exact hnn r hr
      · intro r hr
        rcases hr with rfl | hr
        · exact Lf_r0 _ _ _
        · obtain ⟨t, rfl⟩ : ∃ t, r = t + 2 := ⟨r - 2, by omega⟩
          rw [Lf_succ]
          have z1 : Lf w a (b + 1) (t + 2) = 0 := Pm.2.1 _ (Or.inr (by omega))
          have z2 : Lf w (a + 1) b (t + 2) = 0 := Pn.2.1 _ (Or.inr (by omega))
          have z3 : Lf w a b (t + 1) = 0 := Pl.2.1 _ (Or.inr (by omega))
          have z4 : min (Lf w a (b + 1) (t + 1)) (Lf w (a + 1) b (t + 1)) = 0 := by
            rcases (by omega : a ≤ b ∨ b < a) with h | h
            · have : Lf w a (b + 1) (t + 1) = 0 := Pm.2.1 _ (Or.inr (by omega))
              rw [this]
              exact min_eq_left (Pn.1 _)
            · have : Lf w (a + 1) b (t + 1) = 0 := Pn.2.1 _ (Or.inr (by omega))
              rw [this]
              exact min_eq_right (Pm.1 _)
          rw [z1, z2, z3, z4]; simp
      · intro a' h r hr
        have h' : a' = a := by omega
        subst h'
        have := hint r hr
        exact ⟨this.1, this.2.1⟩
      · intro b' h r hr
        have h' : b' = b := by omega
        subst h'
        have := hint r hr
        exact ⟨this.2.2.1, this.2.2.2⟩


def UR (f : ℕ → ℕ × ℕ) (N i j : ℕ) : Prop :=
  f 0 = (1, 1) ∧ f N = (i, j) ∧
    ∀ a < N, f (a + 1) = ((f a).1 + 1, (f a).2) ∨ f (a + 1) = ((f a).1, (f a).2 + 1)

noncomputable def wt (w : Weights) (f : ℕ → ℕ × ℕ) (N : ℕ) : ℝ :=
  ∑ a ∈ Finset.range (N + 1), w (f a).1 (f a).2

def snoc (f : ℕ → ℕ × ℕ) (N : ℕ) (q : ℕ × ℕ) : ℕ → ℕ × ℕ :=
  fun k => if k ≤ N then f k else q

lemma UR_snoc_right {f : ℕ → ℕ × ℕ} {N a b : ℕ} (h : UR f N a b) :
    UR (snoc f N (a + 1, b)) (N + 1) (a + 1) b := by
  obtain ⟨h0, hN, hs⟩ := h
  refine ⟨by simp [snoc, h0], by simp [snoc], ?_⟩
  intro k hk
  by_cases hkN : k < N
  · have := hs k hkN
    simp only [snoc, if_pos hkN.le, if_pos (Nat.succ_le_of_lt hkN)]
    exact this
  · have : k = N := by omega
    subst this
    left
    simp [snoc, hN]

lemma UR_snoc_up {f : ℕ → ℕ × ℕ} {N a b : ℕ} (h : UR f N a b) :
    UR (snoc f N (a, b + 1)) (N + 1) a (b + 1) := by
  obtain ⟨h0, hN, hs⟩ := h
  refine ⟨by simp [snoc, h0], by simp [snoc], ?_⟩
  intro k hk
  by_cases hkN : k < N
  · have := hs k hkN
    simp only [snoc, if_pos hkN.le, if_pos (Nat.succ_le_of_lt hkN)]
    exact this
  · have : k = N := by omega
    subst this
    right
    simp [snoc, hN]

lemma wt_snoc (w : Weights) (f : ℕ → ℕ × ℕ) (N : ℕ) (q : ℕ × ℕ) :
    wt w (snoc f N q) (N + 1) = wt w f N + w q.1 q.2 := by
  unfold wt
  rw [Finset.sum_range_succ]
  congr 1
  · apply Finset.sum_congr rfl
    intro k hk
    have : k ≤ N := by simp at hk; omega
    simp [snoc, this]
  · simp [snoc]

lemma coords_pos {f : ℕ → ℕ × ℕ} {N i j : ℕ} (h : UR f N i j) :
    ∀ a ≤ N, 1 ≤ (f a).1 ∧ 1 ≤ (f a).2 := by
  intro a
  induction a with
  | zero => intro _; simp [h.1]
  | succ a ih =>
    intro ha
    have := ih (by omega)
    rcases h.2.2 a (by omega) with e | e <;> rw [e] <;> simp <;> omega

lemma upper (m n : ℕ) (w : Weights) (hw : ∀ i j, InGrid m n i j → 0 ≤ w i j) :
    ∀ s i j, i + j = s → InGrid m n i j → ∀ f, UR f (i + j - 2) i j →
      wt w f (i + j - 2) ≤ Lf w i j 1 := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro i j hs hg f hf
  obtain ⟨hi, him, hj, hjn⟩ := hg
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hw0 : 0 ≤ w (i' + 1) (j' + 1) := hw _ _ ⟨hi, him, hj, hjn⟩
  rw [Lf_one]
  by_cases hN : i' + 1 + (j' + 1) - 2 = 0
  · have hi0 : i' = 0 := by omega
    have hj0 : j' = 0 := by omega
    subst hi0; subst hj0
    simp only [hN]
    unfold wt
    simp [hf.1, Lf_zero_left, Lf_zero_right]
  · obtain ⟨N', hN'⟩ : ∃ N', i' + 1 + (j' + 1) - 2 = N' + 1 := ⟨i' + 1 + (j' + 1) - 3, by omega⟩
    rw [hN'] at hf ⊢
    have hstep := hf.2.2 N' (by omega)
    have hpos := coords_pos hf N' (by omega)
    have hfN : f (N' + 1) = (i' + 1, j' + 1) := hf.2.1
    have hwt : wt w f (N' + 1) = wt w f N' + w (i' + 1) (j' + 1) := by
      unfold wt
      rw [Finset.sum_range_succ, hfN]
    rw [hwt]
    rcases hstep with e | e
    · rw [hfN] at e
      have e1 : (f N').1 = i' := by have := congrArg Prod.fst e; simp at this; omega
      have e2 : (f N').2 = j' + 1 := by have := congrArg Prod.snd e; simpa using this.symm
      have hURf : UR f N' i' (j' + 1) := ⟨hf.1, Prod.ext e1 e2, fun a ha => hf.2.2 a (by omega)⟩
      have hi1 : 1 ≤ i' := by have := hpos.1; omega
      have := ih (i' + (j' + 1)) (by omega) i' (j' + 1) rfl ⟨by omega, by omega, by omega, hjn⟩ f
        (by rw [show i' + (j' + 1) - 2 = N' by omega]; exact hURf)
      rw [show i' + (j' + 1) - 2 = N' by omega] at this
      have := le_max_left (Lf w i' (j' + 1) 1) (Lf w (i' + 1) j' 1)
      linarith
    · rw [hfN] at e
      have e1 : (f N').1 = i' + 1 := by have := congrArg Prod.fst e; simpa using this.symm
      have e2 : (f N').2 = j' := by have := congrArg Prod.snd e; simp at this; omega
      have hURf : UR f N' (i' + 1) j' := ⟨hf.1, Prod.ext e1 e2, fun a ha => hf.2.2 a (by omega)⟩
      have hj1 : 1 ≤ j' := by have := hpos.2; omega
      have := ih (i' + 1 + j') (by omega) (i' + 1) j' rfl ⟨by omega, him, by omega, by omega⟩ f
        (by rw [show i' + 1 + j' - 2 = N' by omega]; exact hURf)
      rw [show i' + 1 + j' - 2 = N' by omega] at this
      have := le_max_right (Lf w i' (j' + 1) 1) (Lf w (i' + 1) j' 1)
      linarith

lemma construct (m n : ℕ) (w : Weights) (hw : ∀ i j, InGrid m n i j → 0 ≤ w i j) :
    ∀ s i j, i + j = s → InGrid m n i j → ∃ f, UR f (i + j - 2) i j ∧
      wt w f (i + j - 2) = Lf w i j 1 := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro i j hs hg
  obtain ⟨hi, him, hj, hjn⟩ := hg
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [Lf_one]
  by_cases hN : i' = 0 ∧ j' = 0
  · obtain ⟨rfl, rfl⟩ := hN
    refine ⟨fun _ => (1, 1), ⟨rfl, rfl, fun a ha => by simp at ha⟩, ?_⟩
    simp [wt, Lf_zero_left, Lf_zero_right]
  · have hnn := P_all m n w hw
    -- choose the predecessor
    have hch : (1 ≤ i' ∧ Lf w (i' + 1) j' 1 ≤ Lf w i' (j' + 1) 1) ∨
        (1 ≤ j' ∧ Lf w i' (j' + 1) 1 ≤ Lf w (i' + 1) j' 1) := by
      rcases Nat.eq_zero_or_pos i' with h0 | h0
      · have hj1 : 1 ≤ j' := by omega
        right
        refine ⟨hj1, ?_⟩
        subst h0
        rw [Lf_zero_left]
        exact (hnn _ 1 j' rfl (by omega) (by omega)).1 1
      · rcases Nat.eq_zero_or_pos j' with h1 | h1
        · left
          refine ⟨h0, ?_⟩
          subst h1
          rw [Lf_zero_right]
          exact (hnn _ i' 1 rfl (by omega) (by omega)).1 1
        · rcases le_total (Lf w (i' + 1) j' 1) (Lf w i' (j' + 1) 1) with h | h
          · exact Or.inl ⟨h0, h⟩
          · exact Or.inr ⟨h1, h⟩
    rcases hch with ⟨h1, hle⟩ | ⟨h1, hle⟩
    · obtain ⟨f, hf, hwf⟩ := ih (i' + (j' + 1)) (by omega) i' (j' + 1) rfl
        ⟨by omega, by omega, by omega, hjn⟩
      have hN : i' + 1 + (j' + 1) - 2 = (i' + (j' + 1) - 2) + 1 := by omega
      rw [hN]
      refine ⟨snoc f (i' + (j' + 1) - 2) (i' + 1, j' + 1), UR_snoc_right hf, ?_⟩
      rw [wt_snoc, hwf, max_eq_left hle]
      simp only
      ring
    · obtain ⟨f, hf, hwf⟩ := ih (i' + 1 + j') (by omega) (i' + 1) j' rfl
        ⟨by omega, him, by omega, by omega⟩
      have hN : i' + 1 + (j' + 1) - 2 = (i' + 1 + j' - 2) + 1 := by omega
      rw [hN]
      refine ⟨snoc f (i' + 1 + j' - 2) (i' + 1, j' + 1), UR_snoc_up hf, ?_⟩
      rw [wt_snoc, hwf, max_eq_right hle]
      simp only
      ring

end OMA.S_mo_267836.Aux

open OMA.S_mo_267836 OMA.S_mo_267836.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_267836.main := by
  intro m n w hw
  have hP := P_all m n w hw
  refine ⟨Lf w, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j r hi hj
    exact (hP _ i j rfl hi hj).1 r
  · intro i j r hi hj hr
    exact (hP _ i j rfl hi hj).2.1 r hr
  · intro i j hg
    obtain ⟨hi, him, hj, hjn⟩ := hg
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have Pc := hP _ (i' + 1) (j' + 1) rfl him hjn
    simp only [Nat.add_sub_cancel]
    refine ⟨Lf_one w i' j', fun r hr => ?_⟩
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    have h1 := Pc.2.2.1 i' rfl (s + 1) (by omega)
    have h2 := Pc.2.2.2 j' rfl (s + 1) (by omega)
    refine ⟨Lf_succ w i' j' s, h1.1, h1.2, h2.1, h2.2⟩
  · intro i j hg
    obtain ⟨hi, him, hj, hjn⟩ := hg
    refine ⟨?_, ?_⟩
    · obtain ⟨f, hf, hwf⟩ := construct m n w hw _ i j rfl ⟨hi, him, hj, hjn⟩
      refine ⟨fun a => f a.val, ⟨?_, ?_, ?_⟩, ?_⟩
      · simpa using hf.1
      · simpa using hf.2.1
      · intro a
        simpa using hf.2.2 a.val a.isLt
      · rw [← hwf]
        unfold weight wt
        exact Fin.sum_univ_eq_sum_range (fun k => w (f k).1 (f k).2) (i + j - 2 + 1)
    · intro p hp
      let f : ℕ → ℕ × ℕ := fun a => if h : a < i + j - 2 + 1 then p ⟨a, h⟩ else (0, 0)
      have hfa : ∀ a (h : a < i + j - 2 + 1), f a = p ⟨a, h⟩ := by
        intro a h; show (if h : a < i + j - 2 + 1 then p ⟨a, h⟩ else (0, 0)) = _; rw [dif_pos h]
      have hf : UR f (i + j - 2) i j := by
        refine ⟨?_, ?_, ?_⟩
        · simpa [f] using hp.1
        · have := hp.2.1
          simpa [f, Fin.last] using this
        · intro a ha
          have := hp.2.2 ⟨a, ha⟩
          rw [hfa a (by omega), hfa (a + 1) (by omega)]
          exact this
      have hw' : weight w p = wt w f (i + j - 2) := by
        unfold weight wt
        rw [← Fin.sum_univ_eq_sum_range (fun k => w (f k).1 (f k).2) (i + j - 2 + 1)]
        apply Finset.sum_congr rfl
        intro a _
        rw [hfa a.val a.isLt]
      rw [hw']
      exact upper m n w hw _ i j rfl ⟨hi, him, hj, hjn⟩ f hf
