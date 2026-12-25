import OMAStatements.S_oeis_a188788_gf
import Mathlib

namespace OMA.OEISA188788GF

open OMA.S_oeis_a188788_gf

open OMA.S_oeis_a188788_gf

open PowerSeries

def stp (c i : ℕ) : ℤ := if (c % 8) / 2 = i then (if c % 2 = 0 then 1 else -1) else 0

def q (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 8
  | t + 1, i =>
    if ((m / 8 ^ t) % 8) / 2 = i then (if (m / 8 ^ t) % 2 = 0 then q m t i + 1 else q m t i - 1)
    else q m t i

def pk (m t : ℕ) : ℕ := q m t 0 + 16 * q m t 1 + 256 * q m t 2 + 4096 * q m t 3
def sawb (m : ℕ) : Bool := decide ([pk m 0, pk m 1, pk m 2, pk m 3, pk m 4].Nodup)
def lo (m i : ℕ) : ℕ := min (q m 0 i) (min (q m 1 i) (min (q m 2 i) (min (q m 3 i) (q m 4 i))))
def hi (m i : ℕ) : ℕ := max (q m 0 i) (max (q m 1 i) (max (q m 2 i) (max (q m 3 i) (q m 4 i))))
def spn (m i : ℕ) : ℕ := hi m i - lo m i
def F (n m : ℕ) : ℕ :=
  if sawb m then (n - spn m 0) * (n - spn m 1) * (n - spn m 2) * (n - spn m 3) else 0
def sumPow (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, l => f l
  | k + 1, l => sumPow f k l + sumPow f k (l + 2 ^ k)

theorem A1 : sumPow (F 1) 12 0 = 0 := by decide +kernel
theorem A2 : sumPow (F 2) 12 0 = 1536 := by decide +kernel
theorem A3 : sumPow (F 3) 12 0 = 39408 := by decide +kernel
theorem A4 : sumPow (F 4) 12 0 = 217728 := by decide +kernel
theorem A5 : sumPow (F 5) 12 0 = 702904 := by decide +kernel
theorem A6 : sumPow (F 6) 12 0 = 1726080 := by decide +kernel
theorem A7 : sumPow (F 7) 12 0 = 3583320 := by decide +kernel
theorem A8 : sumPow (F 8) 12 0 = 6635392 := by decide +kernel

theorem q_bound (m i : ℕ) : ∀ t, 8 ≤ q m t i + t ∧ q m t i ≤ 8 + t := by
  intro t
  induction t with
  | zero => simp [q]
  | succ t ih => rw [q]; split_ifs <;> omega

theorem q_step (m i t : ℕ) (ht : t ≤ 7) :
    ((q m (t + 1) i : ℕ) : ℤ) = (q m t i : ℕ) + stp (m / 8 ^ t) i := by
  have hb := q_bound m i t
  rw [q]; unfold stp
  split_ifs <;> omega

theorem q_chain (m i : ℕ) :
    ((q m 1 i : ℕ) : ℤ) = 8 + stp m i ∧ ((q m 2 i : ℕ) : ℤ) = (q m 1 i : ℕ) + stp (m / 8) i ∧
    ((q m 3 i : ℕ) : ℤ) = (q m 2 i : ℕ) + stp (m / 64) i ∧
    ((q m 4 i : ℕ) : ℤ) = (q m 3 i : ℕ) + stp (m / 512) i := by
  have h0 := q_step m i 0 (by norm_num)
  have h1 := q_step m i 1 (by norm_num)
  have h2 := q_step m i 2 (by norm_num)
  have h3 := q_step m i 3 (by norm_num)
  have e : q m 0 i = 8 := rfl
  rw [e] at h0
  norm_num at h0 h1 h2 h3
  exact ⟨h0, h1, h2, h3⟩

theorem stp_cases (c : ℕ) :
    (c % 8 = 0 ∧ stp c 0 = 1 ∧ stp c 1 = 0 ∧ stp c 2 = 0 ∧ stp c 3 = 0) ∨
    (c % 8 = 1 ∧ stp c 0 = -1 ∧ stp c 1 = 0 ∧ stp c 2 = 0 ∧ stp c 3 = 0) ∨
    (c % 8 = 2 ∧ stp c 0 = 0 ∧ stp c 1 = 1 ∧ stp c 2 = 0 ∧ stp c 3 = 0) ∨
    (c % 8 = 3 ∧ stp c 0 = 0 ∧ stp c 1 = -1 ∧ stp c 2 = 0 ∧ stp c 3 = 0) ∨
    (c % 8 = 4 ∧ stp c 0 = 0 ∧ stp c 1 = 0 ∧ stp c 2 = 1 ∧ stp c 3 = 0) ∨
    (c % 8 = 5 ∧ stp c 0 = 0 ∧ stp c 1 = 0 ∧ stp c 2 = -1 ∧ stp c 3 = 0) ∨
    (c % 8 = 6 ∧ stp c 0 = 0 ∧ stp c 1 = 0 ∧ stp c 2 = 0 ∧ stp c 3 = 1) ∨
    (c % 8 = 7 ∧ stp c 0 = 0 ∧ stp c 1 = 0 ∧ stp c 2 = 0 ∧ stp c 3 = -1) := by
  have h8 : c % 8 = 0 ∨ c % 8 = 1 ∨ c % 8 = 2 ∨ c % 8 = 3 ∨ c % 8 = 4 ∨ c % 8 = 5 ∨ c % 8 = 6 ∨
      c % 8 = 7 := by omega
  rcases h8 with h | h | h | h | h | h | h | h <;>
    (have e : c % 2 = (c % 8) % 2 := by omega
     rw [h] at e
     simp [stp, h, e])

theorem stp_inj (c c' : ℕ) (h0 : stp c 0 = stp c' 0) (h1 : stp c 1 = stp c' 1)
    (h2 : stp c 2 = stp c' 2) (h3 : stp c 3 = stp c' 3) : c % 8 = c' % 8 := by
  rcases stp_cases c with h | h | h | h | h | h | h | h <;>
    rcases stp_cases c' with h' | h' | h' | h' | h' | h' | h' | h' <;> omega

theorem stp_mod (c i : ℕ) : stp (c % 8) i = stp c i := by
  have e : c % 8 % 2 = c % 2 := by omega
  simp only [stp, Nat.mod_mod, e]

theorem stp_congr (c c' i : ℕ) (h : c % 8 = c' % 8) : stp c i = stp c' i := by
  rw [← stp_mod c, ← stp_mod c', h]

theorem stp_bd (c i : ℕ) : -1 ≤ stp c i ∧ stp c i ≤ 1 := by
  unfold stp; split_ifs <;> norm_num

theorem lohi (m i : ℕ) (t : Fin 5) : lo m i ≤ q m t i ∧ q m t i ≤ hi m i := by
  have ht := t.isLt
  have h5 : (t : ℕ) = 0 ∨ (t : ℕ) = 1 ∨ (t : ℕ) = 2 ∨ (t : ℕ) = 3 ∨ (t : ℕ) = 4 := by omega
  unfold lo hi
  rcases h5 with h | h | h | h | h <;> rw [h] <;> omega

theorem spn_le (m i : ℕ) : spn m i ≤ 4 ∧ lo m i ≤ 8 ∧ 8 ≤ hi m i := by
  obtain ⟨r1, r2, r3, r4⟩ := q_chain m i
  have s1 := stp_bd m i
  have s2 := stp_bd (m / 8) i
  have s3 := stp_bd (m / 64) i
  have s4 := stp_bd (m / 512) i
  have e : q m 0 i = 8 := rfl
  unfold spn lo hi
  omega

theorem pk_inj (m : ℕ) (s t : Fin 5) (h : pk m s = pk m t) : ∀ i : Fin 4, q m s i = q m t i := by
  have b0 := q_bound m 0 s
  have b1 := q_bound m 1 s
  have b2 := q_bound m 2 s
  have b3 := q_bound m 3 s
  have c0 := q_bound m 0 t
  have c1 := q_bound m 1 t
  have c2 := q_bound m 2 t
  have c3 := q_bound m 3 t
  have hs := s.isLt
  have ht := t.isLt
  unfold pk at h
  intro i
  have hi := i.isLt
  have h4 : (i : ℕ) = 0 ∨ (i : ℕ) = 1 ∨ (i : ℕ) = 2 ∨ (i : ℕ) = 3 := by omega
  rcases h4 with e | e | e | e <;> rw [e] <;> omega

theorem saw_iff (m : ℕ) : sawb m = true ↔ Function.Injective (fun t : Fin 5 => pk m t) := by
  unfold sawb
  rw [decide_eq_true_iff, ← List.nodup_ofFn]
  rfl

theorem sumPow_eq (f : ℕ → ℕ) (k : ℕ) : ∀ l, sumPow f k l = ∑ j ∈ Finset.range (2 ^ k), f (l + j) := by
  induction k with
  | zero => intro l; simp [sumPow]
  | succ k ih =>
    intro l
    rw [sumPow, ih, ih, pow_succ, mul_two, Finset.sum_range_add]
    simp only [add_assoc]


theorem adj_code {n : ℕ} (u v : Fin 4 → Fin n) (h : GridAdj u v) :
    ∃ c, c < 8 ∧ ∀ i : Fin 4, (((v i : Fin n) : ℕ) : ℤ) = ((u i : Fin n) : ℕ) + stp c i := by
  unfold GridAdj at h
  rw [Fin.sum_univ_four] at h
  have hz : ∀ x : ℤ, x.natAbs = 0 → x = 0 := fun x hx => by omega
  have ho : ∀ x : ℤ, x.natAbs = 1 → x = 1 ∨ x = -1 := fun x hx => by omega
  have hsplit : ∀ a b c d : ℕ, a + b + c + d = 1 →
      (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 0 ∧ d = 0) ∨
      (a = 0 ∧ b = 0 ∧ c = 1 ∧ d = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 1) := by
    intro a b c d h
    omega
  rcases hsplit _ _ _ _ h with ⟨p0, p1, p2, p3⟩ | ⟨p0, p1, p2, p3⟩ | ⟨p0, p1, p2, p3⟩ |
    ⟨p0, p1, p2, p3⟩
  · have q1 := hz _ p1
    have q2 := hz _ p2
    have q3 := hz _ p3
    rcases ho _ p0 with q0 | q0
    · refine ⟨1, by norm_num, fun i => ?_⟩
      fin_cases i <;> simp [stp] <;> omega
    · refine ⟨0, by norm_num, fun i => ?_⟩
      fin_cases i <;> simp [stp] <;> omega
  · have q0 := hz _ p0
    have q2 := hz _ p2
    have q3 := hz _ p3
    rcases ho _ p1 with q1 | q1
    · refine ⟨3, by norm_num, fun i => ?_⟩
      fin_cases i <;> simp [stp] <;> omega
    · refine ⟨2, by norm_num, fun i => ?_⟩
      fin_cases i <;> simp [stp] <;> omega
  · have q0 := hz _ p0
    have q1 := hz _ p1
    have q3 := hz _ p3
    rcases ho _ p2 with q2 | q2
    · refine ⟨5, by norm_num, fun i => ?_⟩
      fin_cases i <;> simp [stp] <;> omega
    · refine ⟨4, by norm_num, fun i => ?_⟩
      fin_cases i <;> simp [stp] <;> omega
  · have q0 := hz _ p0
    have q1 := hz _ p1
    have q2 := hz _ p2
    rcases ho _ p3 with q3 | q3
    · refine ⟨7, by norm_num, fun i => ?_⟩
      fin_cases i <;> simp [stp] <;> omega
    · refine ⟨6, by norm_num, fun i => ?_⟩
      fin_cases i <;> simp [stp] <;> omega

theorem exists_code {n : ℕ} (w : Fin 5 → Fin 4 → Fin n)
    (hadj : ∀ j : Fin 4, GridAdj (w j.castSucc) (w j.succ)) :
    ∃ m, m < 4096 ∧ ∀ (t : Fin 5) (i : Fin 4),
      (((w t i : Fin n) : ℕ) : ℤ) = ((w 0 i : Fin n) : ℕ) + (q m t i : ℕ) - 8 := by
  obtain ⟨c0, hc0, e0⟩ := adj_code _ _ (hadj 0)
  obtain ⟨c1, hc1, e1⟩ := adj_code _ _ (hadj 1)
  obtain ⟨c2, hc2, e2⟩ := adj_code _ _ (hadj 2)
  obtain ⟨c3, hc3, e3⟩ := adj_code _ _ (hadj 3)
  refine ⟨c0 + 8 * c1 + 64 * c2 + 512 * c3, by omega, ?_⟩
  intro t i
  have f0 : (((w 1 i : Fin n) : ℕ) : ℤ) = ((w 0 i : Fin n) : ℕ) + stp c0 i := e0 i
  have f1 : (((w 2 i : Fin n) : ℕ) : ℤ) = ((w 1 i : Fin n) : ℕ) + stp c1 i := e1 i
  have f2 : (((w 3 i : Fin n) : ℕ) : ℤ) = ((w 2 i : Fin n) : ℕ) + stp c2 i := e2 i
  have f3 : (((w 4 i : Fin n) : ℕ) : ℤ) = ((w 3 i : Fin n) : ℕ) + stp c3 i := e3 i
  obtain ⟨r1, r2, r3, r4⟩ := q_chain (c0 + 8 * c1 + 64 * c2 + 512 * c3) i
  rw [stp_congr _ c0 i (by omega)] at r1
  rw [stp_congr _ c1 i (by omega)] at r2
  rw [stp_congr _ c2 i (by omega)] at r3
  rw [stp_congr _ c3 i (by omega)] at r4
  have r0 : q (c0 + 8 * c1 + 64 * c2 + 512 * c3) 0 i = 8 := rfl
  fin_cases t
  · show (((w 0 i : Fin n) : ℕ) : ℤ) =
      ((w 0 i : Fin n) : ℕ) + (q (c0 + 8 * c1 + 64 * c2 + 512 * c3) 0 i : ℕ) - 8
    omega
  · show (((w 1 i : Fin n) : ℕ) : ℤ) =
      ((w 0 i : Fin n) : ℕ) + (q (c0 + 8 * c1 + 64 * c2 + 512 * c3) 1 i : ℕ) - 8
    omega
  · show (((w 2 i : Fin n) : ℕ) : ℤ) =
      ((w 0 i : Fin n) : ℕ) + (q (c0 + 8 * c1 + 64 * c2 + 512 * c3) 2 i : ℕ) - 8
    omega
  · show (((w 3 i : Fin n) : ℕ) : ℤ) =
      ((w 0 i : Fin n) : ℕ) + (q (c0 + 8 * c1 + 64 * c2 + 512 * c3) 3 i : ℕ) - 8
    omega
  · show (((w 4 i : Fin n) : ℕ) : ℤ) =
      ((w 0 i : Fin n) : ℕ) + (q (c0 + 8 * c1 + 64 * c2 + 512 * c3) 4 i : ℕ) - 8
    omega

def wk (n m : ℕ) (s : Fin 4 → Fin n)
    (h : ∀ i : Fin 4, 8 ≤ ((s i : Fin n) : ℕ) + lo m i ∧ ((s i : Fin n) : ℕ) + hi m i < n + 8) :
    Fin 5 → Fin 4 → Fin n :=
  fun t i => ⟨((s i : Fin n) : ℕ) + q m t i - 8, by
    have h1 := lohi m i t
    have h2 := h i
    omega⟩

theorem wk_val (n m : ℕ) (s : Fin 4 → Fin n)
    (h : ∀ i : Fin 4, 8 ≤ ((s i : Fin n) : ℕ) + lo m i ∧ ((s i : Fin n) : ℕ) + hi m i < n + 8)
    (t : Fin 5) (i : Fin 4) :
    ((wk n m s h t i : Fin n) : ℕ) = ((s i : Fin n) : ℕ) + q m t i - 8 := rfl

theorem wk_inj (n m : ℕ) (s : Fin 4 → Fin n)
    (h : ∀ i : Fin 4, 8 ≤ ((s i : Fin n) : ℕ) + lo m i ∧ ((s i : Fin n) : ℕ) + hi m i < n + 8)
    (hs : sawb m = true) : Function.Injective (wk n m s h) := by
  intro t t' e
  apply (saw_iff m).mp hs
  show pk m t = pk m t'
  have hq : ∀ i : Fin 4, q m t i = q m t' i := by
    intro i
    have e1 : ((wk n m s h t i : Fin n) : ℕ) = ((wk n m s h t' i : Fin n) : ℕ) := by rw [e]
    rw [wk_val, wk_val] at e1
    have h1 := lohi m i t
    have h1' := lohi m i t'
    have h2 := h i
    omega
  have h0 : q m t 0 = q m t' 0 := hq 0
  have h1 : q m t 1 = q m t' 1 := hq 1
  have h2 : q m t 2 = q m t' 2 := hq 2
  have h3 : q m t 3 = q m t' 3 := hq 3
  unfold pk
  rw [h0, h1, h2, h3]

theorem wk_adj (n m : ℕ) (s : Fin 4 → Fin n)
    (h : ∀ i : Fin 4, 8 ≤ ((s i : Fin n) : ℕ) + lo m i ∧ ((s i : Fin n) : ℕ) + hi m i < n + 8) :
    ∀ j : Fin 4, GridAdj (wk n m s h j.castSucc) (wk n m s h j.succ) := by
  intro j
  have key : ∀ i : Fin 4, (((wk n m s h j.castSucc i : Fin n) : ℕ) : ℤ) -
      (((wk n m s h j.succ i : Fin n) : ℕ) : ℤ) = -stp (m / 8 ^ (j : ℕ)) i := by
    intro i
    have h1 := lohi m i j.castSucc
    have h1' := lohi m i j.succ
    have h2 := h i
    have h3 := q_step m i j (by omega)
    rw [wk_val, wk_val]
    rw [Fin.val_succ] at h1' ⊢
    rw [Fin.val_castSucc] at h1 ⊢
    omega
  have k0 : (((wk n m s h j.castSucc 0 : Fin n) : ℕ) : ℤ) -
      (((wk n m s h j.succ 0 : Fin n) : ℕ) : ℤ) = -stp (m / 8 ^ (j : ℕ)) 0 := key 0
  have k1 : (((wk n m s h j.castSucc 1 : Fin n) : ℕ) : ℤ) -
      (((wk n m s h j.succ 1 : Fin n) : ℕ) : ℤ) = -stp (m / 8 ^ (j : ℕ)) 1 := key 1
  have k2 : (((wk n m s h j.castSucc 2 : Fin n) : ℕ) : ℤ) -
      (((wk n m s h j.succ 2 : Fin n) : ℕ) : ℤ) = -stp (m / 8 ^ (j : ℕ)) 2 := key 2
  have k3 : (((wk n m s h j.castSucc 3 : Fin n) : ℕ) : ℤ) -
      (((wk n m s h j.succ 3 : Fin n) : ℕ) : ℤ) = -stp (m / 8 ^ (j : ℕ)) 3 := key 3
  unfold GridAdj
  rw [Fin.sum_univ_four, k0, k1, k2, k3]
  rcases stp_cases (m / 8 ^ (j : ℕ)) with hh | hh | hh | hh | hh | hh | hh | hh <;>
    (obtain ⟨_, t0, t1, t2, t3⟩ := hh
     rw [t0, t1, t2, t3]
     rfl)

abbrev W (n : ℕ) : Type :=
  {w : Fin 5 → (Fin 4 → Fin n) //
    Function.Injective w ∧ ∀ i : Fin 4, GridAdj (w i.castSucc) (w i.succ)}

abbrev T (n m : ℕ) : Type :=
  {s : Fin 4 → Fin n // sawb m = true ∧
    ∀ i : Fin 4, 8 ≤ ((s i : Fin n) : ℕ) + lo m i ∧ ((s i : Fin n) : ℕ) + hi m i < n + 8}

def g (n : ℕ) (x : Σ m : Fin 4096, T n m) : W n :=
  ⟨wk n x.1 x.2.1 x.2.2.2, wk_inj n x.1 x.2.1 x.2.2.2 x.2.2.1, wk_adj n x.1 x.2.1 x.2.2.2⟩

theorem code_inj (m m' : ℕ) (hm : m < 4096) (hm' : m' < 4096)
    (hq : ∀ t i : ℕ, t ≤ 4 → i ≤ 3 → q m t i = q m' t i) : m = m' := by
  have s : ∀ j i : ℕ, j ≤ 3 → i ≤ 3 → stp (m / 8 ^ j) i = stp (m' / 8 ^ j) i := by
    intro j i hj hi
    have a1 := q_step m i j (by omega)
    have a2 := q_step m' i j (by omega)
    have a3 := hq (j + 1) i (by omega) hi
    have a4 := hq j i (by omega) hi
    omega
  have e0 := stp_inj _ _ (s 0 0 (by norm_num) (by norm_num)) (s 0 1 (by norm_num) (by norm_num))
    (s 0 2 (by norm_num) (by norm_num)) (s 0 3 (by norm_num) (by norm_num))
  have e1 := stp_inj _ _ (s 1 0 (by norm_num) (by norm_num)) (s 1 1 (by norm_num) (by norm_num))
    (s 1 2 (by norm_num) (by norm_num)) (s 1 3 (by norm_num) (by norm_num))
  have e2 := stp_inj _ _ (s 2 0 (by norm_num) (by norm_num)) (s 2 1 (by norm_num) (by norm_num))
    (s 2 2 (by norm_num) (by norm_num)) (s 2 3 (by norm_num) (by norm_num))
  have e3 := stp_inj _ _ (s 3 0 (by norm_num) (by norm_num)) (s 3 1 (by norm_num) (by norm_num))
    (s 3 2 (by norm_num) (by norm_num)) (s 3 3 (by norm_num) (by norm_num))
  norm_num at e0 e1 e2 e3
  omega

theorem g_inj (n : ℕ) : Function.Injective (g n) := by
  rintro ⟨⟨m, hm⟩, ⟨s, hs, h⟩⟩ ⟨⟨m', hm'⟩, ⟨s', hs', h'⟩⟩ e
  have key : ∀ (t : Fin 5) (i : Fin 4),
      ((s i : Fin n) : ℕ) + q m t i - 8 = ((s' i : Fin n) : ℕ) + q m' t i - 8 := by
    intro t i
    exact congrArg (fun w : W n => ((w.1 t i : Fin n) : ℕ)) e
  have hs0 : ∀ i : Fin 4, ((s i : Fin n) : ℕ) = ((s' i : Fin n) : ℕ) := by
    intro i
    have k : ((s i : Fin n) : ℕ) + q m 0 i - 8 = ((s' i : Fin n) : ℕ) + q m' 0 i - 8 := key 0 i
    have e1 : q m 0 i = 8 := rfl
    have e2 : q m' 0 i = 8 := rfl
    omega
  have hq : ∀ (t : Fin 5) (i : Fin 4), q m t i = q m' t i := by
    intro t i
    have k1 := key t i
    have k2 := hs0 i
    have k3 := lohi m i t
    have k4 := lohi m' i t
    have k5 : 8 ≤ ((s i : Fin n) : ℕ) + lo m i ∧ ((s i : Fin n) : ℕ) + hi m i < n + 8 := h i
    have k6 : 8 ≤ ((s' i : Fin n) : ℕ) + lo m' i ∧ ((s' i : Fin n) : ℕ) + hi m' i < n + 8 := h' i
    omega
  have hmm : m = m' :=
    code_inj m m' hm hm' (fun t i ht hi => hq ⟨t, by omega⟩ ⟨i, by omega⟩)
  subst hmm
  have hss : s = s' := funext fun i => Fin.ext (hs0 i)
  subst hss
  rfl

theorem g_surj (n : ℕ) : Function.Surjective (g n) := by
  rintro ⟨w, hinj, hadj⟩
  obtain ⟨m, hm, hrel⟩ := exists_code w hadj
  have hb : ∀ i : Fin 4, 8 ≤ ((w 0 i : Fin n) : ℕ) + lo m i ∧
      ((w 0 i : Fin n) : ℕ) + hi m i < n + 8 := by
    intro i
    have r1 : (((w 1 i : Fin n) : ℕ) : ℤ) = ((w 0 i : Fin n) : ℕ) + (q m 1 i : ℕ) - 8 := hrel 1 i
    have r2 : (((w 2 i : Fin n) : ℕ) : ℤ) = ((w 0 i : Fin n) : ℕ) + (q m 2 i : ℕ) - 8 := hrel 2 i
    have r3 : (((w 3 i : Fin n) : ℕ) : ℤ) = ((w 0 i : Fin n) : ℕ) + (q m 3 i : ℕ) - 8 := hrel 3 i
    have r4 : (((w 4 i : Fin n) : ℕ) : ℤ) = ((w 0 i : Fin n) : ℕ) + (q m 4 i : ℕ) - 8 := hrel 4 i
    have b0 := (w 0 i).isLt
    have b1 := (w 1 i).isLt
    have b2 := (w 2 i).isLt
    have b3 := (w 3 i).isLt
    have b4 := (w 4 i).isLt
    have e0 : q m 0 i = 8 := rfl
    unfold lo hi
    omega
  have hsaw : sawb m = true := by
    rw [saw_iff]
    intro t t' e
    have e' : pk m t = pk m t' := e
    have hq := pk_inj m t t' e'
    apply hinj
    funext i
    apply Fin.ext
    have r := hrel t i
    have r' := hrel t' i
    have r'' := hq i
    omega
  refine ⟨⟨⟨m, hm⟩, ⟨w 0, hsaw, hb⟩⟩, ?_⟩
  apply Subtype.ext
  funext t i
  apply Fin.ext
  show ((w 0 i : Fin n) : ℕ) + q m t i - 8 = ((w t i : Fin n) : ℕ)
  have r := hrel t i
  omega

theorem cnt (n L H : ℕ) (hL : L ≤ 8) (hH : 8 ≤ H) :
    Nat.card {x : Fin n // 8 ≤ (x : ℕ) + L ∧ (x : ℕ) + H < n + 8} = n - (H - L) := by
  have e : {x : Fin n // 8 ≤ (x : ℕ) + L ∧ (x : ℕ) + H < n + 8} ≃
      ↥(Finset.Ico (8 - L) (n + 8 - H)) :=
    { toFun := fun x => ⟨(x.1 : ℕ), by rw [Finset.mem_Ico]; have := x.2; omega⟩
      invFun := fun y => ⟨⟨y.1, by have := Finset.mem_Ico.mp y.2; omega⟩, by
        have := Finset.mem_Ico.mp y.2
        show 8 ≤ y.1 + L ∧ y.1 + H < n + 8
        omega⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_Ico]
  omega

theorem cardT (n m : ℕ) : Nat.card (T n m) = F n m := by
  by_cases hs : sawb m = true
  · have e1 : T n m ≃ {s : Fin 4 → Fin n // ∀ i : Fin 4,
        8 ≤ ((s i : Fin n) : ℕ) + lo m i ∧ ((s i : Fin n) : ℕ) + hi m i < n + 8} :=
      Equiv.subtypeEquivRight (fun s => by simp [hs])
    have e2 := Equiv.subtypePiEquivPi (β := fun _ : Fin 4 => Fin n)
      (p := fun i b => 8 ≤ ((b : Fin n) : ℕ) + lo m i ∧ ((b : Fin n) : ℕ) + hi m i < n + 8)
    have hp : ∀ i : Fin 4, Nat.card {b : Fin n // 8 ≤ ((b : Fin n) : ℕ) + lo m i ∧
        ((b : Fin n) : ℕ) + hi m i < n + 8} = n - spn m i :=
      fun i => cnt n _ _ (spn_le m i).2.1 (spn_le m i).2.2
    have hF : F n m = (n - spn m 0) * (n - spn m 1) * (n - spn m 2) * (n - spn m 3) := by
      simp [F, hs]
    rw [hF, Nat.card_congr e1, Nat.card_congr e2, Nat.card_pi]
    simp only [hp]
    rw [Fin.prod_univ_four]
    rfl
  · have hE : IsEmpty (T n m) := ⟨fun s => hs s.2.1⟩
    rw [Nat.card_of_isEmpty]
    simp [F, hs]

theorem a_eq (n : ℕ) : a n = ∑ m ∈ Finset.range 4096, F n m := by
  have hb : Function.Bijective (g n) := ⟨g_inj n, g_surj n⟩
  have h1 : a n = Nat.card (Σ m : Fin 4096, T n m) :=
    (Nat.card_congr (Equiv.ofBijective (g n) hb)).symm
  rw [h1, Nat.card_sigma]
  simp only [cardT]
  exact Fin.sum_univ_eq_sum_range (fun m => F n m) 4096

theorem S_eq (n : ℕ) : ∑ m ∈ Finset.range 4096, F n m = sumPow (F n) 12 0 := by
  rw [sumPow_eq]
  norm_num

theorem V1 : a 1 = 0 := by rw [a_eq, S_eq, A1]
theorem V2 : a 2 = 1536 := by rw [a_eq, S_eq, A2]
theorem V3 : a 3 = 39408 := by rw [a_eq, S_eq, A3]
theorem V4 : a 4 = 217728 := by rw [a_eq, S_eq, A4]
theorem V5 : a 5 = 702904 := by rw [a_eq, S_eq, A5]
theorem V6 : a 6 = 1726080 := by rw [a_eq, S_eq, A6]
theorem V7 : a 7 = 3583320 := by rw [a_eq, S_eq, A7]
theorem V8 : a 8 = 6635392 := by rw [a_eq, S_eq, A8]

theorem F_cast (n m : ℕ) (hn : 4 ≤ n) :
    ((F n m : ℕ) : ℤ) = if sawb m = true then
      ((n : ℤ) - (spn m 0 : ℕ)) * ((n : ℤ) - (spn m 1 : ℕ)) * ((n : ℤ) - (spn m 2 : ℕ)) *
        ((n : ℤ) - (spn m 3 : ℕ)) else 0 := by
  have h0 := (spn_le m 0).1
  have h1 := (spn_le m 1).1
  have h2 := (spn_le m 2).1
  have h3 := (spn_le m 3).1
  unfold F
  split_ifs with hs
  · rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega),
      Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  · rfl

theorem rec5 (k : ℕ) (hk : 4 ≤ k) :
    ((a (k + 5) : ℕ) : ℤ) = 5 * (a (k + 4) : ℕ) - 10 * (a (k + 3) : ℕ) + 10 * (a (k + 2) : ℕ) -
      5 * (a (k + 1) : ℕ) + (a k : ℕ) := by
  have e : ∀ m, ((F (k + 5) m : ℕ) : ℤ) = 5 * (F (k + 4) m : ℕ) - 10 * (F (k + 3) m : ℕ) +
      10 * (F (k + 2) m : ℕ) - 5 * (F (k + 1) m : ℕ) + (F k m : ℕ) := by
    intro m
    rw [F_cast _ _ (show 4 ≤ k + 5 by omega), F_cast _ _ (show 4 ≤ k + 4 by omega),
      F_cast _ _ (show 4 ≤ k + 3 by omega), F_cast _ _ (show 4 ≤ k + 2 by omega),
      F_cast _ _ (show 4 ≤ k + 1 by omega), F_cast _ _ hk]
    split_ifs
    · push_cast
      ring
    · norm_num
  simp only [a_eq]
  push_cast
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun m _ => e m)

theorem coeffAll (f : ℕ → ℚ) (k : ℕ) :
    coeff k (PowerSeries.mk f * (1 - X) ^ 5) =
      f k - 5 * (if 1 ≤ k then f (k - 1) else 0) + 10 * (if 2 ≤ k then f (k - 2) else 0) -
        10 * (if 3 ≤ k then f (k - 3) else 0) + 5 * (if 4 ≤ k then f (k - 4) else 0) -
        (if 5 ≤ k then f (k - 5) else 0) := by
  have e : PowerSeries.mk f * (1 - X) ^ 5 =
      PowerSeries.mk f - C 5 * (PowerSeries.mk f * X ^ 1) + C 10 * (PowerSeries.mk f * X ^ 2) -
        C 10 * (PowerSeries.mk f * X ^ 3) + C 5 * (PowerSeries.mk f * X ^ 4) -
        PowerSeries.mk f * X ^ 5 := by
    simp only [map_ofNat]
    ring
  rw [e]
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', coeff_mk]

theorem main' : 
    PowerSeries.mk (fun n => if n = 0 then 0 else (a n : ℚ)) * (1 - X) ^ 5 =
        8 * X ^ 2 * (192 + 3966 * X + 4506 * X ^ 2 - 877 * X ^ 3 + 305 * X ^ 4 + 23 * X ^ 5 -
          27 * X ^ 6) ∧
      ∀ n : ℕ, 9 ≤ n →
        (a n : ℤ) = 5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 5 * a (n - 4) + a (n - 5)
    := by
  refine ⟨?_, ?_⟩
  · have hR : (8 * X ^ 2 * (192 + 3966 * X + 4506 * X ^ 2 - 877 * X ^ 3 + 305 * X ^ 4 + 23 * X ^ 5 -
        27 * X ^ 6) : PowerSeries ℚ) = C 1536 * X ^ 2 + C 31728 * X ^ 3 + C 36048 * X ^ 4 -
        C 7016 * X ^ 5 + C 2440 * X ^ 6 + C 184 * X ^ 7 - C 216 * X ^ 8 := by
      simp only [map_ofNat]
      ring
    rw [hR]
    ext k
    rw [coeffAll]
    simp only [map_sub, map_add, coeff_C_mul, coeff_X_pow]
    by_cases hk : 9 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 9 := ⟨k - 9, by omega⟩
      have r : ((a (j + 9) : ℕ) : ℤ) = 5 * (a (j + 8) : ℕ) - 10 * (a (j + 7) : ℕ) +
          10 * (a (j + 6) : ℕ) - 5 * (a (j + 5) : ℕ) + (a (j + 4) : ℕ) := rec5 (j + 4) (by omega)
      have rq : ((a (j + 9) : ℕ) : ℚ) = 5 * (a (j + 8) : ℕ) - 10 * (a (j + 7) : ℕ) +
          10 * (a (j + 6) : ℕ) - 5 * (a (j + 5) : ℕ) + (a (j + 4) : ℕ) := by exact_mod_cast r
      have e1 : j + 9 - 1 = j + 8 := rfl
      have e2 : j + 9 - 2 = j + 7 := rfl
      have e3 : j + 9 - 3 = j + 6 := rfl
      have e4 : j + 9 - 4 = j + 5 := rfl
      have e5 : j + 9 - 5 = j + 4 := rfl
      rw [e1, e2, e3, e4, e5, rq]
      simp
      ring
    · have hk' : k < 9 := by omega
      interval_cases k <;> simp [V1, V2, V3, V4, V5, V6, V7, V8] <;> norm_num
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 9 := ⟨n - 9, by omega⟩
    exact rec5 (k + 4) (by omega)

end OMA.OEISA188788GF

theorem OMA.solution : type_of% @OMA.S_oeis_a188788_gf.main := by
  exact OMA.OEISA188788GF.main'
