import OMAReductions.R_oeis_a235924_R1
import Mathlib

/-! Finite verification for 37 < n <= 1000: for each n an explicit k is given; the needed
values prime(j) are certified through prime counting, and the rest is a bounded check. -/

namespace A235924
open OMA.S_oeis_a235924


def noDiv (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | f+1, d => (n % d != 0) && noDiv n f (d+1)

lemma noDiv_sound (n : ℕ) : ∀ f d, noDiv n f d = true → ∀ e, d ≤ e → e < d + f → ¬ e ∣ n := by
  intro f
  induction f with
  | zero => intro d _ e h1 h2; omega
  | succ f ih =>
    intro d h e h1 h2
    simp only [noDiv, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · intro hd; exact h.1 (Nat.mod_eq_zero_of_dvd hd)
    · exact ih (d+1) h.2 e hlt (by omega)

def isP (n : ℕ) : Bool := decide (2 ≤ n) && noDiv n (Nat.sqrt n - 1) 2

lemma isP_sound {n : ℕ} (h : isP n = true) : n.Prime := by
  simp only [isP, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h.1, fun m hm hms hd => ?_⟩
  exact noDiv_sound n _ 2 h.2 m hm (by omega) hd

lemma noDiv_complete (n : ℕ) : ∀ f d, (∀ e, d ≤ e → e < d + f → ¬ e ∣ n) → noDiv n f d = true := by
  intro f
  induction f with
  | zero => intro d _; rfl
  | succ f ih =>
    intro d h
    simp only [noDiv, Bool.and_eq_true, bne_iff_ne, ne_eq]
    refine ⟨fun h0 => h d le_rfl (by omega) (Nat.dvd_of_mod_eq_zero h0), ih (d+1) fun e h1 h2 => h e (by omega) (by omega)⟩

lemma isP_complete {n : ℕ} (h : n.Prime) : isP n = true := by
  simp only [isP, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨h.two_le, noDiv_complete n _ 2 fun e h1 h2 hd => ?_⟩
  have h3 := (Nat.dvd_prime h).mp hd
  have h5 := Nat.sqrt_le n
  have h6 : e ≤ Nat.sqrt n := by omega
  have h7 : e * e ≤ n := le_trans (Nat.mul_le_mul h6 h6) h5
  have h2 := h.two_le
  rcases h3 with h3 | h3
  · omega
  · subst h3; nlinarith

lemma isP_iff (n : ℕ) : isP n = true ↔ n.Prime := ⟨isP_sound, isP_complete⟩

def cnt (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | l+1 => cnt a l + if isP (a+l) then 1 else 0

lemma cnt_eq (a l : ℕ) : cnt a l = Nat.count (fun k => (a+k).Prime) l := by
  induction l with
  | zero => simp [cnt]
  | succ l ih =>
    rw [Nat.count_succ, ← ih, cnt]
    congr 1
    by_cases h : (a+l).Prime
    · simp [isP_complete h, h]
    · have : ¬ isP (a+l) = true := fun h' => h (isP_sound h')
      simp [this, h]

lemma cntP (a l : ℕ) : Nat.count Nat.Prime (a + l) = Nat.count Nat.Prime a + cnt a l := by
  rw [Nat.count_add, cnt_eq]

def cntB (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => cntB a k + cnt (a + 500 * k) 500

lemma cntB_eq (a k : ℕ) : Nat.count Nat.Prime (a + 500 * k) = Nat.count Nat.Prime a + cntB a k := by
  induction k with
  | zero => simp [cntB]
  | succ k ih =>
    have : a + 500 * (k+1) = (a + 500 * k) + 500 := by ring
    rw [this, cntP, ih, cntB]; ring

lemma count_val (m q r : ℕ) (h : m = 500 * q + r) :
    Nat.count Nat.Prime m = cntB 0 q + cnt (500 * q) r := by
  have h1 := cntP (500 * q) r
  have h3 := cntB_eq 0 q
  rw [Nat.zero_add, Nat.count_zero, Nat.zero_add] at h3
  rw [h, h1, h3]


def tbl : List (ℕ × ℕ) := [(17, 59), (23, 83), (41, 179), (43, 191), (61, 283), (83, 431), (139, 797), (181, 1087), (223, 1409), (311, 2063), (337, 2269), (349, 2351), (907, 7057), (1753, 14969), (1933, 16703)]

def look (j : ℕ) : ℕ := (tbl.lookup j).getD 0

lemma pr_of_count {j m : ℕ} (h : Nat.count Nat.Prime m = j - 1) (hm : m.Prime) (hj : 1 ≤ j) :
    pr j = m := by
  unfold pr
  rw [← h]
  exact Nat.nth_count hm

lemma c17 : pr 17 = 59 := pr_of_count (by rw [count_val 59 0 59 (by norm_num)]; decide +kernel) (isP_sound (by decide +kernel)) (by norm_num)
lemma c23 : pr 23 = 83 := pr_of_count (by rw [count_val 83 0 83 (by norm_num)]; decide +kernel) (isP_sound (by decide +kernel)) (by norm_num)
lemma c41 : pr 41 = 179 := pr_of_count (by rw [count_val 179 0 179 (by norm_num)]; decide +kernel) (isP_sound (by decide +kernel)) (by norm_num)
lemma c43 : pr 43 = 191 := pr_of_count (by rw [count_val 191 0 191 (by norm_num)]; decide +kernel) (isP_sound (by decide +kernel)) (by norm_num)
lemma c61 : pr 61 = 283 := pr_of_count (by rw [count_val 283 0 283 (by norm_num)]; decide +kernel) (isP_sound (by decide +kernel)) (by norm_num)
lemma c83 : pr 83 = 431 := pr_of_count (by rw [count_val 431 0 431 (by norm_num)]; decide +kernel) (isP_sound (by decide +kernel)) (by norm_num)
lemma c139 : pr 139 = 797 := pr_of_count (by rw [count_val 797 1 297 (by norm_num)]; decide +kernel) (isP_sound (by decide +kernel)) (by norm_num)
lemma c181 : pr 181 = 1087 := pr_of_count (by rw [count_val 1087 2 87 (by norm_num)]; decide +kernel) (isP_sound (by decide +kernel)) (by norm_num)
lemma c223 : pr 223 = 1409 := pr_of_count (by rw [count_val 1409 2 409 (by norm_num)]; decide +kernel) (isP_sound (by decide +kernel)) (by norm_num)
lemma c311 : pr 311 = 2063 := pr_of_count (by rw [count_val 2063 4 63 (by norm_num)]; decide +kernel) (isP_sound (by decide +kernel)) (by norm_num)
lemma c337 : pr 337 = 2269 := pr_of_count (by rw [count_val 2269 4 269 (by norm_num)]; decide +kernel) (isP_sound (by decide +kernel)) (by norm_num)
lemma c349 : pr 349 = 2351 := pr_of_count (by rw [count_val 2351 4 351 (by norm_num)]; decide +kernel) (isP_sound (by decide +kernel)) (by norm_num)
lemma c907 : pr 907 = 7057 := pr_of_count (by rw [count_val 7057 14 57 (by norm_num)]; decide +kernel) (isP_sound (by decide +kernel)) (by norm_num)
lemma c1753 : pr 1753 = 14969 := pr_of_count (by rw [count_val 14969 29 469 (by norm_num)]; decide +kernel) (isP_sound (by decide +kernel)) (by norm_num)
lemma c1933 : pr 1933 = 16703 := pr_of_count (by rw [count_val 16703 33 203 (by norm_num)]; decide +kernel) (isP_sound (by decide +kernel)) (by norm_num)

lemma look_pr (j : ℕ) (h : j ∈ tbl.map Prod.fst) : pr j = look j := by
  simp only [tbl, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl 
  · rw [c17]; rfl
  · rw [c23]; rfl
  · rw [c41]; rfl
  · rw [c43]; rfl
  · rw [c61]; rfl
  · rw [c83]; rfl
  · rw [c139]; rfl
  · rw [c181]; rfl
  · rw [c223]; rfl
  · rw [c311]; rfl
  · rw [c337]; rfl
  · rw [c349]; rfl
  · rw [c907]; rfl
  · rw [c1753]; rfl
  · rw [c1933]; rfl


def keys : List ℕ := tbl.map Prod.fst

def ws : List ℕ := [7, 13, 9, 13, 5, 25, 13, 8, 3, 4, 11, 6, 15, 16, 3, 4, 15, 6, 28, 21, 15, 16, 15, 16, 5, 20, 3, 4, 29, 6, 5, 7, 28, 8, 7, 10, 9, 12, 14, 59, 36, 5, 3, 4, 8, 6, 8, 11, 5, 11, 12, 3, 4, 10, 6, 12, 16, 58, 3, 4, 20, 6, 16, 3, 3, 4, 6, 6, 16, 34, 17, 53, 7, 7, 7, 5, 5, 58, 8, 8, 10, 5, 12, 9, 8, 18, 10, 3, 4, 3, 4, 34, 6, 5, 33, 47, 8, 16, 10, 7, 5, 9, 35, 8, 13, 10, 14, 12, 19, 7, 18, 9, 21, 7, 17, 9, 14, 26, 52, 3, 4, 48, 6, 27, 11, 7, 52, 9, 44, 5, 15, 16, 7, 42, 9, 16, 12, 7, 5, 9, 17, 8, 25, 10, 14, 12, 15, 13, 18, 7, 31, 3, 4, 35, 6, 21, 5, 34, 48, 8, 13, 10, 25, 3, 4, 35, 6, 43, 21, 17, 5, 13, 15, 8, 19, 7, 20, 9, 17, 7, 17, 9, 5, 36, 26, 5, 13, 10, 8, 12, 10, 75, 12, 32, 13, 17, 45, 34, 7, 26, 9, 15, 16, 34, 44, 14, 3, 4, 78, 6, 24, 39, 5, 17, 9, 8, 16, 10, 25, 12, 11, 37, 32, 18, 24, 45, 33, 37, 5, 29, 30, 8, 11, 5, 29, 12, 8, 15, 10, 33, 12, 21, 20, 22, 48, 94, 24, 17, 13, 17, 44, 29, 3, 4, 38, 6, 21, 15, 16, 63, 13, 26, 20, 28, 23, 15, 16, 13, 21, 13, 3, 4, 19, 6, 24, 11, 66, 21, 48, 13, 26, 33, 23, 15, 16, 215, 22, 21, 20, 15, 3, 4, 16, 15, 8, 7, 10, 9, 12, 261, 11, 17, 14, 26, 30, 28, 11, 51, 30, 5, 114, 5, 8, 15, 8, 15, 10, 22, 12, 42, 20, 35, 24, 249, 11, 39, 58, 29, 30, 358, 30, 31, 48, 47, 3, 4, 66, 6, 16, 13, 62, 157, 20, 39, 60, 5, 24, 21, 8, 45, 3, 4, 12, 6, 28, 13, 44, 298, 26, 5, 28, 33, 8, 21, 10, 169, 12, 15, 16, 19, 28, 43, 11, 5, 42, 27, 8, 17, 10, 39, 12, 17, 30, 22, 42, 45, 38, 47, 38, 22, 67, 33, 32, 17, 3, 4, 32, 5, 16, 149, 8, 43, 10, 23, 12, 21, 24, 13, 32, 11, 26, 29, 28, 13, 86, 21, 38, 149, 78, 13, 22, 21, 28, 15, 16, 292, 26, 7, 20, 9, 3, 4, 24, 6, 14, 142, 36, 25, 18, 21, 58, 370, 36, 13, 26, 33, 28, 3, 4, 25, 6, 15, 16, 3, 4, 7, 6, 5, 28, 201, 3, 3, 4, 6, 6, 27, 18, 11, 19, 74, 109, 76, 42, 49, 50, 184, 27, 29, 22, 13, 37, 170, 93, 5, 171, 188, 8, 21, 10, 5, 3, 4, 7, 6, 9, 315, 12, 226, 61, 14, 41, 19, 22, 18, 105, 11, 58, 109, 42, 27, 37, 112, 316, 124, 25, 13, 22, 74, 430, 76, 25, 13, 33, 21, 73, 177, 13, 168, 26, 21, 28, 133, 171, 44, 13, 100, 28, 3, 4, 3, 4, 19, 6, 23, 36, 13, 69, 26, 73, 27, 35, 101, 125, 21, 39, 5, 55, 19, 8, 100, 10, 66, 12, 19, 57, 27, 46, 52, 36, 92, 63, 27, 61, 224, 42, 3, 4, 34, 6, 23, 165, 3, 4, 40, 6, 3, 4, 72, 6, 88, 5, 48, 54, 8, 53, 10, 284, 12, 54, 84, 226, 27, 46, 60, 93, 13, 232, 89, 304, 150, 13, 110, 13, 21, 236, 3, 4, 196, 6, 201, 21, 11, 214, 26, 38, 26, 211, 11, 36, 124, 65, 115, 22, 36, 42, 36, 41, 101, 22, 11, 54, 42, 41, 269, 248, 189, 117, 106, 65, 281, 22, 150, 202, 19, 322, 79, 37, 11, 241, 125, 157, 27, 237, 104, 37, 3, 4, 201, 6, 104, 75, 112, 38, 101, 61, 11, 57, 82, 29, 101, 219, 152, 51, 82, 57, 192, 22, 73, 54, 88, 63, 186, 256, 74, 101, 19, 178, 3, 4, 68, 6, 19, 25, 3, 4, 91, 6, 58, 35, 3, 4, 80, 6, 101, 38, 156, 61, 147, 27, 109, 38, 44, 266, 140, 119, 52, 17, 50, 215, 11, 54, 83, 77, 102, 158, 3, 4, 109, 6, 156, 22, 32, 172, 34, 402, 54, 230, 61, 93, 40, 196, 66, 247, 126, 99, 59, 267, 3, 4, 122, 6, 19, 67, 77, 231, 256, 21, 123, 5, 27, 137, 8, 5, 10, 61, 8, 37, 10, 59, 12, 38, 36, 22, 11, 127, 99, 85, 42, 128, 214, 77, 53, 197, 201, 22, 87, 54, 133, 178, 171, 177, 81, 63, 319, 184, 189, 93, 101, 79, 154, 124, 108, 71, 74, 41, 76, 586, 114, 37, 125, 155, 19, 37, 3, 4, 125, 6, 109, 55, 27, 170, 125, 250, 97, 218, 122, 71, 61, 57, 147, 38, 186, 57, 119, 63, 41, 191, 41, 25, 69, 103, 129, 61, 77, 37, 69, 33, 76, 19, 55, 39, 55, 17, 105, 5, 3, 4, 8, 6, 10, 112, 12, 92, 50, 57, 77, 177, 32, 13, 34, 47, 75, 162, 110, 15, 16, 5, 158, 43, 3, 4, 10, 6, 12, 49, 3, 4, 63, 6, 30, 106, 36, 25, 239, 76, 29, 73, 29, 69, 93, 33, 53, 31, 122, 110, 99, 31, 168, 64, 177, 122, 44, 68, 62, 91, 108, 147, 50, 95, 99, 117, 86, 77, 241, 23, 179, 58, 179, 39, 369, 104, 97, 108, 62, 37, 125, 333, 62, 87, 41, 96, 25, 59, 206, 3, 3, 4, 6, 6, 33, 7, 37, 9]

def wit (n : ℕ) : ℕ := (ws.getD (n - 38) 0)

def Q' (n k : ℕ) : Prop :=
  0 < k ∧ k < n ∧ 3 ∣ Nat.totient (n - k) ∧ p n k ∈ keys ∧ isP (p n k) = true ∧
  (look (p n k) - p n k + 1) ∈ keys ∧ isP (look (p n k) - p n k + 1) = true ∧
  isP (look (look (p n k) - p n k + 1) - (look (p n k) - p n k + 1) + 1) = true

instance (n k : ℕ) : Decidable (Q' n k) := by unfold Q'; infer_instance

lemma Q'_P {n k : ℕ} (h : Q' n k) : P n k := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have e1 : pr (p n k) = look (p n k) := look_pr _ h4
  have e2 : q n k = look (p n k) - p n k + 1 := by unfold q; rw [e1]
  refine ⟨h1, h2, h3, isP_sound h5, ?_, ?_⟩
  · rw [e2]; exact isP_sound h7
  · rw [e2, look_pr _ h6]; exact isP_sound h8

lemma chunk0 : ∀ n ∈ List.range' 38 100, Q' n (wit n) := by decide +kernel
lemma chunk1 : ∀ n ∈ List.range' 138 100, Q' n (wit n) := by decide +kernel
lemma chunk2 : ∀ n ∈ List.range' 238 100, Q' n (wit n) := by decide +kernel
lemma chunk3 : ∀ n ∈ List.range' 338 100, Q' n (wit n) := by decide +kernel
lemma chunk4 : ∀ n ∈ List.range' 438 100, Q' n (wit n) := by decide +kernel
lemma chunk5 : ∀ n ∈ List.range' 538 100, Q' n (wit n) := by decide +kernel
lemma chunk6 : ∀ n ∈ List.range' 638 100, Q' n (wit n) := by decide +kernel
lemma chunk7 : ∀ n ∈ List.range' 738 100, Q' n (wit n) := by decide +kernel
lemma chunk8 : ∀ n ∈ List.range' 838 100, Q' n (wit n) := by decide +kernel
lemma chunk9 : ∀ n ∈ List.range' 938 63, Q' n (wit n) := by decide +kernel

lemma allQ (n : ℕ) (h1 : 37 < n) (h2 : n ≤ 1000) : Q' n (wit n) := by
  have : n < 138 ∨ (138 ≤ n ∧ n < 238) ∨ (238 ≤ n ∧ n < 338) ∨ (338 ≤ n ∧ n < 438) ∨ (438 ≤ n ∧ n < 538) ∨ (538 ≤ n ∧ n < 638) ∨ (638 ≤ n ∧ n < 738) ∨ (738 ≤ n ∧ n < 838) ∨ (838 ≤ n ∧ n < 938) ∨ 938 ≤ n := by omega
  rcases this with h | h | h | h | h | h | h | h | h | h
  · exact chunk0 n (List.mem_range'_1.mpr (by omega))
  · exact chunk1 n (List.mem_range'_1.mpr (by omega))
  · exact chunk2 n (List.mem_range'_1.mpr (by omega))
  · exact chunk3 n (List.mem_range'_1.mpr (by omega))
  · exact chunk4 n (List.mem_range'_1.mpr (by omega))
  · exact chunk5 n (List.mem_range'_1.mpr (by omega))
  · exact chunk6 n (List.mem_range'_1.mpr (by omega))
  · exact chunk7 n (List.mem_range'_1.mpr (by omega))
  · exact chunk8 n (List.mem_range'_1.mpr (by omega))
  · exact chunk9 n (List.mem_range'_1.mpr (by omega))

end A235924

theorem OMA.solution : OMA.R_oeis_a235924_R1.H1 := by
  intro n h1 h2
  have hP := A235924.Q'_P (A235924.allQ n h1 h2)
  have hfin : {t : ℕ | OMA.S_oeis_a235924.P n t}.Finite :=
    (Set.finite_Iio n).subset (fun t ht => ht.2.1)
  unfold OMA.S_oeis_a235924.a
  exact (Set.ncard_pos hfin).mpr ⟨_, hP⟩
