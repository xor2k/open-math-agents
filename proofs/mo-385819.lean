import OMAStatements.S_mo_385819

/-!
# Coefficients of the 26th power of eta: proofs

Source: https://mathoverflow.net/questions/385819
Credit: @Kay0k1

The coefficients are computed by a list model of truncated power series, proved correct, and
evaluated by the kernel.
-/

open PowerSeries OMA.S_mo_385819

namespace OMA.P_mo_385819

/-- Entry of a coefficient list, with default 0. -/
def get : List ℤ → ℕ → ℤ
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: as, n + 1 => get as n

/-- Entrywise difference, truncated to the length of the first list. -/
def sub1 : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: as, d => (a - d.headD 0) :: sub1 as d.tail

/-- Multiplication by 1 - X ^ m on truncated coefficient lists. -/
def step (m : ℕ) (c : List ℤ) : List ℤ := sub1 c (List.replicate m 0 ++ c)

/-- Multiplication by the product of 1 - X ^ (k + 1) for k below N. -/
def mulP : ℕ → List ℤ → List ℤ
  | 0, c => c
  | N + 1, c => step (N + 1) (mulP N c)

/-- Multiplication by the j-th power of that product. -/
def pw (N : ℕ) : ℕ → List ℤ → List ℤ
  | 0, c => c
  | j + 1, c => mulP N (pw N j c)

/-- The list c holds the first L coefficients of f. -/
def Rep (L : ℕ) (c : List ℤ) (f : PowerSeries ℤ) : Prop :=
  c.length = L ∧ ∀ i < L, get c i = coeff i f

theorem length_sub1 : ∀ (c d : List ℤ), (sub1 c d).length = c.length
  | [], _ => rfl
  | _ :: as, d => by simp [sub1, length_sub1 as d.tail]

theorem get_nil (i : ℕ) : get [] i = 0 := by
  cases i <;> rfl

theorem get_sub1 : ∀ (c d : List ℤ) (i : ℕ), i < c.length → get (sub1 c d) i = get c i - get d i
  | [], _, _, h => absurd h (by simp)
  | a :: as, d, 0, _ => by cases d <;> simp [sub1, get]
  | a :: as, d, i + 1, h => by
      have h' : i < as.length := by simpa using h
      cases d with
      | nil =>
          show get (sub1 as []) i = get as i - get [] (i + 1)
          rw [get_sub1 as [] i h', get_nil, get_nil]
      | cons b bs =>
          show get (sub1 as bs) i = get as i - get bs i
          exact get_sub1 as bs i h'

theorem get_rep : ∀ (m : ℕ) (c : List ℤ) (i : ℕ),
    get (List.replicate m 0 ++ c) i = if i < m then 0 else get c (i - m)
  | 0, c, i => by simp
  | m + 1, c, 0 => by simp [List.replicate_succ, get]
  | m + 1, c, i + 1 => by
      rw [List.replicate_succ, List.cons_append]
      show get (List.replicate m 0 ++ c) i = _
      rw [get_rep m c i]
      by_cases h : i < m
      · rw [if_pos h, if_pos (by omega)]
      · rw [if_neg h, if_neg (by omega)]
        congr 1
        omega

theorem rep_step {L : ℕ} {c : List ℤ} {f : PowerSeries ℤ} (m : ℕ) (h : Rep L c f) :
    Rep L (step m c) (f * (1 - X ^ m)) := by
  obtain ⟨hl, hc⟩ := h
  refine ⟨by simp [step, length_sub1, hl], fun i hi => ?_⟩
  rw [step, get_sub1 _ _ i (by omega), get_rep, mul_sub, mul_one, map_sub, coeff_mul_X_pow',
    hc i hi]
  by_cases him : i < m
  · rw [if_pos him, if_neg (by omega)]
  · rw [if_neg him, if_pos (by omega), hc (i - m) (by omega)]

theorem rep_mulP {L : ℕ} : ∀ (N : ℕ) {c : List ℤ} {f : PowerSeries ℤ}, Rep L c f →
    Rep L (mulP N c) (f * ∏ k ∈ Finset.range N, (1 - X ^ (k + 1)))
  | 0, c, f, h => by simpa [mulP] using h
  | N + 1, c, f, h => by
      rw [Finset.prod_range_succ, ← mul_assoc]
      show Rep L (step (N + 1) (mulP N c)) _
      exact rep_step (N + 1) (rep_mulP N h)

theorem rep_pw {L : ℕ} (N : ℕ) : ∀ (j : ℕ) {c : List ℤ} {f : PowerSeries ℤ}, Rep L c f →
    Rep L (pw N j c) (f * (∏ k ∈ Finset.range N, (1 - X ^ (k + 1))) ^ j)
  | 0, c, f, h => by simpa [pw] using h
  | j + 1, c, f, h => by
      rw [pow_succ, ← mul_assoc]
      show Rep L (mulP N (pw N j c)) _
      exact rep_mulP N (rep_pw N j h)

theorem get_replicate (m i : ℕ) : get (List.replicate m 0) i = 0 := by
  have h := get_rep m [] i
  rw [List.append_nil] at h
  rw [h]
  split_ifs
  · rfl
  · exact get_nil _

/-- The truncated series 1. -/
def init : List ℤ := 1 :: List.replicate 53 0

theorem rep_init : Rep 54 init 1 := by
  refine ⟨by simp [init], fun i hi => ?_⟩
  rw [coeff_one]
  cases i with
  | zero => rfl
  | succ i =>
      rw [if_neg (Nat.succ_ne_zero i)]
      exact get_replicate 53 i

/-- The first 54 coefficients. -/
def lit : List ℤ := [1, -26, 299, -1950, 7475, -13754, -12220, 132756, -276575, 0, 1010100, -1486030, -519961, 2486300, 829725, -2215486, -11643060, 18523050, 16317925, -42861650, 0, 11010090, 59644221, -5743400, -138219900, 79631474, -64447293, 190305726, 197368275, -523231800, -99201921, 0, 873014519, 160509700, -1222259675, 305612684, -511748120, 355081636, 1089106200, 759784300, -698434100, -2494548030, 0, 0, 2468263525, 2158297050, 3767134280, -8192279446, -9594939900, 9772308650, 1157638599, 8018176686, -4483997699, 0]

theorem key : pw 54 26 init = lit := by
  decide +kernel

theorem lit_zeros : ∀ n < 54, (get lit n = 0 ↔ n ∈ ({9, 20, 31, 42, 43, 53} : Finset ℕ)) := by
  decide +kernel

theorem coeff_mul_one_sub_pow (f : PowerSeries ℤ) (m n : ℕ) (hn : n < m) :
    ∀ j : ℕ, coeff n (f * (1 - X ^ m) ^ j) = coeff n f
  | 0 => by simp
  | j + 1 => by
      rw [pow_succ, ← mul_assoc, mul_sub, mul_one, map_sub, coeff_mul_X_pow', if_neg (by omega),
        sub_zero, coeff_mul_one_sub_pow f m n hn j]

theorem stab (M n : ℕ) (hn : n ≤ M) : coeff n (eta26 (M + 1)) = coeff n (eta26 M) := by
  unfold eta26
  rw [Finset.prod_range_succ, mul_pow]
  exact coeff_mul_one_sub_pow _ (M + 1) n (by omega) 26

end OMA.P_mo_385819

open OMA.P_mo_385819 in
theorem OMA.solution : type_of% @OMA.S_mo_385819.main := by
  have hrep : Rep 54 lit (eta26 54) := by
    have h := rep_pw 54 26 rep_init
    rw [one_mul, key] at h
    exact h
  have hstab : ∀ M, 54 ≤ M → ∀ n < 54, coeff n (eta26 M) = coeff n (eta26 54) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => intro n _; rfl
    | succ M hM ih =>
        intro n hn
        rw [stab M n (by omega)]
        exact ih n hn
  refine ⟨stab, fun M hM => ?_⟩
  have hc : ∀ n < 54, coeff n (eta26 M) = get lit n := fun n hn =>
    (hstab M hM n hn).trans (hrep.2 n hn).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, fun n hn => ?_⟩
  · rw [hc 0 (by norm_num)]; rfl
  · rw [hc 1 (by norm_num)]; rfl
  · rw [hc 2 (by norm_num)]; rfl
  · rw [hc 3 (by norm_num)]; rfl
  · rw [hc 4 (by norm_num)]; rfl
  · rw [hc n hn]
    exact lit_zeros n hn
