import OMAReductions.R_mo_462360_R1
import Mathlib

namespace QuadraticBell
open Finset
open OMA.R_mo_462360_R1

private def b (n : ℕ) : ℚ := (n.bell : ℚ) / n.factorial

/- adapted from `BellLower.pow_le_factorial_mul_bell` in mo-462360.R1.lean -/
private theorem b_pos (n : ℕ) : 0 < b n := by
  have h := BellLower.pow_le_factorial_mul_bell 1 n
  simp at h
  have hb : 0 < (n.bell : ℚ) := by exact_mod_cast h
  exact div_pos hb (by positivity)

private def q (n : ℕ) : ℚ := b (n+1) / b n

private theorem q_pos (n : ℕ) : 0 < q n := div_pos (b_pos _) (b_pos _)

private theorem bell_rec (n : ℕ) :
    ((n:ℚ)+1)*b (n+1) =
      ∑ i ∈ range (n+1), b (n-i) / i.factorial := by
  apply (mul_left_inj' (show (n.factorial:ℚ) ≠ 0 by positivity)).mp
  rw [Finset.sum_mul]
  calc
    _ = ((n+1).bell:ℚ) := by
      simp only [b, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
      field_simp
    _ = ∑ i ∈ range (n+1), (n.choose i : ℚ) * (n-i).bell := by
      rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic, Nat.cast_sum]
      push_cast
      rfl
    _ = _ := by
      apply sum_congr rfl
      intro i hi
      have il : i ≤ n := by simpa [Nat.lt_succ_iff] using hi
      have eq : (n.choose i:ℚ)*i.factorial*(n-i).factorial=n.factorial := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial il
      simp only [b]
      rw [← eq]
      field_simp

set_option maxHeartbeats 1250000 in
/-- The consecutive ratios of the normalized Bell numbers decrease. -/
-- adapted from `BellShape.bell_central` in mo-462360.R1.lean
private theorem q_antitone : Antitone q := by
  let c (k : ℕ) : ℚ := ((k-1).factorial:ℚ)⁻¹
  let a (n i : ℕ) : ℚ := if i≤n then b (n-i) else 0

  have total_next (n : ℕ) :
      ∑ i ∈ range (n+1), c (i+1)*a n i = (n+1)*b (n+1) := by
    rw [bell_rec]
    apply sum_congr rfl
    intro i hi
    have hi' : i ≤ n := by simpa [Nat.lt_succ_iff] using hi
    simp only [a, if_pos hi', c, Nat.add_sub_cancel, div_eq_mul_inv, mul_comm]

  have total (n : ℕ) :
      ∑ i ∈ range (n+1), c i*a n i = (n+1)*b n := by
    cases n with
    | zero => simp [a,b,c]
    | succ n =>
      rw [Finset.sum_range_succ']
      have eq : ∑ i ∈ range (n+1), c (i+1)*a (n+1) (i+1) =
          ∑ i ∈ range (n+1), c (i+1)*a n i := by simp [a]
      rw [eq,total_next]
      simp [a,c]
      ring

  have compare_sum (S : Finset ℕ) (c d u v : ℕ→ℚ)
      (h : ∀i∈S, ∀j∈S, 0 ≤ (d i*c j-c i*d j)*(u i*v j-v i*u j)) :
      (∑i∈S,c i*u i)*(∑i∈S,d i*v i) ≤ (∑i∈S,d i*u i)*(∑i∈S,c i*v i) := by
    have pos : 0 ≤ ∑i∈S,∑j∈S, (d i*c j-c i*d j)*(u i*v j-v i*u j) :=
      sum_nonneg fun i hi => sum_nonneg fun j hj => h i hi j hj
    have expand (i j : ℕ) :
        (d i*c j-c i*d j)*(u i*v j-v i*u j) =
          (d i*u i)*(c j*v j) - (c i*u i)*(d j*v j) +
          (c i*v i)*(d j*u j) - (d i*v i)*(c j*u j) := by ring
    simp only [expand,sum_sub_distrib,sum_add_distrib,←mul_sum,←sum_mul] at pos
    linarith only [pos]

  have c_order {i j : ℕ} (le : i≤j) : c i*c (j+1) ≤ c (i+1)*c j := by
    have pos (i : ℕ) : 0<c i := by dsimp only [c]; positivity
    have step (i : ℕ) : c (i+1) = c i / max (i:ℚ) 1 := by
      cases i with
      | zero => norm_num [c]
      | succ i =>
        rw [max_eq_left (by norm_cast; omega : (1:ℚ) ≤ ((i+1:ℕ):ℚ))]
        simp only [c,Nat.add_sub_cancel,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
        rw [mul_inv_rev,div_eq_mul_inv]
    rw [step i,step j]
    have mn : max (i:ℚ) 1 ≤ max (j:ℚ) 1 := max_le_max_right 1 (by exact_mod_cast le)
    have pi : 0 < max (i:ℚ) 1 := lt_max_of_lt_right (by norm_num)
    have pj : 0 < max (j:ℚ) 1 := lt_max_of_lt_right (by norm_num)
    field_simp
    nlinarith only [mul_nonneg (mul_nonneg (pos i).le (pos j).le) (sub_nonneg.mpr mn)]

  have a_order {n i j : ℕ} (le : i≤j)
      (ih : ∀m, m<n → b (m+2)/b (m+1) ≤ b (m+1)/b m) :
      a (n+1) i*a n j ≤ a n i*a (n+1) j := by
    by_cases hj : j≤n
    · have hi : i≤n := le.trans hj
      have ant (x y : ℕ) (xy : x≤y) (yn : y≤n) :
          b (y+1)/b y ≤ b (x+1)/b x := by
        induction y with
        | zero =>
          have eq : x=0 := by omega
          simp [eq]
        | succ y h =>
          by_cases eq : x=y+1
          · subst x; rfl
          · exact (ih y (by omega)).trans (h (by omega) (by omega))
      have comp := (div_le_div_iff₀ (b_pos _) (b_pos _)).mp
        (ant (n-j) (n-i) (by omega) (by omega))
      simp [a,hi,hj,show i≤n+1 by omega,show j≤n+1 by omega,
        show n+1-i=n-i+1 by omega,show n+1-j=n-j+1 by omega,mul_comm] at *
      exact comp
    · have nonneg (k l : ℕ) : 0≤a k l := by dsimp only [a]; split <;> simp [le_of_lt (b_pos _)]
      rw [show a n j=0 by simp [a,hj],mul_zero]
      exact mul_nonneg (nonneg _ _) (nonneg _ _)

  have ratio_step (n : ℕ) : b (n+2)/b (n+1) ≤ b (n+1)/b n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have term {i j : ℕ} (ij : i≤j) :
          0 ≤ (c (i+1)*c j-c i*c (j+1))*(a n i*a (n+1) j-a (n+1) i*a n j) :=
        mul_nonneg (sub_nonneg.mpr (c_order ij)) (sub_nonneg.mpr (a_order ij ih))
      have comp := compare_sum (range (n+2)) c (fun i => c (i+1)) (a n) (a (n+1)) (by
        intro i _ j _
        rcases le_total i j with pos|neg
        · exact term pos
        · nlinarith only [term neg])
      have prev (f : ℕ→ℚ) : ∑ i ∈ range (n+2), f i*a n i = ∑ i ∈ range (n+1), f i*a n i := by
        rw [sum_range_succ]
        simp [a]
      rw [prev c,prev (fun i=>c (i+1)),total n,total (n+1),total_next n,total_next (n+1)] at comp
      apply (div_le_div_iff₀ (b_pos _) (b_pos _)).mpr
      push_cast at comp
      have h : 0 < ((n:ℚ)+1)*((n:ℚ)+1+1) := by positivity
      apply (mul_le_mul_iff_right₀ h).mp
      nlinarith only [comp]

  have ratio_antitone : Antitone fun n => b (n+1)/b n :=
    antitone_nat_of_succ_le ratio_step

  exact ratio_antitone

private theorem b_succ (n : ℕ) : b (n+1) = b n * q n := by
  rw [q, mul_comm, div_mul_cancel₀ _ (b_pos _).ne']

private theorem b_mul_pow_le (s k : ℕ) {u : ℚ} (hu : 0 ≤ u)
    (h : ∀ i < k, u ≤ q (s+i)) : b s * u^k ≤ b (s+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Nat.add_assoc, b_succ, ← mul_assoc]
    exact mul_le_mul (ih (fun i hi => h i (by omega))) (h k (by omega)) hu (b_pos _).le

private theorem b_le_mul_pow (s k : ℕ) {u : ℚ}
    (h : ∀ i < k, q (s+i) ≤ u) : b (s+k) ≤ b s * u^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Nat.add_assoc, b_succ, ← mul_assoc]
    exact mul_le_mul (ih (fun i hi => h i (by omega))) (h k (by omega))
      (q_pos _).le (by positivity [b_pos s, (q_pos (s+k)).le.trans (h k (by omega))])

/-- A fixed-length ratio of normalized Bell numbers decreases with its starting index. -/
private theorem rectangle {u v : ℕ} (h : u ≤ v) (k : ℕ) :
    b (v+k)*b u ≤ b (u+k)*b v := by
  induction k with
  | zero => simp [mul_comm]
  | succ k ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc, b_succ, b_succ]
    calc
      _ = (b (v+k)*b u)*q (v+k) := by ring
      _ ≤ (b (u+k)*b v)*q (u+k) :=
        mul_le_mul ih (q_antitone (show u+k ≤ v+k by omega)) (q_pos _).le
          (mul_nonneg (b_pos _).le (b_pos _).le)
      _ = _ := by ring

private theorem separation_of_symmetric {d j r s : ℕ} (hr : j ≤ r) (hs : j ≤ s)
    (h : 2*b (d+2*j)*b d ≤ b (d+j)^2) :
    2*b (d+r+s)*b d ≤ b (d+r)*b (d+s) := by
  have extend {r s k : ℕ} (h : 2*b (d+r+s)*b d ≤ b (d+r)*b (d+s)) :
      2*b (d+(r+k)+s)*b d ≤ b (d+(r+k))*b (d+s) := by
    have comp := rectangle (u:=d+r) (v:=d+r+s) (by omega) k
    apply (mul_le_mul_iff_right₀ (b_pos (d+r))).mp
    have e₁ : d+(r+k)+s = d+r+s+k := by omega
    have e₂ : d+(r+k) = d+r+k := by omega
    rw [e₁, e₂]
    calc
      _ = (b (d+r+s+k)*b (d+r))*(2*b d) := by ring
      _ ≤ (b (d+r+k)*b (d+r+s))*(2*b d) :=
        mul_le_mul_of_nonneg_right comp (by positivity [b_pos d])
      _ = b (d+r+k)*(2*b (d+r+s)*b d) := by ring
      _ ≤ b (d+r+k)*(b (d+r)*b (d+s)) := mul_le_mul_of_nonneg_left h (b_pos _).le
      _ = _ := by ring
  have h₀ : 2*b (d+j+j)*b d ≤ b (d+j)*b (d+j) := by
    simpa [Nat.two_mul, Nat.add_assoc, pow_two] using h
  have h₁ := extend (k:=r-j) h₀
  rw [Nat.add_sub_of_le hr] at h₁
  have h₂ : 2*b (d+j+r)*b d ≤ b (d+j)*b (d+r) := by
    simpa [Nat.add_right_comm d j r, mul_comm] using h₁
  have h₃ := extend (k:=s-j) h₂
  rw [Nat.add_sub_of_le hs] at h₃
  simpa [Nat.add_right_comm d s r, mul_comm] using h₃

private def x (n : ℕ) : ℚ := (q n)⁻¹

private theorem x_pos (n : ℕ) : 0 < x n := inv_pos.mpr (q_pos n)

private def term (y : ℚ) (i : ℕ) : ℚ := y^i / i.factorial

private def sectionSum (y : ℚ) (k : ℕ) : ℚ := ∑ i ∈ range (k+1), term y i

private theorem term_nonneg {y : ℚ} (hy : 0 ≤ y) (i : ℕ) : 0 ≤ term y i := by
  exact div_nonneg (pow_nonneg hy _) (by positivity)

private theorem upper_section (n : ℕ) :
    ((n:ℚ)+1)*q n ≤ sectionSum (x n) n := by
  apply (mul_le_mul_iff_left₀ (b_pos n)).mp
  rw [mul_assoc, q, div_mul_cancel₀ _ (b_pos n).ne', bell_rec]
  unfold sectionSum
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  have il : i ≤ n := by simpa [Nat.lt_succ_iff] using hi
  have h := b_mul_pow_le (n-i) i (q_pos n).le (fun t ht =>
    q_antitone (show n-i+t ≤ n by omega))
  rw [Nat.sub_add_cancel il] at h
  have hp : 0 < q n ^ i := pow_pos (q_pos n) _
  have h' := (le_div_iff₀ hp).mpr h
  rw [term, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa [x, inv_pow, div_eq_mul_inv, mul_comm] using h'

private theorem lower_section (a k : ℕ) :
    sectionSum (x a) k ≤ ((a+k:ℕ):ℚ)*q a + q a := by
  let n := a+k
  apply (mul_le_mul_iff_left₀ (b_pos n)).mp
  rw [show ((n:ℚ)*q a + q a) = ((n:ℚ)+1)*q a by ring]
  have factor : ((n:ℚ)+1)*q n*b n = ∑ i ∈ range (n+1), b (n-i)/i.factorial := by
    rw [mul_assoc, q, div_mul_cancel₀ _ (b_pos n).ne', bell_rec]
  calc
    _ = ∑ i ∈ range (k+1), term (x a) i * b n := sum_mul ..
    _ ≤ ∑ i ∈ range (k+1), b (n-i)/i.factorial := by
      apply sum_le_sum
      intro i hi
      have il : i ≤ k := by simpa [Nat.lt_succ_iff] using hi
      have hn : i ≤ n := by dsimp [n]; omega
      have h := b_le_mul_pow (n-i) i (fun t _ =>
        q_antitone (show a ≤ n-i+t by dsimp [n]; omega))
      rw [Nat.sub_add_cancel hn] at h
      have hp : 0 < q a ^ i := pow_pos (q_pos a) _
      have h' := (div_le_iff₀ hp).mpr h
      unfold term x
      rw [inv_pow, ← one_div]
      calc
        _ = (b n / q a ^ i) / i.factorial := by ring
        _ ≤ _ := div_le_div_of_nonneg_right h' (by positivity)
    _ ≤ ∑ i ∈ range (n+1), b (n-i)/i.factorial :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by dsimp [n]; omega))
        (fun i _ _ => by positivity [b_pos (n-i)])
    _ = ((n:ℚ)+1)*q n*b n := factor.symm
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (q_antitone (Nat.le_add_right a k)) (by positivity))
        (b_pos n).le

private theorem term_step (y : ℚ) (i : ℕ) :
    term y (i+1) = term y i * (y/((i:ℚ)+1)) := by
  simp only [term, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, pow_succ]
  field_simp

private theorem term_mono {y z : ℚ} (hy : 0 ≤ y) (h : y ≤ z) (i : ℕ) :
    term y i ≤ term z i :=
  div_le_div_of_nonneg_right (pow_le_pow_left₀ hy h _) (by positivity)

private theorem x_le_eight {a : ℕ} (ha : a ≤ 17420) : x a ≤ 8 := by
  by_contra! h
  have qsmall : q a ≤ 1/8 := by
    have hh : 8 ≤ (q a)⁻¹ := h.le
    rw [← one_div, le_div_iff₀ (q_pos a)] at hh
    linarith
  have hmono : sectionSum 8 12 ≤ sectionSum (x a) 12 := by
    apply sum_le_sum
    intro i _
    exact term_mono (by norm_num) h.le _
  have hlow := (hmono.trans (lower_section a 12))
  have H : ((a:ℚ)+13)*q a ≤ (17433:ℚ)/8 := by
    have ha' : (a:ℚ) ≤ 17420 := by exact_mod_cast ha
    have H := mul_le_mul (show (a:ℚ)+13 ≤ 17433 by linarith) qsmall (q_pos _).le
      (show (0:ℚ) ≤ 17433 by norm_num)
    linarith
  have H' : sectionSum 8 12 ≤ ((a:ℚ)+13)*q a := by
    push_cast at hlow
    linarith
  have hn : ¬ sectionSum 8 12 ≤ (17433:ℚ)/8 := by decide +kernel
  exact hn (H'.trans H)

private theorem term_le_ratio {y c : ℚ} (hy : 0 ≤ y) (hc : 0 ≤ c)
    (a : ℕ) (h : ∀ i ≥ a, y/((i:ℚ)+1) ≤ c) (k : ℕ) :
    term y (a+k) ≤ term y a * c^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, term_step, pow_succ, ← mul_assoc]
    exact mul_le_mul ih (h (a+k) (Nat.le_add_right ..)) (by positivity)
      (mul_nonneg (term_nonneg hy _) (pow_nonneg hc _))

private theorem upper_truncated {y : ℚ} (hy : 0 ≤ y) (hy' : y ≤ 8) (n : ℕ) :
    sectionSum y n ≤ (9/8)*sectionSum y 18 := by
  have section_nonneg : 0 ≤ sectionSum y 18 :=
    sum_nonneg fun i _ => term_nonneg hy _
  by_cases hn : n ≤ 18
  · calc
      _ ≤ sectionSum y 18 := sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
        (fun i _ _ => term_nonneg hy _)
      _ ≤ _ := by linarith
  have term18 : term y 18 ≤ (1/8)*sectionSum y 18 := by
    have h := term_le_ratio hy (show (0:ℚ) ≤ 3/5 by norm_num) 13 (by
      intro i hi
      have hi' : (13:ℚ) ≤ i := by exact_mod_cast hi
      rw [div_le_iff₀ (by positivity)]
      linarith) 5
    have hh : term y 13 ≤ sectionSum y 18 :=
      single_le_sum (fun i _ => term_nonneg hy i) (mem_range.mpr (by decide : 13 < 18+1))
    norm_num at h
    linarith [term_nonneg hy 13]
  have htail (k : ℕ) : term y (19+k) ≤ (term y 18 / 2) * (1/2)^k := by
    have h := term_le_ratio hy (show (0:ℚ) ≤ 1/2 by norm_num) 18 (by
      intro i hi
      have hi' : (18:ℚ) ≤ i := by exact_mod_cast hi
      rw [div_le_iff₀ (by positivity)]
      linarith) (k+1)
    rw [pow_succ, show 18+(k+1)=19+k by omega] at h
    convert h using 1
    ring
  have geom (k : ℕ) : ∑ i ∈ range k, (1/2:ℚ)^i ≤ 2 := by
    have h := geom_sum_mul_neg (1/2:ℚ) k
    have hp : 0 ≤ (1/2:ℚ)^k := by positivity
    linarith
  have split : range (n+1) = range 19 ∪ Ico 19 (n+1) := by
    ext i
    simp only [mem_range, mem_union, mem_Ico]
    omega
  have dis : Disjoint (range 19) (Ico 19 (n+1)) := by
    apply disjoint_left.mpr
    intro i hi hj
    have := mem_range.mp hi
    have := (mem_Ico.mp hj).1
    omega
  unfold sectionSum
  rw [split, sum_union dis, sum_Ico_eq_sum_range]
  have hh : (∑ i ∈ range (n+1-19), term y (19+i)) ≤ term y 18 := by
    calc
      _ ≤ ∑ i ∈ range (n+1-19), (term y 18 / 2) * (1/2)^i :=
        sum_le_sum fun i _ => htail i
      _ = (term y 18 / 2) * ∑ i ∈ range (n+1-19), (1/2:ℚ)^i := (mul_sum ..).symm
      _ ≤ (term y 18 / 2)*2 :=
        mul_le_mul_of_nonneg_left (geom _) (by positivity [term_nonneg hy 18])
      _ = _ := by ring
  change term y 18 ≤ (1/8)*(∑ i ∈ range 19, term y i) at term18
  simp only [Nat.add_comm _ 19]
  linarith

/-- The Bell recurrence compares a full exponential sum at the later index
with a truncated one at the earlier index. The index gap forces a decrease
in the consecutive Bell ratios. -/
private theorem q_gap {a c : ℕ} (hac : a ≤ c) (hc : c ≤ 17420)
    (hgap : 27*(a+19) ≤ 16*(c+1)) : 2*q c^38 ≤ q a^38 := by
  let z := q a / q c
  have z_one : 1 ≤ z := (one_le_div (q_pos _)).mpr (q_antitone hac)
  have z_pos : 0 < z := by linarith
  have zq : z*q c = q a := div_mul_cancel₀ _ (q_pos _).ne'
  have zx : x c = x a*z := by
    unfold x z
    field_simp [(q_pos a).ne', (q_pos c).ne']
  have comparison : sectionSum (x c) 18 ≤ sectionSum (x a) 18 * z^18 := by
    unfold sectionSum
    rw [sum_mul]
    apply sum_le_sum
    intro i hi
    have hi' : i ≤ 18 := by simpa [Nat.lt_succ_iff] using hi
    rw [zx, term, mul_pow]
    calc
      _ = term (x a) i * z^i := by unfold term; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ z_one hi')
        (term_nonneg (x_pos a).le _)
  have low : sectionSum (x a) 18 ≤ ((a:ℚ)+19)*q a := by
    have h := lower_section a 18
    push_cast at h
    linarith
  have main : ((c:ℚ)+1)*q c ≤ ((9/8)*((a:ℚ)+19))*z^19*q c := by
    calc
      _ ≤ sectionSum (x c) c := upper_section c
      _ ≤ (9/8)*sectionSum (x c) 18 := upper_truncated (x_pos c).le (x_le_eight hc) c
      _ ≤ (9/8)*(sectionSum (x a) 18*z^18) :=
        mul_le_mul_of_nonneg_left comparison (by norm_num)
      _ ≤ (9/8)*((((a:ℚ)+19)*q a)*z^18) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right low (pow_nonneg z_pos.le _))
          (by norm_num)
      _ = _ := by rw [← zq, pow_succ]; ring
  have hcast : 27*((a:ℚ)+19) ≤ 16*((c:ℚ)+1) := by exact_mod_cast hgap
  have h19 : (3/2:ℚ) ≤ z^19 := by
    apply (mul_le_mul_iff_left₀ (show (0:ℚ) < (9/8)*((a:ℚ)+19) by positivity)).mp
    have h := (mul_le_mul_iff_left₀ (q_pos c)).mp main
    linarith only [h,hcast]
  have h38 := pow_le_pow_left₀ (show (0:ℚ) ≤ 3/2 by norm_num) h19 2
  rw [← pow_mul] at h38
  have hz38 : (2:ℚ) ≤ z^38 := by norm_num at h38 ⊢; linarith
  have hh := mul_le_mul_of_nonneg_right hz38 (pow_nonneg (q_pos c).le 38)
  rwa [← mul_pow, zq] at hh

/-- Compare the first 38 ratios below the midpoint with the last 38 above it.
The intermediate products are ordered by log-concavity. -/
private theorem symmetric_large {d j : ℕ} (hd : d < j) (hj : 101 ≤ j)
    (hn : d+2*j ≤ 17420) :
    2*b (d+2*j)*b d ≤ b (d+j)^2 := by
  let a := d+37
  let c := d+j+(j-38)
  have hac : a ≤ c := by dsimp [a,c]; omega
  have hc : c ≤ 17420 := by dsimp [c]; omega
  have hgap : 27*(a+19) ≤ 16*(c+1) := by dsimp [a,c]; omega
  have gap := q_gap hac hc hgap
  have upper := b_le_mul_pow c 38 (u:=q c) (fun i _ => q_antitone (Nat.le_add_right c i))
  rw [show c+38=d+2*j by dsimp [c]; omega] at upper
  have lower := b_mul_pow_le d 38 (q_pos a).le
    (fun i hi => q_antitone (show d+i≤a by dsimp [a]; omega))
  have rect := rectangle (u:=d+38) (v:=d+j) (by omega) (j-38)
  rw [show d+38+(j-38)=d+j by omega] at rect
  change b c*b (d+38) ≤ b (d+j)*b (d+j) at rect
  calc
    _ ≤ 2*(b c*q c^38)*b d :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left upper (by norm_num)) (b_pos _).le
    _ = (b c*b d)*(2*q c^38) := by ring
    _ ≤ (b c*b d)*q a^38 := mul_le_mul_of_nonneg_left gap (by positivity [b_pos c, b_pos d])
    _ = b c*(b d*q a^38) := by ring
    _ ≤ b c*b (d+38) := mul_le_mul_of_nonneg_left lower (b_pos c).le
    _ ≤ _ := by simpa [pow_two] using rect

private def pascal : ℕ → List ℕ
  | 0 => [1]
  | n+1 =>
    let row := pascal n
    List.zipWith (·+·) (0 :: row) (row ++ [0])

private theorem pascal_eq (n : ℕ) : pascal n = List.ofFn (fun i : Fin (n+1) => n.choose i) := by
  induction n with
  | zero => simp [pascal, List.ofFn_succ]
  | succ n ih =>
    rw [pascal, ih]
    let row := List.ofFn (fun i : Fin (n+1) => n.choose i)
    change List.zipWith (·+·) (0::row) (row ++ [0]) = _
    have hl : row.length = n+1 := List.length_ofFn
    apply List.ext_getElem
    · simp [List.length_zipWith, hl]
    · intro i il ir
      rw [List.getElem_zipWith, List.getElem_ofFn]
      cases i with
      | zero =>
        rw [List.getElem_cons_zero, List.getElem_append_left (by omega : 0 < row.length)]
        simp [row]
      | succ i =>
        rw [List.getElem_cons_succ, Nat.choose_succ_succ]
        have h₁ : i < row.length := by
          rw [List.length_zipWith] at il
          simp [hl] at il
          omega
        have h₁' : row[i] = n.choose i := by exact List.getElem_ofFn _
        rw [h₁']
        by_cases hi : i+1 < row.length
        · rw [List.getElem_append_left hi]
          exact congrArg (n.choose i + ·) (List.getElem_ofFn _)
        · have h₂ : i + 1 = row.length := by omega
          rw [List.getElem_append_right (by omega)]
          have hsub : i+1-row.length = 0 := by omega
          have hz : ([0] : List ℕ)[i+1-row.length]'(by simp [hsub]) = 0 := by simp [hsub]
          rw [hz, Nat.choose_eq_zero_of_lt (by omega : n < i+1)]

/-- The Bell recurrence gives the descending list of Bell numbers through index `n`. -/
private def bellRow : ℕ → List ℕ
  | 0 => [1]
  | n+1 =>
    let prev := bellRow n
    (List.zipWith (·*·) (pascal n) prev).sum :: prev

private theorem bellRow_eq (n : ℕ) :
    bellRow n = List.ofFn (fun i : Fin (n+1) => (n-i).bell) := by
  induction n with
  | zero => simp [bellRow, List.ofFn_succ]
  | succ n ih =>
    rw [bellRow, pascal_eq, ih]
    have h : List.zipWith (·*·) (List.ofFn fun i : Fin (n+1) => n.choose i)
          (List.ofFn fun i : Fin (n+1) => (n-i).bell)
          = List.ofFn (fun i : Fin (n+1) => n.choose i*(n-i).bell) := by
        apply List.ext_getElem
        · simp [List.length_zipWith]
        · intro i _ _
          rw [List.getElem_zipWith, List.getElem_ofFn, List.getElem_ofFn, List.getElem_ofFn]
    have hs : (List.ofFn (fun i : Fin (n+1) => n.choose i*(n-i).bell)).sum = (n+1).bell := by
      rw [List.sum_ofFn, Nat.bell_succ, ← Nat.range_succ_eq_Iic]
      exact Fin.sum_univ_eq_sum_range (fun i => n.choose i * (n-i).bell) (n+1)
    rw [h, hs]
    conv_rhs => rw [List.ofFn_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub]

private def values : List ℕ := (bellRow 299).reverse

private theorem value_eq (i : ℕ) (hi : i < 300) : values.getD i 0 = i.bell := by
  rw [values, bellRow_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
    (by simpa only [List.length_reverse, List.length_ofFn] using hi), Option.getD_some, List.getElem_reverse, List.getElem_ofFn]
  simp only [List.length_ofFn]
  congr 1
  omega

private def validPair (vals : List ℕ) (d j : ℕ) : Prop :=
  2 * vals.getD (d+2*j) 0 * vals.getD d 0 * (d+j).factorial^2 ≤
    (vals.getD (d+j) 0)^2 * (d+2*j).factorial * d.factorial

private instance (vals : List ℕ) (d j : ℕ) : Decidable (validPair vals d j) :=
  inferInstanceAs (Decidable (_ ≤ _ : Prop))

private def allValid (vals : List ℕ) : Bool :=
  (List.range 101).all fun j =>
    if 4 ≤ j then (List.range j).all fun d => decide (validPair vals d j) else true

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
/-- The finite range of symmetric inequalities after clearing factorial denominators. -/
private theorem all_valid : allValid values = true := by decide +kernel

private theorem symmetric_small {d j : ℕ} (hd : d < j) (hj : 4 ≤ j) (hj' : j < 101) :
    2*b (d+2*j)*b d ≤ b (d+j)^2 := by
  have rows := List.all_eq_true.mp all_valid j (List.mem_range.mpr hj')
  have row : (List.range j).all (fun d => decide (validPair values d j)) = true := by
    simpa only [if_pos hj] using rows
  have h := of_decide_eq_true (List.all_eq_true.mp row d (List.mem_range.mpr hd))
  unfold validPair at h
  rw [value_eq _ (by omega), value_eq _ (by omega), value_eq _ (by omega)] at h
  have cast : (2:ℚ) * (d+2*j).bell * d.bell * ((d+j).factorial:ℚ)^2 ≤
      ((d+j).bell:ℚ)^2 * (d+2*j).factorial * d.factorial := by exact_mod_cast h
  unfold b
  field_simp
  linarith only [cast]

private def mark (j : ℕ) (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ r ∈ Icc j n, n.choose r * f (n-r)

private theorem mark_normalize (j n : ℕ) (f : ℕ → ℕ) :
    (mark j f n : ℚ)/n.factorial =
      ∑ r ∈ Icc j n, ((f (n-r):ℚ)/(n-r).factorial)/r.factorial := by
  rw [mark, Nat.cast_sum, sum_div]
  apply sum_congr rfl
  intro r hr
  have hc : (n.choose r:ℚ)*r.factorial*(n-r).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (mem_Icc.mp hr).2
  have hchoose : (n.choose r:ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (mem_Icc.mp hr).2).ne'
  push_cast
  rw [← hc]
  field_simp

/-- The product of the one-mark sums contains all pairs of sizes in the
two-mark sum. The normalized Bell inequality compares their contributions. -/
private theorem discriminant_of_separation {n j : ℕ}
    (sep : ∀ r ∈ Icc j n, ∀ s ∈ Icc j (n-r),
      2*b n*b (n-r-s) ≤ b (n-r)*b (n-s)) :
    2*n.bell*mark j (mark j Nat.bell) n ≤ (mark j Nat.bell n)^2 := by
  have nonneg (i r : ℕ) : 0 ≤ b (n-i)/(r.factorial:ℚ) := by
    positivity [b_pos (n-i)]
  have normalized :
      2*b n*((mark j (mark j Nat.bell) n:ℚ)/n.factorial)
        ≤ ((mark j Nat.bell n:ℚ)/n.factorial)^2 := by
    rw [mark_normalize j n (mark j Nat.bell), mark_normalize j n Nat.bell]
    simp only [mark_normalize j _ Nat.bell]
    change 2*b n*(∑ r ∈ Icc j n, (∑ s ∈ Icc j (n-r), b (n-r-s)/s.factorial)/r.factorial)
      ≤ (∑ r ∈ Icc j n, b (n-r)/r.factorial)^2
    rw [pow_two, sum_mul, mul_sum]
    apply sum_le_sum
    intro r hr
    rw [sum_div, mul_sum, mul_sum]
    calc
      _ ≤ ∑ s ∈ Icc j (n-r), (b (n-r)/(r.factorial:ℚ))*(b (n-s)/(s.factorial:ℚ)) := by
        apply sum_le_sum
        intro s hs
        have h := div_le_div_of_nonneg_right
          (div_le_div_of_nonneg_right (sep r hr s hs) (show (0:ℚ) ≤ s.factorial by positivity))
          (show (0:ℚ) ≤ r.factorial by positivity)
        convert h using 1 <;> ring
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        (fun s hs => mem_Icc.mpr ⟨(mem_Icc.mp hs).1, (mem_Icc.mp hs).2.trans (Nat.sub_le ..)⟩)
        (fun s _ _ => mul_nonneg (nonneg r r) (nonneg s s))
  have fac : (0:ℚ) < n.factorial := by positivity
  unfold b at normalized
  field_simp at normalized
  exact_mod_cast normalized

private theorem discriminant {n j : ℕ} (hj : 4 ≤ j) (hnLower : 2*j < n)
    (hnUpper : n < 3*j) (hn : n ≤ 17420) :
    2*n.bell*mark j (mark j Nat.bell) n ≤ (mark j Nat.bell n)^2 := by
  apply discriminant_of_separation
  intro r hr s hs
  have hr' := mem_Icc.mp hr
  have hs' := mem_Icc.mp hs
  let d := n-r-s
  have hd : d < j := by dsimp [d]; omega
  have hdj : d+2*j ≤ 17420 := by dsimp [d]; omega
  have hh : 2*b (d+2*j)*b d ≤ b (d+j)^2 := by
    by_cases h : j < 101
    · exact symmetric_small hd hj h
    · exact symmetric_large hd (by omega) hdj
  have sep := separation_of_symmetric hr'.1 hs'.1 hh
  rw [show d+r+s = n by dsimp [d]; omega,
      show d+r = n-s by dsimp [d]; omega,
      show d+s = n-r by dsimp [d]; omega, mul_comm (b (n-s))] at sep
  exact sep

end QuadraticBell

theorem OMA.solution : OMA.R_mo_462360_R1.H1 := by
  intro n j hj hjBound hnLower hnUpper
  change 2*n.bell*QuadraticBell.mark j (QuadraticBell.mark j Nat.bell) n ≤
    (QuadraticBell.mark j Nat.bell n)^2
  by_cases h : 4 ≤ j
  · exact QuadraticBell.discriminant h hnLower hnUpper (by omega)
  · have hc : (n=5 ∧ j=2) ∨ (n=7 ∧ j=3) ∨ (n=8 ∧ j=3) := by omega
    rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel
