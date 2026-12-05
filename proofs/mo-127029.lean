import OMAStatements.S_mo_127029
import Mathlib
open OMA.S_mo_127029
open Finset Filter
open scoped Topology BigOperators

namespace DyckMemory

def valid (m h : ℕ) : Prop := ∃ u, m = 2*u+h

noncomputable def up (m h : ℕ) : ℝ :=
  ((h:ℝ)+2)*((m:ℝ)-h)/(2*m*((h:ℝ)+1))

noncomputable def count (u h : ℕ) : ℝ :=
  ((h:ℝ)+1) * ((2*u+h).factorial : ℝ) /
    ((u.factorial : ℝ) * ((u+h+1).factorial : ℝ))

lemma count_pos (u h : ℕ) : 0 < count u h := by
  unfold count
  positivity

lemma up_range {m h : ℕ} (hm : 0 < m) (hv : valid m h) :
    0 ≤ up m h ∧ up m h ≤ 1 := by
  obtain ⟨u, rfl⟩ := hv
  unfold up
  push_cast
  have hu : 0 ≤ (u:ℝ) := by positivity
  have hh : 0 ≤ (h:ℝ) := by positivity
  have hm' : 0 < 2*(u:ℝ)+h := by exact_mod_cast hm
  constructor
  · exact div_nonneg (by nlinarith [mul_nonneg hu hh]) (by positivity)
  · apply (div_le_iff₀ (by positivity)).2
    nlinarith [mul_nonneg hu hh, sq_nonneg (h:ℝ)]

lemma up_zero (m : ℕ) (hm : 0 < m) : up m 0 = 1 := by
  have hm' : (m:ℝ) ≠ 0 := by positivity
  simp [up, hm']

lemma up_diag (m : ℕ) : up m m = 0 := by simp [up]

lemma count_up (u h : ℕ) :
    count (u+1) h * up (2*(u+1)+h) h = count u (h+1) := by
  have a : 2*(u+1)+h = (2*u+(h+1))+1 := by omega
  have b : u+1+h+1 = u+(h+1)+1 := by omega
  simp only [count, up, a, b, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, Nat.cast_ofNat]
  field_simp
  <;> ring

lemma count_down (u h : ℕ) :
    count u (h+1) * (1-up (2*u+(h+1)) (h+1)) = count u h := by
  have a : 2*u+(h+1) = (2*u+h)+1 := by omega
  have b : u+(h+1)+1 = (u+h+1)+1 := by omega
  simp only [count, up, a, b, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, Nat.cast_ofNat]
  field_simp
  <;> ring

def walk (h : ℕ) : List DyckStep → ℕ → Prop
  | [], j => h = j
  | .U :: l, j => walk (h+1) l j
  | .D :: l, j => 0 < h ∧ walk (h-1) l j

lemma walk_append (a b : List DyckStep) (h j : ℕ) :
    walk h (a++b) j ↔ ∃ z, walk h a z ∧ walk z b j := by
  induction a generalizing h with
  | nil => simp [walk]
  | cons x a ih => cases x <;> simp only [List.cons_append, walk, ih] <;> aesop

lemma walk_unique {h j k : ℕ} {l : List DyckStep}
    (a : walk h l j) (b : walk h l k) : j = k := by
  induction l generalizing h with
  | nil => exact a.symm.trans b
  | cons x l ih =>
    cases x
    · exact ih a b
    · exact ih a.2 b.2

lemma walk_counts (l : List DyckStep) (h j : ℕ) :
    walk h l j ↔
      (∀ i, (l.take i).count DyckStep.D ≤ h + (l.take i).count DyckStep.U) ∧
      j + l.count DyckStep.D = h + l.count DyckStep.U := by
  induction l generalizing h with
  | nil => simp [walk, eq_comm]
  | cons x l ih =>
    cases x
    · simp only [walk, ih, List.count_cons, beq_self_eq_true]
      constructor <;> rintro ⟨a,b⟩ <;> constructor
      · intro i
        cases i with
        | zero => simp
        | succ i =>
          have := a i
          simp [List.count_cons] at *
          omega
      · simp at b ⊢
        omega
      · intro i
        have := a (i+1)
        simp [List.count_cons] at *
        omega
      · simp at b ⊢
        omega
    · simp only [walk, ih]
      constructor
      · rintro ⟨hp,a,b⟩
        constructor
        · intro i
          cases i with
          | zero => simp
          | succ i =>
            have := a i
            simp [List.count_cons] at *
            omega
        · simp [List.count_cons] at *
          omega
      · rintro ⟨a,b⟩
        have hp := a 1
        simp [List.count_cons] at hp
        refine ⟨by omega, ?_, ?_⟩
        · intro i
          have := a (i+1)
          simp [List.count_cons] at *
          omega
        · simp [List.count_cons] at *
          omega

def prepend (x : DyckStep) : List DyckStep ↪ List DyckStep :=
  ⟨List.cons x, fun _ _ e => (List.cons.inj e).2⟩

@[simp] lemma prepend_apply (x : DyckStep) (l : List DyckStep) :
    prepend x l = x :: l := rfl

noncomputable def words : ℕ → ℕ → Finset (List DyckStep)
  | 0, h => if h = 0 then {[]} else ∅
  | m+1, h => ((words m (h+1)).map (prepend .U)) ∪
      (if h = 0 then ∅ else (words m (h-1)).map (prepend .D))

lemma mem_words (m h : ℕ) (l : List DyckStep) :
    l ∈ words m h ↔ l.length = m ∧ walk h l 0 := by
  classical
  induction m generalizing h l with
  | zero =>
    cases l <;> by_cases he : h = 0 <;> simp [words, walk, he]
  | succ m ih =>
    cases l with
    | nil => simp [words]; split <;> simp
    | cons x l =>
      cases x <;> by_cases he : h = 0 <;>
        simp [words, ih, walk, he, Nat.pos_of_ne_zero]

lemma words_disjoint (m h : ℕ) :
    Disjoint ((words m (h+1)).map (prepend .U))
      (if h = 0 then ∅ else (words m (h-1)).map (prepend .D)) := by
  classical
  by_cases he : h = 0
  · simp [he]
  · simp only [he, if_false, Finset.disjoint_left, Finset.mem_map]
    rintro _ ⟨a, _, rfl⟩ ⟨b, _, e⟩
    cases e

lemma valid_of_word {m h : ℕ} {l : List DyckStep} (hl : l ∈ words m h) :
    valid m h := by
  obtain ⟨hl, hw⟩ := (mem_words m h l).1 hl
  have hb := ((walk_counts l h 0).1 hw).2
  have hc : l.count DyckStep.U + l.count DyckStep.D = l.length := by
    clear hl hw hb
    have aux (a : List DyckStep) : a.count DyckStep.U + a.count DyckStep.D = a.length := by
      induction a with
      | nil => rfl
      | cons x a ih =>
        cases x <;> simp [List.count_cons] <;> omega
    exact aux l
  exact ⟨l.count DyckStep.U, by omega⟩

lemma words_invalid {m h : ℕ} (hv : ¬ valid m h) : words m h = ∅ :=
  Finset.eq_empty_iff_forall_notMem.2 fun _ hl => hv (valid_of_word hl)

lemma words_count (m h u : ℕ) (he : m = 2*u+h) :
    ((words m h).card : ℝ) = count u h := by
  classical
  induction m generalizing h u with
  | zero =>
    have : h = 0 := by omega
    have : u = 0 := by omega
    subst h
    subst u
    norm_num [words, count]
  | succ m ih =>
    rw [words, Finset.card_union_of_disjoint (words_disjoint m h)]
    by_cases hz : h = 0
    · subst h
      have hu : 0 < u := by omega
      obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u ≠ 0)
      simp only [if_true, Finset.card_empty, add_zero, Finset.card_map]
      rw [ih 1 u (by omega)]
      have hh := count_up u 0
      rw [up_zero _ (by omega), mul_one] at hh
      exact hh.symm
    · obtain ⟨h, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz
      simp only [Nat.succ_ne_zero, if_false, Finset.card_map, Nat.cast_add, Nat.succ_sub_one]
      rw [ih h u (by omega)]
      have hd := count_down u h
      cases u with
      | zero =>
        rw [words_invalid (by intro hv; obtain ⟨v,hv⟩ := hv; omega)]
        simp only [Finset.card_empty, Nat.cast_zero, zero_add]
        rw [mul_zero, zero_add] at hd
        rw [up_diag, sub_zero, mul_one] at hd
        exact hd.symm
      | succ u =>
        rw [ih (h+1+1) u (by omega)]
        have hu := count_up u (h+1)
        change count (u+1) (h+1) * (1-up (2*(u+1)+(h+1)) (h+1)) = _ at hd
        linarith

noncomputable def kernel (m h : ℕ) (f : ℕ → ℝ) : ℝ :=
  up m h * f (h+1) + (1-up m h) * f (h-1)

noncomputable def ev (j m h : ℕ) (f : ℕ → ℕ → ℝ) : ℝ :=
  match j with
  | 0 => f m h
  | j+1 => kernel m h (fun z => ev j (m-1) z f)

lemma valid_up {m h : ℕ} (hv : valid m h) (hp : up m h ≠ 0) :
    valid (m-1) (h+1) := by
  obtain ⟨u, rfl⟩ := hv
  cases u with
  | zero => simp [up_diag] at hp
  | succ u => exact ⟨u, by omega⟩

lemma valid_down {m h : ℕ} (hm : 0 < m) (hv : valid m h) (hp : up m h ≠ 1) :
    0 < h ∧ valid (m-1) (h-1) := by
  have hh : h ≠ 0 := fun e => hp (e ▸ up_zero m hm)
  obtain ⟨u, hu⟩ := hv
  exact ⟨by omega, u, by omega⟩

lemma kernel_mono {m h : ℕ} (hm : 0 < m) (hv : valid m h) {f g : ℕ → ℝ}
    (hle : ∀ z, valid (m-1) z → f z ≤ g z) :
    kernel m h f ≤ kernel m h g := by
  obtain ⟨a,b⟩ := up_range hm hv
  apply add_le_add
  · by_cases e : up m h = 0
    · simp [e]
    · exact mul_le_mul_of_nonneg_left (hle _ (valid_up hv e)) a
  · by_cases e : up m h = 1
    · simp [e]
    · exact mul_le_mul_of_nonneg_left (hle _ (valid_down hm hv e).2) (by linarith)

lemma kernel_affine (m h : ℕ) (a b : ℝ) (f g : ℕ → ℝ) :
    kernel m h (fun z => a*f z + b*g z) =
      a*kernel m h f + b*kernel m h g := by unfold kernel; ring

lemma ev_mono (j m h : ℕ) (hj : j ≤ m) (hv : valid m h) {f g : ℕ → ℕ → ℝ}
    (hle : ∀ z, valid (m-j) z → f (m-j) z ≤ g (m-j) z) :
    ev j m h f ≤ ev j m h g := by
  induction j generalizing m h with
  | zero => exact hle h (by simpa using hv)
  | succ j ih =>
    apply kernel_mono (by omega) hv
    intro z hz
    apply ih (m-1) z (by omega) hz
    have e : m-1-j = m-(j+1) := by omega
    simpa only [e] using hle

lemma ev_affine (j m h : ℕ) (a b : ℝ) (f g : ℕ → ℕ → ℝ) :
    ev j m h (fun r z => a*f r z + b*g r z) =
      a*ev j m h f + b*ev j m h g := by
  induction j generalizing m h with
  | zero => rfl
  | succ j ih => simp only [ev, ih, kernel_affine]

lemma ev_const (j m h : ℕ) (a : ℝ) :
    ev j m h (fun _ _ => a) = a := by
  induction j generalizing m h with
  | zero => rfl
  | succ j ih => simp only [ev, ih, kernel]; ring

lemma ev_snoc (j m h : ℕ) (f : ℕ → ℕ → ℝ) :
    ev (j+1) m h f =
      ev j m h (fun r z => kernel r z (fun w => f (r-1) w)) := by
  induction j generalizing m h with
  | zero => rfl
  | succ j ih =>
    change kernel m h (fun z => ev (j+1) (m-1) z f) = _
    rw [ev]; simp only [ih]

lemma ev_mass (j m h : ℕ) (hj : j < m) (hv : valid m h) :
    0 ≤ ev j m h up ∧ ev j m h up ≤ 1 := by
  constructor
  · rw [← ev_const j m h 0]
    exact ev_mono j m h (by omega) hv fun z hz => (up_range (by omega) hz).1
  · rw [← ev_const j m h 1]
    exact ev_mono j m h (by omega) hv fun z hz => (up_range (by omega) hz).2

def height (_ : ℕ) (h : ℕ) : ℝ := (h:ℝ)+1

lemma up_expr {m h : ℕ} (hm : 0 < m) :
    2*up m h = 1-height m h/m+((m:ℝ)+1)/(m*height m h) := by
  have hm' : (m:ℝ) ≠ 0 := by positivity
  have hh : (h:ℝ)+1 ≠ 0 := by positivity
  unfold up height
  field_simp
  <;> ring

lemma kernel_height {m h : ℕ} (hm : 0 < m) :
    kernel m h (height (m-1)) = height m h + 2*up m h-1 := by
  by_cases e : h = 0
  · norm_num [e, kernel, height, up_zero m hm]
  · have hh : (0:ℕ) < h := by omega
    simp only [kernel, height, Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ h)]
    ring

lemma kernel_sq {m h : ℕ} (hm : 0 < m) :
    kernel m h (fun z => height (m-1) z ^ 2) =
      (1-2/(m:ℝ))*height m h^2 + 3 + 2/(m:ℝ) := by
  have hm' : (m:ℝ) ≠ 0 := by positivity
  have hh : (h:ℝ)+1 ≠ 0 := by positivity
  by_cases e : h = 0
  · simp [e, kernel, height, up_zero m hm]
    ring
  · simp only [kernel, height, up, Nat.cast_add, Nat.cast_one,
      Nat.cast_sub (by omega : 1 ≤ h)]
    field_simp
    <;> ring

lemma kernel_up {m h : ℕ} (hm : 1 < m) (hv : valid m h) :
    kernel m h (up (m-1)) ≤ up m h := by
  have hm' : (m:ℝ) ≠ 0 := by positivity
  have hr : (0:ℝ) < (m:ℝ)-1 := by
    have : (1:ℝ) < (m:ℝ) := by exact_mod_cast hm
    linarith
  have hc : ((m-1:ℕ):ℝ) = (m:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  by_cases e : h = 0
  · subst h
    simp only [kernel, up_zero m (by omega), zero_add, one_mul, sub_self, zero_mul, add_zero]
    exact (up_range (by omega) (valid_up hv (by simp [up_zero m (by omega)]))).2
  · have hh : (0:ℝ) < h := by exact_mod_cast (show 0 < h by omega)
    simp only [kernel, up, Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ h), hc]
    apply le_of_eq
    field_simp [ne_of_gt hh, ne_of_gt hr]
    <;> ring

lemma ev_step_mono (j m h : ℕ) (hj : j+1 < m) (hv : valid m h) :
    ev (j+1) m h up ≤ ev j m h up := by
  rw [ev_snoc]
  exact ev_mono j m h (by omega) hv fun z hz => kernel_up (by omega) hz

lemma ev_height_step (j m h : ℕ) (hj : j < m) (hv : valid m h) :
    ev (j+1) m h height = ev j m h height + 2*ev j m h up-1 := by
  rw [ev_snoc]
  have e : ev j m h (fun r z => kernel r z (height (r-1))) =
      ev j m h (fun r z => 1*height r z + 1*(2*up r z + (-1)*1)) := by
    apply le_antisymm <;> apply ev_mono j m h (by omega) hv <;> intro z hz <;>
      rw [kernel_height (by omega)] <;> linarith
  rw [e, ev_affine, ev_affine, ev_const]
  ring

lemma ev_sq_step (j m h : ℕ) (hj : j < m) (hv : valid m h) :
    ev (j+1) m h (fun r z => height r z^2) =
      (1-2/((m-j:ℕ):ℝ))*ev j m h (fun r z => height r z^2) +
        (3+2/((m-j:ℕ):ℝ)) := by
  rw [ev_snoc]
  have e : ev j m h (fun r z => kernel r z (fun w => height (r-1) w^2)) =
      ev j m h (fun r z => (1-2/((m-j:ℕ):ℝ))*height r z^2 + 1*(3+2/((m-j:ℕ):ℝ))) := by
    apply le_antisymm <;> apply ev_mono j m h (by omega) hv <;> intro z hz <;>
      rw [kernel_sq (by omega)] <;> linarith
  rw [e, ev_affine, ev_const, one_mul]

lemma ev_sq_nonneg (j m h : ℕ) (hj : j ≤ m) (hv : valid m h) :
    0 ≤ ev j m h (fun r z => height r z^2) := by
  rw [← ev_const j m h 0]
  exact ev_mono j m h hj hv fun z _ => sq_nonneg _

lemma ev_jensen (j m h : ℕ) (hj : j ≤ m) (hv : valid m h) :
    ev j m h height ^ 2 ≤ ev j m h (fun r z => height r z^2) := by
  let a := ev j m h height
  have hh := ev_mono j m h hj hv
    (f := fun r z => (2*a)*height r z + (-1)*a^2)
    (g := fun r z => height r z^2)
    (fun z _ => by nlinarith [sq_nonneg (height (m-j) z-a)])
  rw [ev_affine, ev_const] at hh
  change a^2 ≤ _
  nlinarith

lemma ev_sq_early (j m h : ℕ) (hj : j ≤ m) (hv : valid m h) :
    ev j m h (fun r z => height r z^2) ≤ height m h^2 + 5*j := by
  induction j with
  | zero => simp [ev]
  | succ j ih =>
    rw [ev_sq_step j m h (by omega) hv, Nat.cast_succ]
    have hr : (1:ℝ) ≤ ((m-j:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ m-j by omega)
    have hd : 2/((m-j:ℕ):ℝ) ≤ 2 := (div_le_iff₀ (by linarith)).2 (by linarith)
    nlinarith [ih (by omega), mul_nonneg (show 0 ≤ 2/((m-j:ℕ):ℝ) by positivity)
      (ev_sq_nonneg j m h (by omega) hv)]

lemma ev_sq_late (j m h : ℕ) (hj : j < m) (hv : valid m h) :
    ev j m h (fun r z => height r z^2) ≤
      (((m-j:ℕ):ℝ)/m)^2 * height m h^2 + 5*((m-j:ℕ):ℝ) := by
  have hm : (m:ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  induction j with
  | zero => simp [ev, hm]
  | succ j ih =>
    rw [ev_sq_step j m h (by omega) hv]
    let r : ℝ := ((m-j:ℕ):ℝ)
    have hr : 2 ≤ r := by dsimp [r]; exact_mod_cast (show 2 ≤ m-j by omega)
    have e : ((m-(j+1):ℕ):ℝ) = r-1 := by
      have ee : m-(j+1) = m-j-1 := by omega
      rw [ee, Nat.cast_sub (by omega : 1 ≤ m-j), Nat.cast_one]
    rw [e]
    change (1-2/r)*ev j m h (fun r z => height r z^2) + (3+2/r) ≤ _
    have hr' : 0 < r := by linarith
    have hc : 0 ≤ 1-2/r := by
      have := (div_le_iff₀ hr').2 (show (2:ℝ) ≤ 1*r by linarith)
      linarith
    apply le_trans (add_le_add_left (mul_le_mul_of_nonneg_left (ih (by omega)) hc) _)
    change (1-2/r)*((r/(m:ℝ))^2*height m h^2+5*r)+(3+2/r) ≤ _
    have he : (1-2/r)*(r/(m:ℝ))^2 ≤ ((r-1)/(m:ℝ))^2 := by
      have e' : ((r-1)/(m:ℝ))^2 - (1-2/r)*(r/(m:ℝ))^2 = (1/(m:ℝ))^2 := by
        field_simp
        <;> ring
      nlinarith [sq_nonneg (1/(m:ℝ))]
    have hf : (1-2/r)*(5*r)+(3+2/r) ≤ 5*(r-1) := by
      apply sub_nonneg.mp
      have e' : 5*(r-1)-((1-2/r)*(5*r)+(3+2/r)) = 2-2/r := by
        field_simp
        <;> ring
      rw [e']
      have := (div_le_iff₀ hr').2 (show (2:ℝ) ≤ 2*r by linarith)
      linarith
    nlinarith [mul_le_mul_of_nonneg_right he (sq_nonneg (height m h))]

lemma ev_gain (j m h : ℕ) (hj : j < m) (hv : valid m h) :
    (j+1:ℕ) * (2*ev j m h up-1) ≤ ev (j+1) m h height - height m h := by
  induction j with
  | zero => rw [ev_height_step 0 m h hj hv]; simp [ev]; linarith
  | succ j ih =>
    have a := ih (by omega)
    have b := ev_step_mono j m h hj hv
    have c := mul_le_mul_of_nonneg_left b (show (0:ℝ) ≤ ((j+1:ℕ):ℝ) by positivity)
    rw [ev_height_step (j+1) m h hj hv]
    push_cast at *
    nlinarith

lemma ev_upper (j m h : ℕ) (hj : j < m) (hv : valid m h) :
    2*ev j m h up-1 ≤ Real.sqrt (5/((j+1:ℕ):ℝ)) := by
  let s : ℝ := Real.sqrt (5/((j+1:ℕ):ℝ))
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s^2 = 5/((j+1:ℕ):ℝ) := Real.sq_sqrt (by positivity)
  have hc : (0:ℝ) < ((j+1:ℕ):ℝ) := by positivity
  have hss : (s*((j+1:ℕ):ℝ))^2 = 5*((j+1:ℕ):ℝ) := by
    rw [mul_pow, hs2]
    field_simp
  have a := ev_gain j m h hj hv
  have b := ev_jensen (j+1) m h (by omega) hv
  have c := ev_sq_early (j+1) m h (by omega) hv
  change 2*ev j m h up-1 ≤ s
  by_contra! hh
  have hd := mul_lt_mul_of_pos_left hh hc
  have he : height m h + s*((j+1:ℕ):ℝ) < ev (j+1) m h height := by linarith
  have hf : 0 ≤ height m h := by unfold height; positivity
  have hg := mul_nonneg hf (mul_nonneg hs hc.le)
  nlinarith [sq_lt_sq' (show -ev (j+1) m h height < height m h+s*((j+1:ℕ):ℝ) by
    nlinarith [mul_nonneg hs hc.le]) he]

lemma ev_lower (j m h : ℕ) (hj : j < m) (hv : valid m h) :
    -(height m h/m + Real.sqrt (5/((m-j:ℕ):ℝ))) ≤ 2*ev j m h up-1 := by
  let r : ℝ := ((m-j:ℕ):ℝ)
  let s : ℝ := Real.sqrt (5/r)
  have hr : 0 < r := by dsimp [r]; exact_mod_cast (show 0 < m-j by omega)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s^2 = 5/r := Real.sq_sqrt (by positivity)
  have hb : (r*s)^2 = 5*r := by rw [mul_pow, hs2]; field_simp
  have hh : 0 ≤ r/(m:ℝ)*height m h := by unfold height; positivity
  have ha := ev_jensen j m h (by omega) hv
  have hc := ev_sq_late j m h hj hv
  have hd : ev j m h height ≤ r/(m:ℝ)*height m h + r*s := by
    by_contra! e
    have ef := add_nonneg hh (mul_nonneg hr.le hs)
    have eg := sq_lt_sq' (show -ev j m h height < r/(m:ℝ)*height m h+r*s by linarith) e
    change _ ≤ (r/(m:ℝ))^2*height m h^2+5*r at hc
    rw [← mul_pow] at hc
    nlinarith [mul_nonneg hh (mul_nonneg hr.le hs)]
  have he := ev_mono j m h (by omega) hv
    (f := fun _ z => (-1/r)*height 0 z + 1*1)
    (g := fun r z => 2*up r z + 0*0)
    (fun z _ => by
      rw [zero_mul, add_zero, up_expr (by omega)]
      have : 0 ≤ (((m-j:ℕ):ℝ)+1)/(((m-j:ℕ):ℝ)*height (m-j) z) := by
        unfold height; positivity
      have e : (-1/r)*height 0 z = -height (m-j) z/((m-j:ℕ):ℝ) := by
        dsimp [r, height]; ring
      rw [e, one_mul]
      simp only [div_eq_mul_inv] at this ⊢
      linarith only [this])
  rw [ev_affine, ev_affine, ev_const, ev_const] at he
  have hf : ev j m h height/r ≤ height m h/m+s := by
    apply (div_le_iff₀ hr).2
    rw [show (height m h/m+s)*r = r/(m:ℝ)*height m h+r*s by ring]
    exact hd
  change (-1/r)*ev j m h height + 1*1 ≤ 2*ev j m h up + 0*0 at he
  rw [show (-1/r)*ev j m h height = -(ev j m h height/r) by ring] at he
  change -(height m h/m+s) ≤ _
  linarith

lemma up_gap {m h : ℕ} (hm : 0 < m) :
    1/(m:ℝ) ≤ up m h-up m (h+2) := by
  have a := up_expr (h:=h) hm
  have b := up_expr (h:=h+2) hm
  have hh : (0:ℝ) < height m h := by unfold height; positivity
  have hh' : (0:ℝ) < height m (h+2) := by unfold height; positivity
  have he : height m (h+2) = height m h + 2 := by simp [height, Nat.cast_add]; ring
  have hd : ((m:ℝ)+1)/(m*height m (h+2)) ≤ ((m:ℝ)+1)/(m*height m h) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    rw [he]
    gcongr
    linarith
  rw [he, add_div] at b
  rw [he] at hd
  simp only [div_eq_mul_inv] at a b hd ⊢
  linarith

lemma ev_adj (j m h : ℕ) (hj : j < m) (ha : valid m h) (hb : valid m (h+2)) :
    0 ≤ ev j m h up-ev j m (h+2) up ∧
      ev j m h up-ev j m (h+2) up ≤ ((m-j:ℕ):ℝ)/m := by
  induction j generalizing m h with
  | zero =>
    simp only [ev, Nat.sub_zero]
    have hm : (m:ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    rw [div_self hm]
    have a := up_range hj ha
    have b := up_range hj hb
    have c := up_gap (h:=h) hj
    have d : 0 ≤ 1/(m:ℝ) := by positivity
    constructor <;> linarith
  | succ j ih =>
    obtain ⟨pa,qa⟩ := up_range (by omega) ha
    obtain ⟨pb,qb⟩ := up_range (by omega) hb
    have hmR : (0:ℝ) < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
    let f := fun z => ev j (m-1) z up
    let B : ℝ := ((m-1-j:ℕ):ℝ)/((m-1:ℕ):ℝ)
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hu : 0 ≤ up m (h+2)*(f (h+1)-f (h+2+1)) ∧
      up m (h+2)*(f (h+1)-f (h+2+1)) ≤ up m (h+2)*B := by
      by_cases e : up m (h+2) = 0
      · simp [e]
      · have va := valid_up ha (by
          have := up_gap (h:=h) (by omega : 0 < m)
          have : 0 < 1/(m:ℝ) := by positivity
          linarith)
        have vb := valid_up hb e
        have ih' := ih (m-1) (h+1) (by omega) va (by convert vb using 1 <;> omega)
        exact ⟨mul_nonneg pb ih'.1, mul_le_mul_of_nonneg_left ih'.2 pb⟩
    have hd : 0 ≤ (1-up m h)*(f (h-1)-f (h+1)) ∧
      (1-up m h)*(f (h-1)-f (h+1)) ≤ (1-up m h)*B := by
      by_cases e : up m h = 1
      · simp [e]
      · obtain ⟨hp,va⟩ := valid_down (by omega) ha e
        have vb := (valid_down (by omega) hb (by
          have := up_gap (h:=h) (by omega : 0 < m)
          have : 0 < 1/(m:ℝ) := by positivity
          linarith)).2
        have eq : h-1+2 = h+1 := by omega
        have ih' := ih (m-1) (h-1) (by omega) va (by rw [eq]; exact vb)
        rw [eq] at ih'
        exact ⟨mul_nonneg (by linarith) ih'.1, mul_le_mul_of_nonneg_left ih'.2 (by linarith)⟩
    have eq : ev (j+1) m h up-ev (j+1) m (h+2) up =
        up m (h+2)*(f (h+1)-f (h+2+1)) + (1-up m h)*(f (h-1)-f (h+1)) := by
      simp only [ev, kernel]
      change _ * f (h+1) + _ * f (h-1) -
        (_ * f (h+2+1) + _ * f (h+2-1)) = _
      rw [show h+2-1 = h+1 by omega]
      ring
    rw [eq]
    refine ⟨add_nonneg hu.1 hd.1, ?_⟩
    apply le_trans (add_le_add hu.2 hd.2)
    rw [← add_mul]
    apply le_trans (mul_le_mul_of_nonneg_right _ hB)
    · have e : (1-1/(m:ℝ))*B = ((m-(j+1):ℕ):ℝ)/m := by
        dsimp [B]
        have hn : m-1-j = m-(j+1) := by omega
        rw [hn, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
        have hm : (m:ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
        have hn : (m:ℝ)-1 ≠ 0 := by
          have : (1:ℝ) < (m:ℝ) := by exact_mod_cast (show 1 < m by omega)
          linarith
        field_simp
      rw [e]
    · have := up_gap (h:=h) (by omega : 0 < m)
      linarith

lemma ev_gap (j m h d : ℕ) (hj : j < m)
    (ha : valid m h) (hb : valid m (h+2*d)) :
    0 ≤ ev j m h up-ev j m (h+2*d) up ∧
    ev j m h up-ev j m (h+2*d) up ≤ d*(((m-j:ℕ):ℝ)/m) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hv : valid m (h+2*d) := by obtain ⟨u,hu⟩ := hb; exact ⟨u+1, by omega⟩
    have a := ih hv
    have b := ev_adj j m (h+2*d) hj hv (by convert hb using 1 <;> omega)
    rw [show h+2*(d+1) = h+2*d+2 by omega]
    push_cast
    constructor <;> linarith [a.1,a.2,b.1,b.2]

lemma card_branches (m h : ℕ) (hv : valid (m+1) h) :
    ((words m (h+1)).card : ℝ) = ((words (m+1) h).card : ℝ)*up (m+1) h ∧
    (if h = 0 then 0 else ((words m (h-1)).card : ℝ)) =
      ((words (m+1) h).card : ℝ)*(1-up (m+1) h) := by
  obtain ⟨u,hu⟩ := hv
  rw [words_count _ _ _ hu]
  constructor
  · cases u with
    | zero =>
      have e : m+1 = h := by omega
      rw [e, up_diag, mul_zero, words_invalid (by intro hv; obtain ⟨v,hv⟩ := hv; omega)]
      simp
    | succ u =>
      rw [words_count _ _ u (by omega), hu]
      exact (count_up u h).symm
  · cases h with
    | zero => simp [up_zero (m+1) (by omega)]
    | succ h =>
      simp only [Nat.succ_ne_zero, if_false, Nat.succ_sub_one]
      rw [words_count _ _ u (by omega), hu]
      exact (count_down u h).symm

noncomputable def hit (j : ℕ) (x : DyckStep) (s : Finset (List DyckStep)) : ℝ :=
  by classical exact ((s.filter fun l => l[j]? = some x).card : ℝ)

lemma hit_succ (j m h : ℕ) (x : DyckStep) :
    hit (j+1) x (words (m+1) h) =
      hit j x (words m (h+1)) + (if h = 0 then 0 else hit j x (words m (h-1))) := by
  classical
  have H (s : Finset (List DyckStep)) (y : DyckStep) :
      hit (j+1) x (s.map (prepend y)) = hit j x s := by
    unfold hit
    have e : (s.map (prepend y)).filter (fun l => l[j+1]? = some x) =
        (s.filter (fun l => l[j]? = some x)).map (prepend y) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_map, prepend_apply]
      constructor
      · rintro ⟨⟨b,hb,rfl⟩,hs⟩
        exact ⟨b,⟨hb,by simpa using hs⟩,rfl⟩
      · rintro ⟨b,⟨hb,hs⟩,rfl⟩
        exact ⟨⟨b,hb,rfl⟩,by simpa using hs⟩
    rw [e, Finset.card_map]
  unfold hit at *
  rw [words.eq_def, Finset.filter_union, Finset.card_union_of_disjoint, Nat.cast_add, H]
  · split <;> simp_all
  · exact (words_disjoint m h).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

lemma hit_zero (m h : ℕ) (x : DyckStep) :
    hit 0 x (words (m+1) h) =
      if x = .U then ((words m (h+1)).card : ℝ)
      else if h = 0 then 0 else ((words m (h-1)).card : ℝ) := by
  classical
  have H (s : Finset (List DyckStep)) (y : DyckStep) :
      (s.map (prepend y)).filter (fun l => l[0]? = some x) =
        if y = x then s.map (prepend y) else ∅ := by
    ext l
    by_cases e : y = x <;> simp [Finset.mem_map, e] <;> aesop
  unfold hit
  rw [words, Finset.filter_union, H]
  cases x <;> by_cases e : h = 0 <;> simp [e, H]

noncomputable def terminal (x : DyckStep) (m h : ℕ) : ℝ :=
  if x = .U then up m h else 1-up m h

lemma hit_ev (j m h : ℕ) (x : DyckStep) (hj : j < m) :
    hit j x (words m h) = ((words m h).card : ℝ)*ev j m h (terminal x) := by
  by_cases hv : valid m h
  · induction j generalizing m h with
    | zero =>
      cases m with
      | zero => omega
      | succ m =>
        rw [hit_zero]
        have a := card_branches m h hv
        cases x <;> simp [ev, terminal, a.1, a.2]
    | succ j ih =>
      cases m with
      | zero => omega
      | succ m =>
        rw [hit_succ]
        have a := card_branches m h hv
        have aux (z : ℕ) : hit j x (words m z) =
            ((words m z).card : ℝ)*ev j m z (terminal x) := by
          by_cases hz : valid m z
          · exact ih m z (by omega) hz
          · simp [words_invalid hz, hit]
        rw [aux, aux, a.1]
        simp only [ev, kernel, Nat.succ_sub_one, Nat.add_one_sub_one]
        by_cases e : h = 0
        · rw [e, up_zero _ (by omega)]
          simp
        · rw [if_neg e] at a
          rw [if_neg e, a.2]
          ring
  · simp [words_invalid hv, hit]

lemma pathlen {n : ℕ} (p : PathOfSize n) : p.val.toList.length = 2*n := by
  rw [← DyckWord.two_mul_semilength_eq_length, p.property]

lemma path_walk {n : ℕ} (p : PathOfSize n) : walk 0 p.val.toList 0 := by
  simpa [walk_counts, p.val.count_D_le_count_U, p.val.count_U_eq_count_D]

def make {n : ℕ} (l : List DyckStep) (hlen : l.length = 2*n)
    (hw : walk 0 l 0) : PathOfSize n := by
  let p : DyckWord := ⟨l, by simpa [eq_comm] using ((walk_counts l 0 0).1 hw).2,
    by simpa using ((walk_counts l 0 0).1 hw).1⟩
  exact ⟨p, by have := p.two_mul_semilength_eq_length; change 2*p.semilength = l.length at this; omega⟩

lemma prefix_prob {n : ℕ} (a : List DyckStep) (h t : ℕ) (x : DyckStep)
    (ha : walk 0 a h) (hk : a.length < t) (ht : t ≤ 2*n)
    (hv : valid (2*n-a.length) h) :
    stepProbability (completions n a) t x =
      ev (t-1-a.length) (2*n-a.length) h (terminal x) := by
  classical
  let m := 2*n-a.length
  let j := t-1-a.length
  have mem (p : PathOfSize n) (hp : p ∈ completions n a) :
      p.val.toList.drop a.length ∈ words m h := by
    have e : p.val.toList.take a.length = a := by
      simpa [completions] using hp
    have hh := path_walk p
    rw [← List.take_append_drop a.length p.val.toList, e] at hh
    obtain ⟨z,hz,hz'⟩ := (walk_append _ _ _ _).1 hh
    have hz0 := walk_unique hz ha
    exact (mem_words _ _ _).2 ⟨by simp [m,pathlen], hz0 ▸ hz'⟩
  have build (l : List DyckStep) (hl : l ∈ words m h) :
      ∃ p ∈ completions n a, p.val.toList.drop a.length = l := by
    obtain ⟨hl,hw⟩ := (mem_words _ _ _).1 hl
    let p : PathOfSize n := make (a++l) (by simp [hl,m]; omega)
      ((walk_append _ _ _ _).2 ⟨h,ha,hw⟩)
    refine ⟨p, ?_, ?_⟩
    · simp only [completions, Finset.mem_filter, Finset.mem_univ, true_and]
      change (a++l).take a.length = a
      simp
    · change (a++l).drop a.length = l
      simp
  have inj (p q : PathOfSize n) (hp : p ∈ completions n a) (hq : q ∈ completions n a)
      (e : p.val.toList.drop a.length = q.val.toList.drop a.length) : p = q := by
    have hp' : p.val.toList.take a.length = a := by simpa [completions] using hp
    have hq' : q.val.toList.take a.length = a := by simpa [completions] using hq
    apply Subtype.ext
    apply DyckWord.ext
    rw [← List.take_append_drop a.length p.val.toList,
      ← List.take_append_drop a.length q.val.toList, hp', hq', e]
  have atstep (p : PathOfSize n) : TakesStep p t x ↔
      (p.val.toList.drop a.length)[j]? = some x := by
    simp [TakesStep, List.getElem?_drop, j, show a.length + (t-1-a.length) = t-1 by omega,
      show t-1-a.length+a.length = t-1 by omega]
  have c := Finset.card_bij (s := completions n a) (t := words m h)
    (fun p _ => p.val.toList.drop a.length) mem (fun p hp q hq e => inj p q hp hq e)
    (fun l hl => by obtain ⟨p,hp,e⟩ := build l hl; exact ⟨p,hp,e⟩)
  have d := Finset.card_bij (s := (completions n a).filter (fun p => TakesStep p t x))
    (t := (words m h).filter (fun l => l[j]? = some x))
    (fun p _ => p.val.toList.drop a.length)
    (fun p hp => by
      obtain ⟨hp,hs⟩ := Finset.mem_filter.1 hp
      exact Finset.mem_filter.2 ⟨mem p hp,(atstep p).1 hs⟩)
    (fun p hp q hq e => inj p q (Finset.mem_filter.1 hp).1 (Finset.mem_filter.1 hq).1 e)
    (fun l hl => by
      obtain ⟨hl,hs⟩ := Finset.mem_filter.1 hl
      obtain ⟨p,hp,e⟩ := build l hl
      exact ⟨p,Finset.mem_filter.2 ⟨hp,(atstep p).2 (e.symm ▸ hs)⟩,e⟩)
  unfold stepProbability
  rw [c,d]
  change hit j x (words m h) / (words m h).card = _
  rw [hit_ev _ _ _ _ (by dsimp [j,m]; omega), mul_comm, mul_div_assoc, div_self, mul_one]
  obtain ⟨u,hu⟩ := hv
  rw [words_count _ _ u hu]
  exact (count_pos _ _).ne'

lemma ev_add (a b m h : ℕ) (f : ℕ → ℕ → ℝ) :
    ev (a+b) m h f = ev a m h (fun r z => ev b r z f) := by
  induction a generalizing m h with
  | zero => simp [ev]
  | succ a ih =>
    rw [show a+1+b = (a+b)+1 by omega]
    simp only [ev, ih]

lemma ev_reach (k m h : ℕ) (hk : k ≤ m) (hv : valid m h) {f g : ℕ → ℕ → ℝ}
    (H : ∀ z, valid (m-k) z → z ≤ h+k → f (m-k) z ≤ g (m-k) z) :
    ev k m h f ≤ ev k m h g := by
  induction k generalizing m h with
  | zero => exact H h (by simpa using hv) (by omega)
  | succ k ih =>
    rw [ev, ev]
    unfold kernel
    have pr := up_range (by omega : 0 < m) hv
    have e : m-1-k = m-(k+1) := by omega
    apply add_le_add
    · by_cases hp : up m h = 0
      · simp [hp]
      · apply mul_le_mul_of_nonneg_left _ pr.1
        apply ih (m-1) (h+1) (by omega) (valid_up hv hp)
        intro z hz hz'
        rw [e] at *
        exact H z hz (by omega)
    · by_cases hp : up m h = 1
      · simp [hp]
      · apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr pr.2)
        apply ih (m-1) (h-1) (by omega) (valid_down (by omega) hv hp).2
        intro z hz hz'
        rw [e] at *
        exact H z hz (by omega)

lemma terminal_D (j m h : ℕ) : ev j m h (terminal .D) = 1-ev j m h up := by
  have e : terminal .D = fun r h => 1*1+(-1)*up r h := by
    funext r h
    simp [terminal, sub_eq_add_neg]
  rw [e, ev_affine, ev_const]
  ring

lemma near_bound (j m h z k : ℕ) (hj : j < m) (hh : h ≤ k) (hz : z ≤ k)
    (vh : valid m h) (vz : valid m z) :
    |ev j m h up-ev j m z up| ≤ k*(((m-j:ℕ):ℝ)/m) := by
  suffices H : ∀ a b : ℕ, a ≤ b → b ≤ k → valid m a → valid m b →
      |ev j m a up-ev j m b up| ≤ k*(((m-j:ℕ):ℝ)/m) by
    by_cases e : h ≤ z
    · exact H h z e hz vh vz
    · rw [abs_sub_comm]; exact H z h (by omega) hh vz vh
  intro a b hab hb va vb
  obtain ⟨u,hu⟩ := va
  obtain ⟨v,hv⟩ := vb
  have e : b = a+2*(u-v) := by omega
  have g := ev_gap j m a (u-v) hj ⟨u,hu⟩ (e ▸ ⟨v,hv⟩)
  rw [e, abs_of_nonneg g.1]
  exact g.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show u-v ≤ k by omega)) (by positivity))

end DyckMemory

open DyckMemory

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_127029.main := by
  classical
  intro initial t hf hn ht x
  apply Metric.tendsto_nhds.2
  intro ε he
  obtain ⟨R,hR⟩ := exists_nat_gt (5/(ε/4)^2)
  have root (s : ℕ) (hs : R ≤ s) : Real.sqrt (5/(s:ℝ)) ≤ ε/4 := by
    have hsr : 5/(ε/4)^2 < (s:ℝ) := hR.trans_le (by exact_mod_cast hs)
    have ep : 0 < (ε/4)^2 := by positivity
    have sp : 0 < (s:ℝ) := (div_nonneg (by norm_num) ep.le).trans_lt hsr
    apply (Real.sqrt_le_iff).2
    exact ⟨by linarith, (div_le_iff₀ sp).2 (by
      have := (div_lt_iff₀ ep).1 hsr
      nlinarith)⟩
  have en := (Metric.tendsto_nhds.1 hn) (min (1/2) (ε/(4*((R:ℝ)+1)))) (by positivity)
  have et := (Metric.tendsto_nhds.1 ht) (min (1/2) (1/(2*((R:ℝ)+1)))) (by positivity)
  filter_upwards [hf,en,et] with n hn0 hn1 ht1
  obtain ⟨hk,htn,p,hp⟩ := hn0
  let a := initial n
  let k := a.length
  let m := 2*n-k
  let j := t n-1-k
  have hm : j < m := by dsimp [j,m,k,a]; omega
  by_cases ek : k = 0
  · have ea : initial n = [] := List.length_eq_zero_iff.1 ek
    simpa [ea,completions,Real.dist_eq] using he
  have ep : p.val.toList.take k = a := by simpa [a,k,completions] using hp
  have pw := path_walk p
  rw [← List.take_append_drop k p.val.toList, ep] at pw
  obtain ⟨h,hw,hh⟩ := (walk_append _ _ _ _).1 pw
  have vh : valid m h := valid_of_word ((mem_words m h _).2 ⟨by simp [m,pathlen],hh⟩)
  have hhk : h ≤ k := by
    have b := ((walk_counts a 0 h).1 hw).2
    have c := List.count_le_length (a := DyckStep.U) (l := a)
    omega
  have p1 := prefix_prob a h (t n) x hw hk htn vh
  have p2 := prefix_prob ([] : List DyckStep) 0 (t n) x rfl (by simpa using (show 0 < t n by omega))
    htn (by exact ⟨n,by simp⟩)
  have eu : completions n [] = Finset.univ := by ext; simp [completions]
  rw [eu] at p2
  simp only [List.length_nil, Nat.sub_zero] at p2
  rw [show t n-1 = k+j by dsimp [j,k,a]; omega, ev_add] at p2
  have kn : (k:ℝ)/n < min (1/2) (ε/(4*((R:ℝ)+1))) := by
    simpa [k,a,Real.dist_eq,abs_of_nonneg (show 0 ≤ ((initial n).length:ℝ)/n by positivity)] using hn1
  have kt : (k:ℝ)/t n < min (1/2) (1/(2*((R:ℝ)+1))) := by
    simpa [k,a,Real.dist_eq,abs_of_nonneg (show 0 ≤ ((initial n).length:ℝ)/t n by positivity)] using ht1
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have tp : (0:ℝ) < t n := by exact_mod_cast (show 0 < t n by omega)
  have kp : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have km : k ≤ n := by
    have := (div_lt_iff₀ np).1 (lt_of_lt_of_le kn (min_le_left _ _))
    exact_mod_cast (show (k:ℝ) ≤ n by linarith)
  have nm : n ≤ m := by dsimp [m]; omega
  have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have jm : R ≤ j+1 := by
    have a1 := (div_lt_iff₀ tp).1 (lt_of_lt_of_le kt (min_le_left _ _))
    have a2 := (div_lt_iff₀ tp).1 (lt_of_lt_of_le kt (min_le_right _ _))
    rw [div_mul_eq_mul_div] at a2
    have a3 := (lt_div_iff₀ (show (0:ℝ) < 2*((R:ℝ)+1) by positivity)).1 a2
    have a4 : (R:ℝ)*2+2 ≤ (k:ℝ)*(2*((R:ℝ)+1)) := by nlinarith [mul_nonneg (sub_nonneg.mpr kp) (show (0:ℝ) ≤ R by positivity)]
    have a5 : ((j+1:ℕ):ℝ) + k = t n := by
      exact_mod_cast (show j+1+k = t n by dsimp [j,k,a]; omega)
    exact_mod_cast (show (R:ℝ) ≤ ((j+1:ℕ):ℝ) by linarith)
  have bound (z : ℕ) (vz : valid m z) (hz : z ≤ k) :
      |ev j m h up-ev j m z up| ≤ ε/2 := by
    by_cases hr : R ≤ m-j
    · have h1 := ev_upper j m h hm vh
      have h2 := ev_upper j m z hm vz
      have h3 := ev_lower j m h hm vh
      have h4 := ev_lower j m z hm vz
      have q (w : ℕ) (hw : w ≤ k) : height m w/m ≤ ε/2 := by
        have a1 := (div_lt_iff₀ np).1 (lt_of_lt_of_le kn (min_le_right _ _))
        rw [div_mul_eq_mul_div] at a1
        have a2 := (lt_div_iff₀ (show (0:ℝ) < 4*((R:ℝ)+1) by positivity)).1 a1
        have a3 : (n:ℝ) ≤ m := by exact_mod_cast nm
        have a4 : (w:ℝ) ≤ k := by exact_mod_cast hw
        apply (div_le_iff₀ mp).2
        unfold height
        nlinarith [mul_nonneg he.le (sub_nonneg.mpr a3),
          mul_nonneg (show (0:ℝ) ≤ k by positivity) (show (0:ℝ) ≤ R by positivity)]
      exact abs_le.2 ⟨by linarith [root _ hr,root _ jm,q h hhk,q z hz],
        by linarith [root _ hr,root _ jm,q h hhk,q z hz]⟩
    · apply (near_bound j m h z k hm hhk hz vh vz).trans
      rw [← mul_div_assoc]
      apply (div_le_iff₀ mp).2
      have a1 := (div_lt_iff₀ np).1 (lt_of_lt_of_le kn (min_le_right _ _))
      rw [div_mul_eq_mul_div] at a1
      have a2 := (lt_div_iff₀ (show (0:ℝ) < 4*((R:ℝ)+1) by positivity)).1 a1
      have a3 : (n:ℝ) ≤ m := by exact_mod_cast nm
      have a4 : ((m-j:ℕ):ℝ) ≤ R := by exact_mod_cast (show m-j ≤ R by omega)
      nlinarith [mul_nonneg he.le (sub_nonneg.mpr a3),
        mul_nonneg (show (0:ℝ) ≤ k by positivity) (sub_nonneg.mpr a4)]
  have bx (z : ℕ) (vz : valid m z) (hz : z ≤ k) :
      |ev j m h (terminal x)-ev j m z (terminal x)| ≤ ε/2 := by
    cases x
    · exact bound z vz hz
    · rw [terminal_D, terminal_D, show 1-ev j m h up-(1-ev j m z up) =
        -(ev j m h up-ev j m z up) by ring, abs_neg]
      exact bound z vz hz
  have kl : k ≤ 2*n := by omega
  have vl : valid (2*n) 0 := ⟨n,by simp⟩
  have lb := ev_reach k (2*n) 0 kl vl
    (f := fun _ _ => ev j m h (terminal x)-ε/2)
    (g := fun r z => ev j r z (terminal x))
    (fun z hz hzk => by have := (abs_le.1 (bx z hz (by omega))).2; linarith)
  have ub := ev_reach k (2*n) 0 kl vl
    (f := fun r z => ev j r z (terminal x))
    (g := fun _ _ => ev j m h (terminal x)+ε/2)
    (fun z hz hzk => by have := (abs_le.1 (bx z hz (by omega))).1; linarith)
  rw [ev_const] at lb ub
  change dist |stepProbability (completions n a) (t n) x - _| 0 < ε
  rw [Real.dist_eq, sub_zero, abs_abs, p1, p2]
  change |ev j m h (terminal x) - ev k (2*n) 0 (fun r z => ev j r z (terminal x))| < ε
  exact (abs_le.2 ⟨by linarith,by linarith⟩ : _ ≤ ε/2).trans_lt (by linarith)
