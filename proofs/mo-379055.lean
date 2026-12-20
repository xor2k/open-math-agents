import OMAStatements.S_mo_379055
import Mathlib

open OMA.S_mo_379055 Filter Topology Set
namespace OMA_Helpers
variable {n k B m : ℕ}

lemma grid_iff (z : Fin n → ℤ) :
    z ∈ grid n B m ↔ ∀ i, -(↑(B*(m+1) : ℕ) : ℤ) ≤ z i ∧ z i ≤ ↑(B*(m+1) : ℕ) := by
  unfold grid
  rw [Fintype.mem_piFinset]
  apply forall_congr'
  intro i
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨j,hj,he⟩
    omega
  · intro h
    exact ⟨(z i + ↑(B*(m+1) : ℕ)).toNat, by omega, by omega⟩

lemma box {z : Fin n → ℤ} (hz : z ∈ grid n B m) (i : Fin n) :
    |atGrid m z i| ≤ B := by
  simp only [atGrid, point, Rat.cast_div, Rat.cast_intCast, Rat.cast_add,
    Rat.cast_natCast, Rat.cast_one, abs_div, abs_of_pos (show (0:ℝ) < m+1 by positivity)]
  rw [div_le_iff₀ (by positivity)]
  have h : |z i| ≤ (↑(B*(m+1) : ℕ) : ℤ) := abs_le.mpr ((grid_iff z).mp hz i)
  exact_mod_cast h

lemma rounded {x : Fin n → ℝ} (hx : ∀ i, |x i| ≤ B) (m : ℕ) :
    ∃ z ∈ grid n B m, ∀ i, |atGrid m z i - x i| ≤ 1 / (m + 1 : ℝ) := by
  have hd : (0:ℝ) < m+1 := by positivity
  refine ⟨fun i => ⌊x i * (m+1 : ℝ)⌋, (grid_iff _).mpr ?_, ?_⟩
  · intro i
    obtain ⟨l,u⟩ := abs_le.mp (hx i)
    constructor
    · apply Int.le_floor.mpr
      push_cast
      rw [← neg_mul]
      exact mul_le_mul_of_nonneg_right l hd.le
    · have h := (Int.floor_le (x i * (m+1 : ℝ))).trans (mul_le_mul_of_nonneg_right u hd.le)
      exact_mod_cast h
  · intro i
    simp only [atGrid, point]
    push_cast
    rw [abs_le]
    constructor <;> field_simp <;>
      linarith [Int.floor_le ((m+1 : ℝ) * x i), Int.lt_floor_add_one ((m+1 : ℝ) * x i),
        Int.floor_le (x i * (m+1 : ℝ)), Int.lt_floor_add_one (x i * (m+1 : ℝ))]

lemma cast_eval (p : Term n) (y : Fin n → ℚ) :
    (p.eval y : ℝ) = p.value (fun i => y i) := by
  induction p <;> simp [Term.eval, Term.value, *]

lemma cont (p : Term n) : Continuous p.value := by
  induction p with
  | coord i => exact continuous_apply i
  | lit a => exact continuous_const
  | plus p q hp hq => exact hp.add hq
  | times p q hp hq => exact hp.mul hq

lemma size {x : Fin n → ℝ} (hx : ∀ i, |x i| ≤ B) (p : Term n) :
    |p.value x| ≤ (p.bound B : ℝ) := by
  induction p with
  | coord i => simp [Term.value, Term.bound]; linarith [hx i]
  | lit a => simp [Term.value, Term.bound]
  | plus p q hp hq =>
    simp only [Term.value, Term.bound, Rat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add hp hq)
  | times p q hp hq =>
    simp only [Term.value, Term.bound, Rat.cast_mul, Rat.cast_ofNat, abs_mul]
    exact mul_le_mul (by linarith [abs_nonneg (p.value x)]) hq (abs_nonneg _)
      (by linarith [abs_nonneg (p.value x)])

lemma close_val {x y : Fin n → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (hx : ∀ i, |x i| ≤ B) (hy : ∀ i, |y i| ≤ B) (h : ∀ i, |y i - x i| ≤ d)
    (p : Term n) : |p.value y - p.value x| ≤ (p.bound B : ℝ) * d := by
  induction p with
  | coord i =>
    simp only [Term.value, Term.bound, Rat.cast_add, Rat.cast_natCast, Rat.cast_one]
    nlinarith [h i, Nat.cast_nonneg (α := ℝ) B]
  | lit a => simp [Term.value, Term.bound, mul_nonneg (abs_nonneg _) hd]
  | plus p q hp hq =>
    simp only [Term.value, Term.bound, Rat.cast_add]
    rw [add_sub_add_comm, add_mul]
    exact (abs_add_le _ _).trans (add_le_add hp hq)
  | times p q hp hq =>
    simp only [Term.value, Term.bound, Rat.cast_mul, Rat.cast_ofNat]
    rw [show p.value y * q.value y - p.value x * q.value x =
      (p.value y - p.value x) * q.value y + p.value x * (q.value y - q.value x) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    have a := (abs_nonneg _).trans (size hx p)
    exact (add_le_add (mul_le_mul hp (size hy q) (abs_nonneg _) (mul_nonneg a hd))
      (mul_le_mul (size hx p) hq (abs_nonneg _) a)).trans (by apply le_of_eq; ring)

lemma tests {P : List (Term n)} {pin : Fin k → Fin n} {a : Fin k → ℚ} {z : Fin n → ℤ} :
    z ∈ search B m P pin a ↔ z ∈ grid n B m ∧
      (∀ p ∈ P, |p.value (atGrid m z)| ≤ (p.bound B : ℝ) / (m + 1)) ∧
      ∀ j, |atGrid m z (pin j) - (a j : ℝ)| ≤ 2 / (m + 1) := by
  unfold search
  rw [Finset.mem_filter]
  have e (p : Term n) : p.value (atGrid m z) = (p.eval (point m z) : ℝ) :=
    (cast_eval p _).symm
  simp only [e, atGrid]
  rw [show (2 : ℝ) / (m + 1) = ((2 / (m + 1) : ℚ) : ℝ) by push_cast; rfl]
  norm_cast

lemma vanishes {f : ℕ → ℝ} {x c : ℝ} {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    (hf : Tendsto f atTop (𝓝 x)) (h : ∀ i, |f i| ≤ c / (s i + 1 : ℝ)) : x = 0 := by
  have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hs
  have hl := le_of_tendsto_of_tendsto' hf.abs (ht.const_mul c)
    (fun i => by simpa [Function.comp_def, div_eq_mul_inv] using h i)
  simpa using hl

end OMA_Helpers
open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_379055.main := by
  intro n k B P pin a approx ha
  constructor
  · intro m x hx
    obtain ⟨hb,hp,hj⟩ := hx
    obtain ⟨z,hz,he⟩ := rounded hb m
    refine ⟨z, tests.mpr ⟨hz, ?_, ?_⟩, he⟩
    · intro p h
      simpa [hp p h, div_eq_mul_inv] using
        close_val (by positivity) hb (box hz) he p
    · intro j
      have h := he (pin j)
      rw [hj] at h
      apply (abs_sub_le _ (a j) _).trans
      rw [abs_sub_comm (a j)]
      have t := ha m j
      simp only [div_eq_mul_inv] at h t ⊢
      linarith
  · intro U ho hu
    by_contra hn
    obtain ⟨s,hs,hs'⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
    push Not at hs'
    choose z hz hout using hs'
    let y := fun i => atGrid (s i) (z i)
    have ht i := tests.mp (hz i)
    have hy : ∀ i, y i ∈ Icc (fun _ => -(B : ℝ)) (fun _ => (B : ℝ)) := by
      intro i
      exact ⟨fun j => (abs_le.mp (box (ht i).1 j)).1,
        fun j => (abs_le.mp (box (ht i).1 j)).2⟩
    obtain ⟨x,hx,r,hr,hl⟩ := isCompact_Icc.tendsto_subseq hy
    have hm := hs.tendsto_atTop.comp hr.tendsto_atTop
    have sol : x ∈ solutions B P pin a := by
      refine ⟨fun j => abs_le.mpr ⟨hx.1 j,hx.2 j⟩, ?_, ?_⟩
      · intro p hp
        exact vanishes hm ((cont p).continuousAt.tendsto.comp hl)
          (fun i => (ht (r i)).2.1 p hp)
      · intro j
        apply sub_eq_zero.mp
        apply vanishes (c := 3) hm (((tendsto_pi_nhds.mp hl) (pin j)).sub_const (a j))
        intro i
        change |y (r i) (pin j) - a j| ≤ 3 / (s (r i) + 1 : ℝ)
        apply (abs_sub_le _ (approx (s (r i)) j : ℝ) _).trans
        apply (add_le_add ((ht (r i)).2.2 j) (ha _ j)).trans
        rw [← add_div]
        norm_num
    obtain ⟨i,hi⟩ := (hl.eventually (ho.mem_nhds (hu sol))).exists
    exact hout (r i) hi
