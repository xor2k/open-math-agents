import OMAStatements.S_mo_328575

open OMA.S_mo_328575
open Matrix

namespace W_mo_328575

theorem comm_of_pm (H X : G) (h : (H : Mat) = 1 ∨ (H : Mat) = -1) : Commute H X := by
  apply Subtype.ext
  change (H : Mat) * (X : Mat) = (X : Mat) * (H : Mat)
  rcases h with h | h <;> simp [h]

theorem char (g : ℕ) (p : ℤ) (A B : Fin g → G) (H : G) :
    Rep p A B H ∧ IrrS A B H ↔
      ((H : Mat) = 1 ∨ (H : Mat) = -1) ∧ rel A B = H ^ p ∧ Irr A B := by
  constructor
  · rintro ⟨⟨hc, hr⟩, hi⟩
    have hsc : ∃ c : ℂ, (H : Mat) = c • 1 := by
      apply hi (H : Mat)
      · intro i
        exact ⟨congrArg Subtype.val (hc i).1, congrArg Subtype.val (hc i).2⟩
      · exact Commute.refl _
    obtain ⟨c, hc'⟩ := hsc
    have hdet : Matrix.det (H : Mat) = 1 := (Matrix.mem_specialUnitaryGroup_iff.1 H.2).2
    rw [hc', det_smul, det_one, mul_one, Fintype.card_fin] at hdet
    have hH : (H : Mat) = 1 ∨ (H : Mat) = -1 := by
      rcases sq_eq_one_iff.1 hdet with h | h <;> rw [hc', h] <;> simp
    refine ⟨hH, hr, fun M hM => hi M hM ?_⟩
    rcases hH with h | h <;> rw [h]
    · exact Commute.one_right _
    · exact (Commute.one_right _).neg_right
  · rintro ⟨hH, hr, hi⟩
    exact ⟨⟨fun i => ⟨comm_of_pm H _ hH, comm_of_pm H _ hH⟩, hr⟩, fun M hM _ => hi M hM⟩

theorem sq_one (H : G) (h : (H : Mat) = 1 ∨ (H : Mat) = -1) : H ^ (2 : ℤ) = 1 := by
  apply Subtype.ext
  rw [zpow_ofNat]
  change (H : Mat) ^ 2 = 1
  rcases h with h | h <;> simp [h]

theorem per (H : G) (h : (H : Mat) = 1 ∨ (H : Mat) = -1) (p k : ℤ) : H ^ (p + 2 * k) = H ^ p := by
  rw [_root_.zpow_add, _root_.zpow_mul, sq_one H h, _root_.one_zpow, mul_one]

def a0 : G := ⟨!![Complex.I, 0; 0, -Complex.I], by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, by simp [det_fin_two]⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]⟩

def b0 : G := ⟨!![0, 1; -1, 0], by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, by simp [det_fin_two]⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]⟩

def m1 : G := ⟨-1, by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  exact ⟨by simp, by simp [det_neg]⟩⟩

theorem irr0 : Irr (fun _ : Fin 1 => a0) (fun _ => b0) := by
  intro M hM
  obtain ⟨ha, hb⟩ := hM 0
  have ha' : M * !![Complex.I, 0; 0, -Complex.I] = !![Complex.I, 0; 0, -Complex.I] * M := ha
  have hb' : M * !![0, 1; -1, 0] = !![0, 1; -1, 0] * M := hb
  have h01 := congrFun (congrFun ha' 0) 1
  have h10 := congrFun (congrFun ha' 1) 0
  have h2 := congrFun (congrFun hb' 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01 h10 h2
  have z01 : M 0 1 = 0 := by
    have : M 0 1 * Complex.I = 0 := by linear_combination (-1/2 : ℂ) * h01
    exact (mul_eq_zero.1 this).resolve_right Complex.I_ne_zero
  have z10 : M 1 0 = 0 := by
    have : M 1 0 * Complex.I = 0 := by linear_combination (1/2 : ℂ) * h10
    exact (mul_eq_zero.1 this).resolve_right Complex.I_ne_zero
  refine ⟨M 0 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [z01, z10, h2]

theorem rel0 : rel (fun _ : Fin 1 => a0) (fun _ => b0) = m1 := by
  have h : a0 * b0 = m1 * (b0 * a0) := by
    apply Subtype.ext
    change (!![Complex.I, 0; 0, -Complex.I] : Mat) * !![0, 1; -1, 0]
      = (-1 : Mat) * (!![0, 1; -1, 0] * !![Complex.I, 0; 0, -Complex.I])
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [rel, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
  rw [h]
  group

theorem no_even (p : ℤ) (hp : Even p) :
    ¬ ∃ (A B : Fin 1 → G) (H : G), Rep p A B H ∧ IrrS A B H := by
  rintro ⟨A, B, H, h⟩
  obtain ⟨hH, hr, hi⟩ := (char 1 p A B H).1 h
  obtain ⟨k, hk⟩ := hp
  have hHp : H ^ p = 1 := by
    rw [hk, show k + k = 0 + 2 * k by ring, per H hH, zpow_zero]
  rw [hHp] at hr
  simp only [rel, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one] at hr
  have hab : A 0 * B 0 = B 0 * A 0 := by
    have := congrArg (fun x => x * B 0 * A 0) hr
    simpa [mul_assoc] using this
  have hab' : (A 0 : Mat) * (B 0 : Mat) = (B 0 : Mat) * (A 0 : Mat) := congrArg Subtype.val hab
  have sA : ∃ c : ℂ, (A 0 : Mat) = c • 1 := by
    apply hi
    intro i
    rw [Subsingleton.elim i 0]
    exact ⟨Commute.refl _, hab'⟩
  have sB : ∃ c : ℂ, (B 0 : Mat) = c • 1 := by
    apply hi
    intro i
    rw [Subsingleton.elim i 0]
    exact ⟨hab'.symm, Commute.refl _⟩
  obtain ⟨a, ha⟩ := sA
  obtain ⟨b, hb⟩ := sB
  obtain ⟨c, hc⟩ := hi !![1, 0; 0, 0] (by
    intro i
    rw [Subsingleton.elim i 0, ha, hb]
    exact ⟨(Commute.one_right _).smul_right _, (Commute.one_right _).smul_right _⟩)
  have h00 := congrFun (congrFun hc 0) 0
  have h11 := congrFun (congrFun hc 1) 1
  simp at h00 h11
  rw [← h00] at h11
  exact zero_ne_one h11

end W_mo_328575

open W_mo_328575 in
theorem OMA.solution : type_of% @OMA.S_mo_328575.main := by
  refine ⟨char, fun g p k A B H => ?_, no_even, fun p hp => ?_⟩
  · rw [char, char]
    constructor
    · rintro ⟨hH, hr, hi⟩
      exact ⟨hH, by rw [per H hH]; exact hr, hi⟩
    · rintro ⟨hH, hr, hi⟩
      exact ⟨hH, by rw [per H hH] at hr; exact hr, hi⟩
  · have hm : (m1 : Mat) = 1 ∨ (m1 : Mat) = -1 := Or.inr rfl
    have hmp : m1 ^ p = m1 := by
      obtain ⟨k, hk⟩ := hp
      rw [hk, add_comm, per m1 hm, zpow_one]
    have h := (char 1 p (fun _ => a0) (fun _ => b0) m1).2 ⟨hm, by rw [rel0, hmp], irr0⟩
    exact ⟨_, _, _, h.1, h.2, rfl⟩
