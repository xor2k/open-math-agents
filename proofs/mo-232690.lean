import OMAStatements.S_mo_232690
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_232690.QGr
open scoped Matrix

lemma U_rows (m : ℕ) (q : ℝ) (i k : Fin m) :
    ∑ j, U m q i j * star (U m q k j) = if i = k then 1 else 0 := by
  funext M
  have h := congrFun (congrFun M.rows i) k
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  rw [Finset.sum_apply]
  refine Eq.trans ?_ (h.trans ?_)
  · rfl
  · split_ifs <;> rfl

lemma U_orth (m : ℕ) (q : ℝ) (i k : Fin m) :
    ∑ j, wt m q j • (star (U m q i j) * U m q k j) =
      if i = k then algebraMap ℂ (Ambient m q) (wt m q i) else 0 := by
  funext M
  have h := M.orth i k
  rw [Finset.sum_apply]
  refine Eq.trans ?_ (h.trans ?_)
  · rfl
  · split_ifs <;> rfl

lemma front_ne_back {n m : ℕ} (i k : Fin (rankG n m)) :
    front (n := n) i ≠ back (n := n) k := by
  intro h
  have h1 := congrArg Fin.val h
  have h2 : i.val < min n (m - n) := i.isLt
  have h3 : k.val < min n (m - n) := k.isLt
  simp only [front, back] at h1
  omega

lemma front_inj {n m : ℕ} (i k : Fin (rankG n m)) :
    front (n := n) i = front (n := n) k ↔ i = k := by
  simp [front, Fin.ext_iff]

lemma back_inj {n m : ℕ} (i k : Fin (rankG n m)) :
    back (n := n) i = back (n := n) k ↔ i = k := by
  have h2 : i.val < min n (m - n) := i.isLt
  have h3 : k.val < min n (m - n) := k.isLt
  simp only [back, Fin.ext_iff]
  omega

lemma sq_c {x : ℝ} (h : 0 ≤ x) : (Real.sqrt x : ℂ) * (Real.sqrt x : ℂ) = (x : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt h]

lemma expand {R : Type*} [Ring R] [Algebra ℂ R] {m : ℕ} (x y : ℂ) (w : Fin m → ℂ)
    (A B C D : Fin m → R) :
    ∑ j, w j • ((x • A j + y • B j) * (x • C j + y • D j)) =
      (x * x) • ∑ j, w j • (A j * C j) + (y * y) • ∑ j, w j • (B j * D j) +
      (x * y) • ∑ j, w j • (A j * D j) + (x * y) • ∑ j, w j • (B j * C j) := by
  simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [add_mul, mul_add, smul_mul_smul_comm, smul_add, smul_smul]
  rw [mul_comm (w j), mul_comm (w j), mul_comm (w j), mul_comm (w j), mul_comm y x]
  abel

lemma frame_apply (n m : ℕ) (q : ℝ) (p : Param) (i : Fin (rankG n m)) (j : Fin m) :
    frame n m q p i j = (Real.sqrt p.d : ℂ) • U m q (front (n := n) i) j +
      (Real.sqrt p.c : ℂ) • U m q (back (n := n) i) j := rfl

lemma star_frame (n m : ℕ) (q : ℝ) (p : Param) (i : Fin (rankG n m)) (j : Fin m) :
    star (frame n m q p i j) = (Real.sqrt p.d : ℂ) • star (U m q (front (n := n) i) j) +
      (Real.sqrt p.c : ℂ) • star (U m q (back (n := n) i) j) := by
  rw [frame_apply, star_add, star_smul, star_smul]
  simp

lemma frame_mul (n m : ℕ) (q : ℝ) (p : Param) :
    frame n m q p * (frame n m q p)ᴴ = ((p.c + p.d : ℝ) : ℂ) • 1 := by
  refine Matrix.ext fun i k => ?_
  rw [Matrix.mul_apply]
  have h := expand (Real.sqrt p.d : ℂ) (Real.sqrt p.c : ℂ) (fun _ => 1)
    (fun j => U m q (front (n := n) i) j) (fun j => U m q (back (n := n) i) j)
    (fun j => star (U m q (front (n := n) k) j)) (fun j => star (U m q (back (n := n) k) j))
  simp only [one_smul] at h
  rw [U_rows, U_rows, U_rows, U_rows, if_neg (front_ne_back _ _),
    if_neg (front_ne_back _ _).symm, sq_c p.hc, sq_c p.hd] at h
  simp only [front_inj, back_inj, smul_zero, add_zero] at h
  refine (Finset.sum_congr rfl fun j _ => ?_).trans (h.trans ?_)
  · rw [Matrix.conjTranspose_apply, star_frame, frame_apply]
  · rw [← add_smul, Complex.ofReal_add, add_comm (p.c : ℂ), Matrix.smul_apply, Matrix.one_apply]

lemma gram_apply (n m : ℕ) (q : ℝ) (p : Param) (j l : Fin m) :
    gram n m q p j l = ∑ i, star (frame n m q p i j) * frame n m q p i l := rfl

lemma gram_trace (n m : ℕ) (q : ℝ) (p : Param) :
    ∑ j, wt m q j • gram n m q p j j =
        algebraMap ℂ (Ambient m q) (traceValue n m q p) := by
  simp only [gram_apply, Finset.smul_sum]
  rw [Finset.sum_comm, traceValue, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := expand (Real.sqrt p.d : ℂ) (Real.sqrt p.c : ℂ) (wt m q)
    (fun j => star (U m q (front (n := n) i) j)) (fun j => star (U m q (back (n := n) i) j))
    (fun j => U m q (front (n := n) i) j) (fun j => U m q (back (n := n) i) j)
  rw [U_orth, U_orth, U_orth, U_orth, if_neg (front_ne_back _ _),
    if_neg (front_ne_back _ _).symm, sq_c p.hc, sq_c p.hd, if_pos rfl, if_pos rfl,
    smul_zero, add_zero, add_zero] at h
  refine (Finset.sum_congr rfl fun j _ => ?_).trans (h.trans ?_)
  · rw [star_frame, frame_apply]
  · rw [map_add, map_mul, map_mul, Algebra.smul_def, Algebra.smul_def]

lemma map_total (n m : ℕ) (q : ℝ) (p : Param) :
    (total n m q).map (Pi.evalStarAlgHom ℂ (fun _ : Param => Ambient m q) p) =
        fiber n m q p := by
  rw [total, StarAlgHom.map_adjoin]
  apply le_antisymm
  · refine StarAlgebra.adjoin_le ?_
    rintro _ ⟨x, (hx | hx) | ⟨ij, rfl⟩, rfl⟩
    · subst hx; exact (fiber n m q p).algebraMap_mem _
    · rw [Set.mem_singleton_iff] at hx
      subst hx; exact (fiber n m q p).algebraMap_mem _
    · exact StarAlgebra.subset_adjoin ℂ _ ⟨ij, rfl⟩
  · refine StarAlgebra.adjoin_le ?_
    rintro _ ⟨ij, rfl⟩
    exact StarAlgebra.subset_adjoin ℂ _ ⟨_, Or.inr ⟨ij, rfl⟩, rfl⟩

noncomputable def idModel (m : ℕ) (q : ℝ) : Model m q where
  A := ℂ
  u := 1
  rows := by simp
  cols := by simp
  orth := by
    intro i k
    by_cases h : i = k
    · subst h; simp [Matrix.one_apply]
    · simp [Matrix.one_apply, h, Ne.symm h]
  row := by
    intro i j l h
    by_cases h1 : i = j
    · subst h1; simp [Matrix.one_apply, h.ne]
    · simp [Matrix.one_apply, h1]
  col := by
    intro i k j h
    by_cases h1 : i = j
    · subst h1; simp [Matrix.one_apply, h.ne']
    · simp [Matrix.one_apply, h1]
  cross := by intros; exact mul_comm _ _
  rect := by
    intro i k j l h1 h2
    have : (1 : Matrix (Fin m) (Fin m) ℂ) i l * (1 : Matrix (Fin m) (Fin m) ℂ) k j = 0 := by
      by_cases h3 : i = l
      · have : k ≠ j := by rintro rfl; subst h3; exact absurd h1 h2.asymm
        simp [Matrix.one_apply, this]
      · simp [Matrix.one_apply, h3]
    rw [this, mul_comm, sub_self, smul_zero]

noncomputable def chi (m : ℕ) (q : ℝ) : Ambient m q →⋆ₐ[ℂ] ℂ :=
  Pi.evalStarAlgHom ℂ (fun M : Model m q => M.A) (idModel m q)

lemma chi_U (m : ℕ) (q : ℝ) (i j : Fin m) :
    chi m q (U m q i j) = if i = j then 1 else 0 := by
  rw [← Matrix.one_apply]; rfl

lemma chi_gram (n m : ℕ) (q : ℝ) (p : Param) (a : Fin m) :
    chi m q (gram n m q p a a) = ∑ i : Fin (rankG n m),
      ((if front (n := n) i = a then (p.d : ℂ) else 0) +
        if back (n := n) i = a then (p.c : ℂ) else 0) := by
  rw [gram_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [star_frame, frame_apply]
  simp only [map_mul, map_add, map_smul, map_star, chi_U]
  by_cases h1 : front (n := n) i = a
  · have h2 : back (n := n) i ≠ a := fun h => front_ne_back i i (h1.trans h.symm)
    simp [h1, h2, sq_c p.hd]
  · by_cases h2 : back (n := n) i = a
    · simp [h1, h2, sq_c p.hc]
    · simp [h1, h2]

lemma gram_one (n : ℕ) (hn : 0 < n) (q : ℝ) (p : Param) (i j : Fin (n+1)) :
    gram n (n+1) q p i j = star (z n q p i) * z n q p j := by
  have hr : rankG n (n+1) = 1 := by simp only [rankG]; omega
  let e : Fin (rankG n (n+1)) := ⟨0, by omega⟩
  have key : ∀ j, frame n (n+1) q p e j = z n q p j := fun j => rfl
  rw [gram_apply, Finset.sum_eq_single e, key, key]
  · intro b _ hb
    exact absurd (Fin.ext (by have := b.isLt; simp only [e]; omega)) hb
  · simp

end OMA_Helpers

open OMA_Helpers OMA.S_mo_232690.QGr in
theorem OMA.solution : type_of% @OMA.S_mo_232690.main := by
  intro m q _ _ n hn hnm
  refine ⟨fun p => ⟨map_total n m q p, frame_mul n m q p, ?_, ?_, gram_trace n m q p⟩, ?_, ?_⟩
  · simp [gram, Matrix.conjTranspose_mul]
  · have h := frame_mul n m q p
    unfold gram
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (frame n m q p), h, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_smul]
  · let e : Fin (rankG n m) := ⟨0, by simp only [rankG]; omega⟩
    refine ⟨chi m q, front (n := n) e, back (n := n) e, fun p => ⟨?_, ?_⟩⟩
    · rw [chi_gram]
      simp [front_inj, (front_ne_back _ _).symm]
    · rw [chi_gram]
      simp [back_inj, front_ne_back]
  · rintro rfl p
    unfold fiber
    simp only [gram_one n hn]
