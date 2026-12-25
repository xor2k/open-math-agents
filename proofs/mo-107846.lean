import OMAStatements.S_mo_107846

open OMA.S_mo_107846 Matrix
open scoped ComplexOrder

namespace OMA.P107846

variable {n m : ℕ} {ρ F : Matrix (Fin m) (Fin m) ℂ}

/-! ### Class operators -/

theorem classOp_hist : ∀ (n m : ℕ) (P : Fin n → Matrix (Fin m) (Fin m) ℂ),
    classOp (hist P) = (List.ofFn P).reverse.prod := by
  intro n
  induction n with
  | zero =>
    intro m P
    ext a b
    simp only [classOp, hist, List.ofFn_zero, List.reverse_nil, List.prod_nil, Finset.univ_eq_empty, Finset.prod_empty]
    rw [← (Equiv.funUnique (Fin 1) (Fin m)).symm.sum_comp]
    simp only [Equiv.funUnique_symm_apply, uniqueElim_const, Matrix.one_apply, Fin.last_zero]
    by_cases h : a = b
    · subst h; simp
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro x _
      rw [if_neg]
      rintro ⟨h1, h2⟩
      exact h (h2.symm.trans h1)
  | succ n ih =>
    intro m P
    rw [List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton, ← ih m]
    ext a b
    rw [Matrix.mul_apply]
    simp only [classOp, Finset.sum_mul]
    rw [Finset.sum_comm, ← (Fin.consEquiv fun _ : Fin (n + 2) => Fin m).sum_comp, Fintype.sum_prod_type,
      Finset.sum_eq_single b]
    · apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_eq_single (y 0)]
      · simp only [Fin.consEquiv_apply, Fin.cons_zero, true_and, ← Fin.succ_last, Fin.cons_succ, hist,
          Fin.prod_univ_succ, Fin.castSucc_zero, ← Fin.succ_castSucc]
        by_cases h : y (Fin.last n) = a
        · simp [h, mul_comm]
        · simp [h]
      · intro c _ hc
        rw [if_neg (fun h => hc h.1.symm), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro c _ hc
      apply Finset.sum_eq_zero
      intro y _
      rw [if_neg]
      rintro ⟨h, -⟩
      exact hc (by simpa using h)
    · intro h; exact absurd (Finset.mem_univ _) h

theorem classOp_add (X Y : HistOp n m) : classOp (X + Y) = classOp X + classOp Y := by
  ext a b
  simp only [classOp, Matrix.add_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs <;> simp

theorem classOp_zero : classOp (0 : HistOp n m) = 0 := by
  ext a b
  simp [classOp]

theorem hist_one : hist (fun _ => 1 : Fin n → Matrix (Fin m) (Fin m) ℂ) = 1 := by
  ext i j
  simp only [hist, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨k, hk⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)

theorem classOp_one : classOp (1 : HistOp n m) = 1 := by
  rw [← hist_one, classOp_hist]
  apply List.prod_eq_one
  intro x hx
  simp only [List.mem_reverse, List.mem_ofFn] at hx
  obtain ⟨_, h⟩ := hx
  exact h.symm

/-! ### Decoherence functional and probabilities -/

theorem dec_add_left (X Y Z : HistOp n m) : dec ρ F (X + Y) Z = dec ρ F X Z + dec ρ F Y Z := by
  simp only [dec, classOp_add, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]

theorem dec_add_right (X Y Z : HistOp n m) : dec ρ F X (Y + Z) = dec ρ F X Y + dec ρ F X Z := by
  simp only [dec, classOp_add, Matrix.conjTranspose_add, Matrix.mul_add, Matrix.trace_add]

theorem dec_zero_left (Z : HistOp n m) : dec ρ F 0 Z = 0 := by
  simp [dec, classOp_zero]

theorem dec_zero_right (Z : HistOp n m) : dec ρ F Z 0 = 0 := by
  simp [dec, classOp_zero]

theorem dec_one : dec ρ F (1 : HistOp n m) 1 = (F * ρ).trace := by
  simp [dec, classOp_one]

theorem dec_nonneg (hρ : ρ.PosSemidef) (hF : F.PosSemidef) (X : HistOp n m) : 0 ≤ dec ρ F X X := by
  obtain ⟨N, v, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.1 hF
  have h := hρ.mul_mul_conjTranspose_same (classOp X)
  rw [dec]
  simp only [Finset.sum_mul, Matrix.trace_sum]
  apply Finset.sum_nonneg
  intro i _
  have e : (vecMulVec (v i) (star (v i)) * classOp X * ρ * (classOp X)ᴴ).trace =
      star (v i) ⬝ᵥ ((classOp X * ρ * (classOp X)ᴴ) *ᵥ v i) := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec,
      dotProduct_comm]
    simp only [Matrix.mul_assoc]
  rw [e]
  exact h.dotProduct_mulVec_nonneg _

theorem prob_one (h : (F * ρ).trace ≠ 0) : prob ρ F (1 : HistOp n m) = 1 := by
  rw [prob, dec_one, div_self h, Complex.one_re]

theorem prob_nonneg (hρ : ρ.PosSemidef) (hF : F.PosSemidef) (X : HistOp n m) : 0 ≤ prob ρ F X := by
  have h1 := Complex.nonneg_iff.1 (dec_nonneg hρ hF X)
  have h2 := Complex.nonneg_iff.1 (dec_nonneg (n := n) hρ hF 1)
  rw [prob, Complex.div_re, ← h1.2, zero_mul, zero_div, add_zero]
  exact div_nonneg (mul_nonneg h1.1 h2.1) (Complex.normSq_nonneg _)

theorem prob_add (W : World n m ρ F) {P Q : HistOp n m} (hP : P ∈ W.carrier) (hQ : Q ∈ W.carrier) (h : P * Q = 0) :
    P + Q ∈ W.carrier ∧ prob ρ F (P + Q) = prob ρ F P + prob ρ F Q := by
  have h' : Q * P = 0 := by rw [← W.comm P hP Q hQ, h]
  constructor
  · have := W.compl_mem _ (W.mul_mem _ (W.compl_mem P hP) _ (W.compl_mem Q hQ))
    have e : 1 - (1 - P) * (1 - Q) = P + Q := by
      rw [sub_mul, one_mul, mul_sub, mul_one, h]; abel
    rwa [e] at this
  · rw [prob, prob, prob, dec_add_left, dec_add_right, dec_add_right, W.consistent P hP Q hQ h,
      W.consistent Q hQ P hP h', add_zero, zero_add, add_div, Complex.add_re]

/-! ### Kripke semantics -/

theorem persist (φ : Form (HistOp n m)) : ∀ (W W' : World n m ρ F), W ≤ W' → Forces W φ → Forces W' φ := by
  induction φ with
  | atom P => intro W W' h hf; exact ⟨h hf.1, hf.2⟩
  | bot => intro W W' h hf; exact hf
  | and φ ψ h1 h2 => intro W W' h hf; exact ⟨h1 W W' h hf.1, h2 W W' h hf.2⟩
  | or φ ψ h1 h2 => intro W W' h hf; exact hf.imp (h1 W W' h) (h2 W W' h)
  | imp φ ψ _ _ => intro W W' h hf W'' h' hφ; exact hf W'' (h.trans h') hφ

theorem sound {Γ : List (Form (HistOp n m))} {φ : Form (HistOp n m)} (h : Nd Γ φ) :
    ∀ W : World n m ρ F, (∀ ψ ∈ Γ, Forces W ψ) → Forces W φ := by
  induction h with
  | ax h => intro W hW; exact hW _ h
  | botE _ ih => intro W hW; exact (ih W hW).elim
  | andI _ _ h1 h2 => intro W hW; exact ⟨h1 W hW, h2 W hW⟩
  | andL _ h => intro W hW; exact (h W hW).1
  | andR _ h => intro W hW; exact (h W hW).2
  | orL _ h => intro W hW; exact Or.inl (h W hW)
  | orR _ h => intro W hW; exact Or.inr (h W hW)
  | orE _ _ _ h h1 h2 =>
    intro W hW
    rcases h W hW with h | h
    · exact h1 W (List.forall_mem_cons.2 ⟨h, hW⟩)
    · exact h2 W (List.forall_mem_cons.2 ⟨h, hW⟩)
  | impI _ h =>
    intro W hW W' hle hφ
    exact h W' (List.forall_mem_cons.2 ⟨hφ, fun ψ hψ => persist ψ W W' hle (hW ψ hψ)⟩)
  | impE _ _ h1 h2 => intro W hW; exact h1 W hW W le_rfl (h2 W hW)

theorem max_em (W : World n m ρ F) (hW : IsMax W) (φ : Form (HistOp n m)) : Forces W φ ∨ Forces W φ.neg := by
  by_cases h : Forces W φ
  · exact Or.inl h
  · exact Or.inr fun W' hle hφ => h (persist φ W' W (hW hle) hφ)

theorem exists_max (W : World n m ρ F) : ∃ M, W ≤ M ∧ IsMax M := by
  refine zorn_le_nonempty_Ici₀ W ?_ W le_rfl
  intro c _ hc y hy
  have key : ∀ P Q : HistOp n m, (∃ V ∈ c, P ∈ V.carrier) → (∃ V ∈ c, Q ∈ V.carrier) →
      ∃ V ∈ c, P ∈ V.carrier ∧ Q ∈ V.carrier := by
    rintro P Q ⟨V, hV, hP⟩ ⟨V', hV', hQ⟩
    rcases hc.total hV hV' with h | h
    · exact ⟨V', hV', h hP, hQ⟩
    · exact ⟨V, hV, hP, h hQ⟩
  let U : World n m ρ F :=
    { carrier := {P | ∃ V ∈ c, P ∈ V.carrier}
      proj := by rintro P ⟨V, _, h⟩; exact V.proj P h
      comm := by
        intro P hP Q hQ
        obtain ⟨V, _, h1, h2⟩ := key P Q hP hQ
        exact V.comm P h1 Q h2
      one_mem := ⟨y, hy, y.one_mem⟩
      compl_mem := by rintro P ⟨V, hV, h⟩; exact ⟨V, hV, V.compl_mem P h⟩
      mul_mem := by
        intro P hP Q hQ
        obtain ⟨V, hV, h1, h2⟩ := key P Q hP hQ
        exact ⟨V, hV, V.mul_mem P h1 Q h2⟩
      consistent := by
        intro P hP Q hQ
        obtain ⟨V, _, h1, h2⟩ := key P Q hP hQ
        exact V.consistent P h1 Q h2 }
  exact ⟨U, fun V hV P hP => ⟨V, hV, hP⟩⟩

theorem dneg (W : World n m ρ F) (φ : Form (HistOp n m)) :
    Forces W φ.neg.neg ↔ ∀ M : World n m ρ F, W ≤ M → IsMax M → Forces M φ := by
  constructor
  · intro h M hM hmax
    rcases max_em M hmax φ with h' | h'
    · exact h'
    · exact (h M hM h').elim
  · intro h W' hW' hn
    obtain ⟨M, hM, hmax⟩ := exists_max W'
    exact hn M hM (h M (hW'.trans hM) hmax)

/-! ### Incompatible consistent sets -/

/-- The consistent set generated by one projection. -/
def gen (A : HistOp n m) (h1 : Aᴴ = A) (h2 : A * A = A) (h3 : dec ρ F A (1 - A) = 0) (h4 : dec ρ F (1 - A) A = 0) :
    World n m ρ F where
  carrier := {0, 1, A, 1 - A}
  proj := by
    rintro P (rfl | rfl | rfl | rfl)
    · simp
    · simp
    · exact ⟨h1, h2⟩
    · refine ⟨by rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, h1], ?_⟩
      rw [sub_mul, one_mul, mul_sub, mul_one, h2]; abel
  comm := by
    rintro P (rfl | rfl | rfl | rfl) Q (rfl | rfl | rfl | rfl) <;> simp [mul_sub, sub_mul]
  one_mem := by simp
  compl_mem := by
    rintro P (rfl | rfl | rfl | rfl) <;> simp
  mul_mem := by
    rintro P (rfl | rfl | rfl | rfl) Q (rfl | rfl | rfl | rfl) <;> simp [mul_sub, sub_mul, h2]
  consistent := by
    rintro P (rfl | rfl | rfl | rfl) Q (rfl | rfl | rfl | rfl) h
    · exact dec_zero_left _
    · exact dec_zero_left _
    · exact dec_zero_left _
    · exact dec_zero_left _
    · exact dec_zero_right _
    · rw [mul_one] at h; rw [h]; exact dec_zero_left _
    · rw [one_mul] at h; rw [h]; exact dec_zero_right _
    · rw [one_mul] at h; rw [h]; exact dec_zero_right _
    · exact dec_zero_right _
    · rw [mul_one] at h; rw [h]; exact dec_zero_left _
    · rw [h2] at h; rw [h]; exact dec_zero_left _
    · exact h3
    · exact dec_zero_right _
    · rw [mul_one] at h; rw [h]; exact dec_zero_left _
    · exact h4
    · have e : (1 - A) * (1 - A) = 1 - A := by rw [sub_mul, one_mul, mul_sub, mul_one, h2]; abel
      rw [e] at h; rw [h]; exact dec_zero_left _

/-- Initial state of the three-box example. -/
def ψ : Fin 3 → ℂ := ![1, 1, 1]
/-- Final state of the three-box example. -/
def χ : Fin 3 → ℂ := ![1, 1, -1]
/-- The projection on the `k`-th box. -/
def box (k : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal fun i => if i = k then 1 else 0
/-- The corresponding history proposition. -/
def bx (k : Fin 3) : HistOp 1 3 := hist fun _ => box k

theorem classOp_bx (k : Fin 3) : classOp (bx k) = box k := by
  rw [bx, classOp_hist]; simp

theorem bx_star (k : Fin 3) : (bx k)ᴴ = bx k := by
  ext i j
  simp only [bx, hist, Matrix.conjTranspose_apply, Finset.univ_unique, Finset.prod_singleton, box,
    Matrix.diagonal_apply]
  by_cases h : i default = j default
  · rw [if_pos h, if_pos h.symm, h]; split_ifs <;> simp
  · rw [if_neg h, if_neg (Ne.symm h), star_zero]

theorem bx_mul (k l : Fin 3) : bx k * bx l = if k = l then bx k else 0 := by
  ext i j
  rw [Matrix.mul_apply, ← (Equiv.funUnique (Fin 1) (Fin 3)).symm.sum_comp]
  have e : ∀ X Y : Matrix (Fin 3) (Fin 3) ℂ, X = Y → X (i 0) (j 0) = Y (i 0) (j 0) := fun X Y h => by rw [h]
  have h0 : box k * box l = if k = l then box k else 0 := by
    rw [box, box, Matrix.diagonal_mul_diagonal]
    split_ifs with h
    · subst h; congr 1; funext i; split_ifs <;> simp
    · ext a b
      rw [Matrix.diagonal_apply, Matrix.zero_apply]
      split_ifs with h1 h2 h3 <;> simp_all
  have h1 := e _ _ h0
  rw [Matrix.mul_apply] at h1
  have h2 : (if k = l then bx k else 0) i j = (if k = l then box k else 0) (i 0) (j 0) := by
    split_ifs <;> simp [bx, hist]
  rw [h2, ← h1]
  apply Finset.sum_congr rfl
  intro x _
  simp [bx, hist]

theorem decE (X Y : HistOp 1 3) (x y : Matrix (Fin 3) (Fin 3) ℂ) (hX : classOp X = x) (hY : classOp Y = y) :
    dec (vecMulVec ψ (star ψ)) (vecMulVec χ (star χ)) X Y = (vecMulVec χ (star χ) * x * vecMulVec ψ (star ψ) * yᴴ).trace := by
  rw [dec, hX, hY]

theorem d11 : dec (vecMulVec ψ (star ψ)) (vecMulVec χ (star χ)) (1 : HistOp 1 3) 1 = 1 := by
  rw [decE _ _ _ _ classOp_one classOp_one]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three, vecMulVec_apply, Pi.star_apply, Matrix.conjTranspose_apply]
  simp [ψ, χ, Matrix.one_apply]

theorem dkl (k l : Fin 3) (hk : k ≠ 2) (hl : l ≠ 2) :
    dec (vecMulVec ψ (star ψ)) (vecMulVec χ (star χ)) (bx k) (bx l) = 1 := by
  rw [decE _ _ _ _ (classOp_bx k) (classOp_bx l)]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three, vecMulVec_apply, Pi.star_apply, Matrix.conjTranspose_apply]
  fin_cases k <;> fin_cases l <;> simp_all [ψ, χ, box, Matrix.diagonal_apply, Matrix.one_apply]

theorem dk1 (k : Fin 3) (hk : k ≠ 2) :
    dec (vecMulVec ψ (star ψ)) (vecMulVec χ (star χ)) (bx k) 1 = 1 := by
  rw [decE _ _ _ _ (classOp_bx k) classOp_one]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three, vecMulVec_apply, Pi.star_apply, Matrix.conjTranspose_apply]
  fin_cases k <;> simp_all [ψ, χ, box, Matrix.diagonal_apply, Matrix.one_apply]

theorem d1k (k : Fin 3) (hk : k ≠ 2) :
    dec (vecMulVec ψ (star ψ)) (vecMulVec χ (star χ)) 1 (bx k) = 1 := by
  rw [decE _ _ _ _ classOp_one (classOp_bx k)]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three, vecMulVec_apply, Pi.star_apply, Matrix.conjTranspose_apply]
  fin_cases k <;> simp_all [ψ, χ, box, Matrix.diagonal_apply, Matrix.one_apply]

/-- The consistent set in which the `k`-th box is opened. -/
def Wk (k : Fin 3) (hk : k ≠ 2) : World 1 3 (vecMulVec ψ (star ψ)) (vecMulVec χ (star χ)) :=
  gen (bx k) (bx_star k) (by rw [bx_mul, if_pos rfl])
    (by
      have h := dec_add_right (ρ := vecMulVec ψ (star ψ)) (F := vecMulVec χ (star χ)) (bx k) (1 - bx k) (bx k)
      rw [sub_add_cancel, dkl k k hk hk, dk1 k hk] at h
      exact right_eq_add.1 h)
    (by
      have h := dec_add_left (ρ := vecMulVec ψ (star ψ)) (F := vecMulVec χ (star χ)) (1 - bx k) (bx k) (bx k)
      rw [sub_add_cancel, dkl k k hk hk, d1k k hk] at h
      exact right_eq_add.1 h)

/-- The trivial consistent set. -/
def Wtriv : World 1 3 (vecMulVec ψ (star ψ)) (vecMulVec χ (star χ)) :=
  gen 0 (by simp) (by simp) (dec_zero_left _) (dec_zero_right _)

theorem forces_k (k : Fin 3) (hk : k ≠ 2) : Forces (Wk k hk) (.atom (bx k)) := by
  refine ⟨Or.inr (Or.inr (Or.inl rfl)), ?_⟩
  rw [prob, dkl k k hk hk, d11]; simp

theorem triv_le (k : Fin 3) (hk : k ≠ 2) : Wtriv ≤ Wk k hk := by
  rintro P (rfl | rfl | rfl | rfl)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl
  · rw [sub_zero]; exact Or.inr (Or.inl rfl)

theorem not_both (k l : Fin 3) (hk : k ≠ 2) (hl : l ≠ 2) (hkl : k ≠ l)
    (W : World 1 3 (vecMulVec ψ (star ψ)) (vecMulVec χ (star χ))) (h1 : bx k ∈ W.carrier) (h2 : bx l ∈ W.carrier) :
    False := by
  have h := W.consistent _ h1 _ h2 (by rw [bx_mul, if_neg hkl])
  rw [dkl k l hk hl] at h
  exact one_ne_zero h

end OMA.P107846

open OMA.P107846

theorem OMA.solution : type_of% @OMA.S_mo_107846.main := by
  refine ⟨classOp_hist, ?_, ?_⟩
  · intro n m ρ F hρ hF h
    exact ⟨fun W => ⟨prob_one h, fun P _ => prob_nonneg hρ hF P, fun P hP Q hQ hPQ => prob_add W hP hQ hPQ⟩,
      fun W W' φ => persist φ W W', fun Γ φ h => sound h, max_em, dneg⟩
  · have h0 : (0 : Fin 3) ≠ 2 := by decide
    have h1 : (1 : Fin 3) ≠ 2 := by decide
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have hB : Forces (Wk 1 h1) (Form.atom (bx 0)).neg := fun W hW hA =>
      not_both 0 1 h0 h1 h01 W hA.1 (hW (forces_k 1 h1).1)
    refine ⟨vecMulVec ψ (star ψ), vecMulVec χ (star χ), bx 0, bx 1, Wtriv, Wk 0 h0, Wk 1 h1,
      posSemidef_vecMulVec_self_star _, posSemidef_vecMulVec_self_star _, ?_, triv_le 0 h0, triv_le 1 h1,
      by rw [bx_mul, if_neg h01], forces_k 0 h0, forces_k 1 h1, ?_, hB, ?_⟩
    · rw [← dec_one (n := 1), d11]; exact one_ne_zero
    · rintro ⟨W, hW1, hW2⟩
      exact not_both 0 1 h0 h1 h01 W (hW1 (forces_k 0 h0).1) (hW2 (forces_k 1 h1).1)
    · rintro (h | h)
      · exact h _ (triv_le 0 h0) (forces_k 0 h0)
      · exact h _ (triv_le 1 h1) hB
