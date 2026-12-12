import OMAStatements.S_mo_210566

open OMA.S_mo_210566 MvPolynomial
open scoped Classical

namespace MovingCone

private theorem forced {K : Type} [Field K] {n : ℕ} (Y B : Cone K n)
    (hy : (equations Y).height = 0) (h : movable Y Y B) : transverse Y Y B := by
  obtain ⟨c, _, hc, he⟩ := h
  let H : AddSubgroup (Cone K n → ℤ) :=
    { carrier := {z | z Y = 0}
      zero_mem' := rfl
      add_mem' := by intro a b ha hb; exact (congrArg₂ (· + ·) ha hb).trans (zero_add _)
      neg_mem' := by intro a ha; exact (congrArg Neg.neg ha).trans neg_zero }
  have le : AddSubgroup.closure {z | principal Y z} ≤ H := by
    apply (AddSubgroup.closure_le H).mpr
    rintro z ⟨W, _, d, f, g, _, _, _, _, hz⟩
    change z Y = 0
    rw [hz, if_neg]
    intro heq
    have hh := heq.2
    rw [hy] at hh
    simpa using hh.symm
  have hd : (c - Pi.single Y 1 : Cone K n → ℤ) Y = 0 := le he
  have hc1 : c Y = 1 := by simpa using sub_eq_zero.mp hd
  exact (hc Y (by simp [hc1])).2.2

private abbrev P := MvPolynomial (Fin 5) ℂ
private abbrev E := Fin 5 → ℂ

private theorem subst_eval (u : Fin 5 → P) (x : E) (f : P) :
    eval x (aeval u f) = eval (fun j => eval x (u j)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X, eval_X]

private theorem diff_zero (x : E) (i : Fin 5) (f : P)
    (h : ∀ t : ℂ, eval (fun j => x j + if j = i then t else 0) f = 0) :
    eval x (pderiv i f) = 0 := by
  let u : Fin 5 → P := fun j => C (x j) + if j = i then X i else 0
  have hu : aeval u f = 0 := by
    apply MvPolynomial.funext
    intro y
    rw [subst_eval, map_zero]
    simpa [u, apply_ite (eval y)] using h (y i)
  have he (p : P) : eval (0 : E) (aeval u p) = eval x p := by
    rw [subst_eval]
    simp only [u, map_add, eval_C, apply_ite (eval (0 : E)), eval_X,
      Pi.zero_apply, map_zero, ite_self, add_zero]
  have hd (p : P) : eval (0 : E) (pderiv i (aeval u p)) = eval x (pderiv i p) := by
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p j hp =>
      rw [map_mul, pderiv_mul, pderiv_mul, map_add, map_add, map_mul, map_mul,
        map_mul, map_mul, hp, he, he]
      by_cases hj : j = i
      · subst j; simp [u]
      · simp [u, hj, pderiv_X_of_ne hj]
  rw [← hd, hu, map_zero, map_zero]

private noncomputable def param : Fin 5 → P :=
  ![X 0 * X 2, X 0 * X 3, X 1 * X 2, X 1 * X 3, X 4]

private noncomputable def pt : E := ![0, 0, 0, 0, 1]

private noncomputable def J : Ideal P := RingHom.ker (aeval param)

private theorem param_mem (y : E) :
    (fun j => eval y (param j)) ∈ zeroLocus ℂ J := by
  apply mem_zeroLocus_iff.mpr
  intro f hf
  rw [aeval_eq_eval, ← subst_eval, show aeval param f = 0 from hf, map_zero]

private theorem lines (i : Fin 5) (t : ℂ) :
    (fun j => pt j + if j = i then t else 0) ∈ zeroLocus ℂ J := by
  suffices ∃ y : E, (fun j => pt j + if j = i then t else 0) =
      (fun j => eval y (param j)) by
    obtain ⟨y, hy⟩ := this
    rw [hy]
    exact param_mem y
  have v2 (a b c d e : ℂ) : ![a,b,c,d,e] 2 = c := rfl
  have v3 (a b c d e : ℂ) : ![a,b,c,d,e] 3 = d := rfl
  have v4 (a b c d e : ℂ) : ![a,b,c,d,e] 4 = e := rfl
  fin_cases i
  · refine ⟨![t,0,1,0,1], ?_⟩
    funext j; fin_cases j <;> simp [pt, param, v2, v3, v4]
  · refine ⟨![t,0,0,1,1], ?_⟩
    funext j; fin_cases j <;> simp [pt, param, v2, v3, v4]
  · refine ⟨![0,t,1,0,1], ?_⟩
    funext j; fin_cases j <;> simp [pt, param, v2, v3, v4]
  · refine ⟨![0,t,0,1,1], ?_⟩
    funext j; fin_cases j <;> simp [pt, param, v2, v3, v4]
  · refine ⟨![0,0,0,0,1+t], ?_⟩
    funext j; fin_cases j <;> simp [pt, param, v2, v3, v4]

private theorem scale_mem (a : ℂ) (x : E) (hx : x ∈ zeroLocus ℂ J) :
    a • x ∈ zeroLocus ℂ J := by
  apply mem_zeroLocus_iff.mpr
  intro f hf
  let u : Fin 5 → P := fun i => C a * X i
  have he (y : E) : eval y (aeval u f) = eval (a • y) f := by
    rw [subst_eval]
    simp [u, Pi.smul_def, smul_eq_mul]
  have hu : aeval u f ∈ J := by
    change aeval param (aeval u f) = 0
    apply MvPolynomial.funext
    intro y
    rw [subst_eval, he, map_zero]
    let z : E := ![a * y 0, a * y 1, y 2, y 3, a * y 4]
    have ez : a • (fun j => eval y (param j)) = (fun j => eval z (param j)) := by
      funext j; fin_cases j <;> simp [param, z, mul_assoc]
    rw [ez, ← subst_eval, show aeval param f = 0 from hf, map_zero]
  rw [aeval_eq_eval, ← he, ← aeval_eq_eval]
  exact mem_zeroLocus_iff.mp hx _ hu

private theorem J_ne : J ≠ ⊥ := by
  let f : P := X 0 * X 3 - X 1 * X 2
  have hf : f ∈ J := by
    change aeval param f = 0
    simp only [f, map_sub, map_mul, aeval_X]
    change (X 0 * X 2) * (X 1 * X 3) - (X 0 * X 3) * (X 1 * X 2) = (0 : P)
    ring
  intro h
  rw [h, Ideal.mem_bot] at hf
  have he := congrArg (eval (![1,0,0,1,0] : E)) hf
  simp only [f, map_sub, map_mul, eval_X, map_zero] at he
  change (1 : ℂ) * 1 - 0 * 0 = 0 at he
  norm_num at he

private theorem full (V : Cone ℂ 5) (x : E)
    (h : ∀ i : Fin 5, ∀ t : ℂ, (fun j => x j + if j = i then t else 0) ∈ V.val) :
    tangent V x = ⊤ := by
  apply top_unique
  apply le_iInf
  intro f
  have hd (i : Fin 5) : eval x (pderiv i f.val) = 0 := by
    apply diff_zero
    intro t
    rw [← aeval_eq_eval]
    exact mem_vanishingIdeal_iff.mp f.property _ (h i t)
  simp [hd]

end MovingCone

open MovingCone

theorem OMA.solution : type_of% @OMA.S_mo_210566.main := by
  intro h
  have hn : pt ≠ 0 := fun e => one_ne_zero (show (1 : ℂ) = 0 from congrFun e 4)
  have hm : pt ∈ zeroLocus ℂ J := by simpa using lines 0 0
  have hp : J.IsPrime := RingHom.ker_isPrime (aeval param)
  have hj : vanishingIdeal ℂ (zeroLocus ℂ J) = J :=
    (vanishingIdeal_zeroLocus_eq_radical J).trans hp.isRadical.radical
  let B : Cone ℂ 5 :=
    ⟨zeroLocus ℂ J, ⟨pt, hm, hn⟩, scale_mem, by rw [hj], hj.symm ▸ hp⟩
  have hu : vanishingIdeal ℂ (Set.univ : Set E) = ⊥ := by
    apply bot_unique
    intro f hf
    rw [Ideal.mem_bot]
    apply MvPolynomial.funext
    intro x
    rw [map_zero, ← aeval_eq_eval]
    exact mem_vanishingIdeal_iff.mp hf x (Set.mem_univ _)
  let Y : Cone ℂ 5 := ⟨Set.univ, ⟨pt, Set.mem_univ _, hn⟩, fun _ _ _ => Set.mem_univ _,
    by rw [hu, zeroLocus_bot]; rfl, by rw [hu]; infer_instance⟩
  have hy : (equations Y).height = 0 := by
    rw [show equations Y = ⊥ from hu, Ideal.height_bot]
  have hs : ∀ x ∈ Y.val, x ≠ 0 → smoothAt Y x := by
    intro x _ _
    rw [smoothAt, full Y x (fun _ _ => Set.mem_univ _), hy]
    simp
  have ht := forced Y B hy (h ℂ 5 Y Y B hs (Set.Subset.refl _) (Set.subset_univ _))
  have hb := (ht pt ⟨Set.mem_univ _, hm⟩ hn).2.1
  rw [smoothAt, full B pt lines, show equations B = J from hj] at hb
  have hz : J.height.toNat = 0 := by simpa using hb
  have hj0 := (ENat.toNat_eq_zero.mp hz).resolve_right (Ideal.height_ne_top hp.ne_top)
  have bad := Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr J_ne)
  simp [Ideal.height_bot, hj0] at bad
