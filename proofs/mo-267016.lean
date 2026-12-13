import OMAStatements.S_mo_267016
import Mathlib

open OMA.S_mo_267016

namespace ArcProof

lemma sf (n : Nat) (f : Fin n → Rat) : sumFin n f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    rw [sumFin, ih, Fin.sum_univ_castSucc]
    rfl

lemma tail (f : Nat → Rat) (k : Nat) (h : ∀ i, 1 < i → i ≤ k + 1 → f i = 0) :
    sumRange (k + 1) f = f 0 + f 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [sumRange, ih (by intros; apply h <;> omega), h _ (by omega) le_rfl, add_zero]

lemma lead (f : FPS) (hf : f 0 = 0) (m : Nat) :
    (∀ k, k < m → fpsPow f m k = 0) ∧ fpsPow f m m = f 1 ^ m := by
  induction m with
  | zero => simp [fpsPow]
  | succ m ih =>
    have step (k : Nat) (hk : k ≤ m) :
        fpsPow f (m+1) (k+1) = f 1 * fpsPow f m k := by
      rw [fpsPow, fpsMul, tail]
      · simp [hf]
      · intro i hi _
        rw [ih.1 _ (by omega), mul_zero]
    constructor
    · rintro (_|k) hk
      · simp [fpsPow, fpsMul, sumRange, hf]
      · rw [step k (by omega), ih.1 k (by omega), mul_zero]
    · rw [step m le_rfl, ih.2, pow_succ']

lemma lin0 {n : Nat} (a : Fin n → Rat) (g : Arc n) (h : ∀ i, g i 0 = 0) :
    fpsLin a g 0 = 0 := by
  simp [fpsLin, linEval, sf, h]

lemma orth {n : Nat} {S : (Fin n → Rat) → Prop} {a : Fin n → Rat}
    (h : ∀ v, S v → linEval a v = 0) (hs : InSpan S a)
    (ha : ∃ i, a i ≠ 0) : False := by
  obtain ⟨k,c,v,hv,e⟩ := hs
  obtain ⟨i,hi⟩ := ha
  have pos : 0 < ∑ j, a j * a j := by
    apply Finset.sum_pos' (fun j _ => mul_self_nonneg _)
    exact ⟨i, Finset.mem_univ _, by simpa [sq] using sq_pos_of_ne_zero hi⟩
  apply pos.ne'
  calc
    _ = ∑ j, a j * (∑ l, c l * v l j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← sf, ← e j]
    _ = ∑ l, c l * linEval a (v l) := by
      simp only [linEval, sf, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [mul_left_comm (a _) (c _)]
    _ = 0 := by simp [fun l => h _ (hv l)]

lemma coord {n : Nat} {S : (Fin n → Rat) → Prop} {u : Fin n → Rat}
    (i : Fin n) (hs : InSpan S u) (h : ∀ v, S v → v i = 0) : u i = 0 := by
  obtain ⟨k,c,v,hv,e⟩ := hs
  rw [e i, sf]
  simp [fun j => h _ (hv j)]

lemma cusp (x y : FPS) (hx : x 0 = 0) (hy : y 0 = 0)
    (e : ∀ k, fpsMul y y k = fpsMul x (fpsMul x x) k) :
    x 1 = 0 ∧ y 1 = 0 := by
  have h := e 2
  simp [fpsMul, sumRange, hx, hy] at h
  have h' := e 3
  simp [fpsMul, sumRange, hx, hy, h] at h'
  aesop

def t : FPS := fun k => if k = 1 then 1 else 0

lemma mz (f : FPS) : fpsMul f (fun _ => 0) = fun _ => 0 := by
  funext k
  simp only [fpsMul, mul_zero]
  induction k with
  | zero => rfl
  | succ k ih => rw [sumRange, ih, add_zero]

lemma zm (f : FPS) : fpsMul (fun _ => 0) f = fun _ => 0 := by
  funext k
  simp only [fpsMul, zero_mul]
  induction k with
  | zero => rfl
  | succ k ih => rw [sumRange, ih, add_zero]

lemma single {n : Nat} {S : (Fin n → Rat) → Prop} {v : Fin n → Rat}
    (h : S v) : InSpan S v := by
  refine ⟨1, fun _ => 1, fun _ => v, fun _ => h, ?_⟩
  simp [sumFin]

end ArcProof

open ArcProof

theorem OMA.solution : type_of% @OMA.S_mo_267016.main := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro n m a g hg
    exact lead _ (lin0 a g hg) m
  · intro n m _ a R ha hR hs
    refine orth ?_ hs ha
    rintro v ⟨g, hg, e, rfl⟩
    have eq := e m
    rw [fpsAdd, hR g m hg.1 le_rfl, add_zero, (lead _ (lin0 a g hg.1) m).2] at eq
    exact eq_zero_of_pow_eq_zero eq
  · intro d a R hR v
    by_cases hv : ∃ i, v i ≠ 0
    · obtain ⟨i,hi⟩ := hv
      let x : Arc d := fun j k => if k = 1 then v j else 0
      let y := fpsAdd (fpsLin a x) (R v)
      let g : Arc (d+1) := fun j => if h : j.val < d then x ⟨j.val,h⟩ else y
      have gx (j : Fin d) : g ⟨j.val, by omega⟩ = x j := by simp [g]
      have y0 : y 0 = 0 := by
        simp [y, fpsAdd, lin0 a x (by simp [x]), (hR v).1]
      have y1 : y 1 = linEval a v := by
        simp [y, fpsAdd, fpsLin, x, (hR v).2]
      apply single
      refine ⟨g, v, ⟨?_, ⟨⟨i.val, by omega⟩, ?_⟩⟩, ?_, ?_⟩
      · intro j
        dsimp [g]
        split <;> simp [x, y0]
      · rw [gx]
        simpa [x] using hi
      · intro k
        simp only [gx]
        simp [g, y]
      · funext j
        simp only [arcTangent, g]
        split <;> simp [x, y1]
    · push Not at hv
      refine ⟨0, Fin.elim0, Fin.elim0, fun j => Fin.elim0 j, ?_⟩
      simp [sumFin, hv, linEval, sf]
  · intro u
    let g : Fin 3 → Arc 3 := ![![t,0,0], ![0,t,0], ![t,t,t]]
    refine ⟨3, ![u 0 - u 2, u 1 - u 2, u 2], fun j => arcTangent (g j), ?_, ?_⟩
    · intro j
      refine ⟨g j, ⟨?_, ?_⟩, ?_, rfl⟩
      · intro i
        fin_cases j <;> fin_cases i <;> simp [g,t]
      · fin_cases j
        · exact ⟨0, by simp [g,t]⟩
        · exact ⟨1, by simp [g,t]⟩
        · exact ⟨0, by simp [g,t]⟩
      · intro k
        fin_cases j <;> simp [g, Pi.zero_def, mz, zm]
    · intro i
      fin_cases i <;> norm_num [sumFin, arcTangent, g, t, Fin.mk_one] <;> rfl
  · rintro ⟨g,hg,e⟩
    have h := cusp _ _ (hg.1 0) (hg.1 1) e
    obtain ⟨i,hi⟩ := hg.2
    apply hi
    fin_cases i
    · exact h.1
    · exact h.2
  · refine ⟨![0,0,t], ⟨?_, ⟨2, by simp [t]⟩⟩, ?_, rfl, rfl, rfl⟩
    · intro i
      fin_cases i <;> simp [t]
    · intro k
      simp [Pi.zero_def, mz]
  · intro g hg e
    exact cusp _ _ (hg.1 0) (hg.1 1) e
  · intro hs
    have h := coord 0 hs (by
      rintro v ⟨g,hg,e,rfl⟩
      exact (cusp _ _ (hg.1 0) (hg.1 1) e).1)
    simp at h
  · intro u
    constructor
    · intro hs
      refine coord 0 hs ?_
      rintro v ⟨g,hg,e,rfl⟩
      have h := e 2
      simp [fpsMul, sumRange, hg.1] at h
      simpa [arcTangent] using h
    · intro hu
      let g : Fin 2 → Arc 3 := ![![0,t,0], ![0,0,t]]
      refine ⟨2, ![u 1, u 2], fun j => arcTangent (g j), ?_, ?_⟩
      · intro j
        refine ⟨g j, ⟨?_, ?_⟩, ?_, rfl⟩
        · intro i
          fin_cases j <;> fin_cases i <;> simp [g,t]
        · fin_cases j
          · exact ⟨1, by simp [g,t]⟩
          · exact ⟨2, by simp [g,t]⟩
        · intro k
          fin_cases j <;> simp [g, Pi.zero_def, mz, zm]
      · intro i
        fin_cases i <;> norm_num [sumFin, arcTangent, g, t, hu, Fin.mk_one] <;> rfl
