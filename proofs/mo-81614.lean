import OMAStatements.S_mo_81614
import Mathlib

namespace OMA.S_mo_81614.Proof

private lemma norm_zero (x : ℚ × ℚ) : cNorm x = 0 ↔ x = cZero := by
  constructor
  · intro h
    change x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2 = 0 at h
    have hs : (2 * x.1 - x.2) ^ 2 + 3 * x.2 ^ 2 = 0 := by
      linear_combination 4 * h
    have hy : x.2 = 0 := by
      nlinarith [sq_nonneg (2 * x.1 - x.2), sq_nonneg x.2]
    have hx : x.1 = 0 := by
      rw [hy] at h
      nlinarith [sq_nonneg x.1]
    exact Prod.ext hx hy
  · rintro rfl
    norm_num [cNorm, cZero]

private lemma mul_zero_cases {x y : ℚ × ℚ} (h : cMul x y = cZero) :
    x = cZero ∨ y = cZero := by
  have hn : cNorm (cMul x y) = cNorm x * cNorm y := by
    simp only [cNorm, cMul]
    ring
  rw [h, (norm_zero cZero).2 rfl] at hn
  rcases mul_eq_zero.mp hn.symm with hx | hy
  · exact Or.inl ((norm_zero x).1 hx)
  · exact Or.inr ((norm_zero y).1 hy)

private lemma cmul_assoc (x y z : ℚ × ℚ) : cMul (cMul x y) z = cMul x (cMul y z) := by
  apply Prod.ext <;> simp only [cMul] <;> ring

private lemma cmul_comm (x y : ℚ × ℚ) : cMul x y = cMul y x := by
  apply Prod.ext <;> simp only [cMul] <;> ring

private lemma mul_one' (x : ℚ × ℚ) : cMul x cOne = x := by
  apply Prod.ext <;> simp [cMul, cOne]

private lemma one_mul' (x : ℚ × ℚ) : cMul cOne x = x := by
  rw [cmul_comm, mul_one']

private lemma mul_zero' (x : ℚ × ℚ) : cMul x cZero = cZero := by
  apply Prod.ext <;> simp [cMul, cZero]

private lemma zero_mul' (x : ℚ × ℚ) : cMul cZero x = cZero := by
  rw [cmul_comm, mul_zero']

private lemma inv_mul' {x : ℚ × ℚ} (hx : x ≠ cZero) : cMul (cInv x) x = cOne := by
  have hn : cNorm x ≠ 0 := fun h => hx ((norm_zero x).1 h)
  apply Prod.ext <;> simp only [cMul, cInv, cOne] <;>
    field_simp [hn] <;> simp only [cNorm] <;> ring

private lemma cancel_left {x y z : ℚ × ℚ} (hx : x ≠ cZero)
    (h : cMul x y = cMul x z) : y = z := by
  have h' := congrArg (cMul (cInv x)) h
  simpa only [← cmul_assoc, inv_mul' hx, one_mul'] using h'

private lemma char_add_left (l m x : Fin 3) :
    char3 (l + m) x = cMul (char3 l x) (char3 m x) := by
  fin_cases l <;> fin_cases m <;> fin_cases x <;> decide +kernel

private lemma char_add_right (l x y : Fin 3) :
    char3 l (x + y) = cMul (char3 l x) (char3 l y) := by
  fin_cases l <;> fin_cases x <;> fin_cases y <;> decide +kernel

private lemma char_zero_left (x : Fin 3) : char3 0 x = cOne := by
  fin_cases x <;> decide +kernel

private lemma char_zero_right (l : Fin 3) : char3 l 0 = cOne := by
  fin_cases l <;> decide +kernel

private lemma char_neg_left (l x : Fin 3) : cMul (char3 l x) (char3 (-l) x) = cOne := by
  fin_cases l <;> fin_cases x <;> decide +kernel

private lemma char_neg_right (l x : Fin 3) : cMul (char3 l x) (char3 l (-x)) = cOne := by
  fin_cases l <;> fin_cases x <;> decide +kernel

private lemma sigma_basis :
    schrodAct h3Sigma (delta3 0) = delta3 2 ∧
    schrodAct h3Sigma (delta3 1) = delta3 0 ∧
    schrodAct h3Sigma (delta3 2) = delta3 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> (funext x; fin_cases x <;> decide +kernel)

private lemma tau_basis :
    schrodAct h3Tau (delta3 0) = delta3 0 ∧
    schrodAct h3Tau (delta3 1) = vSmul cOmega (delta3 1) ∧
    schrodAct h3Tau (delta3 2) = vSmul (cMul cOmega cOmega) (delta3 2) := by
  refine ⟨?_, ?_, ?_⟩ <;> (funext x; fin_cases x <;> decide +kernel)

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private lemma basis (v : Fin 3 → ℚ × ℚ) :
    v = vAdd (vSmul (v 0) (delta3 0)) (vAdd (vSmul (v 1) (delta3 1)) (vSmul (v 2) (delta3 2))) := by
  funext i
  rcases fin3_cases i with rfl | rfl | rfl <;> apply Prod.ext <;>
    norm_num [vAdd, vSmul, delta3, cAdd, cMul, cZero, cOne, Fin.ext_iff]

private lemma act_smul (g : (ℚ × ℚ) × Fin 3 × Fin 3) (a : ℚ × ℚ) (v : Fin 3 → ℚ × ℚ) :
    schrodAct g (vSmul a v) = vSmul a (schrodAct g v) := by
  funext i
  apply Prod.ext <;> simp only [schrodAct, vSmul, cMul] <;> ring

private lemma project_zero (f : Fin 3 → ℚ × ℚ) :
    vAdd f (vAdd (schrodAct h3Tau f) (schrodAct h3Tau (schrodAct h3Tau f))) =
      vSmul (cMul (3, 0) (f 0)) (delta3 0) := by
  funext i
  fin_cases i <;> apply Prod.ext <;>
    norm_num [vAdd, vSmul, schrodAct, h3Tau, delta3, char3, cAdd, cMul, cOne, cOmega, cZero] <;> ring

private lemma fixed_tau (f : Fin 3 → ℚ × ℚ) (h : schrodAct h3Tau f = f) :
    f = vSmul (f 0) (delta3 0) := by
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  change cMul (cMul cOne cOmega) (f 1) = f 1 at h1
  change cMul (cMul cOne (-1, -1)) (f 2) = f 2 at h2
  have vanish (a w : ℚ × ℚ) (hw : w = cOmega ∨ w = (-1, -1))
      (ha : cMul w a = a) : a = cZero := by
    have hf := congrArg Prod.fst ha
    have hs := congrArg Prod.snd ha
    rcases hw with rfl | rfl <;>
      norm_num [cMul, cOmega] at hf hs <;>
      apply Prod.ext <;> change _ = (0 : ℚ) <;> linarith
  have hz1 := vanish _ _ (Or.inl rfl) (by rwa [one_mul'] at h1)
  have hz2 := vanish _ _ (Or.inr rfl) (by rwa [one_mul'] at h2)
  funext i
  fin_cases i
  · change f 0 = cMul (f 0) cOne
    rw [mul_one']
  · change f 1 = cMul (f 0) cZero
    rw [mul_zero', hz1]
  · change f 2 = cMul (f 0) cZero
    rw [mul_zero', hz2]

private lemma sub_zero_iff (x y : ℚ × ℚ) : cSub x y = cZero ↔ x = y := by
  simp only [cSub, cZero, Prod.mk.injEq, sub_eq_zero]
  exact ⟨fun h => Prod.ext h.1 h.2, fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩

private lemma square_zero {x : ℚ × ℚ} (h : cMul x x = cZero) : x = cZero :=
  (mul_zero_cases h).elim id id

private lemma singular (lam : ℚ × ℚ) :
    (∃ x y z : ℚ × ℚ, (x ≠ cZero ∨ y ≠ cZero ∨ z ≠ cZero) ∧ IsHesseSingular lam x y z) ↔
      cCube lam = cOne := by
  constructor
  · rintro ⟨x, y, z, hn, hx, hy, hz⟩
    rw [sub_zero_iff] at hx hy hz
    have nx : x ≠ cZero := by
      intro h
      rw [h, mul_zero', mul_zero'] at hy
      rw [h, zero_mul', mul_zero'] at hz
      exact hn.elim (fun h' => h' h) fun h' => h'.elim
        (fun h' => h' (square_zero hy)) (fun h' => h' (square_zero hz))
    have ny : y ≠ cZero := by
      intro h
      rw [h, zero_mul', mul_zero'] at hx
      exact nx (square_zero hx)
    have nz : z ≠ cZero := by
      intro h
      rw [h, mul_zero', mul_zero'] at hx
      exact nx (square_zero hx)
    let p := cMul x (cMul y z)
    have hp : p ≠ cZero := fun h => (mul_zero_cases h).elim nx
      (fun h' => (mul_zero_cases h').elim ny nz)
    have hp2 : cMul p p ≠ cZero := fun h => hp (square_zero h)
    apply cancel_left hp2
    rw [cmul_comm (cMul p p) (cCube lam), mul_one']
    calc
      cMul (cCube lam) (cMul p p) =
          cMul (cMul (cMul lam (cMul y z)) (cMul lam (cMul z x)))
            (cMul lam (cMul x y)) := by
        apply Prod.ext <;> simp only [p, cCube, cMul] <;> ring
      _ = cMul p p := by
        rw [← hx, ← hy, ← hz]
        apply Prod.ext <;> simp only [p, cMul] <;> ring
  · intro h
    refine ⟨cOne, lam, lam, Or.inl (by decide +kernel), ?_⟩
    simp only [IsHesseSingular, sub_zero_iff, mul_one', one_mul']
    exact ⟨h.symm, True.intro, True.intro⟩

private lemma cubic_coefficients (c : Fin 10 → ℚ × ℚ)
    (hs : ∀ x y z, evalCubic c z x y = evalCubic c x y z)
    (ht : ∀ x y z, evalCubic c x (cMul cOmega y) (cMul (cMul cOmega cOmega) z) = evalCubic c x y z) :
    ∃ a b : ℚ × ℚ, ∀ x y z, evalCubic c x y z = hesseCubic a b x y z := by
  have h01 : c 0 = c 1 := by
    have h := (hs cOne cZero cZero).symm
    apply Prod.ext
    · simpa [evalCubic, cCube, cMul, cAdd, cZero, cOne] using congrArg Prod.fst h
    · simpa [evalCubic, cCube, cMul, cAdd, cZero, cOne] using congrArg Prod.snd h
  have h12 : c 1 = c 2 := by
    have h := (hs cZero cOne cZero).symm
    apply Prod.ext
    · simpa [evalCubic, cCube, cMul, cAdd, cZero, cOne] using congrArg Prod.fst h
    · simpa [evalCubic, cCube, cMul, cAdd, cZero, cOne] using congrArg Prod.snd h
  have h34 : c 3 = cZero ∧ c 4 = cZero := by
    have e := ht cOne cOne cZero
    have e' := ht cOne (-1, 0) cZero
    have h₁ := congrArg Prod.fst e
    have h₂ := congrArg Prod.snd e
    have h₃ := congrArg Prod.fst e'
    have h₄ := congrArg Prod.snd e'
    norm_num [evalCubic, cCube, cMul, cAdd, cOne, cZero, cOmega] at h₁ h₂ h₃ h₄
    constructor <;> apply Prod.ext <;> change _ = (0 : ℚ) <;>
      linarith only [h₁, h₂, h₃, h₄]
  have h56 : c 5 = cZero ∧ c 6 = cZero := by
    have e := ht cZero cOne cOne
    have e' := ht cZero (-1, 0) cOne
    have h₁ := congrArg Prod.fst e
    have h₂ := congrArg Prod.snd e
    have h₃ := congrArg Prod.fst e'
    have h₄ := congrArg Prod.snd e'
    norm_num [evalCubic, cCube, cMul, cAdd, cOne, cZero, cOmega] at h₁ h₂ h₃ h₄
    constructor <;> apply Prod.ext <;> change _ = (0 : ℚ) <;>
      linarith only [h₁, h₂, h₃, h₄]
  have h78 : c 7 = cZero ∧ c 8 = cZero := by
    have e := ht cOne cZero cOne
    have e' := ht (-1, 0) cZero cOne
    have h₁ := congrArg Prod.fst e
    have h₂ := congrArg Prod.snd e
    have h₃ := congrArg Prod.fst e'
    have h₄ := congrArg Prod.snd e'
    norm_num [evalCubic, cCube, cMul, cAdd, cOne, cZero, cOmega] at h₁ h₂ h₃ h₄
    constructor <;> apply Prod.ext <;> change _ = (0 : ℚ) <;>
      linarith only [h₁, h₂, h₃, h₄]
  refine ⟨c 0, c 9, ?_⟩
  intro x y z
  apply Prod.ext <;>
    simp [evalCubic, hesseCubic, ← h12, ← h01, h34.1, h34.2, h56.1, h56.2,
      h78.1, h78.2, cZero, cAdd, cMul, cCube] <;> ring

end OMA.S_mo_81614.Proof

open OMA.S_mo_81614 OMA.S_mo_81614.Proof

theorem OMA.solution : type_of% @OMA.S_mo_81614.main := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, sigma_basis, tau_basis⟩,
    ⟨?_, ?_⟩, ⟨?_, cubic_coefficients⟩, singular⟩
  · rintro ⟨k, t, l⟩ ⟨k', t', l'⟩ ⟨k'', t'', l''⟩
    simp only [h3Mul, Prod.mk.injEq]
    refine ⟨?_, add_assoc t t' t'', add_assoc l l' l''⟩
    rw [char_add_right l'' t t', char_add_left l' l'' t]
    apply Prod.ext <;> simp only [cMul] <;> ring
  · rintro ⟨k, t, l⟩
    simp [h3Mul, h3One, char_zero_right, char_zero_left, mul_one', one_mul']
  · rintro ⟨k, t, l⟩ hk
    change k ≠ cZero at hk
    simp only [h3Mul, h3Inv, h3One, Prod.mk.injEq, add_neg_cancel, neg_add_cancel,
      and_true]
    constructor
    · rw [← cmul_assoc k, cmul_comm k (cInv k), inv_mul' hk, one_mul', char_neg_left]
    · rw [cmul_assoc (cInv k) (char3 l t) k, cmul_comm (char3 l t) k, ← cmul_assoc,
        inv_mul' hk, one_mul', char_neg_right]
  · decide +kernel
  · rintro ⟨k, t, l⟩ hk
    change k ≠ cZero at hk
    constructor
    · intro hc
      have ht := congrArg Prod.fst (hc h3Tau (by decide +kernel))
      have hl := congrArg Prod.fst (hc h3Sigma (by decide +kernel))
      simp only [h3Mul, h3Tau, h3Sigma, mul_one', one_mul',
        char_zero_left, char_zero_right] at ht hl
      have et : char3 1 t = cOne := cancel_left hk (ht.trans (mul_one' k).symm)
      have el : char3 l 1 = cOne := cancel_left hk (hl.symm.trans (mul_one' k).symm)
      constructor
      · fin_cases t <;> first | rfl | exact False.elim ((by decide +kernel : _ ≠ cOne) et)
      · fin_cases l <;> first | rfl | exact False.elim ((by decide +kernel : _ ≠ cOne) el)
    · rintro ⟨ht, hl⟩ ⟨k', t', l'⟩ _
      change t = 0 at ht
      change l = 0 at hl
      subst t
      subst l
      simp [h3Mul, char_zero_right, char_zero_left, mul_one', cmul_comm k k']
  · rintro ⟨k, t, l⟩ ⟨k', t', l'⟩ f
    funext x
    simp only [schrodAct, h3Mul]
    rw [char_add_left l l' x, char_add_right l' t x, add_assoc t t' x, add_left_comm t t' x]
    apply Prod.ext <;> simp only [cMul] <;> ring
  · intro f
    funext x
    simp [schrodAct, h3One, char_zero_left, one_mul']
  · intro g c f₁ f₂
    funext x
    apply Prod.ext <;> simp only [schrodAct, vAdd, vSmul, cAdd, cMul] <;> ring
  · intro W hadd hsmul hact ⟨f, hf, i, hi⟩ v
    let u := schrodAct (cOne, i, 0) f
    have hu : W u := hact _ _ hf
    have hu0 : u 0 = f i := by
      change cMul (cMul cOne (char3 0 0)) (f (i + 0)) = f i
      rw [char_zero_left, one_mul', one_mul', add_zero]
    have hn : cMul (3, 0) (u 0) ≠ cZero := by
      intro h
      rcases mul_zero_cases h with h | h
      · exact (by decide +kernel : ((3, 0) : ℚ × ℚ) ≠ cZero) h
      · exact hi (hu0 ▸ h)
    have ht := hact h3Tau u hu
    have hproj := hadd _ _ hu (hadd _ _ ht (hact h3Tau _ ht))
    rw [project_zero] at hproj
    have h0 : W (delta3 0) := by
      have h := hsmul (cInv (cMul (3, 0) (u 0))) _ hproj
      have he : vSmul (cInv (cMul (3, 0) (u 0)))
          (vSmul (cMul (3, 0) (u 0)) (delta3 0)) = delta3 0 := by
        funext x
        simp only [vSmul, ← cmul_assoc, inv_mul' hn, one_mul']
      rwa [he] at h
    have h2 := hact h3Sigma _ h0
    rw [sigma_basis.1] at h2
    have h1 := hact h3Sigma _ h2
    rw [sigma_basis.2.2] at h1
    have hv := hadd _ _ (hsmul (v 0) _ h0)
      (hadd _ _ (hsmul (v 1) _ h1) (hsmul (v 2) _ h2))
    exact (basis v).symm ▸ hv
  · intro T hadd hsmul hsig htau
    let a := T (delta3 0) 0
    have h0 : T (delta3 0) = vSmul a (delta3 0) :=
      fixed_tau _ ((htau (delta3 0)).symm.trans (congrArg T tau_basis.1))
    have step {i j : Fin 3} (hij : schrodAct h3Sigma (delta3 i) = delta3 j)
        (hi : T (delta3 i) = vSmul a (delta3 i)) :
        T (delta3 j) = vSmul a (delta3 j) := by
      calc
        T (delta3 j) = T (schrodAct h3Sigma (delta3 i)) := congrArg T hij.symm
        _ = schrodAct h3Sigma (T (delta3 i)) := hsig _
        _ = schrodAct h3Sigma (vSmul a (delta3 i)) := congrArg _ hi
        _ = vSmul a (delta3 j) := (act_smul _ _ _).trans (congrArg (vSmul a) hij)
    have h2 := step sigma_basis.1 h0
    have h1 := step sigma_basis.2.2 h2
    refine ⟨a, fun f => ?_⟩
    let w := vAdd (vSmul (f 0) (delta3 0)) (vAdd (vSmul (f 1) (delta3 1)) (vSmul (f 2) (delta3 2)))
    calc
      T f = T w := congrArg T (basis f)
      _ = vSmul a w := by
        change T (vAdd _ _) = vSmul a (vAdd _ _)
        simp only [hadd, hsmul, h0, h1, h2]
        funext i
        apply Prod.ext <;> simp only [vAdd, vSmul, cAdd, cMul] <;> ring
      _ = vSmul a f := congrArg (vSmul a) (basis f).symm
  · intro a b x y z
    constructor <;> apply Prod.ext <;> simp [hesseCubic, cAdd, cMul, cCube, cOmega] <;> ring
