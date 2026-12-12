import OMAStatements.S_mo_83863
import Mathlib.Tactic.Ring

namespace OMA.Helper

open OMA.S_mo_83863

private lemma quatMul_assoc {R : Type*} [CommRing R] (f g : R) (x y z : R × R × R × R) :
    quatMul f g (quatMul f g x y) z = quatMul f g x (quatMul f g y z) := by
  rcases x with ⟨a0, a1, a2, a3⟩
  rcases y with ⟨b0, b1, b2, b3⟩
  rcases z with ⟨c0, c1, c2, c3⟩
  simp only [quatMul, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

private lemma quatConj_mul {R : Type*} [CommRing R] (f g : R) (x y : R × R × R × R) :
    quatConj (quatMul f g x y) = quatMul f g (quatConj y) (quatConj x) := by
  rcases x with ⟨a0, a1, a2, a3⟩
  rcases y with ⟨b0, b1, b2, b3⟩
  simp only [quatMul, quatConj, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

private lemma quat_cayley_hamilton {R : Type*} [CommRing R] (f g : R) (x : R × R × R × R) :
    let x2 := quatMul f g x x
    let tr := quatTrace x
    let nr := quatNorm f g x
    (x2.1 - tr * x.1 + nr, x2.2.1 - tr * x.2.1,
      x2.2.2.1 - tr * x.2.2.1, x2.2.2.2 - tr * x.2.2.2) = (0, 0, 0, 0) := by
  rcases x with ⟨a0, a1, a2, a3⟩
  simp only [quatMul, quatTrace, quatNorm, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

private lemma quatNorm_mul {R : Type*} [CommRing R] (f g : R) (x y : R × R × R × R) :
    quatNorm f g (quatMul f g x y) = quatNorm f g x * quatNorm f g y := by
  rcases x with ⟨a0, a1, a2, a3⟩
  rcases y with ⟨b0, b1, b2, b3⟩
  simp only [quatMul, quatNorm]
  ring

private lemma splitHom_mul {R : Type*} [CommRing R] (f s : R) (x y : R × R × R × R) :
    splitHom f s (quatMul f (s ^ 2) x y) = mat2Mul (splitHom f s x) (splitHom f s y) := by
  rcases x with ⟨a0, a1, a2, a3⟩
  rcases y with ⟨b0, b1, b2, b3⟩
  simp only [splitHom, quatMul, mat2Mul, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

private lemma splitHom_trace {R : Type*} [CommRing R] (f s : R) (x : R × R × R × R) :
    mat2Trace (splitHom f s x) = quatTrace x := by
  rcases x with ⟨a0, a1, a2, a3⟩
  simp only [splitHom, mat2Trace, quatTrace]
  ring

private lemma splitHom_det {R : Type*} [CommRing R] (f s : R) (x : R × R × R × R) :
    mat2Det (splitHom f s x) = quatNorm f (s ^ 2) x := by
  rcases x with ⟨a0, a1, a2, a3⟩
  simp only [splitHom, mat2Det, quatNorm]
  ring

private lemma mat2Mul_assoc {R : Type*} [CommRing R] (A B C : R × R × R × R) :
    mat2Mul (mat2Mul A B) C = mat2Mul A (mat2Mul B C) := by
  rcases A with ⟨a0, a1, a2, a3⟩
  rcases B with ⟨b0, b1, b2, b3⟩
  rcases C with ⟨c0, c1, c2, c3⟩
  simp only [mat2Mul, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

private lemma mat2Mul_one_left {R : Type*} [CommRing R] (A : R × R × R × R) :
    mat2Mul (1, 0, 0, 1) A = A := by
  rcases A with ⟨a0, a1, a2, a3⟩
  simp only [mat2Mul, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

private lemma mat2Mul_one_right {R : Type*} [CommRing R] (A : R × R × R × R) :
    mat2Mul A (1, 0, 0, 1) = A := by
  rcases A with ⟨a0, a1, a2, a3⟩
  simp only [mat2Mul, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

private lemma mat2Mul_add_left {R : Type*} [CommRing R] (A B C : R × R × R × R) :
    mat2Mul (A.1 + B.1, A.2.1 + B.2.1, A.2.2.1 + B.2.2.1, A.2.2.2 + B.2.2.2) C =
      ((mat2Mul A C).1 + (mat2Mul B C).1, (mat2Mul A C).2.1 + (mat2Mul B C).2.1,
       (mat2Mul A C).2.2.1 + (mat2Mul B C).2.2.1, (mat2Mul A C).2.2.2 + (mat2Mul B C).2.2.2) := by
  rcases A with ⟨a0, a1, a2, a3⟩
  rcases B with ⟨b0, b1, b2, b3⟩
  rcases C with ⟨c0, c1, c2, c3⟩
  simp only [mat2Mul, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

private lemma mat2Mul_add_right {R : Type*} [CommRing R] (A B C : R × R × R × R) :
    mat2Mul A (B.1 + C.1, B.2.1 + C.2.1, B.2.2.1 + C.2.2.1, B.2.2.2 + C.2.2.2) =
      ((mat2Mul A B).1 + (mat2Mul A C).1, (mat2Mul A B).2.1 + (mat2Mul A C).2.1,
       (mat2Mul A B).2.2.1 + (mat2Mul A C).2.2.1, (mat2Mul A B).2.2.2 + (mat2Mul A C).2.2.2) := by
  rcases A with ⟨a0, a1, a2, a3⟩
  rcases B with ⟨b0, b1, b2, b3⟩
  rcases C with ⟨c0, c1, c2, c3⟩
  simp only [mat2Mul, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

private lemma mat2Trace_mul_comm {R : Type*} [CommRing R] (A B : R × R × R × R) :
    mat2Trace (mat2Mul A B) = mat2Trace (mat2Mul B A) := by
  rcases A with ⟨a0, a1, a2, a3⟩
  rcases B with ⟨b0, b1, b2, b3⟩
  simp only [mat2Trace, mat2Mul]
  ring

private lemma mat2Det_mul {R : Type*} [CommRing R] (A B : R × R × R × R) :
    mat2Det (mat2Mul A B) = mat2Det A * mat2Det B := by
  rcases A with ⟨a0, a1, a2, a3⟩
  rcases B with ⟨b0, b1, b2, b3⟩
  simp only [mat2Det, mat2Mul]
  ring

private lemma ramOrderMul_assoc {R : Type*} [CommRing R] (f : R) (x w z : R × R × R × R) :
    ramOrderMul f (ramOrderMul f x w) z = ramOrderMul f x (ramOrderMul f w z) := by
  rcases x with ⟨a0, a1, a2, a3⟩
  rcases w with ⟨b0, b1, b2, b3⟩
  rcases z with ⟨c0, c1, c2, c3⟩
  simp only [ramOrderMul, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

private lemma map_zero_of_add {R : Type*} [CommRing R] (φ : R → R)
    (hadd : ∀ a b, φ (a + b) = φ a + φ b) : φ 0 = 0 := by
  have h := hadd 0 0
  rw [zero_add] at h
  calc φ 0 = φ 0 + φ 0 - φ 0 := by ring
    _ = φ 0 - φ 0 := by rw [← h]
    _ = 0 := by ring

private lemma map_neg_of_add {R : Type*} [CommRing R] (φ : R → R)
    (hadd : ∀ a b, φ (a + b) = φ a + φ b) (a : R) : φ (-a) = -φ a := by
  have h0 := map_zero_of_add φ hadd
  have h := hadd (-a) a
  rw [neg_add_cancel, h0] at h
  calc φ (-a) = φ (-a) + φ a - φ a := by ring
    _ = 0 - φ a := by rw [← h]
    _ = -φ a := by ring

private lemma map_sub_of_add {R : Type*} [CommRing R] (φ : R → R)
    (hadd : ∀ a b, φ (a + b) = φ a + φ b) (a b : R) : φ (a - b) = φ a - φ b := by
  rw [sub_eq_add_neg, hadd, map_neg_of_add φ hadd, sub_eq_add_neg]

end OMA.Helper

theorem OMA.solution : type_of% @OMA.S_mo_83863.main := by
  open OMA.S_mo_83863 OMA.Helper in
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ f g
    refine ⟨quatMul_assoc f g, ?_, quatConj_mul f g, quat_cayley_hamilton f g, quatNorm_mul f g, ?_⟩
    · simp only [quatMul, Prod.mk.injEq]
      refine ⟨⟨by ring, by ring, by ring, by ring⟩,
        ⟨by ring, by ring, by ring, by ring⟩,
        ⟨by ring, by ring, by ring, by ring⟩,
        ⟨by ring, by ring, by ring, by ring⟩,
        ⟨by ring, by ring, by ring, by ring⟩⟩
    · simp only [quatMul, quatTrace]
      ring
  · intro R _ u v g
    simp only [quatMul, quatTrace]
    exact ⟨by ring, by ring⟩
  · intro R _ f s
    refine ⟨?_, splitHom_mul f s, splitHom_trace f s, splitHom_det f s⟩
    simp only [splitHom, Prod.mk.injEq]
    refine ⟨by ring, by ring, by ring, by ring⟩
  · intro R _ P P_inv φ hPP hP_P h1 hadd hmul
    have h0 := map_zero_of_add φ hadd
    have hsub := map_sub_of_add φ hadd
    let mapM : (R × R × R × R) → (R × R × R × R) := fun M => (φ M.1, φ M.2.1, φ M.2.2.1, φ M.2.2.2)
    have hmap_one : mapM (1, 0, 0, 1) = (1, 0, 0, 1) := by
      simp [mapM, h1, h0]
    have hmap_add : ∀ A B, mapM (A.1 + B.1, A.2.1 + B.2.1, A.2.2.1 + B.2.2.1, A.2.2.2 + B.2.2.2) =
        ((mapM A).1 + (mapM B).1, (mapM A).2.1 + (mapM B).2.1,
         (mapM A).2.2.1 + (mapM B).2.2.1, (mapM A).2.2.2 + (mapM B).2.2.2) := by
      intro A B
      simp [mapM, hadd]
    have hmap_mul : ∀ A B, mapM (mat2Mul A B) = mat2Mul (mapM A) (mapM B) := by
      intro A B
      rcases A with ⟨a0, a1, a2, a3⟩
      rcases B with ⟨b0, b1, b2, b3⟩
      simp [mapM, mat2Mul, hadd, hmul]
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [twistedConj]
      change mat2Mul (mat2Mul P (mapM (1, 0, 0, 1))) P_inv = (1, 0, 0, 1)
      rw [hmap_one, mat2Mul_one_right, hPP]
    · intro M N hM hN
      refine ⟨?_, ?_⟩
      · dsimp only [twistedConj] at hM hN ⊢
        change mat2Mul (mat2Mul P (mapM (mat2Mul M N))) P_inv = mat2Mul M N
        rw [hmap_mul]
        calc mat2Mul (mat2Mul P (mat2Mul (mapM M) (mapM N))) P_inv
            = mat2Mul (mat2Mul (mat2Mul P (mapM M)) (mapM N)) P_inv := by
              rw [← mat2Mul_assoc P (mapM M) (mapM N)]
          _ = mat2Mul (mat2Mul (mat2Mul P (mapM M)) (mat2Mul (1, 0, 0, 1) (mapM N))) P_inv := by
              rw [mat2Mul_one_left]
          _ = mat2Mul (mat2Mul (mat2Mul P (mapM M)) (mat2Mul (mat2Mul P_inv P) (mapM N))) P_inv := by
              rw [hP_P]
          _ = mat2Mul (mat2Mul (mat2Mul P (mapM M)) P_inv) (mat2Mul (mat2Mul P (mapM N)) P_inv) := by
              simp only [mat2Mul_assoc]
          _ = mat2Mul M N := by rw [hM, hN]
      · dsimp only [twistedConj] at hM hN ⊢
        change mat2Mul (mat2Mul P (mapM (M.1 + N.1, M.2.1 + N.2.1, M.2.2.1 + N.2.2.1, M.2.2.2 + N.2.2.2))) P_inv =
          (M.1 + N.1, M.2.1 + N.2.1, M.2.2.1 + N.2.2.1, M.2.2.2 + N.2.2.2)
        rw [hmap_add, mat2Mul_add_right, mat2Mul_add_left]
        change ((mat2Mul (mat2Mul P (mapM M)) P_inv).1 + (mat2Mul (mat2Mul P (mapM N)) P_inv).1,
                (mat2Mul (mat2Mul P (mapM M)) P_inv).2.1 + (mat2Mul (mat2Mul P (mapM N)) P_inv).2.1,
                (mat2Mul (mat2Mul P (mapM M)) P_inv).2.2.1 + (mat2Mul (mat2Mul P (mapM N)) P_inv).2.2.1,
                (mat2Mul (mat2Mul P (mapM M)) P_inv).2.2.2 + (mat2Mul (mat2Mul P (mapM N)) P_inv).2.2.2) = _
        rw [hM, hN]
    · intro M hM
      dsimp only [twistedConj] at hM
      have hM' : mat2Mul (mat2Mul P (mapM M)) P_inv = M := hM
      refine ⟨?_, ?_⟩
      · calc φ (mat2Trace M)
            = mat2Trace (mapM M) := by simp [mapM, mat2Trace, hadd]
          _ = mat2Trace (mat2Mul (1, 0, 0, 1) (mapM M)) := by rw [mat2Mul_one_left]
          _ = mat2Trace (mat2Mul (mat2Mul P_inv P) (mapM M)) := by rw [hP_P]
          _ = mat2Trace (mat2Mul P_inv (mat2Mul P (mapM M))) := by rw [mat2Mul_assoc]
          _ = mat2Trace (mat2Mul (mat2Mul P (mapM M)) P_inv) := by rw [mat2Trace_mul_comm]
          _ = mat2Trace M := by rw [hM']
      · calc φ (mat2Det M)
            = mat2Det (mapM M) := by simp [mapM, mat2Det, hsub, hmul]
          _ = 1 * mat2Det (mapM M) := by ring
          _ = mat2Det (1, 0, 0, 1) * mat2Det (mapM M) := by simp [mat2Det]
          _ = mat2Det (mat2Mul P P_inv) * mat2Det (mapM M) := by rw [hPP]
          _ = (mat2Det P * mat2Det P_inv) * mat2Det (mapM M) := by rw [mat2Det_mul]
          _ = (mat2Det P * mat2Det (mapM M)) * mat2Det P_inv := by ring
          _ = mat2Det (mat2Mul (mat2Mul P (mapM M)) P_inv) := by simp only [mat2Det_mul]
          _ = mat2Det M := by rw [hM']
  · intro R _ σ h1 hadd hmul
    have hiff : ∀ M : R × R × R × R,
        twistedConj (1, 0, 0, -1) (1, 0, 0, -1) σ M = M ↔
          σ M.1 = M.1 ∧ σ M.2.1 = -M.2.1 ∧ σ M.2.2.1 = -M.2.2.1 ∧ σ M.2.2.2 = M.2.2.2 := by
      intro M
      rcases M with ⟨m1, m2, m3, m4⟩
      simp only [twistedConj, mat2Mul, Prod.mk.injEq]
      have h_simp : (1 * σ m1 + 0 * σ m3) * 1 + (1 * σ m2 + 0 * σ m4) * 0 = σ m1 ∧
          (1 * σ m1 + 0 * σ m3) * 0 + (1 * σ m2 + 0 * σ m4) * (-1) = -σ m2 ∧
          (0 * σ m1 + (-1) * σ m3) * 1 + (0 * σ m2 + (-1) * σ m4) * 0 = -σ m3 ∧
          (0 * σ m1 + (-1) * σ m3) * 0 + (0 * σ m2 + (-1) * σ m4) * (-1) = σ m4 :=
        ⟨by ring, by ring, by ring, by ring⟩
      rw [h_simp.1, h_simp.2.1, h_simp.2.2.1, h_simp.2.2.2]
      exact ⟨fun ⟨ha, hb, hc, hd⟩ => ⟨ha, neg_eq_iff_eq_neg.mp hb, neg_eq_iff_eq_neg.mp hc, hd⟩,
        fun ⟨ha, hb, hc, hd⟩ => ⟨ha, neg_eq_iff_eq_neg.mpr hb, neg_eq_iff_eq_neg.mpr hc, hd⟩⟩
    refine ⟨hiff, ?_⟩
    intro y f hy hy2
    refine ⟨ramOrderMul_assoc f, ?_⟩
    intro x w
    refine ⟨?_, ?_, ?_⟩
    · rcases x with ⟨x1, x2, x3, x4⟩
      rcases w with ⟨w1, w2, w3, w4⟩
      simp only [mat2Mul, ramOrderMul, Prod.mk.injEq]
      refine ⟨?_, by ring, by ring, ?_⟩
      · calc x1 * w1 + y * x2 * (y * w3) = x1 * w1 + y ^ 2 * x2 * w3 := by ring
          _ = x1 * w1 + f * x2 * w3 := by rw [hy2]
      · calc y * x3 * (y * w2) + x4 * w4 = y ^ 2 * x3 * w2 + x4 * w4 := by ring
          _ = f * x3 * w2 + x4 * w4 := by rw [hy2]
    · rcases x with ⟨x1, x2, x3, x4⟩
      simp only [mat2Det]
      calc x1 * x4 - y * x2 * (y * x3) = x1 * x4 - y ^ 2 * x2 * x3 := by ring
        _ = x1 * x4 - f * x2 * x3 := by rw [hy2]
    · intro hx1 hx2 hx3 hx4
      rw [hiff]
      refine ⟨hx1, ?_, ?_, hx4⟩
      · rw [hmul, hy, hx2]
        ring
      · rw [hmul, hy, hx3]
        ring
