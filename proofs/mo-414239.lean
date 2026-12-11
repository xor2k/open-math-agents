import OMAStatements.S_mo_414239

namespace OMA.S_mo_414239.Proof

private theorem isSL2_kodaira (F : KodairaFiber) : IsSL2 (kodairaMonodromy F) := by
  cases F with
  | iso f => cases f <;> rfl
  | In n => simp [IsSL2, matDet, kodairaMonodromy]
  | InStar n => simp [IsSL2, matDet, kodairaMonodromy]

private theorem trace_conj (P M₁ M₂ : Mat2) (hP : IsSL2 P)
    (hEq : matMul P M₁ = matMul M₂ P) : matTrace M₁ = matTrace M₂ := by
  rcases P with ⟨pa, pb, pc, pd⟩
  rcases M₁ with ⟨a1, b1, c1, d1⟩
  rcases M₂ with ⟨a2, b2, c2, d2⟩
  simp only [IsSL2, matDet] at hP
  simp only [matMul, Mat2.mk.injEq] at hEq
  rcases hEq with ⟨h1, h2, h3, h4⟩
  simp only [matTrace]
  calc
    a1 + d1 = (pa * pd - pb * pc) * (a1 + d1) := by rw [hP]; ring
    _ = pd * (pa * a1 + pb * c1) - pc * (pa * b1 + pb * d1)
        - pb * (pc * a1 + pd * c1) + pa * (pc * b1 + pd * d1) := by ring
    _ = pd * (a2 * pa + b2 * pc) - pc * (a2 * pb + b2 * pd)
        - pb * (c2 * pa + d2 * pc) + pa * (c2 * pb + d2 * pd) := by rw [h1, h2, h3, h4]
    _ = (pa * pd - pb * pc) * (a2 + d2) := by ring
    _ = a2 + d2 := by rw [hP]; ring

private theorem iso_pow_ne_id (f : IsotrivialFiber) (k : Nat) (hk0 : 0 < k)
    (hk : k < isoOrder f) : matPow (kodairaMonodromy (.iso f)) k ≠ matId := by
  rcases k with _ | _ | _ | _ | _ | _ | k
  · omega
  · cases f <;> simp_all [isoOrder] <;> decide
  · cases f <;> simp_all [isoOrder] <;> decide
  · cases f <;> simp_all [isoOrder] <;> decide
  · cases f <;> simp_all [isoOrder] <;> decide
  · cases f <;> simp_all [isoOrder] <;> decide
  · cases f <;> simp_all [isoOrder] <;> omega

private theorem part1_proof : Part1 := by
  refine ⟨isSL2_kodaira, trace_conj, ?_⟩
  intro f
  refine ⟨by cases f <;> decide, ?_, by cases f <;> decide, ?_⟩
  · exact iso_pow_ne_id f
  · rintro ⟨P, hP, hConj⟩
    have htr := trace_conj P (kodairaMonodromy (.iso f)) matId hP hConj
    have hne : matTrace (kodairaMonodromy (.iso f)) ≠ 2 := by cases f <;> decide
    exact hne (htr.trans rfl)

private theorem part2_proof : Part2 := by
  intro f
  refine ⟨by cases f <;> decide, by cases f <;> decide, ?_⟩
  intro g hg
  cases f <;> cases g <;> simp_all [kodairaMonodromy, matMul, matId, isoDual]

private theorem matMul_assoc (A B C : Mat2) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  rcases A with ⟨a1, b1, c1, d1⟩
  rcases B with ⟨a2, b2, c2, d2⟩
  rcases C with ⟨a3, b3, c3, d3⟩
  simp only [matMul, Mat2.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

private theorem matMul_id_left (A : Mat2) : matMul matId A = A := by
  rcases A with ⟨a, b, c, d⟩
  simp [matMul, matId]

private theorem evalWord_append (u v : SL2Word) :
    evalWord (u ++ v) = matMul (evalWord u) (evalWord v) := by
  induction u with
  | nil => simp [evalWord, matMul_id_left]
  | cons g gs ih => simp [evalWord, ih, matMul_assoc]

private theorem evalWord_rel {w₁ w₂ : SL2Word} (h : SL2Rel w₁ w₂) :
    evalWord w₁ = evalWord w₂ := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | append _ _ ih1 ih2 => simp [evalWord_append, ih1, ih2]
  | cancel_S => rfl
  | cancel_SInv => rfl
  | cancel_T => rfl
  | cancel_TInv => rfl
  | rel_S4 => rfl
  | rel_S2_ST3 => rfl

private theorem abelWord_append (u v : SL2Word) :
    abelWord (u ++ v) = abelWord u + abelWord v := by
  induction u with
  | nil => simp [abelWord]
  | cons g gs ih => simp [abelWord, ih, Int.add_assoc]

private theorem abelWord_rel {w₁ w₂ : SL2Word} (h : SL2Rel w₁ w₂) :
    (abelWord w₁) % 12 = (abelWord w₂) % 12 := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | append _ _ ih1 ih2 =>
      simp only [abelWord_append]
      omega
  | cancel_S => decide
  | cancel_SInv => decide
  | cancel_T => decide
  | cancel_TInv => decide
  | rel_S4 => decide
  | rel_S2_ST3 => decide

private theorem abelWord_inv_sum (u : SL2Word) :
    (abelWord u + abelWord (invWord u)) % 12 = 0 := by
  induction u with
  | nil => rfl
  | cons g gs ih =>
      simp only [abelWord, invWord, abelWord_append]
      cases g <;> simp only [abelGen, invGen] <;> omega

private theorem abelWord_conj (u w : SL2Word) :
    (abelWord (u ++ w ++ invWord u)) % 12 = (abelWord w) % 12 := by
  have h := abelWord_inv_sum u
  simp only [abelWord_append]
  omega

private theorem evalWord_replicate_T (n : Nat) :
    evalWord (List.replicate n .T) = ⟨1, (n : Int), 0, 1⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [List.replicate_succ, evalWord, evalGen, ih, matT, matMul, Mat2.mk.injEq]
      refine ⟨by ring, ?_, by ring, by ring⟩
      omega

private theorem abelWord_replicate_T (n : Nat) :
    abelWord (List.replicate n .T) = (n : Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [List.replicate_succ, abelWord, abelGen, ih]
      omega

private theorem kodairaWord_spec (F : KodairaFiber) :
    evalWord (kodairaWord F) = kodairaMonodromy F ∧
    (kodairaEuler F : Int) % 12 = (abelWord (kodairaWord F)) % 12 := by
  cases F with
  | iso f => cases f <;> constructor <;> decide
  | In n =>
      refine ⟨evalWord_replicate_T n, ?_⟩
      simp [kodairaEuler, kodairaWord, abelWord_replicate_T]
  | InStar n =>
      refine ⟨?_, ?_⟩
      · simp only [kodairaWord, evalWord_append, evalWord_replicate_T, kodairaMonodromy]
        have hSS : evalWord [.S, .S] = ⟨-1, 0, 0, -1⟩ := by decide
        rw [hSS]
        simp [matMul]
      · simp only [kodairaEuler, kodairaWord, abelWord_append, abelWord_replicate_T]
        have hSS : abelWord [.S, .S] = 18 := by decide
        rw [hSS]
        omega

private theorem abelWord_flatMap (fs : List KodairaFiber) :
    (abelWord (fs.flatMap kodairaWord)) % 12 =
      (listNatSum (fs.map kodairaEuler) : Int) % 12 := by
  induction fs with
  | nil => rfl
  | cons F fs ih =>
      simp only [List.flatMap_cons, List.map_cons, listNatSum, abelWord_append]
      have hF := (kodairaWord_spec F).2
      omega

private theorem part3_proof : Part3 := by
  refine ⟨fun _ _ h => evalWord_rel h, fun _ _ h => abelWord_rel h,
    abelWord_conj, kodairaWord_spec, ?_⟩
  intro fs hrel
  have h1 := abelWord_rel hrel
  rw [abelWord_flatMap] at h1
  have h0 : abelWord [] = 0 := rfl
  rw [h0] at h1
  exact Nat.dvd_of_mod_eq_zero (by omega)

private theorem part4_proof : Part4 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rcases i with ⟨i, hi⟩
    rcases i with _ | _ | _ | _ | _ | i
    <;> first | exact ⟨rfl, rfl, rfl⟩ | omega
  · intro i
    rcases i with ⟨i, hi⟩
    rcases i with _ | _ | _ | i
    <;> first | exact ⟨rfl, rfl, rfl⟩ | omega
  · intro f
    cases f <;> decide

end OMA.S_mo_414239.Proof

theorem OMA.solution : type_of% @OMA.S_mo_414239.main :=
  ⟨OMA.S_mo_414239.Proof.part1_proof,
   OMA.S_mo_414239.Proof.part2_proof,
   OMA.S_mo_414239.Proof.part3_proof,
   OMA.S_mo_414239.Proof.part4_proof⟩
