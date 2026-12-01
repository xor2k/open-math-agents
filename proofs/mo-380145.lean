import OMAStatements.S_mo_380145

namespace OMA.P_mo_380145

open S_mo_380145

private def paddedWord (x y : Letter) (i j : ℕ) : List Letter :=
  [.one] ++ List.replicate i x ++ List.replicate j y ++ [.one]

private lemma power_neg_natCast (x y : Letter) (n : ℕ) :
    power x y (-(n : ℤ)) = List.replicate n y := by
  by_cases hn : 0 ≤ -(n : ℤ)
  · have : n = 0 := by omega
    subst n
    rfl
  · rw [power, if_neg hn]
    simp

private lemma normalForm_natCast (i j : ℕ) :
    normalForm (i : ℤ) (j : ℤ) = paddedWord .a .b i j := by
  simp [normalForm, power, paddedWord]

private lemma inverseWord_normalForm_neg (i j : ℕ) :
    inverseWord (normalForm (-(j : ℤ)) (-(i : ℤ))) = paddedWord .b .a i j := by
  simp [normalForm, power_neg_natCast, inverseWord, List.reverse_append, Letter.inv,
    paddedWord, List.append_assoc]

private lemma wordValue_paddedWord (x y : Letter) (i j : ℕ) :
    wordValue (paddedWord x y i j) = i • x.value + j • y.value := by
  simp [paddedWord, wordValue, List.sum_append, List.sum_replicate,
    show Letter.one.value = 0 from rfl]

private def pairedPrefix (i : ℕ) : List (Option Letter × Option Letter) :=
  [(some .one, some .one)] ++ List.replicate i (some .a, some .b)

private def pairedSuffix (j : ℕ) : List (Option Letter × Option Letter) :=
  List.replicate j (some .b, some .a) ++ [(some .one, some .one)]

private lemma convolution_cons (x y : Letter) (u v : List Letter) :
    convolution (x :: u) (y :: v) = (some x, some y) :: convolution u v := rfl

private lemma convolution_replicate_append (x y : Letter) (n : ℕ) (u v : List Letter) :
    convolution (List.replicate n x ++ u) (List.replicate n y ++ v) =
      List.replicate n (some x, some y) ++ convolution u v := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg ((some x, some y) :: ·) ih

private lemma convolution_paddedWord (i j : ℕ) :
    convolution (paddedWord .a .b i j) (paddedWord .b .a i j) =
      pairedPrefix i ++ pairedSuffix j := by
  simp only [paddedWord, pairedPrefix, pairedSuffix, List.append_assoc, List.cons_append,
    List.nil_append, convolution_cons, convolution_replicate_append]
  rfl

end OMA.P_mo_380145

open OMA.S_mo_380145 OMA.P_mo_380145 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_380145.main) := by
  intro h
  obtain ⟨L, _, normal_mem, inverse_mem, multipliers⟩ := h
  obtain ⟨σ, inst, M, hM⟩ := multipliers .one
  let _ : Fintype σ := inst
  have left_mem (i j : ℕ) : paddedWord .a .b i j ∈ L := by
    rw [← normalForm_natCast]
    exact normal_mem i j
  have right_mem (i j : ℕ) : paddedWord .b .a i j ∈ L := by
    rw [← inverseWord_normalForm_neg]
    exact inverse_mem _ (normal_mem (-(j : ℤ)) (-(i : ℤ)))
  have accepts_iff (i j : ℕ) : pairedPrefix i ++ pairedSuffix j ∈ M.accepts ↔ i = j := by
    rw [← convolution_paddedWord, hM, wordValue_paddedWord, wordValue_paddedWord]
    simp [left_mem, right_mem, Letter.value, Prod.smul_mk, eq_comm]
  -- The suffix with j copies of (b, a) distinguishes the prefix with j copies of (a, b).
  apply not_injective_infinite_finite (fun i => M.eval (pairedPrefix i))
  intro i j hij
  have hj := (accepts_iff j j).mpr rfl
  apply (accepts_iff i j).mp
  rw [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append] at hj ⊢
  rwa [show M.evalFrom M.start (pairedPrefix i) = M.evalFrom M.start (pairedPrefix j) from hij]
