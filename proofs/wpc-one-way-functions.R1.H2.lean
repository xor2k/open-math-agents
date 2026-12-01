import OMAReductions.R_wpc_one_way_functions_R1
import Mathlib

open OMA.S_wpc_one_way_functions
open Turing StateTransition

private def modulus : ℕ := 25195908475657893494027183240048398571429282126204032027777137836043662020707595556264018525880784406918290641249515082189298559149176184502808489120072844992687392807287776735971418347270261896375014971824691165077613379859095700097330459748808428401797429100642458691817195118746121515172654632282216869987549182422433637259085141865462043576798423387184774447920739934236584823824281198163815010674810451660377306056201619676256133844143603833904414952634432190114657544454178424020924616515723350778707749817125772467962926386356373289912154831438167899885040445364023527381951378636564391212010397122822120720357

private def decode (xs : List Bool) : ℕ :=
  xs.foldl (fun acc b => 2 * acc + if b then 1 else 0) 0

private def square (xs : List Bool) : List Bool :=
  (Nat.digits 2 ((decode xs * decode xs) % modulus)).map (fun d => d == 1)

private def invert (_ : ℕ × List Bool × List Bool) : List Bool := []

-- adapted from `constTM` in proofs/wpc-one-way-functions.R1.H1.lean.
private abbrev emptyTM : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ k := if k then Bool else Option Bool
  Λ := Unit
  main := ()
  σ := Bool
  initialState := false
  Γk₀Fin := inferInstanceAs (Fintype (Option Bool))
  m _ := .pop false (fun _ symbol => symbol.isSome)
    (.branch id (.load (fun _ => false) (.goto (fun _ => ()))) .halt)

private def emptyCfg (label : Option Unit) (xs : List (Option Bool)) : emptyTM.Cfg :=
  ⟨label, false, fun k => match k with
    | false => xs
    | true => []⟩

-- adapted from `constTM_drain` in proofs/wpc-one-way-functions.R1.H1.lean.
private theorem emptyTM_drain (xs : List (Option Bool)) :
    (flip bind emptyTM.step)^[xs.length + 1] (some (emptyCfg (some ()) xs)) =
      some (emptyCfg none []) := by
  have step_nil : emptyTM.step (emptyCfg (some ()) []) = some (emptyCfg none []) := by
    simp only [FinTM2.step, emptyCfg, emptyTM, TM2.step, TM2.stepAux, List.head?_nil,
      Option.isSome_none, id_eq, Bool.cond_false, List.tail_nil]
    apply congrArg some
    congr 1
    funext k
    cases k <;> rfl
  induction xs with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one]
    exact step_nil
  | cons b xs ih =>
    have step_cons : emptyTM.step (emptyCfg (some ()) (b :: xs)) =
        some (emptyCfg (some ()) xs) := by
      simp only [FinTM2.step, emptyCfg, emptyTM, TM2.step, TM2.stepAux, List.head?_cons,
        Option.isSome_some, id_eq, Bool.cond_true, List.tail_cons]
      apply congrArg some
      congr 1
      funext k
      cases k <;> rfl
    rw [List.length_cons, Function.iterate_succ_apply]
    change (flip bind emptyTM.step)^[xs.length + 1]
      (emptyTM.step (emptyCfg (some ()) (b :: xs))) = _
    rw [step_cons, ih]

private theorem invert_polytime :
    Nonempty (TM2ComputableInPolyTime encodeInverterInput id invert) := by
  refine ⟨{
    tm := emptyTM
    inputAlphabet := Equiv.refl (Option Bool)
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + 1
    outputsFun := fun input => ?_
  }⟩
  let xs := encodeInverterInput input
  change TM2OutputsInTime emptyTM (xs.map id) (some []) ((Polynomial.X + 1).eval xs.length)
  rw [List.map_id, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  have hinit : initList emptyTM xs = emptyCfg (some ()) xs := by
    change (⟨some (), false, _⟩ : emptyTM.Cfg) = ⟨some (), false, _⟩
    congr 1
    funext k
    cases k <;> rfl
  have hhalt : haltList emptyTM [] = emptyCfg none [] := by
    change (⟨none, false, _⟩ : emptyTM.Cfg) = ⟨none, false, _⟩
    congr 1
    funext k
    cases k <;> rfl
  refine ⟨⟨xs.length + 1, ?_⟩, le_rfl⟩
  change (flip bind emptyTM.step)^[xs.length + 1] (some (initList emptyTM xs)) =
    some (haltList emptyTM [])
  rw [hinit, hhalt]
  exact emptyTM_drain xs

private def bits : ℕ → ℕ → List Bool
  | 0, _ => []
  | n + 1, value => bits n (value / 2) ++ [value % 2 == 1]

private theorem bits_length (n value : ℕ) : (bits n value).length = n := by
  induction n generalizing value with
  | zero => rfl
  | succ n ih => simp [bits, ih]

private theorem decode_bits (n value : ℕ) (h : value < 2 ^ n) :
    decode (bits n value) = value := by
  induction n generalizing value with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at h
    subst value
    rfl
  | succ n ih =>
    have hdiv : value / 2 < 2 ^ n := by
      apply (Nat.div_lt_iff_lt_mul (by decide)).2
      simpa only [pow_succ] using h
    have hdecode := ih (value / 2) hdiv
    change (bits n (value / 2) ++ [value % 2 == 1]).foldl _ 0 = value
    rw [List.foldl_append]
    change 2 * decode (bits n (value / 2)) + (if value % 2 == 1 then 1 else 0) = value
    rw [hdecode]
    by_cases hmod : value % 2 = 1
    · simp only [hmod, beq_self_eq_true, if_true]
      omega
    · simp only [beq_iff_eq, hmod, if_false]
      omega

private def bitSample (n value : ℕ) (i : Fin n) : Bool :=
  (bits n value).get (i.cast (bits_length n value).symm)

private theorem ofFn_bitSample (n value : ℕ) :
    List.ofFn (bitSample n value) = bits n value := by
  apply List.ext_get
  · simp [bits_length]
  · intro i hi hj
    simp [bitSample]

private theorem modulus_bound : modulus < 2 ^ (2048 : ℕ) := by
  calc
    modulus < ((2 : ℕ) ^ 128) ^ 16 := by norm_num [modulus]
    _ = 2 ^ (2048 : ℕ) := by rw [← pow_mul]

private theorem modulus_pos : 0 < modulus := by norm_num [modulus]

private theorem square_of_dvd (xs : List Bool) (hdvd : modulus ∣ decode xs) :
    square xs = [] := by
  unfold square
  rw [Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hdvd _)]
  rfl

private theorem success_lower_bound (m n : ℕ) (hn : n = m + 2048) :
    1 / (2 : ℚ) ^ (2048 : ℕ) ≤ inversionProbability square invert n 0 := by
  classical
  let successful := Finset.univ.filter (fun sample : (Fin n → Bool) × (Fin 0 → Bool) =>
    square [] = square (List.ofFn sample.1))
  have fits (j : Fin (2 ^ m)) : modulus * (j : ℕ) < 2 ^ n := by
    calc
      modulus * (j : ℕ) < modulus * 2 ^ m := mul_lt_mul_of_pos_left j.isLt modulus_pos
      _ ≤ 2 ^ (2048 : ℕ) * 2 ^ m := Nat.mul_le_mul_right _ modulus_bound.le
      _ = 2 ^ n := by rw [mul_comm, ← pow_add, hn]
  let sample (j : Fin (2 ^ m)) : (Fin n → Bool) × (Fin 0 → Bool) :=
    (bitSample n (modulus * (j : ℕ)), fun _ => false)
  have decoded (j : Fin (2 ^ m)) : decode (List.ofFn (sample j).1) = modulus * (j : ℕ) := by
    change decode (List.ofFn (bitSample n (modulus * (j : ℕ)))) = _
    rw [ofFn_bitSample, decode_bits n _ (fits j)]
  have success (j : Fin (2 ^ m)) : sample j ∈ successful := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    have hdvd : modulus ∣ decode (List.ofFn (sample j).1) := ⟨j, decoded j⟩
    exact (square_of_dvd _ hdvd).symm
  let witness (j : Fin (2 ^ m)) : successful := ⟨sample j, success j⟩
  have injective : Function.Injective witness := by
    intro i j h
    have h' := congrArg (fun s : successful => decode (List.ofFn s.val.1)) h
    change decode (List.ofFn (sample i).1) = decode (List.ofFn (sample j).1) at h'
    rw [decoded, decoded] at h'
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left modulus_pos h')
  have hcard : 2 ^ m ≤ successful.card := by
    simpa using Fintype.card_le_of_injective witness injective
  change 1 / (2 : ℚ) ^ (2048 : ℕ) ≤ (successful.card : ℚ) / (2 : ℚ) ^ (n + 0)
  rw [add_zero]
  calc
    1 / (2 : ℚ) ^ (2048 : ℕ) = (2 : ℚ) ^ m / (2 : ℚ) ^ n := by
      rw [hn, pow_add, div_mul_eq_div_div, div_self (by positivity)]
    _ ≤ (successful.card : ℚ) / (2 : ℚ) ^ n :=
      div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

theorem OMA.disproof : ¬ (OMA.R_wpc_one_way_functions_R1.H2) := by
  intro h
  obtain ⟨N, _, hN⟩ := h invert 0 invert_polytime 1
  let m := max N (2 ^ (2048 : ℕ))
  have hnN : N ≤ m + 2048 := (le_max_left _ _).trans (Nat.le_add_right _ _)
  have hn : (2 : ℕ) ^ (2048 : ℕ) ≤ m + 2048 :=
    (le_max_right _ _).trans (Nat.le_add_right _ _)
  have hrecip : 1 / ((m + 2048 : ℕ) : ℚ) ≤ 1 / (2 : ℚ) ^ (2048 : ℕ) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hn)
  have hlt : inversionProbability square invert (m + 2048) 0 <
      1 / ((m + 2048 : ℕ) : ℚ) := by
    simpa only [square, decode, modulus, Polynomial.eval_zero, pow_one] using! hN _ hnN
  exact (not_lt_of_ge (hrecip.trans (success_lower_bound m _ rfl))) hlt
