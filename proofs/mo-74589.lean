import OMAStatements.S_mo_74589
import Mathlib

open OMA.S_mo_74589
open scoped BigOperators

namespace OMA.Mo74589Aux
open Polynomial

private theorem sum_eq (m : Nat) (f : Fin m → Nat) :
    finSumNat m f = ∑ i, f i := by
  induction m with
  | zero => simp [finSumNat]
  | succ m ih => rw [finSumNat, ih, Fin.sum_univ_castSucc]; rfl

private theorem prime_of (hp : IsPrimeMod p) : Nat.Prime p := by
  refine Nat.prime_def_lt.mpr ⟨hp.1, ?_⟩
  intro m hm hd
  obtain ⟨k, hk⟩ := hd
  have hp0 : 0 < p := by have := hp.1; omega
  have hm0 : 0 < m := by
    by_contra! h
    have : m = 0 := by omega
    simp [this] at hk
    omega
  have hk0 : 0 < k := by
    by_contra! h
    have : k = 0 := by omega
    simp [this] at hk
    omega
  have h := hp.2 m k (by rw [← hk, Nat.mod_self])
  have hkge : p ≤ k := by
    rcases h with h | h
    · rw [Nat.mod_eq_of_lt hm] at h
      omega
    · by_contra! hl
      rw [Nat.mod_eq_of_lt hl] at h
      omega
  by_contra hne
  have hh : 2 * p ≤ m * k := Nat.mul_le_mul (by omega) hkge
  omega

private noncomputable def poly (p : Nat) : List Nat → (ZMod p)[X]
  | [] => 0
  | c :: cs => C (c : ZMod p) + X * poly p cs

private theorem poly_eval (p : Nat) [NeZero p] (cs : List Nat) (x : Nat) :
    (poly p cs).eval (x : ZMod p) = (evalPolyMod p cs x : ZMod p) := by
  induction cs with
  | nil => simp [poly, evalPolyMod]
  | cons c cs ih =>
    simp only [poly, eval_add, eval_C, eval_mul, eval_X, ih, evalPolyMod]
    rw [← Nat.cast_mul, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff]
    simp [Nat.ModEq]

private theorem eval_lt (hp : 0 < p) (cs : List Nat) (x : Nat) :
    evalPolyMod p cs x < p := by
  cases cs <;> simp [evalPolyMod, Nat.mod_lt _ hp, hp]

private theorem eval_val (hp : 0 < p) [NeZero p] (cs : List Nat) (x : Nat) :
    ((poly p cs).eval (x : ZMod p)).val = evalPolyMod p cs x := by
  rw [poly_eval, ZMod.val_natCast_of_lt (eval_lt hp cs x)]

private theorem poly_zero [NeZero p] (cs : List Nat) (h : poly p cs = 0) :
    allZeroMod p cs := by
  induction cs with
  | nil => trivial
  | cons c cs ih =>
    refine ⟨?_, ih ?_⟩
    · have hc := congrArg (fun q : (ZMod p)[X] => q.coeff 0) h
      change ((C (c : ZMod p) + X * poly p cs).coeff 0) = (0 : (ZMod p)[X]).coeff 0 at hc
      simp at hc
      simpa [ZMod.val_natCast] using congrArg ZMod.val hc
    · ext i
      have hi := congrArg (fun q : (ZMod p)[X] => q.coeff (i+1)) h
      change (C (c : ZMod p) + X * poly p cs).coeff (i+1) = (0 : (ZMod p)[X]).coeff (i+1) at hi
      simpa [coeff_X_mul] using hi

private theorem poly_coeff (p : Nat) (cs : List Nat) (i : Nat) (hi : cs.length ≤ i) :
    (poly p cs).coeff i = 0 := by
  induction cs generalizing i with
  | nil => simp [poly]
  | cons c cs ih =>
    cases i with
    | zero => simp at hi
    | succ i =>
      simpa [poly, coeff_X_mul] using ih i (by simpa using hi)

private theorem poly_degree (h : cs.length ≤ d + 1) : (poly p cs).natDegree ≤ d :=
  natDegree_le_iff_coeff_eq_zero.mpr fun i hi => poly_coeff p cs i (by omega)

private theorem count_eq (F : Fin p → Prop) [DecidablePred F] :
    countFin p (fun r => decide (F r)) = (Finset.univ.filter F).card := by
  simp [countFin, sum_eq, Finset.sum_boole]

private theorem roots_bound [Fact (Nat.Prime p)] (q : (ZMod p)[X]) (hq : q ≠ 0) :
    (Finset.univ.filter (fun r : Fin p => q.eval (r.val : ZMod p) = 0)).card ≤ q.natDegree := by
  classical
  calc
    _ ≤ q.roots.toFinset.card := by
      apply Finset.card_le_card_of_injOn (fun r : Fin p => (r.val : ZMod p))
      · intro r hr
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr
        exact Multiset.mem_toFinset.mpr ((mem_roots hq).mpr hr)
      · intro a _ b _ hab
        apply Fin.ext
        simpa [ZMod.val_natCast_of_lt a.isLt, ZMod.val_natCast_of_lt b.isLt] using
          congrArg ZMod.val hab
    _ ≤ q.roots.card := Multiset.toFinset_card_le _
    _ ≤ q.natDegree := card_roots' q

private theorem root_part (p d : Nat) (cs : List Nat) (hp : IsPrimeMod p)
    (hlen : cs.length ≤ d + 1) (hnz : ¬ allZeroMod p cs) :
    countFin p (fun r => decide (evalPolyMod p cs r.val = 0)) ≤ d := by
  let inst : Fact (Nat.Prime p) := ⟨prime_of hp⟩
  have hp0 : 0 < p := (prime_of hp).pos
  have he (r : Fin p) : evalPolyMod p cs r.val = 0 ↔
      (poly p cs).eval (r.val : ZMod p) = 0 := by
    rw [poly_eval]
    constructor
    · intro h
      simp [h]
    · intro h
      simpa [ZMod.val_natCast_of_lt (eval_lt hp0 cs r.val)] using congrArg ZMod.val h
  simp only [count_eq, he]
  exact (roots_bound _ (fun h => hnz (poly_zero cs h))).trans (poly_degree hlen)

private theorem agreement {p d : Nat} (hp : IsPrimeMod p) (s t : List Nat)
    (hs : s.length ≤ d + 1) (ht : t.length ≤ d + 1)
    (hne : ∃ r : Fin p, evalPolyMod p s r.val ≠ evalPolyMod p t r.val) :
    (Finset.univ.filter (fun r : Fin p => evalPolyMod p s r.val =
      evalPolyMod p t r.val)).card ≤ d := by
  let inst : Fact (Nat.Prime p) := ⟨prime_of hp⟩
  have hp0 := (prime_of hp).pos
  have he (r : Fin p) : evalPolyMod p s r.val = evalPolyMod p t r.val ↔
      (poly p s - poly p t).eval (r.val : ZMod p) = 0 := by
    rw [eval_sub, sub_eq_zero]
    constructor
    · intro h
      rw [poly_eval, poly_eval, h]
    · intro h
      simpa only [eval_val hp0] using congrArg ZMod.val h
  have hnz : poly p s - poly p t ≠ 0 := by
    obtain ⟨r, hr⟩ := hne
    intro hz
    exact hr ((he r).mpr (by simp [hz]))
  simp only [he]
  exact (roots_bound _ hnz).trans
    ((natDegree_sub_le_of_le (poly_degree hs) (poly_degree ht)).trans (max_self d).le)

private theorem sc_bound (p d n : Nat) (g : CoinVec p n → Nat) (H : Nat)
    (P : SumCheckProver p n) : sumCheckCount p d n g H P ≤ p ^ n := by
  induction n generalizing H with
  | zero => simp [sumCheckCount]; split <;> decide
  | succ n ih =>
    obtain ⟨s, next⟩ := P
    rw [sumCheckCount]
    split
    · rw [sum_eq, pow_succ, Nat.mul_comm (p ^ n)]
      simpa using
        (Finset.sum_le_sum (s := Finset.univ) (g := fun _ : Fin p => p ^ n)
          (fun r _ => ih _ _ _))
    · exact Nat.zero_le _

private theorem next_claim {p : Nat} {hp : 1 < p} (n : Nat)
    (g : CoinVec p (n+1) → Nat) (t : List Nat)
    (ht : ∀ r : Fin p, evalPolyMod p t r.val = boolSum p hp n (fun r' => g (r, r'))) :
    (evalPolyMod p t 0 + evalPolyMod p t 1) % p = boolSum p hp (n+1) g := by
  rw [boolSum, ← ht ⟨0, by omega⟩, ← ht ⟨1, hp⟩]

private theorem sc_sound (p d n : Nat) (hp : IsPrimeMod p)
    (g : CoinVec p n → Nat) (H : Nat) (hg : HasIndivDeg p d hp.1 n g)
    (hbad : boolSum p hp.1 n g ≠ H % p) (P : SumCheckProver p n) :
    p * sumCheckCount p d n g H P ≤ n * d * p ^ n := by
  induction n generalizing H with
  | zero =>
    change g () % p ≠ H % p at hbad
    simp [sumCheckCount, hbad]
  | succ n ih =>
    obtain ⟨s, next⟩ := P
    rw [sumCheckCount]
    split
    next hs =>
      obtain ⟨⟨t, hlen, ht⟩, htail⟩ := hg
      let F : Fin p → Prop := fun r => evalPolyMod p s r.val = evalPolyMod p t r.val
      let inst : DecidablePred F := fun _ => inferInstanceAs (Decidable (_ = _))
      have hdiff : ∃ r, ¬ F r := by
        by_contra! h
        have h0 := h ⟨0, by have := hp.1; omega⟩
        have h1 := h ⟨1, hp.1⟩
        dsimp [F] at h0 h1
        exact hbad ((next_claim n g t ht).symm.trans (by rw [← h0, ← h1, hs.2]))
      have hcard : (Finset.univ.filter F).card ≤ d := agreement hp s t hs.1 hlen hdiff
      rw [sum_eq, Finset.mul_sum]
      calc
        _ ≤ ∑ r : Fin p, (n * d * p ^ n + if F r then p * p ^ n else 0) := by
          apply Finset.sum_le_sum
          intro r _
          by_cases hr : F r
          · rw [if_pos hr]
            exact (Nat.mul_le_mul_left p (sc_bound p d n _ _ _)).trans (Nat.le_add_left _ _)
          · rw [if_neg hr, add_zero]
            apply ih _ _ (htail r) _ (next r)
            rw [← ht r, Nat.mod_eq_of_lt (eval_lt (prime_of hp).pos s r.val)]
            exact Ne.symm hr
        _ = p * (n * d * p ^ n) + (Finset.univ.filter F).card * (p * p ^ n) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_filter]
          simp
        _ ≤ p * (n * d * p ^ n) + d * (p * p ^ n) :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ hcard) _
        _ = (n+1) * d * p ^ (n+1) := by rw [pow_succ]; ring
    next hs => simp

private theorem decode_length (p len code : Nat) : (decodePoly p len code).length = len := by
  induction len generalizing code with
  | zero => rfl
  | succ len ih => simp [decodePoly, ih]

private theorem decode_zero (p len x : Nat) : evalPolyMod p (decodePoly p len 0) x = 0 := by
  induction len with
  | zero => rfl
  | succ len ih => simp [decodePoly, evalPolyMod, ih]

private theorem encode (hp : 0 < p) (len : Nat) (cs : List Nat) (h : cs.length ≤ len) :
    ∃ m : Fin (p ^ len), ∀ x, evalPolyMod p (decodePoly p len m.val) x = evalPolyMod p cs x := by
  induction len generalizing cs with
  | zero =>
    have : cs = [] := List.length_eq_zero_iff.mp (by omega)
    subst cs
    exact ⟨⟨0, by simp⟩, fun _ => rfl⟩
  | succ len ih =>
    cases cs with
    | nil => exact ⟨⟨0, pow_pos hp _⟩, decode_zero p (len+1)⟩
    | cons c cs =>
      obtain ⟨m, hm⟩ := ih cs (by simpa using h)
      have hc := Nat.mod_lt c hp
      have hb : c % p + p * m.val < p ^ (len+1) := by
        calc
          _ < p * m.val + p := by omega
          _ = p * (m.val + 1) := by ring
          _ ≤ p * p ^ len := Nat.mul_le_mul_left p m.isLt
          _ = _ := by rw [pow_succ, Nat.mul_comm]
      refine ⟨⟨c % p + p * m.val, hb⟩, ?_⟩
      intro x
      simp only [decodePoly, Nat.add_mul_mod_self_left, Nat.mod_mod, Nat.add_mul_div_left _ _ hp,
        Nat.div_eq_of_lt hc, zero_add, evalPolyMod, hm, Nat.mod_add_mod]

private theorem sc_complete (p d n : Nat) (hp : IsPrimeMod p)
    (g : CoinVec p n → Nat) (H : Nat) (hg : HasIndivDeg p d hp.1 n g)
    (hgood : boolSum p hp.1 n g = H % p) :
    ∃ (P : SumCheckProver p n) (Q : AMProver p (p ^ (d+1)) n),
      sumCheckCount p d n g H P = p ^ n ∧
      amCount p (p ^ (d+1)) n (sumCheckAMVerifier p d n g H) Q = p ^ n := by
  classical
  induction n generalizing H with
  | zero =>
    change g () % p = H % p at hgood
    exact ⟨(), (), by simp [sumCheckCount, hgood],
      by simp [amCount, sumCheckAMVerifier, hgood]⟩
  | succ n ih =>
    obtain ⟨⟨s, hs, he⟩, htail⟩ := hg
    obtain ⟨m, hm⟩ := encode (prime_of hp).pos (d+1) s hs
    have hg' := (next_claim n g s he).trans hgood
    have hbranch (r : Fin p) :
        boolSum p hp.1 n (fun r' => g (r, r')) = evalPolyMod p s r.val % p := by
      rw [← he r, Nat.mod_eq_of_lt (eval_lt (prime_of hp).pos s r.val)]
    choose P Q hP hQ using fun r : Fin p => ih _ _ (htail r) (hbranch r)
    refine ⟨(s,P), (m,Q), ?_, ?_⟩
    · simp [sumCheckCount, hs, hg', sum_eq, hP, pow_succ, Nat.mul_comm]
    · simp [amCount, sumCheckAMVerifier, hm, hg', sum_eq, hQ, pow_succ, Nat.mul_comm]

private theorem max_upper (M : Nat) (f : Fin M → Nat) (m : Fin M) :
    f m ≤ finMaxNat M f := by
  induction M with
  | zero => exact m.elim0
  | succ M ih =>
    refine Fin.lastCases ?_ (fun i => ?_) m
    · rw [finMaxNat]
      exact le_max_right _ _
    · rw [finMaxNat]
      exact (ih (fun j => f j.castSucc) i).trans (le_max_left _ _)

private theorem max_attain (M : Nat) (hM : 0 < M) (f : Fin M → Nat) :
    ∃ m, f m = finMaxNat M f := by
  induction M with
  | zero => omega
  | succ M ih =>
    rw [finMaxNat]
    by_cases h : finMaxNat M (fun i => f i.castSucc) ≤ f (Fin.last M)
    · exact ⟨Fin.last M, (max_eq_right h).symm⟩
    · have hpos : 0 < M := by
        cases M with
        | zero => exact (h (Nat.zero_le _)).elim
        | succ => omega
      obtain ⟨m, hm⟩ := ih hpos (fun i => f i.castSucc)
      exact ⟨m.castSucc, hm.trans (max_eq_left (le_of_not_ge h)).symm⟩

private theorem game (R M k : Nat) (hM : 0 < M) (V : AMVerifier R M k) :
    (∀ P : AMProver R M k, amCount R M k V P ≤ amOptCount R M k V) ∧
    (∃ P : AMProver R M k, amCount R M k V P = amOptCount R M k V) := by
  classical
  induction k with
  | zero => exact ⟨fun _ => le_rfl, ⟨(), rfl⟩⟩
  | succ k ih =>
    let f : Fin M → Nat := fun m => finSumNat R (fun r => amOptCount R M k (V m r))
    change _ ∧ ∃ P, amCount R M (k+1) V P = finMaxNat M f
    constructor
    · rintro ⟨m, next⟩
      change finSumNat R _ ≤ finMaxNat M f
      refine le_trans ?_ (max_upper M f m)
      unfold f
      simp only [sum_eq]
      exact Finset.sum_le_sum (fun r _ => (ih (V m r)).1 (next r))
    · obtain ⟨m, hm⟩ := max_attain M hM f
      choose next hn using fun r : Fin R => (ih (V m r)).2
      refine ⟨(m,next), ?_⟩
      change finSumNat R _ = finMaxNat M f
      rw [← hm]
      simp only [f, sum_eq, hn]

private def asSC (p d : Nat) : (n : Nat) → AMProver p (p ^ (d+1)) n → SumCheckProver p n
  | 0, _ => ()
  | n+1, (m, next) => (decodePoly p (d+1) m.val, fun r => asSC p d n (next r))

private theorem reject_count (R M n : Nat) (P : AMProver R M n) :
    amCount R M n (amReject R M n) P = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨m, next⟩ := P
    simp [amCount, amReject, sum_eq, ih]

private theorem am_sim (p d n : Nat) (g : CoinVec p n → Nat) (H : Nat)
    (Q : AMProver p (p ^ (d+1)) n) :
    amCount p (p ^ (d+1)) n (sumCheckAMVerifier p d n g H) Q =
      sumCheckCount p d n g H (asSC p d n Q) := by
  induction n generalizing H with
  | zero =>
    by_cases h : g () % p = H % p <;> simp [amCount, sumCheckAMVerifier, sumCheckCount, h]
  | succ n ih =>
    obtain ⟨m, next⟩ := Q
    by_cases h : (evalPolyMod p (decodePoly p (d+1) m.val) 0 +
        evalPolyMod p (decodePoly p (d+1) m.val) 1) % p = H % p
    · simp [amCount, sumCheckAMVerifier, sumCheckCount, asSC, h, decode_length, ih]
    · simp [amCount, sumCheckAMVerifier, sumCheckCount, asSC, h, reject_count, sum_eq]

private theorem am_part (p d n : Nat) (hp : IsPrimeMod p) (g : CoinVec p n → Nat)
    (H : Nat) (hg : HasIndivDeg p d hp.1 n g) :
    (boolSum p hp.1 n g = H % p →
      amOptCount p (p ^ (d+1)) n (sumCheckAMVerifier p d n g H) = p ^ n) ∧
    (boolSum p hp.1 n g ≠ H % p →
      p * amOptCount p (p ^ (d+1)) n (sumCheckAMVerifier p d n g H) ≤ n * d * p ^ n) := by
  have hgame := game p (p ^ (d+1)) n (pow_pos (prime_of hp).pos _) (sumCheckAMVerifier p d n g H)
  obtain ⟨Q, hQ⟩ := hgame.2
  rw [am_sim] at hQ
  constructor
  · intro h
    obtain ⟨_, Q', _, hQ'⟩ := sc_complete p d n hp g H hg h
    exact le_antisymm (hQ ▸ sc_bound p d n g H (asSC p d n Q)) (hQ' ▸ hgame.1 Q')
  · intro h
    rw [← hQ]
    exact sc_sound p d n hp g H hg h (asSC p d n Q)

private def bit (b : Bool) : Int := if b then 1 else 0

private theorem bit_env (ρ : Nat → Bool) (v : Nat) (b : Bool) :
    envSet (fun u => bit (ρ u)) v (bit b) = fun u => bit (envSet ρ v b u) := by
  funext u
  by_cases h : u = v <;> simp [envSet, h]

private theorem qbf (φ : QBF) (ρ : Nat → Bool) :
    arithQBF φ (fun v => bit (ρ v)) = bit (evalQBF φ ρ) := by
  induction φ generalizing ρ with
  | var => rfl
  | not φ ih =>
    simp only [arithQBF, evalQBF, ih]
    cases evalQBF φ ρ <;> decide
  | and φ ψ ihφ ihψ =>
    simp only [arithQBF, evalQBF, ihφ, ihψ]
    cases evalQBF φ ρ <;> cases evalQBF ψ ρ <;> decide
  | or φ ψ ihφ ihψ =>
    simp only [arithQBF, evalQBF, ihφ, ihψ]
    cases evalQBF φ ρ <;> cases evalQBF ψ ρ <;> decide
  | all v φ ih =>
    simp only [arithQBF, evalQBF]
    change arithQBF φ (envSet _ v (bit false)) * arithQBF φ (envSet _ v (bit true)) = _
    rw [bit_env, bit_env, ih, ih]
    cases evalQBF φ (envSet ρ v false) <;> cases evalQBF φ (envSet ρ v true) <;> decide
  | ex v φ ih =>
    simp only [arithQBF, evalQBF]
    change 1 - (1 - arithQBF φ (envSet _ v (bit false))) *
      (1 - arithQBF φ (envSet _ v (bit true))) = _
    rw [bit_env, bit_env, ih, ih]
    cases evalQBF φ (envSet ρ v false) <;> cases evalQBF φ (envSet ρ v true) <;> decide

end OMA.Mo74589Aux

open OMA.Mo74589Aux in
theorem OMA.solution : type_of% @OMA.S_mo_74589.main := by
  refine ⟨root_part, ?_, ⟨qbf, ?_⟩, ⟨game, am_part⟩⟩
  · intro p d n hp g H hg
    refine ⟨?_, fun h P => sc_sound p d n hp g H hg h P⟩
    intro h
    obtain ⟨P, _, hP, _⟩ := sc_complete p d n hp g H hg h
    exact ⟨P, hP⟩
  · intro f
    refine ⟨by simp [shamirLin], by simp [shamirLin], f 0, f 1 - f 0, ?_⟩
    intro x
    unfold shamirLin
    ring
