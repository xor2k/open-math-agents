import OMAStatements.S_mo_512891
import Mathlib.LinearAlgebra.Matrix.Charpoly.FiniteField

open OMA.S_mo_512891

namespace TraceProof

private lemma total (n : ℕ) (f : Fin n → ℤ) :
    finSum n f = ∑ i, f i := by
  have aux (k : ℕ) (h : k ≤ n) :
      finSum.go n f k h = ∑ i : Fin k, f (i.castLE h) := by
    induction k with
    | zero => simp [finSum.go]
    | succ k ih =>
      rw [finSum.go, ih, Fin.sum_univ_castSucc]
      rfl
  exact aux n le_rfl

private def red {d : ℕ} (p : ℕ) (A : Fin d → Fin d → ℤ) :
    Matrix (Fin d) (Fin d) (ZMod p) := Matrix.of fun i j => (A i j : ZMod p)

private lemma power {d : ℕ} (p : ℕ) (A : Fin d → Fin d → ℤ) (n : ℕ) :
    red p (matPow A n) = red p A ^ n := by
  induction n with
  | zero =>
    ext i j
    simp [red, matPow, matId, Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ, ← ih]
    ext i j
    simp [red, matPow, matMul, total, Matrix.mul_apply]

private lemma congruence (d p : ℕ) (A : Fin d → Fin d → ℤ) (hp : IsPrimeNat p) :
    (p : ℤ) ∣ (matTrace (matPow A p) - matTrace A) := by
  let : Fact p.Prime := ⟨Nat.prime_def_lt.mpr
    ⟨hp.1, fun m lt dvd => (hp.2 m dvd).resolve_right lt.ne⟩⟩
  have tr (B : Fin d → Fin d → ℤ) :
      (matTrace B : ZMod p) = (red p B).trace := by
    simp [matTrace, total, Matrix.trace, red]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, tr, tr, power,
    ZMod.trace_pow_card, ZMod.pow_card, sub_self]

private lemma chain {a b c : Option ℕ} (h : valLe a b) (g : valLe b c) :
    valLe a c := by
  cases a <;> cases b <;> cases c <;> simp_all [valLe] <;> omega

private lemma shift {a b : Option ℕ} (x : Option ℕ) (h : valLe a b) :
    valLe (valAdd x a) (valAdd b x) := by
  cases x <;> cases a <;> cases b <;> simp_all [valAdd, valLe] <;> omega

private lemma smaller (R : ValuedCommRing) (a b : R.Carrier)
    (h : valLt (R.val a) (R.val b)) : R.val (R.add a b) = R.val a := by
  have rev (m) (ha : valLe m (R.val (R.add a b))) (hb : valLe m (R.val b)) :
      valLe m (R.val a) := by
    have t := R.val_add_ge (R.add a b) (R.neg b) m ha (by rwa [R.val_neg])
    rwa [R.add_assoc, R.add_neg, R.add_comm, R.zero_add] at t
  have f := R.val_add_ge a b
  generalize R.val a = x, R.val b = y, R.val (R.add a b) = z at *
  cases x with
  | none => simp [valLt] at h
  | some n =>
    have l := f (some n)
    have u := rev (some (n+1))
    cases y <;> cases z <;> simp_all [valLt, valLe] <;> omega

private lemma stepSum (k : ℕ) (f : Fin (k+1) → Option ℕ) :
    valFinSum (k+1) f =
      valAdd (valFinSum k (fun i => f i.castSucc)) (f (Fin.last k)) := by
  have aux (j : ℕ) (h : j ≤ k) :
      valFinSum.go (k+1) f j (by omega) =
      valFinSum.go k (fun i => f i.castSucc) j h := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [valFinSum.go, valFinSum.go, ih (by omega)]
      rfl
  unfold valFinSum
  rw [valFinSum.go, aux k le_rfl]
  rfl

variable (R : ValuedCommRing)

private lemma above (d : ℕ) (lam : Fin d → R.Carrier) (k : ℕ) (h : d < k) :
    elemSymm R d lam k = R.zero := by
  induction d generalizing k with
  | zero => cases k <;> first | omega | rfl
  | succ d ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [elemSymm, ih _ (k+1) (by omega), ih _ k (by omega), R.zero_add,
        R.mul_comm, R.zero_mul]

private lemma combine (a b : R.Carrier) (x y z : Option ℕ)
    (ha : R.val a = valAdd x y) (hb : valLe (valAdd z x) (R.val b))
    (h : valLt y z) : R.val (R.add a b) = valAdd x y := by
  cases x with
  | none =>
    have e : R.val b = none := by
      cases z <;> cases t : R.val b <;> simp_all [valLe, valAdd]
    have t := R.val_add_ge a b none (by rw [ha]; trivial) (by rw [e]; trivial)
    cases g : R.val (R.add a b) <;> simp_all [valLe, valAdd]
  | some n =>
    rw [smaller R a b, ha]
    rw [ha]
    cases y <;> cases z <;> cases g : R.val b <;> simp_all [valLt, valLe, valAdd] <;> omega

private def pref {d : ℕ} (lam : Fin d → R.Carrier) (k : ℕ) (h : k ≤ d) :=
  valFinSum k (fun i => R.val (lam (i.castLE h)))

private lemma extend {d : ℕ} (lam : Fin d → R.Carrier) (k : ℕ) (h : k+1 ≤ d) :
    pref R lam (k+1) h = valAdd (pref R lam k (by omega)) (R.val (lam ⟨k,h⟩)) :=
  stepSum k _

private lemma reflVal (x : Option ℕ) : valLe x x := by
  cases x <;> simp [valLe]

set_option maxHeartbeats 1000000 in
private lemma bounds (d : ℕ) (lam : Fin d → R.Carrier)
    (s : ∀ i j : Fin d, i.val ≤ j.val → valLe (R.val (lam i)) (R.val (lam j)))
    (k : ℕ) (hk : k ≤ d) :
    valLe (pref R lam k hk) (R.val (elemSymm R d lam k)) ∧
    ((∀ (i j : Fin d), i.val + 1 = k → j.val = k →
      valLt (R.val (lam i)) (R.val (lam j))) →
      R.val (elemSymm R d lam k) = pref R lam k hk) := by
  induction d generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    rw [elemSymm, R.val_one]
    exact ⟨Nat.le_refl _, fun _ => rfl⟩
  | succ d ih =>
    cases k with
    | zero =>
      rw [elemSymm, R.val_one]
      exact ⟨Nat.le_refl _, fun _ => rfl⟩
    | succ k =>
      let u := fun i : Fin d => lam i.castSucc
      have recu := ih u (fun i j h => s i.castSucc j.castSucc h)
      have lo := recu k (by omega)
      rw [elemSymm, extend]
      by_cases e : k = d
      · subst k
        have eq := lo.2 (fun i j _ hj => by omega)
        rw [above R d _ (d+1) (by omega), R.zero_add, R.val_mul, eq]
        have comm (a b : Option ℕ) : valAdd a b = valAdd b a := by
          cases a <;> cases b <;> simp [valAdd, Nat.add_comm]
        rw [comm]
        exact ⟨reflVal _, fun _ => rfl⟩
      · have hi := recu (k+1) (by omega)
        have hb : valLe (valAdd (R.val (lam (Fin.last d))) (pref R u k (by omega)))
            (R.val (R.mul (lam (Fin.last d)) (elemSymm R d u k))) := by
          rw [R.val_mul]
          have mono (x y z : Option ℕ) (h : valLe y z) :
              valLe (valAdd x y) (valAdd x z) := by
            cases x <;> cases y <;> cases z <;> simp_all only [valLe, valAdd] <;> omega
          exact mono _ _ _ lo.1
        rw [extend] at hi
        constructor
        · apply R.val_add_ge
          · exact hi.1
          · exact chain (shift _ (s ⟨k,hk⟩ (Fin.last d) (by simp; omega))) hb
        · intro gap
          apply combine R _ _ _ _ _ (hi.2 (fun i j a b => gap i.castSucc j.castSucc a b)) hb
          have g := gap ⟨k,hk⟩ ⟨k+1,by omega⟩ rfl rfl
          have t := s ⟨k+1,by omega⟩ (Fin.last d) (by simp; omega)
          have trans (x y z : Option ℕ) (a : valLt x y) (b : valLe y z) : valLt x z := by
            cases x <;> cases y <;> cases z <;> simp_all only [valLt, valLe] <;> omega
          exact trans _ _ _ g t

end TraceProof

open TraceProof

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem OMA.solution : type_of% @OMA.S_mo_512891.main := by
  refine ⟨congruence, ?_, ?_, ?_⟩
  · intro R d lam s
    refine ⟨fun k hk => (bounds R d lam s k hk).1, ?_⟩
    intro k hk lt gap
    apply (bounds R d lam s k lt.le).2
    intro i j hi hj
    have a : i = ⟨k-1, by omega⟩ := Fin.ext (by simp; omega)
    have b : j = ⟨k, lt⟩ := Fin.ext hj
    rw [b, a]
    exact gap
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · intro p hp q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
      funext i j
      revert i j
      rcases hp with rfl | rfl | rfl | rfl <;>
        rcases hq with rfl | rfl | rfl | rfl <;> decide +kernel
    · decide +kernel
  · decide +kernel
