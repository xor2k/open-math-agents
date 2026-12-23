import OMAStatements.S_mo_486520
import Mathlib

open OMA.S_mo_486520

namespace CyclicProof

variable {d : ℕ} {M : Type} [AddCommGroup M] (S : CyclicMod d M)

lemma ia (n : ℕ) (x y : M) :
    iterAct S n (x + y) = iterAct S n x + iterAct S n y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih => exact (congrArg (iterAct S n) (S.map_add x y)).trans (ih _ _)

lemma iz (n : ℕ) : iterAct S n 0 = 0 := by
  simpa using (ia S n 0 0).symm

lemma na (n : ℕ) (x y : M) :
    normSum S n (x + y) = normSum S n x + normSum S n y := by
  induction n with
  | zero => simp [normSum]
  | succ n ih => rw [normSum, normSum, normSum, ih, ia]; abel

lemma splitSum (a b : ℕ) (x : M) :
    normSum S (a + b) x = normSum S a x + iterAct S a (normSum S b x) := by
  induction b with
  | zero => simp [normSum, iz]
  | succ b ih =>
    rw [Nat.add_succ, normSum, ih, normSum, ia, add_assoc]
    exact congrArg (fun t => normSum S a x + (iterAct S a (normSum S b x) + t))
      (Function.iterate_add_apply S.act a b x)

lemma telescope (n : ℕ) (x : M) :
    normSum S n (S.act x - x) = iterAct S n x - x := by
  induction n with
  | zero => simp [normSum, iterAct]
  | succ n ih =>
    have h := ia S n (S.act x - x) x
    rw [sub_add_cancel] at h
    rw [normSum, ih, show iterAct S (n+1) x = iterAct S n (S.act x) from rfl, h]
    abel

lemma remSum (a b : Fin d) :
    (a.val + b.val) % d =
      if a.val + b.val < d then a.val + b.val else a.val + b.val - d := by
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

lemma defect (x : M) (a b : Fin d) :
    normSum S ((a.val + b.val) % d) x + kalethaCocycle (normSum S d x) a b =
      normSum S a.val x + iterAct S a.val (normSum S b.val x) := by
  rw [← splitSum, remSum, kalethaCocycle]
  split
  · simp
  · have e := splitSum S d (a.val + b.val - d) x
    rw [show d + (a.val + b.val - d) = a.val + b.val by omega,
      show ∀ y, iterAct S d y = y from S.iter_d] at e
    rw [e, add_comm]

lemma coc (x : M) (hx : normSum S d x = 0) :
    IsCocycle1 S (fun a => normSum S a.val x) := by
  intro a b
  simpa [hx, kalethaCocycle] using defect S x a b

lemma recover (hd : 0 < d) (p : M) (f : Fin d → M)
    (h : ∀ a b : Fin d, f ⟨(a.val + b.val) % d, Nat.mod_lt _ hd⟩ +
      kalethaCocycle p a b = f a + iterAct S a.val (f b)) :
    ∃ x, normSum S d x = p ∧ ∀ a : Fin d, f a = normSum S a.val x := by
  let z : Fin d := ⟨0, hd⟩
  have hz : f z = 0 := by
    have e : f z + 0 = f z + f z := by
      simpa [z, kalethaCocycle, hd, iterAct] using h z z
    exact (add_left_cancel e).symm
  by_cases hd1 : d = 1
  · subst d
    refine ⟨p, by simp [normSum, iterAct], ?_⟩
    intro a
    rw [show a = z from Fin.ext (by simp [z])]
    exact hz
  let g : Fin d := ⟨1, by omega⟩
  have aux (a : Fin d) : f a = normSum S a.val (f g) := by
    obtain ⟨n, hn⟩ := a
    induction n with
    | zero => exact hz
    | succ n ih =>
      have hn' : n < d := by omega
      have e := h ⟨n, hn'⟩ g
      simp only [kalethaCocycle, g, Nat.mod_eq_of_lt hn, if_pos hn, add_zero] at e
      rw [ih hn'] at e
      exact e
  refine ⟨f g, ?_, aux⟩
  let a : Fin d := ⟨d - 1, by omega⟩
  have e := h a g
  rw [aux a] at e
  have ha : a.val + g.val = d := Nat.sub_add_cancel hd
  rw [kalethaCocycle, ha, show (⟨d % d, Nat.mod_lt _ hd⟩ : Fin d) = z from Fin.ext (Nat.mod_self d),
    if_neg (by omega), hz, zero_add] at e
  exact (congrArg (fun n => normSum S n (f g)) ha.symm).trans e.symm

lemma criterion (hd : 0 < d) (p : M) :
    IsCoboundary2 S (kalethaCocycle p) ↔ ∃ x, normSum S d x = p := by
  constructor
  · rintro ⟨f, hf⟩
    suffices ∃ x, normSum S d x = p ∧ ∀ a : Fin d, f a = normSum S a.val x from
      this.imp fun _ h => h.1
    apply recover S hd p f
    intro a b
    rw [hf]
    abel
  · rintro ⟨x, rfl⟩
    refine ⟨fun a => normSum S a.val x, ?_⟩
    intro a b
    apply add_left_cancel (a := normSum S ((a.val + b.val) % d) x)
    rw [defect]
    dsimp
    abel

lemma carry (p : M) (hp : S.act p = p) : IsCocycle2 S (kalethaCocycle p) := by
  intro a b c
  have fixp : iterAct S a.val p = p := Function.iterate_fixed hp _
  simp only [kalethaCocycle, remSum b c, remSum a b]
  split_ifs <;> first | omega | simp only [fixp, iz, zero_add, add_zero]

lemma uniqueGen (x y : M) (hx : normSum S d x = 0) (hy : normSum S d y = 0)
    (h : ∀ a : Fin d, normSum S a.val x = normSum S a.val y) (hd : 0 < d) :
    x = y := by
  by_cases e : d = 1
  · subst d
    simpa [normSum, iterAct] using hx.trans hy.symm
  · simpa [normSum, iterAct] using h ⟨1, by omega⟩

end CyclicProof

open CyclicProof

theorem OMA.solution : type_of% @OMA.S_mo_486520.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd A _ S p hp
    exact ⟨carry S p hp, criterion S hd p⟩
  · intro d hd A _ S p v va vi vp hc
    obtain ⟨x, hx⟩ := (criterion S (by omega) p).mp hc
    have hi (n : ℕ) : v (iterAct S n x) = v x := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [iterAct, Function.iterate_succ_apply', vi]
        exact ih
    have hn (n : ℕ) : v (normSum S n x) = (n : ℤ) * v x := by
      induction n with
      | zero => simpa [normSum] using (va 0 0).symm
      | succ n ih => rw [normSum, va, ih, hi, Nat.cast_succ, add_mul, one_mul]
    have e := hn d
    rw [hx, vp] at e
    have hdiv : (d : ℤ) ∣ 1 := ⟨v x, e⟩
    have := Int.le_of_dvd (by decide : (0 : ℤ) < 1) hdiv
    omega
  · intro d _ M A T _ _ _ S R U P p hp
    let F : M →+ T := {
      toFun := fun x => P.pair x p
      map_zero' := by simpa using (P.map_add_left 0 0 p).symm
      map_add' := fun x y => P.map_add_left x y p }
    have fe (x : M) : U.act (F x) = F (S.act x) := by
      dsimp [F]
      rw [P.equivariant, hp]
    have fi (n : ℕ) (x : M) : iterAct U n (F x) = F (iterAct S n x) := by
      induction n generalizing x with
      | zero => rfl
      | succ n ih =>
        change iterAct U n (U.act (F x)) = F (iterAct S n (S.act x))
        rw [fe, ih]
    have fn (n : ℕ) (x : M) : normSum U n (F x) = F (normSum S n x) := by
      induction n with
      | zero => simp [normSum]
      | succ n ih => rw [normSum, normSum, ih, fi, map_add]
    refine ⟨?_, ?_, ?_⟩
    · intro m hm
      apply coc U (F m)
      rw [fn, hm, map_zero]
    · intro x y a
      unfold explicitTN
      rw [P.map_add_left, na]
    · intro x
      refine ⟨F x, fun a => ?_⟩
      change normSum U a.val (F (S.act x - x)) = _
      rw [map_sub, ← fe, telescope]
  · intro d hd M _ S
    refine ⟨coc S, ?_, ?_⟩
    · intro c hc
      obtain ⟨x, hx, h⟩ := recover S hd 0 c (by
        intro a b
        simp [kalethaCocycle, hc a b])
      refine ⟨x, ⟨hx, h⟩, ?_⟩
      rintro y ⟨hy, h'⟩
      exact uniqueGen S y x hy hx (fun a => (h' a).symm.trans (h a)) hd
    · intro m hm
      constructor
      · rintro ⟨x, hx⟩
        refine ⟨x, uniqueGen S m (S.act x - x) hm ?_ ?_ hd⟩
        · rw [telescope, show iterAct S d x = x from S.iter_d x, sub_self]
        · intro a
          rw [telescope]
          exact hx a
      · rintro ⟨x, rfl⟩
        exact ⟨x, fun a => telescope S a.val x⟩
