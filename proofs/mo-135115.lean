import OMAStatements.S_mo_135115

open OMA.S_mo_135115

theorem OMA.solution : type_of% @OMA.S_mo_135115.main := by
  classical
  intro D S K n src dst field V groups modules b I hI
  have hadd (s : S) [DecidableEq (Fin (n s))]
      (v : (i : Fin (n s)) → V (src s i)) (i : Fin (n s)) (a c : V (src s i)) :
      b s (Function.update v i (a + c)) =
        b s (Function.update v i a) + b s (Function.update v i c) := by
    first | exact (b s).map_update_add v i a c | exact (b s).map_add v i a c
  have hsmul (s : S) [DecidableEq (Fin (n s))]
      (v : (i : Fin (n s)) → V (src s i)) (i : Fin (n s)) (k : K) (a : V (src s i)) :
      b s (Function.update v i (k • a)) = k • b s (Function.update v i a) := by
    first | exact (b s).map_update_smul v i k a | exact (b s).map_smul v i k a
  have hchange (s : S) (v : (i : Fin (n s)) → V (src s i))
      (i : Fin (n s)) (a c : V (src s i))
      (h : (I (src s i)).mkQ a = (I (src s i)).mkQ c) :
      (I (dst s)).mkQ (b s (Function.update v i a)) =
        (I (dst s)).mkQ (b s (Function.update v i c)) := by
    have hmem : a - c ∈ I (src s i) := by
      have hz : (I (src s i)).mkQ (a - c) = 0 := by rw [map_sub, h, sub_self]
      exact (Submodule.Quotient.mk_eq_zero _).mp hz
    have hz : (I (dst s)).mkQ (b s (Function.update v i (a - c))) = 0 := by
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      apply hI s _ i
      simpa using hmem
    calc
      (I (dst s)).mkQ (b s (Function.update v i a)) =
          (I (dst s)).mkQ (b s (Function.update v i ((a - c) + c))) := by
            rw [sub_add_cancel]
      _ = (I (dst s)).mkQ (b s (Function.update v i c)) := by
        rw [hadd, map_add, hz, zero_add]
  have hinv (s : S) (v w : (i : Fin (n s)) → V (src s i))
      (h : ∀ i, (I (src s i)).mkQ (v i) = (I (src s i)).mkQ (w i)) :
      (I (dst s)).mkQ (b s v) = (I (dst s)).mkQ (b s w) := by
    let z (t : Finset (Fin (n s))) (j : Fin (n s)) := if j ∈ t then w j else v j
    have hz (t : Finset (Fin (n s))) :
        (I (dst s)).mkQ (b s v) = (I (dst s)).mkQ (b s (z t)) := by
      induction t using Finset.induction_on with
      | empty =>
        have he : z ∅ = v := by funext j; simp [z]
        rw [he]
      | @insert i t hi ih =>
        have ha : Function.update (z t) i (v i) = z t := by
          funext j
          by_cases e : j = i
          · subst j
            simp [z, hi]
          · simp [Function.update_of_ne e]
        have hc : Function.update (z t) i (w i) = z (insert i t) := by
          funext j
          by_cases e : j = i
          · subst j
            simp [z]
          · simp [z, Function.update_of_ne e, e]
        have hh := hchange s (z t) i (v i) (w i) (h i)
        rw [ha, hc] at hh
        exact ih.trans hh
    have he : z Finset.univ = w := by funext j; simp [z]
    simpa only [he] using hz Finset.univ
  have hsurj (d : D) : Function.Surjective (I d).mkQ :=
    Submodule.mkQ_surjective (I d)
  let lift (d : D) (y : V d ⧸ I d) : V d := Classical.choose (hsurj d y)
  have hlift (d : D) (y : V d ⧸ I d) : (I d).mkQ (lift d y) = y :=
    Classical.choose_spec (hsurj d y)
  let qfun (s : S) (v : (i : Fin (n s)) → V (src s i) ⧸ I (src s i)) :
      V (dst s) ⧸ I (dst s) :=
    (I (dst s)).mkQ (b s (fun i => lift (src s i) (v i)))
  have hcompat (s : S) (v : (i : Fin (n s)) → V (src s i)) :
      qfun s (fun i => (I (src s i)).mkQ (v i)) = (I (dst s)).mkQ (b s v) :=
    hinv s _ v (fun i => hlift _ _)
  have hup (s : S) [DecidableEq (Fin (n s))]
      (v : (i : Fin (n s)) → V (src s i)) (i : Fin (n s)) (a : V (src s i)) :
      (fun j => (I (src s j)).mkQ (Function.update v i a j)) =
        Function.update (fun j => (I (src s j)).mkQ (v j)) i ((I (src s i)).mkQ a) := by
    funext j
    by_cases e : j = i
    · subst j
      simp
    · simp [Function.update_of_ne e]
  let q : Ops K (fun d => V d ⧸ I d) n src dst := fun s =>
    { toFun := qfun s
      map_update_add' := by
        intro inst v i x y
        change qfun s (Function.update v i (x + y)) =
          qfun s (Function.update v i x) + qfun s (Function.update v i y)
        let w := fun j => lift (src s j) (v j)
        let a := lift (src s i) x
        let c := lift (src s i) y
        have hw : (fun j => (I (src s j)).mkQ (w j)) = v := funext (fun j => hlift _ _)
        have ha : (I (src s i)).mkQ a = x := hlift _ _
        have hc : (I (src s i)).mkQ c = y := hlift _ _
        have hx := (hup s w i a).trans
          (show _ = Function.update v i x by rw [hw, ha])
        have hy := (hup s w i c).trans
          (show _ = Function.update v i y by rw [hw, hc])
        have hxy := (hup s w i (a + c)).trans
          (show _ = Function.update v i (x + y) by rw [hw, map_add, ha, hc])
        rw [← hxy, hcompat, ← hx, hcompat, ← hy, hcompat, hadd, map_add]
      map_update_smul' := by
        intro inst v i k x
        change qfun s (Function.update v i (k • x)) = k • qfun s (Function.update v i x)
        let w := fun j => lift (src s j) (v j)
        let a := lift (src s i) x
        have hw : (fun j => (I (src s j)).mkQ (w j)) = v := funext (fun j => hlift _ _)
        have ha : (I (src s i)).mkQ a = x := hlift _ _
        have hx := (hup s w i a).trans
          (show _ = Function.update v i x by rw [hw, ha])
        have hkx := (hup s w i (k • a)).trans
          (show _ = Function.update v i (k • x) by rw [hw, map_smul, ha])
        rw [← hkx, hcompat, ← hx, hcompat, hsmul, map_smul] }
  have heval (x : (d : D) → ℕ → V d) (d : D) (a : Expr n src dst K d) :
      eval q (fun j i => (I j).mkQ (x j i)) a = (I d).mkQ (eval b x a) := by
    induction a with
    | var => rfl
    | zero => simp [eval]
    | add a c ha hc => simp only [eval, ha, hc, map_add]
    | scale k a ha => simp only [eval, ha, map_smul]
    | op s f hf =>
      simp only [eval, hf]
      exact hcompat s (fun j => eval b x (f j))
  refine ⟨q, hcompat, ?_⟩
  intro d a c h y
  let x := fun d i => lift d (y d i)
  have hy : (fun d i => (I d).mkQ (x d i)) = y := by
    funext d i
    exact hlift _ _
  rw [← hy, heval, heval, h x]
