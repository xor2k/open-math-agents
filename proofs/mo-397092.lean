import OMAStatements.S_mo_397092
import Mathlib

namespace OMA.S_mo_397092.Sol

private lemma map_term {L : Signature} {n : ℕ} {A B : Alg L} (f : AlgHom A B)
    (env : Fin n → A.carrier) :
    ∀ t : Term L n, f.toFun (evalTerm A env t) =
      evalTerm B (fun i => f.toFun (env i)) t
  | .var _ => rfl
  | .app op args => by
    simp only [evalTerm, f.map_op]
    congr 1
    funext i
    exact map_term f env (args i)

private def projection {L : Signature} {I : Type} (F : I → Alg L) (i : I) :
    AlgHom (AlgProd I F) (F i) :=
  ⟨fun x => x i, fun _ _ => rfl⟩

private lemma variety_hsp (L : Signature) (E : Type) (eqs : E → Equation L) :
    IsHSPClosed (Variety L E eqs) := by
  refine ⟨?_, ?_, ?_⟩
  · intro A B hA ⟨f, hf⟩ e env
    obtain ⟨pre, hpre⟩ := Classical.axiomOfChoice (fun i => hf (env i))
    have h := congrArg f.toFun (hA e pre)
    simp only [map_term, funext hpre] at h
    exact h
  · intro A B hB ⟨f, hf⟩ e env
    apply hf
    simpa only [map_term] using hB e (fun i => f.toFun (env i))
  · intro I F hF e env
    funext i
    change (projection F i).toFun (evalTerm _ env _) =
      (projection F i).toFun (evalTerm _ env _)
    simpa only [map_term, projection] using hF i e (fun j => env j i)

private lemma map_env {α β : Type} {k : ℕ} (f : α → β) (xs : Fin k → α) (y : α) :
    (fun j => f (extendEnv xs y j)) = extendEnv (fun i => f (xs i)) (f y) := by
  funext j
  unfold extendEnv
  split_ifs <;> rfl

private lemma map_spec {L : Signature} {k : ℕ} {S : ImplicitOpSpec L k}
    {A B : Alg L} (f : AlgHom A B) {xs : Fin k → A.carrier} {y : A.carrier}
    (h : SatisfiesSpec S A xs y) :
    SatisfiesSpec S B (fun i => f.toFun (xs i)) (f.toFun y) := by
  intro i
  simpa only [map_term, map_env] using congrArg f.toFun (h i)

private lemma expansion_unique {L : Signature} {k : ℕ} {V : Alg L → Prop}
    {S : ImplicitOpSpec L k} (hfun : IsFunctionalOn V S)
    (A B : Alg (ExpandSig L k)) (hA : ExpandedVariety V S A)
    (hB : ExpandedVariety V S B) (hred : reduct A = reduct B) : A = B := by
  cases A with
  | mk a ea =>
    cases B with
    | mk b eb =>
      have hc : a = b := congrArg (fun C : Alg L => C.carrier) hred
      subst b
      have he : (fun op : L.Op => ea (some op)) = (fun op : L.Op => eb (some op)) := by
        injection hred with _ he
      congr 1
      funext op
      cases op with
      | some op => exact congrFun he op
      | none =>
        funext xs
        let f : AlgHom (reduct ⟨a, eb⟩) (reduct ⟨a, ea⟩) :=
          ⟨id, fun op v => (congrFun (congrFun he op) v).symm⟩
        exact hfun _ hA.1 xs _ _ (hA.2 xs) (map_spec f (hB.2 xs))

private lemma near_h {L : Signature} {E : Type} {eqs : E → Equation L}
    {k : ℕ} (S : ImplicitOpSpec L k) :
    ClosedH (NearSubvariety (Variety L E eqs) S) := by
  intro A B hA ⟨f, hf⟩
  refine ⟨(variety_hsp L E eqs).1 A B hA.1 ⟨f, hf⟩, fun xs => ?_⟩
  obtain ⟨pre, hpre⟩ := Classical.axiomOfChoice (fun i => hf (xs i))
  obtain ⟨y, hy⟩ := hA.2 pre
  exact ⟨f.toFun y, funext hpre ▸ map_spec f hy⟩

private lemma near_p {L : Signature} {E : Type} {eqs : E → Equation L}
    {k : ℕ} (S : ImplicitOpSpec L k) :
    ClosedP (NearSubvariety (Variety L E eqs) S) := by
  intro I F hF
  refine ⟨(variety_hsp L E eqs).2.2 I F (fun i => (hF i).1), fun xs => ?_⟩
  obtain ⟨y, hy⟩ := Classical.axiomOfChoice (fun i => (hF i).2 (fun j => xs j i))
  refine ⟨y, fun e => funext fun i => ?_⟩
  change (projection F i).toFun (evalTerm _ _ _) = (projection F i).toFun (evalTerm _ _ _)
  rw [map_term, map_term]
  erw [map_env (projection F i).toFun xs y]
  exact hy i e

private abbrev bin {L : Signature} (A : Alg L) (op : L.Op) (a b : A.carrier) :=
  A.eval op (fun i => if i.val = 0 then a else b)
private abbrev nul {L : Signature} (A : Alg L) (op : L.Op) (h : L.arity op = 0) :=
  A.eval op (fun i => Fin.elim0 (h ▸ i))

private lemma eval_bin {L : Signature} {n : ℕ} (A : Alg L) (env : Fin n → A.carrier)
    (op : L.Op) (h : L.arity op = 2) (s t : Term L n) :
    evalTerm A env (binTerm op h s t) = bin A op (evalTerm A env s) (evalTerm A env t) := by
  simp only [binTerm, evalTerm, bin]
  congr 1
  funext i
  split_ifs <;> rfl

private lemma eval_nul {L : Signature} {n : ℕ} (A : Alg L) (env : Fin n → A.carrier)
    (op : L.Op) (h : L.arity op = 0) :
    evalTerm A env (nullTerm op h) = nul A op h := by
  simp only [nullTerm, evalTerm, nul]
  congr 1
  funext i
  exact Fin.elim0 (h ▸ i)

private lemma eval_var {L : Signature} {n : ℕ} (A : Alg L)
    (env : Fin n → A.carrier) (i : Fin n) : evalTerm A env (.var i) = env i := by
  rw [evalTerm]


private abbrev addAlg (α : Type) [AddMonoid α] : Alg monoidSig where
  carrier := α
  eval
    | .mul, v => v (0 : Fin 2) + v (1 : Fin 2)
    | .one, _ => 0

private lemma monoid_part :
    IsFunctionalOn monoidVariety groupSpec ∧
      ¬ ClosedS (NearSubvariety monoidVariety groupSpec) := by
  constructor
  · intro A hA xs y z hy hz
    let m := bin A .mul
    let e := nul A .one rfl
    have assoc (a b c : A.carrier) : m (m a b) c = m a (m b c) := by
      have h := hA (0 : Fin 3) (fun i => if i.val = 0 then a else if i.val = 1 then b else c)
      dsimp only [monoidEqs] at h
      repeat' first | erw [eval_bin] at h | erw [eval_var] at h
      exact h
    have left (a : A.carrier) : m e a = a := by
      have h := hA (1 : Fin 3) (fun _ => a)
      dsimp only [monoidEqs] at h
      erw [eval_bin, eval_nul, eval_var] at h
      exact h
    have right (a : A.carrier) : m a e = a := by
      have h := hA (2 : Fin 3) (fun _ => a)
      dsimp only [monoidEqs] at h
      erw [eval_bin, eval_var, eval_nul] at h
      exact h
    have hy' : m y (xs 0) = e := by
      have h := hy (1 : Fin 2)
      dsimp only [groupSpec] at h
      erw [eval_bin, eval_nul, eval_var, eval_var] at h
      exact h
    have hz' : m (xs 0) z = e := by
      have h := hz (0 : Fin 2)
      dsimp only [groupSpec] at h
      erw [eval_bin, eval_nul, eval_var, eval_var] at h
      exact h
    calc
      y = m y e := (right y).symm
      _ = m y (m (xs 0) z) := congrArg (m y) hz'.symm
      _ = m (m y (xs 0)) z := (assoc y (xs 0) z).symm
      _ = m e z := congrArg (fun t => m t z) hy'
      _ = z := left z
  · intro hS
    have hInt : NearSubvariety monoidVariety groupSpec (addAlg ℤ) := by
      refine ⟨fun i env => ?_, fun xs => ?_⟩
      · fin_cases i <;> dsimp [monoidEqs, evalTerm, binTerm, nullTerm, addAlg] <;> omega
      · refine ⟨-(xs 0), fun i => ?_⟩
        change Fin 2 at i
        fin_cases i <;>
          dsimp [groupSpec, evalTerm, binTerm, nullTerm, extendEnv, addAlg] <;> omega
    have hSub : IsSubAlg (addAlg ℕ) (addAlg ℤ) := by
      refine ⟨⟨fun n => (n : ℤ), fun op v => ?_⟩, fun _ _ h => Int.ofNat.inj h⟩
      cases op
      · exact Nat.cast_add _ _
      · rfl
    obtain ⟨y, hy⟩ := (hS _ _ hInt hSub).2 (fun _ => 1)
    have h := hy (0 : Fin 2)
    exact Nat.succ_ne_zero y ((Nat.add_comm y 1).trans h)

private abbrev ringAlg (α : Type) [CommRing α] : Alg commRingSig where
  carrier := α
  eval
    | .add, v => v (0 : Fin 2) + v (1 : Fin 2)
    | .zero, _ => 0
    | .neg, v => -v (0 : Fin 1)
    | .mul, v => v (0 : Fin 2) * v (1 : Fin 2)
    | .one, _ => 1

private lemma vnr_part :
    IsFunctionalOn commRingVariety vnrSpec ∧
      ¬ ClosedS (NearSubvariety commRingVariety vnrSpec) := by
  constructor
  · intro A hA xs y z hy hz
    let m := bin A .mul
    let x := xs 0
    have assoc (a b c : A.carrier) : m (m a b) c = m a (m b c) := by
      have h := hA (4 : Fin 8) (fun i => if i.val = 0 then a else if i.val = 1 then b else c)
      dsimp only [commRingEqs] at h
      repeat' first | erw [eval_bin] at h | erw [eval_var] at h
      exact h
    have comm (a b : A.carrier) : m a b = m b a := by
      have h := hA (5 : Fin 8) (fun i => if i.val = 0 then a else b)
      dsimp only [commRingEqs] at h
      repeat' first | erw [eval_bin] at h | erw [eval_var] at h
      exact h
    have laws (a : A.carrier) (ha : SatisfiesSpec vnrSpec A xs a) :
        m (m x x) a = x ∧ m (m a a) x = a := by
      constructor
      · have h := ha (0 : Fin 2)
        dsimp only [vnrSpec] at h
        repeat' first | erw [eval_bin] at h | erw [eval_var] at h
        exact h
      · have h := ha (1 : Fin 2)
        dsimp only [vnrSpec] at h
        repeat' first | erw [eval_bin] at h | erw [eval_var] at h
        exact h
    have key (a b : A.carrier) (ha : SatisfiesSpec vnrSpec A xs a)
        (hb : SatisfiesSpec vnrSpec A xs b) : a = m x (m a b) := by
      calc
        a = m (m a a) x := (laws a ha).2.symm
        _ = m (m a a) (m (m x x) b) := congrArg (m (m a a)) (laws b hb).1.symm
        _ = m (m (m x x) a) (m a b) := by
          rw [← assoc (m a a) (m x x) b, comm (m a a) (m x x)]
          simp only [assoc]
        _ = m x (m a b) := congrArg (fun t => m t (m a b)) (laws a ha).1
    calc
      y = m x (m y z) := key y z hy hz
      _ = m x (m z y) := congrArg (m x) (comm y z)
      _ = z := (key z y hz hy).symm
  · intro hS
    have hRat : NearSubvariety commRingVariety vnrSpec (ringAlg ℚ) := by
      refine ⟨fun i env => ?_, fun xs => ?_⟩
      · fin_cases i
        · exact add_assoc _ _ _
        · exact add_comm _ _
        · exact zero_add _
        · exact neg_add_cancel _
        · exact mul_assoc _ _ _
        · exact mul_comm _ _
        · exact one_mul _
        · exact mul_add _ _ _
      · let x : ℚ := xs 0
        refine ⟨x⁻¹, fun i => ?_⟩
        change Fin 2 at i
        fin_cases i
        · change x * x * x⁻¹ = x
          by_cases hx : x = 0
          · simp [hx]
          · rw [mul_assoc, mul_inv_cancel₀ hx, mul_one]
        · change x⁻¹ * x⁻¹ * x = x⁻¹
          by_cases hx : x = 0
          · simp [hx]
          · rw [mul_assoc, inv_mul_cancel₀ hx, mul_one]
    have hSub : IsSubAlg (ringAlg ℤ) (ringAlg ℚ) := by
      refine ⟨⟨fun z => (z : ℚ), fun op v => ?_⟩, Int.cast_injective⟩
      cases op <;> simp [ringAlg]
    obtain ⟨y, hy⟩ := (hS _ _ hRat hSub).2 (fun _ => 2)
    have h := hy (0 : Fin 2)
    change (2 : ℤ) * 2 * y = 2 at h
    omega

private abbrev Square := Bool × Bool
private abbrev Chain := {p : Square // p.1 ≤ p.2}

private abbrev squareAlg : Alg bdlSig where
  carrier := Square
  eval
    | .meet, v => v (0 : Fin 2) ⊓ v (1 : Fin 2)
    | .join, v => v (0 : Fin 2) ⊔ v (1 : Fin 2)
    | .bot, _ => ⊥
    | .top, _ => ⊤

private lemma chain_closed (op : BdlOp) (v : Fin (bdlSig.arity op) → Chain) :
    let p := squareAlg.eval op (fun i => (v i).val)
    p.1 ≤ p.2 := by
  cases op
  · exact inf_le_inf (v (0 : Fin 2)).property (v (1 : Fin 2)).property
  · exact sup_le_sup (v (0 : Fin 2)).property (v (1 : Fin 2)).property
  · exact le_rfl
  · exact le_rfl

private abbrev chainAlg : Alg bdlSig where
  carrier := Chain
  eval op v := ⟨squareAlg.eval op (fun i => (v i).val), chain_closed op v⟩

private lemma bdl_part :
    IsFunctionalOn bdlVariety boolSpec ∧
      ¬ ClosedS (NearSubvariety bdlVariety boolSpec) := by
  constructor
  · intro A hA xs y z hy hz
    let m := bin A .meet
    let j := bin A .join
    let b := nul A .bot rfl
    let t := nul A .top rfl
    let x := xs 0
    have meet_comm (u v : A.carrier) : m u v = m v u := by
      have h := hA (1 : Fin 11) (fun i => if i.val = 0 then u else v)
      dsimp only [bdlEqs] at h
      repeat' first | erw [eval_bin] at h | erw [eval_var] at h
      exact h
    have join_comm (u v : A.carrier) : j u v = j v u := by
      have h := hA (4 : Fin 11) (fun i => if i.val = 0 then u else v)
      dsimp only [bdlEqs] at h
      repeat' first | erw [eval_bin] at h | erw [eval_var] at h
      exact h
    have distrib (u v w : A.carrier) : m u (j v w) = j (m u v) (m u w) := by
      have h := hA (8 : Fin 11) (fun i => if i.val = 0 then u else if i.val = 1 then v else w)
      dsimp only [bdlEqs] at h
      repeat' first | erw [eval_bin] at h | erw [eval_var] at h
      exact h
    have meet_top (u : A.carrier) : m u t = u := by
      have h := hA (9 : Fin 11) (fun _ => u)
      dsimp only [bdlEqs] at h
      erw [eval_bin, eval_var, eval_nul] at h
      exact h
    have join_bot (u : A.carrier) : j u b = u := by
      have h := hA (10 : Fin 11) (fun _ => u)
      dsimp only [bdlEqs] at h
      erw [eval_bin, eval_var, eval_nul] at h
      exact h
    have laws (u : A.carrier) (hu : SatisfiesSpec boolSpec A xs u) :
        m x u = b ∧ j x u = t := by
      constructor
      · have h := hu (0 : Fin 2)
        dsimp only [boolSpec] at h
        erw [eval_bin, eval_nul, eval_var, eval_var] at h
        exact h
      · have h := hu (1 : Fin 2)
        dsimp only [boolSpec] at h
        erw [eval_bin, eval_nul, eval_var, eval_var] at h
        exact h
    have key (u v : A.carrier) (hu : SatisfiesSpec boolSpec A xs u)
        (hv : SatisfiesSpec boolSpec A xs v) : u = m u v := by
      calc
        u = m u t := (meet_top u).symm
        _ = m u (j x v) := congrArg (m u) (laws v hv).2.symm
        _ = j (m u x) (m u v) := distrib u x v
        _ = j b (m u v) := congrArg (fun q => j q (m u v))
          ((meet_comm u x).trans (laws u hu).1)
        _ = j (m u v) b := join_comm _ _
        _ = m u v := join_bot _
    exact (key y z hy hz).trans ((meet_comm y z).trans (key z y hz hy).symm)
  · intro hS
    have hSquare : NearSubvariety bdlVariety boolSpec squareAlg := by
      refine ⟨fun i env => ?_, fun xs => ?_⟩
      · fin_cases i
        · exact inf_assoc _ _ _
        · exact inf_comm _ _
        · exact inf_idem _
        · exact sup_assoc _ _ _
        · exact sup_comm _ _
        · exact sup_idem _
        · exact inf_sup_self
        · exact sup_inf_self
        · exact inf_sup_left _ _ _
        · exact inf_top_eq _
        · exact sup_bot_eq _
      · refine ⟨(xs 0)ᶜ, fun i => ?_⟩
        change Fin 2 at i
        fin_cases i
        · exact inf_compl_eq_bot
        · exact sup_compl_eq_top
    have hSub : IsSubAlg chainAlg squareAlg :=
      ⟨⟨Subtype.val, fun _ _ => rfl⟩, Subtype.val_injective⟩
    let mid : Chain := ⟨(false, true), by decide⟩
    obtain ⟨y, hy⟩ := (hS _ _ hSquare hSub).2 (fun _ => mid)
    have hm := hy (0 : Fin 2)
    have hj := hy (1 : Fin 2)
    have h₂ : y.val.2 = false := by
      have h := congrArg (fun p : Chain => p.val.2) hm
      change (⊤ : Bool) ⊓ y.val.2 = ⊥ at h
      exact (top_inf_eq _).symm.trans h
    have h₁ : y.val.1 = true := by
      have h := congrArg (fun p : Chain => p.val.1) hj
      change (⊥ : Bool) ⊔ y.val.1 = ⊤ at h
      exact (bot_sup_eq _).symm.trans h
    have h := y.property
    rw [h₁, h₂] at h
    exact (by decide : ¬ true ≤ false) h

end OMA.S_mo_397092.Sol

open OMA.S_mo_397092 in
theorem OMA.solution : type_of% @OMA.S_mo_397092.main := by
  refine ⟨Sol.variety_hsp, ?_, Sol.monoid_part, Sol.vnr_part, Sol.bdl_part⟩
  intro L E eqs k S hfun
  have hh : ClosedH (NearSubvariety (Variety L E eqs) S) := Sol.near_h S
  have hp : ClosedP (NearSubvariety (Variety L E eqs) S) := Sol.near_p S
  refine ⟨?_, Sol.expansion_unique hfun, hh, hp, ?_⟩
  · intro A B hA hB f xs
    exact hfun (reduct B) hB.1 _ _ _ (Sol.map_spec f (hA.2 xs)) (hB.2 _)
  · exact ⟨fun h => h.2.1, fun hs => ⟨hh, hs, hp⟩⟩
