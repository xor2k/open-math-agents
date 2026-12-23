import OMAStatements.S_mo_463542
import Mathlib

open OMA.S_mo_463542

namespace HodgeAux

variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]
  {n : ℕ} {π : Fin (n + 1) → V × V → V × V}
  {B : V × V → V × V → k × k}

lemma vanish {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (F : M → N) (ha : ∀ x y, F (x + y) = F x + F y)
    (m : ℕ) (f : Fin m → M) (h : ∀ i, F (f i) = 0) :
    F (hodgeSum m f) = 0 := by
  induction m with
  | zero =>
    have e := ha 0 0
    rw [zero_add] at e
    exact add_left_cancel (show F 0 + F 0 = F 0 + 0 by rw [← e, add_zero])
  | succ m ih =>
    rw [hodgeSum, ha, ih _ (fun i => h i.castSucc), h, zero_add]

lemma total (d : IsHodgeDecomp k n π)
    {N : Type} [AddCommGroup N] (F : V × V → N)
    (ha : ∀ x y, F (x + y) = F x + F y)
    (x : V × V) (h : ∀ p, F (π p x) = 0) : F x = 0 := by
  simpa only [d.2.2.1 x] using vanish F ha _ (fun p => π p x) h

lemma collapse (hn : 1 ≤ n) (d : IsHodgeDecomp k n π)
    (b : IsHodgePairing k n π B) (v : V)
    (h₀ : ∀ w, B (v, 0) (π (Fin.last n) w) = 0)
    (h₁ : ∀ w, B (v, 0) (π ⟨n - 1, by omega⟩ w) = 0) :
    HasConiveau π 2 v := by
  obtain ⟨bl, br, _, _, orth, nd⟩ := b
  have low (p : Fin (n+1)) (hp : p.val < 2) : π p (v, 0) = 0 := by
    apply nd
    intro w
    apply total d _ (br _) w
    intro q
    by_cases e : p.val + q.val = n
    · have hq : B (v, 0) (π q w) = 0 := by
        by_cases hz : p.val = 0
        · rw [show q = Fin.last n from Fin.ext (by simp; omega)]
          exact h₀ w
        · rw [show q = (⟨n - 1, by omega⟩ : Fin (n+1)) from Fin.ext (by dsimp; omega)]
          exact h₁ w
      have he := total d (fun x => B (π p x) (π q w) - B x (π q w))
        (by intro x y; rw [(d.1 p).1, bl, bl]; abel) (v, 0) (by
          intro r
          rw [d.2.1]
          split
          · next hr => subst r; exact sub_self _
          · next hr =>
              have hz : B 0 (π q w) = 0 := by
                simpa using bl 0 0 (π q w)
              rw [hz, orth r q _ _ (by intro h; apply hr; exact Fin.ext (by omega)), sub_zero])
      exact (sub_eq_zero.mp he).trans hq
    · exact orth p q _ _ e
  intro p hp
  rcases hp with h | h
  · exact low p h
  · have e := d.2.2.2 p.rev (v, 0)
    rw [low p.rev (by change n + 1 - (p.val + 1) < 2; omega), Fin.rev_rev] at e
    simp [cConj] at e
    exact e.symm

set_option maxHeartbeats 4000000 in
lemma decomp (hk : (2 : k) ≠ 0) : IsHodgeDecomp k 2 (@k3Proj k _) := by
  have two : (2 : Fin 3) = ⟨2, by decide⟩ := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p
    refine ⟨?_, ?_, ?_⟩ <;> intros <;> fin_cases p <;>
      ext j <;> fin_cases j <;> simp [two, -Fin.reduceFinMk, -mul_eq_zero, -mul_eq_mul_left_iff, k3Proj, mulI] <;> ring
  · intro p q z
    fin_cases p <;> fin_cases q <;> ext j <;> fin_cases j <;>
      simp [two, -Fin.reduceFinMk, -mul_eq_zero, -mul_eq_mul_left_iff, k3Proj] <;> field_simp <;> ring
  · intro z
    ext j <;> fin_cases j <;>
      simp [two, -Fin.reduceFinMk, -mul_eq_zero, -mul_eq_mul_left_iff, hodgeSum, Fin.last, Fin.castSucc, k3Proj] <;> field_simp <;> ring
  · intro p z
    fin_cases p <;> ext j <;> fin_cases j <;>
      simp [two, -Fin.reduceFinMk, -mul_eq_zero, -mul_eq_mul_left_iff, cConj, k3Proj, Fin.rev] <;> ring

set_option maxHeartbeats 2000000 in
lemma pairing (k : Type) [Field k] :
    IsHodgePairing k 2 (@k3Proj k _) (@k3Pair k _) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intros; ext <;> simp [k3Pair] <;> ring
  · intros; ext <;> simp [k3Pair] <;> ring
  · intros; constructor <;> ext <;> simp [k3Pair] <;> ring
  · intros; constructor <;> ext <;> simp [k3Pair, mulI] <;> ring
  · intro p q z w h
    fin_cases p <;> fin_cases q <;> first | exact (h (by decide)).elim | (ext <;> simp [show (2 : Fin 3) = ⟨2, by decide⟩ from rfl, -Fin.reduceFinMk, k3Pair, k3Proj] <;> ring)
  · intro z hz
    have e (i : Fin 3) : z.1 i = 0 ∧ z.2 i = 0 := by
      have h := hz ((fun j => if j = i then 1 else 0), 0)
      fin_cases i <;> simpa [k3Pair, Prod.ext_iff] using h
    exact Prod.ext (funext fun i => (e i).1) (funext fun i => (e i).2)

end HodgeAux

open HodgeAux

theorem OMA.solution : type_of% @OMA.S_mo_463542.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k V _ _ _ n hn π B d b v h₀ h₁
    have h := collapse hn d b v h₀ h₁
    exact ⟨h, fun _ p hp => h p (by omega), fun _ => h⟩
  · intro k V _ _ _ n hn π d v h
    have e := total d id (fun _ _ => rfl) (v, 0) (fun p => h p (by omega))
    exact congrArg Prod.fst e
  · intro k V _ _ _ n hn π B d b v x f h₀ hs hf
    have hx : B (v, 0) x = 0 := by simpa using hf 0 0
    have hd (ξ) : B (v, 0) (f ξ) = 0 := by
      simpa only [one_smul, b.2.1, hx, zero_add] using hf ξ 1
    refine ⟨hx, hd, collapse hn d b v h₀ ?_⟩
    intro w
    obtain ⟨ξ, e⟩ := hs w
    rw [← e]
    exact hd ξ
  · intro k _ hk
    let h : Fin 3 → k := fun i => if i = 2 then 1 else 0
    refine ⟨decomp hk, pairing k, h, ?_, ?_, ?_⟩
    · intro e
      simpa [h] using congrFun e 2
    · intro p hp
      fin_cases p
      · ext j <;> fin_cases j <;> simp [k3Proj, h]
      · exact False.elim (by revert hp; decide)
      · ext j <;> fin_cases j <;> simp [k3Proj, h]
    · intro hc
      have e := congrFun (congrArg Prod.fst (hc 1 (by decide))) 2
      exact one_ne_zero (show (1 : k) = 0 from e)
