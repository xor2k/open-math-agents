import OMAStatements.S_mo_450443
import Mathlib

open OMA.S_mo_450443
namespace OMA_Helpers

theorem first : Pillar1SimplicialStructuresAndEquivariance := by
  unfold Pillar1SimplicialStructuresAndEquivariance
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intros
    repeat' apply And.intro
    all_goals
      funext k
      simp only [dlFace, milnorFace, dlDegen, milnorDegen, dlAct, milnorAct]
      grind [MonoidOps.mul_assoc, MonoidOps.one_mul, MonoidOps.mul_one]

variable (M : MonoidOps) (n : Nat) (f : Fin (n + 1) → M.Carrier)

theorem last : dlToMilnor M n f ⟨n, by omega⟩ = f ⟨n, by omega⟩ := by
  simp [dlToMilnor, suffixProdAux]

theorem step (k : Nat) (hk : k < n) :
    dlToMilnor M n f ⟨k, by omega⟩ =
      M.mul (f ⟨k, by omega⟩) (dlToMilnor M n f ⟨k+1, by omega⟩) := by
  unfold dlToMilnor
  dsimp only
  have e : n - k = n - (k+1) + 1 := by omega
  simp only [e, suffixProdAux, show n - (n - (k+1) + 1) = k by omega]

theorem unique (x : Fin (n + 1) → M.Carrier)
    (hl : x ⟨n, by omega⟩ = f ⟨n, by omega⟩)
    (hs : ∀ k : Nat, ∀ hk : k < n,
      x ⟨k, by omega⟩ = M.mul (f ⟨k, by omega⟩) (x ⟨k+1, by omega⟩)) :
    dlToMilnor M n f = x := by
  funext ⟨k, hk⟩
  have le := Nat.le_of_lt_succ hk
  induction le using Nat.decreasingInduction with
  | self => exact (last M n f).trans hl.symm
  | of_succ k h ih => rw [step M n f k h, hs k h, ih (by omega)]

theorem second : Pillar2GeneralNStageComparisonFormula := by
  refine ⟨?_, ?_, ?_, fun _ _ => ⟨rfl, rfl⟩⟩
  · intro A m g h
    apply unique
    · simp [milnorAct, dlAct, last]
    · intro k hk
      simp only [milnorAct, dlAct, step A m g k hk, if_neg hk.ne, A.mul_assoc]
  · intro A m i g
    apply unique
    · have h := step A (m+1) g m (by omega)
      have l := last A (m+1) g
      simp only [milnorFace, dlFace]
      grind
    · intro k hk
      have h := step A (m+1) g k (by omega)
      have h' := step A (m+1) g (k+1) (by omega)
      simp only [milnorFace, dlFace]
      grind [MonoidOps.mul_assoc]
  · intro A m i g
    apply unique
    · have l := last A m g
      simp only [milnorDegen, dlDegen]
      grind
    · intro k hk
      simp only [milnorDegen, dlDegen]
      rcases lt_trichotomy k i.val with h | h | h
      · have e := step A m g k (by omega)
        grind
      · grind [MonoidOps.one_mul]
      · have e := step A m g (k-1) (by omega)
        grind

theorem left (G : GroupOps) (m : Nat) (g : Fin (m+1) → G.toMonoid.Carrier) :
    milnorToDL G m (dlToMilnor G.toMonoid m g) = g := by
  funext ⟨k, hk⟩
  by_cases h : k < m
  · simp [milnorToDL, h, step G.toMonoid m g k h, G.toMonoid.mul_assoc,
      G.mul_right_inv, G.toMonoid.mul_one]
  · obtain rfl : k = m := by omega
    simp [milnorToDL, last]

theorem right (G : GroupOps) (m : Nat) (x : Fin (m+1) → G.toMonoid.Carrier) :
    dlToMilnor G.toMonoid m (milnorToDL G m x) = x := by
  apply unique
  · simp [milnorToDL]
  · intro k hk
    simp [milnorToDL, hk, G.toMonoid.mul_assoc, G.mul_left_inv, G.toMonoid.mul_one]

theorem third : Pillar3GroupInverseAndBaseOrbitIdentification := by
  have act : ∀ (G : GroupOps) (m : Nat) (x : Fin (m+1) → G.toMonoid.Carrier) h,
      milnorToDL G m (milnorAct G.toMonoid m x h) = dlAct G.toMonoid m (milnorToDL G m x) h := by
    intro G m x h
    rw [← left G m (dlAct _ _ _ _), second.1, right]
  refine ⟨left, right, act, ?_, ?_⟩
  · intro G m i x
    rw [← left G m (dlFace _ _ _ _), second.2.1, right]
  · intro G m x y
    constructor
    · rintro ⟨h, rfl⟩
      rw [act]
      funext k
      simp [dlBaseProj, dlAct, k.isLt.ne]
    · intro he
      let a := milnorToDL G m x
      let b := milnorToDL G m y
      let t : Fin (m+1) := ⟨m, by omega⟩
      let h := G.toMonoid.mul (G.inv (a t)) (b t)
      have e : dlAct G.toMonoid m a h = b := by
        funext k
        by_cases hk : k.val = m
        · have kt : k = t := Fin.ext hk
          rw [kt]
          simp [dlAct, h, t, ← G.toMonoid.mul_assoc, G.mul_right_inv, G.toMonoid.one_mul]
        · simp only [dlAct, if_neg hk]
          exact congrFun he ⟨k.val, by omega⟩
      refine ⟨h, ?_⟩
      have eq := congrArg (dlToMilnor G.toMonoid m) e
      simpa only [a, b, second.1, right] using eq

theorem fourth : Pillar4MonoidVsGroupDichotomy := by
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro A
    have forward (s : ∀ y : Fin 2 → A.Carrier, ∃ g, dlToMilnor A 1 g = y) :
        ∀ a, ∃ b, A.mul b a = A.one ∧ A.mul a b = A.one := by
      have l (a : A.Carrier) : ∃ b, A.mul b a = A.one := by
        obtain ⟨g, e⟩ := s (fun k => if k.val = 0 then A.one else a)
        have h : g 1 = a := congrFun e 1
        exact ⟨g 0, by rw [← h]; exact congrFun e 0⟩
      intro a
      obtain ⟨b, hb⟩ := l a
      obtain ⟨c, hc⟩ := l b
      have ca : c = a := by
        calc
          c = A.mul c (A.mul b a) := by rw [hb, A.mul_one]
          _ = a := by rw [← A.mul_assoc, hc, A.one_mul]
      exact ⟨b, hb, ca ▸ hc⟩
    have back (p : ∀ a, ∃ b, A.mul b a = A.one ∧ A.mul a b = A.one) (m : Nat) :
        Function.Bijective (dlToMilnor A m) := by
      choose inv hl hr using p
      let G : GroupOps := ⟨A, inv, hl, hr⟩
      exact ⟨Function.LeftInverse.injective (left G m),
        Function.RightInverse.surjective (right G m)⟩
    exact ⟨⟨forward, fun p => (back p 1).2⟩,
      ⟨fun p m => ⟨fun _ _ e => (back p m).1 e, (back p m).2⟩,
        fun q => forward (q 1).2⟩⟩
  · intro g j e
    have h : g 1 = j 1 := congrFun e 1
    have u : g 0 + g 1 = j 0 + j 1 := congrFun e 0
    rw [h] at u
    funext k
    fin_cases k
    · exact Nat.add_right_cancel u
    · exact h
  · refine ⟨![0, 1], ?_⟩
    intro g e
    have h : g 1 = 1 := congrFun e 1
    have u : g 0 + g 1 = 0 := congrFun e 0
    omega
  · refine ⟨![0, 0], ![1, 0], ?_, ?_⟩
    · intro e
      exact Nat.zero_ne_one (congrFun e 0)
    · funext k
      fin_cases k <;> rfl
  · refine ⟨![1, 0], ?_⟩
    intro g e
    have h : g 1 = 0 := congrFun e 1
    have u : g 0 * g 1 = 1 := congrFun e 0
    simp [h] at u

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_450443.main := by
  exact ⟨first, second, third, fourth⟩
