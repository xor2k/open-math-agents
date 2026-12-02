import OMAStatements.S_mo_116110
import Mathlib

namespace OMA.S_mo_116110
open SimpleGraph

theorem indep_le {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (f : V → W) (hf : ∀ a b, a ≠ b → ¬ G.Adj a b → f a ≠ f b ∧ ¬ H.Adj (f a) (f b)) (k : ℕ) :
    (strongPower G k).indepNum ≤ (strongPower H k).indepNum := by
  classical
  obtain ⟨s, hs⟩ := (strongPower G k).exists_isNIndepSet_indepNum
  have key : ∀ x y : Fin k → V, x ≠ y → ¬ (strongPower G k).Adj x y →
      (fun i => f (x i)) ≠ (fun i => f (y i)) ∧ ¬ (strongPower H k).Adj (fun i => f (x i)) (fun i => f (y i)) := by
    intro x y hxy hadj
    simp only [strongPower, not_and, not_forall, not_or] at hadj
    obtain ⟨i, hi1, hi2⟩ := hadj hxy
    obtain ⟨h1, h2⟩ := hf (x i) (y i) hi1 hi2
    refine ⟨fun h => h1 (congrFun h i), ?_⟩
    simp only [strongPower, not_and, not_forall, not_or]
    intro _
    exact ⟨i, h1, h2⟩
  have hinj : Set.InjOn (fun (x : Fin k → V) i => f (x i)) s := by
    intro x hx y hy hxy
    by_contra hne
    have := hs.isIndepSet hx hy hne
    exact (key x y hne this).1 hxy
  have : (strongPower H k).IsNIndepSet (strongPower G k).indepNum (s.image fun (x : Fin k → V) i => f (x i)) := by
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at ha hb
      obtain ⟨x, hx, rfl⟩ := ha
      obtain ⟨y, hy, rfl⟩ := hb
      have hne : x ≠ y := fun h => hab (by rw [h])
      exact (key x y hne (hs.isIndepSet hx hy hne)).2
    · rw [Finset.card_image_of_injOn hinj]; exact hs.card_eq
  have h2 := this.isIndepSet.card_le_indepNum
  rwa [this.card_eq] at h2

theorem term_le {V : Type*} [Fintype V] (G : SimpleGraph V) (n : ℕ) :
    ((strongPower G (n + 1)).indepNum : ℝ) ^ (1 / ((n + 1 : ℕ) : ℝ)) ≤ Fintype.card V := by
  classical
  obtain ⟨s, hs⟩ := (strongPower G (n + 1)).exists_isNIndepSet_indepNum
  have h1 : (strongPower G (n + 1)).indepNum ≤ Fintype.card V ^ (n + 1) := by
    rw [← hs.card_eq]
    calc s.card ≤ Fintype.card (Fin (n + 1) → V) := Finset.card_le_univ s
      _ = _ := by simp
  have h2 : ((strongPower G (n + 1)).indepNum : ℝ) ≤ (Fintype.card V : ℝ) ^ (n + 1) := by
    exact_mod_cast h1
  calc _ ≤ (((Fintype.card V : ℝ)) ^ (n + 1)) ^ (1 / ((n + 1 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) h2 (by positivity)
    _ = Fintype.card V := by
        rw [one_div]
        exact Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) (by omega)

theorem cap_le {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (f : V → W) (hf : ∀ a b, a ≠ b → ¬ G.Adj a b → f a ≠ f b ∧ ¬ H.Adj (f a) (f b)) :
    shannonCapacity G ≤ shannonCapacity H := by
  unfold shannonCapacity
  refine ciSup_mono ⟨Fintype.card W, ?_⟩ ?_
  · rintro _ ⟨n, rfl⟩
    exact term_le H n
  · intro n
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast indep_le G H f hf (n + 1)) (by positivity)

theorem solution_aux : 
    shannonCapacity (wheel ∅) = shannonCapacity (cycleGraph 5) ∧
    shannonCapacity (wheel {0}) = shannonCapacity (cycleGraph 5) ∧
    shannonCapacity (wheel {0, 1}) = shannonCapacity (cycleGraph 5) := by
  have lower : ∀ R : Finset (Fin 5), shannonCapacity (cycleGraph 5) ≤ shannonCapacity (wheel R) := by
    intro R
    refine cap_le _ _ some ?_
    intro a b hab hna
    exact ⟨fun h => hab (Option.some_injective _ h), hna⟩
  have up : ∀ (R : Finset (Fin 5)) (r : Fin 5), (∀ a b : Option (Fin 5), a ≠ b → ¬ (wheel R).Adj a b →
      (fun o : Option (Fin 5) => o.getD r) a ≠ (fun o : Option (Fin 5) => o.getD r) b ∧
        ¬ (cycleGraph 5).Adj ((fun o : Option (Fin 5) => o.getD r) a) ((fun o : Option (Fin 5) => o.getD r) b)) →
      shannonCapacity (wheel R) ≤ shannonCapacity (cycleGraph 5) := fun R r h => cap_le _ _ _ h
  refine ⟨le_antisymm (up ∅ 0 ?_) (lower _), le_antisymm (up {0} 2 ?_) (lower _), le_antisymm (up {0,1} 3 ?_) (lower _)⟩ <;>
  · rintro (_ | i) (_ | j) hne hna
    · exact absurd rfl hne
    · revert hna
      fin_cases j <;> simp [wheel, cycleGraph_adj] <;> decide
    · revert hna
      fin_cases i <;> simp [wheel, cycleGraph_adj] <;> decide
    · exact ⟨fun h => hne (by simp only [Option.getD_some] at h; rw [h]), by simpa [wheel] using hna⟩

end OMA.S_mo_116110

theorem OMA.solution : type_of% @OMA.S_mo_116110.main := OMA.S_mo_116110.solution_aux
