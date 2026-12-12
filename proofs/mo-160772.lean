import OMAStatements.S_mo_160772
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

namespace OMA.S_mo_160772

private lemma twice_zero (a : ZMod 2) : a + a = 0 := by
  calc
    a + a = -a + a := congrArg (· + a) (ZMod.neg_eq_self_mod_two a).symm
    _ = 0 := neg_add_cancel a

private lemma add_swap_iff (a b c : ZMod 2) : a + b = c ↔ a + c = b := by
  constructor <;> intro h <;> rw [← h, ← add_assoc, twice_zero, zero_add]

private lemma face_comp {k : ℕ} (a b : Fin (k + 2)) (hab : a ≤ b) :
    b.succ.succAbove ∘ a.succAbove = a.castSucc.succAbove ∘ b.succAbove := by
  funext j
  apply Fin.ext
  simp only [Function.comp_apply, Fin.succAbove]
  split_ifs <;>
    simp only [Fin.lt_def, Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_succ] at * <;>
    omega

private lemma coboundary_sq (X : Type) (k : ℕ) (c : (Fin (k + 1) → X) → ZMod 2) :
    coboundary (coboundary c) = 0 := by
  funext σ
  let f : Fin (k + 3) × Fin (k + 2) → ZMod 2 :=
    fun p => c (σ ∘ (p.1.succAbove ∘ p.2.succAbove))
  change (∑ i, ∑ j, f (i, j)) = 0
  rw [← Fintype.sum_prod_type]
  let P : Fin (k + 3) × Fin (k + 2) → Prop := fun p => p.1.val ≤ p.2.val
  have : DecidablePred P := fun _ => inferInstanceAs (Decidable (_ ≤ _))
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (Fin (k + 3) × Fin (k + 2))) P f
  rw [← hsplit]
  have hpair : ∑ p ∈ Finset.univ.filter P, f p =
      ∑ p ∈ Finset.univ.filter (fun p => ¬ P p), f p := by
    refine Finset.sum_bij (fun p hp => (p.2.succ, ⟨p.1.val, ?_⟩)) ?_ ?_ ?_ ?_
    · have h : p.1.val ≤ p.2.val := (Finset.mem_filter.mp hp).2
      have hb := p.2.isLt
      omega
    · intro p hp
      have h : p.1.val ≤ p.2.val := (Finset.mem_filter.mp hp).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, Fin.val_succ]
      omega
    · intro p hp q hq h
      apply Prod.ext
      · apply Fin.ext
        exact congrArg (fun x : Fin (k + 3) × Fin (k + 2) => x.2.val) h
      · apply Fin.ext
        have hval := congrArg (fun x : Fin (k + 3) × Fin (k + 2) => x.1.val) h
        simp only [Fin.val_succ] at hval
        omega
    · intro q hq
      have h : ¬ q.1.val ≤ q.2.val := (Finset.mem_filter.mp hq).2
      have hb := q.1.isLt
      refine ⟨(q.2.castSucc, ⟨q.1.val - 1, by omega⟩), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, Fin.val_castSucc]
        omega
      · apply Prod.ext
        · apply Fin.ext
          change q.1.val - 1 + 1 = q.1.val
          omega
        · apply Fin.ext
          rfl
    · intro p hp
      have h : p.1.val ≤ p.2.val := (Finset.mem_filter.mp hp).2
      let a : Fin (k + 2) := ⟨p.1.val, lt_of_le_of_lt h p.2.isLt⟩
      have ha : a.castSucc = p.1 := Fin.ext rfl
      simpa only [ha] using congrArg (fun t => c (σ ∘ t))
        (face_comp a p.2 (Fin.le_iff_val_le_val.mpr h)).symm
  rw [hpair]
  exact twice_zero _

private lemma coboundary_pullback {P X : Type} {k : ℕ} (π : P → X)
    (c : (Fin (k + 1) → X) → ZMod 2) :
    coboundary (pullback π c) = pullback π (coboundary c) := rfl

private lemma coboundary_add {X : Type} {k : ℕ} (a b : (Fin (k + 1) → X) → ZMod 2) :
    coboundary (a + b) = coboundary a + coboundary b := by
  funext σ
  simp only [coboundary, Pi.add_apply, Finset.sum_add_distrib]

private lemma coboundary_sub {X : Type} {k : ℕ} (a b : (Fin (k + 1) → X) → ZMod 2) :
    coboundary (a - b) = coboundary a - coboundary b := by
  funext σ
  simp only [coboundary, Pi.sub_apply, Finset.sum_sub_distrib]

private lemma coboundary_cone (E : Type) (n : ℕ) (x₀ : E)
    (w : (Fin (n + 2) → E) → ZMod 2)
    (hw : coboundary w = 0) : coboundary (canonTriv x₀ w) = w := by
  funext σ
  have h : coboundary w (Fin.cons x₀ σ) = 0 := congrFun hw _
  change (∑ i : Fin (n + 3), w (Fin.cons x₀ σ ∘ i.succAbove)) = 0 at h
  rw [Fin.sum_univ_succ] at h
  simp only [Fin.cons_comp_succ_succAbove, Fin.succAbove_zero, Fin.cons_comp_succ] at h
  change w σ + coboundary (canonTriv x₀ w) σ = 0 at h
  simpa only [add_zero] using (add_swap_iff _ _ _).mp h |>.symm

private lemma bar_cocycle {G G' : Type} [Group G] [Group G']
    (ι : ZMod 2 → G') (s : G → G') (w : G → G → ZMod 2)
    (hadd : ∀ a b, ι (a + b) = ι a * ι b)
    (hcent : ∀ a g, ι a * g = g * ι a)
    (hinj : Function.Injective ι)
    (hmul : ∀ g h, s g * s h = ι (w g h) * s (g * h)) :
    coboundary (barW2 w) = 0 := by
  funext σ
  change (∑ i : Fin 4, barW2 w (σ ∘ i.succAbove)) = 0
  rw [Fin.sum_univ_four]
  let a := (σ 0)⁻¹ * σ 1
  let b := (σ 1)⁻¹ * σ 2
  let c := (σ 2)⁻¹ * σ 3
  change w b c + w ((σ 0)⁻¹ * σ 2) c + w a ((σ 1)⁻¹ * σ 3) + w a b = 0
  have hab : (σ 0)⁻¹ * σ 2 = a * b := by simp [a, b, mul_assoc]
  have hbc : (σ 1)⁻¹ * σ 3 = b * c := by simp [b, c, mul_assoc]
  rw [hab, hbc]
  have hl : (s a * s b) * s c = ι (w a b + w (a * b) c) * s (a * b * c) := by
    rw [hmul a b, mul_assoc, hmul (a * b) c, ← mul_assoc, ← hadd]
  have hr : s a * (s b * s c) = ι (w b c + w a (b * c)) * s (a * b * c) := by
    rw [hmul b c, ← mul_assoc, ← hcent (w b c) (s a), mul_assoc,
      hmul a (b * c), ← mul_assoc, ← hadd, mul_assoc a b c]
  have heq : w a b + w (a * b) c = w b c + w a (b * c) :=
    hinj (mul_right_cancel (hl.symm.trans ((mul_assoc _ _ _).trans hr)))
  calc
    _ = (w a b + w (a * b) c) + (w b c + w a (b * c)) := by ac_rfl
    _ = 0 := by rw [heq, twice_zero]

private lemma bar_section {G G' : Type} [Group G] [Group G']
    (ι : ZMod 2 → G') (s : G → G') (w : G → G → ZMod 2)
    (hadd : ∀ a b, ι (a + b) = ι a * ι b)
    (hcent : ∀ a g, ι a * g = g * ι a)
    (hinj : Function.Injective ι)
    (hmul : ∀ g h, s g * s h = ι (w g h) * s (g * h))
    (η : G → ZMod 2) :
    (∀ g h, ι (η (g * h)) * s (g * h) = (ι (η g) * s g) * (ι (η h) * s h)) ↔
    (∀ g h, η g + η h + η (g * h) = w g h) := by
  refine forall₂_congr fun g h => ?_
  have hprod : (ι (η g) * s g) * (ι (η h) * s h) =
      ι (η g + η h + w g h) * s (g * h) := by
    calc
      _ = ι (η g) * (s g * ι (η h)) * s h := by simp only [mul_assoc]
      _ = (ι (η g) * ι (η h)) * (s g * s h) := by
        rw [← hcent (η h) (s g)]
        simp only [mul_assoc]
      _ = _ := by rw [← hadd, hmul g h, ← mul_assoc, ← hadd]
  rw [hprod]
  constructor
  · intro h
    exact (add_swap_iff _ _ _).mpr (hinj (mul_right_cancel h)).symm
  · intro h
    rw [(add_swap_iff _ _ _).mp h]

end OMA.S_mo_160772

open OMA.S_mo_160772 in
theorem OMA.solution : type_of% @OMA.S_mo_160772.main := by
  refine ⟨coboundary_sq, ?_, coboundary_cone, ?_, ?_, ?_, ?_⟩
  · intro P X k π c
    exact coboundary_pullback π c
  · intro G G' _ _ ι s w _ hadd hcent hinj hmul
    exact ⟨bar_cocycle ι s w hadd hcent hinj hmul, bar_section ι s w hadd hcent hinj hmul⟩
  · intro P X n π w F η hF hη
    refine ⟨?_, ?_, ?_⟩
    · rw [coboundary_sub, coboundary_pullback, hη, hF, sub_self]
    · intro hnorm σ ⟨x, hx⟩
      have hzero : pullback π η σ = 0 := by
        change η (π ∘ σ) = 0
        rw [show π ∘ σ = (fun _ => x) from funext hx]
        exact hnorm x
      have hval : (pullback π η - F) σ = F σ := by
        change pullback π η σ - F σ = F σ
        rw [hzero, zero_sub, ZMod.neg_eq_self_mod_two]
      exact ⟨hval, congrArg signOf hval⟩
    · intro η₂ hη₂
      refine ⟨by rw [coboundary_sub, hη, hη₂, sub_self], ?_⟩
      funext σ
      change (η (π ∘ σ) - F σ) - (η₂ (π ∘ σ) - F σ) =
        η (π ∘ σ) - η₂ (π ∘ σ)
      abel
  · intro P X k π w F η β _ hη
    refine ⟨by rw [coboundary_add, coboundary_sq, hη, add_zero], ?_⟩
    rw [coboundary_pullback]
    funext σ
    change η (π ∘ σ) + coboundary β (π ∘ σ) - F σ =
      η (π ∘ σ) - F σ + coboundary β (π ∘ σ)
    abel
  · constructor
    · intro a b
      fin_cases a <;> fin_cases b <;> decide
    · intro a
      fin_cases a <;> decide
