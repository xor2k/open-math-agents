import OMAStatements.S_mo_446089
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

open OMA.S_mo_446089

namespace OMA.S_mo_446089.Sol

private lemma act_neg {G : Type} [Group G] {H : Type} [AddCommGroup H]
    (M : GroupMod G H) (g : G) (v : H) : M.act g (-v) = -M.act g v := by
  have h0 : M.act g 0 = 0 := by
    have h := M.act_add g 0 0
    rw [add_zero] at h
    exact left_eq_add.mp h
  have h := M.act_add g v (-v)
  rw [add_neg_cancel, h0] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private lemma act_sub {G : Type} [Group G] {H : Type} [AddCommGroup H]
    (M : GroupMod G H) (g : G) (v₁ v₂ : H) : M.act g (v₁ - v₂) = M.act g v₁ - M.act g v₂ := by
  rw [sub_eq_add_neg, M.act_add, act_neg, ← sub_eq_add_neg]

end OMA.S_mo_446089.Sol

theorem OMA.solution : type_of% @OMA.S_mo_446089.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g γ
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y
      ext i <;> simp [pushShear, bundleAdd] <;> ring
    · intro x
      ext i <;> simp [pushShear] <;> ring
    · intro x
      ext i <;> simp [pushShear] <;> ring
    · ext i <;> simp [pushShear, trivVerticalEuler] <;> ring
  · intro g hg
    refine ⟨fun _ => 1, ?_⟩
    intro heq
    have hi : (0 : Nat) < 2 * g := by omega
    have h := congrArg (fun p => p.2 ⟨0, hi⟩) heq
    simp [pushShear, trivVerticalEuler] at h
    omega
  · intro G _ H _ M k v hk
    refine ⟨?_, ?_⟩
    · intro g h
      dsimp only
      rw [hk g h, M.act_mul, M.act_add, OMA.S_mo_446089.Sol.act_sub]
      abel
    · intro h
      refine ⟨v, ?_⟩
      abel
  · intro G _ H _ M k h hact hne ⟨v, hv⟩
    apply hne
    rw [hv h, hact v, sub_self]
  · intro g γ
    refine ⟨fun i => (1 - (g : Int)) * γ i, ?_⟩
    intro i
    ring
