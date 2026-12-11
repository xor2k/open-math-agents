import OMAStatements.S_mo_193845
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

namespace OMA.S_mo_193845.Aux

private lemma comm_eq_one_iff {G : Type} [Group G] (u v : G) :
    comm u v = 1 ↔ u * v = v * u := by
  have he : comm u v = (u * v) * (v * u)⁻¹ := by
    unfold comm
    group
  rw [he]
  exact ⟨eq_of_mul_inv_eq_one, fun h => by rw [h, mul_inv_cancel]⟩

private lemma trivial_of_commuting_relators {G : Type} [Group G] {x y : G}
    (hxy : Commute x y) (h₁ : x * x * y * x⁻¹ * y = 1)
    (h₂ : x * y * y * y * y * x * y⁻¹ = 1) : x = 1 ∧ y = 1 := by
  have hm : x * (y * y) = 1 := by
    calc
      x * (y * y) = x * (y * x) * x⁻¹ * y := by group
      _ = 1 := by simpa only [← hxy.eq, ← mul_assoc] using h₁
  have hx : x = (y * y)⁻¹ := by
    simpa only [one_mul] using eq_mul_inv_of_mul_eq hm
  have hy : y⁻¹ = 1 := by
    rw [hx] at h₂
    calc
      y⁻¹ = (y * y)⁻¹ * y * y * y * y * (y * y)⁻¹ * y⁻¹ := by group
      _ = 1 := h₂
  have hy' := inv_eq_one.mp hy
  exact ⟨by simp [hx, hy'], hy'⟩

private lemma y_relators (G : Type) [Group G] (x y a b c d τ σ : G) :
    SatisfiesYRelators x y a b c d τ σ ↔
      (x = 1 ∧ y = 1 ∧ τ = 1 ∧ σ = 1 ∧
        a * b = b * a ∧ a * c = c * a ∧ a * d = d * a ∧
        b * c = c * b ∧ b * d = d * b ∧ c * d = d * c) := by
  constructor
  · rintro ⟨h₁, h₂, hac, had, hbc, hbd, h₇, h₈, rfl, rfl⟩
    rw [comm_eq_one_iff] at hac had hbc hbd
    have habc : Commute (comm a b) c :=
      (((Commute.mul_left hac hbc).mul_left (Commute.inv_left hac)).mul_left
        (Commute.inv_left hbc))
    have habd : Commute (comm a b) d :=
      (((Commute.mul_left had hbd).mul_left (Commute.inv_left had)).mul_left
        (Commute.inv_left hbd))
    have habcd : Commute (comm a b) (comm c d) :=
      ((habc.mul_right habd).mul_right habc.inv_right).mul_right habd.inv_right
    simp only [inv_one, one_mul, mul_one] at h₇ h₈
    have hx : x = comm c d * (comm a b)⁻¹ :=
      eq_mul_inv_of_mul_eq (eq_of_mul_inv_eq_one h₇)
    have hy : y = comm a b :=
      mul_right_cancel (eq_of_mul_inv_eq_one h₈)
    have hxy : Commute x y := by
      rw [hx, hy]
      exact habcd.symm.mul_left (Commute.refl (comm a b)).inv_left
    obtain ⟨hx₁, hy₁⟩ := trivial_of_commuting_relators hxy h₁ h₂
    have hab : comm a b = 1 := hy.symm.trans hy₁
    have hcd : comm c d = 1 := by simpa [hx₁, hab] using hx.symm
    exact ⟨hx₁, hy₁, rfl, rfl, (comm_eq_one_iff a b).mp hab, hac, had, hbc, hbd,
      (comm_eq_one_iff c d).mp hcd⟩
  · rintro ⟨rfl, rfl, rfl, rfl, hab, hac, had, hbc, hbd, hcd⟩
    rw [← comm_eq_one_iff] at hab hac had hbc hbd hcd
    exact ⟨by simp, by simp, hac, had, hbc, hbd, by simp [hab, hcd], by simp [hab],
      rfl, rfl⟩

private lemma finite_support_vanishes (G : Type) [Group G] (h : G)
    (hinf : HasInfiniteOrder h) (f : G → Int) (hf : FinSupported f)
    (hstep : ∀ g : G, f (g * h⁻¹) = f g) (g : G) : f g = 0 := by
  classical
  by_contra hne
  obtain ⟨supp, hsupp⟩ := hf
  have hpow : ∀ n : Nat, f (g * h ^ n) = f g := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mul_assoc]
      have he := hstep (g * h ^ n * h)
      simp only [mul_assoc, mul_inv_cancel, mul_one] at he
      simpa only [mul_assoc] using he.symm.trans ih
  let orbit (n : Nat) : {x : G // x ∈ supp.toFinset} :=
    ⟨g * h ^ n, List.mem_toFinset.mpr (hsupp _ (by simpa only [hpow n] using hne))⟩
  apply not_injective_infinite_finite orbit
  intro i j he
  have hp : h ^ i = h ^ j := mul_left_cancel (congrArg Subtype.val he)
  have no_lt (k l : Nat) (hkl : k < l) (heq : h ^ k = h ^ l) : False := by
    have hs : h ^ l = h ^ k * h ^ (l - k) := by
      rw [← pow_add, Nat.add_sub_of_le hkl.le]
    rw [hs] at heq
    have ho : (1 : G) = h ^ (l - k) := mul_left_cancel (by simpa only [mul_one] using heq)
    exact hinf (l - k) (Nat.sub_pos_of_lt hkl) ho.symm
  exact le_antisymm (le_of_not_gt fun hji => no_lt j i hji hp.symm)
    (le_of_not_gt fun hij => no_lt i j hij hp)

private lemma bdZ_param (u : Fin 6 → Int) (i : Fin 8) :
    bdZ (kerZParam u) i = 0 := by
  fin_cases i <;> simp [bdZ, kerZParam]

end OMA.S_mo_193845.Aux

open OMA.S_mo_193845 OMA.S_mo_193845.Aux

theorem OMA.solution : type_of% @OMA.S_mo_193845.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
    · intro w
      refine ⟨fun i => match i with
        | ⟨0, _⟩ => -3 * w ⟨0, by decide⟩ + 2 * w ⟨1, by decide⟩
        | ⟨1, _⟩ => 2 * w ⟨0, by decide⟩ - w ⟨1, by decide⟩, ?_⟩
      funext i
      fin_cases i <;> simp [expSumP] <;> ring
    · intro c₁ c₂ h
      have h₀ : c₁ 0 + 2 * c₁ 1 = c₂ 0 + 2 * c₂ 1 := congr_fun h ⟨0, by decide⟩
      have h₁ : 2 * c₁ 0 + 3 * c₁ 1 = 2 * c₂ 0 + 3 * c₂ 1 := congr_fun h ⟨1, by decide⟩
      funext i
      fin_cases i
      · change c₁ 0 = c₂ 0
        omega
      · change c₁ 1 = c₂ 1
        omega
  · intro G _ x y a b c d τ σ
    refine ⟨y_relators G x y a b c d τ σ, ?_⟩
    unfold SatisfiesZRelators
    rw [y_relators]
    constructor
    · rintro ⟨⟨hx, hy, hτ, hσ, _⟩, ha, hb, hc, hd⟩
      exact ⟨hx, hy, ha, hb, hc, hd, hτ, hσ⟩
    · rintro ⟨hx, hy, rfl, rfl, rfl, rfl, hτ, hσ⟩
      exact ⟨⟨hx, hy, hτ, hσ, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  · refine ⟨finite_support_vanishes, ?_⟩
    intro M _ c₁ c₂ h₁ h₂
    have hc₂ : c₂ = 0 := by
      calc
        c₂ = (c₁ + (c₂ + c₂)) + (c₁ + (c₂ + c₂)) -
              ((c₁ + c₁) + (c₂ + c₂ + c₂)) := by abel
        _ = 0 := by rw [h₁, h₂, add_zero, sub_zero]
    exact ⟨by simpa [hc₂] using h₁, hc₂⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u₁ u₂ h
      funext i
      fin_cases i
      · exact congr_fun h ⟨0, by decide⟩
      · exact congr_fun h ⟨1, by decide⟩
      · exact congr_fun h ⟨2, by decide⟩
      · exact congr_fun h ⟨3, by decide⟩
      · exact congr_fun h ⟨4, by decide⟩
      · exact congr_fun h ⟨5, by decide⟩
    · intro v
      constructor
      · intro hv
        refine ⟨fun i => v ⟨i.val, by omega⟩, ?_⟩
        have h₀ : v 0 + 2 * v 1 + v 6 = 0 := hv ⟨0, by decide⟩
        have h₁ : 2 * v 0 + 3 * v 1 + v 7 = 0 := hv ⟨1, by decide⟩
        have h₆ : v 8 = 0 := hv ⟨6, by decide⟩
        have h₇ : v 9 = 0 := hv ⟨7, by decide⟩
        funext j
        fin_cases j <;> simp [kerYParam] <;> omega
      · rintro ⟨u, rfl⟩ i
        fin_cases i <;> simp [bdY, kerYParam]
    · intro v hv
      exact ⟨hv ⟨6, by decide⟩, hv ⟨7, by decide⟩⟩
    · intro w
      let v (i : Fin 14) : Int := match i.val with
        | 6 => w 0
        | 7 => w 1
        | 8 => w 6
        | 9 => w 7
        | 10 => w 2
        | 11 => w 3
        | 12 => w 4
        | 13 => w 5
        | _ => 0
      refine ⟨v, ?_⟩
      funext i
      fin_cases i <;> simp [bdZ, v] <;> rfl
    · intro u₁ u₂ h
      funext i
      fin_cases i
      · exact congr_fun h ⟨0, by decide⟩
      · exact congr_fun h ⟨1, by decide⟩
      · exact congr_fun h ⟨2, by decide⟩
      · exact congr_fun h ⟨3, by decide⟩
      · exact congr_fun h ⟨4, by decide⟩
      · exact congr_fun h ⟨5, by decide⟩
    · intro v
      constructor
      · intro hv
        refine ⟨fun i => v ⟨i.val, by omega⟩, ?_⟩
        have h₀ : v 0 + 2 * v 1 + v 6 = 0 := hv ⟨0, by decide⟩
        have h₁ : 2 * v 0 + 3 * v 1 + v 7 = 0 := hv ⟨1, by decide⟩
        have h₂ : v 10 = 0 := hv ⟨2, by decide⟩
        have h₃ : v 11 = 0 := hv ⟨3, by decide⟩
        have h₄ : v 12 = 0 := hv ⟨4, by decide⟩
        have h₅ : v 13 = 0 := hv ⟨5, by decide⟩
        have h₆ : v 8 = 0 := hv ⟨6, by decide⟩
        have h₇ : v 9 = 0 := hv ⟨7, by decide⟩
        funext j
        fin_cases j <;> simp [kerZParam] <;> omega
      · rintro ⟨u, rfl⟩
        exact bdZ_param u
    · refine ⟨kerZParam (fun _ => 1), bdZ_param _, ?_⟩
      intro h
      have he : (1 : Int) = 0 := congr_fun h ⟨2, by decide⟩
      omega
  · constructor
    · intro P₂ H₂ P₃ H₃ _ _ _ h₂ h₃ g_pi g_H hh₃ hinj hg₀ hcomm hpi α
      apply hinj
      rw [hcomm α, hpi α, hh₃, hg₀]
    · intro m n bd hlin r₀ a₀ w hv hw
      refine ⟨fun j => (if j = r₀ then 1 else 0) - 2 * w j, ?_, ?_⟩
      · intro i
        rw [hlin, hv i, hw i]
        split_ifs <;> omega
      · change (if r₀ = r₀ then (1 : Int) else 0) - 2 * w r₀ ≠ 0
        rw [if_pos rfl]
        omega
