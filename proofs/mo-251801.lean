import OMAStatements.S_mo_251801
import Mathlib

open OMA.S_mo_251801

namespace OMA251801

lemma part1 (k Obj : Type u) [Field k] (Etale : Obj → Obj → Type u) (P1 : Obj)
    (H₀ H₁ H₂ : Obj → Type u)
    [∀ X, AddCommGroup (H₀ X)] [∀ X, Module k (H₀ X)]
    [∀ X, AddCommGroup (H₁ X)] [∀ X, Module k (H₁ X)]
    [∀ X, AddCommGroup (H₂ X)] [∀ X, Module k (H₂ X)]
    (pull₀ : ∀ {X Y}, Etale X Y → H₀ Y →ₗ[k] H₀ X)
    (pull₁ : ∀ {X Y}, Etale X Y → H₁ Y →ₗ[k] H₁ X)
    (pull₂ : ∀ {X Y}, Etale X Y → H₂ Y →ₗ[k] H₂ X) :
    ((∀ X, EtaleConn Etale X P1) → ∀ c₀ : ∀ X, H₀ X, (∀ X, c₀ X ≠ 0) →
      (∀ X (v : H₀ X), ∃ a : k, v = a • c₀ X) → IsFunctorial (H := H₀) pull₀ c₀ →
      ∀ c : ∀ X, H₀ X, IsFunctorial (H := H₀) pull₀ c → ∃! a : k, ∀ X, c X = a • c₀ X) ∧
    (Subsingleton (H₁ P1) →
      (∀ X, ∃ (U : Obj) (j : Etale U X) (_ : Etale U P1), Function.Injective (pull₁ j)) →
      ∀ c : ∀ X, H₁ X, IsFunctorial (H := H₁) pull₁ c → ∀ X, c X = 0) ∧
    (∀ c₁ : ∀ X, H₂ X, IsFunctorial (H := H₂) pull₂ c₁ →
      ∀ c : ∀ X, H₂ X, IsFunctorial (H := H₂) pull₂ c →
      (∀ {X Y} (f : Etale X Y) (a b : k), c X = a • c₁ X → c Y = b • c₁ Y → c₁ X ≠ 0 → a = b) ∧
      (∀ (E : Obj) (f : Etale E E) (d : k), d ≠ 1 → (∀ v : H₂ E, pull₂ f v = d • v) → c E = 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hconn c₀ hne hspan hc₀ c hc
    obtain ⟨a₀, ha₀⟩ := hspan P1 (c P1)
    have hstep : ∀ {X Y : Obj}, EtaleConn Etale X Y →
        ∀ a : k, c Y = a • c₀ Y → c X = a • c₀ X := by
      intro X Y hxy
      induction hxy with
      | refl _ => intro a h; exact h
      | fwd f =>
        intro a hY
        rw [← hc f, hY, map_smul, hc₀ f]
      | @symm X' Y' _ ih =>
        intro a hX
        obtain ⟨b, hb⟩ := hspan Y' (c Y')
        have hba : b • c₀ X' = a • c₀ X' := (ih b hb).symm.trans hX
        have hsub : (b - a) • c₀ X' = 0 := by rw [sub_smul, hba, sub_self]
        have heq : b = a := sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (hne X'))
        rw [hb, heq]
      | trans _ _ ih1 ih2 =>
        intro a hZ
        exact ih1 a (ih2 a hZ)
    refine ⟨a₀, fun X => hstep (hconn X) a₀ ha₀, fun a ha => ?_⟩
    have hsub : (a - a₀) • c₀ P1 = 0 := by rw [sub_smul, ← ha P1, ha₀, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (hne P1))
  · intro hsub hcov c hc X
    obtain ⟨U, j, g, hj⟩ := hcov X
    apply hj
    rw [hc j, map_zero, ← hc g, Subsingleton.elim (c P1) 0, map_zero]
  · intro c₁ hc₁ c hc
    refine ⟨?_, ?_⟩
    · intro X Y f a b hX hY hne
      have heq : a • c₁ X = b • c₁ X := by
        rw [← hX, ← hc f, hY, map_smul, hc₁ f]
      have hsub : (a - b) • c₁ X = 0 := by rw [sub_smul, heq, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hne)
    · intro E f d hd hact
      have heq : d • c E = c E := by rw [← hact (c E), hc f]
      have hsub : (d - 1) • c E = 0 := by rw [sub_smul, one_smul, heq, sub_self]
      exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hd)

lemma part2 (k : Type u) [Field k] [CharZero k] :
    LinearMap.ker (Polynomial.derivative : Polynomial k →ₗ[k] Polynomial k) =
      LinearMap.range (Algebra.linearMap k (Polynomial k)) ∧
    Function.Surjective (Polynomial.derivative : Polynomial k →ₗ[k] Polynomial k) := by
  constructor
  · apply le_antisymm
    · intro f hf
      rw [LinearMap.mem_ker] at hf
      refine ⟨f.coeff 0, ?_⟩
      ext n
      cases n with
      | zero => simp [Algebra.linearMap_apply, Polynomial.algebraMap_eq]
      | succ m =>
        have hc : (Polynomial.derivative f).coeff m = 0 := by rw [hf, Polynomial.coeff_zero]
        rw [Polynomial.coeff_derivative] at hc
        have hne : ((m + 1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        have h0 : f.coeff (m + 1) = 0 :=
          (mul_eq_zero.mp hc).resolve_right (by exact_mod_cast Nat.succ_ne_zero m)
        rw [h0]; simp [Algebra.linearMap_apply, Polynomial.algebraMap_eq, Polynomial.coeff_C_succ]
    · rintro _ ⟨c, rfl⟩
      rw [LinearMap.mem_ker]
      simp [Algebra.linearMap_apply, Polynomial.algebraMap_eq]
  · intro g
    classical
    let F : Polynomial k := g.support.sum fun m =>
      Polynomial.C (g.coeff m * ((m + 1 : ℕ) : k)⁻¹) * Polynomial.X ^ (m + 1)
    refine ⟨F, ?_⟩
    ext m
    change (Polynomial.derivative F).coeff m = g.coeff m
    rw [Polynomial.coeff_derivative]
    have hFc : F.coeff (m + 1) =
        if m ∈ g.support then g.coeff m * ((m + 1 : ℕ) : k)⁻¹ else 0 := by
      change (g.support.sum fun j =>
        Polynomial.C (g.coeff j * ((j + 1 : ℕ) : k)⁻¹) * Polynomial.X ^ (j + 1)).coeff (m + 1) = _
      rw [Polynomial.finsetSum_coeff]
      by_cases hm : m ∈ g.support
      · rw [if_pos hm, Finset.sum_eq_single m]
        · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl]
        · intro j _ hne
          rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
        · intro h'; exact absurd hm h'
      · rw [if_neg hm]
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [Polynomial.coeff_C_mul_X_pow, if_neg (fun h' => hm (by
          have : j = m := by omega
          exact this ▸ hj))]
    rw [hFc]
    by_cases hm : m ∈ g.support
    · rw [if_pos hm, mul_assoc, show ((m : k) + 1) = ((m + 1 : ℕ) : k) by push_cast; rfl,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)), mul_one]
    · rw [if_neg hm, zero_mul, Polynomial.notMem_support_iff.mp hm]

lemma part3 (H : Type u) [AddCommGroup H] (c : List ℕ → H) (c₁ : ℕ → H)
    (hadd : ∀ s t : List ℕ, c (s ++ t) = c s + c t)
    (hsingle : ∀ d : ℕ, c [d] = c₁ d) (s : List ℕ) :
    c s = (s.map c₁).sum := by
  have hnil : c [] = 0 := by
    have := hadd [] []; simp at this; exact this
  induction s with
  | nil => simpa using hnil
  | cons d ds ih =>
    have := hadd [d] ds
    simp only [List.singleton_append] at this
    rw [this, hsingle d, ih, List.map_cons, List.sum_cons]

lemma part4 (k : Type u) [Field k] :
    ∃ c : ℕ → k,
      c 0 = 0 ∧ c 1 = 1 ∧
      (∀ {d₁ d₂ : ℕ}, d₁ = d₂ → (LinearMap.id : k →ₗ[k] k) (c d₂) = c d₁) ∧
      ¬ ∃ a : k, ∀ d : ℕ, c d = a := by
  refine ⟨fun d => if d = 0 then 0 else 1, by simp, by simp, ?_, ?_⟩
  · intro d₁ d₂ h; subst h; rfl
  · rintro ⟨a, ha⟩
    have h0 : (0 : k) = a := by simpa using ha 0
    have h1 : (1 : k) = a := by simpa using ha 1
    exact zero_ne_one (h0.trans h1.symm)

end OMA251801

theorem OMA.solution : type_of% @OMA.S_mo_251801.main :=
  ⟨OMA251801.part1, OMA251801.part2, OMA251801.part3, OMA251801.part4⟩
