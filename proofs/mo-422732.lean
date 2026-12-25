import OMAStatements.S_mo_422732

/-!
# Formal functions through the Artin Rees lemma

Source: https://mathoverflow.net/questions/422732
Credit: @Kay0k1
-/

namespace OMA.S_mo_422732

theorem telescope {A N : Type} [CommRing A] [AddCommGroup N] [Module A N]
    (F : ℕ → Submodule A N) (hF : Antitone F) (x : ℕ → N)
    (h : ∀ n, x (n + 1) - x n ∈ F n) (n c : ℕ) : x (n + c) - x n ∈ F n := by
  induction c with
  | zero => simp
  | succ c ih =>
    have e : x (n + (c + 1)) - x n = (x (n + c + 1) - x (n + c)) + (x (n + c) - x n) := by
      rw [Nat.add_assoc]; abel
    rw [e]
    exact add_mem (hF (Nat.le_add_right n c) (h (n + c))) ih

end OMA.S_mo_422732

theorem OMA.solution : type_of% @OMA.S_mo_422732.main := by
  intro A _ _ I M N P _ _ _ _ _ _ _ _ f g hgf
  have pow_anti : ∀ (Q : Type) [AddCommGroup Q] [Module A Q] (S : Submodule A Q),
      Antitone fun n => I ^ n • S := by
    intro Q _ _ S a b hab
    exact Submodule.smul_mono_left (Ideal.pow_le_pow_right hab)
  have hgf' : ∀ a, g (f a) = 0 := fun a => LinearMap.congr_fun hgf a
  have lift : ∃ c : ℕ, ∀ (n : ℕ) (x : N), g x ∈ (I ^ (n + c) • ⊤ : Submodule A P) →
      ∃ y : N, g y = 0 ∧ x - y ∈ (I ^ n • ⊤ : Submodule A N) := by
    obtain ⟨c, hc⟩ := Ideal.exists_pow_inf_eq_pow_smul I (LinearMap.range g)
    refine ⟨c, fun n x hx => ?_⟩
    have h1 : g x ∈ (I ^ (n + c) • ⊤ ⊓ LinearMap.range g : Submodule A P) := ⟨hx, x, rfl⟩
    rw [hc (n + c) (Nat.le_add_left c n), Nat.add_sub_cancel] at h1
    have h2 : g x ∈ Submodule.map g (I ^ n • ⊤ : Submodule A N) := by
      rw [Submodule.map_smul'', Submodule.map_top]
      exact Submodule.smul_mono le_rfl inf_le_right h1
    obtain ⟨t, ht, htx⟩ := h2
    refine ⟨x - t, by rw [map_sub, htx, sub_self], ?_⟩
    rwa [sub_sub_cancel]
  have bound : ∃ c : ℕ, ∀ (n : ℕ) (x : N), g x = 0 →
      x ∈ LinearMap.range f ⊔ (I ^ (n + c) • ⊤ : Submodule A N) →
      x ∈ LinearMap.range f ⊔ I ^ n • LinearMap.ker g := by
    obtain ⟨c, hc⟩ := Ideal.exists_pow_inf_eq_pow_smul I (LinearMap.ker g)
    refine ⟨c, fun n x hx hmem => ?_⟩
    obtain ⟨u, ⟨a, rfl⟩, t, ht, rfl⟩ := Submodule.mem_sup.mp hmem
    have hgt : g t = 0 := by simpa [hgf'] using hx
    have h1 : t ∈ (I ^ (n + c) • ⊤ ⊓ LinearMap.ker g : Submodule A N) :=
      ⟨ht, LinearMap.mem_ker.mpr hgt⟩
    rw [hc (n + c) (Nat.le_add_left c n), Nat.add_sub_cancel] at h1
    exact add_mem (Submodule.mem_sup_left ⟨a, rfl⟩)
      (Submodule.mem_sup_right (Submodule.smul_mono le_rfl inf_le_right h1))
  have antiN : Antitone fun n => LinearMap.range f ⊔ (I ^ n • ⊤ : Submodule A N) :=
    fun a b hab => sup_le_sup_left (pow_anti N ⊤ hab) _
  have antiK : Antitone fun n => LinearMap.range f ⊔ I ^ n • LinearMap.ker g :=
    fun a b hab => sup_le_sup_left (pow_anti N _ hab) _
  refine ⟨lift, bound, ?_, ?_⟩
  · intro x hx hcomp
    obtain ⟨a, ha⟩ := lift
    obtain ⟨b, hb⟩ := bound
    have hy : ∀ m, ∃ y : N, g y = 0 ∧
        y - x m ∈ LinearMap.range f ⊔ (I ^ m • ⊤ : Submodule A N) := by
      intro m
      obtain ⟨y, hy0, hy1⟩ := ha m (x (m + a)) (hx (m + a))
      refine ⟨y, hy0, ?_⟩
      have h2 := OMA.S_mo_422732.telescope _ antiN x hcomp m a
      have e : y - x m = (x (m + a) - x m) - (x (m + a) - y) := by abel
      rw [e]
      exact sub_mem h2 (Submodule.mem_sup_right hy1)
    choose y hy0 hy1 using hy
    refine ⟨fun n => y (n + b), fun n => hy0 _, fun n => ?_, fun n => ?_⟩
    · apply hb
      · rw [map_sub, hy0, hy0, sub_self]
      · have h1 := hy1 (n + 1 + b)
        have h2 := hy1 (n + b)
        have h3 := hcomp (n + b)
        have e1 : n + 1 + b = n + b + 1 := by omega
        have e : y (n + 1 + b) - y (n + b)
            = (y (n + 1 + b) - x (n + 1 + b)) - (y (n + b) - x (n + b))
              + (x (n + b + 1) - x (n + b)) := by rw [e1]; abel
        rw [e]
        have h4 : n + b ≤ n + 1 + b := by omega
        exact add_mem (sub_mem (antiN h4 h1) h2) h3
    · have h1 := hy1 (n + b)
      have h2 := OMA.S_mo_422732.telescope _ antiN x hcomp n b
      have e : y (n + b) - x n = (y (n + b) - x (n + b)) + (x (n + b) - x n) := by abel
      rw [e]
      exact add_mem (antiN (Nat.le_add_right n b) h1) h2
  · intro z hz hcomp hnull n
    obtain ⟨b, hb⟩ := bound
    have h1 := hb n (z (n + b)) (hz _) (hnull (n + b))
    have h2 := OMA.S_mo_422732.telescope _ antiK z hcomp n b
    have e : z n = z (n + b) - (z (n + b) - z n) := by abel
    rw [e]
    exact sub_mem h1 h2
