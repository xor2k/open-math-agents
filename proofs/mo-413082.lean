import OMAStatements.S_mo_413082
import Mathlib

open OMA.S_mo_413082

theorem OMA.solution : type_of% @OMA.S_mo_413082.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Constant evaluation and uniform Lipschitz stability
    intro X ζ hζ
    have hconst : ∀ c : ℝ, ζ (fun _ => c) = c := fun c => by
      have := hζ.2.2.2 c (fun _ => 0)
      have h0 : ζ (fun _ => 0) = 0 := by
        have h := hζ.2.2.1 0 (fun _ => 1) le_rfl
        simpa using h
      simpa [h0] using this
    have hlip : ∀ (f g : X → ℝ) (ε : ℝ), 0 ≤ ε → (∀ x, |f x - g x| ≤ ε) → |ζ f - ζ g| ≤ ε :=
      fun f g ε _ hfg => by
        have h1 : ζ f ≤ ζ g + ε := by
          rw [← hζ.2.2.2 ε g]
          exact hζ.2.1 f (fun x => g x + ε) fun x => by linarith [(abs_le.mp (hfg x)).2]
        have h2 : ζ g ≤ ζ f + ε := by
          rw [← hζ.2.2.2 ε f]
          exact hζ.2.1 g (fun x => f x + ε) fun x => by linarith [(abs_le.mp (hfg x)).1]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    exact ⟨hconst, hlip⟩
  · -- (2) Superheavy subset rigidity (nonempty, upward-closed, intersection, constant value)
    intro X ζ K1 K2 _ hsh1
    have hne : K1.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      have hle : ζ (fun _ => 0) ≤ -1 := (hsh1 (fun _ => 0) (-1)).1 fun x hx => by simp [h] at hx
      have hge : 0 ≤ ζ (fun _ => 0) := (hsh1 (fun _ => 0) 0).2 fun x hx => by simp [h] at hx
      linarith
    have hup : K1 ⊆ K2 → isSuperheavy ζ K2 := fun hsub f c =>
      ⟨fun h => (hsh1 f c).1 fun x hx => h x (hsub hx),
       fun h => (hsh1 f c).2 fun x hx => h x (hsub hx)⟩
    have hinter : isSuperheavy ζ K2 → (K1 ∩ K2).Nonempty := fun hsh2 => by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      classical
      let f : X → ℝ := fun x => if x ∈ K1 then 0 else 1
      have hle : ζ f ≤ 0 := (hsh1 f 0).1 fun x hx => by simp [f, hx]
      have hge : 1 ≤ ζ f := (hsh2 f 1).2 fun x hx2 => by
        have hx1 : x ∉ K1 := fun h1 => by
          have : x ∈ K1 ∩ K2 := ⟨h1, hx2⟩
          simp [h] at this
        simp [f, hx1]
      linarith
    have hval : ∀ (f : X → ℝ) (c : ℝ), (∀ x ∈ K1, f x = c) → ζ f = c := fun f c hf =>
      le_antisymm
        ((hsh1 f c).1 fun x hx => (hf x hx).le)
        ((hsh1 f c).2 fun x hx => (hf x hx).ge)
    exact ⟨hne, hup, hinter, hval⟩
  · -- (3) Support locality under subadditivity on the difference
    intro X ζ K f g _ hsh hfg hsub1 hsub2
    have hd1 : ζ (fun x => f x - g x) = 0 :=
      le_antisymm
        ((hsh _ 0).1 fun x hx => by linarith [hfg x hx])
        ((hsh _ 0).2 fun x hx => by linarith [hfg x hx])
    have hd2 : ζ (fun x => g x - f x) = 0 :=
      le_antisymm
        ((hsh _ 0).1 fun x hx => by linarith [hfg x hx])
        ((hsh _ 0).2 fun x hx => by linarith [hfg x hx])
    linarith
  · -- (4) Dyadic homogenization Cauchy & defect bounds for quasimorphisms
    intro μ D hD hqm n k
    have hstep : ∀ j : ℕ, |μ (2 ^ (j + 1) * n) / (2 : ℝ) ^ (j + 1) - μ (2 ^ j * n) / (2 : ℝ) ^ j| ≤
        D / (2 : ℝ) ^ (j + 1) := fun j => by
      have hp : (0 : ℝ) < (2 : ℝ) ^ (j + 1) := by positivity
      have hadd : 2 ^ (j + 1) * n = 2 ^ j * n + 2 ^ j * n := by ring
      have hdiff : μ (2 ^ (j + 1) * n) / (2 : ℝ) ^ (j + 1) - μ (2 ^ j * n) / (2 : ℝ) ^ j =
          (μ (2 ^ j * n + 2 ^ j * n) - μ (2 ^ j * n) - μ (2 ^ j * n)) / (2 : ℝ) ^ (j + 1) := by
        rw [hadd, pow_succ]; field_simp [hp.ne']; ring
      rw [hdiff, abs_div, abs_of_pos hp]
      exact div_le_div_of_nonneg_right (hqm _ _) hp.le
    have htot : ∀ m : ℕ, |μ (2 ^ m * n) / (2 : ℝ) ^ m - μ n| ≤ D * (1 - 1 / (2 : ℝ) ^ m) := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        have htri : |μ (2 ^ (m + 1) * n) / (2 : ℝ) ^ (m + 1) - μ n| ≤
            |μ (2 ^ (m + 1) * n) / (2 : ℝ) ^ (m + 1) - μ (2 ^ m * n) / (2 : ℝ) ^ m| +
            |μ (2 ^ m * n) / (2 : ℝ) ^ m - μ n| := by
          have := abs_add_le
            (μ (2 ^ (m + 1) * n) / (2 : ℝ) ^ (m + 1) - μ (2 ^ m * n) / (2 : ℝ) ^ m)
            (μ (2 ^ m * n) / (2 : ℝ) ^ m - μ n)
          simpa using this
        have halg : D / (2 : ℝ) ^ (m + 1) + D * (1 - 1 / (2 : ℝ) ^ m) =
            D * (1 - 1 / (2 : ℝ) ^ (m + 1)) := by
          rw [pow_succ]; field_simp [(by positivity : (2 : ℝ) ^ m ≠ 0)]; ring
        linarith [hstep m]
    refine ⟨hstep k, (htot k).trans ?_⟩
    have : 0 ≤ D / (2 : ℝ) ^ k := by positivity
    nlinarith [show 0 ≤ 1 / (2 : ℝ) ^ k by positivity]
