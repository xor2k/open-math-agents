import OMAStatements.S_mo_319920

namespace OMA

open Set

lemma isOpen_box {V : ℕ → Set ℝ} (hV : ∀ i, IsOpen (V i)) :
    @IsOpen (ℕ → ℝ) OMA.S_mo_319920.boxTopology (Set.pi univ V) :=
  TopologicalSpace.GenerateOpen.basic _ ⟨V, hV, rfl⟩

end OMA

open OMA

open Set

theorem OMA.solution : type_of% @OMA.S_mo_319920.main := by
  intro hpc
  let : TopologicalSpace (ℕ → ℝ) := OMA.S_mo_319920.boxTopology
  have : PathConnectedSpace (ℕ → ℝ) := hpc
  let B : Set (ℕ → ℝ) := {x | ∃ M : ℝ, ∀ n, |x n| ≤ M}
  have hB_open : IsOpen B := by
    rw [isOpen_iff_forall_mem_open]
    rintro x ⟨M, hM⟩
    refine ⟨Set.pi univ (fun n => Ioo (x n - 1) (x n + 1)), ?_, ?_, ?_⟩
    · rintro y hy
      refine ⟨M + 1, fun n => ?_⟩
      obtain ⟨hy1, hy2⟩ := hy n (mem_univ n)
      have hM' := abs_le.mp (hM n)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · exact isOpen_box (fun _ => isOpen_Ioo)
    · intro n _; exact ⟨by linarith, by linarith⟩
  have hBc_open : IsOpen Bᶜ := by
    rw [isOpen_iff_forall_mem_open]
    rintro x hx
    refine ⟨Set.pi univ (fun n => Ioo (x n - 1) (x n + 1)), ?_, ?_, ?_⟩
    · rintro y hy ⟨M, hM⟩
      apply hx
      refine ⟨M + 1, fun n => ?_⟩
      obtain ⟨hy1, hy2⟩ := hy n (mem_univ n)
      have hM' := abs_le.mp (hM n)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · exact isOpen_box (fun _ => isOpen_Ioo)
    · intro n _; exact ⟨by linarith, by linarith⟩
  let x₀ : ℕ → ℝ := fun _ => 0
  let x₁ : ℕ → ℝ := fun n => (n : ℝ)
  have hx₀ : x₀ ∈ B := ⟨0, fun _ => by simp [x₀]⟩
  have hx₁ : x₁ ∈ Bᶜ := by
    rintro ⟨M, hM⟩
    obtain ⟨N, hN⟩ := exists_nat_gt M
    have h1 := hM N
    have h2 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    rw [abs_of_nonneg h2] at h1
    linarith
  have hconn : IsPreconnected (univ : Set (ℕ → ℝ)) :=
    (PathConnectedSpace.connectedSpace (X := ℕ → ℝ)).isPreconnected_univ
  obtain ⟨y, _, hyB, hyBc⟩ := hconn B Bᶜ hB_open hBc_open (fun x _ => em (x ∈ B))
    ⟨x₀, mem_univ x₀, hx₀⟩ ⟨x₁, mem_univ x₁, hx₁⟩
  exact hyBc hyB
