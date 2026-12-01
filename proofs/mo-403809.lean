import OMAStatements.S_mo_403809

open Tropical Filter Topology
open OMA.S_mo_403809 (Admissible)

section

variable {A S : Type*} [LinearOrder A] [AddCancelCommMonoid A] [IsOrderedAddMonoid A]
  [Semiring S]

/-- Extend by sending the tropical additive identity to zero. -/
private def extend (f : A → S) (hf : Admissible f) : Tropical (WithTop A) →+* S := by
  have hone := hf.1
  have hmul := hf.2.1
  have hadd := hf.2.2
  let g : WithTop A → S := WithTop.recTopCoe 0 f
  have htop : g ⊤ = 0 := rfl
  have hcoe (a : A) : g (a : WithTop A) = f a := rfl
  refine
    { toFun := fun x => g (untrop x)
      map_zero' := htop
      map_one' := hone
      map_mul' := ?_
      map_add' := ?_ }
  · intro x y
    change g (untrop x + untrop y) = g (untrop x) * g (untrop y)
    generalize untrop x = a, untrop y = b
    cases a using WithTop.recTopCoe <;> cases b using WithTop.recTopCoe <;>
      simp [htop, hcoe, ← WithTop.coe_add, hmul]
  · intro x y
    change g (min (untrop x) (untrop y)) = g (untrop x) + g (untrop y)
    generalize untrop x = a, untrop y = b
    cases a using WithTop.recTopCoe <;> cases b using WithTop.recTopCoe
    · simp [htop]
    · simp [htop]
    · simp [htop]
    · rename_i a b
      rcases le_total a b with hab | hba
      · simpa only [min_eq_left (WithTop.coe_le_coe.mpr hab), hcoe] using (hadd a b hab).symm
      · simpa only [min_eq_right (WithTop.coe_le_coe.mpr hba), hcoe, add_comm (f a) (f b)]
          using (hadd b a hba).symm

private theorem admissible_of_extension {f : A → S} (F : Tropical (WithTop A) →+* S)
    (hF : ∀ a : A, F (trop (a : WithTop A)) = f a) : Admissible f := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← hF 0]
    exact F.map_one
  · intro a b
    rw [← hF (a + b), ← hF a, ← hF b, WithTop.coe_add, trop_add, map_mul]
  · intro a b hab
    rw [← hF a, ← hF b, ← map_add]
    rw [Tropical.add_eq_left (trop_monotone (WithTop.coe_le_coe.mpr hab))]

private theorem extension_unique {f : A → S} (F G : Tropical (WithTop A) →+* S)
    (hF : ∀ a : A, F (trop (a : WithTop A)) = f a)
    (hG : ∀ a : A, G (trop (a : WithTop A)) = f a) : F = G := by
  apply RingHom.ext
  intro x
  obtain ⟨x, rfl⟩ := Tropical.surjective_trop x
  cases x using WithTop.recTopCoe with
  | top => simp
  | coe a => rw [hF a, hG a]

variable [TopologicalSpace A] [OrderTopology A] [NoMaxOrder A] [TopologicalSpace S]

/-- The neighborhoods of the added top point contain all sufficiently large finite elements. -/
private theorem continuous_extension_iff {f : A → S} (F : Tropical (WithTop A) →+* S)
    (hF : ∀ a : A, F (trop (a : WithTop A)) = f a) :
    Continuous (fun x : WithTop A => F (trop x)) ↔
      Continuous f ∧ Tendsto f atTop (𝓝 0) := by
  let g : WithTop A → S := fun x => F (trop x)
  have hcoe (a : A) : g (a : WithTop A) = f a := hF a
  have hfinite : g ∘ ((↑) : A → WithTop A) = f := funext hcoe
  have htop : g ⊤ = 0 := by simp [g]
  change Continuous g ↔ _
  constructor
  · intro hg
    refine ⟨?_, ?_⟩
    · rw [← hfinite]
      exact hg.comp WithTop.continuous_coe
    · have ht : Tendsto g (𝓝 ⊤) (𝓝 (g ⊤)) := hg.continuousAt
      rw [htop] at ht
      simpa only [hfinite] using ht.comp WithTop.tendsto_coe_atTop
  · rintro ⟨hf, hlim⟩
    apply continuous_iff_continuousAt.mpr
    intro x
    change Tendsto g (𝓝 x) (𝓝 (g x))
    cases x using WithTop.recTopCoe with
    | top =>
      rw [htop]
      refine Filter.tendsto_def.2 fun s hs => ?_
      obtain ⟨a, ha⟩ := eventually_atTop.1 (hlim.eventually_mem hs)
      refine mem_of_superset (Ioi_mem_nhds (WithTop.coe_lt_top a)) ?_
      intro x hx
      change g x ∈ s
      cases x using WithTop.recTopCoe with
      | top => rw [htop]; exact mem_of_mem_nhds hs
      | coe b =>
        rw [hcoe]
        exact ha b (WithTop.coe_lt_coe.mp hx).le
    | coe a =>
      rw [WithTop.nhds_coe, Filter.tendsto_map'_iff, hfinite, hcoe]
      exact hf.continuousAt

end

theorem OMA.solution : type_of% @OMA.S_mo_403809.main := by
  intro A S _ _ _ _ _ _ _ _ f
  have algebra : Admissible f ↔
      ∃! F : Tropical (WithTop A) →+* S, ∀ a : A, F (trop (a : WithTop A)) = f a := by
    constructor
    · intro hf
      let F := extend f hf
      have hF (a : A) : F (trop (a : WithTop A)) = f a := rfl
      exact ⟨F, hF, fun G hG => extension_unique G F hG hF⟩
    · rintro ⟨F, hF, _⟩
      exact admissible_of_extension F hF
  refine ⟨algebra, ?_⟩
  constructor
  · rintro ⟨hf, hc, ht⟩
    obtain ⟨F, hF, huniq⟩ := algebra.mp hf
    exact ⟨F, ⟨hF, (continuous_extension_iff F hF).mpr ⟨hc, ht⟩⟩,
      fun G hG => huniq G hG.1⟩
  · rintro ⟨F, ⟨hF, hc⟩, _⟩
    exact ⟨admissible_of_extension F hF, (continuous_extension_iff F hF).mp hc⟩
