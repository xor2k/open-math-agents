import OMAStatements.S_mo_353944

open OMA.S_mo_353944
open Cardinal Ordinal

private lemma mo353944_bound (o : Ordinal.{0})
    (f : Set.Iio o → Set.Iio (ω₁ : Ordinal.{0}) → Set.Iio (ω₁ : Ordinal.{0}))
    (h : ∀ α β : Set.Iio o, α < β →
      {ξ : Set.Iio (ω₁ : Ordinal.{0}) | f β ξ ≤ f α ξ}.Finite) :
    o.card ≤ 𝔠 := by
  classical
  have hcard : #(Set.Iio (ω₁ : Ordinal.{0})) = ℵ₁ := by
    rw [Cardinal.mk_Iio_ordinal, Ordinal.card_omega]
    simp
  have hnat : #(ULift.{1} ℕ) = ℵ₀ := by simp
  have hn : #(ULift.{1} ℕ) ≤ #(Set.Iio (ω₁ : Ordinal.{0})) := by
    rw [hnat, hcard]
    exact Cardinal.aleph0_le_aleph 1
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hn
  let g (α : Set.Iio o) (n : ULift.{1} ℕ) := f α (e n)
  have hne (α β : Set.Iio o) (hab : α < β) : g α ≠ g β := by
    intro heq
    have hs : Set.range e ⊆ {ξ | f β ξ ≤ f α ξ} := by
      rintro ξ ⟨n, rfl⟩
      change f β (e n) ≤ f α (e n)
      exact le_of_eq (congrFun heq n).symm
    exact (Set.infinite_range_of_injective e.injective) ((h α β hab).subset hs)
  have hg : Function.Injective g := by
    intro α β hab
    rcases lt_trichotomy α β with hlt | heq | hgt
    · exact (hne α β hlt hab).elim
    · exact heq
    · exact (hne β α hgt hab.symm).elim
  apply Cardinal.lift_le.{1}.mp
  calc
    Cardinal.lift.{1} o.card = #(Set.Iio o) := (Cardinal.mk_Iio_ordinal o).symm
    _ ≤ #(ULift.{1} ℕ → Set.Iio (ω₁ : Ordinal.{0})) :=
      Cardinal.mk_le_of_injective hg
    _ = ℵ₁ ^ ℵ₀ := by simp [hcard]
    _ ≤ 𝔠 ^ ℵ₀ := by
      first
      | exact Cardinal.power_le_power_left Cardinal.aleph_one_le_continuum
      | exact Cardinal.power_le_power_right Cardinal.aleph_one_le_continuum
      | exact Cardinal.power_le_power Cardinal.aleph_one_le_continuum le_rfl
      | exact?
    _ = 𝔠 := Cardinal.continuum_power_aleph0
    _ = Cardinal.lift.{1} (𝔠 : Cardinal.{0}) := Cardinal.lift_continuum.symm

theorem OMA.solution : type_of% @OMA.S_mo_353944.main := by
  constructor
  · intro κ f h
    simpa using mo353944_bound κ.ord f h
  · intro f h heq
    have hh := mo353944_bound (ω_ 2) f h
    rw [Ordinal.card_omega, heq] at hh
    have hlt : (ℵ₁ : Cardinal.{0}) < ℵ_ 2 :=
      Cardinal.aleph_lt_aleph.mpr (by norm_num)
    exact (not_le_of_gt hlt) hh
