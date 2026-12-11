import OMAStatements.S_mo_249816

open scoped TensorProduct OMA.S_mo_249816
open OMA.S_mo_249816

noncomputable section

namespace OMA.LoopProof

universe u v w

section Derived

variable {L : Type u} [LieRing L]

def brackets (s : Set L) : Set L :=
  {z | ∃ x ∈ s, ∃ y ∈ s, ⁅x, y⁆ = z}

def words (s : Set L) : ℕ → Set L
  | 0 => s
  | n + 1 => brackets (words s n)

theorem words_mono {s t : Set L} (h : s ⊆ t) (n : ℕ) : words s n ⊆ words t n := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rintro z ⟨x, hx, y, hy, rfl⟩
    exact ⟨x, ih hx, y, ih hy, rfl⟩

variable {R : Type v} [CommRing R] [LieAlgebra R L]

theorem bracket_mem {s t : Set L} {P : Submodule R L}
    (h : ∀ x ∈ s, ∀ y ∈ t, ⁅x, y⁆ ∈ P)
    {x y : L} (hx : x ∈ Submodule.span R s) (hy : y ∈ Submodule.span R t) :
    ⁅x, y⁆ ∈ P := by
  refine Submodule.span_induction₂ (p := fun x y _ _ => ⁅x, y⁆ ∈ P)
    (fun x y hx hy => h x hx y hy) (fun y _ => ?_) (fun x _ => ?_) ?_ ?_ ?_ ?_ hx hy
  · rw [zero_lie]
    exact P.zero_mem
  · rw [lie_zero]
    exact P.zero_mem
  · intro x y z _ _ _ hx hy
    rw [add_lie]
    exact P.add_mem hx hy
  · intro x y z _ _ _ hy hz
    rw [lie_add]
    exact P.add_mem hy hz
  · intro r x y _ _ hxy
    rw [smul_lie]
    exact P.smul_mem r hxy
  · intro r x y _ _ hxy
    rw [lie_smul]
    exact P.smul_mem r hxy

theorem span_brackets (s : Set L) :
    Submodule.span R (brackets (Submodule.span R s : Set L)) =
      Submodule.span R (brackets s) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro z ⟨x, hx, y, hy, rfl⟩
    apply bracket_mem (P := Submodule.span R (brackets s)) _ hx hy
    exact fun a ha b hb => Submodule.subset_span ⟨a, ha, b, hb, rfl⟩
  · apply Submodule.span_le.mpr
    rintro z ⟨x, hx, y, hy, rfl⟩
    exact Submodule.subset_span ⟨x, Submodule.subset_span hx, y, Submodule.subset_span hy, rfl⟩

variable {A : Type w} [LieRing A] [LieAlgebra R A]

theorem image_brackets (f : A →ₗ⁅R⁆ L) (s : Set A) :
    f '' brackets s = brackets (f '' s) := by
  ext z
  constructor
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨f x, ⟨x, hx, rfl⟩, f y, ⟨y, hy, rfl⟩, (f.map_lie ..).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨⁅x, y⁆, ⟨x, hx, y, hy, rfl⟩, f.map_lie ..⟩

def series (f : A →ₗ⁅R⁆ L) (n : ℕ) : Submodule R L :=
  (LieAlgebra.derivedSeries R A n).toSubmodule.map f.toLinearMap

theorem series_succ (f : A →ₗ⁅R⁆ L) (n : ℕ) :
    series f (n + 1) = Submodule.span R (brackets (series f n : Set L)) := by
  unfold series
  rw [LieAlgebra.derivedSeries_def R A (n + 1), LieAlgebra.derivedSeriesOfIdeal_succ,
    ← LieAlgebra.derivedSeries_def]
  rw [show (⁅LieAlgebra.derivedSeries R A n, LieAlgebra.derivedSeries R A n⁆ :
    LieIdeal R A).toSubmodule = Submodule.span R
      (brackets (LieAlgebra.derivedSeries R A n : Set A)) from
    LieSubmodule.lieIdeal_oper_eq_linear_span' _ _]
  rw [Submodule.map_span]
  exact congrArg (Submodule.span R) (image_brackets f _)

theorem series_words (f : A →ₗ⁅R⁆ L) {s : Set L}
    (hs : Submodule.span R s = LinearMap.range f.toLinearMap) (n : ℕ) :
    series f n = Submodule.span R (words s n) := by
  induction n with
  | zero =>
    rw [series, LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_zero]
    exact (Submodule.map_top _).trans hs.symm
  | succ n ih =>
    rw [series_succ, ih, span_brackets]
    rfl

theorem solvable_words (f : A →ₗ⁅R⁆ L) (hf : Function.Injective f) {s : Set L}
    (hs : Submodule.span R s = LinearMap.range f.toLinearMap) :
    LieAlgebra.IsSolvable A ↔ ∃ n, words s n ⊆ ({0} : Set L) := by
  rw [LieAlgebra.isSolvable_iff R A]
  apply exists_congr
  intro n
  have he : series f n = ⊥ ↔ LieAlgebra.derivedSeries R A n = ⊥ := by
    constructor
    · intro h
      apply le_antisymm ?_ bot_le
      intro x hx
      have hm : f x ∈ series f n := ⟨x, hx, rfl⟩
      rw [h, Submodule.mem_bot] at hm
      have hx0 : x = 0 := hf (hm.trans f.map_zero.symm)
      rw [hx0]
      exact LieSubmodule.zero_mem _
    · intro h
      simp [series, h]
  rw [← he, series_words f hs, eq_bot_iff, Submodule.span_le]
  rfl

theorem solvable_subalgebra (S : LieSubalgebra R L) {s : Set L}
    (hs : Submodule.span R s = S.toSubmodule) :
    LieAlgebra.IsSolvable S ↔ ∃ n, words s n ⊆ ({0} : Set L) := by
  apply solvable_words S.incl Subtype.val_injective
  rw [hs]
  ext x
  exact ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.property⟩

theorem span_carrier
    (T : LieSubalgebra R L) : Submodule.span R (T : Set L) = T.toSubmodule :=
  le_antisymm (Submodule.span_le.mpr (fun _ hx => hx)) Submodule.subset_span

end Derived

section Extension

variable {V : Type u} [LieRing V] [LieAlgebra F V]

def powerSub (T : LieSubalgebra F V) : LieSubalgebra O V where
  toSubmodule :=
    { carrier := T
      zero_mem' := T.zero_mem
      add_mem' := T.add_mem
      smul_mem' := fun r _ hx => T.smul_mem (algebraMap O F r) hx }
  lie_mem' := T.lie_mem

theorem span_field (S : LieSubalgebra O V) :
    (fieldSpan S).toSubmodule = Submodule.span F (S : Set V) := by
  let T : LieSubalgebra F V :=
    { toSubmodule := Submodule.span F (S : Set V)
      lie_mem' := fun hx hy => bracket_mem (P := Submodule.span F (S : Set V))
        (fun x hx y hy => Submodule.subset_span (S.lie_mem hx hy)) hx hy }
  apply le_antisymm
  · have h : fieldSpan S ≤ T := LieSubalgebra.lieSpan_le.mpr Submodule.subset_span
    exact h
  · exact Submodule.span_le.mpr LieSubalgebra.subset_lieSpan

theorem solvable_field (S : LieSubalgebra O V) :
    LieAlgebra.IsSolvable (fieldSpan S) ↔ LieAlgebra.IsSolvable S :=
  (solvable_subalgebra (fieldSpan S) (span_field S).symm).trans
    (solvable_subalgebra S (span_carrier S)).symm

theorem solvable_power (T : LieSubalgebra F V) :
    LieAlgebra.IsSolvable (powerSub T) ↔ LieAlgebra.IsSolvable T :=
  (solvable_subalgebra (powerSub T) (span_carrier (powerSub T))).trans
    (solvable_subalgebra T (span_carrier T)).symm

theorem maximal_field (S : LieSubalgebra O V) :
    Maximal (fun T : LieSubalgebra O V => LieAlgebra.IsSolvable T) S ↔
      LieAlgebra.IsSolvable S ∧
        ∀ T : LieSubalgebra F V, LieAlgebra.IsSolvable T →
          (S : Set V) ⊆ T → (T : Set V) ⊆ S := by
  rw [maximal_iff]
  constructor
  · rintro ⟨hS, hmax⟩
    refine ⟨hS, fun T hT hST => ?_⟩
    have he : S = powerSub T := hmax ((solvable_power T).mpr hT) hST
    exact he.ge
  · rintro ⟨hS, hmax⟩
    refine ⟨hS, fun T hT hST => le_antisymm hST ?_⟩
    have hin : (T : Set V) ⊆ fieldSpan T := LieSubalgebra.subset_lieSpan
    exact fun x hx => hmax _ ((solvable_field T).mpr hT) (fun _ hy => hin (hST hy)) (hin hx)

def uniformizer : F := algebraMap O F PowerSeries.X

theorem uniformizer_ne_zero : uniformizer ≠ 0 :=
  fun h => PowerSeries.X_ne_zero ((IsFractionRing.injective O F) (h.trans (map_zero _).symm))

theorem finite_field_eq_bot (S : LieSubalgebra O V) (hfin : Module.Finite O S)
    (hclosed : (fieldSpan S : Set V) ⊆ S) : S.toSubmodule = ⊥ := by
  let J : Ideal O := IsLocalRing.maximalIdeal O
  have hX : (PowerSeries.X : O) ∈ J := by
    apply (IsLocalRing.mem_maximalIdeal _).mpr
    intro h
    simpa using PowerSeries.isUnit_constantCoeff _ h
  apply Submodule.eq_bot_of_le_smul_of_le_jacobson_bot J S.toSubmodule
    (Module.Finite.iff_fg.mp hfin) _ (IsLocalRing.maximalIdeal_le_jacobson ⊥)
  intro x hx
  have hx' : uniformizer⁻¹ • x ∈ S :=
    hclosed ((fieldSpan S).smul_mem _ (LieSubalgebra.subset_lieSpan hx))
  have hm : (PowerSeries.X : O) • (uniformizer⁻¹ • x) ∈ J • S.toSubmodule :=
    Submodule.smul_mem_smul hX hx'
  change uniformizer • (uniformizer⁻¹ • x) ∈ J • S.toSubmodule at hm
  simpa only [smul_smul, mul_inv_cancel₀ uniformizer_ne_zero, one_smul] using hm

def line (x : V) : LieSubalgebra F V where
  toSubmodule := Submodule.span F {x}
  lie_mem' := by
    intro a b ha hb
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp ha
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hb
    simp [smul_lie, lie_smul]

theorem solvable_line (x : V) : LieAlgebra.IsSolvable (line x) := by
  apply (solvable_subalgebra (line x) (s := {x}) rfl).mpr
  use 1
  rintro z ⟨a, ha, b, hb, rfl⟩
  have ea : a = x := ha
  have eb : b = x := hb
  simp [ea, eb]

theorem solvable_subsingleton [Subsingleton V] (S : LieSubalgebra O V) :
    LieAlgebra.IsSolvable S :=
  (solvable_subalgebra S (span_carrier S)).mpr ⟨0, fun x _ => Subsingleton.elim x 0⟩

theorem eq_of_subsingleton [Subsingleton V] (S T : LieSubalgebra O V) : S = T :=
  le_antisymm (fun x _ => (Subsingleton.elim x 0).symm ▸ T.zero_mem)
    (fun x _ => (Subsingleton.elim x 0).symm ▸ S.zero_mem)

theorem maximal_finite (S : LieSubalgebra O V) (hfin : Module.Finite O S) :
    Maximal (fun T : LieSubalgebra O V => LieAlgebra.IsSolvable T) S ↔ Subsingleton V := by
  constructor
  · intro hm
    obtain ⟨hS, hmax⟩ := (maximal_field S).mp hm
    have hclosed : (fieldSpan S : Set V) ⊆ S :=
      hmax _ ((solvable_field S).mpr hS) LieSubalgebra.subset_lieSpan
    have hbot := finite_field_eq_bot S hfin hclosed
    have hzero : ∀ x : V, x = 0 := by
      intro x
      have hsub : (S : Set V) ⊆ line x := by
        intro y hy
        change y ∈ S.toSubmodule at hy
        rw [hbot, Submodule.mem_bot] at hy
        exact hy.symm ▸ (line x).zero_mem
      have hx : x ∈ S.toSubmodule :=
        hmax (line x) (solvable_line x) hsub (Submodule.mem_span_singleton_self x)
      rwa [hbot, Submodule.mem_bot] at hx
    exact ⟨fun x y => (hzero x).trans (hzero y).symm⟩
  · intro h
    exact maximal_iff.mpr ⟨solvable_subsingleton S, fun T _ _ => eq_of_subsingleton S T⟩

end Extension

section Loop
variable {𝔤 : Type u} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]

theorem solvable_uniformizer (I : LieSubalgebra O (Loop 𝔤))
    (hI : ∀ x : 𝔤, (uniformizer ⊗ₜ[ℂ] x : Loop 𝔤) ∈ I) :
    LieAlgebra.IsSolvable I ↔ LieAlgebra.IsSolvable (Loop 𝔤) := by
  have ht : ∀ a : F, ∀ x : 𝔤, a ⊗ₜ[ℂ] x ∈ fieldSpan I := by
    intro a x
    have h := (fieldSpan I).smul_mem (a * uniformizer⁻¹) (LieSubalgebra.subset_lieSpan (hI x))
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_assoc, inv_mul_cancel₀ uniformizer_ne_zero,
      mul_one] at h
    exact h
  have htop : (fieldSpan I).toSubmodule = ⊤ := by
    apply top_unique
    suffices h : ∀ t : Loop 𝔤, t ∈ (fieldSpan I).toSubmodule from fun t _ => h t
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact (fieldSpan I).zero_mem
    | tmul a x => exact ht a x
    | add x y hx hy => exact (fieldSpan I).add_mem hx hy
  have hs : Submodule.span F (I : Set (Loop 𝔤)) =
      LinearMap.range (LieHom.id : Loop 𝔤 →ₗ⁅F⁆ Loop 𝔤).toLinearMap := by
    rw [← span_field, htop]
    exact (LinearMap.range_id).symm
  exact (solvable_subalgebra I (span_carrier I)).trans
    (solvable_words (LieHom.id : Loop 𝔤 →ₗ⁅F⁆ Loop 𝔤) (fun _ _ h => h) hs).symm

end Loop
end OMA.LoopProof

theorem OMA.solution : type_of% @OMA.S_mo_249816.main := by
  intro 𝔤 _ _
  constructor
  · intro S
    refine ⟨OMA.LoopProof.span_field S, OMA.LoopProof.solvable_field S,
      OMA.LoopProof.maximal_field S, fun hfin => ⟨OMA.LoopProof.maximal_finite S hfin, ?_⟩⟩
    intro hmax T
    let := (OMA.LoopProof.maximal_finite S hfin).mp hmax
    exact OMA.LoopProof.eq_of_subsingleton S T
  · exact OMA.LoopProof.solvable_uniformizer
