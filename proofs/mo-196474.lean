import OMAStatements.S_mo_196474

namespace OMA.P_mo_196474

noncomputable section

open OMA.S_mo_196474

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private abbrev R := ℤ_[3]
private abbrev K := ℚ_[3]
private abbrev ρ := (PadicInt.toZMod : R →+* ZMod 3)

private def integralEmbedding : (Fin 3 → R) →ₗ[R] (Fin 3 → K) :=
  LinearMap.pi fun i => (Algebra.linearMap R K).comp (LinearMap.proj i)

@[simp] private lemma integralEmbedding_apply (x : Fin 3 → R) (i : Fin 3) :
    integralEmbedding x i = (x i : K) := rfl

private def lattice (D : Submodule R (Fin 3 → R)) : Lattice 3 3 :=
  D.map integralEmbedding

private lemma mem_lattice {D : Submodule R (Fin 3 → R)} {x : Fin 3 → K} :
    x ∈ lattice D ↔ ∃ z ∈ D, ∀ i, (z i : K) = x i := by
  rw [lattice, Submodule.mem_map]
  simp only [funext_iff, integralEmbedding_apply]

/-- The inverse image of the diagonal line over the residue field. -/
private def line : Submodule R (Fin 3 → R) where
  carrier := {x | ∀ i, ρ (x i) = ρ (x 0)}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy i
    change ρ (x i + y i) = ρ (x 0 + y 0)
    rw [map_add, map_add, hx i, hy i]
  smul_mem' := by
    intro a x hx i
    change ρ (a * x i) = ρ (a * x 0)
    rw [map_mul, map_mul, hx i]

/-- The inverse image of the plane of residue vectors of coordinate sum zero. -/
private def plane : Submodule R (Fin 3 → R) where
  carrier := {x | ρ (x 0) + ρ (x 1) + ρ (x 2) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change ρ (x 0) + ρ (x 1) + ρ (x 2) = 0 at hx
    change ρ (y 0) + ρ (y 1) + ρ (y 2) = 0 at hy
    change ρ (x 0 + y 0) + ρ (x 1 + y 1) + ρ (x 2 + y 2) = 0
    simp only [map_add]
    rw [show (ρ (x 0) + ρ (y 0)) + (ρ (x 1) + ρ (y 1)) + (ρ (x 2) + ρ (y 2)) =
        (ρ (x 0) + ρ (x 1) + ρ (x 2)) + (ρ (y 0) + ρ (y 1) + ρ (y 2)) by ac_rfl,
      hx, hy, add_zero]
  smul_mem' := by
    intro a x hx
    change ρ (x 0) + ρ (x 1) + ρ (x 2) = 0 at hx
    change ρ (a * x 0) + ρ (a * x 1) + ρ (a * x 2) = 0
    simp only [map_mul, ← mul_add, hx, mul_zero]

@[simp] private lemma mem_line (x : Fin 3 → R) :
    x ∈ line ↔ ∀ i, ρ (x i) = ρ (x 0) := Iff.rfl

@[simp] private lemma mem_plane (x : Fin 3 → R) :
    x ∈ plane ↔ ρ (x 0) + ρ (x 1) + ρ (x 2) = 0 := Iff.rfl

private lemma one_mem_line : (fun _ => 1) ∈ line := by simp

private lemma one_mem_plane : (fun _ => 1) ∈ plane := by
  rw [mem_plane]
  simp only [map_one]
  decide

private lemma full_lattice (D : Submodule R (Fin 3 → R))
    (hD : ∀ x : Fin 3 → R, (3 : R) • x ∈ D) : Full (lattice D) := by
  refine ⟨by unfold lattice; infer_instance, ?_⟩
  apply top_unique
  rw [← (Pi.basisFun K (Fin 3)).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  have he : integralEmbedding ((3 : R) • Pi.single i 1) =
      (3 : K) • Pi.basisFun K (Fin 3) i := by
    ext j
    by_cases h : j = i <;> simp [Pi.basisFun_apply, h]
    exact PadicInt.coe_natCast 3
  have hm : integralEmbedding ((3 : R) • Pi.single i 1) ∈ lattice D :=
    Submodule.mem_map_of_mem (hD _)
  have hs := (Submodule.span K (lattice D : Set (Fin 3 → K))).smul_mem (3 : K)⁻¹
    (Submodule.subset_span hm)
  rw [he, ← mul_smul, inv_mul_cancel₀ (by norm_num : (3 : K) ≠ 0), one_smul] at hs
  exact hs

private lemma reduce_three : ρ (3 : R) = 0 := by
  rw [show (3 : R) = ((3 : ℕ) : R) by norm_num, map_natCast, ZMod.natCast_self]

private def scale (u : Fin 3 → Kˣ) (x : Fin 3 → K) : Fin 3 → K :=
  fun i => (u i : K) * x i

private lemma scale_inv_scale (u : Fin 3 → Kˣ) (x : Fin 3 → K) :
    scale (fun i => (u i)⁻¹) (scale u x) = x := by
  ext i
  simp [scale]

private lemma scale_scale_inv (u : Fin 3 → Kˣ) (x : Fin 3 → K) :
    scale u (scale (fun i => (u i)⁻¹) x) = x := by
  ext i
  simp [scale]

private lemma related_iff (u : Fin 3 → Kˣ) (A B : Lattice 3 3) :
    Related u A B ↔
      (∀ x ∈ A, scale u x ∈ B) ∧ (∀ x ∈ B, scale (fun i => (u i)⁻¹) x ∈ A) := by
  constructor
  · intro h
    refine ⟨fun x hx => (h x).mp hx, fun x hx => (h _).mpr ?_⟩
    change scale u (scale (fun i => (u i)⁻¹) x) ∈ B
    rwa [scale_scale_inv]
  · rintro ⟨h, hinv⟩ x
    change x ∈ A ↔ scale u x ∈ B
    refine ⟨h x, fun hx => ?_⟩
    simpa only [scale_inv_scale] using hinv _ hx

private def constantResidues (u : Fin 3 → Kˣ) : Prop :=
  ∃ a : Fin 3 → R, (∀ i, (a i : K) = (u i : K)) ∧ ∀ i, ρ (a i) = ρ (a 0)

private lemma integral_scale {D : Submodule R (Fin 3 → R)} {u : Fin 3 → Kˣ}
    (h : ∀ x ∈ lattice D, scale u x ∈ lattice D) {a z : Fin 3 → R}
    (ha : ∀ i, (a i : K) = (u i : K)) (hz : z ∈ D) :
    (fun i => a i * z i) ∈ D := by
  obtain ⟨w, hw, hcast⟩ :=
    mem_lattice.mp (h (integralEmbedding z)
      (mem_lattice.mpr ⟨z, hz, fun i => (integralEmbedding_apply z i).symm⟩))
  have he : w = fun i => a i * z i := by
    funext i
    apply Subtype.ext
    simpa only [scale, integralEmbedding_apply, ← ha i, ← PadicInt.coe_mul] using hcast i
  rwa [← he]

private lemma preserves_of_constantResidues {D : Submodule R (Fin 3 → R)} {u : Fin 3 → Kˣ}
    (hu : constantResidues u)
    (hD : ∀ (a z : Fin 3 → R), (∀ i, ρ (a i) = ρ (a 0)) → z ∈ D →
      (fun i => a i * z i) ∈ D) :
    ∀ x ∈ lattice D, scale u x ∈ lattice D := by
  obtain ⟨a, ha, hr⟩ := hu
  intro x hx
  obtain ⟨z, hz, hcast⟩ := mem_lattice.mp hx
  exact mem_lattice.mpr ⟨_, hD a z hr hz, fun i => by
    rw [PadicInt.coe_mul, ha i, hcast i]
    rfl⟩

private lemma preserves_line (u : Fin 3 → Kˣ) :
    (∀ x ∈ lattice line, scale u x ∈ lattice line) ↔ constantResidues u := by
  constructor
  · intro h
    have hm : (fun _ => 1) ∈ lattice line :=
      mem_lattice.mpr ⟨_, one_mem_line, fun _ => PadicInt.coe_one⟩
    obtain ⟨a, ha, hcast⟩ := mem_lattice.mp (h _ hm)
    exact ⟨a, fun i => by simpa [scale] using hcast i, (mem_line a).mp ha⟩
  · intro h
    refine preserves_of_constantResidues h ?_
    intro a z ha hz
    rw [mem_line] at hz ⊢
    intro i
    simp only [map_mul, ha i, hz i]

private def firstDifference : Fin 3 → R := ![1, -1, 0]
private def secondDifference : Fin 3 → R := ![1, 0, -1]

private lemma firstDifference_mem : firstDifference ∈ plane := by
  simp [firstDifference]

private lemma secondDifference_mem : secondDifference ∈ plane := by
  simp [secondDifference]

private lemma preserves_plane (u : Fin 3 → Kˣ) :
    (∀ x ∈ lattice plane, scale u x ∈ lattice plane) ↔ constantResidues u := by
  constructor
  · intro h
    have hm : (fun _ => 1) ∈ lattice plane :=
      mem_lattice.mpr ⟨_, one_mem_plane, fun _ => PadicInt.coe_one⟩
    obtain ⟨a, _, hcast⟩ := mem_lattice.mp (h _ hm)
    have ha : ∀ i, (a i : K) = (u i : K) := fun i => by simpa [scale] using hcast i
    have h₁ := (mem_plane _).mp (integral_scale h ha firstDifference_mem)
    have h₂ := (mem_plane _).mp (integral_scale h ha secondDifference_mem)
    have e₁ : ρ (a 0) = ρ (a 1) := by
      apply sub_eq_zero.mp
      simpa [firstDifference, sub_eq_add_neg] using h₁
    have e₂ : ρ (a 0) = ρ (a 2) := by
      apply sub_eq_zero.mp
      simpa [secondDifference, sub_eq_add_neg] using h₂
    refine ⟨a, ha, fun i => ?_⟩
    fin_cases i
    · rfl
    · exact e₁.symm
    · exact e₂.symm
  · intro h
    refine preserves_of_constantResidues h ?_
    intro a z ha hz
    rw [mem_plane] at hz ⊢
    simp only [map_mul, ha 1, ha 2, ← mul_add, hz, mul_zero]

/-- A preimage of `(1, -1, 0)` in the line lattice would have first coordinate
divisible by `3`, as would its image under the integral diagonal scaling. -/
private lemma not_related (u : Fin 3 → Kˣ) :
    ¬ Related u (lattice line) (lattice plane) := by
  intro h
  obtain ⟨hf, hb⟩ := (related_iff _ _ _).mp h
  have hOne : (fun _ => 1) ∈ lattice line :=
    mem_lattice.mpr ⟨_, one_mem_line, fun _ => PadicInt.coe_one⟩
  obtain ⟨a, _, ha⟩ := mem_lattice.mp (hf _ hOne)
  have ha₀ : (a 0 : K) = (u 0 : K) := by simpa [scale] using ha 0
  have hw : integralEmbedding firstDifference ∈ lattice plane :=
    Submodule.mem_map_of_mem firstDifference_mem
  obtain ⟨z, hz, hcast⟩ := mem_lattice.mp (hb _ hw)
  have hz₂ : z 2 = 0 := by
    apply PadicInt.coe_eq_zero.mp
    simpa [scale, firstDifference] using hcast 2
  have hz₀ : ρ (z 0) = 0 := by
    simpa [hz₂] using ((mem_line z).mp hz 2).symm
  have he : a 0 * z 0 = 1 := by
    apply Subtype.ext
    change ((a 0 * z 0 : R) : K) = (1 : K)
    rw [PadicInt.coe_mul, ha₀, hcast 0]
    simp [scale, firstDifference]
  have := congrArg ρ he
  simp [hz₀] at this

end

end OMA.P_mo_196474

open OMA.P_mo_196474 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_196474.main) := by
  intro h
  obtain ⟨u, hu⟩ := @h 3 ⟨by decide⟩ (by decide) 3 (lattice line) (lattice plane)
    (full_lattice line (fun x => by simp [reduce_three]))
    (full_lattice plane (fun x => by simp [reduce_three]))
    (fun u => by simp only [related_iff, preserves_line, preserves_plane])
  exact not_related u hu
