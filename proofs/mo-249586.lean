import OMAStatements.S_mo_249586

open OMA.S_mo_249586

private def surfaceMap {g : ℕ} {A : Type*} [CommGroup A]
    (f : Generator g → A) : SurfaceGroup g →* A :=
  PresentedGroup.toGroup (f := f) (by
    intro r hr
    rw [Set.mem_singleton_iff.mp hr]
    unfold surfaceRelator
    rw [map_list_prod, List.map_ofFn]
    have h : (fun i : Fin g =>
        (FreeGroup.lift f) (FreeGroup.of ((0 : Fin 2), i) *
          FreeGroup.of ((1 : Fin 2), i) * (FreeGroup.of ((0 : Fin 2), i))⁻¹ *
          (FreeGroup.of ((1 : Fin 2), i))⁻¹)) = fun _ => 1 := by
      funext i
      simp [mul_comm, mul_assoc, mul_left_comm]
    simp only [Function.comp_def]
    rw [h]
    simp)

@[simp] private lemma surfaceMap_of {g : ℕ} {A : Type*} [CommGroup A]
    (f : Generator g → A) (a : Generator g) :
    surfaceMap f (PresentedGroup.of a) = f a :=
  PresentedGroup.toGroup.of _

private def coordinate {g : ℕ} (a : Generator g) :
    SurfaceGroup g →* Multiplicative ℤ :=
  surfaceMap fun i => Multiplicative.ofAdd (if i = a then 1 else 0)

private lemma surface_infinite (g : ℕ) (hg : 2 ≤ g) :
    Set.Infinite {x : SurfaceGroup g | Primitive x} := by
  let i : Fin g := ⟨0, by omega⟩
  let a : Generator g := (0, i)
  let b : Generator g := (1, i)
  have hab : a ≠ b := by
    intro h
    have hh := congrArg Prod.fst h
    exact (by decide : (0 : Fin 2) ≠ 1) hh
  let x : ℕ → SurfaceGroup g := fun k => PresentedGroup.of a * PresentedGroup.of b ^ k
  have ha (k : ℕ) : coordinate a (x k) = Multiplicative.ofAdd 1 := by
    simp [coordinate, x, Ne.symm hab]
  have hb (k : ℕ) : coordinate b (x k) = Multiplicative.ofAdd (k : ℤ) := by
    simp [coordinate, x, hab, ← ofAdd_nsmul]
  have hinj : Function.Injective x := by
    intro k l h
    have hh := congrArg (coordinate b) h
    rw [hb, hb] at hh
    have hkl : (k : ℤ) = (l : ℤ) := congrArg Multiplicative.toAdd hh
    exact_mod_cast hkl
  have hprim (k : ℕ) : Primitive (x k) := by
    intro y n hn hy
    have hh := congrArg (coordinate a) hy
    rw [map_pow, ha] at hh
    have hz : (n : ℤ) * (coordinate a y).toAdd = 1 := by
      simpa [nsmul_eq_mul] using congrArg Multiplicative.toAdd hh
    have ha := congrArg Int.natAbs hz
    rw [Int.natAbs_mul, Int.natAbs_natCast] at ha
    have hd : n ∣ 1 := ⟨(coordinate a y).toAdd.natAbs, ha.symm⟩
    have := Nat.dvd_one.mp hd
    omega
  exact (Set.infinite_range_of_injective hinj).mono (by rintro _ ⟨k, rfl⟩; exact hprim k)

private lemma surface_rank_lower (g n : ℕ) (f : Fin n → SurfaceGroup g)
    (hf : Subgroup.closure (Set.range f) = ⊤) : 2 * g ≤ n := by
  classical
  let V := Generator g → ℚ
  let e := Pi.basisFun ℚ (Generator g)
  let q : SurfaceGroup g →* Multiplicative V := surfaceMap fun a => Multiplicative.ofAdd (e a)
  let L : (Fin n → ℚ) →ₗ[ℚ] V :=
    (Pi.basisFun ℚ (Fin n)).constr ℚ fun i => (q (f i)).toAdd
  have hall (x : SurfaceGroup g) : (q x).toAdd ∈ L.range := by
    have hx : x ∈ Subgroup.closure (Set.range f) := by rw [hf]; trivial
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact ⟨Pi.basisFun ℚ (Fin n) i, by simp [L]⟩
    | one => simp
    | mul x y hx hy ihx ihy => simpa using L.range.add_mem ihx ihy
    | inv x hx ihx => simpa using L.range.neg_mem ihx
  have ht : L.range = ⊤ := by
    apply top_unique
    rw [← e.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    simpa [q] using hall (PresentedGroup.of a)
  have h := L.finrank_range_le
  rw [ht, finrank_top] at h
  change Module.finrank ℚ (Generator g → ℚ) ≤ Module.finrank ℚ (Fin n → ℚ) at h
  simpa [Module.finrank_fintype_fun_eq_card, Fintype.card_prod] using h

theorem OMA.solution : type_of% @OMA.S_mo_249586.main := by
  intro g hg
  refine ⟨surface_infinite g hg, ?_, ?_⟩
  · have hc : Fintype.card (Generator g) = 2 * g := by
      simp [Fintype.card_prod]
    let e : Fin (2 * g) ≃ Generator g := (Fintype.equivFinOfCardEq hc).symm
    refine ⟨PresentedGroup.of ∘ e, ?_⟩
    rw [Set.range_comp, e.surjective.range_eq, Set.image_univ]
    exact PresentedGroup.closure_range_of _
  · intro n hn
    obtain ⟨f, hf⟩ := hn
    exact surface_rank_lower g n f hf
