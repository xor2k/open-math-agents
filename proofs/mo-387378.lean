import OMAStatements.S_mo_387378
open OMA.S_mo_387378
open Submodule
open scoped InnerProductSpace

lemma mo387378_orthogonal_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (K : Submodule ℂ E) {x : E}
    (hx : x ∈ K) (ho : x ∈ Kᗮ) : x = 0 :=
  inner_self_eq_zero.mp ((Submodule.mem_orthogonal K x).mp ho x hx)

section

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

lemma mo387378_remainder (K : Submodule ℂ E) (x : E) :
    x - (K.orthogonalProjectionOnto x : E) ∈ Kᗮ := by
  apply (Submodule.mem_orthogonal' K _).mpr
  intro u hu
  rw [inner_sub_left]
  exact sub_eq_zero.mpr
    (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right ⟨u, hu⟩ x).symm

lemma mo387378_projection_fix (K : Submodule ℂ E) (x : K) :
    K.orthogonalProjectionOnto (x : E) = x := by
  apply Subtype.ext
  exact (sub_eq_zero.mp (mo387378_orthogonal_zero K
    (K.sub_mem x.property (K.orthogonalProjectionOnto (x : E)).property)
    (mo387378_remainder K (x : E)))).symm

lemma mo387378_projection_ker (K : Submodule ℂ E) :
    LinearMap.ker Kᗮ.orthogonalProjectionOnto.toLinearMap = K :=
  Submodule.ker_orthogonalProjectionOnto.trans (Submodule.orthogonal_orthogonal K)

noncomputable def mo387378_quotient_equiv (K : Submodule ℂ E) :
    (E ⧸ K) ≃ₗ[ℂ] Kᗮ := by
  let P := Kᗮ.orthogonalProjectionOnto.toLinearMap
  have hP : P.ker = K := mo387378_projection_ker K
  let L := K.liftQ P hP.ge
  refine LinearEquiv.ofBijective L ⟨?_, ?_⟩
  · apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro z hz
    obtain ⟨x, rfl⟩ := K.mkQ_surjective z
    have hx : x ∈ P.ker := by
      change P x = 0
      exact LinearMap.mem_ker.mp hz
    have hxK : x ∈ K := hP ▸ hx
    have hz0 : K.mkQ x = 0 :=
      LinearMap.mem_ker.mp (show x ∈ K.mkQ.ker by simpa only [Submodule.ker_mkQ] using hxK)
    rw [hz0]
    exact Submodule.zero_mem _
  · intro y
    exact ⟨K.mkQ (y : E), mo387378_projection_fix Kᗮ y⟩

lemma mo387378_quotient_equiv_apply (K : Submodule ℂ E) (x : E) :
    mo387378_quotient_equiv K (K.mkQ x) = Kᗮ.orthogonalProjectionOnto x := rfl

lemma mo387378_project_map (K : Submodule ℂ E) (S : Submodule ℂ F)
    (A : E →ₗ[ℂ] F) (hA : K ≤ S.comap A) (x : E) :
    Sᗮ.orthogonalProjectionOnto (A x) =
      Sᗮ.orthogonalProjectionOnto (A (Kᗮ.orthogonalProjectionOnto x : E)) := by
  have hx : x - (Kᗮ.orthogonalProjectionOnto x : E) ∈ K := by
    simpa only [Submodule.orthogonal_orthogonal] using mo387378_remainder Kᗮ x
  have hAx : A (x - (Kᗮ.orthogonalProjectionOnto x : E)) ∈ S := hA hx
  have hzero : Sᗮ.orthogonalProjectionOnto
      (A (x - (Kᗮ.orthogonalProjectionOnto x : E))) = 0 := by
    apply (LinearMap.mem_ker (f := Sᗮ.orthogonalProjectionOnto.toLinearMap)).mp
    rwa [mo387378_projection_ker]
  rw [map_sub, map_sub] at hzero
  exact sub_eq_zero.mp hzero

lemma mo387378_compressed_adjoint (K : Submodule ℂ E) (S : Submodule ℂ F)
    (A : E →ₗ[ℂ] F) (hA : K ≤ S.comap A) (y : Sᗮ) :
    (((Sᗮ.orthogonalProjectionOnto.toLinearMap ∘ₗ A ∘ₗ Kᗮ.subtype).adjoint y :
      Kᗮ) : E) = A.adjoint (y : F) := by
  let D := Sᗮ.orthogonalProjectionOnto.toLinearMap ∘ₗ A ∘ₗ Kᗮ.subtype
  have hy : A.adjoint (y : F) ∈ Kᗮ := by
    apply (Submodule.mem_orthogonal K _).mpr
    intro u hu
    rw [LinearMap.adjoint_inner_right]
    exact (Submodule.mem_orthogonal S (y : F)).mp y.property (A u) (hA hu)
  let z : Kᗮ := ⟨A.adjoint (y : F), hy⟩
  have hinner (u : Kᗮ) : ⟪u, D.adjoint y⟫_ℂ = ⟪u, z⟫_ℂ := by
    rw [LinearMap.adjoint_inner_right]
    calc
      ⟪D u, y⟫_ℂ = ⟪A (u : E), (y : F)⟫_ℂ :=
        Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right y (A (u : E))
      _ = ⟪(u : E), A.adjoint (y : F)⟫_ℂ :=
        (LinearMap.adjoint_inner_right A (u : E) (y : F)).symm
      _ = ⟪u, z⟫_ℂ := rfl
  have hz : D.adjoint y - z = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [inner_sub_right, hinner, sub_self]
  exact congrArg Subtype.val (sub_eq_zero.mp hz)

lemma mo387378_adjoint_zero (p : F →ₗ[ℂ] E) (x : E) :
    p.adjoint x = 0 ↔ x ∈ p.rangeᗮ := by
  rw [Submodule.mem_orthogonal]
  constructor
  · intro h u hu
    obtain ⟨v, rfl⟩ := hu
    rw [← LinearMap.adjoint_inner_right, h, inner_zero_right]
  · intro h
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [LinearMap.adjoint_inner_right]
    exact h _ ⟨p.adjoint x, rfl⟩

lemma mo387378_laplacian_zero (d : E →ₗ[ℂ] F) (p : G →ₗ[ℂ] E) (x : E) :
    ((d.adjoint ∘ₗ d) + (p ∘ₗ p.adjoint)) x = 0 ↔
      d x = 0 ∧ p.adjoint x = 0 := by
  constructor
  · intro h
    have hre := congrArg (fun z : E => (⟪x, z⟫_ℂ).re) h
    simp only [LinearMap.add_apply, LinearMap.comp_apply, inner_add_right, Complex.add_re,
      inner_zero_right, Complex.zero_re] at hre
    rw [LinearMap.adjoint_inner_right, ← LinearMap.adjoint_inner_left p] at hre
    simp only [inner_self_eq_norm_sq_to_K] at hre
    change (Complex.ofReal ‖d x‖ ^ 2).re + (Complex.ofReal ‖p.adjoint x‖ ^ 2).re = 0 at hre
    simp only [← Complex.ofReal_pow, Complex.ofReal_re] at hre
    have hd : ‖d x‖ = 0 := by nlinarith [sq_nonneg ‖p.adjoint x‖]
    have hp : ‖p.adjoint x‖ = 0 := by nlinarith [sq_nonneg ‖d x‖]
    exact ⟨norm_eq_zero.mp hd, norm_eq_zero.mp hp⟩
  · rintro ⟨hd, hp⟩
    simp [hd, hp]

lemma mo387378_harmonic (d : E →ₗ[ℂ] F) (p : G →ₗ[ℂ] E)
    (hdp : d ∘ₗ p = 0) (x : E) (hx : d x = 0) :
    ∃! y : E, ((d.adjoint ∘ₗ d) + (p ∘ₗ p.adjoint)) y = 0 ∧ x - y ∈ p.range := by
  let r : p.range := p.range.orthogonalProjectionOnto x
  let y : E := x - (r : E)
  have hy : y ∈ p.rangeᗮ := mo387378_remainder p.range x
  have hry : x - y ∈ p.range := by
    dsimp [y]
    rw [sub_sub_cancel]
    exact r.property
  have hrd : d (r : E) = 0 := by
    obtain ⟨v, hv⟩ := r.property
    rw [← hv]
    exact LinearMap.congr_fun hdp v
  have hyd : d y = 0 := by
    simp [y, hx, hrd]
  refine ⟨y, ⟨(mo387378_laplacian_zero d p y).mpr
    ⟨hyd, (mo387378_adjoint_zero p y).mpr hy⟩, hry⟩, ?_⟩
  rintro z ⟨hz, hrz⟩
  have hzo : z ∈ p.rangeᗮ :=
    (mo387378_adjoint_zero p z).mp ((mo387378_laplacian_zero d p z).mp hz).2
  have hzr : z - y ∈ p.range := by
    have heq : z - y = (x - y) - (x - z) := by abel
    rw [heq]
    exact p.range.sub_mem hry hrz
  exact sub_eq_zero.mp (mo387378_orthogonal_zero p.range hzr (p.rangeᗮ.sub_mem hzo hy))

end

theorem OMA.solution : type_of% @OMA.S_mo_387378.main := by
  intro V _ _ _ Q W hQQ hW
  have hcomp (i : ℕ) : compressedDiff Q W (i + 1) ∘ₗ compressedDiff Q W i = 0 := by
    apply LinearMap.ext
    intro x
    change (W (i + 1 + 1))ᗮ.orthogonalProjectionOnto
      (Q (i + 1) ((W (i + 1))ᗮ.orthogonalProjectionOnto (Q i (x : V i)) : V (i + 1))) = 0
    rw [← mo387378_project_map (W (i + 1)) (W (i + 1 + 1)) (Q (i + 1))
      (hW (i + 1)) (Q i (x : V i))]
    have hzero : Q (i + 1) (Q i (x : V i)) = 0 := LinearMap.congr_fun (hQQ i) (x : V i)
    rw [hzero, map_zero]
  have hin (i : ℕ) : compressedDiff Q W i ∘ₗ incomingDiff Q W i = 0 := by
    cases i with
    | zero => simp [incomingDiff]
    | succ i => exact hcomp i
  refine ⟨fun i => mo387378_quotient_equiv (W i), ?_, ?_, ?_, hin, ?_⟩
  · exact fun i x => mo387378_quotient_equiv_apply (W i) x
  · intro i z
    obtain ⟨x, rfl⟩ := (W i).mkQ_surjective z
    change mo387378_quotient_equiv (W (i + 1)) ((W (i + 1)).mkQ (Q i x)) =
      compressedDiff Q W i (mo387378_quotient_equiv (W i) ((W i).mkQ x))
    rw [mo387378_quotient_equiv_apply, mo387378_quotient_equiv_apply]
    exact mo387378_project_map (W i) (W (i + 1)) (Q i) (hW i) x
  · exact fun i y => mo387378_compressed_adjoint (W i) (W (i + 1)) (Q i) (hW i) y
  · intro i x hx
    exact mo387378_harmonic (compressedDiff Q W i) (incomingDiff Q W i) (hin i) x hx
