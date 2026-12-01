import OMAStatements.S_mo_124540

open LinearMap OMA.S_mo_124540

/- adapted from `isColimitCokernelOfExact` in mo-334427.lean -/
private theorem cokernel_factorization {K A B W : Type} [Field K]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup W] [Module K W] (d : A →ₗ[K] B) (g : B →ₗ[K] W)
    (h : g ∘ₗ d = 0) :
    ∃! u : (B ⧸ d.range) →ₗ[K] W, u ∘ₗ d.range.mkQ = g := by
  let u := d.range.liftQ g (range_le_ker_iff.mpr h)
  have hu : u ∘ₗ d.range.mkQ = g := Submodule.liftQ_mkQ _ _ _
  exact ⟨u, hu, fun v hv => d.range.linearMap_qext (hv.trans hu.symm)⟩

theorem OMA.solution : type_of% @OMA.S_mo_124540.main := by
  intro K P E _ _ _ _ V _ _ s t f W _ _
  constructor
  · intro a
    have memKernel (x : ∀ v, V v) :
        x ∈ (constraints s t f).ker ↔ ∀ e, f e (x (s e)) = x (t e) := by
      simp only [LinearMap.mem_ker, funext_iff, constraints, LinearMap.pi_apply,
        LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.proj_apply, Pi.zero_apply,
        sub_eq_zero]
    constructor
    · intro ha
      let u := (LinearMap.pi a).codRestrict (constraints s t f).ker fun x =>
        (memKernel _).2 fun e => LinearMap.congr_fun (ha e) x
      refine ⟨u, fun _ => rfl, ?_⟩
      intro g hg
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      funext v
      exact LinearMap.congr_fun (hg v) x
    · rintro ⟨u, hu, _⟩ e
      apply LinearMap.ext
      intro x
      have hcoord (v : P) : (u x : ∀ v, V v) v = a v x :=
        LinearMap.congr_fun (hu v) x
      simpa only [LinearMap.comp_apply, hcoord] using (memKernel _).mp (u x).2 e
  · intro b
    let _ : DecidableEq E := Classical.decEq E
    have relationSingle (e : E) (x : V (s e)) :
        relations s t f (Pi.single e x) =
          single K V (s e) x - single K V (t e) (f e x) := by
      let columns : ∀ e, V (s e) →ₗ[K] (∀ v, V v) :=
        fun e => single K V (s e) - single K V (t e) ∘ₗ f e
      change lsum K (fun e => V (s e)) K columns (Pi.single e x) = _
      rw [lsum_piSingle]
      rfl
    constructor
    · intro hb
      let B : (∀ v, V v) →ₗ[K] W := lsum K V K b
      have hB (v : P) (x : V v) : B (single K V v x) = b v x :=
        lsum_piSingle K V K b v x
      have hzero : B ∘ₗ relations s t f = 0 := by
        apply LinearMap.pi_ext
        intro e x
        simp only [LinearMap.comp_apply, relationSingle, map_sub, LinearMap.zero_apply,
          sub_eq_zero, hB]
        exact (LinearMap.congr_fun (hb e) x).symm
      obtain ⟨u, hu, huniq⟩ := cokernel_factorization (relations s t f) B hzero
      refine ⟨u, ?_, ?_⟩
      · intro v
        apply LinearMap.ext
        intro x
        exact (LinearMap.congr_fun hu (single K V v x)).trans (hB v x)
      · intro g hg
        apply huniq g
        apply LinearMap.pi_ext
        intro v x
        exact (LinearMap.congr_fun (hg v) x).trans (hB v x).symm
    · rintro ⟨u, hu, _⟩ e
      apply LinearMap.ext
      intro x
      have h := LinearMap.congr_fun (range_mkQ_comp (relations s t f)) (Pi.single e x)
      rw [LinearMap.comp_apply, relationSingle, map_sub, LinearMap.zero_apply, sub_eq_zero] at h
      have hcoord (v : P) (y : V v) :
          u ((relations s t f).range.mkQ (single K V v y)) = b v y :=
        LinearMap.congr_fun (hu v) y
      simpa only [LinearMap.comp_apply, hcoord] using (congrArg (fun z => u z) h).symm
