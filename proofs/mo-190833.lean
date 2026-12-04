import OMAStatements.S_mo_190833

open OMA.S_mo_190833

universe u v w

lemma oma190833_diag_one {G : Type u} {M : Type v} {N : Type w}
    [Group G] [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
    (a : Representation ℚ G M) (b : Representation ℚ G N) (t : T M N) :
    diag a b 1 t = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul m n => simp [diag]
  | add x y hx hy => simp [map_add, hx, hy]

lemma oma190833_diag_mul {G : Type u} {M : Type v} {N : Type w}
    [Group G] [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
    (a : Representation ℚ G M) (b : Representation ℚ G N) (g k : G) (t : T M N) :
    diag a b (g * k) t = diag a b g (diag a b k t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul m n => simp [diag, map_mul, Module.End.mul_apply]
  | add x y hx hy => simp [map_add, hx, hy]

theorem OMA.solution : type_of% @OMA.S_mo_190833.main := by
  classical
  intro G M N iG iM iMQ iN iNQ H a b
  let L := LS H a b
  let R := RS H a b
  let F : (G →₀ T M N) →ₗ[ℚ] (T M N ⧸ R) :=
    Finsupp.lsum ℚ fun g => R.mkQ.comp (diag a b g)
  have hF (g : G) (t : T M N) : F (Finsupp.single g t) = R.mkQ (diag a b g t) := by
    simp [F]
  have hR (h : H) (t : T M N) : R.mkQ (diag a b h.val t) = R.mkQ t := by
    apply sub_eq_zero.mp
    rw [← map_sub, ← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact Submodule.subset_span ⟨h, t, rfl⟩
  have hL (g k : G) (t : T M N) :
      L.mkQ (Finsupp.single (g * k) t) = L.mkQ (Finsupp.single g (diag a b k t)) := by
    apply sub_eq_zero.mp
    rw [← map_sub, ← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact Submodule.subset_span (LRel.outer g k t)
  have hI (h : H) (g : G) (t : T M N) :
      L.mkQ (Finsupp.single (h.val * g) t) = L.mkQ (Finsupp.single g t) := by
    apply sub_eq_zero.mp
    rw [← map_sub, ← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact Submodule.subset_span (LRel.inner h g t)
  have hFk : L ≤ LinearMap.ker F := by
    apply Submodule.span_le.mpr
    intro x hx
    change LRel H a b x at hx
    change x ∈ LinearMap.ker F
    rw [LinearMap.mem_ker]
    cases hx with
    | inner h g t =>
        rw [map_sub, hF, hF, oma190833_diag_mul, hR, sub_self]
    | outer g k t =>
        rw [map_sub, hF, hF, oma190833_diag_mul, sub_self]
  let B : T M N →ₗ[ℚ] ((G →₀ T M N) ⧸ L) :=
    L.mkQ.comp (Finsupp.lsingle 1)
  have hB (t : T M N) : B t = L.mkQ (Finsupp.single 1 t) := by
    rfl
  have hBk : R ≤ LinearMap.ker B := by
    apply Submodule.span_le.mpr
    rintro x ⟨h, t, rfl⟩
    change diag a b h.val t - t ∈ LinearMap.ker B
    rw [LinearMap.mem_ker, map_sub, hB, hB, sub_eq_zero]
    have h' := hL 1 (h : G) t
    rw [one_mul] at h'
    have h'' := hI h 1 t
    rw [mul_one] at h''
    exact h'.symm.trans h''
  let f := L.liftQ F hFk
  let b' := R.liftQ B hBk
  have hf (g : G) (t : T M N) :
      f (L.mkQ (Finsupp.single g t)) = R.mkQ (diag a b g t) := hF g t
  have hb (t : T M N) : b' (R.mkQ t) = L.mkQ (Finsupp.single 1 t) := hB t
  have hleft : Function.LeftInverse b' f := by
    intro q
    obtain ⟨x, rfl⟩ := L.mkQ_surjective q
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single g t =>
        rw [hf, hb]
        simpa only [one_mul] using (hL 1 g t).symm
  have hright : Function.RightInverse b' f := by
    intro q
    obtain ⟨t, rfl⟩ := R.mkQ_surjective q
    rw [hb, hf, oma190833_diag_one]
  exact ⟨{ f with invFun := b', left_inv := hleft, right_inv := hright }, hf⟩
