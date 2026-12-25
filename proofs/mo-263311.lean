import OMAStatements.S_mo_263311

namespace OMA.P_mo_263311

open OMA.S_mo_263311 Matrix

variable {k F A : Type} [Field k] [Field F] [CommRing A] [Nontrivial A] [IsReduced A] [Algebra k A] [Algebra F A] {n : ℕ}

abbrev up (A : Type) [CommRing A] [Algebra F A] (w : Fin n → F) : Fin n → A := fun i => algebraMap F A (w i)

omit [Nontrivial A] [IsReduced A] in
lemma up_mulVec (φ : Matrix (Fin n) (Fin n) F) (w : Fin n → F) :
    (φ.map (algebraMap F A)).mulVec (up A w) = up A (φ.mulVec w) := by
  ext i
  simp [Matrix.mulVec, dotProduct, map_sum, up]

omit [Nontrivial A] [IsReduced A] in
lemma up_dot (a b : Fin n → F) : up A a ⬝ᵥ up A b = algebraMap F A (a ⬝ᵥ b) := by
  simp [dotProduct, map_sum]

omit [Nontrivial A] [IsReduced A] in
lemma map_ext {φ : Matrix (Fin n) (Fin n) F} {W W' : Submodule F (Fin n → F)} (h : ∀ w ∈ W, φ.mulVec w ∈ W')
    {z : Fin n → A} (hz : z ∈ extend A W) : (φ.map (algebraMap F A)).mulVec z ∈ extend A W' := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    exact Submodule.subset_span ⟨φ.mulVec w, h w hw, (up_mulVec φ w).symm⟩
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.mulVec_add]; exact add_mem hx hy
  | smul a x _ hx => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ _ hx

omit [Nontrivial A] [IsReduced A] in
lemma ext_mono {W W' : Submodule F (Fin n → F)} (h : W ≤ W') : extend A W ≤ extend A W' :=
  Submodule.span_mono (Set.image_mono h)

omit [Nontrivial A] [IsReduced A] in
lemma ext_bot : extend A (⊥ : Submodule F (Fin n → F)) = ⊥ := by
  refine Submodule.span_eq_bot.2 ?_
  rintro _ ⟨w, hw, rfl⟩
  obtain rfl : w = 0 := by simpa using hw
  ext; simp

omit [Nontrivial A] [IsReduced A] in
lemma ext_top : extend A (⊤ : Submodule F (Fin n → F)) = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  have : z = ∑ i, z i • up A (Pi.single i (1 : F)) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply, up, apply_ite]
  rw [this]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, trivial, rfl⟩)

lemma nil_of_strict {B : Type} [CommRing B] {M : Matrix (Fin n) (Fin n) B} {W : ℕ → Submodule B (Fin n → B)}
    (h0 : W 0 = ⊥) {N : ℕ} (hN : W N = ⊤) (h : ∀ j, ∀ w ∈ W (j + 1), M.mulVec w ∈ W j) : M ^ N = 0 := by
  have key : ∀ m, ∀ w ∈ W m, (M ^ m).mulVec w = 0 := by
    intro m
    induction m with
    | zero => intro w hw; rw [h0] at hw; simpa using hw
    | succ m ih =>
      intro w hw
      rw [pow_succ, ← Matrix.mulVec_mulVec]
      exact ih _ (h m w hw)
  ext i j
  have := congrFun (key N (Pi.single j 1) (by rw [hN]; trivial)) i
  simpa using this

lemma conormal_eq (R : A →ₗ[k] k) (hR : ∀ x : A, (∀ y, R (y * x) = 0) → x = 0) (O : Set (Matrix (Fin n) (Fin n) A))
    (V : Flag F n) :
    conormal R O V = {φ | φ ∈ higgs R O ∧ ∀ j, ∀ w ∈ V.V (j + 1), φ.mulVec w ∈ V.V j} := by
  ext φ
  refine and_congr_right fun _ => ⟨fun h j w hw => ?_, fun h x hx => ?_⟩
  · by_contra hn
    obtain ⟨f, hf, hfV⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
    have hfz : ∀ z ∈ V.V j, f z = 0 := by
      intro z hz
      have : f z ∈ (V.V j).map f := Submodule.mem_map_of_mem hz
      rw [hfV] at this
      simpa using this
    let l : Fin n → F := fun i => f (Pi.single i 1)
    have hl : ∀ z, l ⬝ᵥ z = f z := by
      intro z
      conv_rhs => rw [pi_eq_sum_univ' z, map_sum]
      simp only [dotProduct, l]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    have hzero : ∀ z ∈ extend A (V.V j), up A l ⬝ᵥ z = 0 := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨w, hw, rfl⟩ := hx
        have := up_dot (A := A) l w
        rw [hl, hfz w hw, map_zero] at this
        exact this
      | zero => simp
      | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
      | smul a x _ hx => rw [dotProduct_smul, hx, smul_zero]
    have hc : algebraMap F A (f (φ.mulVec w)) = 0 := by
      refine hR _ fun a => ?_
      have hx : vecMulVec (a • up A w) (up A l) ∈ parabolic A V := by
        intro m z hz
        rw [Matrix.vecMulVec_mulVec]
        rcases le_or_gt m j with hm | hm
        · rw [hzero z (ext_mono (V.mono hm) hz)]
          simp
        · have : up A w ∈ extend A (V.V m) := Submodule.subset_span ⟨w, V.mono hm hw, rfl⟩
          have h2 := Submodule.smul_mem _ (up A l ⬝ᵥ z) (Submodule.smul_mem _ a this)
          rw [op_smul_eq_smul]
          exact h2
      have := h _ hx
      rw [pairing, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, Matrix.mulVec_smul, up_mulVec, smul_dotProduct,
        dotProduct_comm, up_dot, hl, smul_eq_mul] at this
      exact this
    exact hf ((algebraMap F A).injective (by rw [hc, map_zero]))
  · obtain ⟨N, hN⟩ := V.top
    have h1 : (φ.map (algebraMap F A) * x) ^ N = 0 := by
      refine nil_of_strict (W := fun j => extend A (V.V j)) ?_ (N := N) ?_ fun j w hw => ?_
      · simp only [V.bot]; exact ext_bot
      · simp only [hN]; exact ext_top
      · rw [← Matrix.mulVec_mulVec]
        exact map_ext (h j) (hx _ w hw)
    have h2 : IsNilpotent (φ.map (algebraMap F A) * x).trace := Matrix.isNilpotent_trace_of_isNilpotent ⟨N, h1⟩
    rw [pairing, h2.eq_zero, map_zero]

def kerFlag (φ : Matrix (Fin n) (Fin n) F) (h : IsNilpotent φ) : Flag F n where
  V j := LinearMap.ker (φ ^ j).mulVecLin
  mono := monotone_nat_of_le_succ fun j w hw => by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw ⊢
    rw [pow_succ', ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_zero]
  bot := by
    ext w
    simp
  top := by
    obtain ⟨N, hN⟩ := h
    exact ⟨N, by rw [hN]; ext w; simp⟩

lemma kerFlag_strict (φ : Matrix (Fin n) (Fin n) F) (h : IsNilpotent φ) (j : ℕ) :
    ∀ w ∈ (kerFlag φ h).V (j + 1), φ.mulVec w ∈ (kerFlag φ h).V j := by
  intro w hw
  have hw : (φ ^ (j + 1)).mulVec w = 0 := hw
  show (φ ^ j).mulVec (φ.mulVec w) = 0
  rw [Matrix.mulVec_mulVec, ← pow_succ, hw]

theorem main : type_of% @OMA.S_mo_263311.main := by
  intro k F A _ _ _ _ _ _ _ R hR n O
  have h3 : ∀ φ : Matrix (Fin n) (Fin n) F, φ ∈ higgs R O → ∀ h : IsNilpotent φ,
      φ ∈ conormal R O (kerFlag φ h) := by
    intro φ hφ h
    rw [conormal_eq R hR]
    exact ⟨hφ, kerFlag_strict φ h⟩
  refine ⟨conormal_eq R hR O, ?_, fun φ hφ h => ⟨kerFlag φ h, fun _ => rfl, h3 φ hφ h⟩⟩
  ext φ
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨_, h3 φ h1 h2⟩
  · rintro ⟨V, hV⟩
    rw [conormal_eq R hR] at hV
    obtain ⟨N, hN⟩ := V.top
    exact ⟨hV.1, N, nil_of_strict (W := V.V) V.bot hN hV.2⟩

end OMA.P_mo_263311

theorem OMA.solution : type_of% @OMA.S_mo_263311.main := by
  exact OMA.P_mo_263311.main
