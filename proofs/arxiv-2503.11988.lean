import OMAStatements.S_arxiv_2503_11988
import Mathlib

open scoped Matrix Kronecker

namespace OMA_Helpers
open OMA.S_arxiv_2503_11988

theorem det_core {F W : Type} [Field F] [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (D T : W →ₗ[F] W) (hD : Function.Injective D) (V m : Submodule F W)
    (h1 : V ⊔ m ⊔ Submodule.map D V = ⊤) (h2 : Disjoint V m)
    (h3 : Disjoint (V ⊔ m) (Submodule.map D V)) (f f' : V →ₗ[F] V)
    (hf : ∀ v, (f v : W) = T v) (hf' : ∀ v : V, T (D v) = D (f' v))
    (hm : ∀ v ∈ m, T v = v) : LinearMap.det T = LinearMap.det f * LinearMap.det f' := by
  let φ : ((V × m) × V) →ₗ[F] W :=
    (V.subtype.coprod m.subtype).coprod (D ∘ₗ V.subtype)
  have hφ : ∀ a b c, φ ((a, b), c) = (a : W) + b + D c := fun a b c => rfl
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨⟨a, b⟩, c⟩ h
    rw [hφ] at h
    have hab : (a : W) + b ∈ V ⊔ m := Submodule.add_mem_sup a.2 b.2
    have hc : D c ∈ Submodule.map D V := ⟨c, c.2, rfl⟩
    have hab' : (a : W) + b ∈ Submodule.map D V := by
      rw [eq_neg_of_add_eq_zero_left h]; exact neg_mem hc
    have e1 := Submodule.disjoint_def.mp h3 _ hab hab'
    rw [e1, zero_add] at h
    have hc0 : (c : W) = 0 := hD (by rw [h, map_zero])
    have ha : (a : W) ∈ m := by
      rw [eq_neg_of_add_eq_zero_left e1]; exact neg_mem b.2
    have ha0 := Submodule.disjoint_def.mp h2 _ a.2 ha
    rw [ha0, zero_add] at e1
    ext <;> simp [ha0, e1, hc0]
  have hsurj : Function.Surjective φ := by
    intro w
    have hw : w ∈ V ⊔ m ⊔ Submodule.map D V := by rw [h1]; trivial
    obtain ⟨y, hy, z, ⟨c, hc, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy
    exact ⟨((⟨a, ha⟩, ⟨b, hb⟩), ⟨c, hc⟩), rfl⟩
  let e : ((V × m) × V) ≃ₗ[F] W := LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩
  have key : T = (e : ((V × m) × V) →ₗ[F] W) ∘ₗ
      ((f.prodMap (LinearMap.id : m →ₗ[F] m)).prodMap f') ∘ₗ
      (e.symm : W →ₗ[F] ((V × m) × V)) := by
    refine LinearMap.ext fun w => ?_
    obtain ⟨⟨⟨a, b⟩, c⟩, rfl⟩ := e.surjective w
    have : T (e ((a, b), c)) = e ((f a, b), f' c) := by
      change T (φ ((a, b), c)) = φ ((f a, b), f' c)
      rw [hφ, hφ, map_add, map_add, hf, hf', hm b b.2]
    simpa using this
  rw [key, LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_prodMap, LinearMap.det_id,
    mul_one]

theorem matAd_mul {n : ℕ} {F : Type} [Field F] (g h : Matrix.GeneralLinearGroup (Fin n) F)
    (X : Matrix (Fin n) (Fin n) F) : matAd (g * h) X = matAd g (matAd h X) := by
  change (g * h).val * X * (g * h)⁻¹.val = g.val * (h.val * X * h⁻¹.val) * g⁻¹.val
  rw [mul_inv_rev, Units.val_mul, Units.val_mul]
  simp only [mul_assoc]

theorem matAd_one {n : ℕ} {F : Type} [Field F] (X : Matrix (Fin n) (Fin n) F) :
    matAd (1 : Matrix.GeneralLinearGroup (Fin n) F) X = X := by
  change (1 : Matrix.GeneralLinearGroup (Fin n) F).val * X *
    (1 : Matrix.GeneralLinearGroup (Fin n) F)⁻¹.val = X
  simp

theorem det_matAd {n : ℕ} {F : Type} [Field F] (g : Matrix.GeneralLinearGroup (Fin n) F) :
    LinearMap.det (matAd g) = 1 := by
  let e : (Fin n × Fin n → F) ≃ₗ[F] Matrix (Fin n) (Fin n) F :=
    { toFun := fun f i j => f (j, i)
      invFun := fun X => Matrix.vec X
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have key : matAd g = (e : (Fin n × Fin n → F) →ₗ[F] Matrix (Fin n) (Fin n) F) ∘ₗ
      (Matrix.toLin' ((g⁻¹.val)ᵀ ⊗ₖ g.val)) ∘ₗ
      (e.symm : Matrix (Fin n) (Fin n) F →ₗ[F] (Fin n × Fin n → F)) := by
    refine LinearMap.ext fun X => ?_
    have h := Matrix.kronecker_mulVec_vec g.val X (g⁻¹.val)ᵀ
    rw [Matrix.transpose_transpose] at h
    exact (congrArg e h).symm
  rw [key, LinearMap.det_conj, LinearMap.det_toLin', Matrix.det_kronecker, Matrix.det_transpose,
    ← mul_pow, ← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one,
    one_pow]

theorem det_scalar {F W : Type} [Field F] [AddCommGroup W] [Module F W]
    (f : W →ₗ[F] W) (c : F) (h : ∀ v, f v = c • v) :
    LinearMap.det f = c ^ Module.finrank F W := by
  have : f = c • LinearMap.id := LinearMap.ext h
  rw [this, LinearMap.det_smul, LinearMap.det_id, mul_one]

theorem matAd_diag {n : ℕ} {F : Type} [Field F] (g : Matrix.GeneralLinearGroup (Fin n) F)
    (d e : Fin n → F) (h : g.val = Matrix.diagonal d) (h' : g⁻¹.val = Matrix.diagonal e)
    (X : Matrix (Fin n) (Fin n) F) (i j : Fin n) : matAd g X i j = d i * X i j * e j := by
  change (g.val * X * g⁻¹.val) i j = _
  rw [h, h', Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem self_inv {t s : ℝ} (ht : 0 ≤ t) (h : t * s = 1) (hs : s = t) : t = 1 := by
  subst hs; nlinarith

theorem part1 (G : Type) [Group G] (θ : G →* G) (hθ : ∀ g : G, θ (θ g) = g)
    (H : Subgroup G) (hH : ∀ g, g ∈ H ↔ θ g = g) :
      (∀ x ∈ antiFixed θ, ∀ a : G, twistInv θ x (twistInv θ x a) = a) ∧
      (∀ g : G, ∀ x ∈ antiFixed θ, twistConj θ g x ∈ antiFixed θ) ∧
      (∀ g : G, ∀ x ∈ antiFixed θ, ∀ a : G,
        twistInv θ (twistConj θ g x) a = g * twistInv θ x (g⁻¹ * a * g) * g⁻¹) ∧
      (∀ (g : G) (A : Set G),
        fixedSub (twistInv θ (twistConj θ g 1)) A = A ∩ ((fun h => g * h * g⁻¹) '' (H : Set G))) ∧
      (∃ e : (G ⧸ H) ≃ {x : G // ∃ g : G, twistConj θ g 1 = x},
        ∀ g : G, (e (QuotientGroup.mk g)).val = twistConj θ g 1) := by
  have hfix : ∀ g g' : G, g⁻¹ * g' ∈ H ↔ twistConj θ g 1 = twistConj θ g' 1 := by
    intro g g'
    rw [hH, map_mul, map_inv]
    simp only [twistConj, mul_one]
    constructor
    · intro h
      have : (θ g)⁻¹ = g⁻¹ * g' * (θ g')⁻¹ := by rw [← h]; group
      rw [this]; group
    · intro h
      have : (θ g)⁻¹ = g⁻¹ * (g' * (θ g')⁻¹) := by rw [← h]; group
      rw [this]; group
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx a
    change θ x = x⁻¹ at hx
    change x * θ (x * θ a * x⁻¹) * x⁻¹ = a
    simp only [map_mul, map_inv, hx, hθ]; group
  · intro g x hx
    change θ x = x⁻¹ at hx
    change θ (g * x * (θ g)⁻¹) = (g * x * (θ g)⁻¹)⁻¹
    simp only [map_mul, map_inv, hx, hθ]; group
  · intro g x hx a
    change (g * x * (θ g)⁻¹) * θ a * (g * x * (θ g)⁻¹)⁻¹ = g * (x * θ (g⁻¹ * a * g) * x⁻¹) * g⁻¹
    simp only [map_mul, map_inv]; group
  · intro g A
    ext a
    have e1 : twistInv θ (twistConj θ g 1) a = g * θ (g⁻¹ * a * g) * g⁻¹ := by
      change (g * 1 * (θ g)⁻¹) * θ a * (g * 1 * (θ g)⁻¹)⁻¹ = _
      simp only [map_mul, map_inv]; group
    change (a ∈ A ∧ _ = a) ↔ (a ∈ A ∧ ∃ h, h ∈ H ∧ g * h * g⁻¹ = a)
    rw [e1]
    refine and_congr_right fun _ => ⟨fun h => ⟨g⁻¹ * a * g, ?_, by group⟩, ?_⟩
    · rw [hH]
      conv_rhs => rw [← h]
      group
    · rintro ⟨h, hh, rfl⟩
      rw [hH] at hh
      have : g⁻¹ * (g * h * g⁻¹) * g = h := by group
      rw [this, hh]
  · let f : (G ⧸ H) → {x : G // ∃ g : G, twistConj θ g 1 = x} :=
      Quotient.lift (fun g => ⟨twistConj θ g 1, g, rfl⟩) (fun a b hab =>
        Subtype.ext ((hfix a b).mp (QuotientGroup.leftRel_apply.mp hab)))
    refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩, fun g => rfl⟩
    · intro a b
      induction a using QuotientGroup.induction_on with | H a => ?_
      induction b using QuotientGroup.induction_on with | H b => ?_
      intro h
      exact QuotientGroup.eq.mpr ((hfix a b).mpr (congrArg Subtype.val h))
    · rintro ⟨_, g, rfl⟩
      exact ⟨QuotientGroup.mk g, rfl⟩

theorem part2 (G : Type) [Group G] (τ : G →* G) (P M V : Subgroup G)
    (hMP : M ≤ P) (hVP : V ≤ P)
    (hM : ∀ m ∈ M, τ m ∈ M) (hV : ∀ v ∈ V, τ v ∈ V)
    (hu : ∀ m₁ ∈ M, ∀ v₁ ∈ V, ∀ m₂ ∈ M, ∀ v₂ ∈ V, m₁ * v₁ = m₂ * v₂ → m₁ = m₂ ∧ v₁ = v₂)
    (hf : ∀ p ∈ P, ∃ m ∈ M, ∃ v ∈ V, p = m * v) :
    fixedSub τ (P : Set G) =
      {p : G | ∃ m ∈ fixedSub τ (M : Set G), ∃ v ∈ fixedSub τ (V : Set G), p = m * v} ∧
    ((∀ p ∈ P, τ p ∈ P → p ∈ M) →
      fixedSub τ (V : Set G) = {1} ∧ fixedSub τ (P : Set G) = fixedSub τ (M : Set G)) := by
  constructor
  · ext p
    constructor
    · rintro ⟨hp, hp2⟩
      obtain ⟨m, hm, v, hv, rfl⟩ := hf p hp
      rw [map_mul] at hp2
      obtain ⟨h1, h2⟩ := hu _ (hM m hm) _ (hV v hv) _ hm _ hv hp2
      exact ⟨m, ⟨hm, h1⟩, v, ⟨hv, h2⟩, rfl⟩
    · rintro ⟨m, ⟨hm, h1⟩, v, ⟨hv, h2⟩, rfl⟩
      exact ⟨P.mul_mem (hMP hm) (hVP hv), by rw [map_mul, h1, h2]⟩
  · intro hs
    constructor
    · ext v
      constructor
      · rintro ⟨hv, _⟩
        have hvM := hs v (hVP hv) (hVP (hV v hv))
        exact (hu v hvM 1 V.one_mem 1 M.one_mem v hv (by simp)).1
      · rintro rfl
        exact ⟨V.one_mem, map_one τ⟩
    · ext p
      constructor
      · rintro ⟨hp, h⟩
        exact ⟨hs p hp (by rw [h]; exact hp), h⟩
      · rintro ⟨hp, h⟩
        exact ⟨hMP hp, h⟩

theorem part3 (F : Type) [Field F] (W : Type) [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] (D : W →ₗ[F] W) (hD : ∀ v : W, D (D v) = v)
    (m v p : Submodule F W) (h1 : m ⊓ v = ⊥) (h2 : m ⊔ v = p) (h3 : Submodule.map D m = m)
    (h4 : Module.finrank F W = Module.finrank F m + 2 * Module.finrank F v) :
    ((p ⊔ Submodule.map D p = ⊤ ↔ p ⊓ Submodule.map D p = m) ∧
      (p ⊔ Submodule.map D p = ⊤ →
        v ⊔ m ⊔ Submodule.map D v = ⊤ ∧
        Disjoint v m ∧ Disjoint (v ⊔ m) (Submodule.map D v))) := by
  have hinj : Function.Injective D := fun a b h => by rw [← hD a, h, hD]
  have fr : ∀ q : Submodule F W, Module.finrank F (Submodule.map D q) = Module.finrank F q :=
    fun q => (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective D hinj q)).symm
  have e1 := Submodule.finrank_sup_add_finrank_inf_eq m v
  have e2 := Submodule.finrank_sup_add_finrank_inf_eq p (Submodule.map D p)
  rw [h1, h2, finrank_bot] at e1
  rw [fr] at e2
  have hle : m ≤ p ⊓ Submodule.map D p := by
    refine le_inf (h2 ▸ le_sup_left) ?_
    have := Submodule.map_mono (f := D) (show m ≤ p from h2 ▸ le_sup_left)
    rwa [h3] at this
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
  · rw [h, finrank_top] at e2
    exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm
  · rw [h] at e2
    exact Submodule.eq_top_of_finrank_eq (by omega)
  · have h5 : v ⊔ m ⊔ Submodule.map D v = ⊤ := by
      rw [← h, ← h2, Submodule.map_sup, h3]
      apply le_antisymm
      · exact sup_le (sup_le (le_sup_of_le_left le_sup_right) (le_sup_of_le_left le_sup_left))
          (le_sup_of_le_right le_sup_right)
      · exact sup_le (sup_le (le_sup_of_le_left le_sup_right) (le_sup_of_le_left le_sup_left))
          (sup_le (le_sup_of_le_left le_sup_right) le_sup_right)
    refine ⟨h5, ?_, ?_⟩
    · rw [disjoint_iff, inf_comm]; exact h1
    · have e3 := Submodule.finrank_sup_add_finrank_inf_eq (v ⊔ m) (Submodule.map D v)
      rw [h5, finrank_top, fr, sup_comm v m, h2] at e3
      rw [disjoint_iff, sup_comm v m, h2]
      exact Submodule.finrank_eq_zero.mp (by omega)

end OMA_Helpers

open OMA.S_arxiv_2503_11988 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_arxiv_2503_11988.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _ θ hθ H
    obtain ⟨a1, a2, a3, a4, a5⟩ := part1 G θ hθ H (fun g => ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩)
    exact ⟨a1, a2, a3, a4, a5, fun x _ P M V hM hV _ hM' hV' hu hf =>
      part2 G (twistInv θ x) P M V hM hV hM' hV' hu hf⟩
  · intro F _ W _ _ _ D hD m v p h1 h2 h3 h4
    exact part3 F W D hD m v p h1 h2 h3 h4
  · intro n F _ G θ hθ 𝔤 had dθ hinv hint x hx dθx 𝔪 𝔳 h1 h2 h3 A hAst hVst hm hdet abs habs δ
    have hx' : θ x = x⁻¹ := hx
    have hDval : ∀ v : 𝔤, (dθx v).val = matAd x.val (dθ v).val := fun v => rfl
    have hD : Function.Injective dθx := by
      intro u v h
      have h' : matAd x.val (dθ u).val = matAd x.val (dθ v).val := congrArg Subtype.val h
      have h'' := congrArg (matAd (x.val)⁻¹) h'
      rw [← matAd_mul, ← matAd_mul, inv_mul_cancel, matAd_one, matAd_one] at h''
      rw [← hinv u, Subtype.ext h'', hinv]
    have key : ∀ (a : G) (ha : a ∈ A), δ a ha * δ (twistInv θ x a) (hAst a ha) = 1 := by
      intro a ha
      have hc := det_core dθx
        ({ toFun := fun v : 𝔤 => ⟨matAd a.val v.val, had a v.val v.property⟩
           map_add' := fun u v => Subtype.ext (map_add _ _ _)
           map_smul' := fun c u => Subtype.ext (map_smul _ _ _) } : 𝔤 →ₗ[F] 𝔤)
        hD 𝔳 𝔪 h1 h2 h3
        ({ toFun := fun v : 𝔳 =>
                     ⟨⟨matAd a.val v.val.val, had a v.val.val v.val.property⟩,
                       hVst a ha v.val v.property⟩
           map_add' := fun u v => Subtype.ext (Subtype.ext (map_add _ _ _))
           map_smul' := fun c u => Subtype.ext (Subtype.ext (map_smul _ _ _)) } : 𝔳 →ₗ[F] 𝔳)
        ({ toFun := fun v : 𝔳 =>
                     ⟨⟨matAd (twistInv θ x a).val v.val.val, had _ v.val.val v.val.property⟩,
                       hVst _ (hAst a ha) v.val v.property⟩
           map_add' := fun u v => Subtype.ext (Subtype.ext (map_add _ _ _))
           map_smul' := fun c u => Subtype.ext (Subtype.ext (map_smul _ _ _)) } : 𝔳 →ₗ[F] 𝔳)
        (fun v => rfl)
        (fun v => by
          apply Subtype.ext
          rw [hDval]
          refine Eq.trans ?_ (congrArg (matAd x.val) (hint (twistInv θ x a) v.val)).symm
          change matAd a.val (matAd x.val (dθ v.val).val) = _
          rw [← matAd_mul, ← matAd_mul]
          have : a * x = x * θ (twistInv θ x a) := by
            change a * x = x * θ (x * θ a * x⁻¹)
            simp only [map_mul, map_inv, hx', hθ]; group
          have h2 := congrArg Subtype.val this
          rw [Subgroup.coe_mul, Subgroup.coe_mul] at h2
          rw [h2])
        (fun v hv => Subtype.ext (hm a ha v hv))
      rw [hdet a ha] at hc
      have := congrArg abs hc
      rw [map_one, map_mul] at this
      exact this.symm
    refine ⟨fun a ha => eq_inv_of_mul_eq_one_right (key a ha), fun a ha h => ?_⟩
    refine self_inv (habs _) (key a ha) ?_
    have : ∀ (b : G) (hb : b ∈ A), b = a → δ b hb = δ a ha := by
      rintro b hb rfl; rfl
    exact this _ (hAst a ha) h
  · intro n F _
    refine ⟨det_matAd, ?_⟩
    intro r hr θ dθ P M 𝔭 𝔪 𝔳
    refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
    · intro g hg hθg
      have h1 : g⁻¹ ∈ P := P.inv_mem hg
      have h2 : g⁻¹ ∈ M := by
        intro i j hij
        by_cases hi : i.val < r
        · exact hθg j i (hij.mp hi) hi
        · exact h1 i j (by omega) (by omega)
      have := M.inv_mem h2
      rwa [inv_inv] at this
    · rw [eq_top_iff]
      intro X _
      let L : Matrix (Fin n) (Fin n) F := fun i j => if r ≤ i.val ∧ j.val < r then X i j else 0
      rw [Submodule.mem_sup]
      refine ⟨X - L, ?_, L, ⟨-Lᵀ, ?_, ?_⟩, by simp⟩
      · intro i j hi hj
        change X i j - (if r ≤ i.val ∧ j.val < r then X i j else 0) = 0
        rw [if_pos ⟨hi, hj⟩, sub_self]
      · intro i j hi hj
        have : ¬ (r ≤ j.val ∧ i.val < r) := by omega
        change -(if r ≤ j.val ∧ i.val < r then X j i else 0) = 0
        rw [if_neg this, neg_zero]
      · change -(-Lᵀ)ᵀ = L
        simp
    · ext X
      constructor
      · rintro ⟨hX, Y, hY, rfl⟩ i j hij
        by_cases hi : i.val < r
        · change -(Y j i) = 0
          rw [hY j i (hij.mp hi) hi, neg_zero]
        · exact hX i j (by omega) (by omega)
      · intro hX
        refine ⟨fun i j hi hj => hX i j (by omega), -Xᵀ, fun i j hi hj => ?_, ?_⟩
        · change -(X j i) = 0
          rw [hX j i (by omega), neg_zero]
        · change -(-Xᵀ)ᵀ = X
          simp
    · intro lam mu abs habs a δ ha hθa
      have e1 : δ a ha = abs (((lam : F) * ((mu⁻¹ : Fˣ) : F)) ^ Module.finrank F 𝔳) := by
        refine congrArg abs (det_scalar _ _ fun X => Subtype.ext ?_)
        ext i j
        refine (matAd_diag a _ _ rfl rfl X.val i j).trans ?_
        change _ = ((lam : F) * ((mu⁻¹ : Fˣ) : F)) * X.val i j
        by_cases h : i.val < r ∧ r ≤ j.val
        · rw [if_pos h.1, if_neg (by omega)]; ring
        · rw [X.2 i j h]; simp
      have e2 : δ (θ a) hθa = abs ((((lam⁻¹ : Fˣ) : F) * (mu : F)) ^ Module.finrank F 𝔳) := by
        refine congrArg abs (det_scalar _ _ fun X => Subtype.ext ?_)
        ext i j
        refine (matAd_diag (θ a) _ _ (Matrix.diagonal_transpose _)
          (Matrix.diagonal_transpose _) X.val i j).trans ?_
        change _ = (((lam⁻¹ : Fˣ) : F) * (mu : F)) * X.val i j
        by_cases h : i.val < r ∧ r ≤ j.val
        · rw [if_pos h.1, if_neg (by omega)]; ring
        · rw [X.2 i j h]; simp
      have key : δ a ha * δ (θ a) hθa = 1 := by
        rw [e1, e2, ← map_mul, ← mul_pow]
        have : (lam : F) * ((mu⁻¹ : Fˣ) : F) * (((lam⁻¹ : Fˣ) : F) * (mu : F)) = 1 := by
          rw [← Units.val_mul, ← Units.val_mul, ← Units.val_mul, ← Units.val_one]
          congr 1
          rw [mul_comm lam, mul_assoc, mul_inv_cancel_left, inv_mul_cancel]
        rw [this, one_pow, map_one]
      refine ⟨eq_inv_of_mul_eq_one_right key, fun h => self_inv (habs _) key ?_⟩
      have : ∀ b (hb : ∀ X ∈ 𝔳, matAd b X ∈ 𝔳), b = a → δ b hb = δ a ha := by
        rintro b hb rfl; rfl
      exact this _ hθa h
