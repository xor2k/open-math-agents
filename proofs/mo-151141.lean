import OMAStatements.S_mo_151141

open OMA.S_mo_151141

namespace OMA.P_mo_151141

open unitInterval

/-! ### Algebra with central elements -/

section algebra

variable {S G : Type} [Group S] [Group G]

lemma coc_alg (a b c d e f : S) (h : (b * c * e⁻¹) * a = a * (b * c * e⁻¹)) :
    a * b * d⁻¹ * (d * c * f⁻¹) = b * c * e⁻¹ * (a * e * f⁻¹) := by
  rw [show b * c * e⁻¹ * (a * e * f⁻¹) = (b * c * e⁻¹) * a * (e * f⁻¹) by group, h]
  group

lemma cob_alg (a b d x y z : S) (hx : ∀ w, x * w = w * x) (hy : ∀ w, y * w = w * y)
    (hz : ∀ w, z * w = w * z) :
    x * a * (y * b) * (z * d)⁻¹ = a * b * d⁻¹ * (x * y * z⁻¹) := by
  have hz' : ∀ w, z⁻¹ * w = w * z⁻¹ := fun w => by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hz w, mul_inv_cancel_right]
  calc x * a * (y * b) * (z * d)⁻¹ = x * (a * y) * (b * d⁻¹) * z⁻¹ := by group
    _ = x * (y * (a * b * d⁻¹)) * z⁻¹ := by rw [← hy a]; group
    _ = (x * y) * (a * b * d⁻¹) * z⁻¹ := by group
    _ = (a * b * d⁻¹) * (x * y) * z⁻¹ := by
        rw [mul_assoc x y, hy, ← mul_assoc x, hx, mul_assoc _ x y]
    _ = _ := by group

end algebra

/-! ### Arbitrary covers -/

section cech

variable {S G X ι : Type} [TopologicalSpace S] [Group S] [IsTopologicalGroup S]
  [TopologicalSpace G] [Group G] [TopologicalSpace X] {p : S →* G} {U : ι → Set X}
  {g : ι → ι → X → G}

lemma defect_cont {l : ι → ι → X → S} (hl : Lifts p U g l) (i j k : ι) :
    ContinuousOn (defect l i j k) (U i ∩ U j ∩ U k) := by
  have h1 := (hl.cont i j).mono (fun x hx => hx.1 : U i ∩ U j ∩ U k ⊆ U i ∩ U j)
  have h2 := (hl.cont j k).mono (fun x hx => ⟨hx.1.2, hx.2⟩ : U i ∩ U j ∩ U k ⊆ U j ∩ U k)
  have h3 := (hl.cont i k).mono (fun x hx => ⟨hx.1.1, hx.2⟩ : U i ∩ U j ∩ U k ⊆ U i ∩ U k)
  exact (h1.mul h2).mul h3.inv

lemma defect_ker (hg : Transition U g) {l : ι → ι → X → S} (hl : Lifts p U g l) (i j k : ι) {x : X}
    (hx : x ∈ U i ∩ U j ∩ U k) : p (defect l i j k x) = 1 := by
  rw [defect, map_mul, map_mul, map_inv, hl.lift i j x hx.1, hl.lift j k x ⟨hx.1.2, hx.2⟩,
    hl.lift i k x ⟨hx.1.1, hx.2⟩, hg.coc i j k x hx, mul_inv_cancel]

lemma cech_main (hZ : ∀ z, p z = 1 → ∀ a, z * a = a * z) (hg : Transition U g)
    {l : ι → ι → X → S} (hl : Lifts p U g l) :
    (∀ i j k, ContinuousOn (defect l i j k) (U i ∩ U j ∩ U k) ∧
      ∀ x ∈ U i ∩ U j ∩ U k, p (defect l i j k x) = 1) ∧
    (∀ i j k m, ∀ x ∈ U i ∩ U j ∩ U k ∩ U m,
      defect l i j k x * defect l i k m x = defect l j k m x * defect l i j m x) ∧
    (∀ l', Lifts p U g l' → ∃ c, KerCochain p U c ∧ ∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k,
      defect l' i j k x = defect l i j k x * (c i j x * c j k x * (c i k x)⁻¹)) ∧
    ((∃ l', Lifts p U g l' ∧ Transition U l') ↔
      ∃ c, KerCochain p U c ∧ ∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k,
        defect l i j k x = c i j x * c j k x * (c i k x)⁻¹) := by
  refine ⟨fun i j k => ⟨defect_cont hl i j k, fun x hx => defect_ker hg hl i j k hx⟩, ?_, ?_, ?_, ?_⟩
  · intro i j k m x hx
    exact coc_alg _ _ _ _ _ _ (hZ _ (defect_ker hg hl j k m ⟨⟨hx.1.1.2, hx.1.2⟩, hx.2⟩) _)
  · intro l' hl'
    have hk : ∀ i j, ∀ x ∈ U i ∩ U j, p (l' i j x * (l i j x)⁻¹) = 1 := fun i j x hx => by
      rw [map_mul, map_inv, hl.lift i j x hx, hl'.lift i j x hx, mul_inv_cancel]
    refine ⟨fun i j x => l' i j x * (l i j x)⁻¹, ⟨fun i j => (hl'.cont i j).mul (hl.cont i j).inv,
      hk⟩, fun i j k x hx => ?_⟩
    rw [defect, defect, ← cob_alg _ _ _ _ _ _ (hZ _ (hk i j x hx.1)) (hZ _ (hk j k x ⟨hx.1.2, hx.2⟩))
      (hZ _ (hk i k x ⟨hx.1.1, hx.2⟩))]
    simp only [inv_mul_cancel_right]
  · rintro ⟨l', hl', ht⟩
    have hk : ∀ i j, ∀ x ∈ U i ∩ U j, p (l i j x * (l' i j x)⁻¹) = 1 := fun i j x hx => by
      rw [map_mul, map_inv, hl.lift i j x hx, hl'.lift i j x hx, mul_inv_cancel]
    refine ⟨fun i j x => l i j x * (l' i j x)⁻¹, ⟨fun i j => (hl.cont i j).mul (hl'.cont i j).inv,
      hk⟩, fun i j k x hx => ?_⟩
    have h1 := cob_alg (l' i j x) (l' j k x) (l' i k x) _ _ _ (hZ _ (hk i j x hx.1))
      (hZ _ (hk j k x ⟨hx.1.2, hx.2⟩)) (hZ _ (hk i k x ⟨hx.1.1, hx.2⟩))
    simp only [inv_mul_cancel_right] at h1
    rw [defect, h1, ht.coc i j k x hx, mul_inv_cancel, one_mul]
  · rintro ⟨c, hc, h⟩
    have hci : ∀ i j, ∀ x ∈ U i ∩ U j, p (c i j x)⁻¹ = 1 := fun i j x hx => by
      rw [map_inv, hc.ker i j x hx, inv_one]
    refine ⟨fun i j x => (c i j x)⁻¹ * l i j x, ⟨fun i j => (hc.cont i j).inv.mul (hl.cont i j),
      fun i j x hx => ?_⟩, fun i j => (hc.cont i j).inv.mul (hl.cont i j), fun i j k x hx => ?_⟩
    · rw [map_mul, hci i j x hx, one_mul, hl.lift i j x hx]
    · have h1 := cob_alg (l i j x) (l j k x) (l i k x) _ _ _ (hZ _ (hci i j x hx.1))
        (hZ _ (hci j k x ⟨hx.1.2, hx.2⟩)) (hZ _ (hci i k x ⟨hx.1.1, hx.2⟩))
      have h2 := h i j k x hx
      rw [defect] at h2
      rw [h2] at h1
      have h3 : c i j x * c j k x * (c i k x)⁻¹ * ((c i j x)⁻¹ * (c j k x)⁻¹ * (c i k x)⁻¹⁻¹) = 1 := by
        have e1 := hZ _ (hc.ker i j x hx.1)
        have e3 := hZ _ (hci i k x ⟨hx.1.1, hx.2⟩)
        rw [inv_inv, mul_assoc _ (c i k x)⁻¹, e3, mul_assoc _ (c i k x), mul_inv_cancel, mul_one,
          e1 (c j k x)]
        group
      rw [h3] at h1
      exact mul_inv_eq_one.1 h1

end cech

/-! ### Lifts of paths -/

section loops

variable {S G : Type} [TopologicalSpace S] [Group S] [IsTopologicalGroup S] [TopologicalSpace G]
  [Group G] {p : S →* G}

/-- two lifts of the same map differ by a constant in the kernel -/
lemma lift_const (hp : IsCoveringMap p) {A : Type} [TopologicalSpace A] [PreconnectedSpace A]
    {a b : A → S} (ha : Continuous a) (hb : Continuous b) (h : ∀ t, p (a t) = p (b t)) (t₀ : A) :
    p (a t₀ * (b t₀)⁻¹) = 1 ∧ ∀ t, a t = a t₀ * (b t₀)⁻¹ * b t := by
  have hk : p (a t₀ * (b t₀)⁻¹) = 1 := by rw [map_mul, map_inv, h, mul_inv_cancel]
  refine ⟨hk, fun t => ?_⟩
  refine congrFun (hp.eq_of_comp_eq ha (continuous_const.mul hb) ?_ t₀ ?_) t
  · funext s
    change p (a s) = p (a t₀ * (b t₀)⁻¹ * b s)
    rw [map_mul, hk, one_mul, h]
  · change a t₀ = a t₀ * (b t₀)⁻¹ * b t₀
    group

lemma loop_main (hp : IsCoveringMap p) (hs : Function.Surjective p)
    (hZ : ∀ z, p z = 1 → ∀ a, z * a = a * z) (γ : C(I, G)) (h : γ 0 = γ 1) :
    ∃ μ : S, p μ = 1 ∧ (∀ γ' : C(I, S), (∀ t, p (γ' t) = γ t) → γ' 1 = μ * γ' 0) ∧
      (∃ γ' : C(I, S), ∀ t, p (γ' t) = γ t) ∧
      (μ = 1 ↔ ∃ γ' : C(I, S), (∀ t, p (γ' t) = γ t) ∧ γ' 0 = γ' 1) := by
  obtain ⟨e, he⟩ := hs (γ 0)
  obtain ⟨Γ, hΓ, -⟩ := hp.exists_path_lifts γ e he.symm
  have hΓ' : ∀ t, p (Γ t) = γ t := fun t => congrFun hΓ t
  have hμ : p (Γ 1 * (Γ 0)⁻¹) = 1 := by
    rw [map_mul, map_inv, hΓ', hΓ', h, mul_inv_cancel]
  have key : ∀ γ' : C(I, S), (∀ t, p (γ' t) = γ t) → γ' 1 = Γ 1 * (Γ 0)⁻¹ * γ' 0 := by
    intro γ' h'
    obtain ⟨hc, hc'⟩ := lift_const hp γ'.continuous Γ.continuous
      (fun t => (h' t).trans (hΓ' t).symm) 0
    have h1 := hZ _ hc (Γ 1 * (Γ 0)⁻¹)
    calc γ' 1 = γ' 0 * (Γ 0)⁻¹ * (Γ 1 * (Γ 0)⁻¹) * Γ 0 := by rw [hc' 1]; group
      _ = _ := by rw [h1]; group
  refine ⟨Γ 1 * (Γ 0)⁻¹, hμ, key, ⟨Γ, hΓ'⟩, fun h1 => ⟨Γ, hΓ', (mul_inv_eq_one.1 h1).symm⟩, ?_⟩
  rintro ⟨γ', h1, h2⟩
  have h3 := key γ' h1
  rw [← h2] at h3
  exact (mul_eq_right.1 h3.symm)

/-- maps from the square lift -/
lemma sq_lift (hp : IsCoveringMap p) (hs : Function.Surjective p) (h : C(I × I, G)) :
    ∃ H : C(I × I, S), ∀ x, p (H x) = h x := by
  let q : C(ℝ × ℝ, I × I) := ⟨fun x => (Set.projIcc 0 1 zero_le_one x.1,
    Set.projIcc 0 1 zero_le_one x.2), by fun_prop⟩
  let j : C(I × I, ℝ × ℝ) := ⟨fun x => (x.1, x.2), by fun_prop⟩
  obtain ⟨e, he⟩ := hs (h.comp q 0)
  obtain ⟨F, ⟨-, hF⟩, -⟩ := hp.existsUnique_continuousMap_lifts (h.comp q) 0 e he
  refine ⟨F.comp j, fun x => (congrFun hF (j x)).trans ?_⟩
  change h (q (j x)) = h x
  congr 1
  simp [q, j]

lemma comm_alg {Z : Type} [CommGroup Z] (c0 c1 c2 d0 d1 d2 : Z) :
    (c2 * d2 * d0⁻¹) * ((c0 * d0 * d1⁻¹) * (c1 * d1 * d2⁻¹)) = c0 * c1 * c2 := by
  have : ∀ (A : Type) [AddCommGroup A] (c0 c1 c2 d0 d1 d2 : A),
      (c2 + d2 + -d0) + ((c0 + d0 + -d1) + (c1 + d1 + -d2)) = c0 + c1 + c2 := by
    intros; abel
  exact this (Additive Z) (Additive.ofMul c0) (Additive.ofMul c1) (Additive.ofMul c2)
    (Additive.ofMul d0) (Additive.ofMul d1) (Additive.ofMul d2)

lemma central_alg (c0 c1 c2 d0 d1 d2 : S) (h0 : ∀ a, c0 * a = a * c0) (h1 : ∀ a, c1 * a = a * c1)
    (h2 : ∀ a, c2 * a = a * c2) (k0 : ∀ a, d0 * a = a * d0) (k1 : ∀ a, d1 * a = a * d1)
    (k2 : ∀ a, d2 * a = a * d2) :
    (c2 * d2 * d0⁻¹) * ((c0 * d0 * d1⁻¹) * (c1 * d1 * d2⁻¹)) = c0 * c1 * c2 := by
  have hm : ∀ {z : S}, (∀ a, z * a = a * z) → z ∈ Subgroup.center S := fun h =>
    Subgroup.mem_center_iff.2 fun a => (h a).symm
  letI : CommGroup (Subgroup.center S) :=
    { (inferInstance : Group (Subgroup.center S)) with
      mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.1 b.2 a) }
  exact congrArg Subtype.val (comm_alg (Z := Subgroup.center S) ⟨c0, hm h0⟩ ⟨c1, hm h1⟩ ⟨c2, hm h2⟩
    ⟨d0, hm k0⟩ ⟨d1, hm k1⟩ ⟨d2, hm k2⟩)

/-- the comparison at one vertex on the outer boundary -/
lemma vertex_alg (P Q B C R g1 g0 c d d' : S) (hc : ∀ a, c * a = a * c)
    (he : ∀ a, (R * g0 * g1⁻¹) * a = a * (R * g0 * g1⁻¹)) (hP : P = d * (B * g1))
    (hQ : Q = d' * (C * g0)) (hB : B * R = c * C) (hd : ∀ a, d * a = a * d) :
    P * Q⁻¹ * (R * g0 * g1⁻¹) = c * d * d'⁻¹ := by
  have h1 : P * (R * g0 * g1⁻¹) = c * d * d'⁻¹ * Q := by
    rw [hP, hQ, mul_assoc, ← he]
    calc d * (R * g0 * g1⁻¹ * (B * g1)) = d * (B * (R * g0 * g1⁻¹) * g1) := by
          rw [← mul_assoc _ B, he B]
      _ = d * (B * R) * g0 := by group
      _ = (d * c) * (C * g0) := by rw [hB]; group
      _ = _ := by rw [hd c]; group
  calc P * Q⁻¹ * (R * g0 * g1⁻¹) = P * (R * g0 * g1⁻¹) * Q⁻¹ := by
        rw [mul_assoc, ← he, ← mul_assoc]
    _ = _ := by rw [h1]; group

lemma tetra (hp : IsCoveringMap p) (hs : Function.Surjective p)
    (hZ : ∀ z, p z = 1 → ∀ a, z * a = a * z) (h : Fin 3 → C(I × I, G)) (r g : Fin 3 → C(I, G))
    (h0 : ∀ i t, h i (0, t) = h i (0, 0)) (h1 : ∀ i s, h i (s, 1) * r i s = h (i + 1) (s, 0))
    (h2 : ∀ i, r i 1 * g (i + 1) 0 = g i 1) (r' g' γ' : Fin 3 → C(I, S))
    (hr : ∀ i t, p (r' i t) = r i t) (hg : ∀ i t, p (g' i t) = g i t)
    (hγ : ∀ i t, p (γ' i t) = h i (1, t) * g i t) (e0 : γ' 0 1 = γ' 1 0) (e1 : γ' 1 1 = γ' 2 0) :
    p (r' 0 0 * r' 1 0 * r' 2 0) = 1 ∧ (∀ i, p (r' i 1 * g' (i + 1) 0 * (g' i 1)⁻¹) = 1) ∧
      γ' 2 1 * (γ' 0 0)⁻¹ * ((r' 0 1 * g' 1 0 * (g' 0 1)⁻¹) * (r' 1 1 * g' 2 0 * (g' 1 1)⁻¹) *
        (r' 2 1 * g' 0 0 * (g' 2 1)⁻¹)) = r' 0 0 * r' 1 0 * r' 2 0 := by
  choose H hH using fun i => sq_lift hp hs (h i)
  have hH0 : ∀ i t, H i (0, t) = H i (0, 0) := fun i t =>
    hp.const_of_comp (g := fun t : I => H i (0, t)) (by fun_prop)
      (fun a b => by rw [hH, hH, h0 i a, h0 i b]) t 0
  have hc := fun i => lift_const hp (a := fun s : I => H i (s, 1) * r' i s)
    (b := fun s : I => H (i + 1) (s, 0)) (by fun_prop) (by fun_prop)
    (fun s => by rw [map_mul, hH, hH, hr, h1]) 0
  have hd := fun i => lift_const hp (a := fun t : I => γ' i t)
    (b := fun t : I => H i (1, t) * g' i t) (by fun_prop) (by fun_prop)
    (fun s => by rw [map_mul, hH, hγ, hg]) 0
  choose c hck hc using fun i => (⟨_, (hc i).1, (hc i).2⟩ : ∃ c : S, p c = 1 ∧
    ∀ s : I, H i (s, 1) * r' i s = c * H (i + 1) (s, 0))
  choose d hdk hd using fun i => (⟨_, (hd i).1, (hd i).2⟩ : ∃ d : S, p d = 1 ∧
    ∀ t : I, γ' i t = d * (H i (1, t) * g' i t))
  have he : ∀ i, p (r' i 1 * g' (i + 1) 0 * (g' i 1)⁻¹) = 1 := fun i => by
    rw [map_mul, map_mul, map_inv, hr, hg, hg, h2, mul_inv_cancel]
  have hv := fun i => vertex_alg (γ' i 1) (γ' (i + 1) 0) (H i (1, 1)) (H (i + 1) (1, 0)) (r' i 1)
    (g' i 1) (g' (i + 1) 0) (c i) (d i) (d (i + 1)) (hZ _ (hck i)) (hZ _ (he i)) (hd i 1)
    (hd (i + 1) 0) (hc i 1) (hZ _ (hdk i))
  have hO : r' 0 0 * r' 1 0 * r' 2 0 = c 0 * c 1 * c 2 := by
    have a0 : H 0 (0, 0) * r' 0 0 = c 0 * H 1 (0, 0) := by rw [← hH0 0 1]; exact hc 0 0
    have a1 : H 1 (0, 0) * r' 1 0 = c 1 * H 2 (0, 0) := by rw [← hH0 1 1]; exact hc 1 0
    have a2 : H 2 (0, 0) * r' 2 0 = c 2 * H 0 (0, 0) := by rw [← hH0 2 1]; exact hc 2 0
    have hcc : p (c 0 * c 1 * c 2) = 1 := by rw [map_mul, map_mul, hck, hck, hck]; simp
    apply mul_left_cancel (a := H 0 (0, 0))
    rw [← hZ _ hcc]
    calc _ = (H 0 (0, 0) * r' 0 0) * r' 1 0 * r' 2 0 := by group
      _ = c 0 * (H 1 (0, 0) * r' 1 0) * r' 2 0 := by rw [a0]; group
      _ = c 0 * c 1 * (H 2 (0, 0) * r' 2 0) := by rw [a1]; group
      _ = _ := by rw [a2]; group
  have hv0 := hv 0
  have hv1 := hv 1
  have hv2 := hv 2
  rw [show (0 : Fin 3) + 1 = 1 from rfl, e0, mul_inv_cancel, one_mul] at hv0
  rw [show (1 : Fin 3) + 1 = 2 from rfl, e1, mul_inv_cancel, one_mul] at hv1
  rw [show (2 : Fin 3) + 1 = 0 from rfl] at hv2
  refine ⟨?_, he, ?_⟩
  · rw [hO, map_mul, map_mul, hck, hck, hck]; simp
  · have h3 := hZ _ (he 2) ((r' 0 1 * g' 1 0 * (g' 0 1)⁻¹) * (r' 1 1 * g' 2 0 * (g' 1 1)⁻¹))
    rw [show (2 : Fin 3) + 1 = 0 from rfl] at h3
    rw [← h3, ← mul_assoc, hv2, hv0, hv1, hO]
    exact central_alg _ _ _ _ _ _ (hZ _ (hck 0)) (hZ _ (hck 1)) (hZ _ (hck 2)) (hZ _ (hdk 0))
      (hZ _ (hdk 1)) (hZ _ (hdk 2))

end loops

/-! ### The double cover of the circle -/

lemma sq_cover : IsCoveringMap (fun z : Circle => z ^ 2) := by
  let f : Circle →* Circle := powMonoidHom 2
  have hc : Continuous f := continuous_pow 2
  have hs : Function.Surjective f := by
    intro z
    refine ⟨Circle.exp (Complex.arg z / 2), ?_⟩
    change Circle.exp (Complex.arg z / 2) ^ 2 = z
    rw [pow_two, ← Circle.exp_add, add_halves, Circle.exp_arg]
  have hk : (f.ker : Set Circle).Finite := by
    refine (Set.toFinite {(1 : Circle), -1}).subset fun z hz => ?_
    have h1 : z ^ 2 = 1 := hz
    have h2 : (z : ℂ) ^ 2 = 1 := by exact_mod_cast congrArg (fun w : Circle => (w : ℂ)) h1
    rcases mul_self_eq_one_iff.1 ((pow_two (z : ℂ)).symm.trans h2) with h | h
    · exact Or.inl (Circle.ext (by simpa using h))
    · exact Or.inr (Circle.ext (by simpa using h))
  exact ((hc.isClosedMap.isQuotientMap hc hs).isQuotientCoveringMap_of_isDiscrete_ker_monoidHom
    hk.isDiscrete).isCoveringMap

lemma circle_loop (k : ℤ) (γ' : C(I, Circle))
    (h : ∀ t : I, γ' t ^ 2 = Circle.exp (2 * Real.pi * k * t)) : γ' 1 = (-1) ^ k * γ' 0 := by
  have hp : IsCoveringMap (powMonoidHom 2 : Circle →* Circle) := sq_cover
  have h1 := (lift_const hp γ'.continuous (b := fun t : I => Circle.exp (k * Real.pi * t))
    (by fun_prop) (fun t => by
      change γ' t ^ 2 = Circle.exp (k * Real.pi * t) ^ 2
      rw [h, pow_two, ← Circle.exp_add]
      congr 1
      ring) 0).2 1
  have h2 : Circle.exp (k * Real.pi) = (-1) ^ k := by
    have h3 : Circle.exp Real.pi = -1 := Circle.ext (by simp)
    rw [Circle.exp_intCast_mul, h3]
  have h4 : Circle.exp (k * Real.pi * ((0 : I) : ℝ)) = 1 := by simp
  have h5 : k * Real.pi * ((1 : I) : ℝ) = k * Real.pi := by simp
  rw [h1, h4, h5, h2, inv_one, mul_one, mul_comm]

end OMA.P_mo_151141

open OMA.P_mo_151141 in
theorem OMA.solution : type_of% @OMA.S_mo_151141.main := by
  refine ⟨?_, sq_cover, circle_loop⟩
  intro S G _ _ _ _ _ _ p hp hs hZ
  refine ⟨fun X ι _ U g hg l hl => cech_main hZ hg hl, loop_main hp hs hZ, ?_⟩
  intro h r g h0 h1 h2
  refine ⟨fun i => by rw [← h1, mul_assoc, h2], ?_⟩
  intro r' g' γ' hr hg hγ e0 e1
  exact tetra hp hs hZ h r g h0 h1 h2 r' g' γ' hr hg hγ e0 e1
