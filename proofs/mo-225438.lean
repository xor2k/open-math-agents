import OMAStatements.S_mo_225438

/-!
# Counterexample to the trivial-coset accumulation criterion for distality on coset spaces

Let `Aff = ℝ ⋊ ℝ` be the `ax + b` group with `(t₁, b₁) * (t₂, b₂) = (t₁ + t₂, b₁ + exp t₁ * b₂)`
and let `G = (Aff × Aff) ⋊ Bool` where `true` swaps the two `Aff` factors. Take the closed
non-normal subgroup `K = {x : G | x.g₁.b = 0 ∧ x.ε = false}` and the subgroup `H` of inner
automorphisms given by conjugation by `c(s) = ((0, 0), (s, 0), false) ∈ K`.

A continuous `K`-invariant map `F : G ⧸ K → ℝ × Bool` satisfies `F(q(h(x))) = (x.g₁.b, false)`
when `x.ε = false` and `F(q(h(x))).2 = true` when `x.ε = true`, so no orbit of `x ∉ K` can
accumulate at `q 1` (where `F(q 1) = (0, false)`). On the other hand, for `x₀ = ((0,0),(0,0),true)`
and `y₀ = ((0,0),(0,1),true)`, multiplying on the right by `k₀(s) = ((-s,0),(s,0),false) ∈ K`
shows `q(c(s) x₀ c(s)⁻¹) = q x₀` and `q(c(s) y₀ c(s)⁻¹) = q((0,0),(0, exp s), true) → q x₀`
as `s → -∞`, while `q x₀ ≠ q y₀`.
-/

namespace OMA.S_mo_225438_proof

noncomputable section

structure Aff where
  t : ℝ
  b : ℝ

lemma Aff.ext {x y : Aff} (ht : x.t = y.t) (hb : x.b = y.b) : x = y := by
  cases x; cases y; simp_all

def affEquiv : Aff ≃ ℝ × ℝ where
  toFun x := (x.t, x.b)
  invFun p := ⟨p.1, p.2⟩
  left_inv x := by cases x; rfl
  right_inv p := by cases p; rfl

instance : TopologicalSpace Aff :=
  TopologicalSpace.induced affEquiv inferInstance

def affHomeomorph : Aff ≃ₜ ℝ × ℝ where
  toEquiv := affEquiv
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

instance : T2Space Aff := affHomeomorph.isEmbedding.t2Space

instance : LocallyCompactSpace Aff := affHomeomorph.isClosedEmbedding.locallyCompactSpace

lemma continuous_t : Continuous Aff.t :=
  continuous_fst.comp affHomeomorph.continuous

lemma continuous_b : Continuous Aff.b :=
  continuous_snd.comp affHomeomorph.continuous

lemma continuous_Aff_mk {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun a => (⟨f a, g a⟩ : Aff)) :=
  affHomeomorph.symm.continuous.comp (hf.prodMk hg)

instance : Group Aff where
  mul x y := ⟨x.t + y.t, x.b + Real.exp x.t * y.b⟩
  one := ⟨0, 0⟩
  inv x := ⟨-x.t, -Real.exp (-x.t) * x.b⟩
  mul_assoc x y z := by
    apply Aff.ext
    · change x.t + y.t + z.t = x.t + (y.t + z.t); ring
    · change (x.b + Real.exp x.t * y.b) + Real.exp (x.t + y.t) * z.b =
          x.b + Real.exp x.t * (y.b + Real.exp y.t * z.b)
      rw [Real.exp_add]; ring
  one_mul x := by
    apply Aff.ext
    · change 0 + x.t = x.t; ring
    · change 0 + Real.exp 0 * x.b = x.b; simp
  mul_one x := by
    apply Aff.ext
    · change x.t + 0 = x.t; ring
    · change x.b + Real.exp x.t * 0 = x.b; ring
  inv_mul_cancel x := by
    apply Aff.ext
    · change -x.t + x.t = 0; ring
    · change -Real.exp (-x.t) * x.b + Real.exp (-x.t) * x.b = 0; ring

@[simp] lemma Aff.mul_t (x y : Aff) : (x * y).t = x.t + y.t := rfl
@[simp] lemma Aff.mul_b (x y : Aff) : (x * y).b = x.b + Real.exp x.t * y.b := rfl
@[simp] lemma Aff.one_t : (1 : Aff).t = 0 := rfl
@[simp] lemma Aff.one_b : (1 : Aff).b = 0 := rfl
@[simp] lemma Aff.inv_t (x : Aff) : x⁻¹.t = -x.t := rfl
@[simp] lemma Aff.inv_b (x : Aff) : x⁻¹.b = -Real.exp (-x.t) * x.b := rfl

instance : IsTopologicalGroup Aff where
  continuous_mul := by
    refine continuous_Aff_mk ?_ ?_
    · exact (continuous_t.comp continuous_fst).add (continuous_t.comp continuous_snd)
    · exact (continuous_b.comp continuous_fst).add
        ((Real.continuous_exp.comp (continuous_t.comp continuous_fst)).mul
          (continuous_b.comp continuous_snd))
  continuous_inv := by
    refine continuous_Aff_mk continuous_t.neg ?_
    exact ((Real.continuous_exp.comp continuous_t.neg).neg).mul continuous_b

lemma continuous_if_bool {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {p : α → Bool} {f₁ f₂ : α → β} (hp : Continuous p) (h₁ : Continuous f₁) (h₂ : Continuous f₂) :
    Continuous (fun a => if p a then f₁ a else f₂ a) := by
  rw [continuous_def]
  intro s hs
  have heq : (fun a => if p a then f₁ a else f₂ a) ⁻¹' s =
      (p ⁻¹' {true} ∩ f₁ ⁻¹' s) ∪ (p ⁻¹' {false} ∩ f₂ ⁻¹' s) := by
    ext a
    cases hpa : p a <;> simp [hpa]
  rw [heq]
  exact ((isOpen_discrete {true}).preimage hp |>.inter (h₁.isOpen_preimage s hs)).union
    ((isOpen_discrete {false}).preimage hp |>.inter (h₂.isOpen_preimage s hs))

structure G where
  g₁ : Aff
  g₂ : Aff
  ε : Bool

lemma G.ext {x y : G} (h₁ : x.g₁ = y.g₁) (h₂ : x.g₂ = y.g₂) (hε : x.ε = y.ε) : x = y := by
  cases x; cases y; simp_all

def gEquiv : G ≃ (Aff × Aff) × Bool where
  toFun x := ((x.g₁, x.g₂), x.ε)
  invFun p := ⟨p.1.1, p.1.2, p.2⟩
  left_inv x := by cases x; rfl
  right_inv p := by rcases p with ⟨⟨_, _⟩, _⟩; rfl

instance : TopologicalSpace G :=
  TopologicalSpace.induced gEquiv inferInstance

def gHomeomorph : G ≃ₜ (Aff × Aff) × Bool where
  toEquiv := gEquiv
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

instance : T2Space G := gHomeomorph.isEmbedding.t2Space

instance : LocallyCompactSpace G := gHomeomorph.isClosedEmbedding.locallyCompactSpace

lemma continuous_g₁ : Continuous G.g₁ :=
  continuous_fst.comp (continuous_fst.comp gHomeomorph.continuous)

lemma continuous_g₂ : Continuous G.g₂ :=
  continuous_snd.comp (continuous_fst.comp gHomeomorph.continuous)

lemma continuous_ε : Continuous G.ε :=
  continuous_snd.comp gHomeomorph.continuous

lemma continuous_G_mk {α : Type*} [TopologicalSpace α]
    {f₁ f₂ : α → Aff} {f₃ : α → Bool}
    (h₁ : Continuous f₁) (h₂ : Continuous f₂) (h₃ : Continuous f₃) :
    Continuous (fun a => (⟨f₁ a, f₂ a, f₃ a⟩ : G)) :=
  gHomeomorph.symm.continuous.comp ((h₁.prodMk h₂).prodMk h₃)

def gMul (x y : G) : G :=
  if x.ε then ⟨x.g₁ * y.g₂, x.g₂ * y.g₁, !y.ε⟩ else ⟨x.g₁ * y.g₁, x.g₂ * y.g₂, y.ε⟩

def gOne : G := ⟨1, 1, false⟩

def gInv (x : G) : G :=
  if x.ε then ⟨x.g₂⁻¹, x.g₁⁻¹, true⟩ else ⟨x.g₁⁻¹, x.g₂⁻¹, false⟩

instance : Group G where
  mul := gMul
  one := gOne
  inv := gInv
  mul_assoc x y z := by
    cases hx : x.ε <;> cases hy : y.ε <;> cases hz : z.ε <;>
    · change gMul (gMul x y) z = gMul x (gMul y z)
      simp [gMul, hx, hy, hz, mul_assoc]
  one_mul x := by
    change gMul gOne x = x
    apply G.ext <;> simp [gMul, gOne]
  mul_one x := by
    cases hx : x.ε <;>
    · change gMul x gOne = x
      apply G.ext <;> simp [gMul, gOne, hx]
  inv_mul_cancel x := by
    cases hx : x.ε <;>
    · change gMul (gInv x) x = gOne
      apply G.ext <;> simp [gMul, gInv, gOne, hx]

lemma G.mul_def (x y : G) :
    x * y = if x.ε then ⟨x.g₁ * y.g₂, x.g₂ * y.g₁, !y.ε⟩ else ⟨x.g₁ * y.g₁, x.g₂ * y.g₂, y.ε⟩ := rfl
@[simp] lemma G.one_g₁ : (1 : G).g₁ = 1 := rfl
@[simp] lemma G.one_g₂ : (1 : G).g₂ = 1 := rfl
@[simp] lemma G.one_ε : (1 : G).ε = false := rfl
lemma G.inv_def (x : G) :
    x⁻¹ = if x.ε then ⟨x.g₂⁻¹, x.g₁⁻¹, true⟩ else ⟨x.g₁⁻¹, x.g₂⁻¹, false⟩ := rfl

instance : IsTopologicalGroup G where
  continuous_mul := by
    have h1 : Continuous (fun p : G × G => (⟨p.1.g₁ * p.2.g₂, p.1.g₂ * p.2.g₁, !p.2.ε⟩ : G)) :=
      continuous_G_mk
        ((continuous_g₁.comp continuous_fst).mul (continuous_g₂.comp continuous_snd))
        ((continuous_g₂.comp continuous_fst).mul (continuous_g₁.comp continuous_snd))
        ((continuous_of_discreteTopology (f := fun b : Bool => !b)).comp
          (continuous_ε.comp continuous_snd))
    have h2 : Continuous (fun p : G × G => (⟨p.1.g₁ * p.2.g₁, p.1.g₂ * p.2.g₂, p.2.ε⟩ : G)) :=
      continuous_G_mk
        ((continuous_g₁.comp continuous_fst).mul (continuous_g₁.comp continuous_snd))
        ((continuous_g₂.comp continuous_fst).mul (continuous_g₂.comp continuous_snd))
        (continuous_ε.comp continuous_snd)
    exact continuous_if_bool (continuous_ε.comp continuous_fst) h1 h2
  continuous_inv := by
    have h1 : Continuous (fun x : G => (⟨x.g₂⁻¹, x.g₁⁻¹, true⟩ : G)) :=
      continuous_G_mk continuous_g₂.inv continuous_g₁.inv continuous_const
    have h2 : Continuous (fun x : G => (⟨x.g₁⁻¹, x.g₂⁻¹, false⟩ : G)) :=
      continuous_G_mk continuous_g₁.inv continuous_g₂.inv continuous_const
    exact continuous_if_bool continuous_ε h1 h2

def K : Subgroup G where
  carrier := {x : G | x.g₁.b = 0 ∧ x.ε = false}
  one_mem' := ⟨rfl, rfl⟩
  mul_mem' := by
    intro a b ha hb
    change a.g₁.b = 0 ∧ a.ε = false at ha
    change b.g₁.b = 0 ∧ b.ε = false at hb
    change (a * b).g₁.b = 0 ∧ (a * b).ε = false
    rw [G.mul_def, ha.2]
    simp [ha.1, hb.1, hb.2]
  inv_mem' := by
    intro a ha
    change a.g₁.b = 0 ∧ a.ε = false at ha
    change (a⁻¹).g₁.b = 0 ∧ (a⁻¹).ε = false
    rw [G.inv_def, ha.2]
    simp [ha.1]

lemma isClosed_K : IsClosed (K : Set G) :=
  (isClosed_eq (continuous_b.comp continuous_g₁) continuous_const).inter
    (isClosed_eq continuous_ε continuous_const)

def c (s : ℝ) : G := ⟨⟨0, 0⟩, ⟨s, 0⟩, false⟩

lemma c_mem_K (s : ℝ) : c s ∈ K := ⟨rfl, rfl⟩

lemma c_zero : c 0 = 1 := rfl

lemma c_add (s t : ℝ) : c s * c t = c (s + t) := by
  rw [G.mul_def]
  apply G.ext <;> [apply Aff.ext; apply Aff.ext; skip] <;> simp [c]

lemma c_neg (s : ℝ) : (c s)⁻¹ = c (-s) := by
  rw [G.inv_def]
  apply G.ext <;> [apply Aff.ext; apply Aff.ext; skip] <;> simp [c]

def phi (s : ℝ) : MulAut G := MulAut.conj (c s)

def H : Subgroup (MulAut G) where
  carrier := Set.range phi
  one_mem' := ⟨0, by
    apply DFunLike.ext; intro x
    change c 0 * x * (c 0)⁻¹ = x
    rw [c_zero, inv_one, one_mul, mul_one]⟩
  mul_mem' := by
    rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
    refine ⟨s + t, ?_⟩
    apply DFunLike.ext; intro x
    change c (s + t) * x * (c (s + t))⁻¹ = c s * (c t * x * (c t)⁻¹) * (c s)⁻¹
    rw [← c_add, mul_inv_rev]
    simp only [mul_assoc]
  inv_mem' := by
    rintro _ ⟨s, rfl⟩
    refine ⟨-s, ?_⟩
    apply DFunLike.ext; intro x
    change c (-s) * x * (c (-s))⁻¹ = (phi s)⁻¹ x
    have hinv : (phi s)⁻¹ x = (c s)⁻¹ * x * c s := rfl
    rw [hinv, ← c_neg, inv_inv]

lemma H_continuous (h : H) : Continuous (fun x : G => (h : MulAut G) x) := by
  obtain ⟨s, hs⟩ := h.2
  have hfun : (fun x : G => (h : MulAut G) x) = fun x : G => c s * x * (c s)⁻¹ := by
    funext x
    rw [← hs]
    rfl
  rw [hfun]
  exact (continuous_mul_const (c s)⁻¹).comp (continuous_const_mul (c s))

lemma H_preserves_K (h : H) (k : K) : (h : MulAut G) (k : G) ∈ K := by
  obtain ⟨s, hs⟩ := h.2
  rw [← hs]
  change c s * (k : G) * (c s)⁻¹ ∈ K
  exact K.mul_mem (K.mul_mem (c_mem_K s) k.2) (K.inv_mem (c_mem_K s))

def f (x : G) : ℝ × Bool := if x.ε then (x.g₂.b, true) else (x.g₁.b, false)

lemma continuous_f : Continuous f :=
  continuous_if_bool continuous_ε
    ((continuous_b.comp continuous_g₂).prodMk continuous_const)
    ((continuous_b.comp continuous_g₁).prodMk continuous_const)

lemma f_eq_of_rel {x y : G} (h : (QuotientGroup.leftRel K) x y) : f x = f y := by
  rw [QuotientGroup.leftRel_apply] at h
  change (x⁻¹ * y).g₁.b = 0 ∧ (x⁻¹ * y).ε = false at h
  rcases hx : x.ε with _ | _ <;> rcases hy : y.ε with _ | _
  · rw [G.mul_def, G.inv_def, hx] at h
    simp only [Bool.false_eq_true, ↓reduceIte, hy, and_true, Aff.mul_b, Aff.inv_b, Aff.inv_t] at h
    have hdiff : Real.exp (-x.g₁.t) * (y.g₁.b - x.g₁.b) = 0 := by linarith
    have hxy : y.g₁.b = x.g₁.b :=
      sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (Real.exp_ne_zero _))
    simp [f, hx, hy, hxy]
  · rw [G.mul_def, G.inv_def, hx] at h
    simp [hy] at h
  · rw [G.mul_def, G.inv_def, hx] at h
    simp [hy] at h
  · rw [G.mul_def, G.inv_def, hx] at h
    simp only [↓reduceIte, hy, Bool.not_true, and_true, Aff.mul_b, Aff.inv_b, Aff.inv_t] at h
    have hdiff : Real.exp (-x.g₂.t) * (y.g₂.b - x.g₂.b) = 0 := by linarith
    have hxy : y.g₂.b = x.g₂.b :=
      sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (Real.exp_ne_zero _))
    simp [f, hx, hy, hxy]

def F : G ⧸ K → ℝ × Bool := Quotient.lift f (fun _ _ h => f_eq_of_rel h)

lemma continuous_F : Continuous F := continuous_quot_lift _ continuous_f

lemma f_phi_false (s : ℝ) {x : G} (hx : x.ε = false) : f (phi s x) = (x.g₁.b, false) := by
  change f (c s * x * (c s)⁻¹) = (x.g₁.b, false)
  rw [G.mul_def, G.mul_def, G.inv_def]
  simp [c, hx, f]

lemma f_phi_true (s : ℝ) {x : G} (hx : x.ε = true) : (f (phi s x)).2 = true := by
  change (f (c s * x * (c s)⁻¹)).2 = true
  rw [G.mul_def, G.mul_def, G.inv_def]
  simp [c, hx, f]

lemma no_accum_one :
    let q : G → G ⧸ K := Quotient.mk _
    ∀ x : G, x ∉ K → q 1 ∉ closure (Set.range (fun h : H => q ((h : MulAut G) x))) := by
  intro q x hxK hmem
  have hF_mem : F (q 1) ∈ F '' closure (Set.range (fun h : H => q ((h : MulAut G) x))) :=
    ⟨q 1, hmem, rfl⟩
  have hF_clos : (0, false) ∈ closure (F '' Set.range (fun h : H => q ((h : MulAut G) x))) := by
    have h1 : F (q 1) = (0, false) := rfl
    rw [← h1]
    exact image_closure_subset_closure_image continuous_F hF_mem
  rcases hx : x.ε with _ | _
  · have hsub : F '' Set.range (fun h : H => q ((h : MulAut G) x)) ⊆ {(x.g₁.b, false)} := by
      rintro _ ⟨_, ⟨h, rfl⟩, rfl⟩
      obtain ⟨s, hs⟩ := h.2
      change F (q ((h : MulAut G) x)) = (x.g₁.b, false)
      rw [← hs]
      change f (phi s x) = (x.g₁.b, false)
      exact f_phi_false s hx
    have hpt : (0, false) ∈ ({(x.g₁.b, false)} : Set (ℝ × Bool)) :=
      closure_minimal hsub isClosed_singleton hF_clos
    simp only [Set.mem_singleton_iff, Prod.mk.injEq, and_true] at hpt
    exact hxK ⟨hpt.symm, hx⟩
  · have hsub : F '' Set.range (fun h : H => q ((h : MulAut G) x)) ⊆ {p : ℝ × Bool | p.2 = true} := by
      rintro _ ⟨_, ⟨h, rfl⟩, rfl⟩
      obtain ⟨s, hs⟩ := h.2
      change (F (q ((h : MulAut G) x))).2 = true
      rw [← hs]
      change (f (phi s x)).2 = true
      exact f_phi_true s hx
    have hclosed : IsClosed {p : ℝ × Bool | p.2 = true} :=
      isClosed_eq continuous_snd continuous_const
    have hpt : (0, false) ∈ {p : ℝ × Bool | p.2 = true} :=
      closure_minimal hsub hclosed hF_clos
    simp at hpt

def x₀ : G := ⟨⟨0, 0⟩, ⟨0, 0⟩, true⟩
def y₀ : G := ⟨⟨0, 0⟩, ⟨0, 1⟩, true⟩
def k₀ (s : ℝ) : G := ⟨⟨-s, 0⟩, ⟨s, 0⟩, false⟩

lemma k₀_mem_K (s : ℝ) : k₀ s ∈ K := ⟨rfl, rfl⟩

lemma phi_x₀_mul_k₀ (s : ℝ) : phi s x₀ * k₀ s = x₀ := by
  change c s * x₀ * (c s)⁻¹ * k₀ s = x₀
  rw [G.mul_def, G.mul_def, G.mul_def, G.inv_def]
  apply G.ext <;> [apply Aff.ext; apply Aff.ext; skip] <;> simp [c, x₀, k₀]

lemma phi_y₀_mul_k₀ (s : ℝ) : phi s y₀ * k₀ s = ⟨⟨0, 0⟩, ⟨0, Real.exp s⟩, true⟩ := by
  change c s * y₀ * (c s)⁻¹ * k₀ s = _
  rw [G.mul_def, G.mul_def, G.mul_def, G.inv_def]
  apply G.ext <;> [apply Aff.ext; apply Aff.ext; skip] <;> simp [c, y₀, k₀]

lemma q_mul_K {a k : G} (hk : k ∈ K) :
    (Quotient.mk _ (a * k) : G ⧸ K) = Quotient.mk _ a := by
  apply Quotient.sound
  change (QuotientGroup.leftRel K) (a * k) a
  rw [QuotientGroup.leftRel_apply]
  have heq : (a * k)⁻¹ * a = k⁻¹ := by
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  rw [heq]
  exact K.inv_mem hk

end

end OMA.S_mo_225438_proof

theorem OMA.solution : type_of% @OMA.S_mo_225438.main := by
  open OMA.S_mo_225438_proof in
  intro hAll
  let q : G → G ⧸ K := Quotient.mk _
  have hqx : ∀ s : ℝ, q (phi s x₀) = q x₀ := fun s => by
    calc
      q (phi s x₀) = q (phi s x₀ * k₀ s) := (q_mul_K (k₀_mem_K s)).symm
      _ = q x₀ := by rw [phi_x₀_mul_k₀]
  have hqy : ∀ s : ℝ, q (phi s y₀) = q ⟨⟨0, 0⟩, ⟨0, Real.exp s⟩, true⟩ := fun s => by
    calc
      q (phi s y₀) = q (phi s y₀ * k₀ s) := (q_mul_K (k₀_mem_K s)).symm
      _ = q ⟨⟨0, 0⟩, ⟨0, Real.exp s⟩, true⟩ := by rw [phi_y₀_mul_k₀]
  have hcont_r : Continuous (fun r : ℝ => q ⟨⟨0, 0⟩, ⟨0, r⟩, true⟩) := by
    refine continuous_quotient_mk'.comp ?_
    exact continuous_G_mk continuous_const (continuous_Aff_mk continuous_const continuous_id) continuous_const
  have h_tendsto : Filter.Tendsto (fun s : ℝ => (q (phi s x₀), q (phi s y₀)))
      Filter.atBot (nhds (q x₀, q x₀)) := by
    have hx_ten : Filter.Tendsto (fun s : ℝ => q (phi s x₀)) Filter.atBot (nhds (q x₀)) := by
      simp_rw [hqx]
      exact tendsto_const_nhds
    have hy_ten : Filter.Tendsto (fun s : ℝ => q (phi s y₀)) Filter.atBot (nhds (q x₀)) := by
      simp_rw [hqy]
      have h0 : q ⟨⟨0, 0⟩, ⟨0, 0⟩, true⟩ = q x₀ := rfl
      rw [← h0]
      exact (hcont_r.tendsto 0).comp Real.tendsto_exp_atBot
    exact hx_ten.prodMk_nhds hy_ten
  have hclos : (q x₀, q x₀) ∈ closure (Set.range (fun h : H =>
      (q ((h : MulAut G) x₀), q ((h : MulAut G) y₀)))) := by
    refine mem_closure_of_tendsto h_tendsto (Filter.Eventually.of_forall fun s => ?_)
    exact ⟨⟨phi s, s, rfl⟩, rfl⟩
  have hq : q x₀ = q y₀ :=
    hAll G H K H_continuous isClosed_K H_preserves_K no_accum_one x₀ y₀ (q x₀) hclos
  have hF : (0 : ℝ) = 1 := by
    have := congrArg (fun z => (F z).1) hq
    exact this
  exact zero_ne_one hF
