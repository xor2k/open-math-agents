import OMAStatements.S_mo_378699

open OMA.S_mo_378699

namespace OMA.Mo378699

universe u v

lemma unit_eq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have h := Complex.sq_norm (z : ℂ)
  rw [Circle.norm_coe, Complex.normSq_apply] at h
  nlinarith

lemma unit_re_ne (z : Circle) (hz : z ≠ 1) : 1 - (z : ℂ).re ≠ 0 := by
  intro h
  apply hz
  apply Subtype.ext
  apply Complex.ext
  · change (z : ℂ).re = 1
    linarith
  · change (z : ℂ).im = 0
    have hu := unit_eq z
    have ha : (z : ℂ).re = 1 := by linarith
    rw [ha] at hu
    nlinarith

noncomputable def chartInv (t : ℝ) : Circle :=
  ⟨⟨(t ^ 2 - 1) / (t ^ 2 + 1), 2 * t / (t ^ 2 + 1)⟩, by
    simp only [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, Metric.mem_sphere, dist_zero_right]
    change ‖(⟨(t ^ 2 - 1) / (t ^ 2 + 1), 2 * t / (t ^ 2 + 1)⟩ : ℂ)‖ = 1
    have h := Complex.sq_norm (⟨(t ^ 2 - 1) / (t ^ 2 + 1), 2 * t / (t ^ 2 + 1)⟩ : ℂ)
    rw [Complex.normSq_apply] at h
    change _ = (t ^ 2 - 1) / (t ^ 2 + 1) * ((t ^ 2 - 1) / (t ^ 2 + 1)) +
      (2 * t / (t ^ 2 + 1)) * (2 * t / (t ^ 2 + 1)) at h
    have h' : (t ^ 2 - 1) / (t ^ 2 + 1) * ((t ^ 2 - 1) / (t ^ 2 + 1)) +
      (2 * t / (t ^ 2 + 1)) * (2 * t / (t ^ 2 + 1)) = 1 := by
      field_simp
      <;> ring
    rw [h'] at h
    nlinarith [norm_nonneg (⟨(t ^ 2 - 1) / (t ^ 2 + 1), 2 * t / (t ^ 2 + 1)⟩ : ℂ)]⟩

lemma chartInv_cont : Continuous chartInv := by
  apply Continuous.subtype_mk
  change Continuous (fun t : ℝ => (⟨(t ^ 2 - 1) / (t ^ 2 + 1), 2 * t / (t ^ 2 + 1)⟩ : ℂ))
  have h₁ : Continuous (fun t : ℝ => (t ^ 2 - 1) / (t ^ 2 + 1)) :=
    (continuous_id.pow 2 |>.sub continuous_const).div
      (continuous_id.pow 2 |>.add continuous_const) (fun t => by positivity)
  have h₂ : Continuous (fun t : ℝ => 2 * t / (t ^ 2 + 1)) :=
    (continuous_const.mul continuous_id).div
      (continuous_id.pow 2 |>.add continuous_const) (fun t => by positivity)
  have he : (fun t : ℝ => (⟨(t ^ 2 - 1) / (t ^ 2 + 1), 2 * t / (t ^ 2 + 1)⟩ : ℂ)) =
      fun t => Complex.ofReal ((t ^ 2 - 1) / (t ^ 2 + 1)) + Complex.ofReal (2 * t / (t ^ 2 + 1)) * Complex.I := by
    funext t
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, mul_one, sub_zero, add_zero, zero_add]
  rw [he]
  exact (Complex.continuous_ofReal.comp h₁).add ((Complex.continuous_ofReal.comp h₂).mul continuous_const)

lemma chartInv_ne (t : ℝ) : chartInv t ≠ 1 := by
  intro h
  have hr := congrArg (fun z : Circle => (z : ℂ).re) h
  change (t ^ 2 - 1) / (t ^ 2 + 1) = 1 at hr
  have := (div_eq_iff (by positivity : t ^ 2 + 1 ≠ 0)).mp hr
  linarith

lemma chart_right (t : ℝ) :
    ((chartInv t : Circle) : ℂ).im / (1 - ((chartInv t : Circle) : ℂ).re) = t := by
  change (2 * t / (t ^ 2 + 1)) / (1 - (t ^ 2 - 1) / (t ^ 2 + 1)) = t
  have h : 1 - (t ^ 2 - 1) / (t ^ 2 + 1) = 2 / (t ^ 2 + 1) := by
    field_simp
    <;> ring
  rw [h]
  field_simp
  <;> ring

lemma chart_left (z : Circle) (hz : z ≠ 1) :
    chartInv ((z : ℂ).im / (1 - (z : ℂ).re)) = z := by
  let a := (z : ℂ).re
  let b := (z : ℂ).im
  let t := b / (1 - a)
  have hn : 1 - a ≠ 0 := unit_re_ne z hz
  have he : b = t * (1 - a) := (div_eq_iff hn).mp (rfl : b / (1 - a) = t)
  have hu : a ^ 2 + b ^ 2 = 1 := unit_eq z
  rw [he] at hu
  have hf : (1 - a) * (a + 1 - t ^ 2 * (1 - a)) = 0 := by
    linear_combination -hu
  have hg := (mul_eq_zero.mp hf).resolve_left hn
  have ha : t ^ 2 - 1 = a * (t ^ 2 + 1) := by nlinarith
  apply Subtype.ext
  apply Complex.ext
  · change (t ^ 2 - 1) / (t ^ 2 + 1) = a
    exact (div_eq_iff (by positivity)).2 ha
  · change 2 * t / (t ^ 2 + 1) = b
    apply (div_eq_iff (by positivity)).2
    rw [he]
    linear_combination -t * ha

noncomputable def liftChart {X : Type u} (p : X × ℝ) : X × Circle := (p.1, chartInv p.2)

lemma collapse_lift {X : Type u} (p : X × ℝ) :
    circleCollapse (liftChart p) = OnePoint.some p := by
  rcases p with ⟨x,t⟩
  simp [circleCollapse, liftChart, chartInv_ne, chart_right]

lemma lift_collapse {X : Type u} (p : X × Circle) (h : p.2 ≠ 1) :
    liftChart (p.1, (p.2 : ℂ).im / (1 - (p.2 : ℂ).re)) = p := by
  exact Prod.ext rfl (chart_left p.2 h)

lemma collapse_cont {X : Type u} [TopologicalSpace X] [T2Space X] :
    Continuous (circleCollapse (X := X)) := by
  classical
  rw [continuous_def]
  intro s hs
  by_cases h : OnePoint.infty ∈ s
  · have hc := ((OnePoint.isOpen_iff_of_mem h).1 hs).2
    have he : (circleCollapse ⁻¹' s)ᶜ = liftChart '' (OnePoint.some ⁻¹' s)ᶜ := by
      ext p
      constructor
      · intro hp
        by_cases hz : p.2 = 1
        · exact False.elim (hp (by simpa [circleCollapse, hz] using h))
        · refine ⟨(p.1, (p.2 : ℂ).im / (1 - (p.2 : ℂ).re)), ?_, lift_collapse p hz⟩
          simpa [circleCollapse, hz] using hp
      · rintro ⟨q,hq,rfl⟩
        simpa [collapse_lift] using hq
    exact isClosed_compl_iff.mp (he ▸ (hc.image (continuous_fst.prodMk (chartInv_cont.comp continuous_snd))).isClosed)
  · have ho := (OnePoint.isOpen_iff_of_notMem h).1 hs
    have hv : IsOpen {p : X × Circle | p.2 ≠ 1} :=
      (isClosed_singleton.preimage continuous_snd).isOpen_compl
    have ht : ContinuousOn (fun p : X × Circle =>
        (p.1, (p.2 : ℂ).im / (1 - (p.2 : ℂ).re))) {p | p.2 ≠ 1} := by
      exact continuous_fst.continuousOn.prodMk
        ((Complex.continuous_im.comp (continuous_subtype_val.comp continuous_snd)).continuousOn.div
          ((continuous_const.sub (Complex.continuous_re.comp
            (continuous_subtype_val.comp continuous_snd))).continuousOn)
          (fun p hp => unit_re_ne p.2 hp))
    have hh := ht.isOpen_inter_preimage hv ho
    convert hh using 1
    ext p
    by_cases hz : p.2 = 1 <;> simp [circleCollapse, hz, h]

open Matrix

lemma mat_mul_cont {B : Type u} [TopologicalSpace B] {i j k : Type*} [Fintype j]
    {A : B → Matrix i j ℂ} {C : B → Matrix j k ℂ}
    (hA : Continuous A) (hC : Continuous C) : Continuous (fun x => A x * C x) := by
  apply continuous_pi
  intro a
  apply continuous_pi
  intro b
  simp only [Matrix.mul_apply]
  exact continuous_finset_sum _ (fun j _ => ((continuous_apply j).comp
    ((continuous_apply a).comp hA)).mul ((continuous_apply b).comp
    ((continuous_apply j).comp hC)))

def blocks {n m k l : ℕ} (A : Matrix (Fin n) (Fin k) ℂ)
    (B : Matrix (Fin m) (Fin l) ℂ) : Matrix (Fin (n+m)) (Fin (k+l)) ℂ :=
  (Matrix.fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

lemma blocks_mul {n m k l r s : ℕ}
    (A : Matrix (Fin n) (Fin k) ℂ) (B : Matrix (Fin m) (Fin l) ℂ)
    (C : Matrix (Fin k) (Fin r) ℂ) (D : Matrix (Fin l) (Fin s) ℂ) :
    blocks A B * blocks C D = blocks (A*C) (B*D) := by
  simp [blocks, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]

lemma blocks_cont {B : Type u} [TopologicalSpace B] {n m k l : ℕ}
    {A : B → Matrix (Fin n) (Fin k) ℂ} {C : B → Matrix (Fin m) (Fin l) ℂ}
    (hA : Continuous A) (hC : Continuous C) :
    Continuous (fun x => blocks (A x) (C x)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  change Continuous (fun x => Matrix.fromBlocks (A x) 0 0 (C x)
    (finSumFinEquiv.symm i) (finSumFinEquiv.symm j))
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j
  · rename_i i' j'
    change Continuous (fun x => A x i' j')
    exact (continuous_apply _).comp ((continuous_apply _).comp hA)
  · exact continuous_const
  · exact continuous_const
  · rename_i i' j'
    change Continuous (fun x => C x i' j')
    exact (continuous_apply _).comp ((continuous_apply _).comp hC)

lemma sum_iso {B : Type u} [TopologicalSpace B] {E F G H : MatrixField B}
    (h : E.Isomorphic F) (k : G.Isomorphic H) : (E.sum G).Isomorphic (F.sum H) := by
  obtain ⟨a,b,ha,hb,h⟩ := h
  obtain ⟨c,d,hc,hd,k⟩ := k
  refine ⟨fun x => blocks (a x) (c x), fun x => blocks (b x) (d x),
    blocks_cont ha hc, blocks_cont hb hd, fun x => ?_⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h x
  obtain ⟨k₁,k₂,k₃,k₄⟩ := k x
  change blocks (a x) (c x) = blocks (F.matrix x) (H.matrix x) *
      blocks (a x) (c x) * blocks (E.matrix x) (G.matrix x) ∧
    blocks (b x) (d x) = blocks (E.matrix x) (G.matrix x) *
      blocks (b x) (d x) * blocks (F.matrix x) (H.matrix x) ∧
    blocks (b x) (d x) * blocks (a x) (c x) = blocks (E.matrix x) (G.matrix x) ∧
    blocks (a x) (c x) * blocks (b x) (d x) = blocks (F.matrix x) (H.matrix x)
  simp only [blocks_mul, h₃, h₄, k₃, k₄, and_true]
  exact ⟨congrArg₂ blocks h₁ k₁, congrArg₂ blocks h₂ k₂⟩

lemma iso_refl {B : Type u} [TopologicalSpace B] (E : ComplexBundle B) :
    E.val.Isomorphic E.val := by
  exact ⟨E.val.matrix,E.val.matrix,E.property.1,E.property.1,fun x => by
    simp [E.property.2 x]⟩

lemma iso_symm {B : Type u} [TopologicalSpace B] {E F : MatrixField B}
    (h : E.Isomorphic F) : F.Isomorphic E := by
  obtain ⟨a,b,ha,hb,h⟩ := h
  exact ⟨b,a,hb,ha,fun x => ⟨(h x).2.1,(h x).1,(h x).2.2.2,(h x).2.2.1⟩⟩

lemma left_support {i j : Type*} [Fintype i] [Fintype j]
    {P : Matrix i i ℂ} {Q : Matrix j j ℂ} {A : Matrix i j ℂ}
    (hP : P * P = P) (h : A = P * A * Q) : P * A = A := by
  calc
    P * A = P * (P * A * Q) := congrArg (fun M => P * M) h
    _ = P * A * Q := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hP]
    _ = A := h.symm

lemma right_support {i j : Type*} [Fintype i] [Fintype j]
    {P : Matrix i i ℂ} {Q : Matrix j j ℂ} {A : Matrix i j ℂ}
    (hQ : Q * Q = Q) (h : A = P * A * Q) : A * Q = A := by
  calc
    A * Q = P * A * Q * Q := congrArg (fun M => M * Q) h
    _ = P * A * Q := by rw [Matrix.mul_assoc (P * A), hQ]
    _ = A := h.symm

lemma iso_trans {B : Type u} [TopologicalSpace B] {E F G : MatrixField B}
    (hE : ∀ x, E.matrix x * E.matrix x = E.matrix x)
    (hF : ∀ x, F.matrix x * F.matrix x = F.matrix x)
    (hG : ∀ x, G.matrix x * G.matrix x = G.matrix x)
    (h : E.Isomorphic F) (k : F.Isomorphic G) : E.Isomorphic G := by
  obtain ⟨a,b,ha,hb,h⟩ := h
  obtain ⟨c,d,hc,hd,k⟩ := k
  refine ⟨fun x => c x * a x, fun x => b x * d x, mat_mul_cont hc ha,
    mat_mul_cont hb hd, fun x => ?_⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h x
  obtain ⟨k₁,k₂,k₃,k₄⟩ := k x
  have haL := left_support (hF x) h₁
  have haR := right_support (hE x) h₁
  have hbL := left_support (hE x) h₂
  have hcL := left_support (hG x) k₁
  have hdL := left_support (hF x) k₂
  have hdR := right_support (hG x) k₂
  exact ⟨by rw [← Matrix.mul_assoc, hcL, Matrix.mul_assoc, haR],
    by rw [← Matrix.mul_assoc, hbL, Matrix.mul_assoc, hdR],
    by rw [Matrix.mul_assoc, ← Matrix.mul_assoc (d x), k₃, haL, h₃],
    by rw [Matrix.mul_assoc, ← Matrix.mul_assoc (a x), h₄, hdL, k₄]⟩

lemma sum_idem {B : Type u} (E F : MatrixField B)
    (hE : ∀ x, E.matrix x * E.matrix x = E.matrix x)
    (hF : ∀ x, F.matrix x * F.matrix x = F.matrix x) :
    ∀ x, (E.sum F).matrix x * (E.sum F).matrix x = (E.sum F).matrix x := by
  intro x
  change blocks (E.matrix x) (F.matrix x) * blocks (E.matrix x) (F.matrix x) =
    blocks (E.matrix x) (F.matrix x)
  rw [blocks_mul, hE, hF]

lemma rank_iso {B : Type u} [TopologicalSpace B] {E F : MatrixField B}
    (hE : ∀ x, E.matrix x * E.matrix x = E.matrix x)
    (hF : ∀ x, F.matrix x * F.matrix x = F.matrix x)
    (h : E.Isomorphic F) (x : B) : E.fiberDimension x = F.fiberDimension x := by
  obtain ⟨a,b,_,_,h⟩ := h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h x
  change (E.matrix x).rank = (F.matrix x).rank
  have haL := left_support (hF x) h₁
  have haR := right_support (hE x) h₁
  have r₁ := Matrix.rank_mul_le_right (b x) (a x)
  have r₂ := Matrix.rank_mul_le_left (a x) (b x)
  have r₃ := Matrix.rank_mul_le_left (F.matrix x) (a x)
  have r₄ := Matrix.rank_mul_le_right (a x) (E.matrix x)
  rw [h₃] at r₁
  rw [h₄] at r₂
  rw [haL] at r₃
  rw [haR] at r₄
  exact le_antisymm (r₁.trans r₃) (r₂.trans r₄)

lemma constant_trivial {B : Type u} [TopologicalSpace B] {n : ℕ}
    (P : Matrix (Fin n) (Fin n) ℂ) (h : P * P = P) :
    (⟨n, fun _ : B => P⟩ : MatrixField B).IsTrivial := by
  classical
  let L := Matrix.toLin' P
  let e := (Module.finBasis ℂ L.range).equivFun
  let a := e.toLinearMap.comp L.rangeRestrict
  let b := L.range.subtype.comp e.symm.toLinearMap
  have hp (v : Fin n → ℂ) : L (L v) = L v := by
    have hh := congrArg (fun M => Matrix.toLin' M v) h
    simpa [Matrix.toLin'_mul, L] using hh
  have hb (v : L.range) : L v = v.val := by
    rcases v with ⟨v, w, rfl⟩
    exact hp w
  have hba : b.comp a = L := by
    ext v
    simp [a,b]
  have hab : a.comp b = LinearMap.id := by
    apply LinearMap.ext
    intro v
    change e (L.rangeRestrict ((e.symm v).val)) = v
    have hh : L.rangeRestrict ((e.symm v).val) = e.symm v :=
      Subtype.ext (hb (e.symm v))
    rw [hh, e.apply_symm_apply]
  let A := LinearMap.toMatrix' a
  let C := LinearMap.toMatrix' b
  have h₁ : C * A = P := by
    apply Matrix.toLin'.injective
    simpa [A,C,Matrix.toLin'_mul,L] using hba
  have h₂ : A * C = 1 := by
    apply Matrix.toLin'.injective
    simpa [A,C,Matrix.toLin'_mul,Matrix.toLin'_one] using hab
  refine ⟨Module.finrank ℂ L.range, fun _ => A, fun _ => C, continuous_const, continuous_const, fun _ => ?_⟩
  change A = 1 * A * P ∧ C = P * C * 1 ∧ C * A = P ∧ A * C = 1
  refine ⟨?_, ?_, h₁, h₂⟩
  · rw [Matrix.one_mul, ← h₁, ← Matrix.mul_assoc, h₂, Matrix.one_mul]
  · rw [Matrix.mul_one, ← h₁, Matrix.mul_assoc, h₂, Matrix.mul_one]

lemma flatten {X : Type u} [TopologicalSpace X] (E : ComplexBundle (X × Circle))
    (r : ℕ) (h : (E.val.pullback (fun x : X => (x, (1 : Circle)))).Isomorphic
      (⟨r, fun _ => 1⟩ : MatrixField X)) :
    ∃ G : ComplexBundle (X × Circle), ∃ P : Matrix (Fin G.val.size) (Fin G.val.size) ℂ,
      E.val.Isomorphic G.val ∧ (∀ x : X, G.val.matrix (x, 1) = P) ∧ P * P = P := by
  classical
  obtain ⟨a,b,ha,hb,h⟩ := h
  change X → Matrix (Fin r) (Fin E.val.size) ℂ at a
  change X → Matrix (Fin E.val.size) (Fin r) ℂ at b
  let Q : X → Matrix (Fin E.val.size) (Fin E.val.size) ℂ := fun x => E.val.matrix (x, 1)
  change (∀ x, a x = (1 : Matrix (Fin r) (Fin r) ℂ) * a x * Q x ∧
    b x = Q x * b x * (1 : Matrix (Fin r) (Fin r) ℂ) ∧
    b x * a x = Q x ∧ a x * b x = 1) at h
  let C := fun x => 1 - Q x
  have hC : Continuous C := continuous_const.sub
    (E.property.1.comp (continuous_id.prodMk continuous_const))
  let J₀ := fun x => Matrix.fromRows (C x) (a x)
  let K₀ := fun x => Matrix.fromCols (C x) (b x)
  let e := (finSumFinEquiv : Fin E.val.size ⊕ Fin r ≃ Fin (E.val.size+r)).symm
  let J := fun x => (J₀ x).submatrix e id
  let K := fun x => (K₀ x).submatrix id e
  have hJ : Continuous J := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    change Continuous (fun x => Matrix.fromRows (C x) (a x) (e i) j)
    cases e i
    · rename_i k
      change Continuous (fun x => C x k j)
      exact (continuous_apply _).comp ((continuous_apply _).comp hC)
    · rename_i k
      change Continuous (fun x => a x k j)
      exact (continuous_apply _).comp ((continuous_apply _).comp ha)
  have hK : Continuous K := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    change Continuous (fun x => Matrix.fromCols (C x) (b x) i (e j))
    cases e j
    · rename_i k
      change Continuous (fun x => C x i k)
      exact (continuous_apply _).comp ((continuous_apply _).comp hC)
    · rename_i k
      change Continuous (fun x => b x i k)
      exact (continuous_apply _).comp ((continuous_apply _).comp hb)
  have hk (x : X) : K x * J x = 1 := by
    obtain ⟨_,_,hba,_⟩ := h x
    change b x * a x = Q x at hba
    have hh : K₀ x * J₀ x = C x * C x + b x * a x := by
      ext i j
      simp [K₀, J₀, Matrix.mul_apply, Fintype.sum_sum_type]
    change (K₀ x).submatrix id e * (J₀ x).submatrix e id = 1
    rw [Matrix.submatrix_mul_equiv, hh, hba]
    have hi : C x * C x + Q x = 1 := by
      have hq : Q x * Q x = Q x := E.property.2 (x,1)
      simp [C, Matrix.sub_mul, Matrix.mul_sub, hq]
    rw [hi]
    rfl
  let g := fun p : X × Circle => J p.1 * E.val.matrix p * K p.1
  have hg : Continuous g := mat_mul_cont (mat_mul_cont (hJ.comp continuous_fst) E.property.1)
    (hK.comp continuous_fst)
  have gi (p : X × Circle) : g p * g p = g p := by
    simp only [g, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (K p.1), hk, Matrix.one_mul, ← Matrix.mul_assoc (E.val.matrix p),
      E.property.2 p]
  let P : Matrix (Fin (E.val.size+r)) (Fin (E.val.size+r)) ℂ := blocks 0 1
  have hp (x : X) : g (x,1) = P := by
    obtain ⟨haa,hbb,_,hab⟩ := h x
    rw [Matrix.one_mul] at haa
    rw [Matrix.mul_one] at hbb
    have hq : Q x * Q x = Q x := E.property.2 (x,1)
    have hCQ : C x * Q x = 0 := by simp [C, Matrix.sub_mul, hq]
    have haC : a x * C x = 0 := by simp [C, Matrix.mul_sub, ← haa]
    have hh : J₀ x * Q x * K₀ x = Matrix.fromBlocks 0 0 0 1 := by
      simp only [J₀,K₀,Matrix.fromRows_mul,Matrix.mul_fromCols,hCQ,← haa,
        Matrix.zero_mul,haC,hab]
      ext i j
      cases i <;> cases j <;> rfl
    change (J₀ x).submatrix e id * Q x * (K₀ x).submatrix id e = P
    have h₁ : (J₀ x).submatrix e id * Q x = (J₀ x * Q x).submatrix e id :=
      Matrix.submatrix_mul_equiv (J₀ x) (Q x) e (Equiv.refl _) id
    have h₂ : (J₀ x * Q x).submatrix e id * (K₀ x).submatrix id e =
        (J₀ x * Q x * K₀ x).submatrix e e :=
      Matrix.submatrix_mul_equiv (J₀ x * Q x) (K₀ x) e (Equiv.refl _) e
    rw [h₁,h₂,hh]
    rfl
  refine ⟨⟨⟨E.val.size+r,g⟩,hg,gi⟩,P,?_,hp,?_⟩
  · refine ⟨fun p => J p.1 * E.val.matrix p, fun p => E.val.matrix p * K p.1,
      mat_mul_cont (hJ.comp continuous_fst) E.property.1,
      mat_mul_cont E.property.1 (hK.comp continuous_fst), fun p => ?_⟩
    change J p.1 * E.val.matrix p =
      g p * (J p.1 * E.val.matrix p) * E.val.matrix p ∧
      E.val.matrix p * K p.1 =
      E.val.matrix p * (E.val.matrix p * K p.1) * g p ∧
      (E.val.matrix p * K p.1) * (J p.1 * E.val.matrix p) = E.val.matrix p ∧
      (J p.1 * E.val.matrix p) * (E.val.matrix p * K p.1) = g p
    have hi := E.property.2 p
    simp only [g, Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc (K p.1), hk p.1, Matrix.one_mul]
    simp [← Matrix.mul_assoc (E.val.matrix p), hi]
  · change blocks (0 : Matrix (Fin E.val.size) (Fin E.val.size) ℂ)
      (1 : Matrix (Fin r) (Fin r) ℂ) * P = P
    simp [P, blocks_mul]

lemma descend {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
    (G : ComplexBundle (X × Circle)) (P : Matrix (Fin G.val.size) (Fin G.val.size) ℂ)
    (hP : ∀ x : X, G.val.matrix (x, 1) = P) (hPP : P * P = P) :
    ∃ V : ComplexBundle (OnePoint (X × ℝ)), V.val.pullback circleCollapse = G.val := by
  classical
  let f : OnePoint (X × ℝ) → Matrix (Fin G.val.size) (Fin G.val.size) ℂ :=
    fun p => match p with
    | OnePoint.infty => P
    | OnePoint.some q => G.val.matrix (liftChart q)
  have he : f ∘ circleCollapse = G.val.matrix := by
    funext p
    by_cases hz : p.2 = 1
    · have hp : p = (p.1, 1) := Prod.ext rfl hz
      change f (circleCollapse p) = G.val.matrix p
      rw [circleCollapse, if_pos hz, hp, hP]
    · change f (circleCollapse p) = G.val.matrix p
      rw [circleCollapse, if_neg hz]
      exact congrArg G.val.matrix (lift_collapse p hz)
  have hs : Function.Surjective (circleCollapse (X := X)) := by
    intro p
    cases p with
    | infty =>
      obtain ⟨x⟩ := ‹Nonempty X›
      exact ⟨(x, 1), by simp [circleCollapse]⟩
    | coe q => exact ⟨liftChart q, collapse_lift q⟩
  have hc : Continuous (circleCollapse (X := X)) := collapse_cont
  have hq := hc.isClosedMap.isQuotientMap hc hs
  have hf : Continuous f := hq.continuous_iff.mpr (he.symm ▸ G.property.1)
  have hi (p : OnePoint (X × ℝ)) : f p * f p = f p := by
    obtain ⟨q,rfl⟩ := hs p
    change (f ∘ circleCollapse) q * (f ∘ circleCollapse) q = (f ∘ circleCollapse) q
    rw [he]
    exact G.property.2 q
  refine ⟨⟨⟨G.val.size,f⟩,hf,hi⟩, ?_⟩
  change (⟨G.val.size, f ∘ circleCollapse⟩ : MatrixField (X × Circle)) = G.val
  rw [he]

def pulled {A : Type u} {B : Type v} [TopologicalSpace A] [TopologicalSpace B]
    (E : ComplexBundle B) {f : A → B} (hf : Continuous f) : ComplexBundle A :=
  ⟨E.val.pullback f, E.property.1.comp hf, fun a => E.property.2 (f a)⟩

lemma slice_pull {X : Type u} (G : MatrixField (OnePoint (X × ℝ))) :
    (G.pullback circleCollapse).pullback (fun x : X => (x, (1 : Circle))) =
      ⟨G.size, fun _ => G.matrix OnePoint.infty⟩ := by
  cases G with
  | mk n g =>
    have he : g ∘ circleCollapse ∘ (fun x : X => (x, (1 : Circle))) =
        fun _ => g OnePoint.infty := by
      funext x
      simp [circleCollapse]
    exact congrArg (MatrixField.mk n) he

lemma empty_iso {B : Type u} [TopologicalSpace B] [IsEmpty B] (E F : MatrixField B) :
    E.Isomorphic F :=
  ⟨fun _ => 0, fun _ => 0, continuous_const, continuous_const, fun b => isEmptyElim b⟩

end OMA.Mo378699

open OMA.Mo378699

theorem OMA.solution : type_of% @OMA.S_mo_378699.main := by
  classical
  intro X _ _ _ D
  constructor
  · rintro ⟨V,hV,hD⟩
    let E := pulled V.positive collapse_cont
    let F := pulled V.negative collapse_cont
    refine ⟨E,F,?_,?_,?_,hD⟩
    · change ((V.positive.val.pullback circleCollapse).pullback
        (fun x : X => (x, (1 : Circle)))).IsTrivial
      rw [slice_pull]
      exact constant_trivial _ (V.positive.property.2 _)
    · change ((V.negative.val.pullback circleCollapse).pullback
        (fun x : X => (x, (1 : Circle)))).IsTrivial
      rw [slice_pull]
      exact constant_trivial _ (V.negative.property.2 _)
    · intro x
      change V.positive.val.fiberDimension (circleCollapse (x, 1)) =
        V.negative.val.fiberDimension (circleCollapse (x, 1))
      simpa [circleCollapse, BundleDifference.IsReducedAt] using hV
  · rintro ⟨E,F,⟨r,hr⟩,⟨s,hs⟩,hEF,⟨H,hH⟩⟩
    rcases isEmpty_or_nonempty X with hX | hX
    · letI := hX
      let Z : ComplexBundle (OnePoint (X × ℝ)) :=
        ⟨⟨0,fun _ => 0⟩, continuous_const, fun _ => by simp⟩
      exact ⟨⟨Z,Z⟩,rfl,H,empty_iso _ _⟩
    · letI := hX
      obtain ⟨G,P,eG,gP,pP⟩ := flatten E r hr
      obtain ⟨J,Q,eJ,jQ,qQ⟩ := flatten F s hs
      obtain ⟨U,hU⟩ := descend G P gP pP
      obtain ⟨W,hW⟩ := descend J Q jQ qQ
      have hh (A : ComplexBundle (OnePoint (X × ℝ))) (B : ComplexBundle (X × Circle))
          (hab : A.val.pullback circleCollapse = B.val) (x : X) :
          A.val.fiberDimension OnePoint.infty = B.val.fiberDimension (x, 1) := by
        rw [← hab]
        change A.val.fiberDimension OnePoint.infty =
          A.val.fiberDimension (circleCollapse (x, 1))
        simp [circleCollapse]
      obtain ⟨x⟩ := hX
      have hred : (⟨U,W⟩ : BundleDifference _).IsReducedAt OnePoint.infty := by
        change U.val.fiberDimension OnePoint.infty = W.val.fiberDimension OnePoint.infty
        rw [hh U G hU x, hh W J hW x,
          ← rank_iso E.property.2 G.property.2 eG (x,1),
          ← rank_iso F.property.2 J.property.2 eJ (x,1)]
        exact hEF x
      refine ⟨⟨U,W⟩,hred,H,?_⟩
      change ((D.positive.val.sum (W.val.pullback circleCollapse)).sum H.val).Isomorphic
        (((U.val.pullback circleCollapse).sum D.negative.val).sum H.val)
      rw [hU,hW]
      have h₁ := sum_iso (sum_iso (iso_refl D.positive) (iso_symm eJ)) (iso_refl H)
      have h₂ := sum_iso (sum_iso eG (iso_refl D.negative)) (iso_refl H)
      have h₃ := iso_trans
        (sum_idem _ _ (sum_idem _ _ D.positive.property.2 F.property.2) H.property.2)
        (sum_idem _ _ (sum_idem _ _ E.property.2 D.negative.property.2) H.property.2)
        (sum_idem _ _ (sum_idem _ _ G.property.2 D.negative.property.2) H.property.2)
        hH h₂
      exact iso_trans
        (sum_idem _ _ (sum_idem _ _ D.positive.property.2 J.property.2) H.property.2)
        (sum_idem _ _ (sum_idem _ _ D.positive.property.2 F.property.2) H.property.2)
        (sum_idem _ _ (sum_idem _ _ G.property.2 D.negative.property.2) H.property.2)
        h₁ h₃
