import OMAStatements.S_mo_378109
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

open OMA.S_mo_378109

namespace KMProof

section
variable {R : Type} [CommRing R] {F A B X Y : Type}
  [AddCommGroup F] [Module R F] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y]

lemma graph (a : ExactTwoTermMod R F A X) (b : ExactTwoTermMod R F B Y) :
    ∃ f : X × B →ₗ[R] X × Y, Function.Injective f ∧
      ∀ z, z ∈ LinearMap.range f ↔ a.p z.1 = b.p z.2 := by
  obtain ⟨s, hs⟩ := a.proj Y b.p b.p_surj
  have hp (x : X) : b.p (s x) = a.p x := LinearMap.congr_fun hs x
  let f : X × B →ₗ[R] X × Y :=
    (LinearMap.fst R X B).prod
      ((s.comp (LinearMap.fst R X B)) + b.i.comp (LinearMap.snd R X B))
  refine ⟨f, ?_, ?_⟩
  · rintro ⟨x,u⟩ ⟨y,v⟩ h
    change (x, s x + b.i u) = (y, s y + b.i v) at h
    obtain ⟨rfl, e⟩ := Prod.mk.inj h
    rw [b.i_inj (add_left_cancel e)]
  · rintro ⟨x,y⟩
    constructor
    · rintro ⟨⟨t,u⟩, h⟩
      change (t, s t + b.i u) = (x,y) at h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      have hz : b.i u ∈ LinearMap.ker b.p := by
        rw [← b.exact]
        exact ⟨u,rfl⟩
      change a.p t = b.p (s t + b.i u)
      rw [map_add, hp, LinearMap.mem_ker.mp hz, add_zero]
    · intro h
      have hy : y - s x ∈ LinearMap.range b.i := by
        rw [b.exact, LinearMap.mem_ker, map_sub, hp]
        exact sub_eq_zero.mpr h.symm
      obtain ⟨u,hu⟩ := hy
      refine ⟨(x,u), ?_⟩
      change (x, s x + b.i u) = (x,y)
      rw [hu, add_sub_cancel]

lemma schanuel (a : ExactTwoTermMod R F A X) (b : ExactTwoTermMod R F B Y) :
    Nonempty ((X × B) ≃ₗ[R] (Y × A)) := by
  obtain ⟨f,hf,p⟩ := graph a b
  obtain ⟨g,hg,q⟩ := graph b a
  let e := LinearEquiv.prodComm R Y X
  have h : LinearMap.range f = LinearMap.range (e.toLinearMap.comp g) := by
    ext z
    rw [p, eq_comm, ← q (z.2,z.1)]
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨w, show e (g w) = z by rw [hw]; rfl⟩
    · rintro ⟨w, hw⟩
      exact ⟨w, e.injective hw⟩
  exact ⟨((LinearEquiv.ofInjective f hf).trans (LinearEquiv.ofEq _ _ h)).trans
    (LinearEquiv.ofInjective (e.toLinearMap.comp g) (fun _ _ h => hg (e.injective h))).symm⟩
end

variable {I : Type} {R : I → Type} [∀ i, CommRing (R i)]
  {R₂ : I → I → Type} [∀ i j, CommRing (R₂ i j)]
  {R₃ : I → I → I → Type} [∀ i j k, CommRing (R₃ i j k)]
  {C : CechRingSystem I R R₂ R₃}

lemma iso {E F : VectorBundle C} (f : VBIso E F) :
    E.rank = F.rank ∧ vbDetClass E = vbDetClass F := by
  obtain ⟨i, hi⟩ := C.nonempty_nontrivial
  have h : E.rank = F.rank :=
    invariantBasisNumber_iff_matrix.mp (inferInstance : InvariantBasisNumber (R i))
      _ _ _ _ (f.left_inv i) (f.right_inv i)
  refine ⟨h, ?_⟩
  cases E with
  | mk m g gi a b c =>
    cases F with
    | mk n k ki d e t =>
      change m = n at h
      subst n
      apply Quotient.sound
      refine ⟨fun j => ⟨(f.toHom.mat j).det, (f.invHom.mat j).det,
        by rw [← Matrix.det_mul, f.right_inv, Matrix.det_one],
        by rw [← Matrix.det_mul, f.left_inv, Matrix.det_one]⟩, ?_⟩
      intro j l
      apply Units.ext
      change C.resL j l (f.toHom.mat j).det * (g j l).det =
        (k j l).det * C.resR j l (f.toHom.mat l).det
      rw [RingHom.map_det, RingHom.map_det, ← Matrix.det_mul, ← Matrix.det_mul]
      exact congrArg Matrix.det (f.toHom.compat j l)

lemma same {L M : LineBundleCocycle C} (h : ∀ i j, L.val i j = M.val i j) :
    picClass L = picClass M := by
  apply Quotient.sound
  exact ⟨fun _ => 1, fun i j => by simp [h]⟩

lemma sumDet (E F : VectorBundle C) :
    vbDetClass (vbDirectSum E F) = picMul (vbDetClass E) (vbDetClass F) := by
  change picClass _ = picClass ((vbDetCocycle E).mul (vbDetCocycle F))
  apply same
  intro i j
  apply Units.ext
  exact (Matrix.det_reindex_self finSumFinEquiv
    (Matrix.fromBlocks (E.g i j) 0 0 (F.g i j))).trans
      (Matrix.det_fromBlocks_zero₂₁ _ _ _)

lemma extDet (E F : VectorBundle C) (x) (hx) :
    vbDetClass (vbExtension E F x hx) = picMul (vbDetClass E) (vbDetClass F) := by
  change picClass _ = picClass ((vbDetCocycle E).mul (vbDetCocycle F))
  apply same
  intro i j
  apply Units.ext
  exact (Matrix.det_reindex_self finSumFinEquiv
    (Matrix.fromBlocks (E.g i j) (x i j) 0 (F.g i j))).trans
      (Matrix.det_fromBlocks_zero₂₁ _ _ _)

lemma cancel (a b c d : PicGroup C) (h : picMul a d = picMul c b) :
    picMul a (picInv b) = picMul c (picInv d) := by
  have aux (x y z : PicGroup C) :
      picMul (picMul x y) (picMul (picInv y) (picInv z)) = picMul x (picInv z) := by
    obtain ⟨u,rfl⟩ := Quotient.exists_rep x
    obtain ⟨v,rfl⟩ := Quotient.exists_rep y
    obtain ⟨w,rfl⟩ := Quotient.exists_rep z
    exact same (L := (u.mul v).mul (v.inv.mul w.inv)) (M := u.mul w.inv)
      (fun i j => by simp [LineBundleCocycle.mul, LineBundleCocycle.inv, mul_assoc])
  have comm (x y : PicGroup C) : picMul x y = picMul y x := by
    obtain ⟨u,rfl⟩ := Quotient.exists_rep x
    obtain ⟨v,rfl⟩ := Quotient.exists_rep y
    exact same (L := u.mul v) (M := v.mul u) (fun _ _ => mul_comm _ _)
  rw [← aux a d b, h, comm (picInv d), aux]

lemma distribute (a b c d : PicGroup C) :
    picMul (picMul a b) (picInv (picMul c d)) =
      picMul (picMul a (picInv c)) (picMul b (picInv d)) := by
  obtain ⟨u,rfl⟩ := Quotient.exists_rep a
  obtain ⟨v,rfl⟩ := Quotient.exists_rep b
  obtain ⟨w,rfl⟩ := Quotient.exists_rep c
  obtain ⟨t,rfl⟩ := Quotient.exists_rep d
  exact same (L := (u.mul v).mul (w.mul t).inv) (M := (u.mul w.inv).mul (v.mul t.inv))
    (fun i j => by simp only [LineBundleCocycle.mul, LineBundleCocycle.inv, mul_inv]
                   exact mul_mul_mul_comm _ _ _ _)

def trivialVB (C : CechRingSystem I R R₂ R₃) (n : ℕ) : VectorBundle C where
  rank := n
  g _ _ := 1
  gInv _ _ := 1
  g_mul_gInv _ _ := one_mul _
  gInv_mul_g _ _ := one_mul _
  cocycle _ _ _ := by simp

def line (L : LineBundleCocycle C) : VectorBundle C where
  rank := 1
  g i j := Matrix.of fun _ _ => ↑(L.val i j)
  gInv i j := Matrix.of fun _ _ => ↑(L.val i j)⁻¹
  g_mul_gInv i j := by
    ext a b
    simp [Matrix.mul_apply, Matrix.one_apply, Subsingleton.elim a b]
  gInv_mul_g i j := by
    ext a b
    simp [Matrix.mul_apply, Matrix.one_apply, Subsingleton.elim a b]
  cocycle i j k := by
    ext a b
    simp only [Matrix.mul_apply, Fin.sum_univ_one]
    exact congrArg Units.val (L.cocycle i j k)

lemma realize (L : LineBundleCocycle C) (n : ℤ) :
    ∃ r : TwoTermResolution C,
      kmClass r = (picClass L, n) ∧ (0 ≤ n → r.E₁.rank ≤ r.E₀.rank) := by
  let A := trivialVB C ((-n).toNat + 1)
  let B := trivialVB C n.toNat
  let r : TwoTermResolution C :=
    ⟨A, vbDirectSum (line L) B, ⟨fun _ => 0, fun i j => by
      ext a b
      simp [Matrix.mul_apply]⟩⟩
  have hr : kmRank r = n := by
    change ((1 + n.toNat : ℕ) : ℤ) - (((-n).toNat + 1 : ℕ) : ℤ) = n
    omega
  refine ⟨r, Prod.ext ?_ hr, ?_⟩
  · change picMul (vbDetClass (vbDirectSum (line L) B)) (picInv (vbDetClass A)) = _
    rw [sumDet]
    apply same (L := ((vbDetCocycle (line L)).mul (vbDetCocycle B)).mul (vbDetCocycle A).inv)
      (M := L)
    intro i j
    apply Units.ext
    change (Matrix.of (fun _ _ : Fin 1 => (L.val i j : R₂ i j))).det *
      (1 : Matrix (Fin n.toNat) (Fin n.toNat) (R₂ i j)).det *
      (1 : Matrix (Fin ((-n).toNat + 1)) (Fin ((-n).toNat + 1)) (R₂ i j)).det = _
    simp
  · unfold kmRank at hr
    omega

variable {S : I → Type} [∀ i, CommRing (S i)]
  {S₂ : I → I → Type} [∀ i j, CommRing (S₂ i j)]
  {S₃ : I → I → I → Type} [∀ i j k, CommRing (S₃ i j k)]
  {D : CechRingSystem I S S₂ S₃}

lemma base (φ : CechRingHom C D) (r : TwoTermResolution C) :
    kmClass (resPullback φ r) = (picPullback φ (kmDet r), kmRank r) := by
  refine Prod.ext ?_ rfl
  apply same (L := (vbDetCocycle (vbPullback φ r.E₀)).mul
      (vbDetCocycle (vbPullback φ r.E₁)).inv)
    (M := LineBundleCocycle.pullback φ ((vbDetCocycle r.E₀).mul (vbDetCocycle r.E₁).inv))
  intro i j
  simp only [LineBundleCocycle.mul, LineBundleCocycle.inv, LineBundleCocycle.pullback,
    map_mul, map_inv]
  congr 2 <;> apply Units.ext <;> exact (RingHom.map_det _ _).symm

end KMProof

open KMProof

theorem OMA.solution : type_of% @OMA.S_mo_378109.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ F _ _ A X B Y _ _ _ _ _ _ _ _ a b
    exact schanuel a b
  · intro I R _ P _ Q _ C a b h
    obtain ⟨f⟩ := h
    obtain ⟨hr,hd⟩ := iso f
    rw [sumDet, sumDet] at hd
    refine Prod.ext (KMProof.cancel _ _ _ _ hd) ?_
    change a.E₀.rank + b.E₁.rank = b.E₀.rank + a.E₁.rank at hr
    change kmRank a = kmRank b
    unfold kmRank
    omega
  · intro I R _ P _ Q _ C a b c h
    obtain ⟨r₀,d₀⟩ := iso h.iso₀
    obtain ⟨r₁,d₁⟩ := iso h.iso₁
    constructor
    · unfold kmDet
      rw [d₀, d₁, extDet, extDet]
      exact distribute _ _ _ _
    · change b.E₀.rank = a.E₀.rank + c.E₀.rank at r₀
      change b.E₁.rank = a.E₁.rank + c.E₁.rank at r₁
      unfold kmRank
      omega
  · intro I R _ P _ Q _ S _ U _ V _ C D φ r
    exact base φ r
  · intro I R _ P _ Q _ S _ U _ V _ T _ W _ Z _ C D E φ ψ L r
    obtain ⟨l,rfl⟩ := Quotient.exists_rep L
    exact ⟨rfl, rfl, rfl, rfl⟩
  · intro I R _ P _ Q _ C L n
    obtain ⟨l,rfl⟩ := Quotient.exists_rep L
    exact realize l n
