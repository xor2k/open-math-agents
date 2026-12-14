import OMAStatements.S_mo_130337
import Mathlib.RingTheory.TensorProduct.Maps

open OMA.S_mo_130337 TensorProduct
open ExteriorAlgebra (ι)
open scoped TensorProduct
noncomputable section
namespace Helper
variable {R M N V W : Type} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]
variable (φ : M →ₗ[R] R) (δ : V →ₗ[R] M)

lemma ei (P : ExteriorAlgebra R M → Prop) (one : P 1)
    (sm : ∀ (r : R) x, P x → P (r • x))
    (add : ∀ x y, P x → P y → P (x+y))
    (step : ∀ m x, P x → P (ι R m * x)) (a) : P a := by
  suffices ∀ b, P b → P (a*b) by simpa using this 1 one
  induction a using ExteriorAlgebra.induction with
  | algebraMap r => simpa [Algebra.smul_def] using sm r
  | ι m => exact step m
  | mul x y hx hy => intro b hb; rw [mul_assoc]; exact hx _ (hy _ hb)
  | add x y hx hy => intro b hb; rw [add_mul]; exact add _ _ (hx _ hb) (hy _ hb)

lemma sndA (a : ExteriorAlgebra R M) : (koszulAction φ a (0,1)).2 = a := by
  induction a using ei with
  | one => simp
  | sm r x h => simp [h]
  | add x y h k => simp [h,k]
  | step m x h =>
    rw [map_mul, Module.End.mul_apply]
    unfold koszulAction at *
    rw [ExteriorAlgebra.lift_ι_apply]
    exact congrArg (ι R m * ·) h

lemma ds (m : M) (x : ExteriorAlgebra R M) :
    koszulDiff φ (ι R m * x) = -(ι R m * koszulDiff φ x) + φ m • x := by
  change (koszulAction φ (ι R m * x) (0,1)).1 = _
  rw [map_mul, Module.End.mul_apply]
  have h := sndA φ x
  unfold koszulAction at *
  rw [ExteriorAlgebra.lift_ι_apply]
  exact congrArg (fun z => -(ι R m * koszulDiff φ x) + φ m • z) h

lemma d1 : koszulDiff φ 1 = 0 := by simp [koszulDiff]

lemma dg (m : M) : koszulDiff φ (ι R m) = algebraMap R _ (φ m) := by
  simpa [d1, Algebra.smul_def] using ds φ m 1

lemma dl (a b : ExteriorAlgebra R M) :
    koszulDiff φ (a*b) = koszulDiff φ a * b + parityAut R M a * koszulDiff φ b := by
  induction a using ei with
  | one => simp [d1]
  | sm r x h => simp only [smul_mul_assoc, map_smul, h, smul_add]
  | add x y h k => simp only [add_mul,map_add,h,k,add_add_add_comm]
  | step m x h =>
    rw [mul_assoc, ds, h, ds, map_mul]
    simp [parityAut, mul_add, add_mul, smul_mul_assoc, mul_assoc, add_assoc,
      add_comm, add_left_comm]

lemma dd (a : ExteriorAlgebra R M) : koszulDiff φ (koszulDiff φ a) = 0 := by
  induction a using ei with
  | one => simp [d1]
  | sm r x h => simp [h]
  | add x y h k => simp [h,k]
  | step m x h => rw [ds,map_add,map_neg,ds]; simp [h]

lemma df (ψ : N →ₗ[R] R) (f : M →ₗ[R] N) (e : ψ.comp f = φ)
    (a : ExteriorAlgebra R M) : koszulDiff ψ (extMap f a) = extMap f (koszulDiff φ a) := by
  subst φ
  induction a using ei with
  | one => simp [d1]
  | sm r x h => simp [h]
  | add x y h k => simp [h,k]
  | step m x h =>
    unfold extMap at *
    simp [ds,h]

lemma si (P : SymmetricAlgebra R M → Prop) (one : P 1)
    (sm : ∀ (r : R) x, P x → P (r • x))
    (add : ∀ x y, P x → P y → P (x+y))
    (step : ∀ m x, P x → P (SymmetricAlgebra.ι R M m * x)) (a) : P a := by
  suffices ∀ b, P b → P (a*b) by simpa using this 1 one
  induction a using SymmetricAlgebra.induction with
  | algebraMap r => simpa [Algebra.smul_def] using sm r
  | ι m => exact step m
  | mul x y hx hy => intro b hb; rw [mul_assoc]; exact hx _ (hy _ hb)
  | add x y hx hy => intro b hb; rw [add_mul]; exact add _ _ (hx _ hb) (hy _ hb)

abbrev X (V : Type) [AddCommGroup V] [Module R V] (m : M) : KTAlg R M V :=
  1 ⊗ₜ[R] ι R m

abbrev Y (M : Type) [AddCommGroup M] [Module R M] (v : V) : KTAlg R M V :=
  SymmetricAlgebra.ι R V v ⊗ₜ[R] 1

lemma tf (F : SymmetricAlgebra R V →ₐ[R]
    TrivSqZeroExt (SymmetricAlgebra R V) (KTAlg R M V))
    (h : ∀ v, (F (SymmetricAlgebra.ι R V v)).fst = SymmetricAlgebra.ι R V v)
    (s) : (F s).fst = s := by
  induction s using si with
  | one => simp
  | sm r x k => simp [k]
  | add x y k l => simp [k,l]
  | step v x k => simp [h,k]

lemma act (s : SymmetricAlgebra R V) (a : KTAlg R M V) :
    s • a = (s ⊗ₜ[R] (1 : ExteriorAlgebra R M)) * a := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add x y h k => rw [smul_add,mul_add,h,k]
  | tmul t x => rw [Algebra.TensorProduct.tmul_mul_tmul,one_mul]; rfl

lemma ts (v : V) (s : SymmetricAlgebra R V) :
    tateDer δ (SymmetricAlgebra.ι R V v * s) =
      Y (R := R) M v * tateDer δ s + X (R := R) V (δ v) * (s ⊗ₜ[R] 1) := by
  simp [tateDer, TrivSqZeroExt.snd_mul, Y, X]
  rw [tf _ (by intro w; simp)]
  erw [act,act]
  simp

lemma t1 : tateDer δ 1 = 0 := by simp [tateDer]

lemma ac (m : M) (s : SymmetricAlgebra R V) :
    tateDer δ s * X (R := R) V m = -(X (R := R) V m * tateDer δ s) := by
  induction s using si with
  | one => simp [t1]
  | sm r x h => simp [smul_mul_assoc,mul_smul_comm,h]
  | add x y h k => simp [add_mul,mul_add,h,k,add_comm]
  | step v x h =>
    rw [ts,add_mul,mul_add,neg_add,mul_assoc,h]
    rw [mul_neg (Y (R := R) M v) (X (R := R) V m * tateDer δ x)]
    congr 1
    · rw [← mul_assoc, ← mul_assoc]
      simp [X,Y,Algebra.TensorProduct.tmul_mul_tmul]
    · have e := eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := R) (δ v) m)
      simp [X,Algebra.TensorProduct.tmul_mul_tmul,e,tmul_neg]

lemma dt (s : SymmetricAlgebra R V) (x : ExteriorAlgebra R M) :
    ktDiff φ δ (s ⊗ₜ[R] x) = s ⊗ₜ[R] koszulDiff φ x + tateDer δ s * (1 ⊗ₜ[R] x) := rfl

lemma dx (m : M) (a : KTAlg R M V) :
    ktDiff φ δ (X (R := R) V m * a) =
      -(X (R := R) V m * ktDiff φ δ a) + φ m • a := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add x y h k => rw [mul_add,map_add,h,k,map_add,mul_add,neg_add,smul_add,add_add_add_comm]
  | tmul s x =>
    have h := ac δ m s
    unfold X at *
    rw [Algebra.TensorProduct.tmul_mul_tmul,one_mul,dt,ds,dt,mul_add,neg_add,
      TensorProduct.tmul_add, TensorProduct.tmul_neg,TensorProduct.tmul_smul,
      ← mul_assoc]
    rw [← neg_mul (X (R := R) V m * tateDer δ s) (1 ⊗ₜ[R] x), ← h]
    simp [mul_assoc,add_assoc,add_comm,add_left_comm]

lemma dy (v : V) (a : KTAlg R M V) :
    ktDiff φ δ (Y (R := R) M v * a) =
      X (R := R) V (δ v) * a + Y (R := R) M v * ktDiff φ δ a := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add x y h k => rw [mul_add,map_add,h,k,map_add,mul_add,mul_add,add_add_add_comm]
  | tmul s x =>
    unfold Y
    rw [Algebra.TensorProduct.tmul_mul_tmul,one_mul,dt,ts,dt]
    simp [Y,X,add_mul,mul_add,mul_assoc,add_assoc,add_comm,add_left_comm]

lemma ki (P : KTAlg R M V → Prop) (one : P 1)
    (sm : ∀ (r : R) x, P x → P (r • x))
    (add : ∀ x y, P x → P y → P (x+y))
    (odd : ∀ m x, P x → P (X (R := R) V m * x))
    (even : ∀ v x, P x → P (Y (R := R) M v * x)) (a) : P a := by
  induction a using TensorProduct.induction_on with
  | zero => simpa using sm 0 1 one
  | add x y h k => exact add x y h k
  | tmul s x =>
    induction s using si with
    | sm r s h => simpa [← TensorProduct.smul_tmul'] using sm r _ h
    | add s t h k => rw [add_tmul]; exact add _ _ h k
    | step v s h => simpa [Y] using even v _ h
    | one =>
      induction x using ei with
      | one => exact one
      | sm r x h => rw [tmul_smul]; exact sm _ _ h
      | add x y h k => rw [tmul_add]; exact add _ _ h k
      | step m x h => simpa [X] using odd m _ h

lemma D1 : ktDiff φ δ 1 = 0 := by
  change ktDiff φ δ ((1 : SymmetricAlgebra R V) ⊗ₜ[R] (1 : ExteriorAlgebra R M)) = _
  simp [dt,t1,d1]

lemma DD (e : φ.comp δ = 0) (a : KTAlg R M V) : ktDiff φ δ (ktDiff φ δ a) = 0 := by
  induction a using ki with
  | one => simp [D1]
  | sm r x h => simp [h]
  | add x y h k => simp [h,k]
  | odd m x h => rw [dx,map_add,map_neg,dx]; simp [h]
  | even v x h =>
    have z : φ (δ v) = 0 := DFunLike.congr_fun e v
    rw [dy,map_add,dx,dy]; simp [z,h]

set_option maxHeartbeats 800000 in
lemma DL (a b : KTAlg R M V) : ktDiff φ δ (a*b) =
    ktDiff φ δ a * b + ktParity R M V a * ktDiff φ δ b := by
  let p : KTAlg R M V →ₐ[R] KTAlg R M V :=
    Algebra.TensorProduct.map (AlgHom.id R _) (parityAut R M)
  have px (m : M) : p (X V m) = -X (R := R) V m := by
    simp [p,X,parityAut,tmul_neg]
  have py (v : V) : p (Y M v) = Y (R := R) M v := by simp [p,Y]
  change _ = _ + p a * _
  induction a using ki with
  | one => simp [D1]
  | sm r x h => simp only [smul_mul_assoc,map_smul,h,smul_add]
  | add x y h k => simp only [add_mul,map_add,h,k,add_add_add_comm]
  | odd m x h =>
    rw [mul_assoc,dx,h,dx,map_mul,px]
    simp only [mul_add,add_mul,smul_mul_assoc,mul_assoc,neg_add,neg_mul]
    rw [add_right_comm, neg_mul (X (R := R) V m * ktDiff φ δ x) b,
      neg_mul (X (R := R) V m) (p x * ktDiff φ δ b),mul_assoc]
  | even v x h =>
    rw [mul_assoc,dy,h,dy,map_mul,py]
    simp [mul_add,add_mul,mul_assoc,add_assoc]

lemma DF (ψ : N →ₗ[R] R) (δ' : W →ₗ[R] N) (f : M →ₗ[R] N) (g : V →ₗ[R] W)
    (e : ψ.comp f = φ) (u : f.comp δ = δ'.comp g) (a : KTAlg R M V) :
    ktDiff ψ δ' (TensorProduct.map (symMap g).toLinearMap (extMap f).toLinearMap a) =
      TensorProduct.map (symMap g).toLinearMap (extMap f).toLinearMap (ktDiff φ δ a) := by
  let F : KTAlg R M V →ₐ[R] KTAlg R N W :=
    Algebra.TensorProduct.map (symMap g) (extMap f)
  have fx (m : M) : F (X V m) = X (R := R) W (f m) := by simp [F,X,extMap]
  have fy (v : V) : F (Y M v) = Y (R := R) N (g v) := by simp [F,Y,symMap]
  change ktDiff ψ δ' (F a) = F _
  subst φ
  induction a using ki with
  | one => simp [D1]
  | sm r x h => simp [h]
  | add x y h k => simp [h,k]
  | odd m x h => rw [map_mul,fx,dx,dx]; simp [fx,h]
  | even v x h =>
    have z : f (δ v) = δ' (g v) := DFunLike.congr_fun u v
    rw [map_mul,fy,dy,dy]; simp [fx,fy,h,z]

abbrev oppositeModule (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] : Module Rᵐᵒᵖ M where
  smul r m := r.unop • m
  one_smul := one_smul R
  mul_smul r s m := by
    change (s.unop * r.unop) • m = r.unop • (s.unop • m)
    rw [mul_comm,mul_smul]
  smul_zero r := smul_zero r.unop
  smul_add r := smul_add r.unop
  add_smul r s := add_smul r.unop s.unop
  zero_smul := zero_smul R

lemma fe [opM : Module Rᵐᵒᵖ M] [cen : IsCentralScalar R M]
    (F : ExteriorAlgebra R M →ₐ[R] TrivSqZeroExt R M)
    (h : ∀ m, (F (ι R m)).fst = 0) (x) :
    (F x).fst = (ExteriorAlgebra.lift R ⟨(0 : M →ₗ[R] R), fun _ => by simp⟩) x := by
  induction x using ei with
  | one => simp
  | sm r x k => simp [k]
  | add x y k l => simp [k,l]
  | step m x k => simp [h]

lemma fs [opM : Module Rᵐᵒᵖ V] [cen : IsCentralScalar R V]
    (F : SymmetricAlgebra R V →ₐ[R] TrivSqZeroExt R V)
    (h : ∀ v, (F (SymmetricAlgebra.ι R V v)).fst = 0) (s) :
    (F s).fst = SymmetricAlgebra.lift (0 : V →ₗ[R] R) s := by
  induction s using si with
  | one => simp
  | sm r x k => simp [k]
  | add x y k l => simp [k,l]
  | step v x k => simp [h]

lemma pm (m : M) (a : KTAlg R M V) :
    ktIndecM R M V (X (R := R) V m * a) = ktAug R M V a • m := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add x y h k => simp [mul_add,h,k,add_smul]
  | tmul s x =>
    simp [X,ktIndecM,ktAug,TrivSqZeroExt.snd_mul]
    letI := oppositeModule R M
    haveI : IsCentralScalar R M := ⟨fun _ _ => rfl⟩
    erw [fe (opM := oppositeModule R M) (cen := ⟨fun _ _ => rfl⟩),mul_smul]
    · rfl
    · intro w; erw [ExteriorAlgebra.lift_ι_apply]; rfl

lemma pv (v : V) (a : KTAlg R M V) :
    ktIndecV R M V (Y (R := R) M v * a) = ktAug R M V a • v := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add x y h k => simp [mul_add,h,k,add_smul]
  | tmul s x =>
    simp [Y,ktIndecV,ktAug,TrivSqZeroExt.snd_mul]
    letI := oppositeModule R V
    haveI : IsCentralScalar R V := ⟨fun _ _ => rfl⟩
    erw [fs (opM := oppositeModule R V) (cen := ⟨fun _ _ => rfl⟩),mul_comm,mul_smul]
    · rfl
    · intro w; erw [SymmetricAlgebra.lift_ι_apply]; rfl

lemma zx (m : M) (a : KTAlg R M V) :
    ktAug R M V (X (R := R) V m * a) = 0 ∧ ktIndecV R M V (X (R := R) V m * a) = 0 := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add x y h k => simp [mul_add,h.1,h.2,k.1,k.2]
  | tmul s x => simp [X,ktAug,ktIndecV]

lemma zy (v : V) (a : KTAlg R M V) :
    ktAug R M V (Y (R := R) M v * a) = 0 ∧ ktIndecM R M V (Y (R := R) M v * a) = 0 := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add x y h k => simp [mul_add,h.1,h.2,k.1,k.2]
  | tmul s x => simp [Y,ktAug,ktIndecM]

lemma aug1 : ktAug R M V 1 = 1 := by
  change ktAug R M V ((1 : SymmetricAlgebra R V) ⊗ₜ[R] (1 : ExteriorAlgebra R M)) = _
  simp [ktAug]

lemma prod (a b : KTAlg R M V) (hb : ktAug R M V b = 0) :
    ktAug R M V (a*b) = 0 ∧
    ktIndecM R M V (a*b) = ktAug R M V a • ktIndecM R M V b ∧
    ktIndecV R M V (a*b) = ktAug R M V a • ktIndecV R M V b := by
  induction a using ki with
  | one => simp [aug1,hb]
  | sm r x h => simp [smul_mul_assoc,h.1,h.2.1,h.2.2,mul_smul]
  | add x y h k => simp [add_mul,h.1,h.2.1,h.2.2,k.1,k.2.1,k.2.2,add_smul]
  | odd m x h =>
    rw [mul_assoc,pm,h.1,(zx m x).1]
    simp [(zx m (x*b)).1,(zx m (x*b)).2]
  | even v x h =>
    rw [mul_assoc,pv,h.1,(zy v x).1]
    simp [(zy v (x*b)).1,(zy v (x*b)).2]

lemma DX (m : M) : ktDiff φ δ (X V m) = algebraMap R _ (φ m) := by
  have h := dx φ δ m 1
  simp [D1] at h
  exact h.trans (Algebra.algebraMap_eq_smul_one (φ m)).symm

lemma DY (v : V) : ktDiff φ δ (Y M v) = X (R := R) V (δ v) := by
  simpa [D1] using dy φ δ v 1

end Helper
open Helper

theorem OMA.solution : type_of% @OMA.S_mo_130337.main := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩
  · intro R M _ _ _ φ a b m
    exact ⟨dg φ m,dl φ a b,dd φ a⟩
  · intro R M N _ _ _ _ _ φ ψ f
    exact df φ ψ f
  · intro R M V _ _ _ _ _ φ δ h
    exact ⟨DX φ δ,DY φ δ,DL φ δ,DD φ δ h⟩
  · intro R M N V W _ _ _ _ _ _ _ _ _ φ ψ δ δ' f g
    exact DF φ δ ψ δ' f g
  · intro R M _ _ _ φ m hm
    let v : LinearMap.ker φ := ⟨m,hm⟩
    exact ⟨Y (R := R) M v,DY φ (LinearMap.ker φ).subtype v⟩
  · intro R M V _ _ _ _ _ m v a b
    have hx := zx m (1 : KTAlg R M V)
    have hy := zy v (1 : KTAlg R M V)
    rw [mul_one] at hx hy
    refine ⟨aug1,hx.1,hy.1,?_,hy.2,hx.2,?_,?_⟩
    · simpa [aug1] using pm m (1 : KTAlg R M V)
    · simpa [aug1] using pv v (1 : KTAlg R M V)
    · intro ha hb
      simpa [ha] using (Helper.prod a b hb).2
