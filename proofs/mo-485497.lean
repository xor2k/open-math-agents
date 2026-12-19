import OMAStatements.S_mo_485497
noncomputable section
open OMA.S_mo_485497 Matrix Polynomial CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace Cusp
abbrev R := ℂ[X]
abbrev D := DualNumber ℂ
def j : R →ₐ[ℂ] D := aeval DualNumber.eps
def o : R →ₐ[ℂ] D := aeval 0
def c : R →ₐ[ℂ] R := aeval 0

variable {m n k : Type} [Fintype m] [Fintype n] [Fintype k]
  [DecidableEq m] [DecidableEq n] [DecidableEq k]
def d (M : Matrix m n R) := M.map j - M.map o

lemma diff (p : R) : ∃ t : D, j p - o p = DualNumber.eps * t := by
  obtain ⟨q,hq⟩ := (X_dvd_iff (f := p - C (p.coeff 0))).mpr (by simp)
  have e := congrArg (fun x => j x - o x) hq
  exact ⟨j q, by simpa [j,o, sub_sub_sub_cancel_right] using e⟩

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
lemma dm (M : Matrix m n R) : ∃ T : Matrix m n D, d M = DualNumber.eps (R := ℂ) • T := by
  choose t ht using diff
  exact ⟨M.map t, by ext i l : 1; exact ht _⟩

omit [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq n] [DecidableEq k] in
lemma prod (M : Matrix m n R) (N : Matrix n k R) :
    d (M * N) = d M * N.map o + M.map o * d N := by
  have z : d M * d N = 0 := by
    obtain ⟨S,h⟩ := dm M
    obtain ⟨T,g⟩ := dm N
    rw [h,g,Matrix.smul_mul, Matrix.mul_smul, smul_smul, DualNumber.eps_mul_eps, zero_smul]
  unfold d at *
  rw [Matrix.map_mul, Matrix.map_mul]
  simp only [Matrix.sub_mul, Matrix.mul_sub] at *
  exact sub_eq_zero.mp (by rw [← z]; abel)

lemma van (M N : Matrix m m R) (h : M * N = 1) (u : M.map o = 1) :
    trace (d M) = 0 := by
  obtain ⟨r,_,e⟩ := Polynomial.isUnit_iff.mp
    (IsUnit.of_mul_eq_one _ (by rw [← det_mul M N, h, det_one]) : IsUnit M.det)
  have v : (M.map j).det = 1 := by
    change (j.mapMatrix M).det = 1
    rw [← AlgHom.map_det, ← e]
    have w := congrArg Matrix.det u
    change (o.mapMatrix M).det = _ at w
    rw [← AlgHom.map_det, ← e, det_one] at w
    simpa [j,o] using w
  obtain ⟨T,t⟩ := dm M
  rw [show M.map j = 1 + (DualNumber.eps : D) • T by
        rw [← t,d,u]; abel, det_one_add_smul, DualNumber.eps_pow_two, mul_zero, add_zero] at v
  rw [t, trace_smul, smul_eq_mul, mul_comm]
  exact add_left_cancel (v.trans (add_zero _).symm)

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
lemma oc (M : Matrix m n R) : (M.map c).map o = M.map o := by
  have h : o.comp c = o := by ext1; simp [c,o]
  exact congrArg (fun f : R →ₐ[ℂ] D => M.map f) h

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
lemma dc (M : Matrix m n R) : d (M.map c) = 0 := by
  have h : j.comp c = o := by ext1; simp [c,o,j]
  rw [d,oc,sub_eq_zero]
  exact congrArg (fun f : R →ₐ[ℂ] D => M.map f) h

lemma rect (P : Matrix m n R) (Q : Matrix n m R) (h : P * Q = 1) (g : Q * P = 1) :
    trace (d P * Q.map o) = 0 := by
  have v := van (P * Q.map c) (P.map c * Q) (by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Q.map c), ← Matrix.map_mul,g,
        Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul,h]) (by rw [Matrix.map_mul,oc,← Matrix.map_mul,h,Matrix.map_one _ (map_zero _) (map_one _)])
  rwa [prod,dc,oc,Matrix.mul_zero,add_zero] at v

def wt (U : Matrix m n R) (V : Matrix n m R) := trace (d U * V.map o)

lemma same (U : Matrix m n R) (V : Matrix n m R) (S : Matrix m k R) (T : Matrix k m R)
    (a : V * U = 1) (b : T * S = 1) (e : U * V = S * T) : wt U V = wt S T := by
  let P := V * S
  let Q := T * U
  have p : U * P = S := by unfold P; rw [← Matrix.mul_assoc,e,Matrix.mul_assoc,b,Matrix.mul_one]
  have q : Q * V = T := by unfold Q; rw [Matrix.mul_assoc,e,← Matrix.mul_assoc,b,Matrix.one_mul]
  have h : P * Q = 1 := by rw [show P = V * S from rfl,Matrix.mul_assoc,show S * Q = U by
                                    unfold Q; rw [← Matrix.mul_assoc,← e,Matrix.mul_assoc,a,Matrix.mul_one],a]
  have g : Q * P = 1 := by rw [show Q = T * U from rfl, Matrix.mul_assoc,p,b]
  unfold wt
  conv_rhs => rw [← p,← q,prod,Matrix.map_mul (L := Q) (M := V),Matrix.add_mul,trace_add]
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (P.map o),← Matrix.map_mul (L := P) (M := Q),h,Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.one_mul,Matrix.mul_assoc,trace_mul_comm (U.map o),Matrix.mul_assoc (d P), Matrix.mul_assoc (Q.map o),← Matrix.map_mul (L := V) (M := U),a,
      Matrix.map_one _ (map_zero _) (map_one _),Matrix.mul_one,rect P Q h g,add_zero]

section
variable {B : Type} [CommRing B]
lemma tm (P : Matrix m m B) : LinearMap.toMatrix' P.mulVecLin = P := by
  ext i l
  simp [LinearMap.toMatrix'_apply]

omit [DecidableEq m] in
lemma fixP (P : Matrix m m B) (h : P * P = P) (x : LinearMap.range P.mulVecLin) :
    P.mulVecLin.rangeRestrict x.val = x := by
  obtain ⟨_,y,rfl⟩ := x
  apply Subtype.ext
  change P *ᵥ P *ᵥ y = P *ᵥ y
  rw [mulVec_mulVec,h]
end

structure Frame (P : Matrix m m R) where
  l : ℕ
  U : Matrix m (Fin l) R
  V : Matrix (Fin l) m R
  a : V * U = 1
  b : U * V = P

def frame (P : Matrix m m R) (h : P * P = P) : Frame P := by
  let L := P.mulVecLin
  let e := (Module.finBasis R (LinearMap.range L)).equivFun
  refine ⟨_,LinearMap.toMatrix' ((LinearMap.range L).subtype ∘ₗ e.symm.toLinearMap),
    LinearMap.toMatrix' (e.toLinearMap ∘ₗ L.rangeRestrict),?_,?_⟩
  · rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    congr 1
    apply LinearMap.ext
    intro x
    change e (P.mulVecLin.rangeRestrict (e.symm x).val) = x
    rw [fixP P h, e.apply_symm_apply]
  · rw [← LinearMap.toMatrix'_comp]
    refine Eq.trans ?_ (tm P)
    congr 1
    apply LinearMap.ext
    intro x
    change (e.symm (e (L.rangeRestrict x))).val = _
    rw [e.symm_apply_apply]
    rfl

variable {A : Test} {H : Grp Base} {a : Action A H}
  {E F G : Bundle a}
def mat (f : E.sections →ₗ[A] F.sections) :=
  LinearMap.toMatrix' (F.sections.subtype ∘ₗ f ∘ₗ E.idem.mulVecLin.rangeRestrict)
lemma mc (f : F.sections →ₗ[A] G.sections) (g : E.sections →ₗ[A] F.sections) :
    mat (E := F) (F := G) f * mat (E := E) (F := F) g =
      mat (E := E) (F := G) (f ∘ₗ g) := by
  unfold mat
  rw [← LinearMap.toMatrix'_comp]
  congr 1
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply,Submodule.subtype_apply,fixP F.idem F.idem_sq]
lemma mi (E : Bundle a) : mat (E := E) (F := E) LinearMap.id = E.idem := tm _
lemma mz (E F : Bundle a) : mat (E := E) (F := F) 0 = 0 := by simp [mat]
lemma ma (f g : E.sections →ₗ[A] E.sections) :
    mat (E := E) (F := E) f + mat (E := E) (F := E) g =
      mat (E := E) (F := E) (f + g) := by simp [mat,LinearMap.comp_add,LinearMap.add_comp]

lemma splitM (f : BundleHom E F) (g : BundleHom F G)
    (i : Function.Injective f.sections) (h : Function.Exact f.sections g.sections)
    (s : Function.Surjective g.sections) :
    ∃ (L : Matrix (Fin F.n) (Fin E.n) A) (M : Matrix (Fin E.n) (Fin F.n) A)
      (N : Matrix (Fin F.n) (Fin G.n) A) (O : Matrix (Fin G.n) (Fin F.n) A),
      M * L = E.idem ∧ O * N = G.idem ∧ M * N = 0 ∧ O * L = 0 ∧
        L * M + N * O = F.idem ∧ L * E.idem = L ∧ N * G.idem = N := by
  obtain ⟨l,hl⟩ := Module.projective_lifting_property g.sections
    G.idem.mulVecLin.rangeRestrict s
  have t : g.sections ∘ₗ (l ∘ₗ G.sections.subtype) = LinearMap.id := by
    rw [← LinearMap.comp_assoc,hl]
    exact LinearMap.ext (fixP _ G.idem_sq)
  let e := (h.splitSurjectiveEquiv i ⟨_,t⟩).val
  let L := e.symm.toLinearMap ∘ₗ LinearMap.inl A E.sections G.sections
  let M := LinearMap.fst A E.sections G.sections ∘ₗ e.toLinearMap
  let N := e.symm.toLinearMap ∘ₗ LinearMap.inr A E.sections G.sections
  let O := LinearMap.snd A E.sections G.sections ∘ₗ e.toLinearMap
  refine ⟨mat (E := E) (F := F) L,mat (E := F) (F := E) M,
    mat (E := G) (F := F) N,mat (E := F) (F := G) O,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [mc,show M ∘ₗ L = LinearMap.id by ext1; simp [M,L],mi]
  · rw [mc,show O ∘ₗ N = LinearMap.id by ext1; simp [O,N],mi]
  · rw [mc,show M ∘ₗ N = 0 by ext1; simp [M,N],mz]
  · rw [mc,show O ∘ₗ L = 0 by ext1; simp [O,L],mz]
  · rw [mc,mc,ma,show L ∘ₗ M + N ∘ₗ O = LinearMap.id by
          ext1 x
          apply e.injective
          simp [L,M,N,O],mi]
  · rw [← mi E,mc,LinearMap.comp_id]
  · rw [← mi G,mc,LinearMap.comp_id]

variable (ρ : A →ₐ[ℂ] R) (flat : ∀ x, j (ρ x) = o (ρ x))
def fr (E : Bundle a) := frame (E.idem.map ρ) (by rw [← Matrix.map_mul,E.idem_sq])
def score (E : Bundle a) := wt (fr ρ E).U (fr ρ E).V
lemma score_eq (E : Bundle a) (U : Matrix (Fin E.n) n R) (V : Matrix n (Fin E.n) R)
    (u : V * U = 1) (v : U * V = E.idem.map ρ) : score ρ E = wt U V :=
  same _ _ _ _ (fr ρ E).a u ((fr ρ E).b.trans v.symm)

include flat in
lemma move (E : Bundle a) (L : Matrix m (Fin E.n) A) (M : Matrix (Fin E.n) m A)
    (h : M * L = E.idem) :
    wt (L.map ρ * (fr ρ E).U) ((fr ρ E).V * M.map ρ) = score ρ E := by
  have z : d (L.map ρ) = 0 := by
    rw [d,sub_eq_zero]; ext i l : 1; exact flat _
  let U := (fr ρ E).U
  let V := (fr ρ E).V
  have q : V * M.map ρ * L.map ρ = V := by
    rw [Matrix.mul_assoc,← Matrix.map_mul,h]
    conv_lhs => rhs; rw [← (fr ρ E).b]
    rw [← Matrix.mul_assoc,
      show V * (fr ρ E).U = 1 from (fr ρ E).a,Matrix.one_mul]
  change wt (_ * U) (V * _) = wt U V
  unfold wt
  rw [prod,z,Matrix.zero_mul,zero_add,Matrix.mul_assoc,trace_mul_comm,
    Matrix.mul_assoc,← Matrix.map_mul (L := V * M.map ρ),q]

include flat in
lemma addScore (f : BundleHom E F) (g : BundleHom F G)
    (i : Function.Injective f.sections) (h : Function.Exact f.sections g.sections)
    (s : Function.Surjective g.sections) :
    score ρ F = score ρ E + score ρ G := by
  obtain ⟨L,M,N,O,b,e,p,q,r,u,v⟩ := splitM f g i h s
  let U := L.map ρ * (fr ρ E).U
  let V := (fr ρ E).V * M.map ρ
  let S := N.map ρ * (fr ρ G).U
  let T := (fr ρ G).V * O.map ρ
  refine (score_eq ρ F (fromCols U S) (fromRows V T) ?_ ?_).trans ?_
  · rw [fromRows_mul_fromCols]
    unfold U V S T
    simp only [Matrix.mul_assoc,← Matrix.mul_assoc (M.map ρ),← Matrix.mul_assoc (O.map ρ),
      ← Matrix.map_mul,b,e,p,q,← (fr ρ E).b,← (fr ρ G).b,Matrix.map_zero _ (map_zero _),
      Matrix.zero_mul,Matrix.mul_zero,Matrix.mul_assoc,(fr ρ E).a,(fr ρ G).a,
      Matrix.mul_one,fromBlocks_one]
  · rw [fromCols_mul_fromRows]
    unfold U V S T
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (fr ρ E).U,(fr ρ E).b,
        Matrix.mul_assoc (N.map ρ),← Matrix.mul_assoc (fr ρ G).U,(fr ρ G).b]
    simp only [← Matrix.map_mul,← Matrix.mul_assoc,u,v,← r]
    ext l t : 1; exact (map_add ρ _ _).symm
  · have x : d (fromCols U S) = fromCols (d U) (d S) := by
      ext l t : 1; cases t <;> rfl
    have y : (fromRows V T).map o = fromRows (V.map o) (T.map o) := by
      ext l t : 1; cases l <;> rfl
    rw [wt,x,y,fromCols_mul_fromRows,trace_add]
    exact congrArg₂ (· + ·) (move ρ flat E L M b) (move ρ flat G N O e)

include flat in
lemma obstruct (E : Bundle a) (bad : score ρ E ≠ 0) : pullbackRange a ≠ ⊤ := by
  let l : FreeAbelianGroup (Bundle a) →+ D := FreeAbelianGroup.lift (score ρ)
  have hl : relation a ≤ l.ker := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨B,C,G,f,g,i,h,s,rfl⟩
    change l _ = 0
    simp only [l,map_add,map_sub,FreeAbelianGroup.lift_apply_of,addScore ρ flat f g i h s]
    abel
  let u : K a →+ D := QuotientAddGroup.lift _ l hl
  let v : ℂ ⊗[ℤ] K a →ₗ[ℂ] D := TensorProduct.AlgebraTensorModule.lift
    ((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight u.toIntLinearMap)
  have hv (B : Bundle a) : v ((1 : ℂ) ⊗ₜ[ℤ] cls B) = score ρ B := by
    rw [show v _ = _ from TensorProduct.AlgebraTensorModule.lift_tmul _ _ _,
      LinearMap.smulRight_apply,LinearMap.id_apply,one_smul]
    change l (FreeAbelianGroup.of B) = _
    exact FreeAbelianGroup.lift_apply_of _ _
  have sub : pullbackRange a ≤ LinearMap.ker v := by
    apply Submodule.span_le.mpr
    rintro _ ⟨B,h,rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [hv,score_eq ρ B (1 : Matrix (Fin B.n) (Fin B.n) R) 1
      (one_mul _) (by simp [h.1,Matrix.map_one _ (map_zero _) (map_one _)])]
    simp [wt,d,Matrix.map_one _ (map_zero _) (map_one _)]
  intro h
  rw [h] at sub
  exact bad ((hv E).symm.trans (LinearMap.mem_ker.mp (sub Submodule.mem_top)))

def S : Subalgebra ℂ R := Algebra.adjoin ℂ {X^2,X^3}
abbrev B0 := CommAlgCat.of ℂ S
def x2 : S := ⟨X^2,Algebra.subset_adjoin (by simp)⟩
def x3 : S := ⟨X^3,Algebra.subset_adjoin (by simp)⟩
lemma ind {p : S → Prop} (h : p x2) (g : p x3)
    (b : ∀ r, p (algebraMap ℂ S r))
    (u : ∀ x y, p x → p y → p (x+y)) (v : ∀ x y, p x → p y → p (x*y))
    (x : S) : p x := by
  refine Algebra.adjoin_induction (p := fun y hy => p ⟨y,hy⟩) ?_ b
    (fun _ _ _ _ => u _ _) (fun _ _ _ _ => v _ _) x.property
  rintro y (rfl|hy)
  · exact h
  · rw [Set.mem_singleton_iff] at hy
    subst y
    exact g

lemma flatS (x : S) : j (S.val x) = o (S.val x) := by
  induction x using ind with
  | h => change j (X^2) = o (X^2); simp [j,o,DualNumber.eps_pow_two]
  | g => change j (X^3) = o (X^3); simp [j,o,pow_succ,DualNumber.eps_mul_eps]
  | b => simp only [AlgHom.commutes]
  | u _ _ h g => simp only [map_add,h,g]
  | v _ _ h g => simp only [map_mul,h,g]

def φ : S[X] →ₐ[ℂ] R[X] := mapAlgHom S.val
def ψ : S →ₐ[ℂ] R[X] := (aeval (C (X : R) * X)).comp S.val
lemma inj : Function.Injective φ := Polynomial.map_injective _ Subtype.val_injective
lemma ph (x : S) (l : ℕ) (e : x.val = X^l) :
    φ (C x * X^l) = ψ x := by
  simp [φ,ψ,show S.val x = X^l from e,e,mul_pow]
lemma ran (x : S) : ψ x ∈ φ.range := by
  induction x using ind with
  | h => exact ⟨_,ph x2 2 rfl⟩
  | g => exact ⟨_,ph x3 3 rfl⟩
  | b r => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ _
  | u _ _ h g => rw [map_add]; exact add_mem h g
  | v _ _ h g => rw [map_mul]; exact mul_mem h g
def coact : S →ₐ[ℂ] S[X] :=
  (AlgEquiv.ofInjective φ inj).symm.toAlgHom.comp (ψ.codRestrict _ ran)
lemma co (x : S) (l : ℕ) (e : x.val = X^l) : coact x = C x * X^l := by
  apply inj
  rw [ph _ _ e]
  exact congrArg Subtype.val ((AlgEquiv.ofInjective φ inj).apply_symm_apply
    (ψ.codRestrict _ ran x))


def act : OMA.S_mo_485497.Action B0 (Grp.trivial Base) where
  act _ x := x
  one_act _ := rfl
  mul_act _ _ _ := rfl
  natural _ _ _ := rfl

def scale {B : Test} (t : B) (x : XPoints B0 B) : XPoints B0 B :=
  ((aeval (R := B) t).restrictScalars ℂ).comp ((mapAlgHom x).comp coact)

lemma sc {B : Test} (t : B) (x : XPoints B0 B) (y : S) (l : ℕ) (e : y.val = X^l) :
    scale t x y = x y * t^l := by
  simp [scale,co y l e]

lemma extS {B : Test} {x y : XPoints B0 B} (h : x x2 = y x2) (g : x x3 = y x3) :
    x = y := by
  apply AlgHom.ext
  exact ind h g (by intro; rw [AlgHom.commutes,AlgHom.commutes])
    (by intros; rw [map_add,map_add]; congr 1)
    (by intros; rw [map_mul,map_mul]; congr 1)

def ctr : Contraction act where
  center := (aeval (0 : ℂ)).comp S.val
  scale := scale
  one_scale x := by apply extS <;> simp [sc _ _ x2 2 rfl,sc _ _ x3 3 rfl]
  mul_scale s t x := by
    apply extS <;> simp [sc _ _ x2 2 rfl,sc _ _ x3 3 rfl,mul_pow] <;> ring
  natural f t x := by
    apply extS <;> simp [sc _ _ x2 2 rfl,sc _ _ x3 3 rfl]
  zero_scale x := by
    apply extS
    · rw [sc _ _ x2 2 rfl,AlgHom.comp_apply,AlgHom.comp_apply]
      change _ = (Algebra.ofId ℂ _) (aeval (0 : ℂ) (X^2))
      simp
    · rw [sc _ _ x3 3 rfl,AlgHom.comp_apply,AlgHom.comp_apply]
      change _ = (Algebra.ofId ℂ _) (aeval (0 : ℂ) (X^3))
      simp
  commutes _ _ _ := rfl

def U : Matrix (Fin 2) (Fin 1) R := !![1 + X; X^2]
def V : Matrix (Fin 1) (Fin 2) R := !![1 - X + X^2 - X^3, X^2]
def P : Matrix (Fin 2) (Fin 2) S :=
  !![1 - x2^2, x2 + x3; x2 - x3 + x2^2 - x2*x3, x2^2]

lemma vu : V * U = 1 := by
  ext i l : 1
  fin_cases i; fin_cases l
  simp [U,V,Matrix.mul_apply,Fin.sum_univ_two]
  ring

lemma uv : U * V = P.map S.val := by
  ext i l : 1
  fin_cases i <;> fin_cases l <;>
    simp [U,V,P,Matrix.mul_apply,x2,x3] <;> ring

lemma pp : P * P = P := by
  have h : (P * P).map S.val = P.map S.val := by
    rw [Matrix.map_mul,← uv,Matrix.mul_assoc,← Matrix.mul_assoc V,vu,Matrix.one_mul]
  ext i l : 1
  exact Subtype.ext (congrArg (fun M => M i l) h)

def line : Bundle act where
  n := 2
  idem := P
  idem_sq := pp
  lin _ x := P.map x
  lin_source _ x := by rw [← Matrix.map_mul,pp]
  lin_target _ x := by change P.map x * P.map x = _; rw [← Matrix.map_mul,pp]
  lin_one _ := rfl
  lin_mul _ _ x := by change _ = P.map x * P.map x; rw [← Matrix.map_mul,pp]
  lin_natural _ _ _ := rfl

lemma bad : score (A := B0) S.val line ≠ 0 := by
  rw [score_eq _ _ U V vu uv]
  have e : d U = !![(DualNumber.eps : D); 0] := by
    ext i l : 1
    fin_cases i <;> fin_cases l <;> simp [d,U,j,o,DualNumber.eps_pow_two]
  have f : V.map o = !![(1 : D),0] := by
    ext i l : 1
    fin_cases i; fin_cases l <;> simp [V,o]
  change wt U V ≠ 0
  unfold wt
  rw [e,f]
  simp [trace,Fin.sum_univ_two]
  intro h
  have q := congrArg TrivSqZeroExt.snd h
  change (1 : ℂ) = 0 at q
  exact one_ne_zero q

end Cusp
open Cusp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_485497.main) := by
  intro h
  letI : Algebra.FiniteType ℂ S := Algebra.FiniteType.adjoin_of_finite (t := {X^2,X^3}) (Set.finite_insert.mpr (Set.finite_singleton _))
  letI : IsIso (Grp.trivial Base).X.hom := by
    change IsIso (𝟙 (Spec (CommRingCat.of ℂ)))
    infer_instance
  exact obstruct (A := B0) S.val flatS line bad
    (h B0 (Grp.trivial Base) inferInstance inferInstance inferInstance act ctr)
